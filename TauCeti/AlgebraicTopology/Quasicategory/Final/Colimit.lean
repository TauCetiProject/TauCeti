/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Final
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Edge
public import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence
import TauCeti.AlgebraicTopology.Quasicategory.Final.RightAnodyne
import TauCeti.AlgebraicTopology.Quasicategory.Final.TrivialFibrationCancellation
import TauCeti.AlgebraicTopology.Quasicategory.Slice
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.TrivialFibration

/-!
# Restricting diagrams along final maps preserves colimits

Let `f : K ⟶ L` be a final map of simplicial sets into a quasicategory and `p : L ⟶ C` a diagram in
a quasicategory. Restriction of cocones `C_{p/} ⟶ C_{f ≫ p/}` induces a weak homotopy equivalence on
the fibres over every vertex of `C`
(`SSet.coslice.isWeakHomotopyEquivalence_fiber_map_of_isFinal`). A cocone under `p` is a colimit
cocone exactly when its restriction along `f` is (`SSet.coslice.isColimit_map_iff_of_isFinal`), and
`p` has a colimit cocone exactly when `f ≫ p` has one
(`SSet.coslice.exists_isColimit_iff_of_isFinal`). Dually, restriction along a map whose opposite is
final preserves and reflects limit cones
(`SSet.slice.isWeakHomotopyEquivalence_fiber_map_of_isFinal_op`,
`SSet.slice.isLimit_map_iff_of_isFinal_op`, `SSet.slice.exists_isLimit_iff_of_isFinal_op`).

Restriction of cocones along a right anodyne map is a trivial fibration. Since `f` is a right
anodyne map `i : K ⟶ X` followed by a trivial fibration `q : X ⟶ L`, and a section `s` of `q` is
again right anodyne, restriction along `f` is the composite of restriction along `q`, which is a
section of the trivial fibration given by `s`, and of the trivial fibration given by `i`. Trivial
fibrations induce weak homotopy equivalences on fibres, and they preserve and reflect initial
vertices.

For instance, if `x` is a terminal vertex of any simplicial set `L`, a cocone under a diagram on `L`
is a colimit cocone exactly when its edge at `x` is an equivalence
(`SSet.IsTerminalVertex.isColimit_iff_isEquivalence_edge`), and dually for limit cones and initial
vertices (`SSet.IsInitialVertex.isLimit_iff_isEquivalence_edge`). In particular, such diagrams have
colimit cocones (`SSet.IsTerminalVertex.exists_isColimit`) and limit cones
(`SSet.IsInitialVertex.exists_isLimit`), respectively, and every map of quasicategories preserves
these cones (`SSet.IsTerminalVertex.isColimit_map`, `SSet.IsInitialVertex.isLimit_map`).

Let moreover `L` be a quasicategory and `f : K ⟶ L` be final. Then every cocone under `f` with cone
point `x` is a colimit cocone (`SSet.IsTerminalVertex.isColimit_of_isFinal`), and it remains one
after applying any map `X : L ⟶ C` to a quasicategory
(`SSet.IsTerminalVertex.isColimit_map_of_isFinal`). Such cocones
exist, so that `X x` is a colimit of `f ≫ X` (`SSet.IsTerminalVertex.exists_isColimit_of_isFinal`).
Dually for cones with an initial cone point over a map whose opposite is final
(`SSet.IsInitialVertex.isLimit_of_isFinal_op`, `SSet.IsInitialVertex.isLimit_map_of_isFinal_op`,
`SSet.IsInitialVertex.exists_isLimit_of_isFinal_op`).

Finality cannot be dropped: the inclusion of the vertex `0` into `Δ[1]` is not final, the identity
of `Δ[1]` has a colimit cocone (`SSet.stdSimplex.exists_isColimit_id_one`), and its restriction to
the vertex `0` is not a colimit cocone (`SSet.stdSimplex.not_isColimit_map_const_zero`). In the same
way, no cocone under this inclusion with cone point the terminal vertex `1` is a colimit cocone
(`SSet.stdSimplex.not_isColimit_const_zero_of_π_app_eq_one`).

## References

* J. Lurie, *Higher Topos Theory*, Definition 4.1.1.1, Proposition 4.1.1.8 and Theorem 4.1.3.1.
* A. Joyal, *The Theory of Quasi-Categories and its Applications*, 2008, Chapter 8.
-/

public section

universe u

open CategoryTheory Limits MorphismProperty Simplicial

namespace SSet

variable {K L C D : SSet.{u}} {f : K ⟶ L}

/-- A final map into a quasicategory is a right anodyne map followed by a retraction of a right
anodyne map. -/
private lemma IsFinal.exists_rightAnodyneExtensions_section [Quasicategory L] (hf : IsFinal f) :
    ∃ (X : SSet.{u}) (i : K ⟶ X) (q : X ⟶ L) (s : L ⟶ X), rightAnodyneExtensions i ∧
      rightAnodyneExtensions s ∧ s ≫ q = 𝟙 L ∧ i ≫ q = f := by
  obtain ⟨X, i, q, hi, hq, rfl⟩ := (isFinal_iff_exists_rightAnodyneExtensions_comp f).1 hf
  have := (rlp_monomorphisms_iff_fibration_and_isWeaklyContractible_fiber.1 hq).1
  have := quasicategory_of_innerFibration q
  have := isSplitEpi_of_rlp_monomorphisms hq
  refine ⟨X, i, q, section_ q, hi, ?_, IsSplitEpi.id q, rfl⟩
  rw [← isFinal_iff_rightAnodyneExtensions, ← isFinal_postcomp_iff_of_rlp_monomorphisms hq,
    IsSplitEpi.id]
  exact (rightAnodyneExtensions.id_mem L).isFinal

/-- A map whose opposite is a final map into a quasicategory is a left anodyne map followed by a
retraction of a left anodyne map. -/
private lemma IsFinal.exists_leftAnodyneExtensions_section [Quasicategory L]
    (hf : IsFinal (opFunctor.map f)) :
    ∃ (X : SSet.{u}) (i : K ⟶ X) (q : X ⟶ L) (s : L ⟶ X), leftAnodyneExtensions i ∧
      leftAnodyneExtensions s ∧ s ≫ q = 𝟙 L ∧ i ≫ q = f := by
  obtain ⟨X, i, q, s, hi, hs, hsq, hiq⟩ := hf.exists_rightAnodyneExtensions_section
  let e := opFunctorCompOpFunctorIso.{u}
  refine ⟨X.op, e.inv.app K ≫ opFunctor.map i, opFunctor.map q ≫ e.hom.app L,
    e.inv.app L ≫ opFunctor.map s, ?_, ?_, ?_, ?_⟩
  · rwa [cancel_left_of_respectsIso leftAnodyneExtensions, leftAnodyneExtensions_opFunctor_map_iff]
  · rwa [cancel_left_of_respectsIso leftAnodyneExtensions, leftAnodyneExtensions_opFunctor_map_iff]
  · rw [Category.assoc, ← Functor.map_comp_assoc, hsq, CategoryTheory.Functor.map_id]
    simp [e]
  · rw [Category.assoc, ← Functor.map_comp_assoc, hiq]
    exact (Iso.inv_comp_eq _).2 (e.hom.naturality f)

namespace coslice

variable [Quasicategory C] {p : L ⟶ C} {r : K ⟶ C}

/-- Restriction of cocones along a final map `f` is a section `m` of a trivial fibration `b`
followed by a trivial fibration `a`, over `C`. -/
private lemma exists_comp_eq_map_of_isFinal [Quasicategory L] (hf : IsFinal f)
    (h : f ≫ p ≫ 𝟙 C = r) :
    ∃ (D : SSet.{u}) (m : coslice p ⟶ D) (b : D ⟶ coslice p) (a : D ⟶ coslice r),
      (monomorphisms SSet.{u}).rlp b ∧ (monomorphisms SSet.{u}).rlp a ∧ m ≫ b = 𝟙 _ ∧
        m ≫ a = map f (𝟙 C) h ∧ b ≫ π p = a ≫ π r := by
  have key {A B : SSet.{u}} {j : A ⟶ B} (hj : rightAnodyneExtensions j) {t : B ⟶ C}
      {t' : A ⟶ C} (ht : j ≫ t ≫ 𝟙 C = t') : (monomorphisms SSet.{u}).rlp (map j (𝟙 C) ht) := by
    obtain rfl : j ≫ t = t' := by simpa using ht
    exact rlp_map_of_rightAnodyneExtensions t hj
  obtain ⟨X, i, q, s, hi, hs, hsq, hiq⟩ := hf.exists_rightAnodyneExtensions_section
  have hb : s ≫ (q ≫ p) ≫ 𝟙 C = p := by simp [reassoc_of% hsq]
  have ha : i ≫ (q ≫ p) ≫ 𝟙 C = r := by simp [reassoc_of% hiq, ← h]
  refine ⟨coslice (q ≫ p), map q (𝟙 C) (by simp), map s (𝟙 C) hb, map i (𝟙 C) ha, key hs hb,
    key hi ha, ?_, ?_, ?_⟩
  · simp [map_comp, hsq]
  · simp [map_comp, hiq]
  · rw [map_π, map_π]

/-- **Restriction of cocones along a final map is a fibrewise weak homotopy equivalence**. For a
final map `f : K ⟶ L` into a quasicategory and a diagram `p : L ⟶ C` in a
quasicategory, restriction of cocones `C_{p/} ⟶ C_{f ≫ p/}` along `f` induces a weak homotopy
equivalence on the fibres over every vertex of `C`. -/
theorem isWeakHomotopyEquivalence_fiber_map_of_isFinal [Quasicategory L] (hf : IsFinal f)
    (h : f ≫ p ≫ 𝟙 C = r) (hπ : map f (𝟙 C) h ≫ π r = π p) (y : C _⦋0⦌) :
    IsWeakHomotopyEquivalence (fiber.map (map f (𝟙 C) h) hπ y) := by
  obtain ⟨D, m, b, a, hb, ha, hmb, hma, hba⟩ := exists_comp_eq_map_of_isFinal hf h
  exact isWeakHomotopyEquivalence_fiber_map_of_section hb ha hmb hma hba hπ y

/-- **Colimit cocones are invariant under restriction along final maps** (HTT
Proposition 4.1.1.8). For a final map `f : K ⟶ L` into a quasicategory, a cocone under a diagram
`p : L ⟶ C` in a quasicategory is a colimit cocone exactly when its restriction along `f` is. -/
theorem isColimit_map_iff_of_isFinal [Quasicategory L] (hf : IsFinal f) (h : f ≫ p ≫ 𝟙 C = r)
    (c : (coslice p) _⦋0⦌) : IsColimit r ((map f (𝟙 C) h).app _ c) ↔ IsColimit p c := by
  obtain ⟨D, m, b, a, hb, ha, hmb, hma, -⟩ := exists_comp_eq_map_of_isFinal hf h
  rw [isColimit_iff, isColimit_iff, ← hma, NatTrans.comp_app_apply,
    isInitialVertex_app_iff_of_rlp_monomorphisms ha,
    ← isInitialVertex_app_iff_of_rlp_monomorphisms hb, ← NatTrans.comp_app_apply, hmb,
    NatTrans.id_app, types_id_apply]

/-- For a final map `f : K ⟶ L` into a quasicategory, a diagram `p : L ⟶ C` in a quasicategory has a
colimit cocone exactly when its restriction along `f` has one. -/
theorem exists_isColimit_iff_of_isFinal [Quasicategory L] (hf : IsFinal f)
    (h : f ≫ p ≫ 𝟙 C = r) : (∃ c, IsColimit r c) ↔ ∃ c, IsColimit p c := by
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun ⟨c, hc⟩ ↦ ⟨_, (isColimit_map_iff_of_isFinal hf h c).2 hc⟩⟩
  obtain ⟨D, m, b, a, hb, ha, -, -, -⟩ := exists_comp_eq_map_of_isFinal hf h
  have := isSplitEpi_of_rlp_monomorphisms ha
  have hsurj : Function.Surjective (a.app (Opposite.op ⦋0⦌)) := surjective_of_epi _
  obtain ⟨d, rfl⟩ := hsurj c
  exact ⟨b.app _ d, (isColimit_iff _).2 ((isInitialVertex_app_iff_of_rlp_monomorphisms hb d).2
    ((isInitialVertex_app_iff_of_rlp_monomorphisms ha d).1 ((isColimit_iff _).1 hc)))⟩

end coslice

namespace slice

variable [Quasicategory C] {p : L ⟶ C} {r : K ⟶ C}

/-- Restriction of cones along a map `f` whose opposite is final is a section `m` of a trivial
fibration `b` followed by a trivial fibration `a`, over `C`. -/
private lemma exists_comp_eq_map_of_isFinal_op [Quasicategory L] (hf : IsFinal (opFunctor.map f))
    (h : f ≫ p ≫ 𝟙 C = r) :
    ∃ (D : SSet.{u}) (m : slice p ⟶ D) (b : D ⟶ slice p) (a : D ⟶ slice r),
      (monomorphisms SSet.{u}).rlp b ∧ (monomorphisms SSet.{u}).rlp a ∧ m ≫ b = 𝟙 _ ∧
        m ≫ a = map f (𝟙 C) h ∧ b ≫ π p = a ≫ π r := by
  have key {A B : SSet.{u}} {j : A ⟶ B} (hj : leftAnodyneExtensions j) {t : B ⟶ C}
      {t' : A ⟶ C} (ht : j ≫ t ≫ 𝟙 C = t') : (monomorphisms SSet.{u}).rlp (map j (𝟙 C) ht) := by
    obtain rfl : j ≫ t = t' := by simpa using ht
    exact rlp_map_of_leftAnodyneExtensions t hj
  obtain ⟨X, i, q, s, hi, hs, hsq, hiq⟩ := hf.exists_leftAnodyneExtensions_section
  have hb : s ≫ (q ≫ p) ≫ 𝟙 C = p := by simp [reassoc_of% hsq]
  have ha : i ≫ (q ≫ p) ≫ 𝟙 C = r := by simp [reassoc_of% hiq, ← h]
  refine ⟨slice (q ≫ p), map q (𝟙 C) (by simp), map s (𝟙 C) hb, map i (𝟙 C) ha, key hs hb,
    key hi ha, ?_, ?_, ?_⟩
  · simp [map_comp, hsq]
  · simp [map_comp, hiq]
  · rw [map_π, map_π]

/-- **Restriction of cones along a map whose opposite is final is a fibrewise weak homotopy
equivalence**. If the opposite of `f : K ⟶ L` is final, for a diagram `p : L ⟶ C` and
quasicategories `L` and `C`, restriction of cones `C_{/p} ⟶ C_{/f ≫ p}` along `f` induces a weak
homotopy equivalence on the fibres over every vertex of `C`. It is dual to
`SSet.coslice.isWeakHomotopyEquivalence_fiber_map_of_isFinal`. -/
theorem isWeakHomotopyEquivalence_fiber_map_of_isFinal_op [Quasicategory L]
    (hf : IsFinal (opFunctor.map f)) (h : f ≫ p ≫ 𝟙 C = r) (hπ : map f (𝟙 C) h ≫ π r = π p)
    (y : C _⦋0⦌) : IsWeakHomotopyEquivalence (fiber.map (map f (𝟙 C) h) hπ y) := by
  obtain ⟨D, m, b, a, hb, ha, hmb, hma, hba⟩ := exists_comp_eq_map_of_isFinal_op hf h
  exact isWeakHomotopyEquivalence_fiber_map_of_section hb ha hmb hma hba hπ y

/-- **Limit cones are invariant under restriction along maps whose opposite is final**. If the
opposite of `f : K ⟶ L` is final, for a diagram `p : L ⟶ C` and quasicategories `L` and `C`, a cone
over `p` is a limit cone exactly when its restriction along `f` is. It is dual to
`SSet.coslice.isColimit_map_iff_of_isFinal`. -/
theorem isLimit_map_iff_of_isFinal_op [Quasicategory L] (hf : IsFinal (opFunctor.map f))
    (h : f ≫ p ≫ 𝟙 C = r) (c : (slice p) _⦋0⦌) :
    IsLimit r ((map f (𝟙 C) h).app _ c) ↔ IsLimit p c := by
  obtain ⟨D, m, b, a, hb, ha, hmb, hma, -⟩ := exists_comp_eq_map_of_isFinal_op hf h
  rw [isLimit_iff, isLimit_iff, ← hma, NatTrans.comp_app_apply,
    isTerminalVertex_app_iff_of_rlp_monomorphisms ha,
    ← isTerminalVertex_app_iff_of_rlp_monomorphisms hb, ← NatTrans.comp_app_apply, hmb,
    NatTrans.id_app, types_id_apply]

/-- If the opposite of `f : K ⟶ L` is final, for quasicategories `L` and `C`, a diagram `p : L ⟶ C`
has a limit cone exactly when its restriction along `f` has one. -/
theorem exists_isLimit_iff_of_isFinal_op [Quasicategory L] (hf : IsFinal (opFunctor.map f))
    (h : f ≫ p ≫ 𝟙 C = r) : (∃ c, IsLimit r c) ↔ ∃ c, IsLimit p c := by
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun ⟨c, hc⟩ ↦ ⟨_, (isLimit_map_iff_of_isFinal_op hf h c).2 hc⟩⟩
  obtain ⟨D, m, b, a, hb, ha, -, -, -⟩ := exists_comp_eq_map_of_isFinal_op hf h
  have := isSplitEpi_of_rlp_monomorphisms ha
  have hsurj : Function.Surjective (a.app (Opposite.op ⦋0⦌)) := surjective_of_epi _
  obtain ⟨d, rfl⟩ := hsurj c
  exact ⟨b.app _ d, (isLimit_iff _).2 ((isTerminalVertex_app_iff_of_rlp_monomorphisms hb d).2
    ((isTerminalVertex_app_iff_of_rlp_monomorphisms ha d).1 ((isLimit_iff _).1 hc)))⟩

end slice

namespace IsTerminalVertex

variable [Quasicategory C] {x : L _⦋0⦌}

/-- For a terminal vertex `x` of a simplicial set `L`, a cocone under a diagram `p : L ⟶ C` in a
quasicategory is a colimit cocone exactly when its edge at `x` is an equivalence. -/
theorem isColimit_iff_isEquivalence_edge (hx : L.IsTerminalVertex x) {p : L ⟶ C}
    (c : (coslice p) _⦋0⦌) : coslice.IsColimit p c ↔ (coslice.edge c x).IsEquivalence := by
  -- Restriction to `x` is a trivial fibration, since the inclusion of `x` is right anodyne.
  have hj := coslice.rlp_map_of_rightAnodyneExtensions p hx.rightAnodyneExtensions_const
  rw [coslice.isColimit_iff, ← isInitialVertex_app_iff_of_rlp_monomorphisms hj,
    ← coslice.isColimit_iff, coslice.isColimit_map_const_iff_isEquivalence_edge]

/-- A diagram in a quasicategory on a simplicial set with a terminal vertex has a colimit cocone. -/
theorem exists_isColimit (hx : L.IsTerminalVertex x) (p : L ⟶ C) :
    ∃ c, coslice.IsColimit p c := by
  have hj := coslice.rlp_map_of_rightAnodyneExtensions p hx.rightAnodyneExtensions_const
  simp only [coslice.isColimit_iff]
  rw [exists_isInitialVertex_iff_of_rlp hj, const_comp]
  simpa only [coslice.isColimit_iff] using coslice.exists_isColimit_const (p.app _ x)

/-- Colimits indexed by a simplicial set `L` with a terminal vertex are absolute: every map
`H : C ⟶ D` of quasicategories sends a colimit cocone under a diagram `p : L ⟶ C` to a colimit
cocone under `p ≫ H`. -/
theorem isColimit_map [Quasicategory D] (hx : L.IsTerminalVertex x) {p : L ⟶ C}
    {c : (coslice p) _⦋0⦌} (hc : coslice.IsColimit p c) (H : C ⟶ D) {r : L ⟶ D}
    (h : 𝟙 L ≫ p ≫ H = r) : coslice.IsColimit r ((coslice.map (𝟙 L) H h).app _ c) :=
  (hx.isColimit_iff_isEquivalence_edge _).2
    ((Edge.isEquivalence_iff_of_edge_eq (coslice.edge_map_app (𝟙 L) H h c x)).2
      (((hx.isColimit_iff_isEquivalence_edge c).1 hc).map H))

/-- The image under a map `X : L ⟶ C` of quasicategories of a cocone under the identity of `L` with
terminal cone point is a colimit cocone. -/
private lemma isColimit_map_id [Quasicategory L] (hx : L.IsTerminalVertex x)
    {c : (coslice (𝟙 L)) _⦋0⦌} (hc : (coslice.π (𝟙 L)).app _ c = x) (X : L ⟶ C)
    (h : 𝟙 L ≫ 𝟙 L ≫ X = X) :
    coslice.IsColimit X ((coslice.map (𝟙 L) X h).app _ c) := by
  subst hc
  -- The edge of `c` at its cone point is an edge between terminal vertices.
  obtain ⟨I⟩ := hx.nonempty_invStruct hx (coslice.edge c _)
  exact hx.isColimit_map ((hx.isColimit_iff_isEquivalence_edge c).2 I.isEquivalence) X h

/-- **Cocones with a terminal cone point under a final map are absolute colimits**: let `x` be a
terminal vertex of a quasicategory `L`, and `c` a cocone with cone point `x` under a final map
`f : K ⟶ L`. For every map `X : L ⟶ C` to a quasicategory, the image of `c` under `X` is a colimit
cocone under `f ≫ X`. -/
theorem isColimit_map_of_isFinal [Quasicategory L] (hx : L.IsTerminalVertex x) (hf : IsFinal f)
    {c : (coslice f) _⦋0⦌} (hc : (coslice.π f).app _ c = x) (X : L ⟶ C) {r : K ⟶ C}
    (h : 𝟙 K ≫ f ≫ X = r) : coslice.IsColimit r ((coslice.map (𝟙 K) X h).app _ c) := by
  obtain ⟨c₀, hc₀⟩ := hx.exists_coslice_π_app_eq (𝟙 L)
  -- Compare `c` with the restriction along `f` of a cocone under the identity of `L`.
  let d := (coslice.map (q := f) f (𝟙 L) (by simp)).app _ c₀
  have hdπ : (coslice.π f).app _ d = x := by
    rw [← hc₀, ← NatTrans.comp_app_apply, coslice.map_π, Category.comp_id]
  have hd : coslice.IsColimit f d := by
    have h₁ := hx.isColimit_map_id hc₀ (𝟙 L) (by simp)
    rw [coslice.map_id, NatTrans.id_app, types_id_apply] at h₁
    exact (coslice.isColimit_map_iff_of_isFinal hf _ _).2 h₁
  have hd' : coslice.IsColimit r ((coslice.map (𝟙 K) X h).app _ d) := by
    have h₁ := (coslice.isColimit_map_iff_of_isFinal hf (p := X) (r := r) (by simp [← h]) _).2
      (hx.isColimit_map_id hc₀ X (by simp))
    rw [← NatTrans.comp_app_apply, coslice.map_comp] at h₁
    rw [← NatTrans.comp_app_apply, coslice.map_comp]
    simpa using h₁
  obtain ⟨e⟩ := hd.nonempty_edge c
  -- On cone points the comparison is the image of an edge between terminal vertices.
  obtain ⟨I⟩ := (hdπ ▸ hx).nonempty_invStruct (hc ▸ hx) (e.map (coslice.π f))
  refine (hd'.isColimit_iff_isEquivalence_map_π (e.map (coslice.map (𝟙 K) X h))).2 ?_
  refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 (I.isEquivalence.map X)
  simp only [Edge.map_edge, ← NatTrans.comp_app_apply, coslice.map_π]

/-- A cocone under a final map `f : K ⟶ L` to a quasicategory whose cone point is a terminal vertex
of `L` is a colimit cocone. -/
theorem isColimit_of_isFinal [Quasicategory L] (hx : L.IsTerminalVertex x) (hf : IsFinal f)
    {c : (coslice f) _⦋0⦌} (hc : (coslice.π f).app _ c = x) : coslice.IsColimit f c := by
  have h := hx.isColimit_map_of_isFinal hf hc (𝟙 L) (r := f) (by simp)
  rwa [coslice.map_id, NatTrans.id_app, types_id_apply] at h

/-- For a final map `f : K ⟶ L`, a terminal vertex `x` of `L` and a map `X : L ⟶ C` of
quasicategories, the vertex `X x` is a colimit of `f ≫ X`. -/
theorem exists_isColimit_of_isFinal [Quasicategory L] (hx : L.IsTerminalVertex x) (hf : IsFinal f)
    (X : L ⟶ C) :
    ∃ c, (coslice.π (f ≫ X)).app _ c = X.app _ x ∧ coslice.IsColimit (f ≫ X) c := by
  obtain ⟨c, hc⟩ := hx.exists_coslice_π_app_eq f
  refine ⟨_, ?_, hx.isColimit_map_of_isFinal hf hc X (Category.id_comp _)⟩
  rw [← NatTrans.comp_app_apply, coslice.map_π, NatTrans.comp_app_apply, hc]

end IsTerminalVertex

namespace IsInitialVertex

variable [Quasicategory C] {x : L _⦋0⦌}

/-- For an initial vertex `x` of a simplicial set `L`, a cone over a diagram `p : L ⟶ C` in a
quasicategory is a limit cone exactly when its edge at `x` is an equivalence. -/
theorem isLimit_iff_isEquivalence_edge (hx : L.IsInitialVertex x) {p : L ⟶ C} (c : (slice p) _⦋0⦌) :
    slice.IsLimit p c ↔ (slice.edge c x).IsEquivalence := by
  -- Restriction to `x` is a trivial fibration, since the inclusion of `x` is left anodyne.
  have hj := slice.rlp_map_of_leftAnodyneExtensions p hx.leftAnodyneExtensions_const
  rw [slice.isLimit_iff, ← isTerminalVertex_app_iff_of_rlp_monomorphisms hj,
    ← slice.isLimit_iff, slice.isLimit_map_const_iff_isEquivalence_edge]

/-- A diagram in a quasicategory on a simplicial set with an initial vertex has a limit cone. -/
theorem exists_isLimit (hx : L.IsInitialVertex x) (p : L ⟶ C) : ∃ c, slice.IsLimit p c := by
  have hj := slice.rlp_map_of_leftAnodyneExtensions p hx.leftAnodyneExtensions_const
  have := isSplitEpi_of_rlp_monomorphisms hj
  have hsurj := surjective_of_epi ((slice.map (const x : Δ[0] ⟶ L) (𝟙 C) (by simp) :
    slice p ⟶ slice ((const x : Δ[0] ⟶ L) ≫ p)).app (Opposite.op ⦋0⦌))
  obtain ⟨c, hc⟩ : ∃ c, slice.IsLimit ((const x : Δ[0] ⟶ L) ≫ p) c := by
    rw [const_comp]
    exact slice.exists_isLimit_const _
  obtain ⟨d, rfl⟩ := hsurj c
  rw [slice.isLimit_iff, isTerminalVertex_app_iff_of_rlp_monomorphisms hj] at hc
  exact ⟨d, (slice.isLimit_iff d).2 hc⟩

/-- Limits indexed by a simplicial set `L` with an initial vertex are absolute, dually to
`SSet.IsTerminalVertex.isColimit_map`: every map `H : C ⟶ D` of quasicategories sends a limit cone
over a diagram `p : L ⟶ C` to a limit cone over `p ≫ H`. -/
theorem isLimit_map [Quasicategory D] (hx : L.IsInitialVertex x) {p : L ⟶ C}
    {c : (slice p) _⦋0⦌} (hc : slice.IsLimit p c) (H : C ⟶ D) {r : L ⟶ D}
    (h : 𝟙 L ≫ p ≫ H = r) : slice.IsLimit r ((slice.map (𝟙 L) H h).app _ c) :=
  (hx.isLimit_iff_isEquivalence_edge _).2
    ((Edge.isEquivalence_iff_of_edge_eq (slice.edge_map_app (𝟙 L) H h c x)).2
      (((hx.isLimit_iff_isEquivalence_edge c).1 hc).map H))

/-- The image under a map `X : L ⟶ C` of quasicategories of a cone over the identity of `L` with
initial cone point is a limit cone. -/
private lemma isLimit_map_id [Quasicategory L] (hx : L.IsInitialVertex x)
    {c : (slice (𝟙 L)) _⦋0⦌} (hc : (slice.π (𝟙 L)).app _ c = x) (X : L ⟶ C)
    (h : 𝟙 L ≫ 𝟙 L ≫ X = X) :
    slice.IsLimit X ((slice.map (𝟙 L) X h).app _ c) := by
  subst hc
  -- The edge of `c` at its cone point is an edge between initial vertices.
  obtain ⟨I⟩ := hx.nonempty_invStruct hx (slice.edge c _)
  exact hx.isLimit_map ((hx.isLimit_iff_isEquivalence_edge c).2 I.isEquivalence) X h

/-- **Cones with an initial cone point are absolute limits**, dually to
`SSet.IsTerminalVertex.isColimit_map_of_isFinal`: let `x` be an initial vertex of a quasicategory
`L`, and `c` a cone with cone point `x` over a map `f : K ⟶ L` whose opposite is final. For every
map `X : L ⟶ C` to a quasicategory, the image of `c` under `X` is a limit cone over `f ≫ X`. -/
theorem isLimit_map_of_isFinal_op [Quasicategory L] (hx : L.IsInitialVertex x)
    (hf : IsFinal (opFunctor.map f)) {c : (slice f) _⦋0⦌} (hc : (slice.π f).app _ c = x)
    (X : L ⟶ C) {r : K ⟶ C} (h : 𝟙 K ≫ f ≫ X = r) :
    slice.IsLimit r ((slice.map (𝟙 K) X h).app _ c) := by
  obtain ⟨c₀, hc₀⟩ := hx.exists_slice_π_app_eq (𝟙 L)
  -- Compare `c` with the restriction along `f` of a cone over the identity of `L`.
  let d := (slice.map (q := f) f (𝟙 L) (by simp)).app _ c₀
  have hdπ : (slice.π f).app _ d = x := by
    rw [← hc₀, ← NatTrans.comp_app_apply, slice.map_π, Category.comp_id]
  have hd : slice.IsLimit f d := by
    have h₁ := hx.isLimit_map_id hc₀ (𝟙 L) (by simp)
    rw [slice.map_id, NatTrans.id_app, types_id_apply] at h₁
    exact (slice.isLimit_map_iff_of_isFinal_op hf _ _).2 h₁
  have hd' : slice.IsLimit r ((slice.map (𝟙 K) X h).app _ d) := by
    have h₁ := (slice.isLimit_map_iff_of_isFinal_op hf (p := X) (r := r) (by simp [← h]) _).2
      (hx.isLimit_map_id hc₀ X (by simp))
    rw [← NatTrans.comp_app_apply, slice.map_comp] at h₁
    rw [← NatTrans.comp_app_apply, slice.map_comp]
    simpa using h₁
  obtain ⟨e⟩ := hd.nonempty_edge c
  -- On cone points the comparison is the image of an edge between initial vertices.
  obtain ⟨I⟩ := (hc ▸ hx).nonempty_invStruct (hdπ ▸ hx) (e.map (slice.π f))
  refine (hd'.isLimit_iff_isEquivalence_map_π (e.map (slice.map (𝟙 K) X h))).2 ?_
  refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 (I.isEquivalence.map X)
  simp only [Edge.map_edge, ← NatTrans.comp_app_apply, slice.map_π]

/-- A cone over a map `f : K ⟶ L` to a quasicategory whose opposite is final is a limit cone if its
cone point is an initial vertex of `L`. -/
theorem isLimit_of_isFinal_op [Quasicategory L] (hx : L.IsInitialVertex x)
    (hf : IsFinal (opFunctor.map f)) {c : (slice f) _⦋0⦌} (hc : (slice.π f).app _ c = x) :
    slice.IsLimit f c := by
  have h := hx.isLimit_map_of_isFinal_op hf hc (𝟙 L) (r := f) (by simp)
  rwa [slice.map_id, NatTrans.id_app, types_id_apply] at h

/-- For a map `f : K ⟶ L` whose opposite is final, an initial vertex `x` of `L` and a map
`X : L ⟶ C` of quasicategories, the vertex `X x` is a limit of `f ≫ X`. -/
theorem exists_isLimit_of_isFinal_op [Quasicategory L] (hx : L.IsInitialVertex x)
    (hf : IsFinal (opFunctor.map f)) (X : L ⟶ C) :
    ∃ c, (slice.π (f ≫ X)).app _ c = X.app _ x ∧ slice.IsLimit (f ≫ X) c := by
  obtain ⟨c, hc⟩ := hx.exists_slice_π_app_eq f
  refine ⟨_, ?_, hx.isLimit_map_of_isFinal_op hf hc X (Category.id_comp _)⟩
  rw [← NatTrans.comp_app_apply, slice.map_π, NatTrans.comp_app_apply, hc]

end IsInitialVertex

namespace stdSimplex

/-- The identity of `Δ[1]` has a colimit cocone. -/
lemma exists_isColimit_id_one : ∃ c, coslice.IsColimit (𝟙 (Δ[1] : SSet.{u})) c :=
  (isTerminalVertex_last 1).exists_isColimit _

/-- Restriction along the inclusion of the vertex `0` into `Δ[1]`, which is not final, does not
preserve colimit cocones: no cocone under the identity of `Δ[1]`, in particular no colimit cocone,
restricts to a colimit cocone. -/
theorem not_isColimit_map_const_zero (c : (coslice (𝟙 (Δ[1] : SSet.{u}))) _⦋0⦌)
    {r : Δ[0] ⟶ (Δ[1] : SSet.{u})} (h : SSet.const (obj₀Equiv.symm 0) ≫ 𝟙 _ ≫ 𝟙 _ = r) :
    ¬ coslice.IsColimit r ((coslice.map (SSet.const (obj₀Equiv.symm 0)) (𝟙 _) h).app _ c) := by
  intro hc'
  rw [coslice.isColimit_map_const_iff_isEquivalence_edge] at hc'
  -- The cone point is equivalent to the vertex `1`, hence not to the vertex `0`.
  have he := coslice.edge c (obj₀Equiv.symm 1)
  have he' := hc'.invStruct.inv
  generalize (coslice.π _).app _ c = v at he he'
  obtain ⟨j, rfl⟩ := obj₀Equiv.symm.surjective v
  have h₁ := (nonempty_edge_iff _ _).1 ⟨he⟩
  have h₂ := (nonempty_edge_iff _ _).1 ⟨he'⟩
  exact absurd (h₁.trans h₂) (by decide)

/-- Finality cannot be dropped in `SSet.IsTerminalVertex.isColimit_of_isFinal`: a cocone under the
inclusion of the vertex `0` into `Δ[1]`, which is not final, is not a colimit cocone if its cone
point is the terminal vertex `1`. -/
theorem not_isColimit_const_zero_of_π_app_eq_one
    {c : (coslice (SSet.const (obj₀Equiv.symm 0) : Δ[0] ⟶ (Δ[1] : SSet.{u}))) _⦋0⦌}
    (hc : (coslice.π _).app _ c = obj₀Equiv.symm 1) : ¬ coslice.IsColimit _ c := by
  intro h
  -- The inverse of the edge of `c` would be an edge from `1` to `0`.
  have e := ((coslice.isColimit_iff_isEquivalence_edge c (obj₀Equiv.symm 0)).1 h).invStruct.inv
  have he := (nonempty_edge_iff _ _).1 ⟨e.ofEq (y₁ := obj₀Equiv.symm 0) hc (by simp)⟩
  exact absurd he (by decide)

end stdSimplex

end SSet
