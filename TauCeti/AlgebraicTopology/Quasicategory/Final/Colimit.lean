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
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Slice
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

For instance, if `x` is a terminal vertex of `L`, a cocone under a diagram on `L` is a colimit
cocone exactly when its edge at `x` is an equivalence
(`SSet.IsTerminalVertex.isColimit_iff_isEquivalence_edge`), and dually for limit cones and initial
vertices (`SSet.IsInitialVertex.isLimit_iff_isEquivalence_edge`). Finality cannot be dropped: the
inclusion of the vertex `0` into `Δ[1]` is not final, the identity of `Δ[1]` has a colimit cocone
(`SSet.stdSimplex.exists_isColimit_id_one`), and its restriction to the vertex `0` is not a colimit
cocone (`SSet.stdSimplex.not_isColimit_map_const_zero`).

## References

* J. Lurie, *Higher Topos Theory*, Definition 4.1.1.1, Proposition 4.1.1.8 and Theorem 4.1.3.1.
* A. Joyal, *The Theory of Quasi-Categories and its Applications*, 2008, Chapter 8.
-/

public section

universe u

open CategoryTheory Limits MorphismProperty Simplicial

namespace SSet

variable {K L C : SSet.{u}} {f : K ⟶ L}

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

/-- Let `m` be a section of a trivial fibration `b` and `a` a trivial fibration, over `C`. Then
`m ≫ a` induces weak homotopy equivalences on the fibres over the vertices of `C`. -/
private lemma isWeakHomotopyEquivalence_fiber_map_of_section {D E E' : SSet.{u}} {π : E ⟶ C}
    {π' : E' ⟶ C} {m : E ⟶ D} {b : D ⟶ E} {a : D ⟶ E'} {g : E ⟶ E'}
    (hb : (monomorphisms SSet.{u}).rlp b) (ha : (monomorphisms SSet.{u}).rlp a) (hmb : m ≫ b = 𝟙 _)
    (hma : m ≫ a = g) (hba : b ≫ π = a ≫ π') (hg : g ≫ π' = π) (y : C _⦋0⦌) :
    IsWeakHomotopyEquivalence (fiber.map g hg y) := by
  subst hma
  have hm : m ≫ a ≫ π' = π := by rw [← hba, reassoc_of% hmb]
  have := isWeakHomotopyEquivalence_of_rlp_monomorphisms
    ((monomorphisms SSet.{u}).rlp.of_isPullback (fiber.isPullback_map b hba y) hb)
  have := isWeakHomotopyEquivalence_of_rlp_monomorphisms
    ((monomorphisms SSet.{u}).rlp.of_isPullback (fiber.isPullback_map a (rfl : a ≫ π' = _) y) ha)
  have : IsWeakHomotopyEquivalence (fiber.map m hm y ≫ fiber.map b hba y) := by
    rw [← fiber.map_comp]
    simp only [hmb, fiber.map_id]
    infer_instance
  have := IsWeakHomotopyEquivalence.of_postcomp (fiber.map m hm y) (fiber.map b hba y)
  rw [fiber.map_comp m hm a rfl]
  infer_instance

namespace coslice

variable [Quasicategory C] {p : L ⟶ C} {r : K ⟶ C}

/-- Restriction of cocones along a final map `f` is a section `m` of a trivial fibration `b`
followed by a trivial fibration `a`, over `C`. -/
private lemma exists_comp_eq_map_of_isFinal [Quasicategory L] (hf : IsFinal f)
    (h : f ≫ p ≫ 𝟙 C = r) :
    ∃ (D : SSet.{u}) (m : coslice p ⟶ D) (b : D ⟶ coslice p) (a : D ⟶ coslice r),
      (monomorphisms SSet.{u}).rlp b ∧ (monomorphisms SSet.{u}).rlp a ∧ m ≫ b = 𝟙 _ ∧
        m ≫ a = map f (𝟙 C) h ∧ b ≫ π p = a ≫ π r := by
  -- Restriction of cocones along a right anodyne map is the relative coslice map of `C ⟶ Δ[0]`.
  have key {A B : SSet.{u}} {j : A ⟶ B} (hj : rightAnodyneExtensions j) {t : B ⟶ C} {t' : A ⟶ C}
      (ht : j ≫ t ≫ 𝟙 C = t') : (monomorphisms SSet.{u}).rlp (map j (𝟙 C) ht) := by
    obtain rfl : j ≫ t = t' := by simpa using ht
    have : IsIso (map j (𝟙 _) (by simp) :
        coslice (t ≫ terminal.from C) ⟶ coslice (j ≫ t ≫ terminal.from C)) :=
      isIso_of_isTerminal (isTerminal _ terminalIsTerminal) (isTerminal _ terminalIsTerminal) _
    rw [← restrictionMap_fst j (terminal.from C) t,
      cancel_right_of_respectsIso (monomorphisms SSet.{u}).rlp]
    exact rlp_restrictionMap j hj _ _
  obtain ⟨X, i, q, s, hi, hs, hsq, hiq⟩ := hf.exists_rightAnodyneExtensions_section
  have hb : s ≫ (q ≫ p) ≫ 𝟙 C = p := by simp [reassoc_of% hsq]
  have ha : i ≫ (q ≫ p) ≫ 𝟙 C = r := by simp [reassoc_of% hiq, ← h]
  refine ⟨coslice (q ≫ p), map q (𝟙 C) (by simp), map s (𝟙 C) hb, map i (𝟙 C) ha, key hs hb,
    key hi ha, ?_, ?_, ?_⟩
  · simp [map_comp, hsq]
  · simp [map_comp, hiq]
  · rw [map_π, map_π]

/-- **Restriction of cocones along a final map is an equivalence on mapping spaces** (HTT
Definition 4.1.1.1). For a final map `f : K ⟶ L` into a quasicategory and a diagram `p : L ⟶ C` in a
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
    ← isInitialVertex_app_iff_of_rlp_monomorphisms hb, ← NatTrans.comp_app_apply, hmb]
  rfl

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
  -- Restriction of cones along a left anodyne map is the relative slice map of `C ⟶ Δ[0]`.
  have key {A B : SSet.{u}} {j : A ⟶ B} (hj : leftAnodyneExtensions j) {t : B ⟶ C} {t' : A ⟶ C}
      (ht : j ≫ t ≫ 𝟙 C = t') : (monomorphisms SSet.{u}).rlp (map j (𝟙 C) ht) := by
    obtain rfl : j ≫ t = t' := by simpa using ht
    have : IsIso (map j (𝟙 _) (by simp) :
        slice (t ≫ terminal.from C) ⟶ slice (j ≫ t ≫ terminal.from C)) :=
      isIso_of_isTerminal (isTerminal _ terminalIsTerminal) (isTerminal _ terminalIsTerminal) _
    rw [← restrictionMap_fst j (terminal.from C) t,
      cancel_right_of_respectsIso (monomorphisms SSet.{u}).rlp]
    exact rlp_restrictionMap j hj _ _
  obtain ⟨X, i, q, s, hi, hs, hsq, hiq⟩ := hf.exists_leftAnodyneExtensions_section
  have hb : s ≫ (q ≫ p) ≫ 𝟙 C = p := by simp [reassoc_of% hsq]
  have ha : i ≫ (q ≫ p) ≫ 𝟙 C = r := by simp [reassoc_of% hiq, ← h]
  refine ⟨slice (q ≫ p), map q (𝟙 C) (by simp), map s (𝟙 C) hb, map i (𝟙 C) ha, key hs hb,
    key hi ha, ?_, ?_, ?_⟩
  · simp [map_comp, hsq]
  · simp [map_comp, hiq]
  · rw [map_π, map_π]

/-- **Restriction of cones along a map whose opposite is final is an equivalence on mapping
spaces**. If the opposite of `f : K ⟶ L` is final, for a diagram `p : L ⟶ C` and quasicategories
`L` and `C`, restriction of cones `C_{/p} ⟶ C_{/f ≫ p}` along `f` induces a weak homotopy
equivalence on the fibres over every vertex of `C`. It is dual to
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
    ← isTerminalVertex_app_iff_of_rlp_monomorphisms hb, ← NatTrans.comp_app_apply, hmb]
  rfl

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

variable [Quasicategory L] [Quasicategory C] {x : L _⦋0⦌}

/-- For a terminal vertex `x` of a quasicategory `L`, a cocone under a diagram `p : L ⟶ C` in a
quasicategory is a colimit cocone exactly when its edge at `x` is an equivalence. -/
theorem isColimit_iff_isEquivalence_edge (hx : L.IsTerminalVertex x) {p : L ⟶ C}
    (c : (coslice p) _⦋0⦌) : coslice.IsColimit p c ↔ (coslice.edge c x).IsEquivalence := by
  rw [← coslice.isColimit_map_iff_of_isFinal hx.isFinal_const rfl,
    coslice.isColimit_map_const_iff_isEquivalence_edge]

end IsTerminalVertex

/-- For an initial vertex `x` of a quasicategory `L`, a cone over a diagram `p : L ⟶ C` in a
quasicategory is a limit cone exactly when its edge at `x` is an equivalence. -/
theorem IsInitialVertex.isLimit_iff_isEquivalence_edge [Quasicategory L] [Quasicategory C]
    {x : L _⦋0⦌} (hx : L.IsInitialVertex x) {p : L ⟶ C} (c : (slice p) _⦋0⦌) :
    slice.IsLimit p c ↔ (slice.edge c x).IsEquivalence := by
  have hf : IsFinal (opFunctor.map (const x : Δ[0] ⟶ L)) := by
    -- The opposite of the inclusion of `x` is the inclusion of the terminal vertex `x` of `Lᵒᵖ`.
    have e : opFunctor.map (const x : Δ[0] ⟶ L) =
        (stdSimplex.opIso ⦋0⦌).hom ≫ const (opObjEquiv.symm x) := by
      rw [← Iso.inv_comp_eq, ← yonedaEquiv_symm_zero, ← yonedaEquiv_symm_zero,
        stdSimplex.opIso_inv_comp_opFunctor_map_yonedaEquiv_symm]
    rw [e, isFinal_precomp_iff_of_rlp_monomorphisms (rlp_of_isIso _ _)]
    exact ((isInitialVertex_iff_isTerminalVertex_op x).1 hx).isFinal_const
  rw [← slice.isLimit_map_iff_of_isFinal_op hf rfl, slice.isLimit_map_const_iff_isEquivalence_edge]

namespace stdSimplex

/-- The identity of `Δ[1]` has a colimit cocone. -/
lemma exists_isColimit_id_one : ∃ c, coslice.IsColimit (𝟙 (Δ[1] : SSet.{u})) c :=
  (coslice.exists_isColimit_iff_of_isFinal (isFinal_const_last 1) (by simp)).1
    (coslice.exists_isColimit_const (obj₀Equiv.symm (Fin.last 1)))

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

end stdSimplex

end SSet
