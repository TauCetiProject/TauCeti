/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Subfunctor.Basic
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.BeilinsonDrinfeld.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.ModificationChain.Glue

/-!
# Factorization of Beilinson–Drinfeld Grassmannians over disjoint legs

Let `f : X ⟶ B` be separated and let `p : I → Fin k` be a partition of a finite set `I` into `k`
blocks. Let `x : I → X(T)` be legs, and let `ι : J → I` be a map such that the graph of each leg
`x_i` with `i` in the image of `ι` is disjoint from the graphs of the legs `x_i` with `i` outside
the image. A point `a` of the Beilinson–Drinfeld Grassmannian with legs `x` then has a restriction
`a.restrictLegs ι` to the legs `x ∘ ι`: it agrees with `a` away from the graphs of the other legs,
and with the trivial chain away from the graphs of the legs `x_{ι j}`.

For `I = I₁ ⊕ I₂` the restrictions to `I₁` and `I₂` identify the part of the Grassmannian for `I`
where the legs indexed by `I₁` are disjoint from those indexed by `I₂` with the corresponding part
of the product of the Grassmannians for `I₁` and `I₂`. This is the factorization property
(`bdGrassmannianFactorization`). It is compatible with refinement, since restricting to fewer legs
in two stages is restricting once (`BDGrassmannian.Point.restrictLegs_restrictLegs`).

Smoothness of `f` is not used.

## Main declarations

* `TauCeti.AlgebraicGeometry.BDGrassmannian.LegsIsolated`: some of the legs are disjoint from the
  others;
* `TauCeti.AlgebraicGeometry.BDGrassmannian.Point.AgreeOver`: agreement of two points, possibly with
  different legs, over an open subscheme of `T ×_B X`;
* `TauCeti.AlgebraicGeometry.BDGrassmannian.Point.restrictLegs`: restriction to isolated legs;
* `TauCeti.AlgebraicGeometry.BDGrassmannian.Point.factorizationEquiv`,
  `TauCeti.AlgebraicGeometry.bdGrassmannianFactorization`: the factorization, for points and as an
  isomorphism of functors.

## References

* A. Beilinson, V. Drinfeld, *Quantization of Hitchin's integrable system and Hecke eigensheaves*,
  Section 5.3.
* X. Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
  Section 3.
-/

public section

open CategoryTheory Limits Opposite

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe w w' w'' u

noncomputable section

namespace BDGrassmannian

variable {B X : Scheme.{u}} {f : X ⟶ B} {I : Type w} {J : Type w'} {K : Type w''}
  {k n : ℕ} {T T' : Over B}

section Legs

/-- The legs `x_i` with `i ∈ s` are **isolated** from the other legs if their graphs are disjoint
from the graphs of the legs `x_i` with `i ∉ s`. -/
def LegsIsolated (s : Set I) (x : I → (T ⟶ Over.mk f)) : Prop :=
  ∀ i ∈ s, ∀ i' ∉ s, Disjoint (Set.range (graphSection (x i))) (Set.range (graphSection (x i')))

lemma legsIsolated_iff {s : Set I} {x : I → (T ⟶ Over.mk f)} :
    LegsIsolated s x ↔ ∀ i ∈ s, ∀ i' ∉ s,
      Disjoint (Set.range (graphSection (x i))) (Set.range (graphSection (x i'))) := Iff.rfl

@[simp] lemma legsIsolated_compl_iff {s : Set I} {x : I → (T ⟶ Over.mk f)} :
    LegsIsolated sᶜ x ↔ LegsIsolated s x := by
  simp only [legsIsolated_iff, Set.mem_compl_iff, not_not]
  exact ⟨fun h i hi i' hi' ↦ (h i' hi' i hi).symm, fun h i hi i' hi' ↦ (h i' hi' i hi).symm⟩

/-- In a disjoint union, the first legs are isolated if and only if the second ones are. -/
lemma legsIsolated_range_inr_iff {x : I ⊕ J → (T ⟶ Over.mk f)} :
    LegsIsolated (Set.range Sum.inr) x ↔ LegsIsolated (Set.range Sum.inl) x := by
  rw [← Set.compl_range_inl, legsIsolated_compl_iff]

/-- Isolated legs remain isolated after base change in `T`. -/
lemma LegsIsolated.comp {s : Set I} {x : I → (T ⟶ Over.mk f)} (h : LegsIsolated s x)
    (φ : T' ⟶ T) : LegsIsolated s fun i ↦ φ ≫ x i := by
  have hφ (i : I) (t) : baseChangeMap f φ (graphSection (φ ≫ x i) t) ∈
      Set.range (graphSection (x i)) :=
    ⟨φ.left t, by rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply,
      graphSection_comp_baseChangeMap]⟩
  refine fun i hi i' hi' ↦ Set.disjoint_left.mpr ?_
  rintro _ ⟨t, rfl⟩ ⟨t', ht'⟩
  exact Set.disjoint_left.mp (h i hi i' hi') (hφ i t) (ht' ▸ hφ i' t')

/-- Isolated legs among isolated legs are isolated among all legs. -/
lemma LegsIsolated.range_comp {ι : J → I} {κ : K → J} {x : I → (T ⟶ Over.mk f)}
    (h : LegsIsolated (Set.range ι) x) (h' : LegsIsolated (Set.range κ) (x ∘ ι)) :
    LegsIsolated (Set.range (ι ∘ κ)) x := by
  rintro _ ⟨l, rfl⟩ i hi
  by_cases hi' : i ∈ Set.range ι
  · obtain ⟨j, rfl⟩ := hi'
    exact h' (κ l) ⟨l, rfl⟩ j fun ⟨l', hl'⟩ ↦ hi ⟨l', congrArg ι hl'⟩
  · exact h _ ⟨κ l, rfl⟩ i hi'

variable [Fintype I]

open Classical in
/-- The complement in `T ×_B X` of the graphs of the legs `x_i` with `i ∈ s`. If `f` is not
separated, the graphs are replaced by the supports of their ideal sheaves, as in `legsCompl`. -/
def graphsCompl (s : Set I) (x : I → (T ⟶ Over.mk f)) : (pullback T.hom f).Opens :=
  legsCompl (fun i ↦ if i ∈ s then (0 : Fin 2) else 1) x 0

lemma mem_graphsCompl_iff_notMem_support {s : Set I} {x : I → (T ⟶ Over.mk f)}
    {z : ↥(pullback T.hom f)} :
    z ∈ graphsCompl s x ↔ ∀ i ∈ s, z ∉ (graphSection (x i)).ker.support := by
  simp [graphsCompl, mem_legsCompl_iff_notMem_support]

@[simp] lemma mem_graphsCompl_iff [IsSeparated f] {s : Set I} {x : I → (T ⟶ Over.mk f)}
    {z : ↥(pullback T.hom f)} :
    z ∈ graphsCompl s x ↔ ∀ i ∈ s, z ∉ Set.range (graphSection (x i)) := by
  simp [graphsCompl]

/-- Away from the graphs of all legs, every modification is defined. -/
lemma graphsCompl_inf_le_legsCompl (p : I → Fin k) (s : Set I) (x : I → (T ⟶ Over.mk f))
    (j : Fin k) : graphsCompl sᶜ x ⊓ graphsCompl s x ≤ legsCompl p x j := fun z hz ↦ by
  simp only [TopologicalSpace.Opens.mem_inf, mem_graphsCompl_iff_notMem_support] at hz
  exact mem_legsCompl_iff_notMem_support.mpr fun i _ ↦ (em (i ∈ s)).elim (hz.2 i) (hz.1 i)

/-- Away from the graphs of the legs `x_{ι j}`, all modifications at these legs are defined. -/
lemma graphsCompl_range_le_legsCompl [Fintype J] (p : J → Fin k) (ι : J → I)
    (x : I → (T ⟶ Over.mk f)) (j : Fin k) :
    graphsCompl (Set.range ι) x ≤ legsCompl p (x ∘ ι) j := fun _ hz ↦
  mem_legsCompl_iff_notMem_support.mpr fun i _ ↦
    mem_graphsCompl_iff_notMem_support.mp hz (ι i) ⟨i, rfl⟩

/-- Away from the graphs of the other legs, the converse of `legsCompl_le_legsCompl_comp` holds. -/
lemma graphsCompl_inf_legsCompl_comp_le [Fintype J] (p : I → Fin k) (ι : J → I)
    (x : I → (T ⟶ Over.mk f)) (j : Fin k) :
    graphsCompl (Set.range ι)ᶜ x ⊓ legsCompl (p ∘ ι) (x ∘ ι) j ≤ legsCompl p x j := fun z hz ↦ by
  simp only [TopologicalSpace.Opens.mem_inf, mem_graphsCompl_iff_notMem_support,
    mem_legsCompl_iff_notMem_support] at hz
  refine mem_legsCompl_iff_notMem_support.mpr fun i hi ↦ ?_
  by_cases h : i ∈ Set.range ι
  · obtain ⟨i, rfl⟩ := h
    exact hz.2 i hi
  · exact hz.1 i h

/-- The complement of the graphs commutes with base change in `T`. -/
lemma graphsCompl_comp [IsSeparated f] (s : Set I) (φ : T' ⟶ T) (x : I → (T ⟶ Over.mk f)) :
    graphsCompl s (fun i ↦ φ ≫ x i) = baseChangeMap f φ ⁻¹ᵁ graphsCompl s x :=
  legsCompl_comp _ φ x 0

/-- If the legs indexed by `s` are isolated, the complement of their graphs and the complement of
the other graphs cover `T ×_B X`. -/
lemma LegsIsolated.graphsCompl_sup_eq_top [IsSeparated f] {s : Set I} {x : I → (T ⟶ Over.mk f)}
    (h : LegsIsolated s x) : graphsCompl sᶜ x ⊔ graphsCompl s x = ⊤ := by
  refine top_le_iff.mp fun z _ ↦ ?_
  by_contra hz
  simp only [TopologicalSpace.Opens.mem_sup, mem_graphsCompl_iff, not_or, not_forall, not_not] at hz
  obtain ⟨⟨i', hi', h'⟩, i, hi, hz⟩ := hz
  exact Set.disjoint_left.mp (h i hi i' hi') hz h'

end Legs

section AgreeOver

variable [Fintype I] [Fintype J] [Fintype K] {p : I → Fin k} {q : J → Fin k} {r : K → Fin k}

/-- Two points of Beilinson–Drinfeld Grassmannians, possibly with different legs, **agree over** an
open `V` of `T ×_B X` if their framed chains are isomorphic over `V`. -/
def Point.AgreeOver (V : (pullback T.hom f).Opens) (a : Point f p n T) (b : Point f q n T) :
    Prop :=
  a.lift (fun _ C ↦ b.lift (fun _ D ↦ Nonempty (FramedModificationChain.IsoOver V C D))
    fun _ _ _ ⟨e⟩ ↦ propext
      ⟨fun ⟨d⟩ ↦ ⟨d.trans (.ofIso e V) fun _ ↦ inf_le_right⟩,
        fun ⟨d⟩ ↦ ⟨d.trans (.ofIso e.symm V) fun _ ↦ inf_le_right⟩⟩)
    fun _ C C' ⟨e⟩ ↦ by
      obtain ⟨y, D, rfl⟩ := b.exists_mk_eq
      simp only [Point.lift_mk, eq_iff_iff]
      exact ⟨fun ⟨d⟩ ↦ ⟨.trans (.ofIso e.symm V) d fun _ ↦ inf_le_left.trans inf_le_right⟩,
        fun ⟨d⟩ ↦ ⟨.trans (.ofIso e V) d fun _ ↦ inf_le_left.trans inf_le_right⟩⟩

variable {V V' : (pullback T.hom f).Opens} {a : Point f p n T} {b : Point f q n T}
  {c : Point f r n T}

@[simp] lemma Point.agreeOver_mk_iff {x : I → (T ⟶ Over.mk f)} {y : J → (T ⟶ Over.mk f)}
    {C : FramedModificationChain n (legsCompl p x)}
    {D : FramedModificationChain n (legsCompl q y)} :
    (Point.mk x C).AgreeOver V (Point.mk y D) ↔
      Nonempty (FramedModificationChain.IsoOver V C D) := by
  rw [AgreeOver, lift_mk, lift_mk]

@[refl] lemma Point.AgreeOver.refl (V : (pullback T.hom f).Opens) (a : Point f p n T) :
    a.AgreeOver V a := by
  obtain ⟨x, C, rfl⟩ := a.exists_mk_eq
  exact agreeOver_mk_iff.mpr ⟨.ofIso (Iso.refl C) V⟩

@[symm] lemma Point.AgreeOver.symm (h : a.AgreeOver V b) : b.AgreeOver V a := by
  obtain ⟨x, C, rfl⟩ := a.exists_mk_eq
  obtain ⟨y, D, rfl⟩ := b.exists_mk_eq
  obtain ⟨e⟩ := agreeOver_mk_iff.mp h
  exact agreeOver_mk_iff.mpr ⟨e.symm⟩

/-- Agreement over `V` is transitive if over `V` the modifications of the middle point are defined
wherever those of the outer points are. -/
lemma Point.AgreeOver.trans (h : a.AgreeOver V b) (h' : b.AgreeOver V c)
    (hb : ∀ j, V ⊓ legsCompl p a.legs j ⊓ legsCompl r c.legs j ≤ legsCompl q b.legs j) :
    a.AgreeOver V c := by
  obtain ⟨x, C, rfl⟩ := a.exists_mk_eq
  obtain ⟨y, D, rfl⟩ := b.exists_mk_eq
  obtain ⟨z, E, rfl⟩ := c.exists_mk_eq
  obtain ⟨e⟩ := agreeOver_mk_iff.mp h
  obtain ⟨e'⟩ := agreeOver_mk_iff.mp h'
  simp only [legs_mk] at hb
  exact agreeOver_mk_iff.mpr ⟨e.trans e' hb⟩

lemma Point.AgreeOver.mono (h : a.AgreeOver V b) (hV : V' ≤ V) : a.AgreeOver V' b := by
  obtain ⟨x, C, rfl⟩ := a.exists_mk_eq
  obtain ⟨y, D, rfl⟩ := b.exists_mk_eq
  obtain ⟨e⟩ := agreeOver_mk_iff.mp h
  exact agreeOver_mk_iff.mpr ⟨e.mono hV⟩

/-- Agreement is preserved by pullback of points. -/
lemma Point.AgreeOver.map [IsSeparated f] (h : a.AgreeOver V b) (φ : T' ⟶ T) :
    (a.map φ).AgreeOver (baseChangeMap f φ ⁻¹ᵁ V) (b.map φ) := by
  obtain ⟨x, C, rfl⟩ := a.exists_mk_eq
  obtain ⟨y, D, rfl⟩ := b.exists_mk_eq
  obtain ⟨e⟩ := agreeOver_mk_iff.mp h
  rw [map_mk, map_mk, baseChange_def, baseChange_def]
  exact agreeOver_mk_iff.mpr ⟨e.pullback _ _ _⟩

/-- Any two points agree over an open which meets none of the graphs of their legs, because both
framed chains are trivial there. -/
lemma Point.agreeOver_of_le (ha : ∀ j, V ≤ legsCompl p a.legs j)
    (hb : ∀ j, V ≤ legsCompl q b.legs j) : a.AgreeOver V b := by
  obtain ⟨x, C, rfl⟩ := a.exists_mk_eq
  obtain ⟨y, D, rfl⟩ := b.exists_mk_eq
  rw [legs_mk] at ha hb
  exact agreeOver_mk_iff.mpr (FramedModificationChain.nonempty_isoOver_of_le ha hb C D)

/-- Two unit points agree over every open, whatever their legs are. -/
lemma Point.agreeOver_unit (V : (pullback T.hom f).Opens) (x : I → (T ⟶ Over.mk f))
    (y : J → (T ⟶ Over.mk f)) : (Point.unit p n x).AgreeOver V (Point.unit q n y) := by
  rw [unit_eq_mk, unit_eq_mk]
  exact agreeOver_mk_iff.mpr (FramedModificationChain.nonempty_isoOver_trivial V)

/-- A point agrees over every open with the point obtained from it by repeating legs. -/
lemma Point.agreeOver_reindex (V : (pullback T.hom f).Opens) (a : Point f p n T) {ι : J → I}
    (hι : ι.Surjective) : a.AgreeOver V (a.reindex hι) := by
  obtain ⟨x, C, rfl⟩ := a.exists_mk_eq
  rw [reindex_mk]
  exact agreeOver_mk_iff.mpr (FramedModificationChain.nonempty_isoOver_restrict V C _)

/-- Points with the same legs which agree over two opens covering `T ×_B X` are equal, if no graph
of a leg meets the intersection of the two opens. -/
theorem Point.eq_of_agreeOver {a b : Point f p n T} (hab : a.legs = b.legs) (hV : V ⊔ V' = ⊤)
    (hU : ∀ j, V ⊓ V' ≤ legsCompl p a.legs j) (h : a.AgreeOver V b) (h' : a.AgreeOver V' b) :
    a = b := by
  obtain ⟨x, C, rfl⟩ := a.exists_mk_eq
  obtain ⟨y, D, rfl⟩ := b.exists_mk_eq
  obtain rfl : x = y := by simpa using hab
  rw [legs_mk] at hU
  obtain ⟨e⟩ := agreeOver_mk_iff.mp h
  obtain ⟨e'⟩ := agreeOver_mk_iff.mp h'
  exact mk_eq_mk_iff_nonempty_iso.mpr (FramedModificationChain.nonempty_iso_of_isoOver hV hU e e')

/-- **Gluing of points.** Let `V` and `V'` cover `T ×_B X`, and let `x` be legs whose graphs do not
meet `V ⊓ V'`. If the legs of `a` meet `V` only in the legs `x`, block by block, and those of `b`
meet `V'` only in the legs `x`, there is a point with legs `x` which agrees with `a` over `V` and
with `b` over `V'`. -/
theorem Point.exists_agreeOver (hV : V ⊔ V' = ⊤) (x : K → (T ⟶ Over.mk f))
    (hU : ∀ j, V ⊓ V' ≤ legsCompl r x j) (ha : ∀ j, V ⊓ legsCompl r x j ≤ legsCompl p a.legs j)
    (hb : ∀ j, V' ⊓ legsCompl r x j ≤ legsCompl q b.legs j) :
    ∃ c : Point f r n T, c.legs = x ∧ a.AgreeOver V c ∧ b.AgreeOver V' c := by
  obtain ⟨y, C, rfl⟩ := a.exists_mk_eq
  obtain ⟨z, D, rfl⟩ := b.exists_mk_eq
  rw [legs_mk] at ha hb
  obtain ⟨G, ⟨e⟩, ⟨e'⟩⟩ := FramedModificationChain.exists_glue hV hU ha hb C D
  exact ⟨.mk x G, legs_mk x G, agreeOver_mk_iff.mpr ⟨e.symm⟩, agreeOver_mk_iff.mpr ⟨e'.symm⟩⟩

end AgreeOver

section RestrictLegs

variable [Fintype I] [Fintype J] {p : I → Fin k}

variable [IsSeparated f]

/-- If the legs `x_{ι j}` of a point `a` are isolated from the other legs, there is exactly one
point with legs `x_{ι j}` which agrees with `a` away from the graphs of the other legs. -/
theorem Point.existsUnique_agreeOver (a : Point f p n T) (ι : J → I)
    (h : LegsIsolated (Set.range ι) a.legs) :
    ∃! b : Point f (p ∘ ι) n T, b.legs = a.legs ∘ ι ∧
      a.AgreeOver (graphsCompl (Set.range ι)ᶜ a.legs) b := by
  have hU := graphsCompl_range_le_legsCompl (p ∘ ι) ι a.legs
  have hA := graphsCompl_inf_legsCompl_comp_le p ι a.legs
  refine existsUnique_of_exists_of_unique ?_ ?_
  · obtain ⟨b, hb, hab, -⟩ := Point.exists_agreeOver (r := p ∘ ι) (a := a)
      (b := Point.unit (p ∘ ι) n (a.legs ∘ ι)) h.graphsCompl_sup_eq_top (a.legs ∘ ι)
      (fun j ↦ inf_le_right.trans (hU j)) hA
      fun _ ↦ by rw [legs_unit]; exact inf_le_right
    exact ⟨b, hb, hab⟩
  · rintro b b' ⟨hb, hab⟩ ⟨hb', hab'⟩
    rw [← hb] at hU hA
    refine eq_of_agreeOver (hb.trans hb'.symm) h.graphsCompl_sup_eq_top
      (fun j ↦ inf_le_right.trans (hU j)) (hab.symm.trans hab' fun j ↦ inf_le_left.trans (hA j))
      (agreeOver_of_le hU ?_)
    rwa [hb'.trans hb.symm]

/-- **Restriction to isolated legs.** If the graphs of the legs `x_{ι j}` of `a` are disjoint from
those of the other legs, this is the point with legs `x_{ι j}` whose framed chain is the one of `a`
away from the graphs of the other legs. -/
def Point.restrictLegs (a : Point f p n T) (ι : J → I) (h : LegsIsolated (Set.range ι) a.legs) :
    Point f (p ∘ ι) n T :=
  (a.existsUnique_agreeOver ι h).choose

@[simp] lemma Point.legs_restrictLegs (a : Point f p n T) (ι : J → I)
    (h : LegsIsolated (Set.range ι) a.legs) : (a.restrictLegs ι h).legs = a.legs ∘ ι :=
  (a.existsUnique_agreeOver ι h).choose_spec.1.1

/-- The restriction of a point `a` to isolated legs agrees with `a` away from the other legs. -/
lemma Point.agreeOver_restrictLegs (a : Point f p n T) (ι : J → I)
    (h : LegsIsolated (Set.range ι) a.legs) :
    a.AgreeOver (graphsCompl (Set.range ι)ᶜ a.legs) (a.restrictLegs ι h) :=
  (a.existsUnique_agreeOver ι h).choose_spec.1.2

/-- The characterization of the restriction to isolated legs. -/
lemma Point.restrictLegs_eq_iff {a : Point f p n T} {ι : J → I}
    {h : LegsIsolated (Set.range ι) a.legs} {b : Point f (p ∘ ι) n T} :
    a.restrictLegs ι h = b ↔
      b.legs = a.legs ∘ ι ∧ a.AgreeOver (graphsCompl (Set.range ι)ᶜ a.legs) b :=
  ⟨by rintro rfl; exact ⟨a.legs_restrictLegs ι h, a.agreeOver_restrictLegs ι h⟩,
    fun hb ↦ ((a.existsUnique_agreeOver ι h).choose_spec.2 b hb).symm⟩

/-- Restriction to isolated legs commutes with pullback of points. -/
lemma Point.map_restrictLegs (a : Point f p n T) (ι : J → I)
    (h : LegsIsolated (Set.range ι) a.legs) (φ : T' ⟶ T) :
    (a.restrictLegs ι h).map φ = (a.map φ).restrictLegs ι (by simpa using h.comp φ) := by
  refine (restrictLegs_eq_iff.mpr ⟨?_, ?_⟩).symm
  · simp only [legs_map, legs_restrictLegs]
    -- Both families of legs are `j ↦ φ ≫ x_{ι j}` by definition.
    rfl
  · rw [legs_map, graphsCompl_comp]
    exact (a.agreeOver_restrictLegs ι h).map φ

/-- The restriction of the unit point to isolated legs is the unit point. -/
@[simp] lemma Point.restrictLegs_unit (x : I → (T ⟶ Over.mk f)) (ι : J → I)
    (h : LegsIsolated (Set.range ι) (Point.unit p n x).legs) :
    (Point.unit p n x).restrictLegs ι h = Point.unit (p ∘ ι) n (x ∘ ι) :=
  restrictLegs_eq_iff.mpr ⟨by simp, agreeOver_unit _ _ _⟩

/-- If every leg occurs among the `x_{ι j}`, restriction to these legs only repeats legs. -/
lemma Point.restrictLegs_eq_reindex (a : Point f p n T) {ι : J → I} (hι : ι.Surjective)
    (h : LegsIsolated (Set.range ι) a.legs) : a.restrictLegs ι h = a.reindex hι :=
  restrictLegs_eq_iff.mpr ⟨a.legs_reindex hι, a.agreeOver_reindex _ hι⟩

/-- Restriction to all legs does nothing. -/
@[simp] lemma Point.restrictLegs_id (a : Point f p n T) (h : LegsIsolated (Set.range id) a.legs) :
    (a.restrictLegs id h : Point f (p ∘ id) n T) = a :=
  (a.restrictLegs_eq_reindex Function.surjective_id h).trans a.reindex_id

/-- Restricting to isolated legs in two stages is restricting once. -/
@[simp] lemma Point.restrictLegs_restrictLegs [Fintype K] (a : Point f p n T) (ι : J → I)
    (h : LegsIsolated (Set.range ι) a.legs) (κ : K → J)
    (h' : LegsIsolated (Set.range κ) (a.restrictLegs ι h).legs) :
    (a.restrictLegs ι h).restrictLegs κ h' =
      a.restrictLegs (ι ∘ κ) (h.range_comp (by simpa using h')) := by
  refine ((restrictLegs_eq_iff (a := a) (ι := ι ∘ κ)).mpr
    ⟨(legs_restrictLegs (a.restrictLegs ι h) κ h').trans congr($(legs_restrictLegs a ι h) ∘ κ),
      ?_⟩).symm
  have h₁ := a.agreeOver_restrictLegs ι h
  have h₂ := (a.restrictLegs ι h).agreeOver_restrictLegs κ h'
  refine (h₁.mono fun z hz ↦ ?_).trans (h₂.mono fun z hz ↦ ?_) fun j ↦ ?_
  · rw [mem_graphsCompl_iff] at hz ⊢
    exact fun i hi ↦ hz i fun ⟨l, hl⟩ ↦ hi ⟨κ l, hl⟩
  · rw [mem_graphsCompl_iff] at hz ⊢
    rw [legs_restrictLegs] at h' ⊢
    rintro j hj hj'
    -- If `ι j` is one of the legs `ι (κ l)`, its graph is disjoint from itself, hence empty.
    by_cases hl : ι j ∈ Set.range (ι ∘ κ)
    · obtain ⟨l, hl⟩ := hl
      exact Set.disjoint_left.mp (h' (κ l) ⟨l, rfl⟩ j hj)
        (by simpa only [Function.comp_apply, ← hl] using hj') hj'
    · exact hz _ hl hj'
  · refine inf_le_left.trans (inf_le_right.trans ?_)
    rw [legs_restrictLegs]
    exact legsCompl_le_legsCompl_comp p ι a.legs j

end RestrictLegs

section Factorization

variable [Fintype I] [Fintype J] [IsSeparated f] {p : I ⊕ J → Fin k}

/-- **Factorization for points.** If the legs of `b` are disjoint from those of `c`, there is
exactly one point with mutually disjoint first and second legs whose restrictions to them are `b`
and `c`. -/
theorem Point.existsUnique_restrictLegs_eq (b : Point f (p ∘ Sum.inl) n T)
    (c : Point f (p ∘ Sum.inr) n T)
    (h : LegsIsolated (Set.range Sum.inl) (Sum.elim b.legs c.legs)) :
    ∃! a : {a : Point f p n T // LegsIsolated (Set.range Sum.inl) a.legs},
      a.val.restrictLegs Sum.inl a.property = b ∧
        a.val.restrictLegs Sum.inr (legsIsolated_range_inr_iff.mpr a.property) = c := by
  refine existsUnique_of_exists_of_unique ?_ ?_
  · obtain ⟨a, ha, hab, hac⟩ := exists_agreeOver (r := p) (a := b) (b := c)
      h.graphsCompl_sup_eq_top _ (graphsCompl_inf_le_legsCompl p _ _)
      (fun j ↦ inf_le_right.trans (legsCompl_le_legsCompl_comp p Sum.inl _ j))
      fun j ↦ inf_le_right.trans (legsCompl_le_legsCompl_comp p Sum.inr _ j)
    rw [← ha] at h hab hac
    refine ⟨⟨a, h⟩, restrictLegs_eq_iff.mpr ⟨by simp [ha], hab.symm⟩,
      restrictLegs_eq_iff.mpr ⟨by simp [ha], ?_⟩⟩
    rw [Set.compl_range_inr]
    exact hac.symm
  · rintro ⟨a, ha⟩ ⟨a', ha'⟩ ⟨hb, hc⟩ ⟨hb', hc'⟩
    obtain ⟨hb, hab⟩ := restrictLegs_eq_iff.mp hb
    obtain ⟨hc, hac⟩ := restrictLegs_eq_iff.mp hc
    obtain ⟨hb', hab'⟩ := restrictLegs_eq_iff.mp hb'
    obtain ⟨hc', hac'⟩ := restrictLegs_eq_iff.mp hc'
    have hl : a.legs = a'.legs := by
      rw [← Sum.elim_comp_inl_inr a.legs, ← Sum.elim_comp_inl_inr a'.legs, ← hb, ← hc, hb', hc']
    rw [← hl] at hab' hac'
    rw [Set.compl_range_inr] at hac hac'
    refine Subtype.ext (eq_of_agreeOver hl ha.graphsCompl_sup_eq_top
      (graphsCompl_inf_le_legsCompl p _ _)
      (hab.trans hab'.symm fun j ↦ ?_) (hac.trans hac'.symm fun j ↦ ?_))
    · rw [hb]
      exact inf_le_left.trans (inf_le_right.trans (legsCompl_le_legsCompl_comp p Sum.inl _ j))
    · rw [hc]
      exact inf_le_left.trans (inf_le_right.trans (legsCompl_le_legsCompl_comp p Sum.inr _ j))

variable (f n T p) in
/-- **Factorization for points**: a point whose legs indexed by `I` are disjoint from those indexed
by `J` is the same as a pair consisting of its restrictions to `I` and to `J`. -/
def Point.factorizationEquiv :
    {a : Point f p n T // LegsIsolated (Set.range Sum.inl) a.legs} ≃
      {b : Point f (p ∘ Sum.inl) n T × Point f (p ∘ Sum.inr) n T //
        LegsIsolated (Set.range Sum.inl) (Sum.elim b.fst.legs b.snd.legs)} :=
  .ofBijective (fun a ↦
      ⟨(a.val.restrictLegs Sum.inl a.property,
        a.val.restrictLegs Sum.inr (legsIsolated_range_inr_iff.mpr a.property)),
        by simpa using a.property⟩)
    ((Function.bijective_iff_existsUnique _).mpr fun ⟨⟨b, c⟩, h⟩ ↦ by
      simpa only [Subtype.mk.injEq, Prod.mk.injEq] using existsUnique_restrictLegs_eq b c h)

@[simp] lemma Point.factorizationEquiv_apply_fst
    (a : {a : Point f p n T // LegsIsolated (Set.range Sum.inl) a.legs}) :
    (factorizationEquiv f n T p a).val.fst = a.val.restrictLegs Sum.inl a.property := (rfl)

@[simp] lemma Point.factorizationEquiv_apply_snd
    (a : {a : Point f p n T // LegsIsolated (Set.range Sum.inl) a.legs}) :
    (factorizationEquiv f n T p a).val.snd =
      a.val.restrictLegs Sum.inr (legsIsolated_range_inr_iff.mpr a.property) := (rfl)

/-- The point glued from `b` and `c` has the legs of `b` and those of `c`. -/
@[simp] lemma Point.legs_factorizationEquiv_symm_apply
    (b : {b : Point f (p ∘ Sum.inl) n T × Point f (p ∘ Sum.inr) n T //
      LegsIsolated (Set.range Sum.inl) (Sum.elim b.fst.legs b.snd.legs)}) :
    ((factorizationEquiv f n T p).symm b).val.legs = Sum.elim b.val.fst.legs b.val.snd.legs := by
  obtain ⟨a, rfl⟩ := (factorizationEquiv f n T p).surjective b
  simp

/-- The point glued from `b` and `c` restricts to `b` on the legs indexed by `I`. -/
@[simp] lemma Point.restrictLegs_inl_factorizationEquiv_symm_apply
    (b : {b : Point f (p ∘ Sum.inl) n T × Point f (p ∘ Sum.inr) n T //
      LegsIsolated (Set.range Sum.inl) (Sum.elim b.fst.legs b.snd.legs)}) :
    ((factorizationEquiv f n T p).symm b).val.restrictLegs Sum.inl
      ((factorizationEquiv f n T p).symm b).property = b.val.fst := by
  rw [← factorizationEquiv_apply_fst, Equiv.apply_symm_apply]

/-- The point glued from `b` and `c` restricts to `c` on the legs indexed by `J`. -/
@[simp] lemma Point.restrictLegs_inr_factorizationEquiv_symm_apply
    (b : {b : Point f (p ∘ Sum.inl) n T × Point f (p ∘ Sum.inr) n T //
      LegsIsolated (Set.range Sum.inl) (Sum.elim b.fst.legs b.snd.legs)}) :
    ((factorizationEquiv f n T p).symm b).val.restrictLegs Sum.inr
      (legsIsolated_range_inr_iff.mpr ((factorizationEquiv f n T p).symm b).property) =
        b.val.snd := by
  rw [← factorizationEquiv_apply_snd, Equiv.apply_symm_apply]

end Factorization

end BDGrassmannian

section Functor

open BDGrassmannian

variable {B X : Scheme.{u}} (f : X ⟶ B) [IsSeparated f] {I J : Type w} [Fintype I] [Fintype J]
  {k : ℕ} (p : I ⊕ J → Fin k) (n : ℕ)

/-- The part of the Beilinson–Drinfeld Grassmannian for `I ⊕ J` where the legs indexed by `I` are
disjoint from those indexed by `J`. -/
@[expose, simps]
def bdGrassmannianDisjoint : Subfunctor (bdGrassmannian f p n) where
  obj _ := {a | LegsIsolated (Set.range Sum.inl) a.legs}
  -- The legs of the pulled-back point are the composites with `φ`, by definition of the functor.
  map φ a ha := (congrArg (LegsIsolated _) (Point.legs_map φ.unop a)).mpr (ha.comp φ.unop)

/-- The part of the product of the Beilinson–Drinfeld Grassmannians for `I` and `J` where the legs
of the first point are disjoint from those of the second. -/
@[expose, simps]
def bdGrassmannianProdDisjoint : Subfunctor (FunctorToTypes.prod
    (bdGrassmannian f (p ∘ Sum.inl) n) (bdGrassmannian f (p ∘ Sum.inr) n)) where
  obj _ := {b | LegsIsolated (Set.range Sum.inl) (Sum.elim b.fst.legs b.snd.legs)}
  map φ b hb := by
    refine (congrArg (LegsIsolated _) (funext fun i ↦ ?_)).mpr (hb.comp φ.unop)
    -- The two components of the pulled-back pair are the pulled-back points, by definition.
    exact i.casesOn (congrFun (Point.legs_map φ.unop b.fst))
      (congrFun (Point.legs_map φ.unop b.snd))

/-- **Factorization of Beilinson–Drinfeld Grassmannians.** Where the legs indexed by `I` are
disjoint from those indexed by `J`, the Grassmannian for `I ⊕ J` is the product of those for `I` and
`J`, by the restrictions of points to `I` and to `J`. -/
def bdGrassmannianFactorization :
    (bdGrassmannianDisjoint f p n).toFunctor ≅ (bdGrassmannianProdDisjoint f p n).toFunctor :=
  NatIso.ofComponents (fun T ↦ (Point.factorizationEquiv f n T.unop p).toIso) fun {T T'} φ ↦ by
    ext a
    -- By definition both functors act by `Point.map`, on the point and on the two components.
    exact Subtype.ext (Prod.ext (Point.map_restrictLegs a.val Sum.inl a.property φ.unop).symm
      (Point.map_restrictLegs a.val Sum.inr (legsIsolated_range_inr_iff.mpr a.property)
        φ.unop).symm)

@[simp] lemma bdGrassmannianFactorization_hom_app (T : (Over B)ᵒᵖ) :
    (bdGrassmannianFactorization f p n).hom.app T =
      TypeCat.ofHom (Point.factorizationEquiv f n T.unop p) := (rfl)

@[simp] lemma bdGrassmannianFactorization_inv_app (T : (Over B)ᵒᵖ) :
    (bdGrassmannianFactorization f p n).inv.app T =
      TypeCat.ofHom (Point.factorizationEquiv f n T.unop p).symm := (rfl)

end Functor
end
end TauCeti.AlgebraicGeometry
