/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kimi K3, Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.Algebra.DirectSum.Module

/-!
# Homogeneous piece projections on an internally decomposed module

For a family of submodules with a direct-sum decomposition, `TauCeti.homogeneousProj` is the linear
projection `M →ₗ[R] ℳ η` onto the `η`-th homogeneous piece, and `TauCeti.homogeneousComponent`
composes it with the submodule inclusion to give an endomorphism of the ambient module. These
projections are idempotent and pairwise orthogonal, acting as the identity on their own piece and as
zero on every other piece. A homogeneous substructure not contained in an additive submonoid
contains a homogeneous element outside that submonoid. We also record the subtype-valued evaluations
`TauCeti.decompose_apply_of_mem_same` and `TauCeti.decompose_apply_of_mem_ne` of
`DirectSum.decompose` for any `AddSubmonoidClass` decomposition.

Adapted from `yuma-mizuno-lean/Mei`, commit
`bac6f02d25746bc1c2ec808601d4e9284911c475` (Apache 2.0),
`Mei/Algebra/DirectSum/Component.lean`.

Conversely, the ranges of pairwise orthogonal endomorphisms adding up to the identity, which are
then idempotent, form an internal direct sum (`TauCeti.DirectSum.isInternal_range_of_sum_eq`).

When a family of homogeneous elements spans the module, each piece is spanned by the members of
the family of its own degree (`TauCeti.span_image_eq_of_span_range_eq_top`).
-/

public noncomputable section

namespace TauCeti

section AddCommMonoid

variable {ι M σ : Type*} [DecidableEq ι] [AddCommMonoid M]
  [SetLike σ M] [AddSubmonoidClass σ M] (ℳ : ι → σ) [DirectSum.Decomposition ℳ]

/-- Evaluating `DirectSum.decompose ℳ` at degree `i` on an element `hx : x ∈ ℳ i` returns the
bundled element `⟨x, hx⟩`. -/
theorem decompose_apply_of_mem_same {i : ι} {x : M} (hx : x ∈ ℳ i) :
    DirectSum.decompose ℳ x i = ⟨x, hx⟩ :=
  Subtype.ext (DirectSum.decompose_of_mem_same ℳ hx)

/-- Evaluating `DirectSum.decompose ℳ` at degree `j` on an element of a distinct piece `ℳ i`
(`i ≠ j`) returns `0` in `ℳ j`. -/
theorem decompose_apply_of_mem_ne {i j : ι} {x : M} (hx : x ∈ ℳ i) (hij : i ≠ j) :
    DirectSum.decompose ℳ x j = 0 :=
  Subtype.ext (DirectSum.decompose_of_mem_ne ℳ hx hij)

end AddCommMonoid

variable {R M ι : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  [DecidableEq ι] (ℳ : ι → Submodule R M) [DirectSum.Decomposition ℳ]

/-- Linear projection onto the `η`-th homogeneous piece of an internal direct-sum decomposition,
sending `a` to `DirectSum.decompose ℳ a η`. -/
def homogeneousProj (η : ι) : M →ₗ[R] ℳ η :=
  (DirectSum.component R ι (fun i => ℳ i) η).comp
    (DirectSum.decomposeLinearEquiv ℳ).toLinearMap

/-- Applying `homogeneousProj` evaluates `DirectSum.decompose` at the selected degree. -/
@[simp]
theorem homogeneousProj_apply (η : ι) (a : M) :
    homogeneousProj ℳ η a = DirectSum.decompose ℳ a η := by
  rw [homogeneousProj, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    DirectSum.decomposeLinearEquiv_apply, ← DirectSum.apply_eq_component]

/-- `homogeneousProj` returns a homogeneous input of its own degree bundled in `ℳ η`. -/
theorem homogeneousProj_apply_of_mem {η : ι} {a : M} (ha : a ∈ ℳ η) :
    homogeneousProj ℳ η a = ⟨a, ha⟩ := by
  rw [homogeneousProj_apply, decompose_apply_of_mem_same ℳ ha]

/-- `homogeneousProj` annihilates homogeneous inputs of any other degree. -/
theorem homogeneousProj_apply_of_mem_ne {i η : ι} {a : M} (ha : a ∈ ℳ i) (h : i ≠ η) :
    homogeneousProj ℳ η a = 0 := by
  rw [homogeneousProj_apply, decompose_apply_of_mem_ne ℳ ha h]

/-- On a homogeneous input of degree `i`, `homogeneousProj ℳ η` is the identity if `i = η` and zero
otherwise. -/
theorem coe_homogeneousProj_apply_of_mem {i η : ι} {a : M} (ha : a ∈ ℳ i) :
    (homogeneousProj ℳ η a : M) = if i = η then a else 0 := by
  split_ifs with h
  · subst h
    rw [homogeneousProj_apply_of_mem ℳ ha]
  · rw [homogeneousProj_apply_of_mem_ne ℳ ha h, Submodule.coe_zero]

/-- `homogeneousProj` is a left inverse to the submodule inclusion `(ℳ η).subtype`. -/
@[simp]
theorem homogeneousProj_comp_subtype (η : ι) :
    (homogeneousProj ℳ η).comp (ℳ η).subtype = LinearMap.id := by
  ext x
  simp [DirectSum.decompose_coe]

/-- Selection of a whole homogeneous piece as an endomorphism of the ambient
module: the `η`-component of the direct-sum decomposition, included back into
`M`. -/
def homogeneousComponent (η : ι) : Module.End R M :=
  (ℳ η).subtype.comp (homogeneousProj ℳ η)

/-- Selecting a piece takes the corresponding component of the decomposition. -/
@[simp]
theorem homogeneousComponent_apply (η : ι) (a : M) :
    homogeneousComponent ℳ η a = (DirectSum.decompose ℳ a η : M) := by
  rw [homogeneousComponent, LinearMap.comp_apply, Submodule.coe_subtype, homogeneousProj_apply]

/-- Every selected output lies in the selected piece. -/
theorem homogeneousComponent_mem (η : ι) (a : M) :
    homogeneousComponent ℳ η a ∈ ℳ η :=
  Subtype.property _

/-- Selection is the identity on its own homogeneous piece. -/
theorem homogeneousComponent_apply_of_mem {η : ι} {a : M} (ha : a ∈ ℳ η) :
    homogeneousComponent ℳ η a = a := by
  rw [homogeneousComponent_apply, DirectSum.decompose_of_mem_same ℳ ha]

/-- A homogeneous piece consists exactly of the fixed points of its projection. -/
theorem mem_iff_homogeneousComponent_apply_eq {η : ι} {a : M} :
    a ∈ ℳ η ↔ homogeneousComponent ℳ η a = a :=
  ⟨homogeneousComponent_apply_of_mem ℳ, fun h ↦ h ▸ homogeneousComponent_mem ℳ η a⟩

/-- Two elements agree if all their homogeneous components agree. -/
theorem homogeneousComponent_ext {x y : M}
    (h : ∀ i, homogeneousComponent ℳ i x = homogeneousComponent ℳ i y) : x = y := by
  apply (DirectSum.decompose ℳ).injective
  exact DFinsupp.ext fun i ↦ Subtype.ext (by simpa only [homogeneousComponent_apply] using h i)

/-- A homogeneous input of a different piece is annihilated by the selection. -/
theorem homogeneousComponent_apply_of_mem_ne {i η : ι} {a : M} (ha : a ∈ ℳ i)
    (h : i ≠ η) :
    homogeneousComponent ℳ η a = 0 := by
  rw [homogeneousComponent_apply, DirectSum.decompose_of_mem_ne ℳ ha h]

/-- The degree-`η` component of a sum of homogeneous submodules belongs to any submodule
containing the summands of degree `η`. -/
theorem homogeneousComponent_mem_of_mem_iSup {κ : Sort*} (d : κ → ι)
    {S : κ → Submodule R M} (hS : ∀ k, S k ≤ ℳ (d k)) {η : ι} {T : Submodule R M}
    (hT : ∀ k, d k = η → S k ≤ T) {x : M} (hx : x ∈ ⨆ k, S k) :
    homogeneousComponent ℳ η x ∈ T := by
  have hle : (⨆ k, S k) ≤ T.comap (homogeneousComponent ℳ η) := by
    refine iSup_le fun k y hy => ?_
    rw [Submodule.mem_comap]
    by_cases hk : d k = η
    · rw [homogeneousComponent_apply_of_mem ℳ (hk ▸ hS k hy)]
      exact hT k hk hy
    · rw [homogeneousComponent_apply_of_mem_ne ℳ (hS k hy) hk]
      exact T.zero_mem
  exact hle hx

/-- If a family of homogeneous elements spans the module, then each homogeneous piece is spanned
by the members of the family of that degree. -/
theorem span_image_eq_of_span_range_eq_top {κ : Type*} (f : κ → M) (d : κ → ι)
    (hf : ∀ k, f k ∈ ℳ (d k)) (hspan : Submodule.span R (Set.range f) = ⊤) (η : ι) :
    Submodule.span R (f '' {k | d k = η}) = ℳ η := by
  refine le_antisymm (Submodule.span_le.mpr ?_) fun x hx => ?_
  · rintro _ ⟨k, hk, rfl⟩
    exact hk ▸ hf k
  · have hx' : x ∈ ⨆ k, Submodule.span R {f k} := by
      rw [← Submodule.span_iUnion, Set.iUnion_singleton_eq_range, hspan]
      trivial
    rw [← homogeneousComponent_apply_of_mem ℳ hx]
    refine homogeneousComponent_mem_of_mem_iSup ℳ d (fun k => ?_) (fun k hk => ?_) hx'
    · rw [Submodule.span_singleton_le_iff_mem]
      exact hf k
    · rw [Submodule.span_singleton_le_iff_mem]
      exact Submodule.subset_span ⟨k, hk, rfl⟩

/-- Piece selection is a projection: selecting the same piece twice has no
further effect. -/
@[simp]
theorem homogeneousComponent_idem (η : ι) :
    (homogeneousComponent ℳ η).comp (homogeneousComponent ℳ η) =
      homogeneousComponent ℳ η := by
  ext a
  simp only [LinearMap.comp_apply, homogeneousComponent_apply]
  exact DirectSum.decompose_of_mem_same ℳ (Subtype.property (DirectSum.decompose ℳ a η))

/-- Selections of two different pieces are orthogonal. -/
@[simp]
theorem homogeneousComponent_comp_of_ne {i j : ι} (h : i ≠ j) :
    (homogeneousComponent ℳ i).comp (homogeneousComponent ℳ j) = 0 := by
  ext a
  simp only [LinearMap.comp_apply, LinearMap.zero_apply]
  exact homogeneousComponent_apply_of_mem_ne ℳ (homogeneousComponent_mem ℳ j a) (Ne.symm h)

omit ℳ [DirectSum.Decomposition ℳ] in
/-- **Orthogonal idempotents adding up to the identity split a module.** If the endomorphisms `p i`
satisfy `p i ∘ p j = 0` for `i ≠ j`, and the `p i` over a finite set `s` add up to the identity,
then each `p i` is idempotent and the ranges of the `p i` form an internal direct sum. Unlike
`TauCeti.isInternal_smul_top`, the index type need not be finite: only the `p i` with `i ∈ s` have
to add up to the identity. -/
theorem DirectSum.isInternal_range_of_sum_eq {p : ι → M →ₗ[R] M} (s : Finset ι)
    (hpq : ∀ i j, i ≠ j → ∀ y, p i (p j y) = 0)
    (hsum : ∀ y, ∑ i ∈ s, p i y = y) : DirectSum.IsInternal fun i => LinearMap.range (p i) := by
  -- Applying `p i` to `∑ j ∈ s, p j y = y` leaves only the term `j = i`, if `i ∈ s`.
  have hp (i : ι) (y : M) : p i (p i y) = p i y := by
    conv_rhs => rw [← hsum y, map_sum]
    by_cases hi : i ∈ s
    · exact (Finset.sum_eq_single_of_mem i hi fun j _ hj => hpq i j hj.symm y).symm
    · have h0 : p i y = 0 := by
        rw [← hsum y, map_sum]
        exact Finset.sum_eq_zero fun j hj => hpq i j (ne_of_mem_of_not_mem hj hi).symm y
      rw [h0, map_zero, ← map_sum, hsum, h0]
  -- `p j` reads off the `j`-th component of an element of the direct sum of the ranges.
  have hcomp (j : ι) (v : DirectSum ι fun i => LinearMap.range (p i)) :
      p j (DirectSum.coeLinearMap (fun i => LinearMap.range (p i)) v) = v j := by
    induction v using DirectSum.induction_on with
    | zero => simp
    | of i x =>
      obtain ⟨x, y, rfl⟩ := x
      rw [DirectSum.coeLinearMap_of]
      obtain rfl | hij := eq_or_ne i j
      · simp [DirectSum.of_eq_same, hp]
      · simp [DirectSum.of_eq_of_ne _ _ _ hij.symm, hpq j i hij.symm]
    | add a b ha hb => simp [ha, hb]
  refine ⟨fun v w hvw => DFinsupp.ext fun j => Subtype.ext ?_, fun y => ?_⟩
  · exact (hcomp j v).symm.trans ((congrArg (p j) hvw).trans (hcomp j w))
  · refine ⟨∑ i ∈ s, DirectSum.of (fun i => LinearMap.range (p i)) i ⟨p i y, y, rfl⟩, ?_⟩
    simpa [map_sum] using hsum y

end TauCeti

/-- A homogeneous substructure not contained in an additive submonoid has a homogeneous
witness outside it. The left substructure need not be closed under addition. -/
theorem DirectSum.SetLike.IsHomogeneous.exists_mem_notMem_of_not_subset
    {ι M σ P Q : Type*} [DecidableEq ι] [AddCommMonoid M]
    [SetLike σ M] [AddSubmonoidClass σ M] {ℳ : ι → σ} [DirectSum.Decomposition ℳ]
    [SetLike P M] [SetLike Q M] [AddSubmonoidClass Q M]
    {p : P} (hp : DirectSum.SetLike.IsHomogeneous ℳ p) {q : Q}
    (h : ¬ (p : Set M) ⊆ q) : ∃ i, ∃ x ∈ ℳ i, x ∈ p ∧ x ∉ q := by
  classical
  obtain ⟨x, hxp, hxq⟩ := Set.not_subset.mp h
  by_contra! hsep
  apply hxq
  rw [← DirectSum.sum_support_decompose ℳ x]
  exact sum_mem fun i _ ↦ hsep i _ (SetLike.coe_mem _) (hp i hxp)
