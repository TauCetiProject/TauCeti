/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Places.Weight.Action
public import TauCeti.NumberTheory.NumberField.Global.Places.Weight.Extension
import TauCeti.NumberTheory.NumberField.Global.Places.Weight.LocalSlope

/-!
# Galois descent of global weights

Let `L/K` be a Galois extension with `L` a number field. Extension of slopes identifies the global
weights of `K` with the global weights of `L` that are fixed by `Gal(L/K)`
(`range_globalWeightPullback`, `globalWeightEquivFixedPoints`). The weight of `K` below a fixed
weight `y` has the slopes `v ↦ y_w / [L_w : K_v]`, for a place `w` above `v`.

In particular an integral family `x` of degree zero on the places of `L` that is fixed by
`Gal(L/K)` gives a global weight of `K` (`fixedToGlobalWeight`). This map is injective
(`fixedToGlobalWeight_injective`), and its image consists of the global weights whose extension to
`L` is integral (`mem_range_fixedToGlobalWeight_iff`).

## References

* R. E. Kottwitz, *B(G) for all local and global fields* (2014), §10.6, pp. 47–48.
-/

public section

open NumberField Finsupp
open scoped Pointwise

namespace TauCeti.GlobalNumberFields

open Place

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [NumberField L]

/-- The extension of a global weight of `K` to `L` is fixed by the automorphisms of `L` over `K`. -/
theorem globalWeightPullback_mem_fixedPoints (l : globalWeight K) :
    globalWeightPullback K L l ∈ FixedPoints.addSubgroup (L ≃ₐ[K] L) (globalWeight L) := by
  refine (mem_fixedPoints_globalWeight _).mpr fun σ w ↦ ?_
  rw [globalWeightPullback_apply, globalWeightPullback_apply, localDegree_smul, σ.placeUnder_smul]

/-- An integral family whose weight is extended from `K` is fixed by `Gal(L/K)`. -/
theorem mem_fixedPoints_of_integralWeight_eq
    {x : (degree : (Place L →₀ ℤ) →+ ℤ).ker} {l : globalWeight K}
    (h : integralWeight L x = globalWeightPullback K L l) :
    x ∈ FixedPoints.addSubgroup (L ≃ₐ[K] L) (degree : (Place L →₀ ℤ) →+ ℤ).ker := fun σ ↦
  integralWeight_injective L <| by
    rw [σ.integralWeight_smul, h]
    exact globalWeightPullback_mem_fixedPoints l σ

variable [IsGalois K L]

/-- The slopes `y_w / [L_w : K_v]` of a weight, computed at a chosen place `w` above `v`. They are
the local slope totals of the family with the one member `y`. -/
private noncomputable def fixedSlope (y : globalWeight L) (v : Place K) : ℚ :=
  ∑ _i : Unit, 1 • (y.val (Function.surjInv (under_surjective K L) v) /
    localDegree K (Function.surjInv (under_surjective K L) v))

private theorem finite_support_fixedSlope (y : globalWeight L) :
    (Function.support (fixedSlope (K := K) y)).Finite := by
  have : Filter.TendstoCofinite (Function.surjInv (under_surjective K L)) :=
    Filter.tendstoCofinite_of_injective (Function.injective_surjInv _)
  exact hasFiniteSupport_sum_div_localDegree (fun _ : Unit ↦ y.val) fun _ ↦ 1

private noncomputable def fixedFamily (y : globalWeight L) : Place K →₀ ℚ :=
  Finsupp.ofSupportFinite (fixedSlope y) (finite_support_fixedSlope y)

private theorem coe_fixedFamily (y : globalWeight L) :
    ⇑(fixedFamily (K := K) y) = fixedSlope y := by
  rw [fixedFamily, Finsupp.ofSupportFinite_coe]

private theorem fixedFamily_under {y : globalWeight L}
    (hy : y ∈ FixedPoints.addSubgroup (L ≃ₐ[K] L) (globalWeight L)) (w : Place L) :
    fixedFamily y (under K w) = y.val w / localDegree K w := by
  obtain ⟨σ, hσ⟩ := exists_smul_eq_of_under_eq (K := K)
    (Function.surjInv_eq (under_surjective K L) (under K w)).symm
  rw [coe_fixedFamily, fixedSlope, ← hσ, localDegree_smul,
    (mem_fixedPoints_globalWeight y).mp hy σ w]
  simp

private theorem fixedFamily_mem {y : globalWeight L}
    (hy : y ∈ FixedPoints.addSubgroup (L ≃ₐ[K] L) (globalWeight L)) :
    fixedFamily y ∈ globalWeight K := by
  refine (mem_globalWeight K _).mpr ⟨?_, fun v ↦ ?_⟩
  · rw [Finsupp.degree_apply, ← finsum_eq_sum_of_support_subset (fixedFamily y)
        (fixedFamily y).fun_support_eq.subset, coe_fixedFamily]
    exact finsum_sum_div_localDegree_eq_zero (K := K) (fun _ : Unit ↦ y) (fun _ ↦ 1)
      (fun σ ↦ ⟨Equiv.refl _, fun _ ↦ rfl, fun _ ↦ (mem_fixedPoints_globalWeight y).mp hy σ⟩)
      (Function.rightInverse_surjInv (under_surjective K L))
  · obtain ⟨w, hw⟩ := InfinitePlace.comap_surjective (K := L) v
    obtain rfl : w.comap (algebraMap K L) = v := hw
    obtain ⟨n, hn, he⟩ := ((mem_globalWeight L _).mp y.property).2 w
    rw [← under_inr, fixedFamily_under hy, localDegree_inr, hn]
    rcases w.isUnramified_or_isRamified K with h | h
    · rw [InfinitePlace.inertiaDeg_eq_one (Set.mem_ofPred.mpr ⟨⟨rfl⟩, h⟩)]
      refine ⟨n, by simp, fun hc ↦ he (InfinitePlace.not_isReal_iff_isComplex.mp fun hr ↦ ?_)⟩
      exact InfinitePlace.not_isReal_iff_isComplex.mpr hc (hr.comap _)
    · obtain ⟨k, rfl⟩ := he h.isComplex
      rw [InfinitePlace.inertiaDeg_eq_two (Set.mem_ofPred.mpr ⟨⟨rfl⟩, h⟩)]
      exact ⟨k, by push_cast; ring,
        fun hc ↦ (InfinitePlace.not_isReal_iff_isComplex.mpr hc h.isReal).elim⟩

variable (K L) in
/-- **Galois descent of global weights.** For a Galois extension `L/K`, the global weights of `L`
that are extended from `K` are those fixed by `Gal(L/K)`. -/
theorem range_globalWeightPullback : (globalWeightPullback K L).range =
    FixedPoints.addSubgroup (L ≃ₐ[K] L) (globalWeight L) := by
  refine le_antisymm ?_ fun y hy ↦ ⟨⟨fixedFamily y, fixedFamily_mem hy⟩, ?_⟩
  · rintro _ ⟨l, rfl⟩
    exact globalWeightPullback_mem_fixedPoints l
  · ext w
    rw [globalWeightPullback_apply, fixedFamily_under hy]
    exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (localDegree_pos K w).ne')

variable (K L) in
/-- Extension to `L` identifies the global weights of `K` with the global weights of `L` that are
fixed by `Gal(L/K)`. -/
noncomputable def globalWeightEquivFixedPoints :
    globalWeight K ≃+ FixedPoints.addSubgroup (L ≃ₐ[K] L) (globalWeight L) :=
  (AddMonoidHom.ofInjective (globalWeightPullback_injective K L)).trans
    (AddEquiv.addSubgroupCongr (range_globalWeightPullback K L))

/-- The equivalence is the extension of global weights. -/
@[simp] theorem coe_globalWeightEquivFixedPoints_apply (l : globalWeight K) :
    (globalWeightEquivFixedPoints K L l : globalWeight L) = globalWeightPullback K L l :=
  (rfl)

/-- The slope of the weight below a fixed weight, computed at any place above. -/
@[simp] theorem globalWeightEquivFixedPoints_symm_apply_under
    (y : FixedPoints.addSubgroup (L ≃ₐ[K] L) (globalWeight L)) (w : Place L) :
    ((globalWeightEquivFixedPoints K L).symm y).val (under K w) =
      y.val.val w / localDegree K w := by
  rw [eq_div_iff (Nat.cast_ne_zero.mpr (localDegree_pos K w).ne'), mul_comm,
    ← globalWeightPullback_apply, ← coe_globalWeightEquivFixedPoints_apply,
    AddEquiv.apply_symm_apply]

variable (K L) in
/-- The global weight `v ↦ x_w / [L_w : K_v]` of `K` attached to an integral family `x` of degree
zero on the places of `L` that is fixed by `Gal(L/K)`. -/
noncomputable def fixedToGlobalWeight :
    FixedPoints.addSubgroup (L ≃ₐ[K] L) (degree : (Place L →₀ ℤ) →+ ℤ).ker →+ globalWeight K :=
  (globalWeightEquivFixedPoints K L).symm.toAddMonoidHom.comp <|
    ((integralWeight L).comp (AddSubgroup.subtype _)).codRestrict _ fun x σ ↦
      (σ.integralWeight_smul x.val).symm.trans (congrArg (integralWeight L) (x.property σ))

/-- Extending the weight of a fixed family to `L` recovers the family. -/
@[simp] theorem globalWeightPullback_fixedToGlobalWeight
    (x : FixedPoints.addSubgroup (L ≃ₐ[K] L) (degree : (Place L →₀ ℤ) →+ ℤ).ker) :
    globalWeightPullback K L (fixedToGlobalWeight K L x) = integralWeight L x.val :=
  congrArg Subtype.val ((globalWeightEquivFixedPoints K L).apply_symm_apply _)

/-- The slope of the weight of a fixed family, computed at any place above. -/
@[simp] theorem fixedToGlobalWeight_apply_under
    (x : FixedPoints.addSubgroup (L ≃ₐ[K] L) (degree : (Place L →₀ ℤ) →+ ℤ).ker) (w : Place L) :
    (fixedToGlobalWeight K L x).val (under K w) = x.val.val w / localDegree K w := by
  rw [← integralWeight_apply]
  exact globalWeightEquivFixedPoints_symm_apply_under _ w

/-- The weight of a fixed family is `l` exactly when the extension of `l` to `L` is the family. -/
theorem fixedToGlobalWeight_eq_iff
    {x : FixedPoints.addSubgroup (L ≃ₐ[K] L) (degree : (Place L →₀ ℤ) →+ ℤ).ker}
    {l : globalWeight K} :
    fixedToGlobalWeight K L x = l ↔ integralWeight L x.val = globalWeightPullback K L l := by
  rw [← globalWeightPullback_fixedToGlobalWeight, (globalWeightPullback_injective K L).eq_iff]

variable (K L) in
/-- A fixed family is determined by its global weight. -/
theorem fixedToGlobalWeight_injective : Function.Injective (fixedToGlobalWeight K L) := by
  intro x y h
  rw [fixedToGlobalWeight_eq_iff, globalWeightPullback_fixedToGlobalWeight] at h
  exact Subtype.ext (integralWeight_injective L h)

/-- A global weight `l` of `K` comes from a fixed family on the places of `L` exactly when
`[L_w : K_v] l_v` is an integer for every place `w` of `L`, where `v` is the place below `w`. -/
theorem mem_range_fixedToGlobalWeight_iff (l : globalWeight K) :
    l ∈ (fixedToGlobalWeight K L).range ↔
      ∀ w : Place L, ∃ n : ℤ, (localDegree K w : ℚ) * l.val (under K w) = n := by
  simp only [← globalWeightPullback_apply, ← mem_range_integralWeight_iff]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x.val, (globalWeightPullback_fixedToGlobalWeight x).symm⟩
  · rintro ⟨x, hx⟩
    exact ⟨⟨x, mem_fixedPoints_of_integralWeight_eq hx⟩, fixedToGlobalWeight_eq_iff.mpr hx⟩

end TauCeti.GlobalNumberFields
