/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.Cofinite
public import Mathlib.Algebra.Regular.SMul
public import TauCeti.LinearAlgebra.PiTensorProduct.Restricted
import TauCeti.Algebra.Module.Projective.Regular
import TauCeti.LinearAlgebra.PiTensorProduct.Slot.Basic

/-!
# Nonzero pure tensors in the restricted tensor product

Varying one entry of a pure tensor gives a linear map into the restricted
tensor product. This map is injective if the other entries admit linear forms
whose values act injectively on the varying factor. The fixed entries need only
agree with the reference family outside a finite set.

## References

* D. Flath, *Decomposition of representations into tensor products*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §2, pp. 180–181,
  for restricted tensor products in the factorization of admissible representations.
-/

public section

noncomputable section

open Filter

namespace TauCeti.RestrictedTensor

variable {ι : Type*} [DecidableEq ι] {W : ι → Type*} {w : ∀ i, W i}

theorem finite_setOf_update_ne {f : ∀ i, W i} (hf : {i | f i ≠ w i}.Finite)
    (j : ι) (x : W j) : {i | Function.update f j x i ≠ w i}.Finite := by
  refine (hf.insert j).subset fun i hi ↦ ?_
  by_cases e : i = j
  · exact Set.mem_insert_iff.mpr (Or.inl e)
  · exact Set.mem_insert_of_mem j (show f i ≠ w i by
      simpa only [Set.mem_ofPred_eq, Function.update_of_ne e] using hi)

section Semiring

variable {R : Type*} [CommSemiring R] [∀ i, AddCommMonoid (W i)] [∀ i, Module R (W i)]

/-- In a nonzero restricted tensor product some pure tensor is nonzero, so
there is an almost equal family whose entries are all nonzero. -/
theorem exists_forall_ne_zero [Nontrivial (RestrictedTensor R W w)] :
    ∃ f : ∀ i, W i, {i | f i ≠ w i}.Finite ∧ ∀ i, f i ≠ 0 := by
  by_contra! h
  have he : (LinearMap.id : RestrictedTensor R W w →ₗ[R] _) = 0 := by
    refine hom_ext_tprod fun f hf ↦ ?_
    obtain ⟨i, hi⟩ := h f hf
    exact tprod_coord_zero f hf i hi
  obtain ⟨x, hx⟩ := exists_ne (0 : RestrictedTensor R W w)
  exact hx (LinearMap.congr_fun he x)

/-- The references of a nonzero restricted product are nonzero almost everywhere. -/
theorem eventually_ne_zero [Nontrivial (RestrictedTensor R W w)] :
    ∀ᶠ i in cofinite, w i ≠ 0 := by
  by_contra h
  apply not_subsingleton (RestrictedTensor R W w)
  apply subsingleton_of_infinite_setOf_ref_eq_zero
  exact fun he ↦ h (eventually_cofinite.mpr (by simpa only [ne_eq, not_not] using he))

variable (R) in
/-- Vary a single entry of a pure tensor linearly. -/
def updateLinear (f : ∀ i, W i) (hf : {i | f i ≠ w i}.Finite) (j : ι) :
    W j →ₗ[R] RestrictedTensor R W w where
  toFun x := tprod R w (Function.update f j x) (finite_setOf_update_ne hf j x)
  map_add' x y := tprod_update_add f j x y _ _ _
  map_smul' c x := tprod_update_smul f j c x _ _

@[simp]
theorem updateLinear_apply (f : ∀ i, W i) (hf : {i | f i ≠ w i}.Finite) (j : ι) (x : W j) :
    updateLinear R f hf j x = tprod R w (Function.update f j x)
      (finite_setOf_update_ne hf j x) :=
  (rfl)

private theorem exists_stage_of_updateLinear_eq (f : ∀ i, W i)
    (hf : {i | f i ≠ w i}.Finite) (j : ι) {x y : W j}
    (h : updateLinear R f hf j x = updateLinear R f hf j y) :
    ∃ T : Finset ι, j ∈ T ∧
      PiTensorProduct.tprod R (T.restrict (Function.update f j x)) =
        PiTensorProduct.tprod R (T.restrict (Function.update f j y)) := by
  let S := insert j hf.toFinset
  have hS (z : W j) (i : ι) (hi : i ∉ S) : Function.update f j z i = w i := by
    simp only [S, Finset.mem_insert, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
      not_or, not_not] at hi
    rw [Function.update_of_ne hi.1, hi.2]
  rw [updateLinear_apply, updateLinear_apply, tprod_eq_ofFinite _ _ S (hS x),
    tprod_eq_ofFinite _ _ S (hS y), ofFinite_eq_ofFinite_iff] at h
  obtain ⟨T, hST, hST', h⟩ := h
  refine ⟨T, hST (Finset.mem_insert_self ..), ?_⟩
  have hu (z : W j) : Function.updateFinset w S (fun i ↦ Function.update f j z i) =
      Function.update f j z := by
    funext i
    by_cases hi : i ∈ S
    · rw [Function.updateFinset_apply_of_mem hi]
    · rw [Function.updateFinset_apply_of_notMem hi, hS _ _ hi]
  rw [stageMap_tprod, stageMap_tprod] at h
  simpa only [hu] using h

/-- Varying one factor is injective if each of the remaining entries is detected
by a linear form whose value acts injectively on that factor. -/
theorem updateLinear_injective_of_isSMulRegular (f : ∀ i, W i)
    (hf : {i | f i ≠ w i}.Finite) (j : ι)
    (hφ : ∀ i ≠ j, ∃ φ : Module.Dual R (W i), IsSMulRegular (W j) (φ (f i))) :
    Function.Injective (updateLinear R f hf j) := by
  intro x y h
  obtain ⟨T, hj, hT⟩ := exists_stage_of_updateLinear_eq f hf j h
  choose! φ hφ using hφ
  let a : T := ⟨j, hj⟩
  let c := ∏ i ∈ Finset.univ.erase a, φ i (f i)
  have hc : IsSMulRegular (W j) c := by
    refine Finset.prod_induction _ (IsSMulRegular (W j)) (fun _ _ hr hs ↦ hr.mul hs)
      (IsSMulRegular.one _) ?_
    exact fun i hi ↦ hφ i (fun he ↦ Finset.ne_of_mem_erase hi (Subtype.ext he))
  let p := TauCeti.PiTensorProduct.contractExcept (fun i : T ↦ φ i) a
  have hp (z : W j) : p (PiTensorProduct.tprod R (T.restrict (Function.update f j z))) =
      c • z := by
    unfold p
    rw [TauCeti.PiTensorProduct.contractExcept_tprod]
    change (∏ i ∈ Finset.univ.erase a, φ i (Function.update f j z i)) •
      Function.update f j z j = c • z
    rw [Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [Function.update_of_ne (show (i : ι) ≠ j from fun e ↦
      Finset.ne_of_mem_erase hi (Subtype.ext e))]
  exact hc ((hp x).symm.trans ((congrArg p hT).trans (hp y)))

/-- In projective modules over a commutative semiring with cancellation away
from zero, a nonzero entry in each of the other slots suffices. -/
theorem updateLinear_injective [IsCancelMulZero R] [∀ i, Module.Projective R (W i)]
    (f : ∀ i, W i) (hf : {i | f i ≠ w i}.Finite) (j : ι) (hn : ∀ i ≠ j, f i ≠ 0) :
    Function.Injective (updateLinear R f hf j) := by
  apply updateLinear_injective_of_isSMulRegular
  intro i hi
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero R (hn i hi)
  exact ⟨φ, IsLeftRegular.isSMulRegular_of_projective (mul_right_injective₀ hφ)⟩

end Semiring

end TauCeti.RestrictedTensor
