/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Regular.SMul
public import TauCeti.Data.Set.Finite
public import TauCeti.LinearAlgebra.PiTensorProduct.Restricted.ChangeReference
import TauCeti.Algebra.Module.Projective.Regular
import TauCeti.LinearAlgebra.PiTensorProduct.Slot.Basic

/-!
# Varying one entry of a pure tensor in a restricted tensor product

Varying one entry of a pure tensor gives a linear map into the restricted
tensor product. This map is injective if the other entries admit linear forms
whose values act injectively on the varying factor. The fixed entries need only
agree with the reference family outside a finite set.

A property of all pure tensors can be proved by changing one entry at a time, until the tensor
becomes a fixed one (`TauCeti.RestrictedTensor.update_induction`).

## References

* D. Flath, *Decomposition of representations into tensor products*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §2, pp. 180–181,
  for restricted tensor products in the factorization of admissible representations.
-/

public section

noncomputable section

namespace TauCeti.RestrictedTensor

variable {ι : Type*} [DecidableEq ι] {W : ι → Type*} {w : ∀ i, W i}

/-- **Induction on the number of entries in which a family differs from a fixed one**: if a property
of families `f` which differ from `w` in finitely many entries holds for `f₀`, and holds for `f`
whenever it holds after one entry of `f` is replaced by that of `f₀`, then it holds for all `f`. -/
theorem update_induction {f₀ : ∀ i, W i} {P : ∀ f : ∀ i, W i, {i | f i ≠ w i}.Finite → Prop}
    (hf₀ : {i | f₀ i ≠ w i}.Finite) (base : P f₀ hf₀)
    (step : ∀ f hf j, P (Function.update f j (f₀ j)) (hf.setOf_update_ne j _) → P f hf)
    (f : ∀ i, W i) (hf : {i | f i ≠ w i}.Finite) : P f hf := by
  have hfin : {i | f i ≠ f₀ i}.Finite := hf.setOf_ne_trans (hf₀.subset fun _ h h' ↦ h h'.symm)
  generalize hS : hfin.toFinset = S
  replace hS (i : ι) : f i ≠ f₀ i ↔ i ∈ S := by simp [← hS]
  clear hfin
  induction S using Finset.induction_on generalizing f with
  | empty =>
    obtain rfl : f = f₀ := funext fun i ↦ by simpa using hS i
    exact base
  | insert j S hj ih =>
    refine step f hf j (ih _ _ fun i ↦ ?_)
    obtain rfl | hij := eq_or_ne i j
    · simp [hj]
    · simpa [hij] using hS i

variable {R : Type*} [CommSemiring R] [∀ i, AddCommMonoid (W i)] [∀ i, Module R (W i)]

variable (R) in
/-- Vary a single entry of a pure tensor linearly. -/
def tprodUpdate (f : ∀ i, W i) (hf : {i | f i ≠ w i}.Finite) (j : ι) :
    W j →ₗ[R] RestrictedTensor R W w where
  toFun x := tprod R w (Function.update f j x) (hf.setOf_update_ne j x)
  map_add' x y := tprod_update_add f j x y _ _ _
  map_smul' c x := tprod_update_smul f j c x _ _

theorem tprodUpdate_apply (f : ∀ i, W i) (hf : {i | f i ≠ w i}.Finite) (j : ι) (x : W j) :
    tprodUpdate R f hf j x = tprod R w (Function.update f j x)
      (hf.setOf_update_ne j x) :=
  (rfl)

@[simp]
theorem tprodUpdate_self (f : ∀ i, W i) (hf : {i | f i ≠ w i}.Finite) (j : ι) :
    tprodUpdate R f hf j (f j) = tprod R w f hf := by
  rw [tprodUpdate_apply]
  congr 1
  exact Function.update_eq_self j f

section Map

variable {W' : ι → Type*} [∀ i, AddCommMonoid (W' i)] [∀ i, Module R (W' i)]
  {w' : ∀ i, W' i}

@[simp]
theorem mapAlmost_tprodUpdate (φ : ∀ i, W i →ₗ[R] W' i)
    (hφ : {i | φ i (w i) ≠ w' i}.Finite) (f : ∀ i, W i) (hf : {i | f i ≠ w i}.Finite)
    (j : ι) (x : W j) :
    mapAlmost φ hφ (tprodUpdate R f hf j x) =
      tprodUpdate R (fun i ↦ φ i (f i)) (finite_setOf_map_ne φ hφ hf) j (φ j x) := by
  rw [tprodUpdate_apply, mapAlmost_tprod, tprodUpdate_apply]
  congr 1
  exact funext (Function.apply_update (fun i ↦ φ i) f j x)

theorem mapAlmost_comp_tprodUpdate (φ : ∀ i, W i →ₗ[R] W' i)
    (hφ : {i | φ i (w i) ≠ w' i}.Finite) (f : ∀ i, W i) (hf : {i | f i ≠ w i}.Finite)
    (j : ι) :
    mapAlmost φ hφ ∘ₗ tprodUpdate R f hf j =
      tprodUpdate R (fun i ↦ φ i (f i)) (finite_setOf_map_ne φ hφ hf) j ∘ₗ φ j :=
  LinearMap.ext (mapAlmost_tprodUpdate φ hφ f hf j)

@[simp]
theorem map_tprodUpdate (φ : ∀ i, W i →ₗ[R] W' i) (hφ : ∀ i, φ i (w i) = w' i)
    (f : ∀ i, W i) (hf : {i | f i ≠ w i}.Finite) (j : ι) (x : W j) :
    map φ hφ (tprodUpdate R f hf j x) =
      tprodUpdate R (fun i ↦ φ i (f i)) (hf.subset fun i hi h ↦ hi (by rw [h, hφ])) j
        (φ j x) := by
  rw [← mapAlmost_eq_map φ hφ, mapAlmost_tprodUpdate]

theorem map_comp_tprodUpdate (φ : ∀ i, W i →ₗ[R] W' i) (hφ : ∀ i, φ i (w i) = w' i)
    (f : ∀ i, W i) (hf : {i | f i ≠ w i}.Finite) (j : ι) :
    map φ hφ ∘ₗ tprodUpdate R f hf j =
      tprodUpdate R (fun i ↦ φ i (f i)) (hf.subset fun i hi h ↦ hi (by rw [h, hφ])) j ∘ₗ φ j :=
  LinearMap.ext (map_tprodUpdate φ hφ f hf j)

end Map

private theorem exists_stage_of_tprodUpdate_eq (f : ∀ i, W i)
    (hf : {i | f i ≠ w i}.Finite) (j : ι) {x y : W j}
    (h : tprodUpdate R f hf j x = tprodUpdate R f hf j y) :
    ∃ T : Finset ι, j ∈ T ∧
      PiTensorProduct.tprod R (T.restrict (Function.update f j x)) =
        PiTensorProduct.tprod R (T.restrict (Function.update f j y)) := by
  let S := insert j hf.toFinset
  have hS (z : W j) (i : ι) (hi : i ∉ S) : Function.update f j z i = w i := by
    simp only [S, Finset.mem_insert, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
      not_or, not_not] at hi
    rw [Function.update_of_ne hi.1, hi.2]
  rw [tprodUpdate_apply, tprodUpdate_apply, tprod_eq_ofFinite _ _ S (hS x),
    tprod_eq_ofFinite _ _ S (hS y), ofFinite_eq_ofFinite_iff] at h
  obtain ⟨T, hST, hST', h⟩ := h
  refine ⟨T, hST (Finset.mem_insert_self ..), ?_⟩
  rw [stageMap_tprod, stageMap_tprod] at h
  have hu (z : W j) : Function.updateFinset w S (fun i ↦ Function.update f j z i) =
      Function.update f j z :=
    Function.updateFinset_restrict_of_eqOn_compl (hS z)
  simpa only [hu] using h

/-- Varying one factor is injective if each of the remaining entries is detected
by a linear form whose value acts injectively on that factor. -/
theorem tprodUpdate_injective_of_isSMulRegular (f : ∀ i, W i)
    (hf : {i | f i ≠ w i}.Finite) (j : ι)
    (hφ : ∀ i ≠ j, ∃ φ : Module.Dual R (W i), IsSMulRegular (W j) (φ (f i))) :
    Function.Injective (tprodUpdate R f hf j) := by
  intro x y h
  obtain ⟨T, hj, hT⟩ := exists_stage_of_tprodUpdate_eq f hf j h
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
    simp only [Finset.restrict_def, a, Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [Function.update_of_ne (show (i : ι) ≠ j from fun e ↦
      Finset.ne_of_mem_erase hi (Subtype.ext e))]
  exact hc ((hp x).symm.trans ((congrArg p hT).trans (hp y)))

/-- For projective modules over a commutative semiring with cancellation away from zero,
varying the entry at `j` in a pure tensor gives an injective map if every other entry is nonzero. -/
theorem tprodUpdate_injective [IsCancelMulZero R] [∀ i, Module.Projective R (W i)]
    (f : ∀ i, W i) (hf : {i | f i ≠ w i}.Finite) (j : ι) (hn : ∀ i ≠ j, f i ≠ 0) :
    Function.Injective (tprodUpdate R f hf j) := by
  apply tprodUpdate_injective_of_isSMulRegular
  intro i hi
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero R (hn i hi)
  exact ⟨φ, IsLeftRegular.isSMulRegular_of_projective (mul_right_injective₀ hφ)⟩

end TauCeti.RestrictedTensor
