/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Matrix
public import Mathlib.Algebra.Lie.TensorProduct
public import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basis
import TauCeti.Algebra.Lie.GeneralLinear.Standard
import TauCeti.Order.Preorder.Finite

/-!
# Tensor products with the dual standard module of `gl n`

Let `K` be a commutative semiring and `V = K^n` with dual `V*`. For any `K`-module `M`, each
`x ∈ V* ⊗ M` has a unique expansion `∑ₛ e*ₛ ⊗ mₛ` in the dual of the standard basis.
`TauCeti.dualStandardCoeff M s` reads off `mₛ` via Mathlib's
`TensorProduct.equivFinsuppOfBasisLeft`.

Now let `K` be a commutative ring and `M` a `gl n K`-module. The matrix unit `Eᵢⱼ` sends `e*ᵢ`
to `-e*ⱼ` and kills the other `e*ₛ`, so it acts on each coefficient of `x` and subtracts the
coefficient at `i` from the result at `j`. The identity matrix acts on `V*` by `-1`, so a scalar
action of the identity on `M` shifts by `-1` on `V* ⊗ M`.

## Main results

* `TauCeti.dualStandardCoeff`: the coefficient of `x ∈ V* ⊗ M` at the dual basis functional `e*ₛ`.
* `TauCeti.ext_dualStandardCoeff`: elements of `V* ⊗ M` are determined by their coefficients.
* `TauCeti.sum_dualBasis_tmul_dualStandardCoeff`: reassembling the coefficients recovers `x`.
* `TauCeti.dualStandardCoeff_lie_single`: the coefficients of `⁅Eᵢⱼ, x⁆`.
* `TauCeti.one_lie_dual_tensorProduct`: the identity matrix acts on `V* ⊗ M` by `c - 1` when it
  acts on `M` by `c`.
-/

public section

namespace TauCeti

open Matrix TensorProduct

section CommSemiring

variable {K : Type*} [CommSemiring K] {n : ℕ}
variable {M : Type*} [AddCommMonoid M] [Module K M]

variable (M) in
/-- The coefficient of `x ∈ V* ⊗ M` at the dual basis functional `e*ₛ`, read off Mathlib's
expansion `TensorProduct.equivFinsuppOfBasisLeft` along the dual of the standard basis. -/
noncomputable def dualStandardCoeff (s : Fin n) : Module.Dual K (Fin n → K) ⊗[K] M →ₗ[K] M :=
  (FunLike.evalLinearMap _ _ s).comp
    (equivFinsuppOfBasisLeft (Pi.basisFun K (Fin n)).dualBasis).toLinearMap

/-- The coefficient of `f ⊗ m` at `e*ₛ` is `f (Pi.single s 1) • m`. -/
@[simp]
theorem dualStandardCoeff_tmul (s : Fin n) (f : Module.Dual K (Fin n → K)) (m : M) :
    dualStandardCoeff M s (f ⊗ₜ m) = f (Pi.single s 1) • m := by
  simp [dualStandardCoeff]

/-- Two elements of `V* ⊗ M` with the same coefficients are equal. -/
theorem ext_dualStandardCoeff {x y : Module.Dual K (Fin n → K) ⊗[K] M}
    (h : ∀ s, dualStandardCoeff M s x = dualStandardCoeff M s y) : x = y :=
  (equivFinsuppOfBasisLeft (Pi.basisFun K (Fin n)).dualBasis).injective (Finsupp.ext h)

/-- A nonzero element of `V* ⊗ M` has a least index with a nonzero coefficient. -/
theorem exists_dualStandardCoeff_ne_zero_of_ne_zero {x : Module.Dual K (Fin n → K) ⊗[K] M}
    (hx : x ≠ 0) : ∃ s, dualStandardCoeff M s x ≠ 0 ∧ ∀ r < s, dualStandardCoeff M r x = 0 := by
  have h : (fun r => dualStandardCoeff M r x) ≠ 0 := by
    intro hz
    exact hx (ext_dualStandardCoeff fun r => by simpa using congrFun hz r)
  exact exists_ne_zero_forall_gt_eq_zero (ι := (Fin n)ᵒᵈ) (fun r => dualStandardCoeff M r x) h

/-- The coefficients of `∑ᵣ e*ᵣ ⊗ mᵣ` are the `mᵣ`. -/
theorem dualStandardCoeff_sum_dualBasis_tmul (m : Fin n → M) (s : Fin n) :
    dualStandardCoeff M s (∑ r, (Pi.basisFun K (Fin n)).dualBasis r ⊗ₜ m r) = m s := by
  simp

/-- Reassembling the coefficients in the dual standard basis recovers the tensor. -/
@[simp↓] -- Rewrite before `Module.Basis.coe_dualBasis` turns the dual basis into coordinates.
theorem sum_dualBasis_tmul_dualStandardCoeff (x : Module.Dual K (Fin n → K) ⊗[K] M) :
    (∑ r, (Pi.basisFun K (Fin n)).dualBasis r ⊗ₜ dualStandardCoeff M r x) = x :=
  ext_dualStandardCoeff (dualStandardCoeff_sum_dualBasis_tmul (K := K)
    (fun r => dualStandardCoeff M r x))

end CommSemiring

section CommRing

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K : Type*} [CommRing K] {n : ℕ}
variable {M : Type*} [AddCommGroup M] [Module K M]
variable [LieRingModule (Matrix (Fin n) (Fin n) K) M] [LieModule K (Matrix (Fin n) (Fin n) K) M]

/-- **The coefficients of `⁅Eᵢⱼ, x⁆`.** The matrix unit acts on each coefficient, and also moves
the coefficient at `i` to `j` with a sign, since `Eᵢⱼ` sends `e*ᵢ` to `-e*ⱼ`. -/
theorem dualStandardCoeff_lie_single (i j s : Fin n) (x : Module.Dual K (Fin n → K) ⊗[K] M) :
    dualStandardCoeff M s ⁅(single i j 1 : Matrix (Fin n) (Fin n) K), x⁆ =
      ⁅(single i j 1 : Matrix (Fin n) (Fin n) K), dualStandardCoeff M s x⁆ -
        if j = s then dualStandardCoeff M i x else 0 := by
  have h : (dualStandardCoeff M s).comp (LieModule.toEnd K (Matrix (Fin n) (Fin n) K)
      (Module.Dual K (Fin n → K) ⊗[K] M) (single i j 1)) =
      (LieModule.toEnd K (Matrix (Fin n) (Fin n) K) M (single i j 1)).comp (dualStandardCoeff M s) -
        if j = s then dualStandardCoeff M i else 0 := by
    refine TensorProduct.ext' fun f m => ?_
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LieModule.toEnd_apply_apply]
    simp only [LieModule.lie_tmul_right, map_add, dualStandardCoeff_tmul, Module.Dual.lie_apply,
      lie_single_one_pi, lie_smul]
    by_cases hjs : j = s <;> simp [hjs, neg_add_eq_sub]
  by_cases hjs : j = s <;> simpa [hjs] using LinearMap.congr_fun h x

/-- If `Eₖₖ` scales `x` by `μ`, it scales the coefficient at `s` by `μ + εₛ(k)`. -/
theorem lie_single_self_dualStandardCoeff {k : Fin n} {mu : K}
    {x : Module.Dual K (Fin n → K) ⊗[K] M}
    (hx : ⁅(single k k 1 : Matrix (Fin n) (Fin n) K), x⁆ = mu • x) (s : Fin n) :
    ⁅(single k k 1 : Matrix (Fin n) (Fin n) K), dualStandardCoeff M s x⁆ =
      (mu + (Pi.single s 1 : Fin n → K) k) • dualStandardCoeff M s x := by
  have h := dualStandardCoeff_lie_single k k s x
  rw [hx, map_smul, eq_sub_iff_add_eq] at h
  rw [← h]
  by_cases hks : k = s
  · subst hks; simp [add_smul]
  · simp [hks]

/-- If the identity matrix acts on `M` by a scalar `c`, it acts on `V* ⊗ M` by `c - 1`, since it
acts on `V*` by `-1`. -/
theorem one_lie_dual_tensorProduct {c : K} (hc : ∀ m : M,
    ⁅(1 : Matrix (Fin n) (Fin n) K), m⁆ = c • m) (x : Module.Dual K (Fin n → K) ⊗[K] M) :
    ⁅(1 : Matrix (Fin n) (Fin n) K), x⁆ = (c - 1) • x := by
  have h : LieModule.toEnd K (Matrix (Fin n) (Fin n) K) (Module.Dual K (Fin n → K) ⊗[K] M) 1 =
      (c - 1) • LinearMap.id := by
    refine TensorProduct.ext' fun f m => ?_
    rw [LieModule.toEnd_apply_apply, LinearMap.smul_apply, LinearMap.id_apply]
    simp only [LieModule.lie_tmul_right, Module.Dual.one_lie_pi, hc, neg_tmul, tmul_smul]
    rw [sub_smul, one_smul]
    abel
  simpa using LinearMap.congr_fun h x

end CommRing

end TauCeti
