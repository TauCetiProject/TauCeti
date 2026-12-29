/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Mul
public import TauCeti.LinearAlgebra.TensorAlgebra.ToTensorPower

/-!
# Powers of a matrix over the tensor algebra

Let `Γ` be a square matrix with entries in an `R`-module `A`, and read its entries in the tensor
algebra of `A`, as the matrix `Γ.map (TensorAlgebra.ι R)`. The entry from `x` to `z` of the `n`-th
power of this matrix is the sum, over the paths `x = r₀ → r₁ → ⋯ → rₙ = z` of indices, of the
tensors `Γ r₀ r₁ ⊗ ⋯ ⊗ Γ rₙ₋₁ rₙ`. As these tensors are universal for multilinear maps, the power
vanishes exactly when the sum over the paths between any two indices of every multilinear map in
`n` variables, evaluated on the entries of `Γ` along the path, does.

## Main results

* `Matrix.map_ι_pow_apply`: the entries of the powers as sums over paths.
* `Matrix.sum_path_multilinearMap_eq_zero_of_map_ι_pow_eq_zero`: if the `n`-th power vanishes, so
  do the sums over paths of every multilinear map in `n` variables.
* `Fintype.sum_arrow_prod_filter`: a sum over the paths of pairs between two pairs is the iterated
  sum over the paths of first components and the paths of second components.
-/

public section

namespace Fintype

/-- **Paths of pairs are pairs of paths.** A family `r : ι → X × Y` with prescribed values `p` at
`i` and `q` at `j` is a family `u : ι → X` with values `p.1` and `q.1` there together with a family
`v : ι → Y` with values `p.2` and `q.2`. For `ι = Fin (n + 1)`, `i = 0` and `j = Fin.last n`, this
splits a sum over the paths of pairs from `p` to `q` into sums over paths in each factor. -/
theorem sum_arrow_prod_filter {ι X Y M : Type*} [Fintype ι] [DecidableEq ι] [Fintype X]
    [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommMonoid M] (i j : ι) (p q : X × Y)
    (g : (ι → X × Y) → M) :
    ∑ r : ι → X × Y with r i = p ∧ r j = q, g r =
      ∑ u : ι → X with u i = p.1 ∧ u j = q.1,
        ∑ v : ι → Y with v i = p.2 ∧ v j = q.2, g fun t => (u t, v t) := by
  rw [Finset.sum_filter,
    ← (Equiv.arrowProdEquivProdArrow ι (fun _ => X) (fun _ => Y)).symm.sum_comp,
    Fintype.sum_prod_type, Finset.sum_filter]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_filter]
  split_ifs with hu
  · refine Finset.sum_congr rfl fun v _ => if_congr ?_ rfl rfl
    simp [Prod.ext_iff, hu.1, hu.2]
  · refine Finset.sum_eq_zero fun v _ => ite_eq_right fun hr => absurd ?_ hu
    simp only [Equiv.arrowProdEquivProdArrow_symm_apply, Prod.ext_iff] at hr
    exact ⟨hr.1.1, hr.2.1⟩

end Fintype

namespace Matrix

variable {R A X : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A] [Fintype X]
  [DecidableEq X]

/-- **Powers over the tensor algebra are sums over paths.** The entry from `x` to `z` of the `n`-th
power of `Γ`, with its entries read in the tensor algebra, is the sum over the paths
`x = r₀ → r₁ → ⋯ → rₙ = z` of the tensors `Γ r₀ r₁ ⊗ ⋯ ⊗ Γ rₙ₋₁ rₙ`. -/
theorem map_ι_pow_apply (Γ : Matrix X X A) (n : ℕ) (x z : X) :
    (Γ.map (TensorAlgebra.ι R) ^ n) x z =
      ∑ r : Fin (n + 1) → X with r 0 = x ∧ r (Fin.last n) = z,
        TensorAlgebra.tprod R A n fun t => Γ (r t.castSucc) (r t.succ) := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero, Matrix.one_apply, Finset.sum_filter, ← (Equiv.funUnique (Fin 1) X).symm.sum_comp,
      Fintype.sum_eq_single x fun y hy => by simp [hy]]
    simp [TensorAlgebra.tprod_apply]
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply]
    conv_rhs => rw [Finset.sum_filter, ← (Fin.consEquiv fun _ => X).sum_comp,
      Fintype.sum_prod_type, Fintype.sum_eq_single x fun y hy => by simp [hy]]
    -- A path of length `n + 1` from `x` is `x` followed by a path of length `n`, its tail.
    simp only [ih, Finset.mul_sum, Finset.sum_filter, ite_and, Fin.consEquiv_apply, Fin.cons_zero,
      ← Fin.succ_last, Fin.cons_succ, ite_true]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Fintype.sum_eq_single (s 0) fun y hy => by simp [hy.symm]]
    split_ifs <;> simp_all [TensorAlgebra.tprod_apply, List.ofFn_succ]

/-- **A vanishing power kills the sums over paths.** If the `n`-th power of `Γ` over the tensor
algebra vanishes, so does the sum over the paths between two indices of every multilinear map in `n`
variables, evaluated on the entries of `Γ` along the path. -/
theorem sum_path_multilinearMap_eq_zero_of_map_ι_pow_eq_zero {W : Type*} [AddCommMonoid W]
    [Module R W] {Γ : Matrix X X A} {n : ℕ} (hΓ : Γ.map (TensorAlgebra.ι R) ^ n = 0)
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin n => A) W) (x z : X) :
    ∑ r : Fin (n + 1) → X with r 0 = x ∧ r (Fin.last n) = z,
      f (fun t => Γ (r t.castSucc) (r t.succ)) = 0 := by
  -- The tensor algebra contains the tensor power, on which `f` is a linear map.
  have h : ∑ r : Fin (n + 1) → X with r 0 = x ∧ r (Fin.last n) = z,
      PiTensorProduct.tprod R (fun t : Fin n => Γ (r t.castSucc) (r t.succ)) = 0 := by
    refine TensorPower.toTensorAlgebra_injective n ?_
    rw [map_sum, map_zero]
    simp only [TensorPower.toTensorAlgebra_tprod]
    rw [← map_ι_pow_apply, hΓ, Matrix.zero_apply]
  simpa using congrArg (PiTensorProduct.lift f) h

end Matrix
