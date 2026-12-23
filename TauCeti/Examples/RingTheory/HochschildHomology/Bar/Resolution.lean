/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import TauCeti.RingTheory.HochschildHomology.Bar.Resolution
import TauCeti.Data.Fin.Tuple.Basic

/-!
# Checks for the bar resolution

* In degree zero, the contracting homotopy is `b' h (a ⊗ b) = a ⊗ b - 1 ⊗ a b`, and `1 ⊗ a b` is
  `h (μ (a ⊗ b))`.
* The differential `Bₙ₊₁(A) → Bₙ(A)` sends `1 ⊗ ⋯ ⊗ 1` to `∑_{i < n + 2} (-1)ⁱ` times `1 ⊗ ⋯ ⊗ 1`.
  For `A = k` these elements are generators, and this is the whole differential.
* For `A = k[x]` with `k` nontrivial, the contracting homotopy does not commute with the left action
  of `x`, so it is not a homotopy of complexes of modules over the enveloping algebra:
  `h (x • (1 ⊗ 1)) = 1 ⊗ x ⊗ 1`, while `x • h (1 ⊗ 1) = x ⊗ 1 ⊗ 1`.
-/

public section

open MulOpposite PiTensorProduct
open scoped TensorProduct

namespace TauCeti.Examples.HochschildBar

universe u

variable {k A : Type u} [CommRing k] [Ring A] [Algebra k A]

/-- `b' (h (a ⊗ b)) = a ⊗ b - 1 ⊗ a b`. -/
example (a b : A) (v : Fin 0 → A) :
    hochschildBarBoundary k A 0 (hochschildBarHomotopy k A 0 (.of (a ⊗ₜ op b) ⊗ₜ tprod k v)) =
      (.of (a ⊗ₜ op b) : InnerBimodule k A) ⊗ₜ tprod k v -
        (.of (1 ⊗ₜ op (a * b)) : InnerBimodule k A) ⊗ₜ tprod k v := by
  rw [eq_sub_iff_add_eq, ← hochschildBarSection_eq_tmul_tprod (k := k) (a * b) v,
    ← hochschildBarAugmentation_tmul_tprod (k := k) a b v]
  exact hochschildBarBoundary_hochschildBarHomotopy_add_hochschildBarSection _

variable (k A) in
/-- The differential of the bar complex multiplies `1 ⊗ ⋯ ⊗ 1` by `∑ᵢ (-1)ⁱ`. For `A = k` this
element generates the term of the bar complex. -/
theorem hochschildBarBoundary_one (n : ℕ) :
    hochschildBarBoundary k A n (.of (1 ⊗ₜ op 1) ⊗ₜ tprod k fun _ ↦ 1) =
      (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ)) •
        ((.of (1 ⊗ₜ op 1) : InnerBimodule k A) ⊗ₜ[k] tprod k fun _ : Fin n ↦ (1 : A)) := by
  rw [hochschildBarBoundary_def, LinearMap.sum_apply, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.smul_apply, hochschildBarFace_apply]
  congr 1
  induction i using Fin.cases with
  | zero =>
    rw [hochschildChainFace_zero_tmul_tprod, InnerBimodule.op_smul_of_tmul, mul_one, Fin.tail_def]
  | succ i =>
    induction i using Fin.lastCases with
    | last =>
      rw [Fin.succ_last, hochschildChainFace_last_tmul_tprod, InnerBimodule.smul_of_tmul, mul_one,
        Fin.init_def]
    | cast j =>
      rw [hochschildChainFace_castSucc_succ_tmul_tprod, Fin.contractNth_castSucc_const, mul_one,
        Function.update_eq_self]

section Polynomial

open Polynomial

variable [Nontrivial k]

/-- For `A = k[x]`, the contracting homotopy does not commute with the left action of `x`. -/
theorem hochschildBarHomotopy_X_smul_ne :
    hochschildBarHomotopy k k[X] 0
        ((X ⊗ₜ[k] op 1 : k[X] ⊗[k] k[X]ᵐᵒᵖ) • (.of (1 ⊗ₜ op 1) ⊗ₜ tprod k isEmptyElim)) ≠
      (X ⊗ₜ[k] op 1 : k[X] ⊗[k] k[X]ᵐᵒᵖ) •
        hochschildBarHomotopy k k[X] 0 (.of (1 ⊗ₜ op 1) ⊗ₜ tprod k isEmptyElim) := by
  intro h
  rw [TensorProduct.smul_tmul', InnerBimodule.tmul_smul_of_tmul, hochschildBarHomotopy_tmul_tprod,
    hochschildBarHomotopy_tmul_tprod, TensorProduct.smul_tmul',
    InnerBimodule.tmul_smul_of_tmul] at h
  -- The last face sends the two sides to `1 ⊗ x` and `x ⊗ 1`, which are separated by evaluating the
  -- first factor at `0` and the second at `1`.
  have h' := congrArg (fun y ↦ Algebra.TensorProduct.lift (aeval (R := k) (0 : k))
    ((aeval (R := k) (1 : k)).comp (AlgEquiv.toOpposite k k[X]).symm.toAlgHom)
    (fun _ _ ↦ .all _ _) (hochschildChainsZeroEquiv k k[X] (InnerBimodule k k[X])
      (hochschildChainFace k k[X] _ 0 (Fin.last 1) y)).toEnveloping) h
  beta_reduce at h'
  rw [hochschildChainFace_last_tmul_tprod, hochschildChainFace_last_tmul_tprod,
    hochschildChainsZeroEquiv_tmul_tprod, hochschildChainsZeroEquiv_tmul_tprod,
    InnerBimodule.smul_of_tmul, InnerBimodule.smul_of_tmul] at h'
  simp [Fin.last_zero] at h'

end Polynomial

end TauCeti.Examples.HochschildBar
