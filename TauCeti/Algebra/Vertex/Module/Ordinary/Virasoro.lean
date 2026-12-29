/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Vertex.Module.Ordinary.Basic
public import TauCeti.Algebra.Vertex.Conformal.SelfProduct
import TauCeti.Algebra.BigOperators.Finprod
import Mathlib.Tactic.Module

/-!
# Virasoro relations on weak modules of a vertex operator algebra

Let `V` be a vertex operator algebra with conformal vector `ω` and central charge `c`, and let
`M` be a weak `V`-module with Virasoro operators `L(n) = ω_(n+1)`. The module Jacobi identity and
the conformal vector's self products give the Virasoro commutator on the module
with the same central charge. Its zero-mode commutator gives translation covariance
under `L(-1)`.

## Main results

* `TauCeti.FormalVertexAxioms.WeakModule.lie_L`: the Virasoro relations on a weak module.
* `TauCeti.FormalVertexAxioms.WeakModule.lie_L_neg_one_ncoeff_field`: translation covariance
  of the modes of a weak module under `L(-1)`.

## References

* Y.-Z. Huang, J. Lepowsky, L. Zhang, *Logarithmic tensor category theory for generalized
  modules for a conformal vertex algebra, I*, arXiv:1012.4193v3, Definition 2.9 (module for a
  conformal vertex algebra) and Remark 2.10: the Virasoro relations for a module action follow
  from those of `V`, the Jacobi identities and the `L(-1)`-derivative properties.
-/

public section

noncomputable section

open scoped VertexOperator

namespace TauCeti.FormalVertexAxioms.WeakModule

variable {K V M : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  [AddCommGroup M] [Module K M] {A : VertexOperatorAlgebraAxioms K V}

/-- The Virasoro relations on a weak module, with the central charge of the vertex operator
algebra. -/
theorem lie_L (B : A.WeakModule M) (m n : ℤ) :
    ⁅B.L m, B.L n⁆ = ((m : K) - n) • B.L (m + n) +
      (if m + n = 0 then (((m : K) ^ 3 - m) / 12 * A.centralCharge) • (1 : Module.End K M)
        else 0) := by
  have hself (j : ℕ) :
      ((A.field A.conformalVector)[[j]]) A.conformalVector =
        if j = 0 then A.translation A.conformalVector else
          if j = 1 then (2 : K) • A.conformalVector else
            if j = 3 then (algebraMap ℚ K (1 / 2) * A.centralCharge) • A.vacuum else 0 := by
    simpa only [eq_ratCast (algebraMap ℚ K), Rat.cast_div, Rat.cast_one, Rat.cast_ofNat,
      Rat.cast_inv, mul_one, one_div, div_eq_inv_mul] using
        A.ncoeff_field_conformalVector_apply_conformalVector j
  simpa only [L_def, eq_ratCast (algebraMap ℚ K), Rat.cast_div, Rat.cast_one, Rat.cast_ofNat,
    Rat.cast_inv, mul_one, one_div, div_eq_inv_mul] using
      B.virasoro_of_self_product A.conformalVector A.centralCharge hself m n

/-- `L(-1)` implements translation covariance on a weak module: `[L(-1), v_(n)] = -n v_(n-1)`. -/
theorem lie_L_neg_one_ncoeff_field (B : A.WeakModule M) (a : V) (n : ℤ) :
    ⁅B.L (-1), (B.field a)[[n]]⁆ = (-n) • (B.field a)[[n - 1]] := by
  have hT : ((A.field A.conformalVector)[[0]]) a = A.translation a := by
    rw [← A.L_neg_one_eq_translation, A.L_def, neg_add_cancel]
  rw [L_def, neg_add_cancel, B.lie_ncoeff_zero_field, hT, B.ncoeff_field_translation]

/-- The L(1) commutator with a mode of a homogeneous state in a weak module. -/
theorem lie_L_one_ncoeff_field {p : ℤ} {u : V} (B : A.WeakModule M)
    (hu : u ∈ A.grading p) (s : ℤ) :
    ⁅B.L 1, (B.field u)[[s]]⁆ =
      (B.field (A.L 1 u))[[s]] + ((2 * p - s - 2 : ℤ) : K) • (B.field u)[[s + 1]] := by
  apply LinearMap.ext
  intro x
  simp only [B.L_def, one_add_one_eq_two, LieRing.of_associative_ring_bracket,
    LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.add_apply, LinearMap.smul_apply]
  rw [B.ncoeff_field_comp_apply_sub_eq_finsum,
    TauCeti.finsum_eq_sum_range_of_forall_eq_zero (K := 3) (fun i hi ↦ by
      have hchoose : Ring.choose (2 : ℤ) i = (Nat.choose 2 i : ℤ) := Ring.choose_natCast 2 i
      rw [hchoose, Nat.choose_eq_zero_of_lt (show 2 < i from hi)]
      simp)]
  have hL (i : ℤ) : (A.field A.conformalVector)[[i]] = A.L (i - 1) := by
    rw [A.L_def, sub_add_cancel]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [hL]
  have hc (i : ℕ) : Ring.choose (2 : ℤ) i = (Nat.choose 2 i : ℤ) :=
    Ring.choose_natCast 2 i
  norm_num [hc, A.L_neg_one_eq_translation, A.L_zero_apply hu,
    B.ncoeff_field_translation, map_smul, Pi.smul_apply,
    LinearMap.smul_apply, two_smul, add_comm (2 : ℤ) s, add_sub_assoc]
  simp only [← Int.cast_smul_eq_zsmul K]
  module

end TauCeti.FormalVertexAxioms.WeakModule
