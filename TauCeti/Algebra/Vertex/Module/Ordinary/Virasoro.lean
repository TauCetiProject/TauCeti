/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Vertex.Module.Ordinary.Basic
public import TauCeti.Algebra.Vertex.Module.Identities
public import TauCeti.Algebra.Vertex.Conformal.SelfProduct

/-!
# Virasoro relations on weak modules of a vertex operator algebra

Let `V` be a vertex operator algebra with conformal vector `ω` and central charge `c`, and let
`M` be a weak `V`-module with Virasoro operators `L(n) = ω_(n+1)`. The module axioms contain no
conformal data, but the module Jacobi identity transports the Virasoro structure of `V`:

* the self products of `ω` in `V` are `ω_(0) ω = T ω`, `ω_(1) ω = 2 ω`, `ω_(2) ω = 0`,
  `ω_(3) ω = (c / 2) 1` and `ω_(j) ω = 0` for `j ≥ 4`;
* the operators `L(n)` on `M` satisfy the Virasoro relations with the same central charge `c`;
* `L(-1)` on `M` implements translation covariance: `[L(-1), v_(n)] = -n v_(n-1)`, that is,
  `[L(-1), Y_M(v, z)] = ∂_z Y_M(v, z)`. The state form `Y_M(L(-1) v, z) = ∂_z Y_M(v, z)` is
  already `L_neg_one_eq_translation` combined with `WeakModule.field_translation`.

## Main results

* `TauCeti.VertexOperatorAlgebraAxioms.ncoeff_field_conformalVector_apply_conformalVector`:
  the self products of the conformal vector.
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

namespace TauCeti.VertexOperatorAlgebraAxioms

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  (A : VertexOperatorAlgebraAxioms K V)

/-- The nonnegative self products of the conformal vector: `ω_(0) ω = T ω`, `ω_(1) ω = 2 ω`,
`ω_(3) ω = (c / 2) 1`, and all others vanish. -/
theorem ncoeff_field_conformalVector_apply_conformalVector (j : ℕ) :
    ((A.field A.conformalVector)[[j]]) A.conformalVector =
      if j = 0 then A.translation A.conformalVector else
        if j = 1 then (2 : K) • A.conformalVector else
          if j = 3 then (A.centralCharge / 2) • A.vacuum else 0 := by
  have hc : algebraMap ℚ K (1 / 2) * A.centralCharge = A.centralCharge / 2 := by
    rw [eq_ratCast (algebraMap ℚ K)]
    push_cast
    ring
  rw [← hc]
  refine FormalVertexAxioms.self_product_of_virasoro A.toFormalVertexAxioms _ _
    (fun m n ↦ ?_) j
  rw [A.virasoro m n, eq_ratCast (algebraMap ℚ K)]
  push_cast
  congr 2
  ring_nf

end TauCeti.VertexOperatorAlgebraAxioms

namespace TauCeti.FormalVertexAxioms.WeakModule

variable {K V M : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  [AddCommGroup M] [Module K M] {A : VertexOperatorAlgebraAxioms K V}

/-- The Virasoro relations on a weak module, with the central charge of the vertex operator
algebra. -/
theorem lie_L (B : A.WeakModule M) (m n : ℤ) :
    ⁅B.L m, B.L n⁆ = ((m : K) - n) • B.L (m + n) +
      (if m + n = 0 then (((m : K) ^ 3 - m) / 12 * A.centralCharge) • (1 : Module.End K M)
        else 0) := by
  have hself := A.ncoeff_field_conformalVector_apply_conformalVector
  have hN (i : ℕ) (hi : 4 ≤ i) :
      ((A.field A.conformalVector)[[(i : ℤ)]]) A.conformalVector = 0 := by
    simp [hself, show i ≠ 0 by omega, show i ≠ 1 by omega, show i ≠ 3 by omega]
  rw [L_def, L_def, L_def, B.lie_ncoeff_field_eq_sum _ _ _ _ hN]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hself, Nat.cast_zero,
    Nat.cast_one, Nat.cast_ofNat, ↓reduceIte, Nat.reduceEqDiff, OfNat.ofNat_ne_zero, one_ne_zero,
    OfNat.ofNat_ne_one, map_smul, map_zero, Pi.smul_apply, Pi.zero_apply, smul_zero, add_zero,
    Ring.choose_zero_right, Ring.choose_one_right, one_smul, B.ncoeff_field_translation,
    B.ncoeff_field_vacuum]
  rw [show m + 1 + (n + 1) - (0 : ℤ) - 1 = m + n + 1 by omega,
    show m + 1 + (n + 1) - (1 : ℤ) = m + n + 1 by omega]
  simp only [show m + 1 + (n + 1) - (3 : ℤ) = -1 ↔ m + n = 0 by omega]
  simp only [← Int.cast_smul_eq_zsmul K]
  split_ifs with h
  · rw [TauCeti.Ring.intCast_choose_add_one_three, eq_ratCast (algebraMap ℚ K)]
    obtain rfl : n = -m := by omega
    push_cast
    module
  · push_cast
    module

/-- `L(-1)` implements translation covariance on a weak module: `[L(-1), v_(n)] = -n v_(n-1)`. -/
theorem lie_L_neg_one_ncoeff_field (B : A.WeakModule M) (a : V) (n : ℤ) :
    ⁅B.L (-1), (B.field a)[[n]]⁆ = (-n) • (B.field a)[[n - 1]] := by
  apply LinearMap.ext
  intro x
  have h := B.ncoeff_field_comp_apply_sub_eq_finsum A.conformalVector a x 0 n
  rw [finsum_eq_single _ 0 (fun i hi ↦ by
    simp [Ring.choose_zero_pos ℤ (Nat.pos_of_ne_zero hi)])] at h
  have hT : ((A.field A.conformalVector)[[0]]) a = A.translation a := by
    rw [← A.L_neg_one_eq_translation, A.L_def, neg_add_cancel]
  simp only [LieRing.of_associative_ring_bracket, LinearMap.sub_apply, mul_apply_eq_comp,
    L_def, neg_add_cancel, LinearMap.smul_apply, h]
  simp [hT]

end TauCeti.FormalVertexAxioms.WeakModule
