/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.CongruenceBCHGroup
public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Exponential.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Gauge.Exponential
import TauCeti.Algebra.Lie.AdjointAction.Basic

/-!
# The gauge action of the congruence subgroups

Let `G` be an affine group over a `ℚ`-algebra `k`, with coordinate Hopf algebra `H`, and let `R` be
a commutative `k`-algebra. For `N ≥ 1` every point of the congruence subgroup `K_N(R)` of `G(R⟦t⟧)`
is the exponential `exp d` of a unique tangent vector `d` with values in `(t ^ N)`
(`TauCeti.HopfAlgebra.congruenceLoopExpEquiv`). This file computes its gauge action. For every
`k`-derivation `D` of `R⟦t⟧`, the point `exp d` carries the connection `D + A` to `D + A'`, where

`A' = A + ∑ₙ (ad d)ⁿ (⁅d, A⁆ - d′) / (n + 1)!`

and `d′` is the derivative of `d` along `D`. The series converges `t`-adically, and the result is
stated as an estimate for its partial sums: the partial sum of length `K` agrees with `A'` modulo
`t ^ M` as soon as `M ≤ N * K`
(`TauCeti.HopfAlgebra.pointGauge_congruenceLoopExpEquiv_sub_mem`). For `D = 0` this is the
exponential series of the adjoint action, and for `A = 0` that of the logarithmic derivative.

A derivation of `R⟦t⟧`, such as `d/dt`, need not act on `R⟦t⟧ ⧸ (t ^ M)`, but `t D` does. So the
formula is proved for `t D` modulo `t ^ (M + 1)`, where the exponential is the finite one
(`Derivation.pointGauge_of_toConv_eq_exp`), and then divided by `t`.

## Main results

* `TauCeti.HopfAlgebra.pointGauge_congruenceLoopExpEquiv_sub_mem`: the gauge action of `exp d`.
* `TauCeti.HopfAlgebra.adDerivation_congruenceLoopExpEquiv_sub_mem`: the adjoint action of `exp d`.
* `TauCeti.HopfAlgebra.pointRightLogDeriv_congruenceLoopExpEquiv_sub_mem`: the logarithmic
  derivative of `exp d`.

## References

* E. Frenkel, *Langlands correspondence for loop groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §1.2.4, (1.2-4), for the gauge action, and §1.3.1 for the congruence subgroups.
-/

public section

open WithConv PowerSeries Finset
open scoped Nat

namespace TauCeti.HopfAlgebra

open _root_.TauCeti.Bialgebra

variable {k H R : Type*} [CommRing k] [Algebra ℚ k] [CommRing H] [_root_.HopfAlgebra k H]
  [CommRing R] [Algebra k R] [Algebra ℚ R] {N : ℕ}

local notation "𝔩[" N "]" => congruenceTangent k H (Ideal.span {(X : R⟦X⟧) ^ N})

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The gauge formula modulo `t ^ M` for a derivation `D` which preserves `(t ^ M)`, and hence acts
on `R⟦t⟧ ⧸ (t ^ M)`. -/
private theorem pointGauge_sub_mem_of_map_mem (D : Derivation k R⟦X⟧ R⟦X⟧) (hN : N ≠ 0) (d : 𝔩[N])
    (A : Derivation k H (CounitAlgebra k H R⟦X⟧)) {M K : ℕ} (hK : M ≤ N * K)
    (hD : ∀ f : R⟦X⟧, X ^ M ∣ f → X ^ M ∣ D f) :
    D.pointGauge (congruenceLoopExpEquiv k H R hN d) A -
      (A + ∑ n ∈ range K, algebraMap ℚ k ((n + 1)! : ℚ)⁻¹ •
        (LieAlgebra.ad k _ (d : Derivation k H (CounitAlgebra k H R⟦X⟧)) ^ n)
          (⁅(d : Derivation k H (CounitAlgebra k H R⟦X⟧)), A⁆ - D.tangentDeriv d)) ∈ 𝔩[M] := by
  set I := Ideal.span {(X : R⟦X⟧) ^ M}
  let π := Ideal.Quotient.mkₐ k I
  have hπ : Function.Surjective π := Ideal.Quotient.mkₐ_surjective k I
  let D' : Derivation k (R⟦X⟧ ⧸ I) (R⟦X⟧ ⧸ I) := Derivation.liftOfSurjective hπ (d := D) fun f hf ↦
    Ideal.Quotient.eq_zero_iff_mem.2 <| Ideal.mem_span_singleton.2 <| hD f <|
      Ideal.mem_span_singleton.1 <| Ideal.Quotient.eq_zero_iff_mem.1 hf
  have hD' (f : R⟦X⟧) : D' (π f) = π (D f) := Derivation.liftOfSurjective_apply hπ _ f
  let δ := Derivation.toConvLieHom (d : Derivation k H (CounitAlgebra k H R⟦X⟧))
  have hconv : Derivation.toConvLieHom (Derivation.mapValue π
      (d : Derivation k H (CounitAlgebra k H R⟦X⟧))) = π.convPostcomp δ :=
    Derivation.toConvLieHom_mapValue π _
  have hexp : toConv (AlgHom.mapValue π (congruenceLoopExpEquiv k H R hN d :
      WithConv (H →ₐ[k] R⟦X⟧))).ofConv.toLinearMap = IsNilpotent.exp (π.convPostcomp δ) := by
    simp only [δ, Derivation.toConvLieHom_apply]
    rw [← convPostcomp_mkₐ_congruenceLoopExpEquiv_apply hN]
    exact ofConv_injective (LinearMap.ext fun h ↦ by simp [π, I])
  rw [← hconv] at hexp
  have had : LieAlgebra.ad k _ (Derivation.mapValue π
      (d : Derivation k H (CounitAlgebra k H R⟦X⟧))) ^ K = 0 :=
    ad_mapValue_mkₐ_pow_eq_zero (by
      rw [Ideal.span_singleton_pow, ← pow_mul]
      exact Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow X hK)) d.property
  rw [mem_congruenceTangent_iff_mapValue_eq_zero, map_sub, sub_eq_zero,
    Derivation.mapValue_pointGauge D π D' hD', D'.pointGauge_of_toConv_eq_exp hexp,
    LieDerivation.expGauge_eq_sum _ had]
  simp only [map_add, map_sum, map_smul, map_sub, Derivation.mapValue_ad_pow,
    Derivation.mapValue_lie, Derivation.tangentLieDerivation_apply,
    Derivation.mapValue_tangentDeriv D π D' hD', π, I]

/-- **The gauge action of the congruence subgroup.** Let `d` be a tangent vector with values in
`(t ^ N)`, `N ≥ 1`, and let `D` be a derivation of `R⟦t⟧`. The loop `exp d` carries the connection
`D + A` to `D + A'`, where `A' = A + ∑ₙ (ad d)ⁿ (⁅d, A⁆ - d′) / (n + 1)!`: the partial sum of length
`K` agrees with `A'` modulo `t ^ M` as soon as `M ≤ N * K`. -/
theorem pointGauge_congruenceLoopExpEquiv_sub_mem (D : Derivation k R⟦X⟧ R⟦X⟧) (hN : N ≠ 0)
    (d : 𝔩[N]) (A : Derivation k H (CounitAlgebra k H R⟦X⟧)) {M K : ℕ} (hK : M ≤ N * K) :
    D.pointGauge (congruenceLoopExpEquiv k H R hN d) A -
      (A + ∑ n ∈ range K, algebraMap ℚ k ((n + 1)! : ℚ)⁻¹ •
        (LieAlgebra.ad k _ (d : Derivation k H (CounitAlgebra k H R⟦X⟧)) ^ n)
          (⁅(d : Derivation k H (CounitAlgebra k H R⟦X⟧)), A⁆ - D.tangentDeriv d)) ∈ 𝔩[M] := by
  -- `D` need not preserve `(t ^ (M + 1))`, but `t D` does. One more term of the series makes up for
  -- the division by `t`, and this term has level `t ^ M`.
  have hD (f : R⟦X⟧) (hf : X ^ (M + 1) ∣ f) : X ^ (M + 1) ∣ ((X : R⟦X⟧) • D) f := by
    obtain ⟨f, rfl⟩ := hf
    rw [_root_.smul_apply, D.leibniz, D.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
    exact ⟨X * D f + ((M + 1 : ℕ) : R⟦X⟧) * D X * f, by push_cast; ring⟩
  have key := pointGauge_sub_mem_of_map_mem ((X : R⟦X⟧) • D) hN d ((X : R⟦X⟧) • A)
    (K := K + 1) (by grind [Nat.mul_succ, Nat.pos_of_ne_zero hN]) hD
  have hX (e : Derivation k H (CounitAlgebra k H R⟦X⟧)) (he : (X : R⟦X⟧) • e ∈ 𝔩[M + 1]) :
      e ∈ 𝔩[M] := by
    rw [mem_congruenceTangent_span_X_pow_iff] at he ⊢
    intro h
    have := he h
    rw [algEquivSelf_derivation_smul_apply, pow_succ'] at this
    obtain ⟨f, hf⟩ := this
    exact ⟨f, X_mul_cancel (hf.trans (mul_assoc _ _ _))⟩
  suffices h : D.pointGauge (congruenceLoopExpEquiv k H R hN d) A -
      (A + ∑ n ∈ range (K + 1), algebraMap ℚ k ((n + 1)! : ℚ)⁻¹ •
        (LieAlgebra.ad k _ (d : Derivation k H (CounitAlgebra k H R⟦X⟧)) ^ n)
          (⁅(d : Derivation k H (CounitAlgebra k H R⟦X⟧)), A⁆ - D.tangentDeriv d)) ∈ 𝔩[M] by
    have hK' := add_mem h (Submodule.smul_of_tower_mem (𝔩[M]).toSubmodule
      (algebraMap ℚ k ((K + 1)! : ℚ)⁻¹) (ad_pow_apply_mem_congruenceTangent_span_X_pow hK d
        (⁅(d : Derivation k H (CounitAlgebra k H R⟦X⟧)), A⁆ - D.tangentDeriv d)))
    rwa [sum_range_succ, ← add_assoc, ← sub_sub, sub_add_cancel] at hK'
  refine hX _ ?_
  convert key using 1
  rw [Derivation.smul_tangentDeriv, lie_smul, ← smul_sub]
  simp only [LieAlgebra.ad_pow_apply_smul]
  simp only [Derivation.pointGauge_def, Derivation.pointRightLogDeriv_smul,
    ← Derivation.adRepresentation_apply, map_smul, smul_sub, smul_add, smul_sum,
    smul_comm (X : R⟦X⟧)]

/-- **The adjoint action of the congruence subgroup** is the exponential of the adjoint action of
its Lie algebra: `Ad (exp d) A` agrees with `∑_{n < K} (ad d)ⁿ A / n!` modulo `t ^ M` as soon as
`M ≤ N * K`. -/
theorem adDerivation_congruenceLoopExpEquiv_sub_mem (hN : N ≠ 0) (d : 𝔩[N])
    (A : Derivation k H (CounitAlgebra k H R⟦X⟧)) {M K : ℕ} (hK : M ≤ N * K) :
    Derivation.adDerivation R⟦X⟧ ((CounitAlgebra.pointsMulEquiv k H R⟦X⟧).symm
        (congruenceLoopExpEquiv k H R hN d : WithConv (H →ₐ[k] R⟦X⟧))) A -
      ∑ n ∈ range K, algebraMap ℚ k (n ! : ℚ)⁻¹ •
        (LieAlgebra.ad k _ (d : Derivation k H (CounitAlgebra k H R⟦X⟧)) ^ n) A ∈ 𝔩[M] := by
  -- The derivation `0` is `0 • 0`, so its logarithmic derivatives and derivatives vanish.
  have hD (D : Derivation k R⟦X⟧ R⟦X⟧) : (0 : R⟦X⟧) • D = 0 := zero_smul _ D
  have h1 := Derivation.pointRightLogDeriv_smul (0 : Derivation k R⟦X⟧ R⟦X⟧) 0
    (congruenceLoopExpEquiv k H R hN d : WithConv (H →ₐ[k] R⟦X⟧))
  have h2 := Derivation.smul_tangentDeriv (0 : Derivation k R⟦X⟧ R⟦X⟧) (0 : R⟦X⟧)
    (d : Derivation k H (CounitAlgebra k H R⟦X⟧))
  rw [hD, zero_smul] at h1 h2
  have key := pointGauge_congruenceLoopExpEquiv_sub_mem 0 hN d A hK
  rw [Derivation.pointGauge_def, h1, h2, sub_zero, sub_zero] at key
  have hK' := add_mem key (Submodule.smul_of_tower_mem (𝔩[M]).toSubmodule
    (algebraMap ℚ k (K ! : ℚ)⁻¹) (ad_pow_apply_mem_congruenceTangent_span_X_pow hK d A))
  have hsum : A + ∑ n ∈ range K, algebraMap ℚ k ((n + 1)! : ℚ)⁻¹ •
      (LieAlgebra.ad k _ (d : Derivation k H (CounitAlgebra k H R⟦X⟧)) ^ n)
        ⁅(d : Derivation k H (CounitAlgebra k H R⟦X⟧)), A⁆ =
      ∑ n ∈ range (K + 1), algebraMap ℚ k (n ! : ℚ)⁻¹ •
        (LieAlgebra.ad k _ (d : Derivation k H (CounitAlgebra k H R⟦X⟧)) ^ n) A := by
    rw [sum_range_succ', add_comm]
    simp only [pow_succ, mul_apply_eq_comp, LieAlgebra.ad_apply, pow_zero, one_apply_eq_self,
      Nat.factorial_zero, Nat.cast_one, inv_one, map_one, one_smul]
  rwa [hsum, sum_range_succ, ← sub_sub, sub_add_cancel] at hK'

/-- **The logarithmic derivative of the congruence subgroup**: `dlog (exp d)` agrees with
`∑_{n < K} (ad d)ⁿ (d′) / (n + 1)!` modulo `t ^ M` as soon as `M ≤ N * K`. -/
theorem pointRightLogDeriv_congruenceLoopExpEquiv_sub_mem (D : Derivation k R⟦X⟧ R⟦X⟧) (hN : N ≠ 0)
    (d : 𝔩[N]) {M K : ℕ} (hK : M ≤ N * K) :
    D.pointRightLogDeriv (congruenceLoopExpEquiv k H R hN d : WithConv (H →ₐ[k] R⟦X⟧)) -
      ∑ n ∈ range K, algebraMap ℚ k ((n + 1)! : ℚ)⁻¹ •
        (LieAlgebra.ad k _ (d : Derivation k H (CounitAlgebra k H R⟦X⟧)) ^ n)
          (D.tangentDeriv d) ∈ 𝔩[M] := by
  have key := neg_mem (pointGauge_congruenceLoopExpEquiv_sub_mem D hN d 0 hK)
  simp only [Derivation.pointGauge_zero, lie_zero, zero_sub, map_neg, smul_neg, sum_neg_distrib,
    zero_add] at key
  rwa [neg_sub, neg_sub_neg] at key

end TauCeti.HopfAlgebra
