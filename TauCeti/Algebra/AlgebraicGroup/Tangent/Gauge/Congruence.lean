/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Congruence
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Gauge.Infinitesimal
import TauCeti.Algebra.Coalgebra.Convolution.Ideal

/-!
# Gauge transformations by congruence points

Let `H` be the coordinate ring of an affine group `G` over `R`, let `D` be a derivation of a
commutative `R`-algebra `B`, and let `I` be an ideal of `B`. This file computes the gauge
transform of a connection `D + A` by a point `g` of the congruence subgroup `G(B)_I` up to first
order in `g`.

Let `D` map `I` into itself. Then `g` changes `A` only by a tangent vector with values in `I`. If
`g` agrees with `1 + d` modulo a smaller ideal `J ⊇ I * I` that `D` maps into itself, for a tangent
vector `d` with values in `I`, then modulo `J` the change is `⁅d, A⁆ - d′`, where `d′` is the
derivative of `d` along `D`.

For `B = R⟦t⟧`, `I = (t ^ n)` and `J = (t ^ (n + 1))`, the hypotheses on `D` hold for the
derivations `t ^ s d/dt` with `s ≥ 1`, which belong to connections with a pole of order `s`. Then
`exp (t ^ n x)`, for constant `x`, fixes the coefficients of `A` below `t ^ n`. It adds `⁅x, A(0)⁆`
to the coefficient of `t ^ n` if `s ≥ 2`, and `⁅x, A(0)⁆ - n x` if `s = 1`.

## Main results

* `Derivation.pointGauge_sub_sub_mem_congruenceTangent`: the first-order change of a connection.
* `Derivation.pointGauge_sub_mem_congruenceTangent`: a congruence point of level `I` fixes a
  connection modulo `I`.

## References

* E. Frenkel and X. Zhu, *Any flat bundle on a punctured disc has an oper structure*,
  Math. Res. Lett. **17** (2010), 27–37.
-/

public section

open TauCeti WithConv TauCeti.HopfAlgebra TauCeti.Bialgebra

namespace Derivation

variable {R H B : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]
  [CommRing B] [Algebra R B] (D : Derivation R B B)

/-- **The first-order change of a connection under a congruence point.** Let `I` and `J` be ideals
with `I * I ≤ J` that the derivation `D` maps into themselves. Let `g` be a point of the congruence
subgroup of level `I`, and `d` a tangent vector with values in `I`, such that `g` agrees with
`1 + d` modulo `J`. Then the gauge transform of `A` by `g` agrees with `A + ⁅d, A⁆ - d′` modulo `J`,
where `d′` is the derivative of `d` along `D`. -/
theorem pointGauge_sub_sub_mem_congruenceTangent {I J : Ideal B} (hIJ : I * I ≤ J)
    (hDI : ∀ b ∈ I, D b ∈ I) (hDJ : ∀ b ∈ J, D b ∈ J) {g : WithConv (H →ₐ[R] B)}
    (hg : g ∈ congruenceSubgroup R H I)
    {d : Derivation R H (Bialgebra.CounitAlgebra R H B)} (hd : d ∈ congruenceTangent R H I)
    (hgd : ∀ h, g.ofConv h - algebraMap R B (Coalgebra.counit h) -
      Bialgebra.CounitAlgebra.algEquivSelf R H B (d h) ∈ J)
    (A : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    D.pointGauge g A - A - (⁅d, A⁆ - D.tangentDeriv d) ∈ congruenceTangent R H J := by
  set τ := fun e : Derivation R H (Bialgebra.CounitAlgebra R H B) ↦
    toConv ((Bialgebra.CounitAlgebra.algEquivSelf R H B).toLinearMap ∘ₗ
      (e : H →ₗ[R] Bialgebra.CounitAlgebra R H B)) with hτ
  set t := toConv g.ofConv.toLinearMap
  set t' := toConv (g⁻¹).ofConv.toLinearMap
  set Dg := toConv ((D : B →ₗ[R] B) ∘ₗ g.ofConv.toLinearMap)
  have ht : t * t' = 1 := algHom_toConv_mul_toConv_inv g
  have hgauge : Dg = t * τ A - τ (D.pointGauge g A) * t := D.pointGauge_eq_iff.1 rfl
  have hlie : τ ⁅d, A⁆ = τ d * τ A - τ A * τ d := toConv_algEquivSelf_comp_lie d A
  have hsub (x y : Derivation R H (Bialgebra.CounitAlgebra R H B)) : τ (x - y) = τ x - τ y := by
    simp only [hτ, Derivation.coe_sub_linearMap, LinearMap.comp_sub, toConv_sub]
  have key : τ (D.pointGauge g A - A - (⁅d, A⁆ - D.tangentDeriv d)) =
      ((t - 1 - τ d) * τ A - τ A * (t - 1 - τ d) - (Dg - τ (D.tangentDeriv d))) * t' +
        τ (⁅d, A⁆ - D.tangentDeriv d) * (t' - 1) := by
    simp only [hsub]
    rw [hgauge, hlie]
    linear_combination (norm := noncomm_ring) (τ A - τ (D.pointGauge g A)) * ht
  have hgd' : (Ideal.Quotient.mkₐ R J).convPostcomp (t - 1 - τ d) = 0 :=
    Ideal.Quotient.convPostcomp_mkₐ_eq_zero_iff.2 (by simpa [t, hτ] using hgd)
  have hDg : (Ideal.Quotient.mkₐ R J).convPostcomp (Dg - τ (D.tangentDeriv d)) = 0 :=
    Ideal.Quotient.convPostcomp_mkₐ_eq_zero_iff.2 fun x ↦ by
      have hx := hDJ _ (hgd x)
      rw [map_sub, map_sub, D.map_algebraMap, sub_zero, ← algEquivSelf_tangentDeriv_apply] at hx
      simpa [Dg, hτ] using hx
  have hd' : ⁅d, A⁆ - D.tangentDeriv d ∈ congruenceTangent R H I :=
    sub_mem (lie_mem_left _ _ _ d A hd) (mem_congruenceTangent_iff.2 fun x ↦ by
      rw [algEquivSelf_tangentDeriv_apply]
      exact hDI _ (mem_congruenceTangent_iff.1 hd x))
  have hc : (Ideal.Quotient.mkₐ R J).convPostcomp
      (τ (⁅d, A⁆ - D.tangentDeriv d) * (t' - 1)) = 0 :=
    Ideal.Quotient.convPostcomp_mkₐ_eq_zero_iff.2 fun x ↦
      hIJ (LinearMap.convMul_apply_mem_ideal_mul (mem_congruenceTangent_iff_toConv.1 hd')
        (mem_congruenceSubgroup_iff_toLinearMap_sub_one.1 (inv_mem hg)) x)
  rw [mem_congruenceTangent_iff_toConv]
  refine Ideal.Quotient.convPostcomp_mkₐ_eq_zero_iff.1 ((congrArg _ key).trans ?_)
  simp only [map_add, map_mul _ (_ - _ : WithConv (H →ₗ[R] B)) t', map_sub _ (_ - _) (Dg - _),
    map_sub _ (_ * _) (_ * _), map_mul _ _ (τ A), map_mul _ (τ A), hgd', hDg, hc, zero_mul,
    mul_zero, sub_zero, add_zero]

/-- **A congruence point fixes connections to its level**: if `D` maps `I` into itself, the gauge
transform of `A` by a point congruent to `1` modulo `I` agrees with `A` modulo `I`. -/
theorem pointGauge_sub_mem_congruenceTangent {I : Ideal B} (hD : ∀ b ∈ I, D b ∈ I)
    {g : WithConv (H →ₐ[R] B)} (hg : g ∈ congruenceSubgroup R H I)
    (A : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    D.pointGauge g A - A ∈ congruenceTangent R H I := by
  simpa using D.pointGauge_sub_sub_mem_congruenceTangent Ideal.mul_le_left hD hD hg
    (zero_mem _) (fun h ↦ by
      rw [zero_apply, map_zero, sub_zero]; exact mem_congruenceSubgroup_iff.1 hg h) A

end Derivation
