/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Vortex.FramedGauge.RealChart
public import TauCeti.Analysis.Sobolev.Semiclassical.Extension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Calculus.IteratedFDeriv.Postcomposition
import TauCeti.Analysis.Sobolev.BesselPotential.Plancherel
import TauCeti.Analysis.Sobolev.Wkp.Classical

/-!
# Classical fields and exterior extensions in the Sobolev space of framed vortex fields

Let `k` be a natural number and `A_m^k = x_m + H^k(ℂ; iT*ℂ ⊕ ℂ)` the affine Sobolev space of
framed degree-`m` plane vortex fields, whose continuous fields form
`TauCeti.Vortex.SobolevFieldSpace f m k`, recorded by their real coordinates in `(H^k_ℝ)⁴`
(`TauCeti.Vortex.SobolevFieldSpace.realSubRef`). Fields built by hand, such as a field controlled
on a disc and continued by a vortex outside it, are controlled by the classical `L²` norms of their
derivatives, the semiclassical Sobolev norm `‖·‖_{k,1}` at scale one
(`TauCeti.semiclassicalSobolevNorm`). This file compares the two.

**Classical fields.** If `x` lies in `A_m^k` and `w - x` is of class `Cᵏ` with square-integrable
derivatives through order `k`, then `w` lies in `A_m^k`
(`TauCeti.Vortex.mem_framedFieldSpace_of_memLp_iteratedFDeriv_sub`, in
`TauCeti.Analysis.PDE.Vortex.FieldSpace`). For two continuous fields of `A_m^k` whose difference
is of this kind, the distance of their real coordinates is bounded by the classical norm of the
difference,

`‖y - x‖_{(H^k_ℝ)⁴} ≤ (1 + 2 / (2π)²)^{k/2} ‖y - x‖_{k,1}`

(`TauCeti.Vortex.SobolevFieldSpace.norm_realSubRef_sub_le`). Each coordinate of the difference
is a `W^{k,2}` function whose norm is at most the sum of the `L²` norms of its derivatives
(`TauCeti.Wkp.exists_value_ae_eq_and_norm_le`), and the `H^k` norm is at most
`(1 + n / (2π)²)^{k/2}` times the `W^{k,2}` norm in dimension `n`, by Plancherel's theorem
(`TauCeti.Wkp.norm_toBesselPotentialSpace_le_sqrt_pow_mul_norm`).

**Exterior extensions.** With a smooth bump function `φ` on `ℂ`, the exterior extension
`E u = x + φ (ρ⁻¹ • (· - x₀)) • (u - x)` of a field `u` by a continuous field `x` of `A_m^k`
(`ContDiffBump.exteriorExtension`) agrees with `u` on the disc of radius `ρ φ.rIn` about `x₀` and
with `x` off the disc of radius `ρ φ.rOut`. When `u - x` is of class `Cᵏ`, `E u` is a continuous
field of `A_m^k`, as long as the derivatives of `u - x` through order `k` are square integrable on
the larger disc only, and for `ρ ≥ 1`

`‖E u - x‖_{(H^k_ℝ)⁴} ≤ (1 + 2 / (2π)²)^{k/2} (k + 1) 2ᵏ B ‖u - x‖_{k,1,B[x₀, ρ φ.rOut]}`

(`TauCeti.Vortex.SobolevFieldSpace.exists_coe_eq_exteriorExtension_and_norm_realSubRef_sub_le`),
where `B` bounds the derivatives of `φ` through order `k`
(`ContDiffBump.semiclassicalSobolevNorm_exteriorExtension_sub_le`). Only the values of `u` on the
disc enter, and the constant depends on neither `x`, `x₀` nor `ρ`.

## Main results

* `TauCeti.Vortex.SobolevFieldSpace.norm_realSubRef_sub_le`: the distance of real coordinates is
  bounded by the classical Sobolev norm of the difference.
* `TauCeti.Vortex.SobolevFieldSpace.exists_coe_eq_exteriorExtension_and_norm_realSubRef_sub_le`:
  exterior extensions are fields of `A_m^k`, close to the exterior field when the field is close
  to it on the disc.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., Graduate Studies in Mathematics 19,
  American Mathematical Society, 2010, §5.4 (extensions).
* C. H. Taubes, *Gr ⇒ SW: from pseudo-holomorphic curves to Seiberg–Witten solutions*,
  J. Differential Geom. 51 (1999), 203–334.
-/

public section

noncomputable section

namespace TauCeti.Vortex

open BesselPotentialSpace MeasureTheory Metric Module Real TemperedDistribution
open scoped BesselPotentialSpace

variable {f : ContDiffBump (0 : ℝ)} {m k : ℕ}

namespace SobolevFieldSpace

/-- **The real coordinates are bounded by the classical Sobolev norm.** If the difference of two
continuous fields `x` and `y` of `A_m^k` is of class `Cᵏ` with square-integrable derivatives
through order `k`, then the distance of their real coordinates in `(H^k_ℝ)⁴` is at most
`(1 + 2 / (2π)²)^{k/2}` times the sum `‖y - x‖_{k,1}` of the `L²` norms of these derivatives. -/
theorem norm_realSubRef_sub_le (x y : SobolevFieldSpace f m k) (hyx : ContDiff ℝ k (⇑y - ⇑x))
    (hmem : ∀ i ≤ k, MemLp (iteratedFDeriv ℝ i (⇑y - ⇑x)) 2) :
    ‖y.realSubRef (Nat.cast_nonneg k) - x.realSubRef (Nat.cast_nonneg k)‖ ≤
      √(1 + 2 / (2 * π) ^ 2) ^ k * semiclassicalSobolevNorm k 1 (⇑y - ⇑x) := by
  have h0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hN := semiclassicalSobolevNorm_nonneg k zero_le_one (⇑y - ⇑x)
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j ↦ ?_
  set L : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := EuclideanSpace.proj j
  have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun v ↦ by
    simpa [L] using PiLp.norm_apply_le v j
  have hc : ContDiff ℝ k (L ∘ (⇑y - ⇑x)) := L.contDiff.comp hyx
  have hm (i : ℕ) (hi : i ≤ k) : MemLp (iteratedFDeriv ℝ i (L ∘ (⇑y - ⇑x))) 2 :=
    L.memLp_iteratedFDeriv_comp_left hyx (by exact_mod_cast hi) (hmem i hi)
  -- The `j`-th coordinate of `y - x` is a `W^{k,2}` function `u`.
  obtain ⟨u, hu, hnorm⟩ := Wkp.exists_value_ae_eq_and_norm_le hc hm
  -- Its element of `H^k(ℂ)` is the difference of the `j`-th coordinates of `y` and `x`.
  have hsub : subRef y j =
      subRef x j + Wkp.toBesselPotentialSpace Nat.one_lt_ofNat ENNReal.ofNat_ne_top k u := by
    rw [subRef_eq_iff h0, toLp_inclusion, map_add]
    filter_upwards [Lp.coeFn_add (inclusionLp h0 (subRef x j)) (inclusionLp h0 _),
      coeFn_inclusionLp_subRef h0 x j,
      Wkp.coeFn_inclusionLp_toBesselPotentialSpace Nat.one_lt_ofNat ENNReal.ofNat_ne_top k u, hu]
      with z h₁ h₂ h₃ h₄
    rw [h₁, Pi.add_apply, h₂, h₃, h₄]
    simp [L]
  calc ‖(y.realSubRef h0 - x.realSubRef h0) j‖
      = ‖Wkp.toBesselPotentialSpace Nat.one_lt_ofNat ENNReal.ofNat_ne_top k u‖ := by
        rw [Pi.sub_apply, ← Submodule.norm_coe, Submodule.coe_sub, coe_realSubRef, coe_realSubRef,
          hsub, add_sub_cancel_left]
    _ ≤ √(1 + finrank ℝ ℂ / (2 * π) ^ 2) ^ k * ‖u‖ :=
        Wkp.norm_toBesselPotentialSpace_le_sqrt_pow_mul_norm k u
    _ ≤ √(1 + 2 / (2 * π) ^ 2) ^ k *
          ∑ i ∈ Finset.range (k + 1), lpNorm (iteratedFDeriv ℝ i (L ∘ (⇑y - ⇑x))) 2 volume := by
        rw [Complex.finrank_real_complex, Nat.cast_ofNat]
        gcongr
    _ ≤ √(1 + 2 / (2 * π) ^ 2) ^ k * semiclassicalSobolevNorm k 1 (⇑y - ⇑x) := by
        rw [semiclassicalSobolevNorm_one]
        gcongr with i hi
        have hi : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        exact (L.lpNorm_iteratedFDeriv_comp_left_le hyx (by exact_mod_cast hi) (hmem i hi)).trans
          (mul_le_of_le_one_left lpNorm_nonneg hL)

/-- **Exterior extensions are fields of `A_m^k`.** Let `φ` be a bump function on `ℂ` whose
derivatives through order `k` are bounded by `B`, let `ρ ≥ 1`, and let `x` be a continuous field of
`A_m^k`. If `u - x` is of class `Cᵏ` with square-integrable derivatives through order `k` on the
closed disc `B[x₀, ρ φ.rOut]`, then the exterior extension `E u` of `u` by `x` is a continuous
field `y` of `A_m^k`, and the distance of the real coordinates of `y` and `x` is at most
`(1 + 2 / (2π)²)^{k/2} (k + 1) 2ᵏ B ‖u - x‖_{k,1,B[x₀, ρ φ.rOut]}`. -/
theorem exists_coe_eq_exteriorExtension_and_norm_realSubRef_sub_le (φ : ContDiffBump (0 : ℂ))
    {B : ℝ} (hB : ∀ i ≤ k, ∀ z, ‖iteratedFDeriv ℝ i φ z‖ ≤ B) (x₀ : ℂ) {ρ : ℝ} (hρ : 1 ≤ ρ)
    (x : SobolevFieldSpace f m k) {u : ℂ → EuclideanSpace ℝ (Fin 4)} (hu : ContDiff ℝ k (u - ⇑x))
    (hm : ∀ i ≤ k, MemLp (iteratedFDeriv ℝ i (u - ⇑x)) 2
      (volume.restrict (closedBall x₀ (ρ * φ.rOut)))) :
    ∃ y : SobolevFieldSpace f m k, ⇑y = φ.exteriorExtension x₀ ρ ⇑x u ∧
      ‖y.realSubRef (Nat.cast_nonneg k) - x.realSubRef (Nat.cast_nonneg k)‖ ≤
        √(1 + 2 / (2 * π) ^ 2) ^ k * ((k + 1) * 2 ^ k * B) *
          semiclassicalSobolevNormOn k 1 (closedBall x₀ (ρ * φ.rOut)) (u - ⇑x) := by
  obtain ⟨hmE, hE⟩ := φ.semiclassicalSobolevNorm_exteriorExtension_sub_le x₀ one_pos hρ hu hm hB
  have hcE : ContDiff ℝ k (φ.exteriorExtension x₀ ρ ⇑x u - ⇑x) :=
    φ.contDiff_exteriorExtension_sub (n := k) hu
  have hy := coe_ofContDiffSub x _ hcE hmE
  refine ⟨_, hy, (norm_realSubRef_sub_le x _ (by rwa [hy]) (by rwa [hy])).trans ?_⟩
  rw [hy]
  rw [mul_assoc]
  gcongr

end SobolevFieldSpace

end TauCeti.Vortex
