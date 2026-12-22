/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import TauCeti.Analysis.Sobolev.Semiclassical.Basic
import TauCeti.Analysis.Calculus.BumpFunction.Basic
import TauCeti.Analysis.Calculus.ContDiff.Scaling
import TauCeti.Analysis.Normed.Module.Ball

/-!
# Exterior extensions in the semiclassical Sobolev norms

A field that is only controlled on a ball, such as the restriction of a field on a tube around a
curve to one normal disc, can be compared with fields on the whole space by extending it from the
ball by a fixed *exterior* field `v`, such as the vacuum. With a smooth bump function `φ` centred at
`0`, equal to one on the ball of radius `φ.rIn` and supported in the ball of radius `φ.rOut`, the
**exterior extension** of `u` by `v` about `x₀` at radius `ρ`
(`ContDiffBump.exteriorExtension`) is

`E u = v + φ (ρ⁻¹ • (· - x₀)) • (u - v)`.

It agrees with `u` on the closed ball `B[x₀, ρ φ.rIn]`
(`ContDiffBump.eqOn_exteriorExtension_closedBall`) and with `v` off the open ball `B(x₀, ρ φ.rOut)`
(`ContDiffBump.eqOn_exteriorExtension_compl_ball`), and it is as smooth as `u` and `v`
(`ContDiffBump.contDiff_exteriorExtension`); its difference with `v` is as smooth as `u - v`
(`ContDiffBump.contDiff_exteriorExtension_sub`).

**The extension estimate.** In the semiclassical Sobolev norms `‖·‖_{k,h}`
(`TauCeti.semiclassicalSobolevNorm`), the extension costs a constant independent of the scale and
of the radius, as long as the radius is at least the scale: for `0 < h ≤ ρ`,

`‖E u - v‖_{k,h} ≤ (k + 1) 2ᵏ B ‖u - v‖_{k,h,B[x₀, ρ φ.rOut]}`

(`ContDiffBump.semiclassicalSobolevNorm_exteriorExtension_sub_le`), where `B` bounds the
derivatives of `φ` through order `k` and `‖·‖_{k,h,s}` is the semiclassical norm over a set
(`TauCeti.semiclassicalSobolevNormOn`). Only the values of `u` near the ball enter. The cutoff
varies on the scale `ρ ≥ h`, so it obeys the semiclassical bounds of `φ` at scale `h`
(`TauCeti.pow_mul_norm_iteratedFDeriv_comp_inv_smul_sub_le`), and the estimate is the bound for
multipliers supported in a set
(`TauCeti.semiclassicalSobolevNorm_smul_le_of_le_left_of_tsupport_subset`).

**Closeness to a field on the whole space.** For a third field `w`, write `E u - w` as the
cutoff times `u - w` plus the complementary cutoff times `v - w`. This bounds the distance of the
extension to `w` by the distance of `u` to `w` on the ball plus that of `v` to `w` outside the
smaller ball (`ContDiffBump.semiclassicalSobolevNorm_exteriorExtension_sub_le_add`). If `v - w`
has square-integrable derivatives through order `k`, its norm outside large balls tends to zero
(`TauCeti.tendsto_semiclassicalSobolevNormOn_compl_ball`). Hence for every `ε > 0`, once `ρ` is
large, the extension of every field `u` is within
`(k + 1) 2ᵏ B ‖u - w‖_{k,h,B[x₀, ρ φ.rOut]} + ε` of `w`
(`ContDiffBump.eventually_semiclassicalSobolevNorm_exteriorExtension_sub_le`). For a plane vortex
`w` whose difference with the vacuum `v` decays, this says that a field close to `w` on a large disc
extends to a field close to `w` on the whole plane, in a norm which only sees the disc.

## Main definitions

* `ContDiffBump.exteriorExtension φ x₀ ρ v u`: the extension of `u` from the ball about `x₀` of
  radius `ρ φ.rIn` by `v` outside the ball of radius `ρ φ.rOut`.

## Main results

* `ContDiffBump.semiclassicalSobolevNorm_exteriorExtension_sub_le`: the extension estimate,
  uniformly in `h ≤ ρ`.
* `ContDiffBump.semiclassicalSobolevNorm_exteriorExtension_sub_le_add`: the distance of the
  extension to a third field.
* `ContDiffBump.eventually_semiclassicalSobolevNorm_exteriorExtension_sub_le`: at large radii, the
  extension of a field close to `w` on the ball is close to `w`.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., Graduate Studies in Mathematics 19,
  American Mathematical Society, 2010, §5.4 (extensions).
* C. H. Taubes, *Gr ⇒ SW: from pseudo-holomorphic curves to Seiberg–Witten solutions*,
  J. Differential Geom. 51 (1999), 203–334.
-/

public section

noncomputable section

namespace ContDiffBump

open MeasureTheory Metric Set Filter Topology TauCeti

section Extension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [HasContDiffBump E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The **exterior extension** of a field `u` by an exterior field `v`, about a centre `x₀` at
radius `ρ`, with the bump function `φ`: the field `v + φ (ρ⁻¹ • (· - x₀)) • (u - v)`. For `ρ > 0`
it agrees with `u` on the closed ball of radius `ρ φ.rIn` about `x₀`
(`ContDiffBump.eqOn_exteriorExtension_closedBall`) and with `v` off the open ball of radius
`ρ φ.rOut` (`ContDiffBump.eqOn_exteriorExtension_compl_ball`). -/
def exteriorExtension (φ : ContDiffBump (0 : E)) (x₀ : E) (ρ : ℝ) (v u : E → F) : E → F :=
  fun y ↦ v y + φ (ρ⁻¹ • (y - x₀)) • (u y - v y)

variable (φ : ContDiffBump (0 : E)) {x₀ : E} {ρ : ℝ} {u v : E → F}

@[simp]
theorem exteriorExtension_apply (x₀ : E) (ρ : ℝ) (v u : E → F) (y : E) :
    exteriorExtension φ x₀ ρ v u y = v y + φ (ρ⁻¹ • (y - x₀)) • (u y - v y) :=
  (rfl)

/-- The exterior extension differs from the exterior field by the cut-off difference
`φ (ρ⁻¹ • (· - x₀)) • (u - v)`. -/
theorem exteriorExtension_sub (x₀ : E) (ρ : ℝ) (v u : E → F) :
    exteriorExtension φ x₀ ρ v u - v = fun y ↦ φ (ρ⁻¹ • (y - x₀)) • (u - v) y := by
  ext y
  simp

/-- On the closed ball of radius `ρ φ.rIn` about `x₀`, the exterior extension of `u` is `u`. -/
theorem eqOn_exteriorExtension_closedBall (hρ : 0 < ρ) :
    EqOn (exteriorExtension φ x₀ ρ v u) u (closedBall x₀ (ρ * φ.rIn)) := fun y hy ↦ by
  simp [φ.one_of_mem_closedBall ((inv_smul_sub_mem_closedBall_zero_iff hρ).2 hy)]

/-- Off the open ball of radius `ρ φ.rOut` about `x₀`, the exterior extension of `u` by `v` is
`v`. -/
theorem eqOn_exteriorExtension_compl_ball (hρ : 0 < ρ) :
    EqOn (exteriorExtension φ x₀ ρ v u) v (ball x₀ (ρ * φ.rOut))ᶜ := fun y hy ↦ by
  simp [φ.apply_inv_smul_eq_zero_of_le_norm hρ (by simpa [dist_eq_norm] using hy)]

/-- The cutoff `y ↦ φ (ρ⁻¹ • (y - x₀))` of the exterior extension is smooth. -/
private theorem contDiff_cutoff {n : ℕ∞} (x₀ : E) (ρ : ℝ) :
    ContDiff ℝ n fun y ↦ φ (ρ⁻¹ • (y - x₀)) :=
  φ.contDiff.comp ((contDiff_id.sub contDiff_const).const_smul ρ⁻¹)

/-- The exterior extension of a `Cⁿ` field by a `Cⁿ` field is `Cⁿ`. -/
theorem contDiff_exteriorExtension {n : ℕ∞} (hv : ContDiff ℝ n v) (hu : ContDiff ℝ n u) :
    ContDiff ℝ n (exteriorExtension φ x₀ ρ v u) :=
  hv.add ((contDiff_cutoff φ x₀ ρ).smul (hu.sub hv))

/-- The difference of the exterior extension of `u` by `v` with `v` is `Cⁿ` when `u - v` is, with
no regularity of `v` itself. -/
theorem contDiff_exteriorExtension_sub {n : ℕ∞} (huv : ContDiff ℝ n (u - v)) :
    ContDiff ℝ n (exteriorExtension φ x₀ ρ v u - v) := by
  rw [exteriorExtension_sub]
  exact (contDiff_cutoff φ x₀ ρ).smul huv

end Extension

/-! ### The extension estimates -/

section Estimate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  (φ : ContDiffBump (0 : E)) (x₀ : E) {k : ℕ} {h ρ B : ℝ} {u v w : E → F}

/-- **The exterior extension estimate.** Let `B` bound the derivatives of the bump function `φ`
through order `k`. For `0 < h ≤ ρ` and fields `u`, `v` such that `u - v` is of class `Cᵏ` with
`Dⁱ (u - v)` square integrable on the closed ball `B[x₀, ρ φ.rOut]` for `i ≤ k`, the difference of
the exterior
extension of `u` by `v` with `v` has square-integrable derivatives through order `k`, and

`‖E u - v‖_{k,h} ≤ (k + 1) 2ᵏ B ‖u - v‖_{k,h,B[x₀, ρ φ.rOut]}`.

The constant depends neither on the scale `h` nor on the radius `ρ ≥ h`, and only the derivatives
of `u - v` on the ball enter. -/
theorem semiclassicalSobolevNorm_exteriorExtension_sub_le (hh : 0 < h) (hρ : h ≤ ρ)
    (huv : ContDiff ℝ k (u - v))
    (hm : ∀ i ≤ k, MemLp (iteratedFDeriv ℝ i (u - v)) 2
      (volume.restrict (closedBall x₀ (ρ * φ.rOut))))
    (hB : ∀ i ≤ k, ∀ z, ‖iteratedFDeriv ℝ i φ z‖ ≤ B) :
    (∀ i ≤ k, MemLp (iteratedFDeriv ℝ i (exteriorExtension φ x₀ ρ v u - v)) 2) ∧
      semiclassicalSobolevNorm k h (exteriorExtension φ x₀ ρ v u - v) ≤
        (k + 1) * 2 ^ k * B *
          semiclassicalSobolevNormOn k h (closedBall x₀ (ρ * φ.rOut)) (u - v) := by
  rw [exteriorExtension_sub]
  exact semiclassicalSobolevNorm_smul_le_of_le_left_of_tsupport_subset
    measurableSet_closedBall.nullMeasurableSet
    (tsupport_comp_inv_smul_sub_subset_closedBall φ.tsupport_eq.subset (hh.trans_le hρ) x₀)
    (contDiff_cutoff φ x₀ ρ) huv hm hh fun i hi ↦
      pow_mul_norm_iteratedFDeriv_comp_inv_smul_sub_le _ hh hρ x₀ (hB i hi)

/-- **The distance of the exterior extension to a third field.** Let `B` bound the derivatives of
the bump function `φ` through order `k`, let `0 < h ≤ ρ`, and let `w` be a third field such that
`u - w` and `v - w` are of class `Cᵏ`, `Dⁱ (u - w)` is square integrable on the closed ball
`B[x₀, ρ φ.rOut]` and `Dⁱ (v - w)` off the open ball `B(x₀, ρ φ.rIn)`, for `i ≤ k`. Then the
difference of the exterior extension of `u` by `v` with `w` has square-integrable derivatives
through order `k`, and

`‖E u - w‖_{k,h} ≤ (k + 1) 2ᵏ B (‖u - w‖_{k,h,B[x₀, ρ φ.rOut]} + ‖v - w‖_{k,h,B(x₀, ρ φ.rIn)ᶜ})`.
-/
theorem semiclassicalSobolevNorm_exteriorExtension_sub_le_add (hh : 0 < h) (hρ : h ≤ ρ)
    (huw : ContDiff ℝ k (u - w)) (hvw : ContDiff ℝ k (v - w))
    (hmu : ∀ i ≤ k, MemLp (iteratedFDeriv ℝ i (u - w)) 2
      (volume.restrict (closedBall x₀ (ρ * φ.rOut))))
    (hmv : ∀ i ≤ k, MemLp (iteratedFDeriv ℝ i (v - w)) 2
      (volume.restrict (ball x₀ (ρ * φ.rIn))ᶜ))
    (hB : ∀ i ≤ k, ∀ z, ‖iteratedFDeriv ℝ i φ z‖ ≤ B) :
    (∀ i ≤ k, MemLp (iteratedFDeriv ℝ i (exteriorExtension φ x₀ ρ v u - w)) 2) ∧
      semiclassicalSobolevNorm k h (exteriorExtension φ x₀ ρ v u - w) ≤
        (k + 1) * 2 ^ k * B *
          (semiclassicalSobolevNormOn k h (closedBall x₀ (ρ * φ.rOut)) (u - w) +
            semiclassicalSobolevNormOn k h (ball x₀ (ρ * φ.rIn))ᶜ (v - w)) := by
  have hρ0 : 0 < ρ := hh.trans_le hρ
  -- `E u - w = χ • (u - w) + (1 - χ) • (v - w)` for the cutoff `χ = φ (ρ⁻¹ • (· - x₀))`.
  have hsplit : exteriorExtension φ x₀ ρ v u - w =
      (fun y ↦ φ (ρ⁻¹ • (y - x₀)) • (u - w) y) +
        fun y ↦ (1 - φ (ρ⁻¹ • (y - x₀))) • (v - w) y := by
    ext y
    simp only [exteriorExtension_apply, Pi.add_apply, Pi.sub_apply, sub_smul, one_smul, smul_sub]
    abel
  have hcut : ContDiff ℝ k fun y ↦ φ (ρ⁻¹ • (y - x₀)) := contDiff_cutoff φ x₀ ρ
  have hcut' : ContDiff ℝ k fun y ↦ 1 - φ (ρ⁻¹ • (y - x₀)) := contDiff_const.sub hcut
  -- The first summand is the cut-off difference of the extension of `u` by `w`.
  obtain ⟨hm₁, hle₁⟩ := φ.semiclassicalSobolevNorm_exteriorExtension_sub_le x₀ hh hρ huw hmu hB
  rw [exteriorExtension_sub] at hm₁ hle₁
  obtain ⟨hm₂, hle₂⟩ := semiclassicalSobolevNorm_smul_le_of_le_left_of_tsupport_subset
    measurableSet_ball.compl.nullMeasurableSet
    (φ.tsupport_one_sub_comp_inv_smul_sub_subset_compl_ball hρ0 x₀) hcut' hvw hmv hh fun i hi ↦
      pow_mul_norm_iteratedFDeriv_comp_inv_smul_sub_le (fun z ↦ 1 - φ z) hh hρ x₀
        (φ.norm_iteratedFDeriv_one_sub_le hB hi)
  rw [hsplit, mul_add]
  obtain ⟨-, hm, hle⟩ := semiclassicalSobolevNorm_add_le_of_le hh.le (hcut.smul huw) hm₁ hle₁
    (hcut'.smul hvw) hm₂ hle₂
  exact ⟨hm, hle⟩

/-- **At large radii, the extension of a field close to `w` on the ball is close to `w`.** Let
`B` bound the derivatives of `φ` through order `k`, let `h > 0`, and let `v`, `w` be fields such
that `v - w` is of class `Cᵏ` with `Dⁱ (v - w)` square integrable for `i ≤ k`. Then for every
`ε > 0` and all large radii `ρ`, every field `u` such that `u - w` is of class `Cᵏ` with
`Dⁱ (u - w)` square integrable on the closed ball `B[x₀, ρ φ.rOut]` for `i ≤ k` satisfies

`‖E u - w‖_{k,h} ≤ (k + 1) 2ᵏ B ‖u - w‖_{k,h,B[x₀, ρ φ.rOut]} + ε`

for its exterior extension `E u` by `v`. -/
theorem eventually_semiclassicalSobolevNorm_exteriorExtension_sub_le {ε : ℝ} (hh : 0 < h)
    (hvw : ContDiff ℝ k (v - w)) (hmvw : ∀ i ≤ k, MemLp (iteratedFDeriv ℝ i (v - w)) 2)
    (hB : ∀ i ≤ k, ∀ z, ‖iteratedFDeriv ℝ i φ z‖ ≤ B) (hε : 0 < ε) :
    ∀ᶠ ρ in atTop, ∀ u : E → F, ContDiff ℝ k (u - w) →
      (∀ i ≤ k, MemLp (iteratedFDeriv ℝ i (u - w)) 2
        (volume.restrict (closedBall x₀ (ρ * φ.rOut)))) →
        semiclassicalSobolevNorm k h (exteriorExtension φ x₀ ρ v u - w) ≤
          (k + 1) * 2 ^ k * B *
            semiclassicalSobolevNormOn k h (closedBall x₀ (ρ * φ.rOut)) (u - w) + ε := by
  -- The constant is positive, since `B ≥ ‖φ 0‖ = 1`.
  have hB1 : 1 ≤ B := by
    simpa [φ.one_of_mem_closedBall (mem_closedBall_self φ.rIn_pos.le)] using hB 0 k.zero_le 0
  have hC : 0 < (k + 1) * 2 ^ k * B := by positivity
  -- The norm of `v - w` outside the ball of radius `ρ φ.rIn` tends to zero.
  have htail := (tendsto_semiclassicalSobolevNormOn_compl_ball h hmvw x₀).comp
    (tendsto_id.atTop_mul_const φ.rIn_pos)
  filter_upwards [eventually_ge_atTop h, htail.eventually (eventually_le_nhds (div_pos hε hC))]
    with ρ hρ hρε u huw hmu
  refine ((semiclassicalSobolevNorm_exteriorExtension_sub_le_add φ x₀ hh hρ huw hvw hmu
    (fun i hi ↦ (hmvw i hi).restrict _) hB).2).trans ?_
  rw [mul_add]
  gcongr
  calc (k + 1) * 2 ^ k * B * semiclassicalSobolevNormOn k h (ball x₀ (ρ * φ.rIn))ᶜ (v - w)
      ≤ (k + 1) * 2 ^ k * B * (ε / ((k + 1) * 2 ^ k * B)) := by
        gcongr
        exact hρε
    _ = ε := mul_div_cancel₀ ε hC.ne'

end Estimate

end ContDiffBump
