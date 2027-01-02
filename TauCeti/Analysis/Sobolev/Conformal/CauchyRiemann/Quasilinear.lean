/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.W1p
import TauCeti.Analysis.Complex.CauchyRiemann.Weak.Bootstrap.RealCoordinates
import TauCeti.Analysis.Sobolev.Conformal.Decay
import TauCeti.Analysis.Sobolev.Conformal.WeakDeriv

/-!
# Regularity for quasilinear Cauchy–Riemann equations in a conformal metric

Let `U` be an open subset of the plane with a conformal weight `ρ` of bounded geometry, let
`2 < p < ∞`, and let `x = (ξ, ξ₁, ξ₂) ∈ W^{1,p}_0(U, V)`, where `ξ₁` and `ξ₂` are the weak
derivatives along the orthonormal frame of the metric `ρ (ds² + dt²)`. Suppose that the quasilinear
Cauchy–Riemann equation

`ξ₁ + A(z, ξ) ξ₂ + ρ^(-1/2) G(z, ξ) = 0`, with `A(z, ξ)² = -1`,

holds almost everywhere, where the coefficients `A` and `G` only need to be defined near the graph
of `ξ`, as happens when the unknown is a map into a manifold read in a chart along a reference map.
This file shows that `ξ` is then a classical solution, as regular as the coefficients. Multiplied by
`√ρ`, the equation is `∂s ξ + A(z, ξ) ∂t ξ + G(z, ξ) = 0` for the weak derivatives in the plane, to
which interior elliptic bootstrapping applies
(`TauCeti.contDiffOn_of_hasWeakFDerivOn_of_ae_add_eq_zero`).

## Main results

* `TauCeti.ConformalSobolev.contDiffOn_continuousValue_and_orthonormalJet_eq_zero`: weak solutions
  are classical solutions, as regular as the coefficients.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 3.1 and Appendix B.4, on elliptic bootstrapping for the
  zeros of Fredholm sections in `W^{1,p}`.
-/

public section

open MeasureTheory Filter Function Set
open scoped ENNReal

namespace TauCeti.ConformalSobolev

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {U : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ}

/-- **Weak solutions of quasilinear Cauchy–Riemann equations are classical.** Let `2 < p < ∞`, let
`ρ` have bounded geometry on `U` and `1 ≤ ℓ ≤ ∞`. Let `A` and `G` be of class `C^ℓ` jointly on an
open set `W` of `(ℝ × ℝ) × V` which contains the graph of the continuous representative `ξ` of
`x = (ξ, ξ₁, ξ₂) ∈ W^{1,p}_0(U, V)` over `U`, with `A(z, ξ z)² = -1` for `z ∈ U`. If
`ξ₁ + A(z, ξ) ξ₂ + ρ^(-1/2) G(z, ξ) = 0` almost everywhere for the area measure, then `ξ` is of
class `C^ℓ` on `U` and its classical derivatives satisfy the equation at every point of `U`. -/
theorem contDiffOn_continuousValue_and_orthonormalJet_eq_zero (hρ : HasBoundedGeometry U ρ)
    (hp : 2 < p) (hpt : p ≠ ∞) {ℓ : ℕ∞} (hℓ : 1 ≤ ℓ) {W : Set ((ℝ × ℝ) × V)} (hW : IsOpen W)
    {A : ℝ × ℝ → V → V →L[ℝ] V} {G : ℝ × ℝ → V → V} (hA : ContDiffOn ℝ ℓ (uncurry A) W)
    (hG : ContDiffOn ℝ ℓ (uncurry G) W) {x : W1p V U ρ p}
    (hxW : ∀ z ∈ U, (z, continuousValue p hρ x z) ∈ W)
    (hA2 : ∀ z ∈ U, A z (continuousValue p hρ x z) * A z (continuousValue p hρ x z) = -1)
    (h : ∀ᵐ z ∂areaMeasure U ρ, ((x : Lp (V × V × V) p (areaMeasure U ρ)) z).2.1 +
      A z (continuousValue p hρ x z) ((x : Lp (V × V × V) p (areaMeasure U ρ)) z).2.2 +
        (√(ρ z))⁻¹ • G z (continuousValue p hρ x z) = 0) :
    ContDiffOn ℝ ℓ (continuousValue p hρ x) U ∧
      ∀ z ∈ U, (orthonormalJet ρ (continuousValue p hρ x) z).2.1 +
        A z (continuousValue p hρ x z) (orthonormalJet ρ (continuousValue p hρ x) z).2.2 +
          (√(ρ z))⁻¹ • G z (continuousValue p hρ x z) = 0 := by
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hUo := hρ.isWeight.isOpen
  have hsq {z : ℝ × ℝ} (hz : z ∈ U) : √(ρ z) ≠ 0 := (Real.sqrt_pos.2 (hρ.isWeight.pos z hz)).ne'
  have hreg : ContDiffOn ℝ ℓ (continuousValue p hρ x) U := by
    refine contDiffOn_of_hasWeakFDerivOn_of_ae_add_eq_zero hp (Ω := ⟨U, hUo⟩) hW
      (A := A) (G := G) (by simpa only [uncurry_def] using hA)
      (by simpa only [uncurry_def] using hG)
      (continuousValue p hρ x).continuous.continuousOn hxW
      (ConformalSobolev.hasWeakFDerivOn_continuousValue hρ hp hpt x)
      (ConformalSobolev.memLpLoc_jetForm hρ.isWeight
        (Lp.memLp (x : Lp (V × V × V) p (areaMeasure U ρ))))
      (ae_restrict_of_forall_mem hUo.measurableSet hA2) ?_
    filter_upwards [hρ.isWeight.volume_restrict_absolutelyContinuous.ae_le h,
      ae_restrict_mem hUo.measurableSet] with z hz hzU
    have h := congrArg (√(ρ z) • ·) hz
    simpa [smul_add, smul_smul, mul_inv_cancel₀ (hsq hzU), ConformalSobolev.jetForm_apply] using h
  refine ⟨hreg, ?_⟩
  have hreg₁ := hreg.of_le (m := 1) (by exact_mod_cast hℓ)
  have hd := hreg₁.continuousOn_fderiv_of_isOpen hUo le_rfl
  have hg : ContinuousOn (fun z : ℝ × ℝ ↦ (z, continuousValue p hρ x z)) U :=
    continuousOn_id.prodMk hreg.continuousOn
  have hs : ContinuousOn (fun z ↦ (√(ρ z))⁻¹) U :=
    hρ.isWeight.continuousOn.sqrt.inv₀ fun z hz ↦ hsq hz
  -- The equation holds almost everywhere for the classical derivatives, which are continuous.
  refine Measure.eqOn_open_of_ae_eq (μ := volume) (g := fun _ ↦ (0 : V)) ?_ hUo ?_
    continuousOn_const
  · refine hρ.isWeight.volume_restrict_absolutelyContinuous.ae_le ?_
    filter_upwards [h, ae_eq_orthonormalJet_continuousValue hρ hp hpt hreg₁] with z hz hxz
    rwa [hxz] at hz
  · simp only [orthonormalJet_apply]
    exact ((hs.smul (hd.clm_apply continuousOn_const)).add ((hA.continuousOn.comp hg hxW).clm_apply
      (hs.smul (hd.clm_apply continuousOn_const)))).add (hs.smul (hG.continuousOn.comp hg hxW))

end TauCeti.ConformalSobolev
