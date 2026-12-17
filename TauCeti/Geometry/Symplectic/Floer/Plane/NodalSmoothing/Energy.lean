/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Continuation.Manifold
public import TauCeti.Geometry.Symplectic.Floer.Plane.NodalSmoothing

/-!
# The energy of the cylinders smoothing the nodal pair of PSS planes

The composite of the two Piunikhin–Salamon–Schwarz maps is compared with the identity of the Floer
complex through the family of cylinders that smooths a nodal pair of PSS planes by `z₊ z₋ = τ`,
for gluing parameters `τ > 0` (`TauCeti.Geometry.Symplectic.Floer.Plane.NodalSmoothing`). In the
cylinder coordinates `w = exp (2π (s + i t))` the member with gluing parameter `τ` carries the
datum `G dt` with `G(s, t) = κ(c, s) H(t)`, where `c = log τ / (2π)` and
`κ(c, s) = 1 - (1 - β(s - 1)) (1 - β(c - s - 1))` is `TauCeti.Floer.nodalSmoothingCoeff`
(`TauCeti.Floer.nodalSmoothingPerturbation_cylindricalEndLift`). This `G` is the linear homotopy
`TauCeti.Floer.linearHomotopy` from `0` to `H` with profile `κ(c, ·)`
(`TauCeti.Floer.linearHomotopy_zero_left`). As `τ → 0` the neck on which `κ` vanishes becomes
infinitely long, and the profile is not monotone: it falls from `1` to `0` and rises back to `1`.
So the energy bounds of continuation cylinders with a monotone profile do not apply. This file
proves the energy bounds of the whole family, with constants independent of `τ`, from the bounds
for a profile of bounded variation
(`TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_linearHomotopy_le_of_abs_le`).

* **Total variation.** For every `c` and every interval, `∫ |∂_s κ(c, ·)| ≤ 2`
  (`TauCeti.Floer.setIntegral_abs_deriv_nodalSmoothingCoeff_le`). Indeed `κ = p + q - p q` for the
  increasing cutoff `p(s) = β(s - 1)` and the decreasing cutoff `q(s) = β(c - s - 1)`, both with
  values in `[0, 1]`, so `|∂_s κ| ≤ p' - q'`, whose integral is at most `1 + 1`.
* **Curvature.** The curvature of the datum `G dt` is `∂_s G = ∂_s κ(c, s) H(t)`. If `|H| ≤ B(t)`
  along a map `u`, the integral of `|∂_s G(u)|` over any rectangle `[a, b] × [0, 1]` is at most
  `2 ∫₀¹ B` (`TauCeti.Floer.setIntegral_abs_fderiv_linearHomotopy_nodalSmoothingCoeff_le`),
  whatever the gluing parameter and the length of the rectangle.
* **Energy.** On a manifold with a nondegenerate two-form, the Floer energy of a map over
  `[a, b] × [0, 1]` is at most the increase of the capped action plus `2 ∫₀¹ B`
  (`SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_nodalSmoothingCoeff_le`, in the
  namespace `TauCeti`). If the rectangle reaches the two ends `s ≤ c - 2` and `s ≥ 2` of the
  cylinder, where `κ = 1` and the datum is `H(t) dt`, then along a solution with almost complex
  structures tamed by the form the capped action for `H` at `s = a`, with the cap carried along
  the cylinder, exceeds that at `s = b` by at most `2 ∫₀¹ B`
  (`SmoothTwoForm.IsNondegenerate.cylinderAction_le_cylinderAction_add_of_nodalSmoothingCoeff`, in
  the namespace `TauCeti`).

For a Hamiltonian on a closed manifold, `B` may be taken to be `t ↦ sup_x |H(t, x)|`, so these are
the uniform `∫ sup |∂_s G|` and energy bounds over the whole ray of gluing parameters, on which the
compactness of the moduli spaces of the smoothing family rests. No moduli space is constructed
here.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, §4,
  on the composite of the PSS maps and the identity.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on the energy identity of continuation cylinders.
-/

public section

open Set Function MeasureTheory Real
open scoped Manifold

namespace TauCeti

namespace Floer

/-- The cutoffs `p(s) = β(s - 1)` and `q(s) = β(c - s - 1)` of the two planes are `C¹`, `p` is
increasing and `q` decreasing, and `κ(c, ·) = p + q - p q`. -/
private theorem nodalSmoothingCoeff_cutoffs (c : ℝ) :
    ContDiff ℝ 1 (fun s ↦ smoothTransition (s - 1)) ∧
      ContDiff ℝ 1 (fun s ↦ smoothTransition (c - s - 1)) ∧
      Monotone (fun s ↦ smoothTransition (s - 1)) ∧
      Antitone (fun s ↦ smoothTransition (c - s - 1)) ∧
      nodalSmoothingCoeff c = fun s ↦ smoothTransition (s - 1) + smoothTransition (c - s - 1) -
        smoothTransition (s - 1) * smoothTransition (c - s - 1) :=
  ⟨smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const),
    smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).sub contDiff_const),
    fun _ _ h ↦ smoothTransition.monotone (by linarith),
    fun _ _ h ↦ smoothTransition.monotone (by linarith),
    funext fun s ↦ by rw [nodalSmoothingCoeff_def]; ring⟩

/-- Pointwise, `|∂_s κ(c, s)| ≤ p'(s) - q'(s)` for the increasing cutoff `p(s) = β(s - 1)` and the
decreasing cutoff `q(s) = β(c - s - 1)`: indeed `∂_s κ = p' (1 - q) + q' (1 - p)` with
`p' ≥ 0 ≥ q'` and `p, q ∈ [0, 1]`. -/
private theorem abs_deriv_nodalSmoothingCoeff_le (c s : ℝ) :
    |deriv (nodalSmoothingCoeff c) s| ≤ deriv (fun s ↦ smoothTransition (s - 1)) s -
      deriv (fun s ↦ smoothTransition (c - s - 1)) s := by
  obtain ⟨hp, hq, hpm, hqm, hκ⟩ := nodalSmoothingCoeff_cutoffs c
  have hps := (hp.differentiable one_ne_zero s).hasDerivAt
  have hqs := (hq.differentiable one_ne_zero s).hasDerivAt
  have hd : HasDerivAt (fun s ↦ smoothTransition (s - 1) + smoothTransition (c - s - 1) -
      smoothTransition (s - 1) * smoothTransition (c - s - 1)) _ s :=
    (hps.add hqs).sub (hps.mul hqs)
  rw [hκ, hd.deriv]
  have h₁ := hpm.deriv_nonneg (x := s)
  have h₂ := hqm.deriv_nonpos (x := s)
  have h₃ := smoothTransition.nonneg (s - 1)
  have h₄ := smoothTransition.le_one (s - 1)
  have h₅ := smoothTransition.nonneg (c - s - 1)
  have h₆ := smoothTransition.le_one (c - s - 1)
  rw [abs_le]
  constructor <;> nlinarith

/-- **The total variation of the smoothing coefficient is at most two.** For every neck parameter
`c` and every interval `[a, b]`, the integral of `|∂_s κ(c, s)|` over `[a, b]` is at most `2`: the
coefficient `κ(c, ·)` falls from `1` to `0` along the cutoff of the negative plane and rises back
to `1` along that of the positive plane, each of total variation at most `1`. -/
theorem setIntegral_abs_deriv_nodalSmoothingCoeff_le (c a b : ℝ) :
    ∫ s in Icc a b, |deriv (nodalSmoothingCoeff c) s| ≤ 2 := by
  rcases lt_or_ge b a with hba | hab
  · simp [Icc_eq_empty_of_lt hba]
  obtain ⟨hp, hq, -, -, -⟩ := nodalSmoothingCoeff_cutoffs c
  have hp' := hp.continuous_deriv le_rfl
  have hq' := hq.continuous_deriv le_rfl
  have hftc {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) : ∫ s in Icc a b, deriv f s = f b - f a := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
      intervalIntegral.integral_deriv_eq_sub (fun x _ ↦ hf.differentiable one_ne_zero x)
        ((hf.continuous_deriv le_rfl).intervalIntegrable _ _)]
  -- Integrate the pointwise bound `|κ'| ≤ p' - q'`; the cutoffs take values in `[0, 1]`.
  calc ∫ s in Icc a b, |deriv (nodalSmoothingCoeff c) s|
      ≤ ∫ s in Icc a b, (deriv (fun s ↦ smoothTransition (s - 1)) s -
          deriv (fun s ↦ smoothTransition (c - s - 1)) s) :=
        setIntegral_mono_on
          ((contDiff_nodalSmoothingCoeff_right c).continuous_deriv le_rfl).abs.integrableOn_Icc
          (hp'.sub hq').integrableOn_Icc measurableSet_Icc fun s _ ↦
            abs_deriv_nodalSmoothingCoeff_le c s
    _ = (smoothTransition (b - 1) - smoothTransition (a - 1)) -
          (smoothTransition (c - b - 1) - smoothTransition (c - a - 1)) := by
        rw [integral_sub hp'.integrableOn_Icc hq'.integrableOn_Icc, hftc hp, hftc hq]
    _ ≤ 2 := by
        linarith [smoothTransition.le_one (b - 1), smoothTransition.nonneg (a - 1),
          smoothTransition.le_one (c - a - 1), smoothTransition.nonneg (c - b - 1)]

/-- On a nonempty rectangle along which `|H(t, u)| ≤ B(t)`, the total variation bound of the
smoothing coefficient gives `(∫_a^b |∂_s κ|) ∫₀¹ B ≤ 2 ∫₀¹ B`, since `B` is nonnegative on
`[0, 1]`. -/
private theorem setIntegral_abs_deriv_nodalSmoothingCoeff_mul_le {M : Type*} {H : ℝ → M → ℝ}
    (c : ℝ) {u : ℝ × ℝ → M} {a b : ℝ} (hab : a ≤ b) {B : ℝ → ℝ}
    (hHB : ∀ z ∈ Icc a b ×ˢ Icc 0 1, |H z.2 (u z)| ≤ B z.2) :
    (∫ s in Icc a b, |deriv (nodalSmoothingCoeff c) s|) * ∫ t in Icc 0 1, B t ≤
      2 * ∫ t in Icc 0 1, B t :=
  mul_le_mul_of_nonneg_right (setIntegral_abs_deriv_nodalSmoothingCoeff_le c a b)
    (setIntegral_nonneg measurableSet_Icc fun t ht ↦
      (abs_nonneg _).trans (hHB (a, t) ⟨⟨le_rfl, hab⟩, ht⟩))

variable {E HM M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace HM]
  {I : ModelWithCorners ℝ E HM} [TopologicalSpace M] [ChartedSpace HM M] {H : ℝ → M → ℝ}

/-- **The integrated curvature of the smoothing cylinders is bounded uniformly in the gluing
parameter.** Let `H` be a `C¹` time-dependent Hamiltonian on a manifold, `u` a continuous map and
`B` a function integrable on `[0, 1]` with `|H(t, u(s, t))| ≤ B(t)` on `[a, b] × [0, 1]`. For every
neck parameter `c`, the curvature `∂_s G = ∂_s κ(c, s) H(t)` of the datum `G dt` of the cylinder
smoothing the nodal pair with gluing parameter `τ = exp (2π c)` satisfies
`∫∫ |∂_s G(u)| ≤ 2 ∫₀¹ B` over the rectangle. -/
theorem setIntegral_abs_fderiv_linearHomotopy_nodalSmoothingCoeff_le
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H)) (c : ℝ) {u : ℝ × ℝ → M}
    (hu : Continuous u) {a b : ℝ} (hab : a ≤ b) {B : ℝ → ℝ} (hB : IntegrableOn B (Icc 0 1))
    (hHB : ∀ z ∈ Icc a b ×ˢ Icc 0 1, |H z.2 (u z)| ≤ B z.2) :
    ∫ z in Icc a b ×ˢ Icc 0 1,
        |fderiv ℝ (fun w ↦ linearHomotopy (nodalSmoothingCoeff c) 0 H w (u z)) z
          stdComplexLineReal| ≤
      2 * ∫ t in Icc 0 1, B t :=
  (setIntegral_abs_fderiv_linearHomotopy_le contMDiff_const hH
    (contDiff_nodalSmoothingCoeff_right c) hu hB fun z hz ↦ by
      simpa using hHB z hz).trans (setIntegral_abs_deriv_nodalSmoothingCoeff_mul_le c hab hHB)

end Floer

namespace SmoothTwoForm

open Floer

variable {E HM M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace HM]
  {I : ModelWithCorners ℝ E HM} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold I (⊤ : ℕ∞) M] [FiniteDimensional ℝ E] {ω : SmoothTwoForm I M} {H : ℝ → M → ℝ}
  {u v : ℝ × ℝ → M} {a b : ℝ}

/-- **The energy bound of the smoothing cylinders, uniform in the gluing parameter.** Let `ω` be a
nondegenerate two-form on a finite-dimensional manifold, `H` a `C¹` time-dependent Hamiltonian,
`u` a `C¹` map and `v` a `C¹` map with `v (0, ·) = u (b, ·)`, and let `|H(t, u)| ≤ B(t)` on
`[a, b] × [0, 1]` for a function `B` integrable on `[0, 1]`. For every neck parameter `c`, and the
Hamiltonian `G(s, t) = κ(c, s) H(t)` of the cylinder smoothing the nodal pair with gluing parameter
`τ = exp (2π c)`, the Floer energy of `u` over the rectangle is at most
`A_{G(b, ·)}(γ_b, v) - A_{G(a, ·)}(γ_a, w # v) + 2 ∫₀¹ B`, where `γ_a = u(a, ·)`,
`γ_b = u(b, ·)`, `A` is the capped action `TauCeti.cylinderAction` and `w # v` glues `u`,
rescaled from `[a, b]` to `[0, 1]`, to `v`. -/
theorem IsNondegenerate.integral_floerEnergyDensity_nodalSmoothingCoeff_le
    (hω : ω.IsNondegenerate) (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H)) (c : ℝ)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u) (hab : a ≤ b) (hv : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 v)
    (hv₀ : ∀ t, v (0, t) = u (b, t)) {B : ℝ → ℝ} (hB : IntegrableOn B (Icc 0 1))
    (hHB : ∀ z ∈ Icc a b ×ˢ Icc 0 1, |H z.2 (u z)| ≤ B z.2) :
    ∫ z in Icc a b ×ˢ Icc 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (linearHomotopy (nodalSmoothingCoeff c) 0 H) u z ≤
      cylinderAction ω.val (fun t ↦ linearHomotopy (nodalSmoothingCoeff c) 0 H (b, t)) v -
        cylinderAction ω.val (fun t ↦ linearHomotopy (nodalSmoothingCoeff c) 0 H (a, t))
          (rectangleTrans (u ∘ Prod.map (fun s ↦ a + (b - a) * s) id) v) +
        2 * ∫ t in Icc 0 1, B t := by
  have h := hω.integral_floerEnergyDensity_linearHomotopy_le_of_abs_le (H₀ := 0) contMDiff_const
    hH (contDiff_nodalSmoothingCoeff_right c) hu hab hv hv₀ hB fun z hz ↦ by simpa using hHB z hz
  linarith [setIntegral_abs_deriv_nodalSmoothingCoeff_mul_le c hab hHB]

/-- **The capped action shift along the smoothing cylinders, uniform in the gluing parameter.**
Under the hypotheses of
`TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_nodalSmoothingCoeff_le`, let the
rectangle reach the two ends of the cylinder, `a ≤ c - 2` and `2 ≤ b`, where the coefficient is `1`
and the datum is `H(t) dt`. If `u` solves the Floer equation `∂_s u + J_z (∂_t u - X_{G_z}(u)) = 0`
of the smoothing cylinder on `[a, b] × [0, 1]`, with almost complex structures `J z` on `T_{u z} M`
tamed by `ω`, then `A_H(γ_a, w # v) ≤ A_H(γ_b, v) + 2 ∫₀¹ B`, for the capped action
`TauCeti.cylinderAction`. The constant `2 ∫₀¹ B` does not depend on the gluing parameter. -/
theorem IsNondegenerate.cylinderAction_le_cylinderAction_add_of_nodalSmoothingCoeff
    (hω : ω.IsNondegenerate) (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H)) {c : ℝ}
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u) (hab : a ≤ b) (ha : a ≤ c - 2) (hb : 2 ≤ b)
    (hv : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 v) (hv₀ : ∀ t, v (0, t) = u (b, t))
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ Icc a b ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ Icc a b ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (linearHomotopy (nodalSmoothingCoeff c) 0 H z) (u z)) = 0)
    {B : ℝ → ℝ} (hB : IntegrableOn B (Icc 0 1))
    (hHB : ∀ z ∈ Icc a b ×ˢ Icc 0 1, |H z.2 (u z)| ≤ B z.2) :
    cylinderAction ω.val H (rectangleTrans (u ∘ Prod.map (fun s ↦ a + (b - a) * s) id) v) ≤
      cylinderAction ω.val H v +
        2 * ∫ t in Icc 0 1, B t := by
  have h := hω.cylinderAction_le_cylinderAction_add_of_linearHomotopy_of_abs_le (H₀ := 0)
    contMDiff_const hH (contDiff_nodalSmoothingCoeff_right c) hu hab hv hv₀ J hJ hfloer hB
    fun z hz ↦ by simpa using hHB z hz
  -- On the two ends the coefficient is `1`, so the homotopy is `H`.
  have hGa : (fun t ↦ linearHomotopy (nodalSmoothingCoeff c) 0 H (a, t)) = H :=
    funext (linearHomotopy_eq_right_of_eq_one (nodalSmoothingCoeff_of_le_sub_two ha))
  have hGb : (fun t ↦ linearHomotopy (nodalSmoothingCoeff c) 0 H (b, t)) = H :=
    funext (linearHomotopy_eq_right_of_eq_one (nodalSmoothingCoeff_of_two_le c hb))
  rw [hGa, hGb] at h
  linarith [setIntegral_abs_deriv_nodalSmoothingCoeff_mul_le c hab hHB]

end SmoothTwoForm

end TauCeti
