/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.OrbitCutoff.Discrete
import TauCeti.MeasureTheory.Group.Convolution.Basic

/-!
# Moving a quotient through a reproducing kernel

Let `R` be a subgroup of a group `G`, with left invariant measures `ν` on `R` and `μ` on `G`, and
let a countable group `Λ` act on both through `i : Λ →* R`, with a cutoff `β` on `G` whose
`Λ`-translates sum to one. Let `e` be an integrable kernel on `G` that reproduces a bounded
`Λ`-invariant function `y` by right convolution: `∫ e(z⁻¹ x) y(x) dμ(x) = y(z)`. For a
`Λ`-invariant `W` on `R` with `β W` integrable,

`∫_G β(x) (∫_R e(g⁻¹ s⁻¹ x) W(s) dν(s)) y(x) dμ(x) = ∫_R β(s) W(s) y(s g) dν(s)`

(`MeasureTheory.integral_cutoff_integral_kernel_mul`): the quotient by `Λ` moves from `G` to `R`
(`MeasureTheory.integral_cutoff_swap`), and then the kernel reproduces `y`. This is the step of
the unfolding of a Poincaré series in which an integral formula for the Bessel function over the
real points `R` of the Bessel group is inserted.

## Main results

* `MeasureTheory.integral_cutoff_integral_kernel_mul`: the formula above.

## Attribution

Adapted from `New.Filling.Fits.integral_classCutoff_integral_mul` in
`src/New/Spanning/Unfolding/SeriesPeriod.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC; descended from https://github.com/lsernau/grh-lean). There `G` is
the real points of a unitary group, `R` those of its Bessel group, `Λ` a group of rational
unipotents and `y` a form of a given type; here they are general.
-/

public section

open scoped ENNReal

namespace MeasureTheory

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  {R : Subgroup G} {μ : Measure G} [SFinite μ] [μ.IsMulLeftInvariant] {ν : Measure R} [SFinite ν]

/-- **Moving a quotient through a reproducing kernel.** Let `R` be a subgroup of `G` with left
invariant measures `ν` and `μ`, `i : Λ →* R` with `Λ` countable, and `β` a measurable cutoff on `G`
whose `Λ`-translates sum to one. Let `e` be an integrable kernel and `y` a bounded `Λ`-invariant
function on `G` with `∫ e(z⁻¹ x) y(x) dμ(x) = y(z)` for all `z`, and `W` a `Λ`-invariant function
on `R` with `β W` integrable. Then
`∫_G β(x) (∫_R e(g⁻¹ s⁻¹ x) W(s) dν(s)) y(x) dμ(x) = ∫_R β(s) W(s) y(s g) dν(s)`. -/
theorem integral_cutoff_integral_kernel_mul {Λ : Type*} [Group Λ] [Countable Λ] [MeasurableMul R]
    [ν.IsMulLeftInvariant] (i : Λ →* R) {β : G → ℝ≥0∞} (hβ : Measurable β)
    (hβ_one : ∀ x : G, ∑' l : Λ, β (i l * x) = 1) {e : G → ℂ} (he_meas : Measurable e)
    (he : Integrable e μ) {y : G → ℂ} (hy_meas : Measurable y) (hy_bdd : ∃ C, ∀ x, ‖y x‖ ≤ C)
    (hy_inv : ∀ (l : Λ) (x : G), y (i l * x) = y x)
    (hy_fix : ∀ z : G, ∫ x, e (z⁻¹ * x) * y x ∂μ = y z) {W : R → ℂ} (hW : Measurable W)
    (hW_inv : ∀ (l : Λ) (s : R), W (i l * s) = W s)
    (hW_int : Integrable (fun s : R ↦ (β s).toReal • W s) ν) (g : G) :
    ∫ x, (β x).toReal • (∫ s, e (g⁻¹ * (s : G)⁻¹ * x) * W s ∂ν) * y x ∂μ =
      ∫ s, (β s).toReal • (W s * y (s * g)) ∂ν := by
  let F (p : R × G) : ℂ := W p.1 * (e (g⁻¹ * (p.1 : G)⁻¹ * p.2) * y p.2)
  have hF_inv (l : Λ) (s : R) (x : G) : F (i l * s, i l * x) = F (s, x) := by
    simp [F, hW_inv, hy_inv, mul_assoc]
  have hF : Measurable F := by
    refine hW.comp measurable_fst |>.mul ((he_meas.comp ?_).mul (hy_meas.comp measurable_snd))
    exact (measurable_const.mul (measurable_subtypeVal.comp measurable_fst).inv).mul measurable_snd
  -- All converges: `y` is bounded, `e` is integrable and `β W` is integrable.
  have hF_int : Integrable (fun p : R × G ↦ (β p.1).toReal • F p) (ν.prod μ) := by
    obtain ⟨C, hC⟩ := hy_bdd
    have h := (Integrable.mul_comp_mul_prod (μ := μ)
      (φ := fun s : R ↦ g⁻¹ * (s : G)⁻¹) (measurable_const.mul measurable_subtypeVal.inv)
      (by simpa only [Complex.real_smul] using hW_int) he).mul_bdd (c := C)
        (hy_meas.comp measurable_snd).aestronglyMeasurable
        (.of_forall fun p ↦ hC p.2)
    refine h.congr (.of_forall fun p ↦ ?_)
    simp only [F, Function.comp_apply, Complex.real_smul]
    ring
  -- The kernel `e` reproduces `y`.
  have h_fix (s : R) : ∫ x, F (s, x) ∂μ = W s * y (s * g) := by
    rw [← hy_fix, ← integral_const_mul]
    simp [F, mul_inv_rev, mul_assoc]
  calc _ = ∫ x, (β x).toReal • ∫ s, F (s, x) ∂ν ∂μ := by
        simp only [F, smul_mul_assoc, ← integral_mul_const, mul_assoc, mul_left_comm (W _)]
    _ = ∫ s, (β s).toReal • (∫ x, F (s, x) ∂μ) ∂ν :=
        integral_cutoff_swap μ ν i hβ hβ_one hF hF_inv hF_int
    _ = _ := by simp only [h_fix]

end MeasureTheory
