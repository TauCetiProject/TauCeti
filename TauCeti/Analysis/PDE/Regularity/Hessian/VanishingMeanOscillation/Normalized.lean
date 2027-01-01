/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Hessian.ZeroOrderShift
import TauCeti.Analysis.Matrix.EuclideanLin.BoundedMeanOscillation
import TauCeti.Analysis.PDE.Regularity.Hessian.HalfSpace.ShiftedSolvability
import TauCeti.Analysis.PDE.Regularity.Hessian.HalfSpace.VanishingMeanOscillation
import TauCeti.Analysis.PDE.Regularity.Hessian.Shifted.Solvability
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm.Basic
import TauCeti.MeasureTheory.Measure.Haar.HalfSpace
import TauCeti.MeasureTheory.Measure.Restrict

/-!
# Normalized `W^{2,p}` estimates and solvability for coefficients of vanishing mean oscillation

The interior, whole-space and shifted `W^{2,p}` estimates for the non-divergence equation

`∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu + ⟪b, ∇u⟫ + c u = f` on `ℝ^{n+1}`, `1 < p < ∞`,

with coefficients `a` of vanishing mean oscillation, and their counterparts near a flat boundary
portion and on a half-space for `u` vanishing on the boundary hyperplane, are proved in
`TauCeti.Analysis.PDE.Regularity.Hessian.VanishingMeanOscillation.Basic`,
`TauCeti.Analysis.PDE.Regularity.Hessian.HalfSpace.VanishingMeanOscillation` and
`TauCeti.Analysis.PDE.Regularity.Hessian.ZeroOrderShift` with constants chosen after the
ellipticity constants `λ` and `Λ` are fixed. So are the unique solvability of Krylov's shifted
equation `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u = f` in `W^{2,p}`, on the whole space and on a half-space with zero
boundary values, the agreement of its solutions across exponents and the resulting `W^{2,r}`
regularity, in `TauCeti.Analysis.PDE.Regularity.Hessian.Shifted.Solvability` and
`TauCeti.Analysis.PDE.Regularity.Hessian.HalfSpace.ShiftedSolvability`, whose thresholds
`μ ≥ K r₀⁻²` and `η_a(16 r₀) ≤ δ` have `K` and `δ` depending on `λ` and `Λ`. This file states all
of them with constants that depend on `λ` and `Λ` only through a bound `ratio` for `Λ / λ`,
uniformly over all `λ > 0`.

Dividing `a`, `b`, `c`, the shift `μ` and the datum `f` by `λ` does not change the solutions. It
turns the ellipticity constants `λ ≤ Λ ≤ ratio · λ` into `1 ≤ Λ / λ ≤ ratio`
(`TauCeti.PDE.UniformlyEllipticOn.inv_smul_of_le_mul`) and the VMO modulus `η_a` into `η_a / λ`
(`Matrix.vmoModulus_toEuclideanCLM_inv_smul_le`). So each estimate below is its counterpart at
the constants `(1, ratio)` applied to the rescaled equation. In the normalized statements the VMO
threshold reads `η_a(16 r₀) ≤ λ δ`, the lower-order bounds read `r₀ ‖b‖ ≤ B λ` and
`r₀² |c| ≤ G λ` on the whole space and `‖b‖ ≤ β λ` and `|c| ≤ γ λ` on a ball, and the datum
enters as `‖f‖ / λ`. For the shifted equation the threshold reads
`μ ≥ K λ r₀⁻²` and the estimate is `μ ‖u‖ + √(λ μ) ‖∇u‖ + λ ‖D²u‖ ≤ C ‖f‖`. Since the normalized
solvability and estimate thresholds have the same form, above the larger of them the shifted
operator is an isomorphism from `W^{2,p}` (with zero boundary values on a half-space) onto `Lᵖ`
whose inverse obeys this estimate, with all constants depending only on `n`, `p` and `ratio`.

## Main declarations

In the `TauCeti.PDE` namespace:

* `exists_mul_lpNorm_iteratedGradient_ball_le_of_vmoModulus_le_of_le_mul`: the interior estimate
  `(R - r)² ‖D²u‖_{Lᵖ(B_r)} ≤ C (R² ‖f‖_{Lᵖ(B_R)} / λ + ‖u‖_{Lᵖ(B_R)})`;
* `exists_mul_lpNorm_iteratedGradient_ball_le_of_add_inner_add_mul_eq_of_vmoModulus_le_of_le_mul`:
  the interior estimate with lower-order terms,
  `(R - r)² ‖D²u‖_{Lᵖ(B_r)} ≤ C (R² ‖f‖_{Lᵖ(B_R)} / λ + (1 + β R + γ R²)² ‖u‖_{Lᵖ(B_R)})`;
* `exists_lpNorm_iteratedGradient_ball_le_of_memVMO_of_le_mul`: its form below a radius `r₀`
  attached to a field of vanishing mean oscillation;
* `exists_norm_iteratedGradient_le_of_sum_mul_inner_eq_of_vmoModulus_le_of_le_mul` and
  `exists_norm_iteratedGradient_le_of_sum_mul_inner_eq_of_memVMO_of_le_mul`: the whole-space
  estimate `‖D²u‖_{Lᵖ} ≤ C (‖f‖_{Lᵖ} / λ + r₀⁻² ‖u‖_{Lᵖ})`;
* the whole-space estimate with lower-order terms and its form for a field of vanishing mean
  oscillation:
  `exists_norm_iteratedGradient_le_of_add_inner_add_mul_eq_of_vmoModulus_le_of_le_mul`
  `exists_norm_iteratedGradient_le_of_add_inner_add_mul_eq_of_memVMO_of_le_mul`
* Krylov's estimate with a zero-order shift, without and with lower-order terms, and its form for a
  field of vanishing mean oscillation:
  `exists_mul_norm_add_sqrt_mul_norm_add_mul_norm_le_of_sum_mul_inner_sub_mul_eq_of_vmoModulus_le`
  `exists_mul_norm_add_sqrt_mul_norm_add_mul_norm_le_of_add_inner_add_mul_sub_mul_eq`
  `exists_mul_norm_add_sqrt_mul_norm_add_mul_norm_le_of_sum_mul_inner_sub_mul_eq_of_memVMO`
* Krylov's shifted equation on the whole space: unique solvability, agreement of solutions across
  exponents, `W^{2,r}` regularity, and the integrability gain without the shift:
  `exists_forall_existsUnique_sum_mul_inner_sub_mul_eq_of_vmoModulus_le_of_le_mul`
  `exists_forall_value_ae_eq_of_sum_mul_inner_sub_mul_ae_eq_of_vmoModulus_le_of_le_mul`
  `exists_forall_exists_value_ae_eq_of_sum_mul_inner_sub_mul_eq_of_vmoModulus_le_of_le_mul`
  `exists_wkp_value_ae_eq_of_sum_mul_inner_eq_of_vmoModulus_le_of_le_mul`
* `exists_lpNorm_iteratedGradient_inter_ball_le_of_vmoModulus_le_of_le_mul` and
  `exists_lpNorm_iteratedGradient_inter_ball_le_of_memVMO_of_le_mul`: the estimate near a flat
  boundary portion, `‖D²u‖_{Lᵖ(Ω ∩ B_{R/2})} ≤ C (‖f‖ / λ + R⁻¹ ‖∇u‖ + R⁻² ‖u‖)` with the norms
  on the right over `Ω ∩ B_R`;
* `exists_norm_iteratedGradient_le_of_vmoModulus_le_of_inner_lt_of_le_mul` and
  `exists_norm_iteratedGradient_le_of_memVMO_of_inner_lt_of_le_mul`: the half-space estimate
  `‖D²u‖_{Lᵖ(H)} ≤ C (‖f‖_{Lᵖ(H)} / λ + r₀⁻² ‖u‖_{Lᵖ(H)})`;
* Krylov's estimate with a zero-order shift on a half-space, and its form for a field of
  vanishing mean oscillation:
  `exists_mul_norm_add_sqrt_mul_norm_add_mul_norm_le_of_vmoModulus_le_of_inner_lt`
  `exists_mul_norm_add_sqrt_mul_norm_add_mul_norm_le_of_memVMO_of_inner_lt`
* the same four statements for Krylov's shifted equation on a half-space with zero boundary
  values, named as on the whole space with `_of_inner_lt` inserted before `_of_le_mul`, for
  instance
  `exists_forall_existsUnique_sum_mul_inner_sub_mul_eq_of_vmoModulus_le_of_inner_lt_of_le_mul`.

The forms for coefficients of vanishing mean oscillation of these statements need no
normalization: for the three statements about the shifted equation the threshold `λ₀` depends on
`a` itself, and the integrability gain without the shift has no constants at all.

## References

* N. V. Krylov, *Parabolic and elliptic equations with VMO coefficients*, Comm. Partial
  Differential Equations **32** (2007), 453–475, Theorem 2.6.
* F. Chiarenza, M. Frasca, P. Longo, *Interior W^{2,p} estimates for non divergence elliptic
  equations with discontinuous coefficients*, Ricerche Mat. **40** (1991), 149–168.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Lemma 9.16.
-/

public section

noncomputable section

namespace TauCeti

namespace PDE

open MeasureTheory TopologicalSpace Metric Set
open Matrix (toEuclideanCLM_smul_apply locallyIntegrable_toEuclideanCLM_smul
  vmoModulus_toEuclideanCLM_inv_smul_le)
open scoped ENNReal NNReal InnerProductSpace ContDiff

variable {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

section Rescaling

variable {X ι : Type*} [Fintype ι]

/-- Dividing the principal part of the non-divergence operator by `λ`. -/
private theorem sum_inv_smul_mul_eq (lam : ℝ) (a : X → Matrix ι ι ℝ) (x : X)
    (g : ι → ι → ℝ) :
    ∑ i, ∑ j, (lam⁻¹ • a) x i j * g i j = lam⁻¹ * ∑ i, ∑ j, a x i j * g i j := by
  simp only [Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- Dividing the shifted non-divergence operator `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼ - μ` by `λ`. -/
private theorem sum_inv_smul_mul_sub_mul_eq (lam μ v : ℝ) (a : X → Matrix ι ι ℝ) (x : X)
    (g : ι → ι → ℝ) :
    ∑ i, ∑ j, (lam⁻¹ • a) x i j * g i j - lam⁻¹ * μ * v =
      lam⁻¹ * (∑ i, ∑ j, a x i j * g i j - μ * v) := by
  rw [sum_inv_smul_mul_eq]
  ring

end Rescaling

/-- From the normalized shifted estimate for `λ⁻¹ μ`, `λ⁻¹ • f` and `λ > 0`, the estimate
`μ ‖u‖ + √(λ μ) ‖∇u‖ + λ ‖D²u‖ ≤ C ‖f‖`. -/
private theorem mul_add_sqrt_mul_add_mul_le_of_le {lam μ U V D C F : ℝ} (hlam : 0 < lam)
    (h : lam⁻¹ * μ * U + √(lam⁻¹ * μ) * V + D ≤ C * (lam⁻¹ * F)) :
    μ * U + √(lam * μ) * V + lam * D ≤ C * F := by
  have hsq : √(lam * μ) = lam * √(lam⁻¹ * μ) := by
    rw [show lam * μ = lam ^ 2 * (lam⁻¹ * μ) by field_simp, Real.sqrt_mul (sq_nonneg lam),
      Real.sqrt_sq hlam.le]
  have h' := mul_le_mul_of_nonneg_left h hlam.le
  calc μ * U + √(lam * μ) * V + lam * D
      = lam * (lam⁻¹ * μ * U + √(lam⁻¹ * μ) * V + D) := by
        rw [hsq]
        field_simp
    _ ≤ lam * (C * (lam⁻¹ * F)) := h'
    _ = C * F := by field_simp

/-- On the whole space, the representative of `λ⁻¹ • f` for an `Lᵖ` class `f` is almost
everywhere `λ⁻¹` times that of `f`. -/
private theorem ae_coeFn_inv_smul {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    {μ : Measure X} {q : ℝ≥0∞} (lam : ℝ) (f : Lp ℝ q (μ.restrict (⊤ : Opens X))) :
    ∀ᵐ x ∂μ, (lam⁻¹ • f) x = lam⁻¹ * f x :=
  ((Lp.coeFn_smul lam⁻¹ f).filter_mono Measure.ae_le_ae_restrict_coe_opens_top).mono
    fun x hx => by rw [hx, Pi.smul_apply, smul_eq_mul]

section LowerOrder

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- A drift bound `r ‖b‖ ≤ B λ` becomes `r ‖λ⁻¹ • b‖ ≤ B` once `b` is divided by `λ > 0`. -/
private theorem ae_mul_norm_inv_smul_le {b : X → E} {lam r B : ℝ} (hlam : 0 < lam)
    (h : ∀ᵐ x ∂μ, r * ‖b x‖ ≤ B * lam) : ∀ᵐ x ∂μ, r * ‖(lam⁻¹ • b) x‖ ≤ B :=
  h.mono fun _ hx => (mul_norm_inv_smul_le_iff hlam).2 hx

/-- A potential bound `r |c| ≤ G λ` becomes `r |λ⁻¹ c| ≤ G` once `c` is divided by `λ > 0`. -/
private theorem ae_mul_abs_inv_mul_le {c : X → ℝ} {lam r G : ℝ} (hlam : 0 < lam)
    (h : ∀ᵐ x ∂μ, r * |c x| ≤ G * lam) : ∀ᵐ x ∂μ, r * |lam⁻¹ * c x| ≤ G :=
  ae_mul_norm_inv_smul_le (b := c) hlam h

/-- A drift bound `‖b‖ ≤ B λ` on `s` becomes `‖λ⁻¹ • b‖ ≤ B` on `s` once `b` is divided by
`λ > 0`. -/
private theorem ae_norm_inv_smul_le_of_mem {b : X → E} {s : Set X} {lam B : ℝ} (hlam : 0 < lam)
    (h : ∀ᵐ x ∂μ, x ∈ s → ‖b x‖ ≤ B * lam) : ∀ᵐ x ∂μ, x ∈ s → ‖(lam⁻¹ • b) x‖ ≤ B :=
  h.mono fun _ hx hxs => (norm_inv_smul_le_iff hlam).2 ((hx hxs).trans_eq (mul_comm _ _))

/-- A potential bound `|c| ≤ G λ` on `s` becomes `|λ⁻¹ c| ≤ G` on `s` once `c` is divided by
`λ > 0`. -/
private theorem ae_abs_inv_mul_le_of_mem {c : X → ℝ} {s : Set X} {lam G : ℝ} (hlam : 0 < lam)
    (h : ∀ᵐ x ∂μ, x ∈ s → |c x| ≤ G * lam) : ∀ᵐ x ∂μ, x ∈ s → |lam⁻¹ * c x| ≤ G :=
  ae_norm_inv_smul_le_of_mem (b := c) hlam h

end LowerOrder

section Interior

/-- **The interior Calderón–Zygmund estimate with lower-order terms for coefficients of vanishing
mean oscillation, normalized by the ellipticity constant.** Let `1 < p < ∞` and `ratio ∈ ℝ`. There
are constants `C` and `δ > 0`, depending only on `n`, `p` and `ratio`, with the following property.
Let `0 < λ ≤ Λ ≤ ratio · λ`, let `a` be a coefficient matrix on `ℝ^{n+1}`, neither symmetric nor
continuous in general, whose operators `a(x)` are locally integrable, uniformly elliptic with the
constants `λ, Λ` at almost every point of `B(x₀, R)`, and of VMO modulus `η_a(16 R) ≤ λ δ`, and let
`b` and `c` be measurable lower-order coefficients with `‖b(x)‖ ≤ β λ` and `|c(x)| ≤ γ λ` for almost
every `x ∈ B_R = B(x₀, R)`. Let `r < R` with `B_R ⊆ Ω`. Then every `u ∈ W^{2,p}(Ω)` with
`∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu + ⟪b, ∇u⟫ + c u = f` almost everywhere on `B_R` satisfies

`(R - r)² ‖D²u‖_{Lᵖ(B_r)} ≤ C (R² ‖f‖_{Lᵖ(B_R)} / λ + (1 + β R + γ R²)² ‖u‖_{Lᵖ(B_R)})`.

In the `TauCeti.PDE` namespace this is
`exists_mul_lpNorm_iteratedGradient_ball_le_of_sum_mul_inner_add_inner_add_mul_eq_of_vmoModulus_le`
with constants uniform in `λ`: the coefficients enter only through `Λ / λ`, the normalized VMO
modulus `η_a / λ` and the dimensionless bounds `β R` for `R ‖b‖_∞ / λ` and `γ R²` for
`R² ‖c‖_∞ / λ`. -/
theorem
  exists_mul_lpNorm_iteratedGradient_ball_le_of_add_inner_add_mul_eq_of_vmoModulus_le_of_le_mul
    (hp : 1 < p) (hp_top : p ≠ ⊤) (ratio : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {lam Lam : ℝ}
        {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        {b : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
        {c : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {x₀ : EuclideanSpace ℝ (Fin (n + 1))}
        {R β γ : ℝ},
        LocallyIntegrable (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
        (∀ᵐ x ∂volume.restrict (ball x₀ R), UniformlyEllipticOn {x} a lam Lam) →
        Lam ≤ ratio * lam →
        vmoModulus (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume (16 * R) ≤
          ENNReal.ofReal (lam * δ) →
        AEStronglyMeasurable b (volume.restrict (ball x₀ R)) →
        (∀ᵐ x, x ∈ ball x₀ R → ‖b x‖ ≤ β * lam) →
        AEStronglyMeasurable c (volume.restrict (ball x₀ R)) →
        (∀ᵐ x, x ∈ ball x₀ R → |c x| ≤ γ * lam) →
      ∀ {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}, ball x₀ R ⊆ Omega →
      ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) Omega p 2)
        (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ),
        (∀ᵐ x ∂(volume.restrict (ball x₀ R)),
          ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ +
            ⟪b x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫_ℝ +
            c x * Wkp.value 2 u x = f x) →
      ∀ {r : ℝ}, r < R →
        (R - r) ^ 2 * lpNorm (Wkp.iteratedGradient 1 u) p (volume.restrict (ball x₀ r)) ≤
          C * (R ^ 2 * (lpNorm f p (volume.restrict (ball x₀ R)) / lam) +
            (1 + β * R + γ * R ^ 2) ^ 2 *
              lpNorm (Wkp.value 2 u) p (volume.restrict (ball x₀ R))) :=
  exists_mul_lpNorm_iteratedGradient_ball_le_of_sum_mul_inner_add_inner_add_mul_eq_of_vmoModulus_le
      (n := n) hp hp_top 1 ratio |>.elim fun C ⟨δ, hδ, H⟩ =>
    ⟨C, δ, hδ, fun {lam Lam a b c x₀ R β γ} hloc hell hratio hη hb hbβ hc hcγ {Omega} hR u f heq
        {r} hrR => by
      -- For `R ≤ 0` both sides vanish.
      rcases le_or_gt R 0 with hR0 | hR0
      · simp [ball_eq_empty.2 hR0, ball_eq_empty.2 (hrR.le.trans hR0)]
      obtain ⟨hlam, -⟩ := pos_and_le_of_ae_restrict_uniformlyEllipticOn
        (measure_ball_pos volume x₀ hR0).ne' hell
      -- Divide `a`, `b`, `c` and `f` by `λ` and apply the estimate at the constants `(1, ratio)`.
      have h := H (a := lam⁻¹ • a) (b := lam⁻¹ • b) (c := fun x => lam⁻¹ * c x)
        (locallyIntegrable_toEuclideanCLM_smul hloc lam⁻¹)
        (hell.mono fun _ h => h.inv_smul_of_le_mul hratio)
        (vmoModulus_toEuclideanCLM_inv_smul_le hlam hη) (hb.const_smul _)
        (ae_norm_inv_smul_le_of_mem hlam hbβ) (hc.const_mul _) (ae_abs_inv_mul_le_of_mem hlam hcγ)
        hR u (lam⁻¹ • f) (heq.mono fun x hx => by
          rw [sum_inv_smul_mul_eq, Pi.smul_apply, Pi.smul_apply, real_inner_smul_left, ← hx,
            smul_eq_mul]
          ring) hrR
      rwa [lpNorm_const_smul_of_nonneg (inv_nonneg.2 hlam.le), inv_mul_eq_div] at h⟩

/-- **The interior Calderón–Zygmund estimate for coefficients of vanishing mean oscillation,
normalized by the ellipticity constant.** Let `1 < p < ∞` and `ratio ∈ ℝ`. There are constants `C`
and `δ > 0`, depending only on `n`, `p` and `ratio`, with the following property. Let
`0 < λ ≤ Λ ≤ ratio · λ`, and let `a` be a coefficient matrix on `ℝ^{n+1}`, neither symmetric nor
continuous in general, whose operators `a(x)` are locally integrable, uniformly elliptic with the
constants `λ, Λ` at almost every point of `B(x₀, R)`, and of VMO modulus `η_a(16 R) ≤ λ δ`. Let
`r < R` with `B(x₀, R) ⊆ Ω`. Then every `u ∈ W^{2,p}(Ω)` with `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu = f` almost everywhere
on `B_R = B(x₀, R)` satisfies

`(R - r)² ‖D²u‖_{Lᵖ(B_r)} ≤ C (R² ‖f‖_{Lᵖ(B_R)} / λ + ‖u‖_{Lᵖ(B_R)})`.

This is `TauCeti.PDE.exists_mul_lpNorm_iteratedGradient_ball_le_of_vmoModulus_le` with constants
uniform in `λ`. -/
theorem exists_mul_lpNorm_iteratedGradient_ball_le_of_vmoModulus_le_of_le_mul (hp : 1 < p)
    (hp_top : p ≠ ⊤) (ratio : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {lam Lam : ℝ}
        {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ},
        LocallyIntegrable (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
        (∀ᵐ x ∂volume.restrict (ball x₀ R), UniformlyEllipticOn {x} a lam Lam) →
        Lam ≤ ratio * lam →
        vmoModulus (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume (16 * R) ≤
          ENNReal.ofReal (lam * δ) →
      ∀ {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}, ball x₀ R ⊆ Omega →
      ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) Omega p 2)
        (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ),
        (∀ᵐ x ∂(volume.restrict (ball x₀ R)),
          ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ = f x) →
      ∀ {r : ℝ}, r < R →
        (R - r) ^ 2 * lpNorm (Wkp.iteratedGradient 1 u) p (volume.restrict (ball x₀ r)) ≤
          C * (R ^ 2 * (lpNorm f p (volume.restrict (ball x₀ R)) / lam) +
            lpNorm (Wkp.value 2 u) p (volume.restrict (ball x₀ R))) :=
  exists_mul_lpNorm_iteratedGradient_ball_le_of_add_inner_add_mul_eq_of_vmoModulus_le_of_le_mul
      (n := n) hp hp_top ratio |>.elim fun C ⟨δ, hδ, hmain⟩ =>
    ⟨C, δ, hδ, fun {lam Lam a x₀ R} hloc hell hratio hη {Omega} hR u f heq {r} hrR => by
      simpa using hmain (b := 0) (c := 0) (β := 0) (γ := 0) hloc hell hratio hη
        aestronglyMeasurable_const (ae_of_all _ fun _ _ => by simp) aestronglyMeasurable_const
        (ae_of_all _ fun _ _ => by simp) hR u f (heq.mono fun x hx => by simpa using hx) hrR⟩

/-- **The interior Calderón–Zygmund estimate for coefficients of vanishing mean oscillation, below
a radius `r₀`, normalized by the ellipticity constant.** Let `1 < p < ∞` and `ratio ∈ ℝ`. There is
a constant `C`, depending only on `n`, `p` and `ratio`, with the following property. Let
`0 < λ` and `Λ ≤ ratio · λ`, and let `a` be a coefficient matrix on `ℝ^{n+1}` whose operators `a(x)`
have vanishing mean oscillation. Then there is a radius `r₀ > 0` such that for every ball
`B_R = B(x₀, R) ⊆ Ω` with `R ≤ r₀` at almost every point of which `a` is uniformly elliptic with the
constants `λ, Λ`, every
`u ∈ W^{2,p}(Ω)` with `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu = f` almost everywhere on `B_R` satisfies

`‖D²u‖_{Lᵖ(B_{R/2})} ≤ C (‖f‖_{Lᵖ(B_R)} / λ + R⁻² ‖u‖_{Lᵖ(B_R)})`.

This is `TauCeti.PDE.exists_lpNorm_iteratedGradient_ball_le_of_memVMO` with a constant uniform in
`λ`; the radius `r₀` depends on `a`. -/
theorem exists_lpNorm_iteratedGradient_ball_le_of_memVMO_of_le_mul (hp : 1 < p)
    (hp_top : p ≠ ⊤) (ratio : ℝ) :
    ∃ C : ℝ≥0, ∀ {lam Lam : ℝ}
      {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ},
      MemVMO (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
      0 < lam → Lam ≤ ratio * lam →
      ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}, R ≤ r₀ →
      (∀ᵐ x ∂volume.restrict (ball x₀ R), UniformlyEllipticOn {x} a lam Lam) →
      ∀ {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}, ball x₀ R ⊆ Omega →
      ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) Omega p 2)
        (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ),
        (∀ᵐ x ∂(volume.restrict (ball x₀ R)),
          ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ = f x) →
        lpNorm (Wkp.iteratedGradient 1 u) p (volume.restrict (ball x₀ (R / 2))) ≤
          C * (lpNorm f p (volume.restrict (ball x₀ R)) / lam +
            (R ^ 2)⁻¹ * lpNorm (Wkp.value 2 u) p (volume.restrict (ball x₀ R))) := by
  obtain ⟨C, H⟩ := exists_lpNorm_iteratedGradient_ball_le_of_memVMO (n := n) hp hp_top 1 ratio
  refine ⟨C, fun {lam Lam a} hvmo hlam hratio => ?_⟩
  obtain ⟨r₀, hr₀, hr⟩ := H (a := lam⁻¹ • a)
    (by rw [toEuclideanCLM_smul_apply]; exact hvmo.const_smul _)
  refine ⟨r₀, hr₀, fun {x₀ R} hRr hell {Omega} hR u f heq => ?_⟩
  have h := hr hRr (hell.mono fun _ h => h.inv_smul_of_le_mul hratio) hR u (lam⁻¹ • f)
    (heq.mono fun x hx => by rw [sum_inv_smul_mul_eq, hx, Pi.smul_apply, smul_eq_mul])
  rwa [lpNorm_const_smul_of_nonneg (inv_nonneg.2 hlam.le), inv_mul_eq_div] at h

end Interior

section WholeSpace

/-- **The Calderón–Zygmund estimate in `W^{2,p}(ℝ^{n+1})`, explicit in the VMO modulus and
normalized by the ellipticity constant.** Let `1 < p < ∞` and `ratio ∈ ℝ`. There are constants `C`
and `δ > 0`, depending only on `n`, `p` and `ratio`, with the following property. Let
`0 < λ ≤ Λ ≤ ratio · λ`, let `a` be a coefficient matrix on `ℝ^{n+1}`, neither symmetric nor
continuous in general, whose operators `a(x)` are locally integrable and uniformly elliptic with the
constants `λ, Λ` almost everywhere, and let `r₀ > 0` be a radius with `η_a(16 r₀) ≤ λ δ`. Then every
`u ∈ W^{2,p}(ℝ^{n+1})` with `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu = f ∈ Lᵖ(ℝ^{n+1})` almost everywhere satisfies

`‖D²u‖_{Lᵖ} ≤ C (‖f‖_{Lᵖ} / λ + r₀⁻² ‖u‖_{Lᵖ})`.

This is `TauCeti.PDE.exists_norm_iteratedGradient_le_of_sum_mul_inner_eq_of_vmoModulus_le` with
constants uniform in `λ`. -/
theorem exists_norm_iteratedGradient_le_of_sum_mul_inner_eq_of_vmoModulus_le_of_le_mul
    (hp : 1 < p) (hp_top : p ≠ ⊤) (ratio : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {lam Lam : ℝ}
        {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {r₀ : ℝ},
        LocallyIntegrable (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
        (∀ᵐ x, UniformlyEllipticOn {x} a lam Lam) →
        Lam ≤ ratio * lam → 0 < r₀ →
        vmoModulus (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume (16 * r₀) ≤
          ENNReal.ofReal (lam * δ) →
      ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2)
        (f : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))))),
        (∀ᵐ x, ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
          EuclideanSpace.single j 1⟫_ℝ = f x) →
        ‖Wkp.iteratedGradient 1 u‖ ≤ C * (‖f‖ / lam + (r₀ ^ 2)⁻¹ * ‖Wkp.value 2 u‖) := by
  obtain ⟨C, δ, hδ, H⟩ :=
    exists_norm_iteratedGradient_le_of_sum_mul_inner_eq_of_vmoModulus_le (n := n) hp hp_top 1 ratio
  refine ⟨C, δ, hδ, fun {lam Lam a r₀} hloc hell hratio hr₀ hη u f heq => ?_⟩
  have hlam : 0 < lam := (pos_and_le_of_ae_uniformlyEllipticOn hell).1
  have h := H (a := lam⁻¹ • a) (locallyIntegrable_toEuclideanCLM_smul hloc lam⁻¹)
    (hell.mono fun _ h => h.inv_smul_of_le_mul hratio) hr₀
    (vmoModulus_toEuclideanCLM_inv_smul_le hlam hη) u
    (lam⁻¹ • f) (by
      filter_upwards [heq, ae_coeFn_inv_smul lam f] with x hx h
      rw [h, ← hx, sum_inv_smul_mul_eq])
  rwa [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hlam.le), inv_mul_eq_div] at h

/-- **The Calderón–Zygmund estimate in `W^{2,p}(ℝ^{n+1})` for coefficients of vanishing mean
oscillation, normalized by the ellipticity constant.** Let `1 < p < ∞` and `ratio ∈ ℝ`. There is a
constant `C`, depending only on `n`, `p` and `ratio`, with the following property. Let
`0 < λ ≤ Λ ≤ ratio · λ`, and let `a` be a coefficient matrix on `ℝ^{n+1}`, uniformly elliptic with
the constants `λ, Λ` almost everywhere, whose operators `a(x)` have vanishing mean oscillation. Then
there is a radius `r₀ > 0` such that every `u ∈ W^{2,p}(ℝ^{n+1})` with
`∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu = f ∈ Lᵖ(ℝ^{n+1})` almost everywhere satisfies

`‖D²u‖_{Lᵖ} ≤ C (‖f‖_{Lᵖ} / λ + r₀⁻² ‖u‖_{Lᵖ})`.

The radius `r₀` depends on `a`; any radius with `η_a(16 r₀) ≤ λ δ` works in
`TauCeti.PDE.exists_norm_iteratedGradient_le_of_sum_mul_inner_eq_of_vmoModulus_le_of_le_mul`. -/
theorem exists_norm_iteratedGradient_le_of_sum_mul_inner_eq_of_memVMO_of_le_mul (hp : 1 < p)
    (hp_top : p ≠ ⊤) (ratio : ℝ) :
    ∃ C : ℝ≥0, ∀ {lam Lam : ℝ}
      {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ},
      MemVMO (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
      (∀ᵐ x, UniformlyEllipticOn {x} a lam Lam) → Lam ≤ ratio * lam →
      ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2)
        (f : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))))),
        (∀ᵐ x, ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
          EuclideanSpace.single j 1⟫_ℝ = f x) →
        ‖Wkp.iteratedGradient 1 u‖ ≤ C * (‖f‖ / lam + (r₀ ^ 2)⁻¹ * ‖Wkp.value 2 u‖) := by
  obtain ⟨C, δ, hδ, H⟩ :=
    exists_norm_iteratedGradient_le_of_sum_mul_inner_eq_of_vmoModulus_le_of_le_mul (n := n) hp
      hp_top ratio
  refine ⟨C, fun {lam Lam a} hvmo hell hratio => ?_⟩
  obtain ⟨r₀, hr₀, hη⟩ := hvmo.exists_vmoModulus_mul_le
    (ENNReal.ofReal_pos.2 (mul_pos (pos_and_le_of_ae_uniformlyEllipticOn hell).1 hδ))
    (by norm_num : (0 : ℝ) < 16)
  exact ⟨r₀, hr₀, H hvmo.memBMO.locallyIntegrable hell hratio hr₀ hη⟩

/-- **The Calderón–Zygmund estimate in `W^{2,p}(ℝ^{n+1})` with lower-order terms, explicit in the
VMO modulus and normalized by the ellipticity constant.** Let `1 < p < ∞` and `ratio ∈ ℝ`. There is
`δ > 0`, depending only on `n`, `p` and `ratio`, and for all bounds `B, G ≥ 0` a constant `C`,
depending only on `n`, `p`, `ratio`, `B` and `G`, with the following property. Let
`0 < λ ≤ Λ ≤ ratio · λ`, let `a` be a coefficient matrix on `ℝ^{n+1}`, neither symmetric nor
continuous in general, whose operators `a(x)` are locally integrable and uniformly elliptic with the
constants `λ, Λ` almost everywhere, let `r₀ > 0` be a radius with `η_a(16 r₀) ≤ λ δ`, and let `b`,
`c` be measurable with `r₀ ‖b‖ ≤ B λ` and `r₀² |c| ≤ G λ` almost everywhere. Then every
`u ∈ W^{2,p}(ℝ^{n+1})` with `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu + ⟪b, ∇u⟫ + c u = f ∈ Lᵖ(ℝ^{n+1})` almost everywhere
satisfies

`‖D²u‖_{Lᵖ} ≤ C (‖f‖_{Lᵖ} / λ + r₀⁻² ‖u‖_{Lᵖ})`.

In the `TauCeti.PDE` namespace this is
`exists_norm_iteratedGradient_le_of_sum_mul_inner_add_inner_add_mul_eq_of_vmoModulus_le` with
constants uniform in `λ`: the coefficients enter only through `Λ / λ`, the normalized VMO modulus
`η_a / λ` and the dimensionless bounds `r₀ ‖b‖_∞ / λ` and `r₀² ‖c‖_∞ / λ`. -/
theorem exists_norm_iteratedGradient_le_of_add_inner_add_mul_eq_of_vmoModulus_le_of_le_mul
    (hp : 1 < p) (hp_top : p ≠ ⊤) (ratio : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ B G : ℝ≥0, ∃ C : ℝ≥0,
      ∀ {lam Lam : ℝ}
        {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        {b : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
        {c : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {r₀ : ℝ},
        LocallyIntegrable (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
        (∀ᵐ x, UniformlyEllipticOn {x} a lam Lam) →
        Lam ≤ ratio * lam → 0 < r₀ →
        vmoModulus (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume (16 * r₀) ≤
          ENNReal.ofReal (lam * δ) →
        AEStronglyMeasurable b volume → (∀ᵐ x, r₀ * ‖b x‖ ≤ B * lam) →
        AEStronglyMeasurable c volume → (∀ᵐ x, r₀ ^ 2 * |c x| ≤ G * lam) →
      ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2)
        (f : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))))),
        (∀ᵐ x, ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ +
          ⟪b x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫_ℝ + c x * Wkp.value 2 u x = f x) →
        ‖Wkp.iteratedGradient 1 u‖ ≤ C * (‖f‖ / lam + (r₀ ^ 2)⁻¹ * ‖Wkp.value 2 u‖) := by
  obtain ⟨δ, hδ, H⟩ :=
    exists_norm_iteratedGradient_le_of_sum_mul_inner_add_inner_add_mul_eq_of_vmoModulus_le
      (n := n) hp hp_top 1 ratio
  refine ⟨δ, hδ, fun B G => ?_⟩
  obtain ⟨C, hC⟩ := H B G
  refine ⟨C, fun {lam Lam a b c r₀} hloc hell hratio hr₀ hη hb hbB hc hcG u f heq => ?_⟩
  have hlam : 0 < lam := (pos_and_le_of_ae_uniformlyEllipticOn hell).1
  have hlam' : 0 ≤ lam⁻¹ := inv_nonneg.2 hlam.le
  have h := hC (a := lam⁻¹ • a) (b := lam⁻¹ • b) (c := fun x => lam⁻¹ * c x)
    (locallyIntegrable_toEuclideanCLM_smul hloc lam⁻¹)
    (hell.mono fun _ h => h.inv_smul_of_le_mul hratio) hr₀
    (vmoModulus_toEuclideanCLM_inv_smul_le hlam hη) (hb.const_smul _)
    (ae_mul_norm_inv_smul_le hlam hbB) (hc.const_mul _) (ae_mul_abs_inv_mul_le hlam hcG)
    u (lam⁻¹ • f) (by
      filter_upwards [heq, ae_coeFn_inv_smul lam f] with x hx h
      rw [h, ← hx, sum_inv_smul_mul_eq, Pi.smul_apply, real_inner_smul_left]
      ring)
  rwa [norm_smul, Real.norm_of_nonneg hlam', inv_mul_eq_div] at h

/-- **The Calderón–Zygmund estimate in `W^{2,p}(ℝ^{n+1})` with lower-order terms, for coefficients
of vanishing mean oscillation, normalized by the ellipticity constant.** Let `1 < p < ∞`,
`ratio ∈ ℝ` and `B, G ≥ 0`. There is a constant `C`, depending only on `n`, `p`, `ratio`, `B` and
`G`, with the following property. Let `0 < λ ≤ Λ ≤ ratio · λ`, and let `a` be a coefficient matrix
on `ℝ^{n+1}`, uniformly elliptic with the constants `λ, Λ` almost everywhere, whose operators `a(x)`
have vanishing mean oscillation. Then there is a radius `r₀ > 0` such that for every `0 < r ≤ r₀`
and all measurable `b`, `c` with `r ‖b‖ ≤ B λ` and `r² |c| ≤ G λ` almost everywhere, every
`u ∈ W^{2,p}(ℝ^{n+1})` with `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu + ⟪b, ∇u⟫ + c u = f ∈ Lᵖ(ℝ^{n+1})` almost everywhere
satisfies

`‖D²u‖_{Lᵖ} ≤ C (‖f‖_{Lᵖ} / λ + r⁻² ‖u‖_{Lᵖ})`.

The radius `r₀` depends on `a`. Allowing every `r ≤ r₀` lets bounded `b` and `c` meet the bounds
`r ‖b‖ ≤ B λ` and `r² |c| ≤ G λ` by shrinking `r`, as in
`TauCeti.PDE.exists_norm_iteratedGradient_le_of_sum_mul_inner_add_inner_add_mul_eq_of_memVMO`.
Any radius with `η_a(16 r) ≤ λ δ` works in
`TauCeti.PDE.exists_norm_iteratedGradient_le_of_add_inner_add_mul_eq_of_vmoModulus_le_of_le_mul`. -/
theorem exists_norm_iteratedGradient_le_of_add_inner_add_mul_eq_of_memVMO_of_le_mul (hp : 1 < p)
    (hp_top : p ≠ ⊤) (ratio : ℝ) (B G : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ {lam Lam : ℝ}
      {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ},
      MemVMO (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
      (∀ᵐ x, UniformlyEllipticOn {x} a lam Lam) → Lam ≤ ratio * lam →
      ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ {r : ℝ}
        {b : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
        {c : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}, 0 < r → r ≤ r₀ →
        AEStronglyMeasurable b volume → (∀ᵐ x, r * ‖b x‖ ≤ B * lam) →
        AEStronglyMeasurable c volume → (∀ᵐ x, r ^ 2 * |c x| ≤ G * lam) →
      ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2)
        (f : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))))),
        (∀ᵐ x, ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ +
          ⟪b x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫_ℝ + c x * Wkp.value 2 u x = f x) →
        ‖Wkp.iteratedGradient 1 u‖ ≤ C * (‖f‖ / lam + (r ^ 2)⁻¹ * ‖Wkp.value 2 u‖) := by
  obtain ⟨δ, hδ, H⟩ :=
    exists_norm_iteratedGradient_le_of_add_inner_add_mul_eq_of_vmoModulus_le_of_le_mul (n := n) hp
      hp_top ratio
  obtain ⟨C, hC⟩ := H B G
  refine ⟨C, fun {lam Lam a} hvmo hell hratio => ?_⟩
  obtain ⟨r₀, hr₀, hη⟩ := hvmo.exists_vmoModulus_mul_le
    (ENNReal.ofReal_pos.2 (mul_pos (pos_and_le_of_ae_uniformlyEllipticOn hell).1 hδ))
    (by norm_num : (0 : ℝ) < 16)
  exact ⟨r₀, hr₀, fun {r b c} hr hrr₀ => hC hvmo.memBMO.locallyIntegrable hell hratio hr
    ((monotone_vmoModulus _ _ (by linarith)).trans hη)⟩

/-- **Krylov's whole-space `W^{2,p}` estimate with a zero-order shift, explicit in the VMO modulus
and normalized by the ellipticity constant.** Let `1 < p < ∞` and `ratio ∈ ℝ`. There are constants
`C`, `K > 0` and `δ > 0`, depending only on `n`, `p` and `ratio`, with the following property. Let
`0 < λ ≤ Λ ≤ ratio · λ`, let `a` be a coefficient matrix on `ℝ^{n+1}`, neither symmetric nor
continuous in general, whose operators `a(x)` are locally integrable and uniformly elliptic with
constants `λ, Λ` almost everywhere, and let `r₀ > 0` be a radius with `η_a(16 r₀) ≤ λ δ`. Then for
every `μ ≥ K λ r₀⁻²`, every `u ∈ W^{2,p}(ℝ^{n+1})` with `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u = f ∈ Lᵖ` almost
everywhere satisfies

`μ ‖u‖_{Lᵖ} + √(λ μ) ‖∇u‖_{Lᵖ} + λ ‖D²u‖_{Lᵖ} ≤ C ‖f‖_{Lᵖ}`.

In the `TauCeti.PDE` namespace this is
`exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_sum_mul_inner_sub_mul_eq_of_vmoModulus_le` with
constants uniform in `λ`. The factors `λ` cannot be dropped: for `a = λ I` the solution of
`λ Δu - μ u = f` is `λ⁻¹` times that of `Δu - (μ / λ) u = f`. -/
theorem
    exists_mul_norm_add_sqrt_mul_norm_add_mul_norm_le_of_sum_mul_inner_sub_mul_eq_of_vmoModulus_le
    (hp : 1 < p) (hp_top : p ≠ ⊤) (ratio : ℝ) :
    ∃ C : ℝ≥0, ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧
      ∀ {lam Lam : ℝ}
        {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {r₀ : ℝ},
        LocallyIntegrable (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
        (∀ᵐ x, UniformlyEllipticOn {x} a lam Lam) →
        Lam ≤ ratio * lam → 0 < r₀ →
        vmoModulus (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume (16 * r₀) ≤
          ENNReal.ofReal (lam * δ) →
      ∀ μ : ℝ, K * lam * (r₀ ^ 2)⁻¹ ≤ μ →
      ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2)
        (f : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))))),
        (∀ᵐ x, ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
          EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 u x = f x) →
        μ * ‖Wkp.value 2 u‖ + √(lam * μ) * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ +
          lam * ‖Wkp.iteratedGradient 1 u‖ ≤ C * ‖f‖ := by
  obtain ⟨C, K, δ, hK, hδ, H⟩ :=
    exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_sum_mul_inner_sub_mul_eq_of_vmoModulus_le
      (n := n) hp hp_top 1 ratio
  refine ⟨C, K, δ, hK, hδ, fun {lam Lam a r₀} hloc hell hratio hr₀ hη μ hμ u f heq => ?_⟩
  have hlam : 0 < lam := (pos_and_le_of_ae_uniformlyEllipticOn hell).1
  have hlam' : 0 ≤ lam⁻¹ := inv_nonneg.2 hlam.le
  have h := H (a := lam⁻¹ • a) (locallyIntegrable_toEuclideanCLM_smul hloc lam⁻¹)
    (hell.mono fun _ h => h.inv_smul_of_le_mul hratio) hr₀
    (vmoModulus_toEuclideanCLM_inv_smul_le hlam hη)
    (lam⁻¹ * μ) ((le_inv_mul_iff₀ hlam).2 (by linarith))
    u (lam⁻¹ • f) (by
      filter_upwards [heq, ae_coeFn_inv_smul lam f] with x hx h
      rw [h, ← hx, sum_inv_smul_mul_eq]
      ring)
  rw [norm_smul, Real.norm_of_nonneg hlam'] at h
  exact mul_add_sqrt_mul_add_mul_le_of_le hlam h

/-- **Krylov's whole-space `W^{2,p}` estimate with a zero-order shift and lower-order terms,
explicit in the VMO modulus and normalized by the ellipticity constant.** Let `1 < p < ∞` and
`ratio ∈ ℝ`. There are constants `C` and `δ > 0`, depending only on `n`, `p` and `ratio`, and for
all bounds `B, G ≥ 0` a constant `K > 0`, depending moreover on `B` and `G`, with the following
property. Let `0 < λ ≤ Λ ≤ ratio · λ`, let `a` be a coefficient matrix on `ℝ^{n+1}`, neither
symmetric nor continuous in general, whose operators `a(x)` are locally integrable and uniformly
elliptic with constants `λ, Λ` almost everywhere, let `r₀ > 0` be a radius with `η_a(16 r₀) ≤ λ δ`,
and let `b`, `c` be measurable with `r₀ ‖b‖ ≤ B λ` and `r₀² |c| ≤ G λ` almost everywhere. Then for
every `μ ≥ K λ r₀⁻²`, every `u ∈ W^{2,p}(ℝ^{n+1})` with
`∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu + ⟪b, ∇u⟫ + c u - μ u = f ∈ Lᵖ` almost everywhere satisfies

`μ ‖u‖_{Lᵖ} + √(λ μ) ‖∇u‖_{Lᵖ} + λ ‖D²u‖_{Lᵖ} ≤ C ‖f‖_{Lᵖ}`.

In the `TauCeti.PDE` namespace this is
`exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_add_inner_add_mul_sub_mul_eq_of_vmoModulus_le`
with constants uniform in `λ`. -/
theorem exists_mul_norm_add_sqrt_mul_norm_add_mul_norm_le_of_add_inner_add_mul_sub_mul_eq
    (hp : 1 < p) (hp_top : p ≠ ⊤) (ratio : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧ ∀ B G : ℝ≥0, ∃ K : ℝ, 0 < K ∧
      ∀ {lam Lam : ℝ}
        {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        {b : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
        {c : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {r₀ : ℝ},
        LocallyIntegrable (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
        (∀ᵐ x, UniformlyEllipticOn {x} a lam Lam) →
        Lam ≤ ratio * lam → 0 < r₀ →
        vmoModulus (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume (16 * r₀) ≤
          ENNReal.ofReal (lam * δ) →
        AEStronglyMeasurable b volume → (∀ᵐ x, r₀ * ‖b x‖ ≤ B * lam) →
        AEStronglyMeasurable c volume → (∀ᵐ x, r₀ ^ 2 * |c x| ≤ G * lam) →
      ∀ μ : ℝ, K * lam * (r₀ ^ 2)⁻¹ ≤ μ →
      ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2)
        (f : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))))),
        (∀ᵐ x, ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ +
          ⟪b x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫_ℝ + c x * Wkp.value 2 u x -
            μ * Wkp.value 2 u x = f x) →
        μ * ‖Wkp.value 2 u‖ + √(lam * μ) * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ +
          lam * ‖Wkp.iteratedGradient 1 u‖ ≤ C * ‖f‖ := by
  obtain ⟨C, δ, hδ, H⟩ :=
    exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_add_inner_add_mul_sub_mul_eq_of_vmoModulus_le
      (n := n) hp hp_top 1 ratio
  refine ⟨C, δ, hδ, fun B G => ?_⟩
  obtain ⟨K, hK, hKC⟩ := H B G
  refine ⟨K, hK, fun {lam Lam a b c r₀} hloc hell hratio hr₀ hη hb hbB hc hcG μ hμ u f heq => ?_⟩
  have hlam : 0 < lam := (pos_and_le_of_ae_uniformlyEllipticOn hell).1
  have hlam' : 0 ≤ lam⁻¹ := inv_nonneg.2 hlam.le
  have h := hKC (a := lam⁻¹ • a) (b := lam⁻¹ • b) (c := fun x => lam⁻¹ * c x)
    (locallyIntegrable_toEuclideanCLM_smul hloc lam⁻¹)
    (hell.mono fun _ h => h.inv_smul_of_le_mul hratio) hr₀
    (vmoModulus_toEuclideanCLM_inv_smul_le hlam hη) (hb.const_smul _)
    (ae_mul_norm_inv_smul_le hlam hbB) (hc.const_mul _) (ae_mul_abs_inv_mul_le hlam hcG)
    (lam⁻¹ * μ) ((le_inv_mul_iff₀ hlam).2 (by linarith))
    u (lam⁻¹ • f) (by
      filter_upwards [heq, ae_coeFn_inv_smul lam f] with x hx h
      rw [h, ← hx, sum_inv_smul_mul_eq, Pi.smul_apply, real_inner_smul_left]
      ring)
  rw [norm_smul, Real.norm_of_nonneg hlam'] at h
  exact mul_add_sqrt_mul_add_mul_le_of_le hlam h

/-- **Krylov's whole-space `W^{2,p}` estimate with a zero-order shift, for coefficients of vanishing
mean oscillation, normalized by the ellipticity constant.** Let `1 < p < ∞` and `ratio ∈ ℝ`. There
is a constant `C`, depending only on `n`, `p` and `ratio`, with the following property. Let
`0 < λ ≤ Λ ≤ ratio · λ`, and let `a` be a coefficient matrix on `ℝ^{n+1}`, uniformly elliptic with
constants `λ, Λ` almost everywhere, whose operators `a(x)` have vanishing mean oscillation. Then
there is `λ₀ > 0` such that for every `μ ≥ λ₀`, every `u ∈ W^{2,p}(ℝ^{n+1})` with
`∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u = f ∈ Lᵖ` almost everywhere satisfies

`μ ‖u‖_{Lᵖ} + √(λ μ) ‖∇u‖_{Lᵖ} + λ ‖D²u‖_{Lᵖ} ≤ C ‖f‖_{Lᵖ}`.

The threshold `λ₀` depends on `a`. The estimate in terms of the VMO modulus is, in the
`TauCeti.PDE` namespace,
`exists_mul_norm_add_sqrt_mul_norm_add_mul_norm_le_of_sum_mul_inner_sub_mul_eq_of_vmoModulus_le`. -/
theorem exists_mul_norm_add_sqrt_mul_norm_add_mul_norm_le_of_sum_mul_inner_sub_mul_eq_of_memVMO
    (hp : 1 < p) (hp_top : p ≠ ⊤) (ratio : ℝ) :
    ∃ C : ℝ≥0, ∀ {lam Lam : ℝ}
      {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ},
      MemVMO (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
      (∀ᵐ x, UniformlyEllipticOn {x} a lam Lam) → Lam ≤ ratio * lam →
      ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ μ : ℝ, lam₀ ≤ μ →
      ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2)
        (f : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))))),
        (∀ᵐ x, ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
          EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 u x = f x) →
        μ * ‖Wkp.value 2 u‖ + √(lam * μ) * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ +
          lam * ‖Wkp.iteratedGradient 1 u‖ ≤ C * ‖f‖ := by
  obtain ⟨C, K, δ, hK, hδ, H⟩ :=
    exists_mul_norm_add_sqrt_mul_norm_add_mul_norm_le_of_sum_mul_inner_sub_mul_eq_of_vmoModulus_le
      (n := n) hp hp_top ratio
  refine ⟨C, fun {lam Lam a} hvmo hell hratio => ?_⟩
  have hlam : 0 < lam := (pos_and_le_of_ae_uniformlyEllipticOn hell).1
  obtain ⟨r₀, hr₀, hη⟩ := hvmo.exists_vmoModulus_mul_le
    (ENNReal.ofReal_pos.2 (mul_pos hlam hδ)) (by norm_num : (0 : ℝ) < 16)
  exact ⟨K * lam * (r₀ ^ 2)⁻¹, by positivity,
    H hvmo.memBMO.locallyIntegrable hell hratio hr₀ hη⟩

/-- **Krylov's shifted whole-space equation is uniquely solvable in `W^{2,p}`, above a threshold
explicit in the VMO modulus and normalized by the ellipticity constant.** Let `1 < p < ∞` and
`ratio ∈ ℝ`. There are constants `K > 0` and `δ > 0`, depending only on `n`, `p` and `ratio`, with
the following property. Let `0 < λ ≤ Λ ≤ ratio · λ`, let `a` be a coefficient matrix on `ℝ^{n+1}`,
neither symmetric nor continuous in general, whose operators `a(x)` are locally integrable and
uniformly elliptic with constants `λ, Λ` almost everywhere, and let `r₀ > 0` be a radius with
`η_a(16 r₀) ≤ λ δ`. Then for every `μ ≥ K λ r₀⁻²` and every `f ∈ Lᵖ(ℝ^{n+1})` there is exactly one
`u ∈ W^{2,p}(ℝ^{n+1})` with

`∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u = f` almost everywhere.

In the `TauCeti.PDE` namespace this is
`exists_forall_existsUnique_sum_mul_inner_sub_mul_eq_of_vmoModulus_le` with constants uniform in
`λ`. Its threshold has the form of that of the normalized a priori estimate
`exists_mul_norm_add_sqrt_mul_norm_add_mul_norm_le_of_sum_mul_inner_sub_mul_eq_of_vmoModulus_le`,
so for `μ ≥ K λ r₀⁻²` with the larger `K`, and `η_a(16 r₀) ≤ λ δ` with the smaller `δ`,
`u ↦ ∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u` is a bijection from `W^{2,p}(ℝ^{n+1})` onto `Lᵖ(ℝ^{n+1})` whose inverse
obeys `μ ‖u‖ + √(λ μ) ‖∇u‖ + λ ‖D²u‖ ≤ C ‖f‖`, with all constants depending only on `n`, `p` and
`ratio`. -/
theorem exists_forall_existsUnique_sum_mul_inner_sub_mul_eq_of_vmoModulus_le_of_le_mul
    (hp : 1 < p) (hp_top : p ≠ ⊤) (ratio : ℝ) :
    ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧
      ∀ {lam Lam : ℝ}
        {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {r₀ : ℝ},
        LocallyIntegrable (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
        (∀ᵐ x, UniformlyEllipticOn {x} a lam Lam) →
        Lam ≤ ratio * lam → 0 < r₀ →
        vmoModulus (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume (16 * r₀) ≤
          ENNReal.ofReal (lam * δ) →
      ∀ μ : ℝ, K * lam * (r₀ ^ 2)⁻¹ ≤ μ →
      ∀ f : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
        (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1))))),
        ∃! u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2,
          ∀ᵐ x, ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 u x = f x := by
  obtain ⟨K, δ, hK, hδ, H⟩ :=
    exists_forall_existsUnique_sum_mul_inner_sub_mul_eq_of_vmoModulus_le (n := n) hp hp_top 1
      ratio
  refine ⟨K, δ, hK, hδ, fun {lam Lam a r₀} hloc hell hratio hr₀ hη μ hμ f => ?_⟩
  have hlam : 0 < lam := (pos_and_le_of_ae_uniformlyEllipticOn hell).1
  refine (existsUnique_congr fun u => ?_).1 (H (a := lam⁻¹ • a)
    (locallyIntegrable_toEuclideanCLM_smul hloc lam⁻¹)
    (hell.mono fun _ h => h.inv_smul_of_le_mul hratio) hr₀
    (vmoModulus_toEuclideanCLM_inv_smul_le hlam hη) (lam⁻¹ * μ)
    ((le_inv_mul_iff₀ hlam).2 (by linarith)) (lam⁻¹ • f))
  -- The rescaled equation is the original one divided by `λ`.
  refine Filter.eventually_congr ((ae_coeFn_inv_smul lam f).mono fun x hx => ?_)
  rw [hx, sum_inv_smul_mul_sub_mul_eq, mul_right_inj' (inv_ne_zero hlam.ne')]

/-- **Solutions of Krylov's shifted equation agree across exponents, above a threshold explicit in
the VMO modulus and normalized by the ellipticity constant.** Let `1 < p, r < ∞` and `ratio ∈ ℝ`.
There are constants `K > 0` and `δ > 0`, depending only on `n`, `p`, `r` and `ratio`, with the
following property. Let `0 < λ ≤ Λ ≤ ratio · λ`, let `a` be a coefficient matrix on `ℝ^{n+1}` whose
operators `a(x)` are locally integrable and uniformly elliptic with constants `λ, Λ` almost
everywhere, and let `r₀ > 0` be a radius with `η_a(16 r₀) ≤ λ δ`. Then for `μ ≥ K λ r₀⁻²`, if
`u ∈ W^{2,p}(ℝ^{n+1})` and `w ∈ W^{2,r}(ℝ^{n+1})` satisfy

`∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u = ∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼw - μ w` almost everywhere,

then `u = w` almost everywhere. In the `TauCeti.PDE` namespace this is
`exists_forall_value_ae_eq_of_sum_mul_inner_sub_mul_ae_eq_of_vmoModulus_le` with constants uniform
in `λ`. -/
theorem exists_forall_value_ae_eq_of_sum_mul_inner_sub_mul_ae_eq_of_vmoModulus_le_of_le_mul
    (hp : 1 < p) (hp_top : p ≠ ⊤) {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : 1 < r) (hr_top : r ≠ ⊤)
    (ratio : ℝ) :
    ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧
      ∀ {lam Lam : ℝ}
        {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {r₀ : ℝ},
        LocallyIntegrable (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
        (∀ᵐ x, UniformlyEllipticOn {x} a lam Lam) →
        Lam ≤ ratio * lam → 0 < r₀ →
        vmoModulus (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume (16 * r₀) ≤
          ENNReal.ofReal (lam * δ) →
      ∀ μ : ℝ, K * lam * (r₀ ^ 2)⁻¹ ≤ μ →
      ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2)
        (w : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ r 2),
        (∀ᵐ x, ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 u x =
          ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 w x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 w x) →
        (Wkp.value 2 u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =ᵐ[volume] Wkp.value 2 w := by
  obtain ⟨K, δ, hK, hδ, H⟩ :=
    exists_forall_value_ae_eq_of_sum_mul_inner_sub_mul_ae_eq_of_vmoModulus_le (n := n) hp hp_top hr
      hr_top 1 ratio
  refine ⟨K, δ, hK, hδ, fun {lam Lam a r₀} hloc hell hratio hr₀ hη μ hμ u w h => ?_⟩
  have hlam : 0 < lam := (pos_and_le_of_ae_uniformlyEllipticOn hell).1
  exact H (a := lam⁻¹ • a) (locallyIntegrable_toEuclideanCLM_smul hloc lam⁻¹)
    (hell.mono fun _ h => h.inv_smul_of_le_mul hratio) hr₀
    (vmoModulus_toEuclideanCLM_inv_smul_le hlam hη)
    (lam⁻¹ * μ) ((le_inv_mul_iff₀ hlam).2 (by linarith)) u w (h.mono fun x hx => by
      rw [sum_inv_smul_mul_sub_mul_eq, sum_inv_smul_mul_sub_mul_eq, hx])

/-- **`W^{2,r}` regularity for Krylov's shifted equation, above a threshold explicit in the VMO
modulus and normalized by the ellipticity constant.** Let `1 < p, r < ∞` and `ratio ∈ ℝ`. There are
constants `K > 0` and `δ > 0`, depending only on `n`, `p`, `r` and `ratio`, with the following
property. Let `0 < λ ≤ Λ ≤ ratio · λ`, let `a` be a coefficient matrix on `ℝ^{n+1}` whose operators
`a(x)` are locally integrable and uniformly elliptic with constants `λ, Λ` almost everywhere, and
let `r₀ > 0` be a radius with `η_a(16 r₀) ≤ λ δ`. Then for `μ ≥ K λ r₀⁻²`, if `u ∈ W^{2,p}(ℝ^{n+1})`
satisfies `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u = f` almost everywhere with `f ∈ L^r(ℝ^{n+1})`, then
`u ∈ W^{2,r}(ℝ^{n+1})`: some `w ∈ W^{2,r}(ℝ^{n+1})` equals `u` almost everywhere. In the
`TauCeti.PDE` namespace this is
`exists_forall_exists_value_ae_eq_of_sum_mul_inner_sub_mul_eq_of_vmoModulus_le` with constants
uniform in `λ`. -/
theorem exists_forall_exists_value_ae_eq_of_sum_mul_inner_sub_mul_eq_of_vmoModulus_le_of_le_mul
    (hp : 1 < p) (hp_top : p ≠ ⊤) {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : 1 < r) (hr_top : r ≠ ⊤)
    (ratio : ℝ) :
    ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧
      ∀ {lam Lam : ℝ}
        {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {r₀ : ℝ},
        LocallyIntegrable (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
        (∀ᵐ x, UniformlyEllipticOn {x} a lam Lam) →
        Lam ≤ ratio * lam → 0 < r₀ →
        vmoModulus (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume (16 * r₀) ≤
          ENNReal.ofReal (lam * δ) →
      ∀ μ : ℝ, K * lam * (r₀ ^ 2)⁻¹ ≤ μ →
      ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2)
        (f : Lp ℝ r ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))))),
        (∀ᵐ x, ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
          EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 u x = f x) →
        ∃ w : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ r 2,
          (Wkp.value 2 w : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =ᵐ[volume] Wkp.value 2 u := by
  obtain ⟨K, δ, hK, hδ, H⟩ :=
    exists_forall_exists_value_ae_eq_of_sum_mul_inner_sub_mul_eq_of_vmoModulus_le (n := n) hp
      hp_top hr hr_top 1 ratio
  refine ⟨K, δ, hK, hδ, fun {lam Lam a r₀} hloc hell hratio hr₀ hη μ hμ u f hu => ?_⟩
  have hlam : 0 < lam := (pos_and_le_of_ae_uniformlyEllipticOn hell).1
  refine H (a := lam⁻¹ • a) (locallyIntegrable_toEuclideanCLM_smul hloc lam⁻¹)
    (hell.mono fun _ h => h.inv_smul_of_le_mul hratio) hr₀
    (vmoModulus_toEuclideanCLM_inv_smul_le hlam hη)
    (lam⁻¹ * μ) ((le_inv_mul_iff₀ hlam).2 (by linarith)) u (lam⁻¹ • f) ?_
  filter_upwards [hu, ae_coeFn_inv_smul lam f] with x hx h
  rw [h, sum_inv_smul_mul_sub_mul_eq, hx]

/-- **Integrability gain for coefficients of small mean oscillation, normalized by the ellipticity
constant** (the counterpart of Gilbarg–Trudinger, Lemma 9.16, on the whole space). Let
`1 < p, r < ∞` and `ratio ∈ ℝ`. There is `δ > 0`, depending only on `n`, `p`, `r` and `ratio`, with
the following property. Let `0 < λ ≤ Λ ≤ ratio · λ`, and let `a` be a coefficient matrix on
`ℝ^{n+1}`, neither symmetric nor continuous in general, whose operators `a(x)` are locally
integrable and uniformly elliptic with constants `λ, Λ` almost everywhere, and whose VMO modulus
satisfies `η_a(16 r₀) ≤ λ δ` at some radius `r₀ > 0`. Let `u ∈ W^{2,p}(ℝ^{n+1})` solve

`∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu = f` almost everywhere, where `u, f ∈ Lʳ(ℝ^{n+1})`.

Then `u ∈ W^{2,r}(ℝ^{n+1})`: its value is the value of an element `v` of `W^{2,r}(ℝ^{n+1})`, and
the weak Hessians of `u` and `v` agree almost everywhere. This is
`TauCeti.PDE.exists_wkp_value_ae_eq_of_sum_mul_inner_eq_of_vmoModulus_le` with a smallness
threshold uniform in `λ`. -/
theorem exists_wkp_value_ae_eq_of_sum_mul_inner_eq_of_vmoModulus_le_of_le_mul (hp : 1 < p)
    (hp_top : p ≠ ⊤) {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : 1 < r) (hr_top : r ≠ ⊤) (ratio : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {lam Lam : ℝ}
        {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {r₀ : ℝ},
        LocallyIntegrable (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
        (∀ᵐ x, UniformlyEllipticOn {x} a lam Lam) →
        Lam ≤ ratio * lam → 0 < r₀ →
        vmoModulus (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume (16 * r₀) ≤
          ENNReal.ofReal (lam * δ) →
      ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2)
        {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}, MemLp f r volume →
        MemLp (Wkp.value 2 u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) r volume →
        (∀ᵐ x, ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
          EuclideanSpace.single j 1⟫_ℝ = f x) →
        ∃ v : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ r 2,
          (Wkp.value 2 v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =ᵐ[volume] Wkp.value 2 u ∧
          (Wkp.iteratedGradient 1 v : EuclideanSpace ℝ (Fin (n + 1)) →
            EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) =ᵐ[volume]
            Wkp.iteratedGradient 1 u := by
  obtain ⟨δ, hδ, H⟩ :=
    exists_wkp_value_ae_eq_of_sum_mul_inner_eq_of_vmoModulus_le (n := n) hp hp_top hr hr_top 1
      ratio
  refine ⟨δ, hδ, fun {lam Lam a r₀} hloc hell hratio hr₀ hη u f hf hur heq => ?_⟩
  have hlam : 0 < lam := (pos_and_le_of_ae_uniformlyEllipticOn hell).1
  exact H (a := lam⁻¹ • a) (locallyIntegrable_toEuclideanCLM_smul hloc lam⁻¹)
    (hell.mono fun _ h => h.inv_smul_of_le_mul hratio) hr₀
    (vmoModulus_toEuclideanCLM_inv_smul_le hlam hη) u
    (f := fun x => lam⁻¹ * f x) (hf.const_mul lam⁻¹) hur
    (heq.mono fun x hx => by rw [sum_inv_smul_mul_eq, hx])

end WholeSpace

section HalfSpace

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-- **The `W^{2,p}` estimate near a flat boundary portion for coefficients of vanishing mean
oscillation, normalized by the ellipticity constant.** Let `1 < p < ∞` and `ratio ∈ ℝ`. There are
constants `C` and `δ > 0`, depending only on `n`, `p` and `ratio`, with the following property. Let
`0 < λ ≤ Λ ≤ ratio · λ`, and let `a` be a coefficient matrix on `ℝ^{n+1}`, neither symmetric nor
continuous in general, whose operators `a(x)` are locally integrable and of VMO modulus
`η_a(16 R) ≤ λ δ`. Let `H = {x | c₀ < ⟪x, ν⟫}` with `ν ≠ 0`, let `Ω` be open with
`Ω ∩ B_R = H ∩ B_R`, where `B_R = B(x₀, R)`, and let `a` be uniformly elliptic with the constants
`λ, Λ` at almost every point of `Ω ∩ B_R`. Then every `u ∈ W^{2,p}(Ω)` vanishing on this flat
boundary portion, in the sense that `ψ u ∈ W^{1,p}_0(Ω)` for every smooth `ψ` with compact support
in `B_R`, with `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu = f` almost everywhere on `Ω ∩ B_R` satisfies

`‖D²u‖_{Lᵖ(Ω ∩ B_{R/2})} ≤
  C (‖f‖_{Lᵖ(Ω ∩ B_R)} / λ + R⁻¹ ‖∇u‖_{Lᵖ(Ω ∩ B_R)} + R⁻² ‖u‖_{Lᵖ(Ω ∩ B_R)})`.

This is `TauCeti.PDE.exists_lpNorm_iteratedGradient_inter_ball_le_of_vmoModulus_le` with constants
uniform in `λ`. -/
theorem exists_lpNorm_iteratedGradient_inter_ball_le_of_vmoModulus_le_of_le_mul (hp : 1 < p)
    (hp_top : p ≠ ⊤) (ratio : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {lam Lam : ℝ} {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {x₀ : E} {R : ℝ},
        LocallyIntegrable (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
        Lam ≤ ratio * lam →
        vmoModulus (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume (16 * R) ≤
          ENNReal.ofReal (lam * δ) →
      ∀ {H : Opens E} {ν : E} {c₀ : ℝ}, ν ≠ 0 → (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) →
      ∀ {Omega : Opens E}, (Omega : Set E) ∩ ball x₀ R = (H : Set E) ∩ ball x₀ R →
        (∀ᵐ x ∂volume.restrict ((Omega : Set E) ∩ ball x₀ R), UniformlyEllipticOn {x} a lam Lam) →
      ∀ (u : Wkp volume Omega p 2),
        (∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ ball x₀ R →
          ∃ v : W1p0 volume Omega p, W1p.value (v : W1p volume Omega p)
            =ᵐ[volume.restrict (Omega : Set E)] fun x => ψ x * Wkp.value 2 u x) →
      ∀ (f : E → ℝ),
        (∀ᵐ x ∂volume.restrict ((Omega : Set E) ∩ ball x₀ R),
          ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ = f x) →
        lpNorm (Wkp.iteratedGradient 1 u) p
            (volume.restrict ((Omega : Set E) ∩ ball x₀ (R / 2))) ≤
          C * (lpNorm f p (volume.restrict ((Omega : Set E) ∩ ball x₀ R)) / lam +
            R⁻¹ * lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)) p
              (volume.restrict ((Omega : Set E) ∩ ball x₀ R)) +
            (R ^ 2)⁻¹ * lpNorm (Wkp.value 2 u) p
              (volume.restrict ((Omega : Set E) ∩ ball x₀ R))) := by
  obtain ⟨C, δ, hδ, hC⟩ :=
    exists_lpNorm_iteratedGradient_inter_ball_le_of_vmoModulus_le (n := n) hp hp_top 1 ratio
  refine ⟨C, δ, hδ, fun {lam Lam a x₀ R} hloc hratio hη {H ν c₀} hν hH {Omega} hΩH hell u hu0 f
    heq => ?_⟩
  rcases le_or_gt R 0 with hR | hR
  · simp [ball_eq_empty.2 hR, ball_eq_empty.2 (by linarith : R / 2 ≤ 0)]
  -- If `Ω ∩ B_R` is null, then both sides vanish; otherwise `0 < λ`.
  by_cases hS : volume ((Omega : Set E) ∩ ball x₀ R) = 0
  · simp [Measure.restrict_eq_zero.2 hS, Measure.restrict_eq_zero.2 (measure_mono_null
      (inter_subset_inter_right (Omega : Set E) (ball_subset_ball (half_le_self hR.le))) hS)]
  obtain ⟨hlam, -⟩ := pos_and_le_of_ae_restrict_uniformlyEllipticOn hS hell
  have h := hC (a := lam⁻¹ • a) (locallyIntegrable_toEuclideanCLM_smul hloc lam⁻¹)
    (vmoModulus_toEuclideanCLM_inv_smul_le hlam hη) hν hH hΩH
    (hell.mono fun _ h => h.inv_smul_of_le_mul hratio) u hu0 (lam⁻¹ • f) (heq.mono fun x hx => by
      rw [sum_inv_smul_mul_eq, hx, Pi.smul_apply, smul_eq_mul])
  rwa [lpNorm_const_smul_of_nonneg (inv_nonneg.2 hlam.le), inv_mul_eq_div] at h

/-- **The `W^{2,p}` estimate near a flat boundary portion for coefficients of vanishing mean
oscillation, below a radius `r₀`, normalized by the ellipticity constant.** Let `1 < p < ∞` and
`ratio ∈ ℝ`. There is a constant `C`, depending only on `n`, `p` and `ratio`, with the following
property. Let `0 < λ` and `Λ ≤ ratio · λ`, and let `a` be a coefficient matrix on `ℝ^{n+1}` whose
operators `a(x)` have vanishing mean oscillation. Then there is a radius `r₀ > 0` such that for
every ball `B_R = B(x₀, R)` with `R ≤ r₀` and every open `Ω` with `Ω ∩ B_R = H ∩ B_R` for a
half-space `H = {x | c₀ < ⟪x, ν⟫}`, if `a` is uniformly elliptic with the constants `λ, Λ` at almost
every point of `Ω ∩ B_R`, then every `u ∈ W^{2,p}(Ω)` vanishing on the flat boundary portion, in the
sense that `ψ u ∈ W^{1,p}_0(Ω)` for every smooth `ψ` with compact support in `B_R`, with
`∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu = f` almost everywhere on `Ω ∩ B_R` satisfies

`‖D²u‖_{Lᵖ(Ω ∩ B_{R/2})} ≤
  C (‖f‖_{Lᵖ(Ω ∩ B_R)} / λ + R⁻¹ ‖∇u‖_{Lᵖ(Ω ∩ B_R)} + R⁻² ‖u‖_{Lᵖ(Ω ∩ B_R)})`.

This is `TauCeti.PDE.exists_lpNorm_iteratedGradient_inter_ball_le_of_memVMO` with a constant
uniform in `λ`; the radius `r₀` depends on `a`. -/
theorem exists_lpNorm_iteratedGradient_inter_ball_le_of_memVMO_of_le_mul (hp : 1 < p)
    (hp_top : p ≠ ⊤) (ratio : ℝ) :
    ∃ C : ℝ≥0, ∀ {lam Lam : ℝ} {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ},
      MemVMO (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
      0 < lam → Lam ≤ ratio * lam →
      ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ {x₀ : E} {R : ℝ}, R ≤ r₀ →
      ∀ {H : Opens E} {ν : E} {c₀ : ℝ}, ν ≠ 0 → (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) →
      ∀ {Omega : Opens E}, (Omega : Set E) ∩ ball x₀ R = (H : Set E) ∩ ball x₀ R →
        (∀ᵐ x ∂volume.restrict ((Omega : Set E) ∩ ball x₀ R), UniformlyEllipticOn {x} a lam Lam) →
      ∀ (u : Wkp volume Omega p 2),
        (∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ ball x₀ R →
          ∃ v : W1p0 volume Omega p, W1p.value (v : W1p volume Omega p)
            =ᵐ[volume.restrict (Omega : Set E)] fun x => ψ x * Wkp.value 2 u x) →
      ∀ (f : E → ℝ),
        (∀ᵐ x ∂volume.restrict ((Omega : Set E) ∩ ball x₀ R),
          ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ = f x) →
        lpNorm (Wkp.iteratedGradient 1 u) p
            (volume.restrict ((Omega : Set E) ∩ ball x₀ (R / 2))) ≤
          C * (lpNorm f p (volume.restrict ((Omega : Set E) ∩ ball x₀ R)) / lam +
            R⁻¹ * lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)) p
              (volume.restrict ((Omega : Set E) ∩ ball x₀ R)) +
            (R ^ 2)⁻¹ * lpNorm (Wkp.value 2 u) p
              (volume.restrict ((Omega : Set E) ∩ ball x₀ R))) := by
  obtain ⟨C, hC⟩ :=
    exists_lpNorm_iteratedGradient_inter_ball_le_of_memVMO (n := n) hp hp_top 1 ratio
  refine ⟨C, fun {lam Lam a} hvmo hlam hratio => ?_⟩
  obtain ⟨r₀, hr₀, hr⟩ := hC (a := lam⁻¹ • a)
    (by rw [toEuclideanCLM_smul_apply]; exact hvmo.const_smul _)
  refine ⟨r₀, hr₀, fun {x₀ R} hRr {H ν c₀} hν hH {Omega} hΩH hell u hu0 f heq => ?_⟩
  have h := hr hRr hν hH hΩH (hell.mono fun _ h => h.inv_smul_of_le_mul hratio) u hu0 (lam⁻¹ • f)
    (heq.mono fun x hx => by rw [sum_inv_smul_mul_eq, hx, Pi.smul_apply, smul_eq_mul])
  rwa [lpNorm_const_smul_of_nonneg (inv_nonneg.2 hlam.le), inv_mul_eq_div] at h

/-- **The Calderón–Zygmund estimate on a half-space, explicit in the VMO modulus and normalized by
the ellipticity constant.** Let `1 < p < ∞` and `ratio ∈ ℝ`. There are constants `C` and `δ > 0`,
depending only on `n`, `p` and `ratio`, with the following property. Let `0 < λ ≤ Λ ≤ ratio · λ`,
let `a` be a coefficient matrix on `ℝ^{n+1}`, neither symmetric nor continuous in general, whose
operators `a(x)` are locally integrable, and let `r₀ > 0` be a radius with `η_a(16 r₀) ≤ λ δ`. Then
for every half-space `H = {x | c₀ < ⟪x, ν⟫}` with `ν ≠ 0` at almost every point of which `a` is
uniformly elliptic with the constants `λ, Λ`, every `u ∈ W^{2,p}(H)` vanishing on the boundary
hyperplane, in the sense that its first-order part lies in `W^{1,p}_0(H)`, with
`∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu = f ∈ Lᵖ(H)` almost everywhere on `H` satisfies

`‖D²u‖_{Lᵖ(H)} ≤ C (‖f‖_{Lᵖ(H)} / λ + r₀⁻² ‖u‖_{Lᵖ(H)})`.

This is `TauCeti.PDE.exists_norm_iteratedGradient_le_of_vmoModulus_le_of_inner_lt` with constants
uniform in `λ`, and the half-space counterpart of
`TauCeti.PDE.exists_norm_iteratedGradient_le_of_sum_mul_inner_eq_of_vmoModulus_le_of_le_mul`. -/
theorem exists_norm_iteratedGradient_le_of_vmoModulus_le_of_inner_lt_of_le_mul (hp : 1 < p)
    (hp_top : p ≠ ⊤) (ratio : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {lam Lam : ℝ} {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {r₀ : ℝ},
        LocallyIntegrable (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
        Lam ≤ ratio * lam → 0 < r₀ →
        vmoModulus (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume (16 * r₀) ≤
          ENNReal.ofReal (lam * δ) →
      ∀ {H : Opens E} {ν : E} {c₀ : ℝ}, ν ≠ 0 → (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) →
      (∀ᵐ x ∂volume.restrict (H : Set E), UniformlyEllipticOn {x} a lam Lam) →
      ∀ u : Wkp volume H p 2, Wkp.firstOrder 1 u ∈ w1p0Submodule volume H p →
      ∀ f : Lp ℝ p (volume.restrict (H : Set E)),
        (∀ᵐ x ∂volume.restrict (H : Set E),
          ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ = f x) →
        ‖Wkp.iteratedGradient 1 u‖ ≤ C * (‖f‖ / lam + (r₀ ^ 2)⁻¹ * ‖Wkp.value 2 u‖) := by
  obtain ⟨C, δ, hδ, hC⟩ :=
    exists_norm_iteratedGradient_le_of_vmoModulus_le_of_inner_lt (n := n) hp hp_top 1 ratio
  refine ⟨C, δ, hδ, fun {lam Lam a r₀} hloc hratio hr₀ hη {H ν c₀} hν hH hell u hu f heq => ?_⟩
  -- The half-space is not null, so `0 < λ`.
  have hlam := (pos_and_le_of_ae_restrict_uniformlyEllipticOn
    (measure_ne_zero_of_halfSpace volume hν hH) hell).1
  have h := hC (a := lam⁻¹ • a) (locallyIntegrable_toEuclideanCLM_smul hloc lam⁻¹)
    hr₀ (vmoModulus_toEuclideanCLM_inv_smul_le hlam hη) hν hH
    (hell.mono fun _ h => h.inv_smul_of_le_mul hratio) u hu (lam⁻¹ • f) (by
      filter_upwards [heq, Lp.coeFn_smul lam⁻¹ f] with x hx h
      rw [h, sum_inv_smul_mul_eq, Pi.smul_apply, smul_eq_mul, ← hx])
  rwa [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hlam.le), inv_mul_eq_div] at h

/-- **The Calderón–Zygmund estimate on a half-space for coefficients of vanishing mean oscillation,
normalized by the ellipticity constant.** Let `1 < p < ∞` and `ratio ∈ ℝ`. There is a constant `C`,
depending only on `n`, `p` and `ratio`, with the following property. Let `0 < λ` and
`Λ ≤ ratio · λ`, and let `a` be a coefficient matrix on `ℝ^{n+1}` whose operators `a(x)` have
vanishing mean oscillation. Then there is a radius `r₀ > 0` such that for every half-space
`H = {x | c₀ < ⟪x, ν⟫}` with `ν ≠ 0` at almost every point of which `a` is uniformly elliptic with
the constants `λ, Λ`, every `u ∈ W^{2,p}(H)` vanishing on the boundary hyperplane, in the sense that
its first-order part lies in `W^{1,p}_0(H)`, with `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu = f ∈ Lᵖ(H)` almost everywhere on
`H` satisfies

`‖D²u‖_{Lᵖ(H)} ≤ C (‖f‖_{Lᵖ(H)} / λ + r₀⁻² ‖u‖_{Lᵖ(H)})`.

The radius `r₀` depends on `a` and not on `H`; any radius with `η_a(16 r₀) ≤ λ δ` works in
`TauCeti.PDE.exists_norm_iteratedGradient_le_of_vmoModulus_le_of_inner_lt_of_le_mul`. -/
theorem exists_norm_iteratedGradient_le_of_memVMO_of_inner_lt_of_le_mul (hp : 1 < p)
    (hp_top : p ≠ ⊤) (ratio : ℝ) :
    ∃ C : ℝ≥0, ∀ {lam Lam : ℝ} {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ},
      MemVMO (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
      0 < lam → Lam ≤ ratio * lam →
      ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ {H : Opens E} {ν : E} {c₀ : ℝ}, ν ≠ 0 →
      (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) →
      (∀ᵐ x ∂volume.restrict (H : Set E), UniformlyEllipticOn {x} a lam Lam) →
      ∀ u : Wkp volume H p 2, Wkp.firstOrder 1 u ∈ w1p0Submodule volume H p →
      ∀ f : Lp ℝ p (volume.restrict (H : Set E)),
        (∀ᵐ x ∂volume.restrict (H : Set E),
          ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ = f x) →
        ‖Wkp.iteratedGradient 1 u‖ ≤ C * (‖f‖ / lam + (r₀ ^ 2)⁻¹ * ‖Wkp.value 2 u‖) := by
  obtain ⟨C, δ, hδ, hC⟩ :=
    exists_norm_iteratedGradient_le_of_vmoModulus_le_of_inner_lt_of_le_mul (n := n) hp hp_top
      ratio
  refine ⟨C, fun {lam Lam a} hvmo hlam hratio => ?_⟩
  obtain ⟨r₀, hr₀, hη⟩ := hvmo.exists_vmoModulus_mul_le
    (ENNReal.ofReal_pos.2 (mul_pos hlam hδ)) (by norm_num : (0 : ℝ) < 16)
  exact ⟨r₀, hr₀, hC hvmo.memBMO.locallyIntegrable hratio hr₀ hη⟩

/-- **Krylov's `W^{2,p}` estimate on a half-space with a zero-order shift, explicit in the VMO
modulus and normalized by the ellipticity constant.** Let `1 < p < ∞` and `ratio ∈ ℝ`. There are
constants `C`, `K > 0` and `δ > 0`, depending only on `n`, `p` and `ratio`, with the following
property. Let `0 < λ ≤ Λ ≤ ratio · λ`, let `a` be a coefficient matrix on `ℝ^{n+1}`, neither
symmetric nor continuous in general, whose operators `a(x)` are locally integrable, and let `r₀ > 0`
be a radius with `η_a(16 r₀) ≤ λ δ`. Then for every `μ ≥ K λ r₀⁻²`, every half-space
`H = {x | c₀ < ⟪x, ν⟫}` with `ν ≠ 0` at almost every point of which `a` is uniformly elliptic with
the constants `λ, Λ`, and every `u ∈ W^{2,p}(H)` vanishing on the boundary hyperplane, in the sense
that its first-order part lies in `W^{1,p}_0(H)`, with `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u = f ∈ Lᵖ(H)` almost
everywhere on `H`,

`μ ‖u‖_{Lᵖ(H)} + √(λ μ) ‖∇u‖_{Lᵖ(H)} + λ ‖D²u‖_{Lᵖ(H)} ≤ C ‖f‖_{Lᵖ(H)}`.

In the `TauCeti.PDE` namespace this is
`exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_vmoModulus_le_of_inner_lt` with constants uniform
in `λ`, and the half-space counterpart of
`exists_mul_norm_add_sqrt_mul_norm_add_mul_norm_le_of_sum_mul_inner_sub_mul_eq_of_vmoModulus_le`. -/
theorem exists_mul_norm_add_sqrt_mul_norm_add_mul_norm_le_of_vmoModulus_le_of_inner_lt
    (hp : 1 < p) (hp_top : p ≠ ⊤) (ratio : ℝ) :
    ∃ C : ℝ≥0, ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧
      ∀ {lam Lam : ℝ} {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {r₀ : ℝ},
        LocallyIntegrable (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
        Lam ≤ ratio * lam → 0 < r₀ →
        vmoModulus (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume (16 * r₀) ≤
          ENNReal.ofReal (lam * δ) →
      ∀ μ : ℝ, K * lam * (r₀ ^ 2)⁻¹ ≤ μ →
      ∀ {H : Opens E} {ν : E} {c₀ : ℝ}, ν ≠ 0 → (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) →
      (∀ᵐ x ∂volume.restrict (H : Set E), UniformlyEllipticOn {x} a lam Lam) →
      ∀ u : Wkp volume H p 2, Wkp.firstOrder 1 u ∈ w1p0Submodule volume H p →
      ∀ f : Lp ℝ p (volume.restrict (H : Set E)),
        (∀ᵐ x ∂volume.restrict (H : Set E),
          ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 u x = f x) →
        μ * ‖Wkp.value 2 u‖ + √(lam * μ) * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ +
          lam * ‖Wkp.iteratedGradient 1 u‖ ≤ C * ‖f‖ := by
  obtain ⟨C, K, δ, hK, hδ, hC⟩ :=
    exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_vmoModulus_le_of_inner_lt (n := n) hp hp_top
      1 ratio
  refine ⟨C, K, δ, hK, hδ,
    fun {lam Lam a r₀} hloc hratio hr₀ hη μ hμ {H ν c₀} hν hH hell u hu f heq => ?_⟩
  have hlam := (pos_and_le_of_ae_restrict_uniformlyEllipticOn
    (measure_ne_zero_of_halfSpace volume hν hH) hell).1
  have h := hC (a := lam⁻¹ • a) (locallyIntegrable_toEuclideanCLM_smul hloc lam⁻¹)
    hr₀ (vmoModulus_toEuclideanCLM_inv_smul_le hlam hη)
    (lam⁻¹ * μ) ((le_inv_mul_iff₀ hlam).2 (by linarith)) hν hH
    (hell.mono fun _ h => h.inv_smul_of_le_mul hratio) u hu (lam⁻¹ • f) (by
      filter_upwards [heq, Lp.coeFn_smul lam⁻¹ f] with x hx h
      rw [h, sum_inv_smul_mul_eq, Pi.smul_apply, smul_eq_mul, ← hx]
      ring)
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hlam.le)] at h
  exact mul_add_sqrt_mul_add_mul_le_of_le hlam h

/-- **Krylov's `W^{2,p}` estimate on a half-space with a zero-order shift, for coefficients of
vanishing mean oscillation, normalized by the ellipticity constant.** Let `1 < p < ∞` and
`ratio ∈ ℝ`. There is a constant `C`, depending only on `n`, `p` and `ratio`, with the following
property. Let `0 < λ` and `Λ ≤ ratio · λ`, and let `a` be a coefficient matrix on `ℝ^{n+1}` whose
operators `a(x)` have vanishing mean oscillation. Then there is `λ₀ > 0` such that for every
`μ ≥ λ₀`, every half-space `H = {x | c₀ < ⟪x, ν⟫}` with `ν ≠ 0` at almost every point of which `a`
is uniformly elliptic with the constants `λ, Λ`, and every `u ∈ W^{2,p}(H)` vanishing on the
boundary hyperplane, in the sense that its first-order part lies in `W^{1,p}_0(H)`, with
`∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u = f ∈ Lᵖ(H)` almost everywhere on `H`,

`μ ‖u‖_{Lᵖ(H)} + √(λ μ) ‖∇u‖_{Lᵖ(H)} + λ ‖D²u‖_{Lᵖ(H)} ≤ C ‖f‖_{Lᵖ(H)}`.

The threshold `λ₀` depends on `a` and not on `H`. The estimate in terms of the VMO modulus is
`TauCeti.PDE.exists_mul_norm_add_sqrt_mul_norm_add_mul_norm_le_of_vmoModulus_le_of_inner_lt`. -/
theorem exists_mul_norm_add_sqrt_mul_norm_add_mul_norm_le_of_memVMO_of_inner_lt (hp : 1 < p)
    (hp_top : p ≠ ⊤) (ratio : ℝ) :
    ∃ C : ℝ≥0, ∀ {lam Lam : ℝ} {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ},
      MemVMO (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
      0 < lam → Lam ≤ ratio * lam →
      ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ μ : ℝ, lam₀ ≤ μ →
      ∀ {H : Opens E} {ν : E} {c₀ : ℝ}, ν ≠ 0 → (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) →
      (∀ᵐ x ∂volume.restrict (H : Set E), UniformlyEllipticOn {x} a lam Lam) →
      ∀ u : Wkp volume H p 2, Wkp.firstOrder 1 u ∈ w1p0Submodule volume H p →
      ∀ f : Lp ℝ p (volume.restrict (H : Set E)),
        (∀ᵐ x ∂volume.restrict (H : Set E),
          ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 u x = f x) →
        μ * ‖Wkp.value 2 u‖ + √(lam * μ) * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ +
          lam * ‖Wkp.iteratedGradient 1 u‖ ≤ C * ‖f‖ := by
  obtain ⟨C, K, δ, hK, hδ, hC⟩ :=
    exists_mul_norm_add_sqrt_mul_norm_add_mul_norm_le_of_vmoModulus_le_of_inner_lt (n := n) hp
      hp_top ratio
  refine ⟨C, fun {lam Lam a} hvmo hlam hratio => ?_⟩
  obtain ⟨r₀, hr₀, hη⟩ := hvmo.exists_vmoModulus_mul_le
    (ENNReal.ofReal_pos.2 (mul_pos hlam hδ)) (by norm_num : (0 : ℝ) < 16)
  exact ⟨K * lam * (r₀ ^ 2)⁻¹, by positivity,
    hC hvmo.memBMO.locallyIntegrable hratio hr₀ hη⟩

/-- **Krylov's shifted equation on a half-space is uniquely solvable in `W^{2,p}`, above a threshold
explicit in the VMO modulus and normalized by the ellipticity constant.** Let `1 < p < ∞` and
`ratio ∈ ℝ`. There are constants `K > 0` and `δ > 0`, depending only on `n`, `p` and `ratio`, with
the following property. Let `0 < λ ≤ Λ ≤ ratio · λ`, let `a` be a coefficient matrix on `ℝ^{n+1}`,
neither symmetric nor continuous in general, whose operators `a(x)` are locally integrable, and let
`r₀ > 0` be a radius with `η_a(16 r₀) ≤ λ δ`. Then for every `μ ≥ K λ r₀⁻²`, every half-space
`H = {x | c₀ < ⟪x, ν⟫}` with `ν ≠ 0` at almost every point of which `a` is uniformly elliptic with
the constants `λ, Λ`, and every `f ∈ Lᵖ(H)` there is exactly one `u ∈ W^{2,p}(H)` whose first-order
part lies in `W^{1,p}_0(H)` and with

`∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u = f` almost everywhere on `H`.

In the `TauCeti.PDE` namespace this is
`exists_forall_existsUnique_sum_mul_inner_sub_mul_eq_of_vmoModulus_le_of_inner_lt` with constants
uniform in `λ`. Together with the normalized a priori estimate
`exists_mul_norm_add_sqrt_mul_norm_add_mul_norm_le_of_vmoModulus_le_of_inner_lt`, whose threshold
has the same form, the shifted operator is an isomorphism from `W^{2,p}(H) ∩ W^{1,p}_0(H)` onto
`Lᵖ(H)` whose inverse obeys `μ ‖u‖ + √(λ μ) ‖∇u‖ + λ ‖D²u‖ ≤ C ‖f‖`, with all constants depending
only on `n`, `p` and `ratio`. -/
theorem exists_forall_existsUnique_sum_mul_inner_sub_mul_eq_of_vmoModulus_le_of_inner_lt_of_le_mul
    (hp : 1 < p) (hp_top : p ≠ ⊤) (ratio : ℝ) :
    ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧
      ∀ {lam Lam : ℝ} {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {r₀ : ℝ},
        LocallyIntegrable (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
        Lam ≤ ratio * lam → 0 < r₀ →
        vmoModulus (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume (16 * r₀) ≤
          ENNReal.ofReal (lam * δ) →
      ∀ μ : ℝ, K * lam * (r₀ ^ 2)⁻¹ ≤ μ →
      ∀ {H : Opens E} {ν : E} {c₀ : ℝ}, ν ≠ 0 → (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) →
      (∀ᵐ x ∂volume.restrict (H : Set E), UniformlyEllipticOn {x} a lam Lam) →
      ∀ f : Lp ℝ p ((volume : Measure E).restrict H),
        ∃! u : Wkp (volume : Measure E) H p 2,
          Wkp.firstOrder 1 u ∈ w1p0Submodule volume H p ∧
          ∀ᵐ x ∂volume.restrict (H : Set E),
            ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
              EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 u x = f x := by
  obtain ⟨K, δ, hK, hδ, hC⟩ :=
    exists_forall_existsUnique_sum_mul_inner_sub_mul_eq_of_vmoModulus_le_of_inner_lt (n := n) hp
      hp_top 1 ratio
  refine ⟨K, δ, hK, hδ, fun {lam Lam a r₀} hloc hratio hr₀ hη μ hμ {H ν c₀} hν hH hell f => ?_⟩
  have hlam := (pos_and_le_of_ae_restrict_uniformlyEllipticOn
    (measure_ne_zero_of_halfSpace volume hν hH) hell).1
  refine (existsUnique_congr fun u => and_congr_right' ?_).1 (hC (a := lam⁻¹ • a)
    (locallyIntegrable_toEuclideanCLM_smul hloc lam⁻¹) hr₀
    (vmoModulus_toEuclideanCLM_inv_smul_le hlam hη) (lam⁻¹ * μ)
    ((le_inv_mul_iff₀ hlam).2 (by linarith)) hν hH
    (hell.mono fun _ h => h.inv_smul_of_le_mul hratio) (lam⁻¹ • f))
  -- The rescaled equation is the original one divided by `λ`.
  refine Filter.eventually_congr ((Lp.coeFn_smul lam⁻¹ f).mono fun x hx => ?_)
  rw [hx, sum_inv_smul_mul_sub_mul_eq, Pi.smul_apply, smul_eq_mul,
    mul_right_inj' (inv_ne_zero hlam.ne')]

/-- **Solutions of Krylov's shifted equation on a half-space agree across exponents, above a
threshold explicit in the VMO modulus and normalized by the ellipticity constant.** Let
`1 < p, r < ∞` and `ratio ∈ ℝ`. There are constants `K > 0` and `δ > 0`, depending only on `n`, `p`,
`r` and `ratio`, with the following property. Let `0 < λ ≤ Λ ≤ ratio · λ`, let `a` be a coefficient
matrix on `ℝ^{n+1}` whose operators `a(x)` are locally integrable, and let `r₀ > 0` be a radius with
`η_a(16 r₀) ≤ λ δ`. Then for `μ ≥ K λ r₀⁻²` and every half-space `H = {x | c₀ < ⟪x, ν⟫}` with
`ν ≠ 0` at almost every point of which `a` is uniformly elliptic with the constants `λ, Λ`, if
`u ∈ W^{2,p}(H)` and `w ∈ W^{2,r}(H)`, both with first-order parts vanishing on the boundary (in
`W^{1,p}_0(H)`, respectively `W^{1,r}_0(H)`), satisfy

`∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u = ∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼw - μ w` almost everywhere on `H`,

then `u = w` almost everywhere on `H`. In the `TauCeti.PDE` namespace this is
`exists_forall_value_ae_eq_of_sum_mul_inner_sub_mul_ae_eq_of_vmoModulus_le_of_inner_lt` with
constants uniform in `λ`. -/
theorem
    exists_forall_value_ae_eq_of_sum_mul_inner_sub_mul_ae_eq_of_vmoModulus_le_of_inner_lt_of_le_mul
    (hp : 1 < p) (hp_top : p ≠ ⊤) {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : 1 < r) (hr_top : r ≠ ⊤)
    (ratio : ℝ) :
    ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧
      ∀ {lam Lam : ℝ} {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {r₀ : ℝ},
        LocallyIntegrable (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
        Lam ≤ ratio * lam → 0 < r₀ →
        vmoModulus (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume (16 * r₀) ≤
          ENNReal.ofReal (lam * δ) →
      ∀ μ : ℝ, K * lam * (r₀ ^ 2)⁻¹ ≤ μ →
      ∀ {H : Opens E} {ν : E} {c₀ : ℝ}, ν ≠ 0 → (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) →
      (∀ᵐ x ∂volume.restrict (H : Set E), UniformlyEllipticOn {x} a lam Lam) →
      ∀ (u : Wkp (volume : Measure E) H p 2) (w : Wkp (volume : Measure E) H r 2),
        Wkp.firstOrder 1 u ∈ w1p0Submodule volume H p →
        Wkp.firstOrder 1 w ∈ w1p0Submodule volume H r →
        (∀ᵐ x ∂volume.restrict (H : Set E),
          ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 u x =
          ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 w x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 w x) →
        (Wkp.value 2 u : E → ℝ) =ᵐ[(volume : Measure E).restrict H] Wkp.value 2 w := by
  obtain ⟨K, δ, hK, hδ, hC⟩ :=
    exists_forall_value_ae_eq_of_sum_mul_inner_sub_mul_ae_eq_of_vmoModulus_le_of_inner_lt (n := n)
      hp hp_top hr hr_top 1 ratio
  refine ⟨K, δ, hK, hδ,
    fun {lam Lam a r₀} hloc hratio hr₀ hη μ hμ {H ν c₀} hν hH hell u w hu hw h => ?_⟩
  have hlam := (pos_and_le_of_ae_restrict_uniformlyEllipticOn
    (measure_ne_zero_of_halfSpace volume hν hH) hell).1
  exact hC (a := lam⁻¹ • a) (locallyIntegrable_toEuclideanCLM_smul hloc lam⁻¹)
    hr₀ (vmoModulus_toEuclideanCLM_inv_smul_le hlam hη)
    (lam⁻¹ * μ) ((le_inv_mul_iff₀ hlam).2 (by linarith)) hν hH
    (hell.mono fun _ h => h.inv_smul_of_le_mul hratio) u w hu hw (h.mono fun x hx => by
      rw [sum_inv_smul_mul_sub_mul_eq, sum_inv_smul_mul_sub_mul_eq, hx])

/-- **`W^{2,r}` regularity up to the boundary for Krylov's shifted equation on a half-space, above
a threshold explicit in the VMO modulus and normalized by the ellipticity constant.** Let
`1 < p, r < ∞` and `ratio ∈ ℝ`. There are constants `K > 0` and `δ > 0`, depending only on `n`,
`p`, `r` and `ratio`, with the following property. Let `0 < λ ≤ Λ ≤ ratio · λ`, let `a` be a
coefficient matrix on `ℝ^{n+1}` whose operators `a(x)` are locally integrable, and let `r₀ > 0`
be a radius with `η_a(16 r₀) ≤ λ δ`. Then for `μ ≥ K λ r₀⁻²` and every half-space
`H = {x | c₀ < ⟪x, ν⟫}` with `ν ≠ 0` at almost every point of which `a` is uniformly elliptic with
the constants `λ, Λ`, if `u ∈ W^{2,p}(H)` has
its first-order part in `W^{1,p}_0(H)` and satisfies `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u = f` almost everywhere on
`H` with `f ∈ L^r(H)`, then some `w ∈ W^{2,r}(H)` with first-order part in `W^{1,r}_0(H)` equals
`u` almost everywhere on `H`. In the `TauCeti.PDE` namespace this is
`exists_forall_exists_value_ae_eq_of_sum_mul_inner_sub_mul_eq_of_vmoModulus_le_of_inner_lt` with
constants uniform in `λ`. -/
theorem
exists_forall_exists_value_ae_eq_of_sum_mul_inner_sub_mul_eq_of_vmoModulus_le_of_inner_lt_of_le_mul
    (hp : 1 < p) (hp_top : p ≠ ⊤) {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : 1 < r) (hr_top : r ≠ ⊤)
    (ratio : ℝ) :
    ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧
      ∀ {lam Lam : ℝ} {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {r₀ : ℝ},
        LocallyIntegrable (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
        Lam ≤ ratio * lam → 0 < r₀ →
        vmoModulus (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume (16 * r₀) ≤
          ENNReal.ofReal (lam * δ) →
      ∀ μ : ℝ, K * lam * (r₀ ^ 2)⁻¹ ≤ μ →
      ∀ {H : Opens E} {ν : E} {c₀ : ℝ}, ν ≠ 0 → (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) →
      (∀ᵐ x ∂volume.restrict (H : Set E), UniformlyEllipticOn {x} a lam Lam) →
      ∀ (u : Wkp (volume : Measure E) H p 2) (f : Lp ℝ r ((volume : Measure E).restrict H)),
        Wkp.firstOrder 1 u ∈ w1p0Submodule volume H p →
        (∀ᵐ x ∂volume.restrict (H : Set E),
          ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 u x = f x) →
        ∃ w : Wkp (volume : Measure E) H r 2,
          Wkp.firstOrder 1 w ∈ w1p0Submodule volume H r ∧
          (Wkp.value 2 w : E → ℝ) =ᵐ[(volume : Measure E).restrict H] Wkp.value 2 u := by
  obtain ⟨K, δ, hK, hδ, hC⟩ :=
    exists_forall_exists_value_ae_eq_of_sum_mul_inner_sub_mul_eq_of_vmoModulus_le_of_inner_lt
      (n := n) hp hp_top hr hr_top 1 ratio
  refine ⟨K, δ, hK, hδ,
    fun {lam Lam a r₀} hloc hratio hr₀ hη μ hμ {H ν c₀} hν hH hell u f hu heq => ?_⟩
  have hlam := (pos_and_le_of_ae_restrict_uniformlyEllipticOn
    (measure_ne_zero_of_halfSpace volume hν hH) hell).1
  refine hC (a := lam⁻¹ • a) (locallyIntegrable_toEuclideanCLM_smul hloc lam⁻¹)
    hr₀ (vmoModulus_toEuclideanCLM_inv_smul_le hlam hη)
    (lam⁻¹ * μ) ((le_inv_mul_iff₀ hlam).2 (by linarith)) hν hH
    (hell.mono fun _ h => h.inv_smul_of_le_mul hratio) u (lam⁻¹ • f) hu ?_
  filter_upwards [heq, Lp.coeFn_smul lam⁻¹ f] with x hx h
  rw [h, sum_inv_smul_mul_sub_mul_eq, Pi.smul_apply, smul_eq_mul, hx]

/-- **Integrability gain up to the boundary of a half-space for coefficients of small mean
oscillation, normalized by the ellipticity constant.** Let `1 < p, r < ∞` and `ratio ∈ ℝ`. There is
`δ > 0`, depending only on `n`, `p`, `r` and `ratio`, with the following property. Let
`0 < λ ≤ Λ ≤ ratio · λ`, and let `a` be a coefficient matrix on `ℝ^{n+1}`, neither symmetric nor
continuous in general, whose operators `a(x)` are locally integrable, and whose VMO modulus
satisfies `η_a(16 r₀) ≤ λ δ` at some radius `r₀ > 0`. Let `H = {x | c₀ < ⟪x, ν⟫}` with `ν ≠ 0` be a
half-space at almost every point of which `a` is uniformly elliptic with the constants `λ, Λ`, and
let `u ∈ W^{2,p}(H)`, with first-order part in `W^{1,p}_0(H)`, solve

`∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu = f` almost everywhere on `H`, where `u, f ∈ Lʳ(H)`.

Then `u ∈ W^{2,r}(H)`: its value is the value of an element `v` of `W^{2,r}(H)` with first-order
part in `W^{1,r}_0(H)`, and the weak Hessians of `u` and `v` agree almost everywhere on `H`. This
is `TauCeti.PDE.exists_wkp_value_ae_eq_of_sum_mul_inner_eq_of_vmoModulus_le_of_inner_lt` with a
smallness threshold uniform in `λ`. -/
theorem exists_wkp_value_ae_eq_of_sum_mul_inner_eq_of_vmoModulus_le_of_inner_lt_of_le_mul
    (hp : 1 < p) (hp_top : p ≠ ⊤) {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : 1 < r) (hr_top : r ≠ ⊤)
    (ratio : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {lam Lam : ℝ} {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {r₀ : ℝ},
        LocallyIntegrable (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
        Lam ≤ ratio * lam → 0 < r₀ →
        vmoModulus (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume (16 * r₀) ≤
          ENNReal.ofReal (lam * δ) →
      ∀ {H : Opens E} {ν : E} {c₀ : ℝ}, ν ≠ 0 → (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) →
      (∀ᵐ x ∂volume.restrict (H : Set E), UniformlyEllipticOn {x} a lam Lam) →
      ∀ u : Wkp (volume : Measure E) H p 2, Wkp.firstOrder 1 u ∈ w1p0Submodule volume H p →
      ∀ {f : E → ℝ}, MemLp f r ((volume : Measure E).restrict H) →
        MemLp (Wkp.value 2 u : E → ℝ) r ((volume : Measure E).restrict H) →
        (∀ᵐ x ∂volume.restrict (H : Set E),
          ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ = f x) →
        ∃ v : Wkp (volume : Measure E) H r 2,
          Wkp.firstOrder 1 v ∈ w1p0Submodule volume H r ∧
          (Wkp.value 2 v : E → ℝ) =ᵐ[(volume : Measure E).restrict H] Wkp.value 2 u ∧
          (Wkp.iteratedGradient 1 v : E → E →L[ℝ] E) =ᵐ[(volume : Measure E).restrict H]
            Wkp.iteratedGradient 1 u := by
  obtain ⟨δ, hδ, hC⟩ :=
    exists_wkp_value_ae_eq_of_sum_mul_inner_eq_of_vmoModulus_le_of_inner_lt (n := n) hp hp_top hr
      hr_top 1 ratio
  refine ⟨δ, hδ, fun {lam Lam a r₀} hloc hratio hr₀ hη {H ν c₀} hν hH hell u hu f hf hur heq => ?_⟩
  have hlam := (pos_and_le_of_ae_restrict_uniformlyEllipticOn
    (measure_ne_zero_of_halfSpace volume hν hH) hell).1
  exact hC (a := lam⁻¹ • a) (locallyIntegrable_toEuclideanCLM_smul hloc lam⁻¹)
    hr₀ (vmoModulus_toEuclideanCLM_inv_smul_le hlam hη) hν hH
    (hell.mono fun _ h => h.inv_smul_of_le_mul hratio) u hu (f := fun x => lam⁻¹ * f x)
    (hf.const_mul lam⁻¹) hur
    (heq.mono fun x hx => by rw [sum_inv_smul_mul_eq, hx])

end HalfSpace

end PDE

end TauCeti
