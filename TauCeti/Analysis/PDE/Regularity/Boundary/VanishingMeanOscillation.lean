/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Boundary.SmallMeanOscillation
public import TauCeti.Analysis.PDE.Regularity.VanishingMeanOscillation.Basic
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.PDE.Ellipticity.Perturbation
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.Sobolev
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.MeasureTheory.Function.Lp.Const
import TauCeti.MeasureTheory.Function.LpSeminorm.Absorption
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Function.LpSeminorm.Indicator
import TauCeti.MeasureTheory.Measure.Haar.HalfSpace

/-!
# The `W^{1,p}` estimate near a flat boundary portion for coefficients of vanishing mean oscillation

Let `a` be a measurable coefficient matrix on `ℝ^{n+1}`, bounded by `Λ`, neither symmetric nor
continuous in general, and of small mean oscillation below a radius `r₀`: on every ball `B` of
radius at most `r₀` some constant matrix `A`, uniformly elliptic with constants `0 < λ ≤ Λ`, has
mean deviation `⨍_B ‖a - A‖ ≤ δ` from `a`. Uniformly elliptic coefficients of vanishing mean
oscillation satisfy this for every `δ > 0` once `r₀` is small. Let `H = {x | c₀ < ⟪x, ν⟫}`, let
`y₀` lie on its boundary hyperplane, and let `Ω` be open with `Ω ∩ B(y₀, 2R) = H ∩ B(y₀, 2R)`, so
that `∂Ω` is flat inside `B(y₀, 2R)`. Let `u ∈ H¹(Ω)` solve

`-∂ᵢ(aⁱʲ ∂ⱼu) = -div G` in `Ω`

and vanish on the flat boundary portion, in the sense that `χ u ∈ H¹₀(Ω)` for every smooth `χ`
compactly supported in `B(y₀, 2R)`. This file proves the `W^{1,p}` estimate up to the flat
boundary portion, `2 < p < ∞`: if `4 R ≤ r₀` and `u`, `∇u`, `G ∈ Lᵖ(Ω ∩ B_R)`, then

`‖∇u‖_{Lᵖ(Ω ∩ B_{R/2})} ≤ C (‖G‖_{Lᵖ(Ω ∩ B_R)} + |B_R|^(1/p - 1/2) ‖∇u‖_{L²(Ω ∩ B_R)})`

(`TauCeti.PDE.exists_eLpNorm_gradient_inter_ball_le_of_setAverage_le`), with `C` and the threshold
`δ` depending only on `n`, `p`, `λ` and `Λ`. It is the boundary counterpart of the interior estimate
`TauCeti.PDE.exists_eLpNorm_gradient_ball_le_eLpNorm_two_of_setAverage_le`, of the same form: the
right-hand side involves no norm of `u` itself, only the `L²` norm of `∇u`, which is what an
approximation argument for `W^{1,p}` regularity can control. After flattening the
boundary of a `C¹` domain in charts, it is the local estimate at the boundary from which a global
`W^{1,p}` estimate for coefficients of vanishing mean oscillation is assembled, in the same way as
the interior estimate gives the interior one. The memberships `u`, `∇u ∈ Lᵖ(Ω ∩ B_R)` are a priori
assumptions.

Dividing `a` and `G` by `λ` does not change the solutions, turns the ellipticity constants of the
frozen matrices into `1, Λ / λ` and a mean deviation `δ λ` into `δ`. So this estimate, and the
half-space estimate below a radius from which it is proved, also hold with `C` and `δ` depending on
`λ` and `Λ` only through a bound `ratio` for `Λ / λ`, once the mean deviation is measured as
`⨍_B ‖a - A‖ ≤ δ λ` and the datum enters as `‖G‖_{Lᵖ} / λ` (in the `TauCeti.PDE` namespace,
`exists_eLpNorm_gradient_inter_ball_le_of_setAverage_le_of_le_mul` and
`exists_eLpNorm_gradient_le_of_setAverage_le_of_gradient_eq_zero_of_halfSpace_of_le_mul`).

Coefficients of vanishing mean oscillation are in general not close to any matrix invariant under
the reflection in the boundary hyperplane, so the reflection argument used for coefficients close
to a constant matrix (`TauCeti.PDE.exists_memLp_gradient_inter_ball_and_eLpNorm_le_of_norm_sub_le`)
does not apply; the cutoff argument below needs only the half-space estimate of
`TauCeti.Analysis.PDE.Regularity.Boundary.SmallMeanOscillation`, in which the frozen matrices are
arbitrary.

## The argument

* **The half-space estimate below a radius.** If `∇u` vanishes outside a ball of radius `r₀ / 4`,
  the coefficients may be changed outside that ball into a field of small mean oscillation at every
  scale (`TauCeti.PDE.exists_eqOn_ball_and_forall_setAverage_le`). A half-ball centred in the closed
  half-space carries at least half the volume of the ball, so the mean oscillation over half-balls
  is at most twice that over balls, and the half-space estimate
  `TauCeti.PDE.exists_eLpNorm_gradient_le_of_setAverage_inter_le` applies
  (`TauCeti.PDE.exists_eLpNorm_gradient_le_of_setAverage_le_of_gradient_eq_zero_of_halfSpace`).
* **Cutoff** (as in Giaquinta, Lemma V.3.1). For `R/2 ≤ s < t ≤ R` and a cutoff `ζ` between `B_s`
  and `B_t`, the function `ζ u`, extended by zero, lies in `H¹(ℝ^{n+1})`, vanishes off `H`, and
  solves in `H` `-div(a ∇(ζ u)) = -div (ζ G + u a ∇ζ) + h`, `h = ⟪G, ∇ζ⟫ - ⟪∇ζ, a ∇u⟫`. No
  constant is subtracted from `u`, which keeps the boundary values zero, so `h` need not have mean
  zero.
* **The scalar term.** Against the test functions of `H` every function on the half-ball is a
  divergence (`TauCeti.exists_memLp_forall_integral_mul_eq_integral_inner_gradient_of_halfSpace`):
  `h = -div F` with `‖F‖_{Lᵖ} ≲ t |B_t|^(-ε) ‖h‖_{L^q}` for an exponent `q < p`,
  `ε = 1/q - 1/p`. So the half-space estimate bounds `‖∇u‖_{Lᵖ(Ω ∩ B_s)}` by `‖G‖_{Lᵖ}`, the
  term `(t - s)⁻¹ ‖u‖_{Lᵖ(Ω ∩ B_t)}` and `t/(t - s) |B_t|^(-ε) ‖∇u‖_{L^q(Ω ∩ B_t)}`.
* **Sobolev–Poincaré without a mean.** The extension of `u` by zero vanishes on the lower half of
  `B_t`, which carries half its volume, so the Sobolev–Poincaré inequality on the ball bounds `u`
  itself, not only its deviation from its mean:
  `‖u‖_{Lᵖ(Ω ∩ B_t)} ≲ t |B_t|^(-ε) ‖∇u‖_{L^q(Ω ∩ B_t)}`
  (`TauCeti.PDE.eLpNorm_value_inter_ball_le_of_inter_ball_subset`). The term `(t - s)⁻¹ ‖u‖_{Lᵖ}` is
  therefore of the same kind as the last one.
* **Absorption** (Giaquinta, Lemma V.3.1). Interpolating the `L^q` norm of `∇u` between its `L²`
  and `Lᵖ` norms, the absorption between concentric balls
  (`TauCeti.exists_eLpNorm_ball_half_le_of_forall_eLpNorm_ball_le`), applied to `1_Ω ∇u`,
  gives the estimate on `Ω ∩ B_{R/2}`.

## References

* N. V. Krylov, *Parabolic and elliptic equations with VMO coefficients*, Comm. Partial
  Differential Equations **32** (2007), 453–475.
* S.-S. Byun, L. Wang, *Elliptic equations with BMO coefficients in Reifenberg domains*, Comm.
  Pure Appl. Math. **57** (2004), 1283–1310.
* P. Auscher, M. Qafsaoui, *Observations on `W^{1,p}` estimates for divergence elliptic equations
  with VMO coefficients*, Boll. Unione Mat. Ital. Sez. B (8) **5** (2002), 487–509.
* M. Giaquinta, *Multiple Integrals in the Calculus of Variations and Nonlinear Elliptic Systems*,
  Princeton University Press, 1983, Chapter V, Lemma 3.1 (the absorption lemma).
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Module Set TopologicalSpace Matrix
open scoped ENNReal NNReal ContDiff Distributions Gradient InnerProductSpace Topology

namespace TauCeti

namespace PDE

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-! ### The half-space estimate below a radius -/

section HalfSpace

/-- **The `W^{1,p}` estimate up to a flat boundary for coefficients of small mean oscillation below
a radius.** Let `2 < p < ∞` and `0 < λ ≤ Λ`. There are constants `C` and `δ > 0`, depending only
on `n`, `p`, `λ` and `Λ`, with the following property. Let `H = {x | c₀ < ⟪x, ν⟫}` with `ν ≠ 0`,
and let `a` be a measurable coefficient matrix on `ℝ^{n+1}` bounded by `Λ`, such that on every ball
`B` of radius at most `r₀` some constant matrix `A`, uniformly elliptic with constants `λ, Λ`, has
mean deviation `⨍_B ‖a - A‖ ≤ δ` from `a`. Let `u ∈ H¹(ℝ^{n+1})` vanish off `H` and solve
`-∂ᵢ(aⁱʲ ∂ⱼu) = -div G` weakly in `H`, with `G ∈ Lᵖ(H)`, and let `∇u` lie in `Lᵖ` and vanish
almost everywhere outside a ball of radius `r₀ / 4`. Then

`‖∇u‖_{Lᵖ} ≤ C ‖G‖_{Lᵖ(H)}`.

This is the boundary counterpart of
`TauCeti.PDE.exists_eLpNorm_gradient_le_of_setAverage_le_of_gradient_eq_zero`: smallness of the mean
oscillation is only asked for on balls of radius at most `r₀`, as for coefficients of vanishing mean
oscillation, and the constants do not depend on `r₀`. -/
theorem exists_eLpNorm_gradient_le_of_setAverage_le_of_gradient_eq_zero_of_halfSpace
    {p : ℝ≥0∞} (hp : 2 < p) (hp_top : p ≠ ⊤) (lam Lam : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {H : Opens E} {ν : E} {c₀ : ℝ} {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {r₀ : ℝ},
        ν ≠ 0 → (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) →
        AEStronglyMeasurable a volume → (∀ x, ‖matrixBilinearForm (a x)‖ ≤ Lam) →
        (∀ (c : E) (r : ℝ), 0 < r → r ≤ r₀ →
          ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
            UniformlyEllipticOn (ball c r) (fun _ => A) lam Lam ∧
              ⨍ x in ball c r, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ δ) →
        ∀ (x₀ : E) (u : W1p volume (⊤ : Opens E) 2) (G : E → E),
          (∀ᵐ x, x ∉ ball x₀ (r₀ / 4) → W1p.gradient u x = 0) →
          (∀ᵐ x, x ∉ H → W1p.value u x = 0) →
          (∀ φ : 𝓓(H, ℝ), energyFormH1 a 0 0 (W1p.restrictL (le_top : H ≤ ⊤) u)
              (W1p.ofTestFunctionₗ volume H 2 φ) = ∫ x in H, ⟪G x, ∇ (φ : E → ℝ) x⟫_ℝ) →
          MemLp (W1p.gradient u : E → E) p volume → MemLp G p (volume.restrict H) →
          eLpNorm (W1p.gradient u : E → E) p volume ≤ C * eLpNorm G p (volume.restrict H) := by
  obtain ⟨C, δ, hδ, hC⟩ := exists_eLpNorm_gradient_le_of_setAverage_inter_le (n := n) hp hp_top
    lam Lam
  refine ⟨C, δ / (2 * (4 * 8 ^ (n + 1))), by positivity,
    fun {H ν c₀ a r₀} hν hH ha hbd hosc x₀ u G hsupp hval hu hgp hGp => ?_⟩
  rcases le_or_gt r₀ 0 with hr₀ | hr₀
  · -- The ball is empty, so `∇u = 0` almost everywhere.
    have h0 : (W1p.gradient u : E → E) =ᵐ[volume] 0 :=
      hsupp.mono fun x hx => hx (by simp [ball_eq_empty.2 (by linarith : r₀ / 4 ≤ 0)])
    rw [eLpNorm_congr_ae h0, eLpNorm_zero]
    exact zero_le
  obtain ⟨b, hb, hbbd, hba, hbosc⟩ :=
    exists_eqOn_ball_and_forall_setAverage_le ha hbd hosc x₀ (R := r₀ / 4) (by positivity)
      (by linarith)
  refine hC hν hH hb.restrict (fun x _ => hbbd x) (fun c r hc hr => ?_) u G hval (fun φ => ?_)
    hgp hGp
  · obtain ⟨A, hA, hAδ⟩ := hbosc c r hr
    refine ⟨A, hA, ?_⟩
    have hint : IntegrableOn (fun x => ‖matrixBilinearForm (b x) - matrixBilinearForm A‖)
        (ball c r) :=
      have : IsFiniteMeasure (volume.restrict (ball c r)) :=
        isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
      ((((memLp_top_matrixBilinearForm (μ := volume) hb (.of_forall hbbd)).sub
        (memLp_top_const (matrixBilinearForm A))).norm).restrict (ball c r)).integrable le_top
    have hHs : (H : Set E) = {x | c₀ < ⟪x, ν⟫_ℝ} := Set.ext hH
    calc ⨍ x in ball c r ∩ H, ‖matrixBilinearForm (b x) - matrixBilinearForm A‖
        ≤ 2 * ⨍ x in ball c r, ‖matrixBilinearForm (b x) - matrixBilinearForm A‖ := by
          rw [hHs]
          exact setAverage_ball_inter_setOf_lt_inner_le_two_mul hν hc
            (ae_of_all _ fun _ => ContinuousLinearMap.opNorm_nonneg _) hint
      _ ≤ 2 * (4 * 8 ^ (n + 1) * (δ / (2 * (4 * 8 ^ (n + 1))))) := by gcongr
      _ = δ := by field_simp
  · rw [← hu φ]
    refine energyFormH1_eq_of_eqOn_of_ae_gradient_eq_zero hba 0 0 ?_ _
    filter_upwards [W1p.gradient_restrictL_ae (le_top : H ≤ ⊤) u, ae_restrict_of_ae hsupp]
      with x h1 h2 hx
    rw [h1, h2 hx]

/-- **The `W^{1,p}` estimate up to a flat boundary for coefficients of small mean oscillation below
a radius, normalized by the ellipticity constant.** Let `2 < p < ∞` and fix `ratio`. There are
constants `C` and `δ > 0`, depending only on `n`, `p` and `ratio`, with the following property. Let
`H = {x | c₀ < ⟪x, ν⟫}` with `ν ≠ 0`, and let `a` be a measurable coefficient matrix on `ℝ^{n+1}`
bounded by `Λ ≤ ratio · λ`, such that on every ball `B` of radius at most `r₀` some constant matrix
`A`, uniformly elliptic with constants `λ, Λ`, has mean deviation `⨍_B ‖a - A‖ ≤ δ λ` from `a`. Let
`u ∈ H¹(ℝ^{n+1})` vanish off `H` and solve `-∂ᵢ(aⁱʲ ∂ⱼu) = -div G` weakly in `H`, with
`G ∈ Lᵖ(H)`, and let `∇u` lie in `Lᵖ` and vanish almost everywhere outside a ball of radius
`r₀ / 4`. Then

`‖∇u‖_{Lᵖ} ≤ C ‖G‖_{Lᵖ(H)} / λ`.

Compare `TauCeti.PDE.exists_eLpNorm_gradient_le_of_setAverage_le_of_gradient_eq_zero_of_halfSpace`,
whose constant and threshold depend on `λ` and `Λ` separately. -/
theorem exists_eLpNorm_gradient_le_of_setAverage_le_of_gradient_eq_zero_of_halfSpace_of_le_mul
    {p : ℝ≥0∞} (hp : 2 < p) (hp_top : p ≠ ⊤) (ratio : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {H : Opens E} {ν : E} {c₀ : ℝ} {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        {r₀ lam Lam : ℝ},
        ν ≠ 0 → (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) →
        AEStronglyMeasurable a volume → (∀ x, ‖matrixBilinearForm (a x)‖ ≤ Lam) →
        Lam ≤ ratio * lam →
        (∀ (c : E) (r : ℝ), 0 < r → r ≤ r₀ →
          ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
            UniformlyEllipticOn (ball c r) (fun _ => A) lam Lam ∧
              ⨍ x in ball c r, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ δ * lam) →
        ∀ (x₀ : E) (u : W1p volume (⊤ : Opens E) 2) (G : E → E),
          (∀ᵐ x, x ∉ ball x₀ (r₀ / 4) → W1p.gradient u x = 0) →
          (∀ᵐ x, x ∉ H → W1p.value u x = 0) →
          (∀ φ : 𝓓(H, ℝ), energyFormH1 a 0 0 (W1p.restrictL (le_top : H ≤ ⊤) u)
              (W1p.ofTestFunctionₗ volume H 2 φ) = ∫ x in H, ⟪G x, ∇ (φ : E → ℝ) x⟫_ℝ) →
          MemLp (W1p.gradient u : E → E) p volume → MemLp G p (volume.restrict H) →
          eLpNorm (W1p.gradient u : E → E) p volume ≤
            C * (ENNReal.ofReal lam⁻¹ * eLpNorm G p (volume.restrict H)) := by
  obtain ⟨C, δ, hδ, h⟩ :=
    exists_eLpNorm_gradient_le_of_setAverage_le_of_gradient_eq_zero_of_halfSpace (n := n) hp
      hp_top 1 ratio
  refine ⟨C, δ, hδ, fun {H ν c₀ a r₀ lam Lam} hν hH ham hbd hratio hosc x₀ u G hsupp hval hu hgp
    hGp => ?_⟩
  rcases le_or_gt r₀ 0 with hr₀ | hr₀
  · -- The ball is empty, so `∇u = 0` almost everywhere.
    have h0 : (W1p.gradient u : E → E) =ᵐ[volume] 0 :=
      hsupp.mono fun x hx => hx (by simp [ball_eq_empty.2 (by linarith : r₀ / 4 ≤ 0)])
    rw [eLpNorm_congr_ae h0, eLpNorm_zero]
    exact zero_le
  -- `λ > 0`: a frozen matrix exists on a ball of radius `r₀`.
  obtain ⟨A, hA, -⟩ := hosc x₀ r₀ hr₀ le_rfl
  have hlam := hA.pos
  -- The estimate at the constants `1, ratio`, applied to `λ⁻¹ a` and `λ⁻¹ G`.
  have key := h hν hH (ham.const_smul lam⁻¹)
    (fun x => norm_matrixBilinearForm_inv_smul_le_of_le_mul hlam ((hbd x).trans hratio))
    (fun c r hr hrr₀ => (hosc c r hr hrr₀).imp' (lam⁻¹ • ·) fun _ =>
      uniformlyEllipticOn_inv_smul_and_setAverage_le_of_le_mul hratio)
    x₀ u (lam⁻¹ • G) hsupp hval
    (fun φ => by
      simpa only [smul_zero] using
        energyFormH1_smul_coefficients_eq_integral_inner_of_eq lam⁻¹ (hu φ))
    hgp (hGp.const_smul lam⁻¹)
  rwa [eLpNorm_const_smul, Real.eNorm_of_nonneg (inv_nonneg.2 hlam.le)] at key

end HalfSpace

/-! ### Cutoffs at a flat boundary portion -/

section Cutoff

/-- **The extension by zero of a cutoff at a flat boundary portion.** Let `Ω ∩ B(y₀, t)` lie in
`H`, and let `u ∈ H¹(Ω)` vanish on the flat boundary portion, in the sense that `χ u` lies
in `H¹₀(Ω)` for every smooth `χ` compactly supported in `B(y₀, 2R)`. For a cutoff `ζ` supported in
`B(y₀, t)`, `t ≤ 2R`, the function `ζ u`, extended by zero, lies in `H¹(ℝ^{n+1})`, vanishes off
`H`, has value `ζ u` on `Ω` and zero outside, and has weak gradient `ζ ∇u + u ∇ζ` on
`Ω ∩ B(y₀, t)` and zero outside. -/
theorem exists_extendByZero_cutoff_of_inter_ball_subset {Ω H : Opens E} {y₀ : E} {R t : ℝ}
    (hΩH : (Ω : Set E) ∩ ball y₀ t ⊆ H) (ht : t ≤ 2 * R)
    (u : W1p volume Ω 2)
    (hu0 : ∀ χ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
      tsupport χ ⊆ ball y₀ (2 * R) → ∃ v : W1p0 volume Ω 2,
        W1p.value (v : W1p volume Ω 2) =ᵐ[volume.restrict Ω] fun x => χ x * W1p.value u x)
    {ζ : E → ℝ} (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ) (hts : tsupport ζ ⊆ ball y₀ t) :
    ∃ w : W1p volume (⊤ : Opens E) 2, (∀ᵐ x, x ∉ H → W1p.value w x = 0) ∧
      (∀ᵐ x, W1p.value w x = (Ω : Set E).indicator (fun y => ζ y * W1p.value u y) x) ∧
      ∀ᵐ x, W1p.gradient w x = ((Ω : Set E) ∩ ball y₀ t).indicator
        (fun y => ζ y • W1p.gradient u y + W1p.value u y • ∇ ζ y) x := by
  obtain ⟨M, hM, hζM, hgradM⟩ := (hζ.of_le (by simp)).exists_abs_le_and_norm_gradient_le hζc
  obtain ⟨v, hv⟩ := hu0 ζ hζ hζc (hts.trans (ball_subset_ball ht))
  have hcs : (v : W1p volume Ω 2) =
      W1p.contDiffSMul (mu := (volume : Measure E)) (Omega := Ω) (p := 2) ζ hζ hM
        (fun x _ => hζM x) (fun x _ => hgradM x) u := by
    refine W1p.ext_value (Lp.ext ?_)
    filter_upwards [hv, W1p.value_contDiffSMul_ae (Omega := Ω) hζ hM (fun x _ => hζM x)
      (fun x _ => hgradM x) u] with x h1 h2
    rw [h1, h2, smul_eq_mul]
  have hval := W1p0.value_extendByZeroL_ae (p := 2) (le_top : Ω ≤ ⊤) v
  have hgrad := W1p0.gradient_extendByZeroL_ae (p := 2) (le_top : Ω ≤ ⊤) v
  simp only [Opens.coe_top, Measure.restrict_univ] at hval hgrad
  have hΩm : MeasurableSet (Ω : Set E) := Ω.isOpen.measurableSet
  refine ⟨W1p0.extendByZeroL le_top v, ?_, ?_, ?_⟩
  · filter_upwards [hval, (ae_restrict_iff' hΩm).1 hv] with x h1 h2 hxH
    rw [h1]
    by_cases hxΩ : x ∈ (Ω : Set E)
    · rw [indicator_of_mem hxΩ, h2 hxΩ]
      have hζx : ζ x = 0 := image_eq_zero_of_notMem_tsupport fun hx =>
        hxH (hΩH ⟨hxΩ, hts hx⟩)
      rw [hζx, zero_mul]
    · rw [indicator_of_notMem hxΩ]
  · filter_upwards [hval, (ae_restrict_iff' hΩm).1 hv] with x h1 h2
    rw [h1]
    by_cases hxΩ : x ∈ (Ω : Set E)
    · rw [indicator_of_mem hxΩ, indicator_of_mem hxΩ, h2 hxΩ]
    · rw [indicator_of_notMem hxΩ, indicator_of_notMem hxΩ]
  · have hgcs := (ae_restrict_iff' hΩm).1
      (W1p.gradient_contDiffSMul_ae (Omega := Ω) hζ hM (fun x _ => hζM x) (fun x _ => hgradM x) u)
    filter_upwards [hgrad, hgcs] with x h1 h2
    rw [h1]
    by_cases hxV : x ∈ (Ω : Set E) ∩ ball y₀ t
    · rw [indicator_of_mem hxV, indicator_of_mem hxV.1, hcs, h2 hxV.1]
    by_cases hxΩ : x ∈ (Ω : Set E)
    · have hxt : x ∉ tsupport ζ := fun h => hxV ⟨hxΩ, hts h⟩
      rw [indicator_of_notMem hxV, indicator_of_mem hxΩ, hcs, h2 hxΩ,
        image_eq_zero_of_notMem_tsupport hxt, gradient_of_notMem_tsupport hxt]
      simp
    · rw [indicator_of_notMem hxV, indicator_of_notMem hxΩ]

/-- **The extension by zero across a flat boundary portion.** Let `Ω ∩ B(y₀, 2R)` lie in `H`, and
let `u ∈ H¹(Ω)` vanish on the flat boundary portion, in the sense that `χ u` lies in `H¹₀(Ω)` for
every smooth `χ` compactly supported in `B(y₀, 2R)`. For `0 ≤ t < 2R` some `w ∈ H¹(ℝ^{n+1})`
vanishes off `H` and agrees on `B(y₀, t)` with `u` extended by zero: its value is `1_Ω u` and its
weak gradient is `1_Ω ∇u` there. -/
theorem exists_extendByZero_of_inter_ball_subset {Ω H : Opens E} {y₀ : E} {R t : ℝ}
    (hΩH : (Ω : Set E) ∩ ball y₀ (2 * R) ⊆ H) (ht : 0 ≤ t) (htR : t < 2 * R)
    (u : W1p volume Ω 2)
    (hu0 : ∀ χ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
      tsupport χ ⊆ ball y₀ (2 * R) → ∃ v : W1p0 volume Ω 2,
        W1p.value (v : W1p volume Ω 2) =ᵐ[volume.restrict Ω] fun x => χ x * W1p.value u x) :
    ∃ w : W1p volume (⊤ : Opens E) 2, (∀ᵐ x, x ∉ H → W1p.value w x = 0) ∧
      W1p.value w =ᵐ[volume.restrict (ball y₀ t)] (Ω : Set E).indicator (W1p.value u) ∧
      W1p.gradient w =ᵐ[volume.restrict (ball y₀ t)] (Ω : Set E).indicator (W1p.gradient u) := by
  -- The extension by zero `w` of `χ u` for a cutoff `χ = 1` on `B(y₀, t)`.
  obtain ⟨c, -, hcut⟩ := exists_forall_contDiff_cutoff_ball («E» := E)
  obtain ⟨χ, hχ, hχc, -, hχ1, hχts, -⟩ := hcut y₀ ht htR
  obtain ⟨w, hw0, hwv, hwg⟩ :=
    exists_extendByZero_cutoff_of_inter_ball_subset hΩH le_rfl u hu0 hχ hχc hχts
  refine ⟨w, hw0, ?_, ?_⟩
  · filter_upwards [ae_restrict_of_ae hwv, ae_restrict_mem measurableSet_ball] with x hx hxt
    rw [hx]
    by_cases hxΩ : x ∈ (Ω : Set E)
    · rw [indicator_of_mem hxΩ, indicator_of_mem hxΩ, hχ1 (ball_subset_closedBall hxt),
        Pi.one_apply, one_mul]
    · rw [indicator_of_notMem hxΩ, indicator_of_notMem hxΩ]
  · filter_upwards [ae_restrict_of_ae hwg, ae_restrict_mem measurableSet_ball] with x hx hxt
    rw [hx]
    by_cases hxΩ : x ∈ (Ω : Set E)
    · rw [indicator_of_mem (mem_inter hxΩ (ball_subset_ball htR.le hxt)), indicator_of_mem hxΩ,
        hχ1 (ball_subset_closedBall hxt), Filter.EventuallyEq.gradient_eq (f := fun _ => 1)
          (Filter.eventually_of_mem (closedBall_mem_nhds_of_mem hxt) hχ1), gradient_fun_const]
      simp
    · rw [indicator_of_notMem fun h => hxΩ (mem_of_mem_inter_left h), indicator_of_notMem hxΩ]

/-- **The Sobolev–Poincaré inequality at a flat boundary portion.** Let `Ω ∩ B(y₀, 2R)` lie in `H`,
contained in the open half-space `{x | c₀ < ⟪x, ν⟫}` with `y₀` on its boundary hyperplane, and let
`u ∈ H¹(Ω)` vanish on the flat boundary portion. If `u`, `∇u ∈ Lᵖ(Ω ∩ B(y₀, t))`, `0 < t < 2R`,
`p < ∞`, then for `q ≤ p` with `δ = 1/q - 1/p < 1/(n + 1)`,

`‖u‖_{Lᵖ(Ω ∩ B(y₀, t))} ≤ 3 K t |B(y₀, t)|^(-δ) ‖∇u‖_{L^q(Ω ∩ B(y₀, t))}`,

with `K = TauCeti.sobolevPoincareConst (n + 1) δ`. No mean is subtracted: the extension of `u` by
zero vanishes on the lower half of `B(y₀, t)`, which carries half its volume, so the
Sobolev–Poincaré inequality on the ball controls `u` itself. -/
theorem eLpNorm_value_inter_ball_le_of_inter_ball_subset {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] (hp : p ≠ ⊤) (hqp : q ≤ p) {δ : ℝ} (hδ : q.toReal⁻¹ - p.toReal⁻¹ = δ)
    (hδn : δ < (finrank ℝ E : ℝ)⁻¹) {Ω H : Opens E} {ν y₀ : E} {c₀ R t : ℝ} (hν : ν ≠ 0)
    (hH : ∀ x ∈ H, c₀ < ⟪x, ν⟫_ℝ) (hy₀ : ⟪y₀, ν⟫_ℝ = c₀) (ht : 0 < t) (htR : t < 2 * R)
    (hΩH : (Ω : Set E) ∩ ball y₀ (2 * R) ⊆ H) (u : W1p volume Ω 2)
    (hu0 : ∀ χ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
      tsupport χ ⊆ ball y₀ (2 * R) → ∃ v : W1p0 volume Ω 2,
        W1p.value (v : W1p volume Ω 2) =ᵐ[volume.restrict Ω] fun x => χ x * W1p.value u x)
    (hv : MemLp (W1p.value u) p (volume.restrict ((Ω : Set E) ∩ ball y₀ t)))
    (hg : MemLp (W1p.gradient u) p (volume.restrict ((Ω : Set E) ∩ ball y₀ t))) :
    eLpNorm (W1p.value u) p (volume.restrict ((Ω : Set E) ∩ ball y₀ t)) ≤
      ENNReal.ofReal (3 * sobolevPoincareConst (finrank ℝ E) δ * t) *
        volume (ball y₀ t) ^ (-δ) *
          eLpNorm (W1p.gradient u) q (volume.restrict ((Ω : Set E) ∩ ball y₀ t)) := by
  have hΩm : MeasurableSet (Ω : Set E) := Ω.isOpen.measurableSet
  obtain ⟨w, hw0, hwv', hwg'⟩ := exists_extendByZero_of_inter_ball_subset hΩH ht.le htR u hu0
  have hvw : MemLp (W1p.value w) p (volume.restrict (ball y₀ t)) :=
    (memLp_indicator_of_memLp_restrict_inter hΩm (by rwa [inter_comm] at hv)).ae_eq hwv'.symm
  have hgw : MemLp (W1p.gradient w) p (volume.restrict (ball y₀ t)) :=
    (memLp_indicator_of_memLp_restrict_inter hΩm (by rwa [inter_comm] at hg)).ae_eq hwg'.symm
  have hSP := W1p.eLpNorm_value_sub_setAverage_le_of_memLp w (subset_univ _) hp hqp hvw hgw hδ hδn
    ht le_rfl
  -- `w` vanishes on the lower half `S` of `B(y₀, t)`, which carries half its volume.
  set S : Set E := {y | ⟪y, ν⟫_ℝ < c₀} ∩ ball y₀ t
  have hS : MeasurableSet S :=
    (measurableSet_lt (by fun_prop) measurable_const).inter measurableSet_ball
  have hμS : volume (ball y₀ t) ≤ 2 * volume S := by
    rw [Measure.addHaar_setOf_inner_lt_inter_ball volume hν hy₀,
      ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top]
  have hw0S : ∀ᵐ x ∂volume.restrict S, W1p.value w x = 0 := by
    filter_upwards [ae_restrict_of_ae hw0, ae_restrict_mem hS] with x hx hxS
    exact hx fun hxH => lt_asymm hxS.1 (hH x hxH)
  have h3 := eLpNorm_restrict_le_three_mul_eLpNorm_sub_const_of_ae_eq_zero (p := p) Fact.out
    inter_subset_right hμS hw0S (⨍ y in ball y₀ t, W1p.value w y)
  have hK : ENNReal.ofReal (3 * sobolevPoincareConst (finrank ℝ E) δ * t) =
      3 * ENNReal.ofReal (sobolevPoincareConst (finrank ℝ E) δ * t) := by
    rw [mul_assoc, ENNReal.ofReal_mul zero_le_three, ENNReal.ofReal_ofNat]
  rw [← eLpNorm_indicator_restrict_eq_eLpNorm_restrict_inter hΩm,
    ← eLpNorm_indicator_restrict_eq_eLpNorm_restrict_inter hΩm, ← eLpNorm_congr_ae hwv',
    ← eLpNorm_congr_ae hwg', hK]
  refine h3.trans ?_
  rw [mul_assoc, mul_assoc]
  gcongr
  exact hSP.trans_eq (mul_assoc _ _ _)

/-- **The weak equation of a cutoff at a flat boundary portion.** Let `Ω` agree with `H` inside
`B(y₀, t)`, let `u ∈ H¹(Ω)` solve `-div(a ∇u) = -div G` weakly in `Ω` with `a` measurable and
bounded, and let `w` be the extension by zero of `ζ u` for a cutoff `ζ` supported in `B(y₀, t)`.
Tested against the test functions of `H`, `w` solves

`-div(a ∇w) = -div (ζ G + u a ∇ζ) + ⟪G, ∇ζ⟫ - ⟪∇ζ, a ∇u⟫`,

both data being supported in `Ω ∩ B(y₀, t)`. -/
theorem energyFormH1_cutoff_eq_of_inter_ball_eq {Ω H : Opens E} {y₀ : E} {t : ℝ}
    (hΩ : (Ω : Set E) ∩ ball y₀ t = (H : Set E) ∩ ball y₀ t)
    {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (ha : AEStronglyMeasurable a volume) {Lam : ℝ}
    (hbd : ∀ x, ‖matrixBilinearForm (a x)‖ ≤ Lam) {u : W1p volume Ω 2} {G : E → E}
    (hG : MemLp G 2 (volume.restrict ((Ω : Set E) ∩ ball y₀ t)))
    (hu : ∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
      ∫ x in Ω, ⟪G x, ∇ (φ : E → ℝ) x⟫_ℝ)
    {ζ : E → ℝ} (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ) (hts : tsupport ζ ⊆ ball y₀ t)
    {w : W1p volume (⊤ : Opens E) 2}
    (hw : ∀ᵐ x, W1p.gradient w x = ((Ω : Set E) ∩ ball y₀ t).indicator
      (fun y => ζ y • W1p.gradient u y + W1p.value u y • ∇ ζ y) x)
    (φ : 𝓓(H, ℝ)) :
    energyFormH1 a 0 0 (W1p.restrictL (le_top : H ≤ ⊤) w) (W1p.ofTestFunctionₗ volume H 2 φ) =
      ∫ x in (Ω : Set E) ∩ ball y₀ t,
        (⟪ζ x • G x + W1p.value u x • toEuclideanCLM (𝕜 := ℝ) (a x) (∇ ζ x), ∇ φ x⟫_ℝ +
          (⟪G x, ∇ ζ x⟫_ℝ - matrixBilinearForm (a x) (∇ ζ x) (W1p.gradient u x)) * φ x) := by
  set U : Opens E := Ω ⊓ ⟨ball y₀ t, isOpen_ball⟩
  have hUc : (U : Set E) = (Ω : Set E) ∩ ball y₀ t := Opens.coe_inf Ω _
  have hUΩ : U ≤ Ω := inf_le_left
  have hUm : MeasurableSet (U : Set E) := U.isOpen.measurableSet
  -- Inside `B(y₀, t)`, `Ω` and `H` agree.
  have hΩH := inter_eq_inter_iff_right.1 hΩ
  have hUH : (U : Set E) ⊆ H := by
    rw [hUc]
    exact fun x hx => hΩH.2 ⟨hx.1, hx.2⟩
  have : IsFiniteMeasure (volume.restrict (U : Set E)) :=
    isFiniteMeasure_restrict.2 ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne
  -- The test function `ζ φ` is supported in `U`.
  have hψts : tsupport (fun x => ζ x * φ x) ⊆ U := fun x hx => by
    rw [hUc]
    have hx' := hts (tsupport_mul_subset_left hx)
    exact ⟨hΩH.1 ⟨φ.tsupport_subset (tsupport_mul_subset_right hx), hx'⟩, hx'⟩
  have h := setIntegral_matrixBilinearForm_cutoff_eq ha hbd (SetLike.coe_subset_coe.2 hUΩ)
    (hG.integrable one_le_two) (f := 0) (integrable_zero _ _ _)
    (fun ψ _ => setIntegral_matrixBilinearForm_eq_of_energyFormH1_eq ((hu ψ).trans (by simp)))
    hζ hζc 0 φ hψts
  simp only [sub_zero, Pi.zero_apply, mul_zero, zero_add] at h
  rw [← hUc] at hw
  -- The energy of `w` is an integral over `U`.
  rw [energyFormH1_zero_zero_eq_setIntegral, ← hUc, ← h, ← inter_eq_right.2 hUH,
    ← setIntegral_indicator hUm]
  refine integral_congr_ae ?_
  filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) 2 φ,
    W1p.gradient_restrictL_ae (le_top : H ≤ ⊤) w, ae_restrict_of_ae hw] with x h1 h2 h3
  rw [W1p.gradient_ofTestFunctionₗ, h1, h2, h3]
  by_cases hxU : x ∈ (U : Set E)
  · rw [indicator_of_mem hxU, indicator_of_mem hxU]
  · rw [indicator_of_notMem hxU, indicator_of_notMem hxU, map_zero]

/-- **A cutoff of a local solution at a flat boundary portion solves a half-space problem.** Let
`Ω` agree with `H` inside `B(y₀, 2R)`, let `u ∈ H¹(Ω)` solve `-div(a ∇u) = -div G` weakly in `Ω`
and vanish on the flat boundary portion, with `u`, `∇u`, `G ∈ Lᵖ(V)` for `V = Ω ∩ B(y₀, t)`,
`t ≤ 2R`, and let `ζ` be a cutoff supported in `B(y₀, t)` with `|ζ| ≤ 1` and `‖∇ζ‖ ≤ L`. Given a
representation `hD` of the functions on the half-ball `B(y₀, t) ∩ H` as divergences against the
test functions of `H`, with norm bound `K`, the extension by zero `w` of `ζ u` vanishes off `H`,
has gradient `ζ ∇u + u ∇ζ` on `V` and zero outside, and solves `-div(a ∇w) = -div F` in `H` for an
explicit field `F ∈ Lᵖ`: the divergence datum of the cutoff plus a field whose divergence is the
scalar forcing of the cutoff. This is the boundary counterpart of
`TauCeti.PDE.exists_wholeSpace_cutoff`. -/
theorem exists_halfSpace_cutoff {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp2 : 2 ≤ p)
    (hqp : q ≤ p) {Ω H : Opens E} {y₀ : E} {R t : ℝ}
    (hΩ : (Ω : Set E) ∩ ball y₀ (2 * R) = (H : Set E) ∩ ball y₀ (2 * R)) (ht : t ≤ 2 * R)
    {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (ha : AEStronglyMeasurable a volume) {Lam : ℝ}
    (hbd : ∀ x, ‖matrixBilinearForm (a x)‖ ≤ Lam) {K : ℝ≥0∞}
    (hD : ∀ {h : E → ℝ}, MemLp h q volume → (∀ᵐ x, x ∉ ball y₀ t ∩ H → h x = 0) →
      ∃ F : E → E, MemLp F p volume ∧ eLpNorm F p volume ≤ K * eLpNorm h q volume ∧
        ∀ φ : 𝓓(H, ℝ), ∫ x, h x * φ x = ∫ x, ⟪F x, ∇ (φ : E → ℝ) x⟫_ℝ)
    (u : W1p volume Ω 2) {G : E → E}
    (hu : ∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
      ∫ x in Ω, ⟪G x, ∇ (φ : E → ℝ) x⟫_ℝ)
    (hu0 : ∀ χ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
      tsupport χ ⊆ ball y₀ (2 * R) → ∃ v : W1p0 volume Ω 2,
        W1p.value (v : W1p volume Ω 2) =ᵐ[volume.restrict Ω] fun x => χ x * W1p.value u x)
    (hv : MemLp (W1p.value u) p (volume.restrict ((Ω : Set E) ∩ ball y₀ t)))
    (hg : MemLp (W1p.gradient u) p (volume.restrict ((Ω : Set E) ∩ ball y₀ t)))
    (hG : MemLp G p (volume.restrict ((Ω : Set E) ∩ ball y₀ t)))
    {ζ : E → ℝ} (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ) (hts : tsupport ζ ⊆ ball y₀ t)
    (hζ1 : ∀ x, |ζ x| ≤ 1) {L : ℝ} (hgradL : ∀ x, ‖∇ ζ x‖ ≤ L) :
    ∃ w : W1p volume (⊤ : Opens E) 2, ∃ F : E → E,
      (∀ᵐ x, x ∉ H → W1p.value w x = 0) ∧
      (∀ᵐ x, W1p.gradient w x = ((Ω : Set E) ∩ ball y₀ t).indicator
        (fun y => ζ y • W1p.gradient u y + W1p.value u y • ∇ ζ y) x) ∧
      MemLp (W1p.gradient w : E → E) p volume ∧ MemLp F p volume ∧
      (∀ φ : 𝓓(H, ℝ), energyFormH1 a 0 0 (W1p.restrictL (le_top : H ≤ ⊤) w)
        (W1p.ofTestFunctionₗ volume H 2 φ) = ∫ x in H, ⟪F x, ∇ (φ : E → ℝ) x⟫_ℝ) ∧
      eLpNorm F p volume ≤ eLpNorm G p (volume.restrict ((Ω : Set E) ∩ ball y₀ t)) +
          ENNReal.ofReal (Lam * L) *
            eLpNorm (W1p.value u) p (volume.restrict ((Ω : Set E) ∩ ball y₀ t)) +
        K * (ENNReal.ofReal L * eLpNorm G q (volume.restrict ((Ω : Set E) ∩ ball y₀ t)) +
          ENNReal.ofReal (Lam * L) *
            eLpNorm (W1p.gradient u) q (volume.restrict ((Ω : Set E) ∩ ball y₀ t))) := by
  -- Inside `B(y₀, t)`, `Ω` is the half-space.
  have hΩt : (Ω : Set E) ∩ ball y₀ t = (H : Set E) ∩ ball y₀ t := by
    simpa only [inter_assoc, inter_eq_right.2 (ball_subset_ball ht)] using
      congrArg (· ∩ ball y₀ t) hΩ
  obtain ⟨w, hw0, -, hw⟩ := exists_extendByZero_cutoff_of_inter_ball_subset
    (inter_eq_inter_iff_right.1 hΩt).2 ht u hu0 hζ hζc hts
  have hgζ := ContDiff.continuous_gradient hζ (by simp)
  have hΩm : MeasurableSet (Ω : Set E) := Ω.isOpen.measurableSet
  set V : Set E := (Ω : Set E) ∩ ball y₀ t
  have hVm : MeasurableSet V := hΩm.inter measurableSet_ball
  have : IsFiniteMeasure (volume.restrict V) :=
    isFiniteMeasure_restrict.2 ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne
  have hVH : V ⊆ (H : Set E) := fun x hx => (inter_eq_inter_iff_right.1 hΩt).2 hx
  -- The equation of `w` in pure divergence form.
  have heq := energyFormH1_cutoff_eq_of_inter_ball_eq hΩt ha hbd (hG.mono_exponent hp2) hu hζ
    hζc hts hw
  set G₁ := V.indicator fun y =>
    ζ y • G y + W1p.value u y • toEuclideanCLM (𝕜 := ℝ) (a y) (∇ ζ y)
  set h := V.indicator fun y =>
    ⟪G y, ∇ ζ y⟫_ℝ - matrixBilinearForm (a y) (∇ ζ y) (W1p.gradient u y)
  have hG₁le := eLpNorm_indicator_smul_add_smul_toEuclideanCLM_le (p := p) ha hbd hVm
    hζ.continuous hζ1 hgζ hgradL hG.aestronglyMeasurable hv.aestronglyMeasurable
  have hhle := eLpNorm_indicator_inner_sub_matrixBilinearForm_le (q := q) ha hbd hVm hgζ hgradL
    hG.aestronglyMeasurable hg.aestronglyMeasurable
  have hG₁ : MemLp G₁ p volume := memLp_indicator_smul_add_smul_toEuclideanCLM ha hbd hVm
    hζ.continuous hζ1 hgζ hgradL hG hv
  have hh : MemLp h q volume := memLp_indicator_inner_sub_matrixBilinearForm ha hbd hVm hgζ hgradL
    (hG.mono_exponent hqp) (hg.mono_exponent hqp)
  obtain ⟨Fh, hFh, hFhle, hFhφ⟩ := hD hh
    (ae_of_all _ fun x hx => indicator_of_notMem (fun (hxV : x ∈ V) => hx ⟨hxV.2, hVH hxV⟩) _)
  have hweq : ∀ φ : 𝓓(H, ℝ), energyFormH1 a 0 0 (W1p.restrictL (le_top : H ≤ ⊤) w)
      (W1p.ofTestFunctionₗ volume H 2 φ) = ∫ x in H, ⟪(G₁ + Fh) x, ∇ (φ : E → ℝ) x⟫_ℝ := by
    intro φ
    rw [heq φ, setIntegral_inner_add_mul_eq hVm hG₁ hh hFh φ (hFhφ φ)]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
    rw [gradient_of_notMem_tsupport (fun h => hx (φ.tsupport_subset h)), inner_zero_right]
  have hwp : MemLp (W1p.gradient w : E → E) p volume :=
    memLp_of_ae_eq_indicator_cutoff hVm u hv hg hζ hζ1 hgradL 0 (by simpa only [sub_zero] using hw)
  refine ⟨w, G₁ + Fh, hw0, hw, hwp, hG₁.add hFh, hweq, ?_⟩
  exact (eLpNorm_add_le Fact.out).trans (add_le_add hG₁le (hFhle.trans (by gcongr)))

end Cutoff

/-! ### The step between concentric half-balls -/

section Step

/-- **The step between concentric half-balls.** Let `2 < p < ∞` and `1 < q ≤ p` with
`δ = 1/q - 1/p < 1/(n + 1)`. There are `C` and `δ₀ > 0` such that, for coefficients of mean
oscillation at most `δ₀` below the radius `r₀`, every local weak solution `u` of
`-div(a ∇u) = -div G` in `Ω` vanishing on the flat boundary portion `∂Ω ∩ B(y₀, 2R)`, with
`Ω ∩ B(y₀, 2R) = H ∩ B(y₀, 2R)`, `y₀` on the boundary hyperplane of `H`, `4 R ≤ r₀` and
`u`, `∇u`, `G ∈ Lᵖ(Ω ∩ B_R)`, satisfies for `R/2 ≤ s < t ≤ R`, with `g = 1_Ω ∇u`,

`‖g‖_{Lᵖ(B_s)} ≤ C ((1 + t/(t - s)) ‖G‖_{Lᵖ(Ω ∩ B_R)} + t/(t - s) |B_t|^(-δ) ‖g‖_{L^q(B_t)})`.

The lower-order term `(t - s)⁻¹ ‖u‖_{Lᵖ(Ω ∩ B_t)}` of the cutoff is absorbed into the last term by
the Sobolev–Poincaré inequality at the flat boundary portion,
`TauCeti.PDE.eLpNorm_value_inter_ball_le_of_inter_ball_subset`. -/
private theorem exists_eLpNorm_indicator_gradient_ball_le_step {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] (hp : 2 < p) (hp_top : p ≠ ⊤) (hq : 1 < q) (hqp : q ≤ p) {δ : ℝ}
    (hδ : q.toReal⁻¹ - p.toReal⁻¹ = δ) (hδn : δ < (finrank ℝ E : ℝ)⁻¹) (lam Lam : ℝ) :
    ∃ C : ℝ≥0, ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {r₀ : ℝ},
        AEStronglyMeasurable a volume → (∀ x, ‖matrixBilinearForm (a x)‖ ≤ Lam) →
        (∀ (c : E) (r : ℝ), 0 < r → r ≤ r₀ →
          ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
            UniformlyEllipticOn (ball c r) (fun _ => A) lam Lam ∧
              ⨍ x in ball c r, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ δ₀) →
        ∀ {Ω H : Opens E} {ν y₀ : E} {c₀ R : ℝ}, ν ≠ 0 → (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) →
          ⟪y₀, ν⟫_ℝ = c₀ → 4 * R ≤ r₀ →
          (Ω : Set E) ∩ ball y₀ (2 * R) = (H : Set E) ∩ ball y₀ (2 * R) →
        ∀ (u : W1p volume Ω 2) (G : E → E),
          (∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
            ∫ x in Ω, ⟪G x, ∇ (φ : E → ℝ) x⟫_ℝ) →
          (∀ χ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
            tsupport χ ⊆ ball y₀ (2 * R) → ∃ v : W1p0 volume Ω 2,
              W1p.value (v : W1p volume Ω 2) =ᵐ[volume.restrict Ω]
                fun x => χ x * W1p.value u x) →
          MemLp (W1p.value u) p (volume.restrict ((Ω : Set E) ∩ ball y₀ R)) →
          MemLp (W1p.gradient u) p (volume.restrict ((Ω : Set E) ∩ ball y₀ R)) →
          MemLp G p (volume.restrict ((Ω : Set E) ∩ ball y₀ R)) →
          ∀ {s t : ℝ}, R / 2 ≤ s → s < t → t ≤ R →
            eLpNorm ((Ω : Set E).indicator (W1p.gradient u : E → E)) p
                (volume.restrict (ball y₀ s)) ≤
              C * ((1 + ENNReal.ofReal (t / (t - s))) *
                  eLpNorm G p (volume.restrict ((Ω : Set E) ∩ ball y₀ R)) +
                ENNReal.ofReal (t / (t - s)) * volume (ball y₀ t) ^ (-δ) *
                  eLpNorm ((Ω : Set E).indicator (W1p.gradient u : E → E)) q
                    (volume.restrict (ball y₀ t))) := by
  obtain ⟨CW, δ₀, hδ₀, hW⟩ :=
    exists_eLpNorm_gradient_le_of_setAverage_le_of_gradient_eq_zero_of_halfSpace (n := n) hp
      hp_top lam Lam
  obtain ⟨CD, hD⟩ := exists_memLp_forall_integral_mul_eq_integral_inner_gradient_of_halfSpace
    (μ := (volume : Measure E)) hq hqp hp_top hδ hδn
  obtain ⟨c₁, hc₁, hcut⟩ := exists_forall_contDiff_cutoff_ball («E» := E)
  set K : ℝ := 3 * sobolevPoincareConst (finrank ℝ E) δ
  have hK : 0 ≤ K := mul_nonneg zero_le_three (sobolevPoincareConst_nonneg hδn)
  refine ⟨CW * (1 + c₁.toNNReal * CD + ((c₁ * Lam * K).toNNReal + CD * (c₁ * Lam).toNNReal)),
    δ₀, hδ₀, fun {a r₀} ha hbd hosc {Ω H ν y₀ c₀ R} hν hH hy₀ hRr₀ hΩ u G hu hu0 hv hg hG
      {s t} hs hst htR => ?_⟩
  have hLam : 0 ≤ Lam := (ContinuousLinearMap.opNorm_nonneg _).trans (hbd 0)
  obtain ⟨hs0, ht⟩ : 0 < s ∧ 0 < t := ⟨by linarith, by linarith⟩
  -- A cutoff between `B_s` and `B_t`.
  obtain ⟨ζ, hζ, hζc, hζr, hζ1, htsb, hgrad⟩ := hcut y₀ hs0.le hst
  have hζabs (x : E) : |ζ x| ≤ 1 :=
    abs_le.2 ⟨by linarith [(hζr (mem_range_self x)).1], (hζr (mem_range_self x)).2⟩
  set V : Set E := (Ω : Set E) ∩ ball y₀ t
  have hle : volume.restrict V ≤ volume.restrict ((Ω : Set E) ∩ ball y₀ R) :=
    Measure.restrict_mono (inter_subset_inter_right _ (ball_subset_ball htR)) le_rfl
  obtain ⟨w, F, hw0, hwV, hwp, hF, hweq, hFle⟩ := exists_halfSpace_cutoff hp.le hqp hΩ
    (by linarith) ha hbd (K := CD * ENNReal.ofReal t * volume (ball y₀ t) ^ (-δ))
    (fun hh hsupp => hD hν hH hy₀ ht hh hsupp) u hu hu0 (hv.mono_measure hle)
    (hg.mono_measure hle) (hG.mono_measure hle) hζ hζc htsb hζabs hgrad
  -- The half-space estimate applies to `w`.
  have hw0' : ∀ᵐ x, x ∉ ball y₀ (r₀ / 4) → W1p.gradient w x = 0 := by
    filter_upwards [hwV] with x hx hxr
    rw [hx, indicator_of_notMem fun (h : x ∈ V) => hxr (ball_subset_ball (by linarith) h.2)]
  have hmain := hW hν hH ha hbd hosc y₀ w F hw0' hw0 hweq hwp (hF.restrict _)
  -- Where the cutoff is `1`, `∇w = ∇u`.
  have hlow := eLpNorm_indicator_le_of_ae_eq_indicator_cutoff (p := p) (S := (Ω : Set E))
    (V := (Ω : Set E) ∩ ball y₀ t) (by rw [inter_assoc, inter_eq_right.2 (ball_subset_ball hst.le)])
    u hζ1 0 (by simpa only [sub_zero] using hwV)
  -- Hölder's inequality for `G` on `V`, and the norms of `g = 1_Ω ∇u` on balls.
  have hHol := hδ ▸ eLpNorm_restrict_le_mul_measure_rpow_of_subset hqp
    (inter_subset_right : V ⊆ ball y₀ t) (hG.mono_measure hle).aestronglyMeasurable
  have hεε' : volume (ball y₀ t) ^ (-δ) * volume (ball y₀ t) ^ δ = 1 := by
    rw [← ENNReal.rpow_add _ _ (measure_ball_pos volume y₀ ht).ne' measure_ball_lt_top.ne,
      neg_add_cancel, ENNReal.rpow_zero]
  -- The Sobolev–Poincaré inequality at the flat boundary portion bounds the lower-order term.
  have hSP := eLpNorm_value_inter_ball_le_of_inter_ball_subset hp_top hqp hδ hδn hν
    (fun x hx => (hH x).1 hx) hy₀ ht (by linarith) (hΩ.subset.trans inter_subset_left) u hu0
    (hv.mono_measure hle) (hg.mono_measure hle)
  rw [eLpNorm_indicator_restrict_eq_eLpNorm_restrict_inter Ω.isOpen.measurableSet (ball y₀ t) _ q]
  calc eLpNorm ((Ω : Set E).indicator (W1p.gradient u : E → E)) p (volume.restrict (ball y₀ s))
      ≤ CW * eLpNorm F p volume := (hlow.trans hmain).trans
        (mul_le_mul_right (eLpNorm_mono_measure _ Measure.restrict_le_self) _)
    _ ≤ _ := (mul_le_mul_right hFle _).trans
        (Internal.mul_add_add_le_mul_one_add_ofReal_div_sub_mul_add_ofReal_div_sub_mul
          hc₁ hLam hK hs0 hst (eLpNorm_mono_measure _ hle) hεε' hSP hHol)

end Step

/-! ### The estimate near a flat boundary portion -/

/-- **The `W^{1,p}` estimate near a flat boundary portion for coefficients of small mean oscillation
below a radius.** Let `2 < p < ∞` and `0 < λ ≤ Λ`. There are constants `C` and `δ > 0`, depending
only on `n`, `p`, `λ` and `Λ`, with the following property. Let `a` be a measurable coefficient
matrix on `ℝ^{n+1}`, bounded by `Λ`, such that on every ball `B` of radius at most `r₀` some
constant matrix `A`, uniformly elliptic with constants `λ, Λ`, has mean deviation
`⨍_B ‖a - A‖ ≤ δ` from `a`. Let `H = {x | c₀ < ⟪x, ν⟫}` with `ν ≠ 0`, let `y₀` lie on its
boundary hyperplane, and let `Ω` be open with `Ω ∩ B(y₀, 2R) = H ∩ B(y₀, 2R)`, `4 R ≤ r₀`. Let
`u ∈ H¹(Ω)` solve `-∂ᵢ(aⁱʲ ∂ⱼu) = -div G` weakly in `Ω`, tested against test functions, and vanish
on the flat boundary portion: `χ u ∈ H¹₀(Ω)` for every smooth `χ` compactly supported in
`B(y₀, 2R)`. If `u`, `∇u` and `G` lie in `Lᵖ(Ω ∩ B(y₀, R))`, then

`‖∇u‖_{Lᵖ(Ω ∩ B(y₀, R/2))} ≤`
`  C (‖G‖_{Lᵖ(Ω ∩ B(y₀, R))} + |B(y₀, R)|^(1/p - 1/2) ‖∇u‖_{L²(Ω ∩ B(y₀, R))})`.

No norm of `u` itself enters the right-hand side, only that of its gradient in `L²`. The
coefficients need be neither symmetric nor continuous, and no invariance under the reflection
in the boundary hyperplane is assumed. Nothing is assumed about the rest of `∂Ω`. This is the
boundary counterpart of the interior estimate
`TauCeti.PDE.exists_eLpNorm_gradient_ball_le_eLpNorm_two_of_setAverage_le`. -/
theorem exists_eLpNorm_gradient_inter_ball_le_of_setAverage_le {p : ℝ≥0∞} (hp : 2 < p)
    (hp_top : p ≠ ⊤) (lam Lam : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {r₀ : ℝ},
        AEStronglyMeasurable a volume → (∀ x, ‖matrixBilinearForm (a x)‖ ≤ Lam) →
        (∀ (c : E) (r : ℝ), 0 < r → r ≤ r₀ →
          ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
            UniformlyEllipticOn (ball c r) (fun _ => A) lam Lam ∧
              ⨍ x in ball c r, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ δ) →
        ∀ {Ω H : Opens E} {ν y₀ : E} {c₀ R : ℝ}, ν ≠ 0 → (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) →
          ⟪y₀, ν⟫_ℝ = c₀ → 0 < R → 4 * R ≤ r₀ →
          (Ω : Set E) ∩ ball y₀ (2 * R) = (H : Set E) ∩ ball y₀ (2 * R) →
        ∀ (u : W1p volume Ω 2) (G : E → E),
          (∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
            ∫ x in Ω, ⟪G x, ∇ (φ : E → ℝ) x⟫_ℝ) →
          (∀ χ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
            tsupport χ ⊆ ball y₀ (2 * R) → ∃ v : W1p0 volume Ω 2,
              W1p.value (v : W1p volume Ω 2) =ᵐ[volume.restrict Ω]
                fun x => χ x * W1p.value u x) →
          MemLp (W1p.value u) p (volume.restrict ((Ω : Set E) ∩ ball y₀ R)) →
          MemLp (W1p.gradient u) p (volume.restrict ((Ω : Set E) ∩ ball y₀ R)) →
          MemLp G p (volume.restrict ((Ω : Set E) ∩ ball y₀ R)) →
          eLpNorm (W1p.gradient u) p (volume.restrict ((Ω : Set E) ∩ ball y₀ (R / 2))) ≤
            C * (eLpNorm G p (volume.restrict ((Ω : Set E) ∩ ball y₀ R)) +
              volume (ball y₀ R) ^ (p.toReal⁻¹ - 2⁻¹) *
                eLpNorm (W1p.gradient u) 2 (volume.restrict ((Ω : Set E) ∩ ball y₀ R))) := by
  have : Fact (1 ≤ p) := ⟨one_le_two.trans hp.le⟩
  set d := finrank ℝ E
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast finrank_pos
  set θ : ℝ := ((d : ℝ) + 1)⁻¹
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  -- The exponent `q` with `1/q = θ/2 + (1 - θ)/p` lies in `[2, p]`.
  obtain ⟨q, hqinv, hq2p, hqδ, hδθ⟩ :=
    exists_inv_eq_and_mem_Icc_two_of_two_lt hp hθ0 hθ1
  have hq1 : 1 < q := ENNReal.one_lt_two.trans_le hq2p.1
  have : Fact (1 ≤ q) := ⟨hq1.le⟩
  have hδn : θ * (2⁻¹ - p.toReal⁻¹) < (d : ℝ)⁻¹ :=
    hδθ.trans (inv_strictAnti₀ (by positivity) (by linarith))
  obtain ⟨Cs, δ₀, hδ₀, hstep⟩ :=
    exists_eLpNorm_indicator_gradient_ball_le_step (n := n) hp hp_top hq1 hq2p.2 hqδ hδn lam Lam
  obtain ⟨C, habs⟩ := exists_eLpNorm_ball_half_le_of_forall_eLpNorm_ball_le (F := E)
    (volume : Measure E) hp hθ0 hθ1 hqinv Cs
  refine ⟨C, δ₀, hδ₀, fun {a r₀} ha hbd hosc {Ω H ν y₀ c₀ R} hν hH hy₀ hR hRr₀ hΩ u G hu hu0 hv hg
    hG => ?_⟩
  have hΩm : MeasurableSet (Ω : Set E) := Ω.isOpen.measurableSet
  have hgR : MemLp ((Ω : Set E).indicator (W1p.gradient u : E → E)) p
      (volume.restrict (ball y₀ R)) :=
    memLp_indicator_of_memLp_restrict_inter hΩm (by rwa [inter_comm] at hg)
  have h := habs hR hgR hG.eLpNorm_ne_top
    (fun hs hst htR => hstep ha hbd hosc hν hH hy₀ hRr₀ hΩ u G hu hu0 hv hg hG hs hst htR)
  rwa [eLpNorm_indicator_restrict_eq_eLpNorm_restrict_inter hΩm,
    eLpNorm_indicator_restrict_eq_eLpNorm_restrict_inter hΩm] at h

/-- **The `W^{1,p}` estimate near a flat boundary portion for coefficients of small mean oscillation
below a radius, normalized by the ellipticity constant.** Let `2 < p < ∞` and fix `ratio`. There
are constants `C` and `δ > 0`, depending only on `n`, `p` and `ratio`, with the following property.
Let `a` be a measurable coefficient matrix on `ℝ^{n+1}`, bounded by `Λ ≤ ratio · λ`, such that on
every ball `B` of radius at most `r₀` some constant matrix `A`, uniformly elliptic with constants
`λ, Λ`, has mean deviation `⨍_B ‖a - A‖ ≤ δ λ` from `a`. Let `H = {x | c₀ < ⟪x, ν⟫}` with `ν ≠ 0`,
let `y₀` lie on its boundary hyperplane, and let `Ω` be open with
`Ω ∩ B(y₀, 2R) = H ∩ B(y₀, 2R)`, `4 R ≤ r₀`. Let `u ∈ H¹(Ω)` solve `-∂ᵢ(aⁱʲ ∂ⱼu) = -div G`
weakly in `Ω`, tested against test functions, and vanish on the flat boundary portion:
`χ u ∈ H¹₀(Ω)` for every smooth `χ` compactly supported in `B(y₀, 2R)`. If `u`, `∇u` and `G` lie
in `Lᵖ(Ω ∩ B(y₀, R))`, then

`‖∇u‖_{Lᵖ(Ω ∩ B(y₀, R/2))} ≤`
`  C (‖G‖_{Lᵖ(Ω ∩ B(y₀, R))} / λ + |B(y₀, R)|^(1/p - 1/2) ‖∇u‖_{L²(Ω ∩ B(y₀, R))})`.

Compare `TauCeti.PDE.exists_eLpNorm_gradient_inter_ball_le_of_setAverage_le`, whose constant and
threshold depend on `λ` and `Λ` separately. -/
theorem exists_eLpNorm_gradient_inter_ball_le_of_setAverage_le_of_le_mul {p : ℝ≥0∞} (hp : 2 < p)
    (hp_top : p ≠ ⊤) (ratio : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {r₀ lam Lam : ℝ},
        AEStronglyMeasurable a volume → (∀ x, ‖matrixBilinearForm (a x)‖ ≤ Lam) →
        Lam ≤ ratio * lam →
        (∀ (c : E) (r : ℝ), 0 < r → r ≤ r₀ →
          ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
            UniformlyEllipticOn (ball c r) (fun _ => A) lam Lam ∧
              ⨍ x in ball c r, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ δ * lam) →
        ∀ {Ω H : Opens E} {ν y₀ : E} {c₀ R : ℝ}, ν ≠ 0 → (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) →
          ⟪y₀, ν⟫_ℝ = c₀ → 0 < R → 4 * R ≤ r₀ →
          (Ω : Set E) ∩ ball y₀ (2 * R) = (H : Set E) ∩ ball y₀ (2 * R) →
        ∀ (u : W1p volume Ω 2) (G : E → E),
          (∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
            ∫ x in Ω, ⟪G x, ∇ (φ : E → ℝ) x⟫_ℝ) →
          (∀ χ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
            tsupport χ ⊆ ball y₀ (2 * R) → ∃ v : W1p0 volume Ω 2,
              W1p.value (v : W1p volume Ω 2) =ᵐ[volume.restrict Ω]
                fun x => χ x * W1p.value u x) →
          MemLp (W1p.value u) p (volume.restrict ((Ω : Set E) ∩ ball y₀ R)) →
          MemLp (W1p.gradient u) p (volume.restrict ((Ω : Set E) ∩ ball y₀ R)) →
          MemLp G p (volume.restrict ((Ω : Set E) ∩ ball y₀ R)) →
          eLpNorm (W1p.gradient u) p (volume.restrict ((Ω : Set E) ∩ ball y₀ (R / 2))) ≤
            C * (ENNReal.ofReal lam⁻¹ *
                eLpNorm G p (volume.restrict ((Ω : Set E) ∩ ball y₀ R)) +
              volume (ball y₀ R) ^ (p.toReal⁻¹ - 2⁻¹) *
                eLpNorm (W1p.gradient u) 2 (volume.restrict ((Ω : Set E) ∩ ball y₀ R))) := by
  obtain ⟨C, δ, hδ, h⟩ :=
    exists_eLpNorm_gradient_inter_ball_le_of_setAverage_le (n := n) hp hp_top 1 ratio
  refine ⟨C, δ, hδ, fun {a r₀ lam Lam} ham hbd hratio hosc {Ω H ν y₀ c₀ R} hν hH hy₀ hR hRr₀ hΩ
    u G hu hu0 hv hg hG => ?_⟩
  -- `λ > 0`: a frozen matrix exists on a ball of radius `r₀ ≥ 4 R > 0`.
  obtain ⟨A, hA, -⟩ := hosc y₀ r₀ (by linarith) le_rfl
  have hlam := hA.pos
  -- The estimate at the constants `1, ratio`, applied to `λ⁻¹ a` and `λ⁻¹ G`.
  have key := h (ham.const_smul lam⁻¹)
    (fun x => norm_matrixBilinearForm_inv_smul_le_of_le_mul hlam ((hbd x).trans hratio))
    (fun c r hr hrr₀ => (hosc c r hr hrr₀).imp' (lam⁻¹ • ·) fun _ =>
      uniformlyEllipticOn_inv_smul_and_setAverage_le_of_le_mul hratio)
    hν hH hy₀ hR hRr₀ hΩ u (lam⁻¹ • G)
    (fun φ => by
      simpa only [smul_zero] using
        energyFormH1_smul_coefficients_eq_integral_inner_of_eq lam⁻¹ (hu φ))
    hu0 hv hg (hG.const_smul lam⁻¹)
  rwa [eLpNorm_const_smul, Real.eNorm_of_nonneg (inv_nonneg.2 hlam.le)] at key

end PDE

end TauCeti
