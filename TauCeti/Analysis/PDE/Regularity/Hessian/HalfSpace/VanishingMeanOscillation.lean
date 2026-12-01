/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Hessian.HalfSpace.SmallMeanOscillation
public import TauCeti.Analysis.PDE.Regularity.Hessian.VanishingMeanOscillation.Basic
import TauCeti.Analysis.Sobolev.W1p.Localization
import TauCeti.Analysis.Sobolev.Wkp.Exponent
import TauCeti.Analysis.Sobolev.Wkp.Interpolation
import TauCeti.Analysis.Sobolev.Wkp.Extension
import TauCeti.Analysis.Sobolev.Wkp.Leibniz
import TauCeti.Analysis.Sobolev.Wkp.Chain
import TauCeti.Analysis.PDE.Ellipticity.Integral
import TauCeti.Analysis.PDE.Ellipticity.OperatorNorm
import TauCeti.Analysis.Matrix.Contraction.LpNorm
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import TauCeti.MeasureTheory.Function.LpSeminorm.Ball
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.MeasureTheory.Measure.Haar.HalfSpace

/-!
# The `W^{2,p}` estimate near a flat boundary portion for VMO coefficients

Let `a` be a coefficient matrix on `ℝ^{n+1}`, neither symmetric nor continuous in general, let
`H = {x | c₀ < ⟪x, ν⟫}` be a half-space, and let `Ω` be an open set which agrees with `H` inside a
ball `B_R = B(x₀, R)`, so that inside `B_R` the boundary of `Ω` is the hyperplane `∂H`. Let
`u ∈ W^{2,p}(Ω)`, `2 < p < ∞`, vanish on this flat boundary portion and be a strong solution of the
non-divergence-form equation

`∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu = f` almost everywhere on `Ω ∩ B_R`.

Suppose that `a` is uniformly elliptic with constants `0 < λ ≤ Λ` on `B(x₀, 2 R)` and that its VMO
modulus at the scale `16 R` is at most `δ`, in the operator norm of `a(x)` acting on Euclidean
space. This file proves the local estimate up to the flat boundary portion

`‖D²u‖_{Lᵖ(Ω ∩ B_{R/2})} ≤ C (‖f‖_{Lᵖ(Ω ∩ B_R)} + R⁻¹ ‖∇u‖_{Lᵖ(Ω ∩ B_R)} + R⁻² ‖u‖_{Lᵖ(Ω ∩ B_R)})`,

with `C` and the threshold `δ` depending only on `n`, `p`, `λ` and `Λ`
(`TauCeti.PDE.exists_lpNorm_iteratedGradient_inter_ball_le_of_vmoModulus_le`). For coefficients
of vanishing mean oscillation the threshold is reached below a radius `r₀`, and the estimate holds
on every such ball of radius `R ≤ r₀`
(`TauCeti.PDE.exists_lpNorm_iteratedGradient_inter_ball_le_of_memVMO`).

It is the boundary counterpart of the interior estimate
`TauCeti.PDE.exists_mul_lpNorm_iteratedGradient_ball_le_of_vmoModulus_le`. Together they are the
local ingredients for a global `W^{2,p}` estimate for the Dirichlet problem with coefficients of
vanishing mean oscillation on a domain whose boundary is flattened in charts, where the gradient
term would be absorbed by an interpolation inequality; this is why it is kept on the right here.

With bounded lower-order terms, `tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u = f`, and for a coefficient field `A`
of vanishing mean oscillation, elliptic on an open set `U` in which `Ω` agrees with the half-space,
the same holds on every compact `K ⊆ U` in the form
`‖D²u‖_{Lᵖ(Ω ∩ K)} ≤ C (‖f‖_{Lᵖ(Ω)} + ‖∇u‖_{Lᵖ(Ω)} + ‖u‖_{Lᵖ(Ω)})`
(`TauCeti.PDE.exists_lpNorm_iteratedGradient_le_of_memVMO_of_inter_eq`): the lower-order terms
move to the right-hand side, and finitely many balls of a radius below `r₀` cover `K`. This is the
form in which the estimate is transported along a chart flattening a curved boundary. On a ball
`B(x, ρ) ⊆ Ω`, which lies inside a half-space and meets no boundary of `Ω`, it gives the interior
estimate `‖D²u‖_{Lᵖ(K)} ≤ C (‖f‖_{Lᵖ(Ω)} + ‖∇u‖_{Lᵖ(Ω)} + ‖u‖_{Lᵖ(Ω)})` on every compact
`K ⊆ B(x, ρ)`, for every `u ∈ W^{2,p}(Ω)` solving the equation
(`TauCeti.PDE.exists_lpNorm_iteratedGradient_le_of_memVMO_of_ball_subset`).

On the whole half-space the ball estimates combine into a global one: every `u ∈ W^{2,p}(H)` whose
first-order part lies in `W^{1,p}_0(H)` and which solves `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu = f ∈ Lᵖ(H)` almost
everywhere on `H` satisfies

`‖D²u‖_{Lᵖ(H)} ≤ C (‖f‖_{Lᵖ(H)} + r₀⁻² ‖u‖_{Lᵖ(H)})`,

with `C` depending only on `n`, `p`, `λ` and `Λ`, and `r₀` the radius above
(`TauCeti.PDE.exists_norm_iteratedGradient_le_of_memVMO_of_inner_lt`). The ball estimates are
summed over all centres (`TauCeti.eLpNorm_le_of_ae_eLpNorm_restrict_ball_le_add`), and the
gradient term is absorbed by the interpolation inequality on a half-space
(`TauCeti.Wkp.norm_iteratedGradient_lowerOrder_le_of_inner_lt`). This is the half-space
counterpart of the whole-space estimate
`TauCeti.PDE.exists_norm_iteratedGradient_le_of_sum_mul_inner_eq_of_memVMO`, the form to which
Agmon's device of an extra variable applies in the whole-space estimate with a zero-order shift,
`TauCeti.PDE.exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_sum_mul_inner_sub_mul_eq_of_memVMO`.

## The argument

* **Extension of the coefficients.** As in the interior, the coefficients are replaced by a
  uniformly elliptic field which agrees with `a` on `B_R` and has small mean oscillation on every
  ball (`TauCeti.PDE.exists_eqOn_ball_and_forall_setAverage_matrixBilinearForm_sub_le`). On a ball
  centred in the closed half-space, `H` carries at least half of the ball's measure, so the mean
  deviation on the half-ball is at most twice that on the ball.
* **Localization.** For a cutoff `ζ` between `B_{R/2}` and `B_{3R/4}`, the product `ζ u` has zero
  boundary values on `Ω` and vanishes off a compact subset of `B_R`, so its extension by zero lies
  in `W^{2,2}(H)` with first-order part in `H¹₀(H)`. Its Hessian is `ζ D²u + T` with the Leibniz
  remainder `T = ∇ζ ⊗ ∇u + ∇u ⊗ ∇ζ + u D²ζ`, and it solves the equation on `H` with the extended
  coefficients and right side the extension by zero of `ζ f + ∑ᵢⱼ aᵢⱼ Tᵢⱼ`.
* **The half-space estimate.** The `W^{2,p}` estimate up to a flat boundary for coefficients of
  small mean oscillation (`TauCeti.PDE.exists_eLpNorm_iteratedGradient_le_of_setAverage_inter_le`)
  bounds `D²(ζ u)` by that right side, and `ζ D²u = D²(ζ u) - T`. The range `2 < p < ∞` is that of
  the half-space estimate.

## References

* N. V. Krylov, *Parabolic and elliptic equations with VMO coefficients*, Comm. Partial
  Differential Equations **32** (2007), 453–475.
* F. Chiarenza, M. Frasca, P. Longo, *`W^{2,p}`-solvability of the Dirichlet problem for
  nondivergence elliptic equations with VMO coefficients*, Trans. Amer. Math. Soc. **336** (1993),
  841–853.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Lemma 9.12 and the proof of Theorem 9.13 (the localization near a flat boundary portion).
-/

public section

noncomputable section

open InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Gradient ContDiff

namespace TauCeti

namespace PDE

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-- **From `W^{2,p}(Ω)` to `W^{2,2}(H)` near a flat boundary portion.** Let `Ω ∩ B = H ∩ B` for a
ball `B`, let `2 ≤ p`, and let `w ∈ W^{2,p}(Ω)`, with first-order part in `W^{1,p}_0(Ω)`, vanish
off a compact set `K ⊆ B`. Then some `W ∈ W^{2,2}(H)`, with first-order part in `H¹₀(H)`, has weak
Hessian the extension by zero of `D²w` from `Ω ∩ B`. -/
private theorem exists_wkp_two_of_inter_ball_eq {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 ≤ p)
    {Omega H : Opens E} {x₀ : E} {R : ℝ}
    (hΩH : (Omega : Set E) ∩ ball x₀ R = (H : Set E) ∩ ball x₀ R)
    {K : Set E} (hK : IsCompact K) (hKB : K ⊆ ball x₀ R) {w : Wkp volume Omega p 2}
    (hw0 : Wkp.firstOrder 1 w ∈ w1p0Submodule volume Omega p)
    (hwK : ∀ᵐ x ∂volume.restrict (Omega : Set E), x ∉ K → Wkp.value 2 w x = 0) :
    ∃ W : Wkp volume H 2 2, Wkp.firstOrder 1 W ∈ w1p0Submodule volume H 2 ∧
      (Wkp.iteratedGradient 1 W : E → E →L[ℝ] E) =ᵐ[volume.restrict (H : Set E)]
        ((Omega : Set E) ∩ ball x₀ R).indicator
          (Wkp.iteratedGradient 1 w : E → E →L[ℝ] E) := by
  set B : Opens E := ⟨ball x₀ R, isOpen_ball⟩
  set V : Opens E := Omega ⊓ B
  have hBc : (B : Set E) = ball x₀ R := Opens.coe_mk
  have hVB : (V : Set E) = (Omega : Set E) ∩ ball x₀ R := by rw [Opens.coe_inf, hBc]
  have hVm : MeasurableSet (V : Set E) := V.isOpen.measurableSet
  have : IsFiniteMeasure (volume.restrict (V : Set E)) :=
    isFiniteMeasure_restrict.2 ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne
  -- Restrict `w` to `V = Ω ∩ B`, which has finite measure, and lower the exponent to `2`.
  set w₁ := Wkp.restrictL (inf_le_left : V ≤ Omega) 2 w
  set w₂ := Wkp.ofExponentLEL hp 2 w₁
  have hw₂ : (Wkp.value 2 w₂ : E → ℝ) =ᵐ[volume.restrict (V : Set E)] Wkp.value 2 w :=
    (Wkp.value_ofExponentLEL_ae hp 2 w₁).trans (Wkp.value_restrictL_ae _ 2 w)
  have hw₂K : ∀ᵐ x ∂volume.restrict (V : Set E), x ∉ K → Wkp.value 2 w₂ x = 0 := by
    filter_upwards [hw₂, ae_restrict_of_ae_restrict_of_subset inter_subset_left hwK] with x h1 h2
      hxK
    rw [h1, h2 hxK]
  -- The first-order part of `w₂` keeps zero boundary values.
  have hv₁ := W1p.restrictL_mem_w1p0Submodule_of_isCompact (V := B) hK hKB hw0
    (by simpa only [Wkp.value_firstOrder] using hwK)
  have hw₂0 : Wkp.firstOrder 1 w₂ ∈ w1p0Submodule volume V 2 := by
    refine Wkp.firstOrder_mem_w1p0Submodule_of_value_ae_eq
      (W1p.ofExponentLE_mem_w1p0Submodule hp hv₁) ?_
    rw [W1p.coeFn_value_ofExponentLE]
    filter_upwards [W1p.value_restrictL_ae (inf_le_left : V ≤ Omega) (Wkp.firstOrder 1 w), hw₂]
      with x h1 h2
    rw [h1, h2, Wkp.value_firstOrder]
  -- Extend `w₂` by zero from `V` to `H`: inside `B`, which contains `K`, `V` agrees with `H`.
  have hVH : (V : Set E) ∩ B = (H : Set E) ∩ B := by
    rw [hVB, hBc, inter_assoc, inter_self, hΩH]
  obtain ⟨W, hW0, -, hWD⟩ :=
    Wkp.exists_value_ae_eq_indicator_of_inter_eq_of_isCompact hVH hK hKB hw₂0 hw₂K
  refine ⟨W, hW0, ?_⟩
  -- The weak Hessian of `W` is the extension by zero of that of `w₂`, which is `D²w` on `V`.
  have hD₂ : (Wkp.iteratedGradient 1 w₂ : E → E →L[ℝ] E) =ᵐ[volume.restrict (V : Set E)]
      Wkp.iteratedGradient 1 w :=
    (Wkp.iteratedGradient_ae_eq_of_value_ae_eq 1 (Wkp.value_ofExponentLEL_ae hp 2 w₁)).trans
      (Wkp.iteratedGradient_restrictL_ae (inf_le_left : V ≤ Omega) 1 w)
  filter_upwards [hWD, ae_restrict_of_ae ((ae_restrict_iff' hVm).1 hD₂)] with x h1 h2
  rw [h1, ← hVB]
  by_cases hx : x ∈ (V : Set E)
  · rw [indicator_of_mem hx, indicator_of_mem hx, h2 hx]
  · rw [indicator_of_notMem hx, indicator_of_notMem hx]

/-- **Mean deviations on half-balls.** If the coefficient field `a`, uniformly elliptic everywhere,
deviates in mean by at most `δ` from a uniformly elliptic constant matrix on every ball, then on
every ball centred in the closed half-space `{c₀ ≤ ⟪x, ν⟫}` it deviates in mean by at most `2 δ`
from one on the part of the ball in `H = {c₀ < ⟪x, ν⟫}`, which carries at least half the ball's
measure. -/
private theorem forall_exists_setAverage_inter_le {lam Lam δ : ℝ}
    {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (ham : AEStronglyMeasurable a volume)
    (hell : UniformlyEllipticOn univ a lam Lam)
    (hosc : ∀ (c : E) (r : ℝ), 0 < r → ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
      UniformlyEllipticOn (ball c r) (fun _ => A) lam Lam ∧
        ⨍ x in ball c r, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ δ)
    {H : Opens E} {ν : E} {c₀ : ℝ} (hν : ν ≠ 0) (hH : ∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ)
    (c : E) (r : ℝ) (hc : c₀ ≤ ⟪c, ν⟫_ℝ) (hr : 0 < r) :
    ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
      UniformlyEllipticOn (ball c r) (fun _ => A) lam Lam ∧
        ⨍ x in ball c r ∩ H, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ 2 * δ := by
  obtain ⟨A, hA, hδ⟩ := hosc c r hr
  refine ⟨A, hA, ?_⟩
  have : IsFiniteMeasure (volume.restrict (ball c r)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  -- The deviation `‖a x - A‖` is bounded, hence integrable on the ball.
  have hint : IntegrableOn (fun x => ‖matrixBilinearForm (a x) - matrixBilinearForm A‖)
      (ball c r) := by
    have h := (((hell.mono_set (subset_univ (ball c r))).memLp_top_toEuclideanCLM measurableSet_ball
      ham.restrict).integrable le_top).sub (integrableOn_const (C :=
        Matrix.toEuclideanCLM (𝕜 := ℝ) A) measure_ball_lt_top.ne)
    simpa only [IntegrableOn, norm_matrixBilinearForm_sub_eq_norm_toEuclideanCLM_sub, Pi.sub_apply]
      using h.norm
  have hHs : (H : Set E) = {x | c₀ < ⟪x, ν⟫_ℝ} := Set.ext hH
  calc ⨍ x in ball c r ∩ H, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖
      ≤ 2 * ⨍ x in ball c r, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ := by
        rw [hHs]
        exact setAverage_ball_inter_setOf_lt_inner_le_two_mul hν hc
          (ae_of_all _ fun _ => ContinuousLinearMap.opNorm_nonneg _) hint
    _ ≤ 2 * δ := by gcongr

/-- **The half-space estimate near a flat boundary portion.** Let `2 < p < ∞`, let `a` be
uniformly elliptic everywhere with small mean oscillation on every ball, and let `Ω ∩ B = H ∩ B`
for a ball `B = B(x₀, R)` and the half-space `H`. Every `w ∈ W^{2,p}(Ω)`, with first-order part in
`W^{1,p}_0(Ω)`, which vanishes off a compact subset of `B` and solves `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼw = F` on
`Ω ∩ B` satisfies `‖D²w‖_{Lᵖ(Ω ∩ B)} ≤ C ‖F‖_{Lᵖ(Ω ∩ B)}`: extended by zero, `w` is a function on
`H` to which the half-space estimate for coefficients of small mean oscillation applies. -/
private theorem exists_lpNorm_iteratedGradient_inter_ball_le_of_setAverage_le {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 2 < p) (hp_top : p ≠ ⊤) (lam Lam : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ},
        AEStronglyMeasurable a volume → UniformlyEllipticOn univ a lam Lam →
        (∀ (c : E) (r : ℝ), 0 < r → ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
          UniformlyEllipticOn (ball c r) (fun _ => A) lam Lam ∧
            ⨍ x in ball c r, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ δ) →
      ∀ {H : Opens E} {ν : E} {c₀ : ℝ}, ν ≠ 0 → (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) →
      ∀ {Omega : Opens E} {x₀ : E} {R : ℝ},
        (Omega : Set E) ∩ ball x₀ R = (H : Set E) ∩ ball x₀ R →
      ∀ {K : Set E}, IsCompact K → K ⊆ ball x₀ R →
      ∀ (w : Wkp volume Omega p 2), Wkp.firstOrder 1 w ∈ w1p0Submodule volume Omega p →
        (∀ᵐ x ∂volume.restrict (Omega : Set E), x ∉ K → Wkp.value 2 w x = 0) →
      ∀ {F : E → ℝ}, MemLp F p (volume.restrict ((Omega : Set E) ∩ ball x₀ R)) →
        (∀ᵐ x ∂volume.restrict ((Omega : Set E) ∩ ball x₀ R),
          Matrix.contraction (a x) (Wkp.iteratedGradient 1 w x) = F x) →
        lpNorm (Wkp.iteratedGradient 1 w) p (volume.restrict ((Omega : Set E) ∩ ball x₀ R)) ≤
          C * lpNorm F p (volume.restrict ((Omega : Set E) ∩ ball x₀ R)) := by
  obtain ⟨C, δ, hδ, hSMO⟩ :=
    exists_eLpNorm_iteratedGradient_le_of_setAverage_inter_le (n := n) hp hp_top lam Lam
  refine ⟨C, δ / 2, half_pos hδ, fun {a} ham hell hosc {H ν c₀} hν hH {Omega x₀ R} hΩH
    {K} hK hKB w hw0 hwK {F} hF hwF => ?_⟩
  set S : Set E := (Omega : Set E) ∩ ball x₀ R with hSdef
  have hSm : MeasurableSet S := Omega.isOpen.measurableSet.inter measurableSet_ball
  have hSH : S ⊆ H := fun x hx => (hΩH ▸ hx : x ∈ (H : Set E) ∩ ball x₀ R).1
  obtain ⟨W, hW0, hWD⟩ := exists_wkp_two_of_inter_ball_eq hp.le hΩH hK hKB hw0 hwK
  -- Extended by zero, `w` solves the equation on `H` with right side `1_{Ω ∩ B} F`.
  have hWeq : ∀ᵐ x ∂volume.restrict (H : Set E), ∑ i, ∑ j, a x i j *
      ⟪Wkp.iteratedGradient 1 W x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ =
        S.indicator F x := by
    filter_upwards [hWD, ae_restrict_of_ae ((ae_restrict_iff' hSm).1 hwF)] with x h1 h2
    rw [← Matrix.contraction_apply, h1]
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx, indicator_of_mem hx, h2 hx]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, map_zero]
  have hD2p : MemLp (Wkp.iteratedGradient 1 W : E → E →L[ℝ] E) p (volume.restrict H) :=
    (((memLp_indicator_iff_restrict hSm.nullMeasurableSet).2 ((Lp.memLp
      (Wkp.iteratedGradient 1 w)).mono_measure (Measure.restrict_mono inter_subset_left
        le_rfl))).restrict _).ae_eq hWD.symm
  have hkey := hSMO hν hH ham.restrict (hell.mono_set (subset_univ _))
    (fun c r hc hr => (forall_exists_setAverage_inter_le ham hell hosc hν hH c r hc hr).imp
      fun _ hA => ⟨hA.1, hA.2.trans_eq (by ring)⟩) W (S.indicator F) hW0 hWeq hD2p
  -- Read the half-space estimate back on `Ω ∩ B`.
  have hres : (volume.restrict (H : Set E)).restrict S = volume.restrict S := by
    rw [Measure.restrict_restrict hSm, inter_eq_left.2 hSH]
  have hSm' : NullMeasurableSet S (volume.restrict (H : Set E)) := hSm.nullMeasurableSet
  have e1 := eLpNorm_indicator_eq_eLpNorm_restrict
    (f := (Wkp.iteratedGradient 1 w : E → E →L[ℝ] E)) (p := p) hSm'
  rw [eLpNorm_congr_ae hWD, ← hSdef, e1,
    eLpNorm_indicator_eq_eLpNorm_restrict hSm', hres] at hkey
  rw [← toReal_eLpNorm, ← toReal_eLpNorm, ← ENNReal.coe_toReal, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hF.eLpNorm_ne_top) hkey

/-- **The localized estimate near a flat boundary portion.** Let `2 < p < ∞`, let `a` be uniformly
elliptic everywhere with small mean oscillation on every ball, let `Ω ∩ B = H ∩ B` for a ball
`B = B(x₀, R)` and the half-space `H`, and let `ζ` be smooth with compact support in `B`,
`‖∇ζ‖ ≤ M₁` and `‖D²ζ‖ ≤ M₂`. Every `u ∈ W^{2,p}(Ω)` with `ζ u ∈ W^{1,p}_0(Ω)` which solves
`∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu = f` on `Ω ∩ B` satisfies, in `Lᵖ(Ω ∩ B)`,
`‖ζ D²u‖ ≤ C ‖ζ f‖ + (C (n + 1)² Λ + 1) (2 M₁ ‖∇u‖ + M₂ ‖u‖)`. -/
private theorem exists_lpNorm_smul_iteratedGradient_inter_ball_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 2 < p) (hp_top : p ≠ ⊤) (lam Lam : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ},
        AEStronglyMeasurable a volume → UniformlyEllipticOn univ a lam Lam →
        (∀ (c : E) (r : ℝ), 0 < r → ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
          UniformlyEllipticOn (ball c r) (fun _ => A) lam Lam ∧
            ⨍ x in ball c r, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ δ) →
      ∀ {H : Opens E} {ν : E} {c₀ : ℝ}, ν ≠ 0 → (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) →
      ∀ {Omega : Opens E} {x₀ : E} {R : ℝ},
        (Omega : Set E) ∩ ball x₀ R = (H : Set E) ∩ ball x₀ R →
      ∀ {ζ : E → ℝ} {M₁ M₂ : ℝ}, ContDiff ℝ ∞ ζ → HasCompactSupport ζ → tsupport ζ ⊆ ball x₀ R →
        (∀ x, ‖∇ ζ x‖ ≤ M₁) → (∀ x, ‖fderiv ℝ (∇ ζ) x‖ ≤ M₂) →
      ∀ (u : Wkp volume Omega p 2),
        (∃ v : W1p0 volume Omega p, W1p.value (v : W1p volume Omega p)
          =ᵐ[volume.restrict (Omega : Set E)] fun x => ζ x * Wkp.value 2 u x) →
      ∀ {f : E → ℝ}, MemLp f p (volume.restrict ((Omega : Set E) ∩ ball x₀ R)) →
        (∀ᵐ x ∂volume.restrict ((Omega : Set E) ∩ ball x₀ R),
          Matrix.contraction (a x) (Wkp.iteratedGradient 1 u x) = f x) →
        lpNorm (fun x => ζ x • Wkp.iteratedGradient 1 u x) p
            (volume.restrict ((Omega : Set E) ∩ ball x₀ R)) ≤
          C * lpNorm (fun x => ζ x * f x) p (volume.restrict ((Omega : Set E) ∩ ball x₀ R)) +
            (C * ((n + 1 : ℕ) : ℝ) ^ 2 * Lam + 1) *
              (2 * M₁ * lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)) p
                (volume.restrict ((Omega : Set E) ∩ ball x₀ R)) +
                M₂ * lpNorm (Wkp.value 2 u) p
                  (volume.restrict ((Omega : Set E) ∩ ball x₀ R))) := by
  obtain ⟨C, δ, hδ, hhalf⟩ :=
    exists_lpNorm_iteratedGradient_inter_ball_le_of_setAverage_le (n := n) hp hp_top lam Lam
  refine ⟨C, δ, hδ, fun {a} ham hell hosc {H ν c₀} hν hH {Omega x₀ R} hΩH
    {ζ M₁ M₂} hζ hcpt hζB hM₁ hM₂ u hu0 {f} hf heq => ?_⟩
  set S : Set E := (Omega : Set E) ∩ ball x₀ R
  have hSΩ : volume.restrict S ≤ volume.restrict (Omega : Set E) :=
    Measure.restrict_mono inter_subset_left le_rfl
  -- The product `w = ζ u`, whose weak Hessian is `ζ D²u + T` with the Leibniz remainder `T`.
  obtain ⟨w, hwv⟩ := Wkp.exists_value_ae_eq_mul_of_hasCompactSupport 2 hζ hcpt u
  set T := fun x => leibnizRemainder ζ (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x)
    (Wkp.value 2 u x) x
  have hD := Wkp.iteratedGradient_one_ae_eq_of_value_ae_eq_mul hζ hwv
  obtain ⟨hTp, hTle⟩ := Wkp.memLp_leibnizRemainder_and_lpNorm_le
    (U := Omega ⊓ ⟨ball x₀ R, isOpen_ball⟩) inf_le_left hM₁ hM₂ u
    ((Wkp.aestronglyMeasurable_leibnizRemainder_of_value_ae_eq_mul hζ hwv).mono_measure hSΩ)
  -- `ζ u` has zero boundary values and vanishes off the support of `ζ`.
  have hw0 : Wkp.firstOrder 1 w ∈ w1p0Submodule volume Omega p := hu0.elim fun v hv =>
    Wkp.firstOrder_mem_w1p0Submodule_of_value_ae_eq v.property (hv.trans hwv.symm)
  have hwK : ∀ᵐ x ∂volume.restrict (Omega : Set E), x ∉ tsupport ζ → Wkp.value 2 w x = 0 := by
    filter_upwards [hwv] with x hx hxs
    rw [hx, image_eq_zero_of_notMem_tsupport hxs, zero_mul]
  -- The equation `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼ(ζ u) = ζ f + ∑ᵢⱼ aᵢⱼ Tᵢⱼ` on `Ω ∩ B`, and its estimate.
  obtain ⟨hE, hEle⟩ := Matrix.memLp_contraction_and_lpNorm_le ham.restrict
    (ae_of_all _ fun x i j => hell.abs_apply_le (mem_univ x) i j) hTp
  have hζf : MemLp (fun x => ζ x * f x) p (volume.restrict S) :=
    (hζ.continuous.memLp_top_of_hasCompactSupport hcpt _).smul hf
  have hwle := hhalf ham hell hosc hν hH hΩH hcpt.isCompact hζB w hw0 hwK (hζf.add hE) (by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left hD, heq] with x h1 h2
    rw [h1, map_add, map_smul, h2, smul_eq_mul, Pi.add_apply])
  -- `ζ D²u = D²(ζ u) - T`.
  have hsub : lpNorm (fun x => ζ x • Wkp.iteratedGradient 1 u x) p (volume.restrict S) =
      lpNorm (fun x => Wkp.iteratedGradient 1 w x - T x) p (volume.restrict S) :=
    lpNorm_congr_ae ((ae_restrict_of_ae_restrict_of_subset inter_subset_left hD).mono fun _ h =>
      eq_sub_of_add_eq h.symm)
  rw [hsub]
  have h1 := lpNorm_sub_le (g := T) ((Lp.memLp (Wkp.iteratedGradient 1 w)).mono_measure hSΩ)
    Fact.out
  have h2 := lpNorm_add_le (g := fun x => Matrix.contraction (a x) (T x)) hζf Fact.out
  have hΛ : 0 ≤ Lam := hell.upper_nonneg
  calc _ ≤ _ := h1
    _ ≤ C * (lpNorm (fun x => ζ x * f x) p (volume.restrict S) +
          ((n + 1 : ℕ) : ℝ) ^ 2 * Lam * lpNorm T p (volume.restrict S)) +
          lpNorm T p (volume.restrict S) := by
        gcongr
        exact hwle.trans (mul_le_mul_of_nonneg_left (h2.trans (by gcongr; exact hEle)) C.property)
    _ = C * lpNorm (fun x => ζ x * f x) p (volume.restrict S) +
          (C * ((n + 1 : ℕ) : ℝ) ^ 2 * Lam + 1) * lpNorm T p (volume.restrict S) := by ring
    _ ≤ _ := by
        gcongr
        exact hTle

/-- The bookkeeping of constants in
`TauCeti.PDE.exists_lpNorm_iteratedGradient_inter_ball_le_of_vmoModulus_le`, for a cutoff between
`B_{R/2}` and `B_{3R/4}`. -/
private theorem le_mul_add_add_of_le_mul_add {C K c R L X X' Y Z : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hc : 0 ≤ c) (hR : 0 < R) (hX : X' ≤ X) (hX' : 0 ≤ X') (hY : 0 ≤ Y) (hZ : 0 ≤ Z)
    (h : L ≤ C * X' + K * (2 * (c / (3 * R / 4 - R / 2)) * Y + c / (3 * R / 4 - R / 2) ^ 2 * Z)) :
    L ≤ (C + 16 * c * K) * (X + R⁻¹ * Y + (R ^ 2)⁻¹ * Z) := by
  have e : 2 * (c / (3 * R / 4 - R / 2)) * Y + c / (3 * R / 4 - R / 2) ^ 2 * Z =
      8 * c * (R⁻¹ * Y) + 16 * c * ((R ^ 2)⁻¹ * Z) := by
    field_simp
    ring
  have hY' : 0 ≤ R⁻¹ * Y := mul_nonneg (inv_nonneg.2 hR.le) hY
  have hZ' : 0 ≤ (R ^ 2)⁻¹ * Z := mul_nonneg (inv_nonneg.2 (sq_nonneg R)) hZ
  rw [e] at h
  nlinarith [mul_le_mul_of_nonneg_left hX hC, mul_nonneg (mul_nonneg hc hK) (hX'.trans hX),
    mul_nonneg (mul_nonneg hc hK) hY', mul_nonneg hC hY', mul_nonneg hC hZ']

/-- A cutoff equal to `1` on `B(x₀, R/2)` dominates the indicator of `Ω ∩ B(x₀, R/2)` in the
`Lᵖ(Ω ∩ B(x₀, R))` norm of `ζ D²u`. -/
private theorem lpNorm_iteratedGradient_inter_ball_half_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Omega : Opens E} {x₀ : E} {R : ℝ} (hR : 0 < R) {ζ : E → ℝ} (hζ : Continuous ζ)
    (hζc : HasCompactSupport ζ) (hζ1 : EqOn ζ 1 (closedBall x₀ (R / 2)))
    (u : Wkp volume Omega p 2) :
    lpNorm (Wkp.iteratedGradient 1 u) p (volume.restrict ((Omega : Set E) ∩ ball x₀ (R / 2))) ≤
      lpNorm (fun x => ζ x • Wkp.iteratedGradient 1 u x) p
        (volume.restrict ((Omega : Set E) ∩ ball x₀ R)) := by
  have hst : ball x₀ (R / 2) ∩ ((Omega : Set E) ∩ ball x₀ R) =
      (Omega : Set E) ∩ ball x₀ (R / 2) := by
    rw [inter_left_comm, inter_eq_left.2 (ball_subset_ball (by linarith))]
  rw [← hst, ← Measure.restrict_restrict measurableSet_ball]
  exact lpNorm_restrict_le_lpNorm_smul measurableSet_ball
    (fun x hx => hζ1 (ball_subset_closedBall hx))
    ((hζ.memLp_top_of_hasCompactSupport hζc _).smul
      ((Lp.memLp _).mono_measure (Measure.restrict_mono inter_subset_left le_rfl)))

/-- **The `W^{2,p}` estimate near a flat boundary portion for coefficients of vanishing mean
oscillation.** Let `2 < p < ∞` and `0 < λ ≤ Λ`. There are constants `C` and `δ > 0`, depending
only on `n`, `p`, `λ` and `Λ`, with the following property. Let `a` be a coefficient matrix on
`ℝ^{n+1}`, neither symmetric nor continuous in general, whose operators `a(x)` are locally
integrable, uniformly elliptic with the constants `λ, Λ` on `B(x₀, 2 R)`, and of VMO modulus
`η_a(16 R) ≤ δ`: on every ball of radius at most `16 R`, `a` deviates in mean from its average by
at most `δ` in operator norm. Let `H = {x | c₀ < ⟪x, ν⟫}` with `ν ≠ 0`, and let `Ω` be open with
`Ω ∩ B_R = H ∩ B_R`, where `B_R = B(x₀, R)`: inside `B_R`, the boundary of `Ω` is the hyperplane
`∂H`. Let `u ∈ W^{2,p}(Ω)` vanish on this flat boundary portion, in the sense that
`ψ u ∈ W^{1,p}_0(Ω)` for every smooth `ψ` with compact support in `B_R`, and solve
`∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu = f` almost everywhere on `Ω ∩ B_R`. Then

`‖D²u‖_{Lᵖ(Ω ∩ B_{R/2})} ≤ C (‖f‖_{Lᵖ(Ω ∩ B_R)} + R⁻¹ ‖∇u‖_{Lᵖ(Ω ∩ B_R)} + R⁻² ‖u‖_{Lᵖ(Ω ∩ B_R)})`,

where `D²u` is the weak Hessian `TauCeti.Wkp.iteratedGradient 1 u` and `∇u` the weak gradient
`TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u)`. The centre `x₀` need not lie on
`∂H`, and `f` is not assumed to be in `Lᵖ`: the equation and the bound on `a` force it. This is the
boundary counterpart of the interior estimate
`TauCeti.PDE.exists_mul_lpNorm_iteratedGradient_ball_le_of_vmoModulus_le`, with the gradient term
kept on the right. -/
theorem exists_lpNorm_iteratedGradient_inter_ball_le_of_vmoModulus_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 2 < p) (hp_top : p ≠ ⊤) (lam Lam : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {x₀ : E} {R : ℝ},
        LocallyIntegrable (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
        UniformlyEllipticOn (ball x₀ (2 * R)) a lam Lam →
        vmoModulus (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume (16 * R) ≤
          ENNReal.ofReal δ →
      ∀ {H : Opens E} {ν : E} {c₀ : ℝ}, ν ≠ 0 → (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) →
      ∀ {Omega : Opens E}, (Omega : Set E) ∩ ball x₀ R = (H : Set E) ∩ ball x₀ R →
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
          C * (lpNorm f p (volume.restrict ((Omega : Set E) ∩ ball x₀ R)) +
            R⁻¹ * lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)) p
              (volume.restrict ((Omega : Set E) ∩ ball x₀ R)) +
            (R ^ 2)⁻¹ * lpNorm (Wkp.value 2 u) p
              (volume.restrict ((Omega : Set E) ∩ ball x₀ R))) := by
  obtain ⟨C, δ, hδ, hloc⟩ :=
    exists_lpNorm_smul_iteratedGradient_inter_ball_le (n := n) hp hp_top lam Lam
  obtain ⟨c, hc0, hcut⟩ := exists_forall_contDiff_cutoff_closedBall («E» := E)
  have hD : (0 : ℝ) < 2 + 20 * 8 ^ Module.finrank ℝ E := by positivity
  set K : ℝ := C * ((n + 1 : ℕ) : ℝ) ^ 2 * Lam + 1
  refine ⟨(C + 16 * c * K).toNNReal, δ / (2 + 20 * 8 ^ Module.finrank ℝ E), div_pos hδ hD,
    fun {a x₀ R} hli hell hη {H ν c₀} hν hH {Omega} hΩH u hu0 f heq => ?_⟩
  have hK : 0 ≤ K := by
    have := hell.upper_nonneg
    positivity
  rw [Real.coe_toNNReal _ (by positivity)]
  rcases le_or_gt R 0 with hR | hR
  · simp only [ball_eq_empty.2 hR, ball_eq_empty.2 (by linarith : R / 2 ≤ 0), inter_empty,
      Measure.restrict_empty, lpNorm_measure_zero, mul_zero, add_zero, le_refl]
  set S : Set E := (Omega : Set E) ∩ ball x₀ R with hSdef
  have hSm : MeasurableSet S := Omega.isOpen.measurableSet.inter measurableSet_ball
  have hSΩ : volume.restrict S ≤ volume.restrict (Omega : Set E) :=
    Measure.restrict_mono inter_subset_left le_rfl
  -- Extend the coefficients from `B_R`, and cut off between `B_{R/2}` and `B_{3R/4}`.
  obtain ⟨a', ha'm, ha'Λ, ha'a, ha'osc⟩ :=
    exists_eqOn_ball_and_forall_setAverage_matrixBilinearForm_sub_le (div_pos hδ hD).le hR hli
      hell hη
  obtain ⟨ζ, hζ, hζr, hζ1, hζts, hζg, hζh⟩ :=
    hcut x₀ (show (0 : ℝ) ≤ R / 2 by positivity) (show R / 2 < 3 * R / 4 by linarith)
  have hζc : HasCompactSupport ζ :=
    (isCompact_closedBall x₀ _).of_isClosed_subset (isClosed_tsupport ζ) hζts
  have hζB : tsupport ζ ⊆ ball x₀ R := hζts.trans (closedBall_subset_ball (by linarith))
  -- The equation holds with `a'`, and forces `f ∈ Lᵖ(Ω ∩ B_R)`.
  have heq' : ∀ᵐ x ∂volume.restrict S,
      Matrix.contraction (a' x) (Wkp.iteratedGradient 1 u x) = f x := by
    filter_upwards [ae_restrict_mem hSm, heq] with x hx h
    rw [Matrix.contraction_apply, ha'a hx.2, h]
  have hf : MemLp f p (volume.restrict S) :=
    (Matrix.memLp_contraction_and_lpNorm_le ha'm.restrict
      (ae_of_all _ fun x i j => ha'Λ.abs_apply_le (mem_univ x) i j)
      ((Lp.memLp (Wkp.iteratedGradient 1 u)).mono_measure hSΩ)).1.ae_eq heq'
  have key := hloc ha'm ha'Λ (fun c r hr => (ha'osc c r hr).imp fun A hA =>
      ⟨hA.1, hA.2.trans_eq (mul_div_cancel₀ δ hD.ne')⟩) hν hH hΩH hζ hζc hζB hζg hζh u
    (hu0 ζ hζ hζc hζB) hf heq'
  rw [← hSdef] at key
  -- `ζ = 1` on `B_{R/2}` and `|ζ| ≤ 1`.
  have hζf : lpNorm (fun x => ζ x * f x) p (volume.restrict S) ≤
      lpNorm f p (volume.restrict S) := by
    refine (lpNorm_smul_le_mul_lpNorm_of_ae_le (ψ := ζ) hf (c := 1)
      (ae_of_all _ fun x => ?_)).trans_eq (one_mul _)
    rw [Real.norm_eq_abs]
    exact abs_le.2 ⟨by linarith [(hζr ⟨x, rfl⟩).1], (hζr ⟨x, rfl⟩).2⟩
  exact (lpNorm_iteratedGradient_inter_ball_half_le hR hζ.continuous hζc hζ1 u).trans
    (le_mul_add_add_of_le_mul_add C.property hK hc0 hR hζf lpNorm_nonneg lpNorm_nonneg
      lpNorm_nonneg key)

/-- **The `W^{2,p}` estimate near a flat boundary portion for coefficients of vanishing mean
oscillation, below a radius `r₀`.** Let `2 < p < ∞` and `0 < λ ≤ Λ`. There is a constant `C`,
depending only on `n`, `p`, `λ` and `Λ`, with the following property. Let `a` be a coefficient
matrix on `ℝ^{n+1}`, uniformly elliptic with the constants `λ, Λ`, whose operators `a(x)` have
vanishing mean oscillation. Then there is a radius `r₀ > 0` such that for every ball
`B_R = B(x₀, R)` with `R ≤ r₀` and every open `Ω` with `Ω ∩ B_R = H ∩ B_R` for a half-space
`H = {x | c₀ < ⟪x, ν⟫}`, every `u ∈ W^{2,p}(Ω)` vanishing on the flat boundary portion, in the
sense that `ψ u ∈ W^{1,p}_0(Ω)` for every smooth `ψ` with compact support in `B_R`, with
`∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu = f` almost everywhere on `Ω ∩ B_R` satisfies

`‖D²u‖_{Lᵖ(Ω ∩ B_{R/2})} ≤ C (‖f‖_{Lᵖ(Ω ∩ B_R)} + R⁻¹ ‖∇u‖_{Lᵖ(Ω ∩ B_R)} + R⁻² ‖u‖_{Lᵖ(Ω ∩ B_R)})`.

For the explicit dependence of the admissible radii on the VMO modulus of `a`, see
`TauCeti.PDE.exists_lpNorm_iteratedGradient_inter_ball_le_of_vmoModulus_le`. -/
theorem exists_lpNorm_iteratedGradient_inter_ball_le_of_memVMO {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 2 < p) (hp_top : p ≠ ⊤) (lam Lam : ℝ) :
    ∃ C : ℝ≥0, ∀ {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ},
      MemVMO (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
      UniformlyEllipticOn univ a lam Lam →
      ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ {x₀ : E} {R : ℝ}, R ≤ r₀ →
      ∀ {H : Opens E} {ν : E} {c₀ : ℝ}, ν ≠ 0 → (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) →
      ∀ {Omega : Opens E}, (Omega : Set E) ∩ ball x₀ R = (H : Set E) ∩ ball x₀ R →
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
          C * (lpNorm f p (volume.restrict ((Omega : Set E) ∩ ball x₀ R)) +
            R⁻¹ * lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)) p
              (volume.restrict ((Omega : Set E) ∩ ball x₀ R)) +
            (R ^ 2)⁻¹ * lpNorm (Wkp.value 2 u) p
              (volume.restrict ((Omega : Set E) ∩ ball x₀ R))) := by
  obtain ⟨C, δ, hδ, hmain⟩ :=
    exists_lpNorm_iteratedGradient_inter_ball_le_of_vmoModulus_le (n := n) hp hp_top lam Lam
  refine ⟨C, fun {a} hvmo hell => ?_⟩
  obtain ⟨hbmo, hlim⟩ := memVMO_iff_tendsto.1 hvmo
  -- The VMO modulus is below `δ` on `(0, r₁)`.
  obtain ⟨r₁, hr₁, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1
    (hlim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hδ)))
  have hr₁' : 0 < r₁ := Set.mem_Ioi.1 hr₁
  refine ⟨r₁ / 32, by positivity, fun {x₀ R} hRr {H ν c₀} hν hH {Omega} hΩH u hu0 f heq => ?_⟩
  rcases le_or_gt R 0 with hR0 | hR0
  · simp only [ball_eq_empty.2 hR0, ball_eq_empty.2 (by linarith : R / 2 ≤ 0), inter_empty,
      Measure.restrict_empty, lpNorm_measure_zero, mul_zero, add_zero, le_refl]
  exact hmain hbmo.locallyIntegrable (hell.mono_set (subset_univ _))
    (hsub ⟨by positivity, by linarith⟩).le hν hH hΩH u hu0 f heq


/-! ### Lower-order terms and compact sets -/

/-- The arithmetic of the ball estimate: a bound by
`C₀ (F + β G + γ V + R⁻¹ G + R⁻² V)` is a bound by a multiple of `F + G + V`. -/
private theorem le_mul_add_add_of_le_mul_add_add {X C₀ F G V g G' V' β γ s t : ℝ} (hC₀ : 0 ≤ C₀)
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hF : 0 ≤ F) (hG : 0 ≤ G) (hV : 0 ≤ V)
    (hX : X ≤ C₀ * (g + s * G' + t * V')) (hg : g ≤ F + β * G + γ * V) (hG' : G' ≤ G)
    (hV' : V' ≤ V) :
    X ≤ C₀ * (1 + β + γ + s + t) * (F + G + V) := by
  have h₁ : g + s * G' + t * V' ≤ (1 + β + γ + s + t) * (F + G + V) := by
    have : s * G' ≤ s * G := mul_le_mul_of_nonneg_left hG' hs
    have : t * V' ≤ t * V := mul_le_mul_of_nonneg_left hV' ht
    nlinarith [mul_nonneg hβ hF, mul_nonneg hβ hV, mul_nonneg hγ hF, mul_nonneg hγ hG,
      mul_nonneg hs hF, mul_nonneg hs hV, mul_nonneg ht hF, mul_nonneg ht hG]
  calc X ≤ C₀ * (g + s * G' + t * V') := hX
    _ ≤ C₀ * ((1 + β + γ + s + t) * (F + G + V)) := mul_le_mul_of_nonneg_left h₁ hC₀
    _ = _ := by ring

/-- **The estimate on one ball.** Let `0 < λ ≤ Λ`. There are constants `C₀` and `δ > 0` with the
following property. Let `A` be locally integrable, elliptic with constant `λ` and bounded by `Λ` on
`B(x, 2 R)`, `R > 0`, with VMO modulus `η_A(16 R) ≤ δ`, let `Ω ∩ B(x, R) = H ∩ B(x, R)` for a
half-space `H`, and let `‖b‖ ≤ β` and `|c| ≤ γ` almost everywhere on `Ω`. Then every
`u ∈ W^{2,p}(Ω)` vanishing on the flat boundary portion and solving
`tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u = f ∈ Lᵖ(Ω)` has
`‖D²u‖_{Lᵖ(Ω ∩ B(x, R/2))} ≤ C₀ (1 + β + γ + R⁻¹ + R⁻²) (‖f‖ + ‖∇u‖ + ‖u‖)`. -/
private theorem exists_lpNorm_iteratedGradient_inter_ball_le_of_lowerOrder {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 2 < p) (hp_top : p ≠ ⊤) {lam Lam : ℝ} (hlam : 0 < lam)
    (hle : lam ≤ Lam) :
    ∃ C₀ : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧ ∀ {A : E → E →L[ℝ] E} {x : E} {R : ℝ}, 0 < R →
      LocallyIntegrable A volume → (∀ y ∈ ball x (2 * R), A y ∈ ellipticCLMSet lam Lam) →
      vmoModulus A volume (16 * R) ≤ ENNReal.ofReal δ →
      ∀ {H Omega : Opens E} {ν : E} {c₀ : ℝ}, ν ≠ 0 → (∀ y, y ∈ H ↔ c₀ < ⟪y, ν⟫_ℝ) →
      (Omega : Set E) ∩ ball x R = (H : Set E) ∩ ball x R →
      ∀ {b : E → E} {c : E → ℝ} {β γ : ℝ}, 0 ≤ β → 0 ≤ γ →
        AEStronglyMeasurable b (volume.restrict (Omega : Set E)) →
        (∀ᵐ y ∂volume.restrict (Omega : Set E), ‖b y‖ ≤ β) →
        AEStronglyMeasurable c (volume.restrict (Omega : Set E)) →
        (∀ᵐ y ∂volume.restrict (Omega : Set E), |c y| ≤ γ) →
      ∀ (u : Wkp volume Omega p 2) (f : Lp ℝ p (volume.restrict (Omega : Set E))),
        (∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ ball x R →
          ∃ v : W1p0 volume Omega p, W1p.value (v : W1p volume Omega p)
            =ᵐ[volume.restrict (Omega : Set E)] fun y => ψ y * Wkp.value 2 u y) →
        (∀ᵐ y ∂volume.restrict (Omega : Set E),
          traceCLM ℝ E (A y ∘L Wkp.iteratedGradient 1 u y) +
            ⟪b y, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) y⟫_ℝ + c y * Wkp.value 2 u y =
              f y) →
        lpNorm (Wkp.iteratedGradient 1 u) p
            (volume.restrict ((Omega : Set E) ∩ ball x (R / 2))) ≤
          C₀ * (1 + β + γ + R⁻¹ + (R ^ 2)⁻¹) *
            (‖f‖ + ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ + ‖Wkp.value 2 u‖) := by
  obtain ⟨C₀, δ, hδ, hflat⟩ :=
    exists_lpNorm_iteratedGradient_inter_ball_le_of_vmoModulus_le (n := n) hp hp_top lam Lam
  refine ⟨C₀, δ, hδ, fun {A x R} hR hli hell hη {H Omega ν c₀} hν hH hΩH {b c β γ} hβ hγ hb hbβ hc
    hcγ u f hu0 heq => ?_⟩
  -- The coefficients as a matrix field, whose operators are `A`.
  set a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    fun y => (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin (n + 1))).symm (A y)
  have haA : (fun y => Matrix.toEuclideanCLM (𝕜 := ℝ) (a y)) = A := funext fun y => by simp [a]
  -- The principal equation `tr (A ∘ D²u) = g` with `g = f - ⟪b, ∇u⟫ - c u`.
  obtain ⟨G, hG⟩ : ∃ G, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) = G := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, Wkp.value 2 u = V := ⟨_, rfl⟩
  rw [hG, hV] at heq ⊢
  obtain ⟨g, hgeq, hgnorm⟩ := Lp.exists_ae_eq_norm_le_of_add_inner_add_mul_ae_eq hb hbβ hc
    (hcγ.mono fun y hy => (Real.norm_eq_abs (c y)).trans_le hy) G V f heq
  have heq' : ∀ᵐ y ∂volume.restrict ((Omega : Set E) ∩ ball x R),
      ∑ i, ∑ j, a y i j * ⟪Wkp.iteratedGradient 1 u y (EuclideanSpace.single i 1),
        EuclideanSpace.single j 1⟫_ℝ = g y := by
    refine ae_restrict_of_ae_restrict_of_subset inter_subset_left ?_
    filter_upwards [hgeq] with y hy
    rw [← Matrix.contraction_apply, Matrix.contraction_apply_eq_traceCLM, ← hy]
    simp [a]
  have key := hflat (by rwa [haA]) (uniformlyEllipticOn_of_forall_toEuclideanCLM_mem hlam hle
    fun y hy => by simpa [a] using hell y hy) (by rwa [haA]) hν hH hΩH u hu0 g heq'
  rw [hV, hG] at key
  -- Compare the norms on `Ω ∩ B(x, R)` with those on `Ω`.
  have hsub : volume.restrict ((Omega : Set E) ∩ ball x R) ≤ volume.restrict (Omega : Set E) :=
    Measure.restrict_mono inter_subset_left le_rfl
  exact le_mul_add_add_of_le_mul_add_add C₀.coe_nonneg hβ hγ (by positivity) (by positivity)
    (norm_nonneg f) (norm_nonneg G) (norm_nonneg V) key
    ((lpNorm_mono_measure (Lp.memLp g) hsub).trans
      ((Lp.norm_eq_lpNorm_of_ae_eq .rfl).ge.trans hgnorm))
    ((lpNorm_mono_measure (Lp.memLp G) hsub).trans (Lp.norm_eq_lpNorm_of_ae_eq .rfl).ge)
    ((lpNorm_mono_measure (Lp.memLp V) hsub).trans (Lp.norm_eq_lpNorm_of_ae_eq .rfl).ge)

/-- **The `W^{2,p}` estimate near a flat boundary portion for VMO coefficients, with lower-order
terms.** Let `2 < p < ∞`, let `H = {x | c₀ < ⟪x, ν⟫}` with `ν ≠ 0` be a half-space of `ℝ^{n+1}`,
let `Ω` and `U` be open with `Ω ∩ U = H ∩ U`, so that inside `U` the boundary of `Ω` is the
hyperplane `∂H`, and let `K ⊆ U` be compact. Let `A` be a field of endomorphisms of `ℝ^{n+1}` of
vanishing mean oscillation which is elliptic with constant `λ > 0` and bounded by `Λ` at every point
of `U`, in the sense of `TauCeti.PDE.ellipticCLMSet`, and let `b` and `c` be measurable with
`‖b‖ ≤ β` and `|c| ≤ γ` almost everywhere on `Ω`. Then there is a constant `C` such that every
`u ∈ W^{2,p}(Ω)` with `ψ u ∈ W^{1,p}_0(Ω)` for every smooth `ψ` compactly supported in `U` (zero
boundary values on `∂Ω ∩ U`) and solving

`tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u = f ∈ Lᵖ(Ω)` almost everywhere on `Ω`

satisfies `‖D²u‖_{Lᵖ(Ω ∩ K)} ≤ C (‖f‖_{Lᵖ(Ω)} + ‖∇u‖_{Lᵖ(Ω)} + ‖u‖_{Lᵖ(Ω)})`. The set `K` may meet
the boundary hyperplane, and nothing is assumed about `∂Ω` outside `U`. This is the VMO counterpart
of `TauCeti.exists_lpNorm_iteratedGradient_le_of_continuousWithinAt_of_normalHalfSpace`. -/
theorem exists_lpNorm_iteratedGradient_le_of_memVMO_of_inter_eq {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 2 < p) (hp_top : p ≠ ⊤) {A : E → E →L[ℝ] E} (hA : MemVMO A volume) {lam Lam : ℝ}
    (hlam : 0 < lam) {H Omega U : Opens E} {ν : E} {c₀ : ℝ} (hν : ν ≠ 0)
    (hH : ∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) (hΩU : (Omega : Set E) ∩ U = (H : Set E) ∩ U)
    (hell : ∀ x ∈ (U : Set E), A x ∈ ellipticCLMSet lam Lam) {K : Set E} (hK : IsCompact K)
    (hKU : K ⊆ U) {b : E → E} {β : ℝ}
    (hb : AEStronglyMeasurable b (volume.restrict (Omega : Set E)))
    (hbβ : ∀ᵐ x ∂volume.restrict (Omega : Set E), ‖b x‖ ≤ β) {c : E → ℝ} {γ : ℝ}
    (hc : AEStronglyMeasurable c (volume.restrict (Omega : Set E)))
    (hcγ : ∀ᵐ x ∂volume.restrict (Omega : Set E), |c x| ≤ γ) :
    ∃ C : ℝ, ∀ (u : Wkp volume Omega p 2) (f : Lp ℝ p (volume.restrict (Omega : Set E))),
      (∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
        ∃ v : W1p0 volume Omega p, W1p.value (v : W1p volume Omega p)
          =ᵐ[volume.restrict (Omega : Set E)] fun x => ψ x * Wkp.value 2 u x) →
      (∀ᵐ x ∂volume.restrict (Omega : Set E),
        traceCLM ℝ E (A x ∘L Wkp.iteratedGradient 1 u x) +
          ⟪b x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫_ℝ + c x * Wkp.value 2 u x = f x) →
      lpNorm (Wkp.iteratedGradient 1 u) p (volume.restrict ((Omega : Set E) ∩ K)) ≤
        C * (‖f‖ + ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ + ‖Wkp.value 2 u‖) := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨0, fun u f _ _ => by simp⟩
  obtain ⟨C₀, δ, hδ, hball⟩ := exists_lpNorm_iteratedGradient_inter_ball_le_of_lowerOrder
    (n := n) hp hp_top hlam (le_of_mem_ellipticCLMSet (hell x₀ (hKU hx₀)))
  -- The VMO modulus of `A` is below `δ` at the scales `(0, r₁)`, and the balls of radius `ε`
  -- about `K` lie in `U`.
  obtain ⟨r₁, hr₁, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1
    (hA.tendsto_vmoModulus.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hδ)))
  have hr₁' : 0 < r₁ := Set.mem_Ioi.1 hr₁
  obtain ⟨ε, hε, hεU⟩ := hK.exists_thickening_subset_open U.isOpen hKU
  set R : ℝ := min (ε / 2) (r₁ / 32)
  have hR : 0 < R := lt_min (by positivity) (by positivity)
  have hBU : ∀ x ∈ K, ball x (2 * R) ⊆ U := fun x hx =>
    (ball_subset_ball (by linarith [min_le_left (ε / 2) (r₁ / 32)])).trans
      ((ball_subset_thickening hx ε).trans hεU)
  have hBU' : ∀ x ∈ K, ball x R ⊆ U := fun x hx =>
    (ball_subset_ball (by linarith)).trans (hBU x hx)
  have hη : vmoModulus A volume (16 * R) ≤ ENNReal.ofReal δ :=
    (hsub ⟨by positivity, by linarith [min_le_right (ε / 2) (r₁ / 32)]⟩).le
  -- Finitely many balls of radius `R / 2` about points of `K` cover `K`.
  obtain ⟨t, htK, hcover⟩ :=
    hK.elim_nhds_subcover (fun x => ball x (R / 2)) fun x _ => ball_mem_nhds x (by positivity)
  set C' : ℝ := C₀ * (1 + max β 0 + max γ 0 + R⁻¹ + (R ^ 2)⁻¹)
  refine ⟨t.card * C', fun u f hu0 heq => ?_⟩
  have hcoverΩ : (Omega : Set E) ∩ K ⊆ ⋃ x ∈ t, (Omega : Set E) ∩ ball x (R / 2) :=
    fun y hy => by
      obtain ⟨x, hxt, hyx⟩ := mem_iUnion₂.1 (hcover hy.2)
      exact mem_iUnion₂.2 ⟨x, hxt, hy.1, hyx⟩
  -- Sum the ball estimates over the cover of `Ω ∩ K`.
  calc lpNorm (Wkp.iteratedGradient 1 u) p (volume.restrict ((Omega : Set E) ∩ K))
      ≤ ∑ x ∈ t, lpNorm (Wkp.iteratedGradient 1 u) p
          (volume.restrict ((Omega : Set E) ∩ ball x (R / 2))) :=
        lpNorm_restrict_le_sum_of_subset_biUnion (Fact.out : 1 ≤ p) hcoverΩ fun x _ =>
          (Lp.memLp _).mono_measure (Measure.restrict_mono inter_subset_left le_rfl)
    _ ≤ ∑ _x ∈ t, C' * (‖f‖ + ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ +
          ‖Wkp.value 2 u‖) := Finset.sum_le_sum fun x hxt => by
        have hxK := htK x hxt
        refine hball hR hA.memBMO.locallyIntegrable (fun y hy => hell y (hBU x hxK hy)) hη hν hH
          ?_ (le_max_right β 0) (le_max_right γ 0) hb
          (hbβ.mono fun y hy => hy.trans (le_max_left β 0)) hc
          (hcγ.mono fun y hy => hy.trans (le_max_left γ 0)) u f
          (fun ψ hψ hψc hψs => hu0 ψ hψ hψc (hψs.trans (hBU' x hxK))) heq
        have h := congrArg (· ∩ ball x R) hΩU
        simp only [inter_assoc, inter_eq_right.2 (hBU' x hxK)] at h
        exact h
    _ = t.card * C' * (‖f‖ + ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ +
          ‖Wkp.value 2 u‖) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring

/-- **The interior Calderón–Zygmund estimate with lower-order terms, for VMO coefficients.** Let
`2 < p < ∞`, let `Ω ⊆ ℝ^{n+1}` be open and let the ball `B(x, ρ)` lie in `Ω`. Let `A` be a field
of endomorphisms of `ℝ^{n+1}` of vanishing mean oscillation, bounded by `Λ` and elliptic with
constant `λ > 0` at every point of `B(x, ρ)`, and let `b` and `c` be measurable with
`‖b‖ ≤ β` and `|c| ≤ κ` almost everywhere on `Ω`. Then for every compact `K ⊆ B(x, ρ)` there is a
constant `C` such that every `u ∈ W^{2,p}(Ω)` solving `tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u = f ∈ Lᵖ(Ω)`
almost everywhere on `Ω` satisfies `‖D²u‖_{Lᵖ(K)} ≤ C (‖f‖_{Lᵖ(Ω)} + ‖∇u‖_{Lᵖ(Ω)} + ‖u‖_{Lᵖ(Ω)})`.
This is the estimate near a flat boundary portion
(`TauCeti.PDE.exists_lpNorm_iteratedGradient_le_of_memVMO_of_inter_eq`) on a ball inside `Ω` and
inside a half-space, which meets no boundary of `Ω`. -/
theorem exists_lpNorm_iteratedGradient_le_of_memVMO_of_ball_subset {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 2 < p) (hp_top : p ≠ ⊤) {Omega : Opens E} {x : E} {ρ : ℝ}
    (hρΩ : ball x ρ ⊆ (Omega : Set E)) {K : Set E} (hK : IsCompact K) (hKρ : K ⊆ ball x ρ)
    {A : E → E →L[ℝ] E} (hA : MemVMO A volume) {Λ : ℝ≥0} (hAΛ : ∀ y ∈ ball x ρ, ‖A y‖ ≤ Λ)
    {lam : ℝ} (hlam : 0 < lam) (hell : ∀ y ∈ ball x ρ, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A y ξ, ξ⟫_ℝ)
    {b : E → E} {β : ℝ} (hb : AEStronglyMeasurable b (volume.restrict (Omega : Set E)))
    (hbβ : ∀ᵐ x ∂volume.restrict (Omega : Set E), ‖b x‖ ≤ β) {c₀ : E → ℝ} {κ : ℝ}
    (hc : AEStronglyMeasurable c₀ (volume.restrict (Omega : Set E)))
    (hcκ : ∀ᵐ x ∂volume.restrict (Omega : Set E), |c₀ x| ≤ κ) :
    ∃ C : ℝ, ∀ (u : Wkp volume Omega p 2) (f : Lp ℝ p (volume.restrict (Omega : Set E))),
      (∀ᵐ x ∂volume.restrict (Omega : Set E),
        traceCLM ℝ E (A x ∘L Wkp.iteratedGradient 1 u x) +
          ⟪b x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫_ℝ + c₀ x * Wkp.value 2 u x = f x) →
      lpNorm (Wkp.iteratedGradient 1 u) p (volume.restrict K) ≤
        C * (‖f‖ + ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ + ‖Wkp.value 2 u‖) := by
  -- Inside `B(x, ρ) ⊆ Ω`, the domain agrees with the half-space `{⟪x, ν⟫ - ρ < ⟪y, ν⟫}`.
  set ν : E := EuclideanSpace.single 0 1
  have hν : ‖ν‖ = 1 := by simp [ν]
  let B : Opens E := ⟨ball x ρ, isOpen_ball⟩
  let H : Opens E := ⟨{y | ⟪x, ν⟫_ℝ - ρ < ⟪y, ν⟫_ℝ}, isOpen_lt continuous_const (by fun_prop)⟩
  have hBH : (B : Set E) ⊆ H := fun y hy => by
    have h : |⟪y - x, ν⟫_ℝ| < ρ := (abs_real_inner_le_norm _ _).trans_lt <| by
      rw [hν, mul_one, ← dist_eq_norm]
      exact hy
    rw [inner_sub_left] at h
    simp only [H, Opens.coe_mk, mem_ofPred_eq]
    linarith [(abs_lt.1 h).1]
  have hΩB : (Omega : Set E) ∩ B = (H : Set E) ∩ B := by
    have hBΩ : (B : Set E) ⊆ Omega := hρΩ
    rw [inter_eq_right.2 hBΩ, inter_eq_right.2 hBH]
  -- On `B(x, ρ)` the coefficients are elliptic and bounded, in the sense of `ellipticCLMSet`.
  have hellB : ∀ y ∈ (B : Set E), A y ∈ ellipticCLMSet lam Λ := fun y hy =>
    mem_ellipticCLMSet_of_le_inner_of_norm_le (hell y hy) (hAΛ y hy)
  obtain ⟨C, hC⟩ := exists_lpNorm_iteratedGradient_le_of_memVMO_of_inter_eq hp hp_top hA hlam
    (ne_zero_of_norm_ne_zero (hν ▸ one_ne_zero)) (fun _ => Iff.rfl) hΩB hellB hK hKρ hb hbβ hc hcκ
  refine ⟨C, fun u f heq => ?_⟩
  -- A cut-off supported in `B(x, ρ) ⊆ Ω` puts `ψ u` in `W^{1,p}_0(Ω)`.
  have hu : ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ B →
      ∃ v : W1p0 volume Omega p, W1p.value (v : W1p volume Omega p)
        =ᵐ[volume.restrict (Omega : Set E)] fun y => ψ y * Wkp.value 2 u y := by
    intro ψ hψ hψc hψB
    obtain ⟨M, hM, hψM, hgradM⟩ := (hψ.of_le (by simp)).exists_abs_le_and_norm_gradient_le hψc
    refine ⟨⟨_, W1p.contDiffSMul_mem_w1p0Submodule_of_hasCompactSupport hp_top hψ hM
      (fun y _ => hψM y) (fun y _ => hgradM y) hψc (hψB.trans hρΩ) (Wkp.firstOrder 1 u)⟩, ?_⟩
    filter_upwards [W1p.value_contDiffSMul_ae hψ hM (fun y _ => hψM y) (fun y _ => hgradM y)
      (Wkp.firstOrder 1 u)] with y hy
    rw [hy, smul_eq_mul, Wkp.value_firstOrder]
  simpa only [inter_eq_right.2 (hKρ.trans hρΩ)] using hC u f hu heq

/-! ### The estimate on the whole half-space -/

/-- The arithmetic of the absorption: a bound `D ≤ B F + 2 B r⁻¹ G + 2 B r⁻² U` together with the
interpolation inequality `G ≤ ε D + (4 N² / ε) U` at the step `ε = r / (4 B + 1)` gives
`D ≤ (6 B + 16 B N² (4 B + 1)) (F + r⁻² U)`. -/
private theorem le_mul_add_of_le_add_mul_of_le_add {B N r D F G U : ℝ} (hB : 0 ≤ B) (hr : 0 < r)
    (hD0 : 0 ≤ D) (hF : 0 ≤ F) (hU : 0 ≤ U)
    (hD : D ≤ B * F + 2 * B * (r⁻¹ * G) + 2 * B * ((r ^ 2)⁻¹ * U))
    (hG : G ≤ r / (4 * B + 1) * D + 4 * N ^ 2 / (r / (4 * B + 1)) * U) :
    D ≤ (6 * B + 16 * B * N ^ 2 * (4 * B + 1)) * (F + (r ^ 2)⁻¹ * U) := by
  have hB1 : 0 < 4 * B + 1 := by linarith
  have h₁ : r⁻¹ * (r / (4 * B + 1)) = 1 / (4 * B + 1) := by field_simp
  have h₂ : r⁻¹ * (4 * N ^ 2 / (r / (4 * B + 1))) = 4 * N ^ 2 * (4 * B + 1) * (r ^ 2)⁻¹ := by
    field_simp
  have h₃ : 2 * B * (1 / (4 * B + 1)) ≤ 1 / 2 := by
    rw [mul_one_div, div_le_iff₀ hB1]
    linarith
  set V := (r ^ 2)⁻¹ * U
  have hV : 0 ≤ V := by positivity
  -- The gradient term is at most `D / 2 + 8 B N² (4 B + 1) V`.
  have hGr : 2 * B * (r⁻¹ * G) ≤ 1 / 2 * D + 8 * B * N ^ 2 * (4 * B + 1) * V := by
    calc 2 * B * (r⁻¹ * G)
        ≤ 2 * B * (r⁻¹ * (r / (4 * B + 1) * D + 4 * N ^ 2 / (r / (4 * B + 1)) * U)) := by
          gcongr
      _ = 2 * B * (r⁻¹ * (r / (4 * B + 1))) * D +
            2 * B * (r⁻¹ * (4 * N ^ 2 / (r / (4 * B + 1)))) * U := by ring
      _ = 2 * B * (1 / (4 * B + 1)) * D + 8 * B * N ^ 2 * (4 * B + 1) * V := by
          rw [h₁, h₂]
          ring
      _ ≤ 1 / 2 * D + 8 * B * N ^ 2 * (4 * B + 1) * V := by gcongr
  nlinarith [mul_nonneg hB hF, mul_nonneg hB hV,
    mul_nonneg (mul_nonneg (mul_nonneg hB (sq_nonneg N)) hB1.le) hF,
    mul_nonneg (mul_nonneg (mul_nonneg hB (sq_nonneg N)) hB1.le) hV]

/-- **The estimate on one ball, collected.** If on the ball `B(y, r₀)`

`‖D²u‖_{Lᵖ(H ∩ B(y, r₀/2))} ≤ C₁ (‖f‖ + r₀⁻¹ ‖∇u‖ + r₀⁻² ‖u‖)`, norms on `H ∩ B(y, r₀)`,

then the same holds for the extensions by zero off `H`, with the lower-order terms collected in
the single function `h = r₀⁻¹ |∇u| + r₀⁻² |u|` at the price of a factor `2`. -/
private theorem eLpNorm_indicator_norm_le_of_lpNorm_inter_ball_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {C₁ : ℝ≥0} {r₀ : ℝ} (hr₀ : 0 < r₀) {H : Opens E} (u : Wkp volume H p 2)
    (f : Lp ℝ p (volume.restrict (H : Set E))) {y : E}
    (hloc : lpNorm (Wkp.iteratedGradient 1 u) p
        (volume.restrict ((H : Set E) ∩ ball y (r₀ / 2))) ≤
      C₁ * (lpNorm f p (volume.restrict ((H : Set E) ∩ ball y r₀)) +
        r₀⁻¹ * lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)) p
          (volume.restrict ((H : Set E) ∩ ball y r₀)) +
        (r₀ ^ 2)⁻¹ * lpNorm (Wkp.value 2 u) p (volume.restrict ((H : Set E) ∩ ball y r₀)))) :
    eLpNorm ((H : Set E).indicator fun x => ‖Wkp.iteratedGradient 1 u x‖) p
        (volume.restrict (ball y (r₀ / 2))) ≤
      ENNReal.ofReal C₁ *
          eLpNorm ((H : Set E).indicator f) p (volume.restrict (ball y (2 * (r₀ / 2)))) +
        ENNReal.ofReal (2 * C₁) * eLpNorm ((H : Set E).indicator fun x =>
          r₀⁻¹ * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x‖ +
            (r₀ ^ 2)⁻¹ * ‖Wkp.value 2 u x‖) p (volume.restrict (ball y (2 * (r₀ / 2)))) := by
  have hHm : MeasurableSet (H : Set E) := H.isOpen.measurableSet
  set G := Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)
  set U := Wkp.value 2 u
  rw [show 2 * (r₀ / 2) = r₀ by ring, eLpNorm_indicator_eq_eLpNorm_restrict hHm.nullMeasurableSet,
    eLpNorm_indicator_eq_eLpNorm_restrict hHm.nullMeasurableSet,
    eLpNorm_indicator_eq_eLpNorm_restrict hHm.nullMeasurableSet, Measure.restrict_restrict hHm,
    Measure.restrict_restrict hHm]
  set μB := volume.restrict ((H : Set E) ∩ ball y r₀)
  have hsub : μB ≤ volume.restrict (H : Set E) := Measure.restrict_mono inter_subset_left le_rfl
  have hG : MemLp G p μB := (Lp.memLp G).mono_measure hsub
  have hU : MemLp U p μB := (Lp.memLp U).mono_measure hsub
  have hh : MemLp (fun x => r₀⁻¹ * ‖G x‖ + (r₀ ^ 2)⁻¹ * ‖U x‖) p μB :=
    (hG.norm.const_mul _).add (hU.norm.const_mul _)
  have hDm : MemLp (Wkp.iteratedGradient 1 u) p (volume.restrict ((H : Set E) ∩ ball y (r₀ / 2))) :=
    (Lp.memLp _).mono_measure (Measure.restrict_mono inter_subset_left le_rfl)
  -- Each lower-order term is at most the `Lᵖ` norm of `h`.
  have hGh : r₀⁻¹ * lpNorm G p μB ≤ lpNorm (fun x => r₀⁻¹ * ‖G x‖ + (r₀ ^ 2)⁻¹ * ‖U x‖) p μB := by
    rw [← lpNorm_const_smul_of_nonneg (inv_nonneg.2 hr₀.le)]
    exact lpNorm_mono_real hh fun x => by
      rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr₀.le)]
      exact le_add_of_nonneg_right (by positivity)
  have hUh : (r₀ ^ 2)⁻¹ * lpNorm U p μB ≤
      lpNorm (fun x => r₀⁻¹ * ‖G x‖ + (r₀ ^ 2)⁻¹ * ‖U x‖) p μB := by
    rw [← lpNorm_const_smul_of_nonneg (by positivity)]
    exact lpNorm_mono_real hh fun x => by
      rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
      exact le_add_of_nonneg_left (by positivity)
  have key : lpNorm (Wkp.iteratedGradient 1 u) p
      (volume.restrict ((H : Set E) ∩ ball y (r₀ / 2))) ≤ C₁ * lpNorm f p μB +
        2 * C₁ * lpNorm (fun x => r₀⁻¹ * ‖G x‖ + (r₀ ^ 2)⁻¹ * ‖U x‖) p μB := by
    refine hloc.trans ?_
    nlinarith [C₁.coe_nonneg]
  rw [eLpNorm_norm _ hDm.aestronglyMeasurable, ← ofReal_lpNorm hDm,
    ← ofReal_lpNorm ((Lp.memLp f).mono_measure hsub), ← ofReal_lpNorm hh,
    ← ENNReal.ofReal_mul C₁.coe_nonneg, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (mul_nonneg C₁.coe_nonneg lpNorm_nonneg)
      (mul_nonneg (by positivity) lpNorm_nonneg)]
  exact ENNReal.ofReal_le_ofReal key

/-- **From the estimate on balls to the global estimate.** Let `H ⊆ ℝ^{n+1}` be open and
`u ∈ W^{2,p}(H)`, `1 ≤ p < ∞`. If, on every ball `B(y, r₀)`,

`‖D²u‖_{Lᵖ(H ∩ B(y, r₀/2))} ≤ C₁ (‖f‖ + r₀⁻¹ ‖∇u‖ + r₀⁻² ‖u‖)`, norms on `H ∩ B(y, r₀)`,

then `‖D²u‖_{Lᵖ(H)} ≤ B ‖f‖ + 2 B r₀⁻¹ ‖∇u‖ + 2 B r₀⁻² ‖u‖` with `B = 2 · 2^{n+1} C₁`, norms on
`H`. -/
private theorem norm_iteratedGradient_le_of_lpNorm_inter_ball_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ⊤) {C₁ : ℝ≥0} {r₀ : ℝ} (hr₀ : 0 < r₀) {H : Opens E} (u : Wkp volume H p 2)
    (f : Lp ℝ p (volume.restrict (H : Set E)))
    (hloc : ∀ y, lpNorm (Wkp.iteratedGradient 1 u) p
        (volume.restrict ((H : Set E) ∩ ball y (r₀ / 2))) ≤
      C₁ * (lpNorm f p (volume.restrict ((H : Set E) ∩ ball y r₀)) +
        r₀⁻¹ * lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)) p
          (volume.restrict ((H : Set E) ∩ ball y r₀)) +
        (r₀ ^ 2)⁻¹ * lpNorm (Wkp.value 2 u) p (volume.restrict ((H : Set E) ∩ ball y r₀)))) :
    ‖Wkp.iteratedGradient 1 u‖ ≤ 2 * 2 ^ (n + 1) * C₁ * ‖f‖ +
      2 * (2 * 2 ^ (n + 1) * C₁) * (r₀⁻¹ * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖) +
      2 * (2 * 2 ^ (n + 1) * C₁) * ((r₀ ^ 2)⁻¹ * ‖Wkp.value 2 u‖) := by
  have hHm : MeasurableSet (H : Set E) := H.isOpen.measurableSet
  set D := Wkp.iteratedGradient 1 u
  set G := Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)
  set U := Wkp.value 2 u
  set h : E → ℝ := fun x => r₀⁻¹ * ‖G x‖ + (r₀ ^ 2)⁻¹ * ‖U x‖
  have hh : MemLp h p (volume.restrict (H : Set E)) :=
    ((Lp.memLp G).norm.const_mul _).add ((Lp.memLp U).norm.const_mul _)
  -- Sum the ball estimates over the whole space.
  have hcov := eLpNorm_le_of_ae_eLpNorm_restrict_ball_le_add (μ := volume) (Fact.out : 1 ≤ p)
    hp_top ((aestronglyMeasurable_indicator_iff hHm).2 (Lp.aestronglyMeasurable D).norm)
    ((aestronglyMeasurable_indicator_iff hHm).2 (Lp.aestronglyMeasurable f))
    ((aestronglyMeasurable_indicator_iff hHm).2 hh.aestronglyMeasurable) one_le_two
    (half_pos hr₀) (Filter.Eventually.of_forall fun y =>
      eLpNorm_indicator_norm_le_of_lpNorm_inter_ball_le hr₀ u f (hloc y))
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hHm.nullMeasurableSet,
    eLpNorm_indicator_eq_eLpNorm_restrict hHm.nullMeasurableSet,
    eLpNorm_indicator_eq_eLpNorm_restrict hHm.nullMeasurableSet,
    eLpNorm_norm _ (Lp.aestronglyMeasurable D), finrank_euclideanSpace_fin] at hcov
  have hf' : eLpNorm f p (volume.restrict (H : Set E)) ≠ ⊤ := Lp.eLpNorm_ne_top f
  have hh' : eLpNorm h p (volume.restrict (H : Set E)) ≠ ⊤ := hh.eLpNorm_ne_top
  have hcov' := ENNReal.toReal_mono (by finiteness) hcov
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal zero_le_two,
    ENNReal.toReal_ofReal C₁.coe_nonneg, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofNat] at hcov'
  -- The `Lᵖ` norm of `h` on `H` is at most `r₀⁻¹ ‖∇u‖ + r₀⁻² ‖u‖`.
  have hhn : lpNorm h p (volume.restrict (H : Set E)) ≤ r₀⁻¹ * ‖G‖ + (r₀ ^ 2)⁻¹ * ‖U‖ := by
    refine (lpNorm_add_le ((Lp.memLp G).norm.const_mul _) Fact.out).trans ?_
    rw [Lp.norm_eq_lpNorm_of_ae_eq .rfl, Lp.norm_eq_lpNorm_of_ae_eq .rfl]
    gcongr
    · exact lpNorm_le_mul_lpNorm_of_ae_le_mul ((Lp.aestronglyMeasurable G).norm.const_mul _)
        (Lp.memLp G) (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (by positivity)])
    · exact lpNorm_le_mul_lpNorm_of_ae_le_mul ((Lp.aestronglyMeasurable U).norm.const_mul _)
        (Lp.memLp U) (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (by positivity)])
  rw [Lp.norm_eq_lpNorm_of_ae_eq .rfl, Lp.norm_eq_lpNorm_of_ae_eq .rfl]
  refine (toReal_eLpNorm.symm.trans_le hcov').trans ?_
  rw [toReal_eLpNorm, toReal_eLpNorm]
  have : (0 : ℝ) ≤ 2 * 2 ^ (n + 1) * C₁ := by positivity
  nlinarith [lpNorm_nonneg (f := (f : E → ℝ)) (p := p) (μ := volume.restrict (H : Set E))]

/-- **The Calderón–Zygmund estimate on a half-space for coefficients of vanishing mean
oscillation.** Let `2 < p < ∞` and `0 < λ ≤ Λ`. There is a constant `C`, depending only on `n`,
`p`, `λ` and `Λ`, with the following property. Let `a` be a coefficient matrix on `ℝ^{n+1}`,
uniformly elliptic with the constants `λ, Λ`, whose operators `a(x)` have vanishing mean
oscillation. Then there is a radius `r₀ > 0` such that for every half-space
`H = {x | c₀ < ⟪x, ν⟫}` with `ν ≠ 0`, every `u ∈ W^{2,p}(H)` vanishing on the boundary
hyperplane, in the sense that its first-order part lies in `W^{1,p}_0(H)`, with
`∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu = f ∈ Lᵖ(H)` almost everywhere on `H` satisfies

`‖D²u‖_{Lᵖ(H)} ≤ C (‖f‖_{Lᵖ(H)} + r₀⁻² ‖u‖_{Lᵖ(H)})`.

The radius `r₀` is that of the estimate near a flat boundary portion,
`TauCeti.PDE.exists_lpNorm_iteratedGradient_inter_ball_le_of_memVMO`, and does not depend on `H`.
This is the half-space counterpart of the whole-space estimate
`TauCeti.PDE.exists_norm_iteratedGradient_le_of_sum_mul_inner_eq_of_memVMO`. -/
theorem exists_norm_iteratedGradient_le_of_memVMO_of_inner_lt {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 2 < p) (hp_top : p ≠ ⊤) (lam Lam : ℝ) :
    ∃ C : ℝ≥0, ∀ {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ},
      MemVMO (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
      UniformlyEllipticOn univ a lam Lam →
      ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ {H : Opens E} {ν : E} {c₀ : ℝ}, ν ≠ 0 →
      (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) →
      ∀ u : Wkp volume H p 2, Wkp.firstOrder 1 u ∈ w1p0Submodule volume H p →
      ∀ f : Lp ℝ p (volume.restrict (H : Set E)),
        (∀ᵐ x ∂volume.restrict (H : Set E),
          ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ = f x) →
        ‖Wkp.iteratedGradient 1 u‖ ≤ C * (‖f‖ + (r₀ ^ 2)⁻¹ * ‖Wkp.value 2 u‖) := by
  obtain ⟨C₁, hC₁⟩ :=
    exists_lpNorm_iteratedGradient_inter_ball_le_of_memVMO (n := n) hp hp_top lam Lam
  -- `B` is the constant of the global estimate with the gradient still on the right side.
  set B : ℝ≥0 := 2 * 2 ^ (n + 1) * C₁
  refine ⟨6 * B + 16 * B * ((n + 1 : ℕ) : ℝ≥0) ^ 2 * (4 * B + 1), fun {a} hvmo hell => ?_⟩
  obtain ⟨r₀, hr₀, hloc⟩ := hC₁ hvmo hell
  refine ⟨r₀, hr₀, fun {H ν c₀} hν hH u hu f heq => ?_⟩
  have hD := norm_iteratedGradient_le_of_lpNorm_inter_ball_le hp_top hr₀ u f
    (fun y => hloc (x₀ := y) le_rfl hν hH rfl u
      (fun ψ hψ hψc _ => by
        obtain ⟨v, hv⟩ := W1p.exists_w1p0_value_ae_eq_mul_of_mem_w1p0Submodule hψ hψc hu
        exact ⟨v, hv.trans (by simp)⟩)
      f (ae_restrict_of_ae_restrict_of_subset inter_subset_left heq))
  -- Absorb the gradient by the interpolation inequality with the step `r₀ / (4 B + 1)`.
  have hG := Wkp.norm_iteratedGradient_lowerOrder_le_of_inner_lt hp_top hν hH hu
    (show 0 < r₀ / (4 * B + 1) by positivity)
  rw [finrank_euclideanSpace_fin] at hG
  push_cast at hG
  have hB : (B : ℝ) = 2 * 2 ^ (n + 1) * C₁ := by simp [B]
  rw [← hB] at hD
  push_cast
  exact le_mul_add_of_le_add_mul_of_le_add B.coe_nonneg hr₀ (norm_nonneg _) (norm_nonneg _)
    (norm_nonneg _) hD hG

end PDE

end TauCeti
