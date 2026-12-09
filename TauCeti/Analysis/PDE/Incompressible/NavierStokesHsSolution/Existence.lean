/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.NavierStokesHsSolution
public import TauCeti.Analysis.PDE.Incompressible.Truncated.Convergence
import TauCeti.Analysis.Calculus.Deriv.Slope
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.InnerProductSpace.Complexification.Conj
import TauCeti.Analysis.PDE.Incompressible.HelmholtzWeyl
import TauCeti.Analysis.PDE.Incompressible.Solenoidal
import TauCeti.Analysis.Sobolev.BesselPotential.Distribution
import TauCeti.Analysis.Sobolev.BesselPotential.Ehrling
import TauCeti.Analysis.Sobolev.WeakDeriv.ContinuousRepresentative
import TauCeti.MeasureTheory.Function.Lp.LinearIsometry

/-!
# Kato's theorem for the Navier–Stokes and Euler equations in `Hˢ`

Let `s > d / 2 + 1`, where `d` is the dimension of `E`. This file proves local well-posedness of
the Navier–Stokes equations with viscosity `ν ≥ 0` in `Hˢ`, for `Hˢ` solutions in the sense of
`TauCeti.IsNavierStokesHsSolution`; `ν = 0` gives the Euler equations. Every constant depends only
on `s` and `E`, never on `ν`.

* **Existence** (`TauCeti.exists_isNavierStokesHsSolution`): for real solenoidal `w₀ ∈ Hˢ` and
  `2 C T ‖w₀‖ ≤ 1` there is a solution on `[0, T]`, with a pressure, whose lift `w` to `Hˢ` is
  continuous in time, with `w(0) = w₀` and `‖w(t)‖ ≤ ‖w₀‖ / (1 - C t ‖w₀‖) ≤ 2 ‖w₀‖`. As for every
  `Hˢ` solution, `w ∈ C([0, T]; Hˢ) ∩ C¹([0, T]; H^{s-2})`.
* **Continuous dependence** (`TauCeti.tendstoUniformlyOn_of_isNavierStokesHsSolution`), for
  `s ≥ 2`: if `ws k (0) → w(0)` in `Hˢ` and `2 C T ‖w(0)‖ < 1`, then `ws k → w` uniformly on
  `[0, T]` in `Hˢ`.
* **The inviscid limit**, for `s ≥ 2`: with the same data,
  `‖w^ν(t) - w⁰(t)‖_{L²} ≤ C ν t ‖w(0)‖ e^{C ‖w(0)‖ t}`
  (`TauCeti.norm_inclusion_sub_le_of_isNavierStokesHsSolution`), and `w^ν → w⁰` uniformly on
  `[0, T]` in `Hʳ` for every `r < s` as `ν → 0⁺`
  (`TauCeti.tendstoUniformlyOn_inclusion_of_isNavierStokesHsSolution`).

The solution is the uniform limit of the solutions of the Fourier-truncated equations with data
`P_n w₀`, which are Cauchy in `C([0, T]; Hˢ)` by the Bona–Smith argument
(`TauCeti.uniformCauchySeqOn_of_isTruncatedNavierStokesSolution`). The truncated fields converge
uniformly in `H^{s-2}` to `-ℙ ((w · ∇) w) + ν Δ w`, so the limit is differentiable in `H^{s-2}`
(`TauCeti.hasDerivWithinAt_of_tendstoUniformlyOn`). The continuous representative of `ℙ ((w · ∇) w)`
is `(w · ∇) w + ∇p` for a pressure `p` by the Helmholtz–Weyl decomposition
(`TauCeti.exists_toZeroAtInfty_lerayProjectionCLM_eq`). For continuous dependence and the inviscid
limit, uniqueness (`TauCeti.IsNavierStokesHsSolution.eqOn`) identifies every solution with the
limit of the truncated solutions, and the estimates for the truncated solutions pass to the limit.

## Main declarations

* `TauCeti.exists_isNavierStokesHsSolution`: Kato's theorem.
* `TauCeti.tendstoUniformlyOn_of_isNavierStokesHsSolution`: continuous dependence on the data.
* `TauCeti.norm_inclusion_sub_le_of_isNavierStokesHsSolution`: the `L²` rate of the inviscid
  limit.
* `TauCeti.tendstoUniformlyOn_inclusion_of_isNavierStokesHsSolution`: the inviscid limit in `Hʳ`,
  `r < s`.
* `TauCeti.lerayProjectionCLM_eq_self_of_trace_fderiv_eq_zero`: a field of `Hˢ` with a real
  divergence-free representative is solenoidal.

## References

* T. Kato, *Nonstationary flows of viscous and ideal fluids in `ℝ³`*, J. Funct. Anal. **9** (1972),
  296–305.
* T. Kato, *Quasi-linear equations of evolution, with applications to partial differential
  equations*, Lecture Notes in Math. **448**, Springer, 1975, 25–70.
* J. L. Bona and R. Smith, *The initial-value problem for the Korteweg–de Vries equation*, Philos.
  Trans. Roy. Soc. London Ser. A **278** (1975), 555–601 (the regularized data `P_m b`).
* A. J. Majda and A. L. Bertozzi, *Vorticity and Incompressible Flow*, Cambridge University Press,
  2002, Chapter 3.
* J. Bedrossian and V. Vicol, *The Mathematical Analysis of the Incompressible Euler and
  Navier–Stokes Equations*, Graduate Studies in Math. **225**, AMS, 2022, Chapter 4.
-/

public section

noncomputable section

open MeasureTheory Module Filter Topology InnerProductSpace WithLp
open Set hiding inclusion
open scoped BesselPotentialSpace Gradient InnerProductSpace SchwartzMap

namespace TauCeti

/-- **Derivatives of uniform limits on a convex set.** Let `f n` have derivative `f' n τ` within a
convex set `D` at every `τ ∈ D`, converge pointwise on `D` to `g`, and let `f' n` converge
uniformly on `D` to a function `g'` continuous on `D`. Then `g` has derivative `g' t` within `D`
at every `t ∈ D`. Unlike `hasDerivAt_of_tendstoUniformlyOn`, `D` need not be open, so this applies
on closed intervals. -/
theorem hasDerivWithinAt_of_tendstoUniformlyOn {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {D : Set ℝ} (hD : Convex ℝ D) {f f' : ℕ → ℝ → V} {g g' : ℝ → V}
    (hf : ∀ n, ∀ τ ∈ D, HasDerivWithinAt (f n) (f' n τ) D τ)
    (hfg : ∀ τ ∈ D, Tendsto (fun n ↦ f n τ) atTop (𝓝 (g τ)))
    (hf' : TendstoUniformlyOn f' g' atTop D) (hg' : ContinuousOn g' D) {t : ℝ} (ht : t ∈ D) :
    HasDerivWithinAt g (g' t) D t := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hgδ⟩ := Metric.continuousWithinAt_iff.1 (hg' t ht) (ε / 3) (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (Metric.tendstoUniformlyOn_iff.1 hf' (ε / 3) (by positivity))
  refine ⟨δ, hδ, fun {τ} hτ hτt ↦ ?_⟩
  -- the slopes of `f n` between `t` and `τ` are within `2ε/3` of `g' t`
  have hsl (n : ℕ) (hn : N ≤ n) : ‖slope (f n) t τ - g' t‖ ≤ ε / 3 + ε / 3 := by
    refine Convex.norm_slope_sub_le_of_norm_hasDerivWithin_sub_le (hD.inter (convex_ball t δ))
      (fun σ hσ ↦ (hf n σ hσ.1).mono inter_subset_left) (fun σ hσ ↦ ?_)
      ⟨ht, Metric.mem_ball_self hδ⟩ ⟨hτ.1, hτt⟩ (Ne.symm hτ.2)
    rw [← dist_eq_norm]
    exact (dist_triangle _ (g' σ) _).trans (add_le_add (by rw [dist_comm]; exact
      (hN n hn σ hσ.1).le) (hgδ hσ.1 hσ.2).le)
  have hlim : Tendsto (fun n ↦ slope (f n) t τ - g' t) atTop (𝓝 (slope g t τ - g' t)) := by
    simp only [slope_def_module]
    exact (((hfg τ hτ.1).sub (hfg t ht)).const_smul _).sub_const _
  rw [dist_eq_norm]
  exact (le_of_tendsto hlim.norm (eventually_atTop.2 ⟨N, hsl⟩)).trans_lt (by linarith)

open BesselPotentialSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {s : ℝ}

local notation "E_ℂ" => WithLp 2 (Complexification E)

/-! ### Real fields and their Leray projections -/

/-- A field of `Hʳ`, `r > d / 2`, whose continuous representative is real is fixed by
conjugation. -/
theorem complexConjCLM_eq_self_of_toZeroAtInfty_eq {r : ℝ} (hr : (finrank ℝ E : ℝ) < 2 * r)
    {y : H^{r}(E, E_ℂ)} {G : E → E}
    (hy : ∀ x, toZeroAtInfty hr y x = complexificationOfRealₗᵢ E (G x)) :
    complexConjCLM E r y = y := by
  refine toZeroAtInfty_injective (hs := hr) (ZeroAtInftyContinuousMap.ext fun x ↦ ?_)
  rw [toZeroAtInfty_complexConjCLM, hy]
  rw [complexificationOfRealₗᵢ_apply]
  exact complexificationConj_toLp_ofReal (G x)

/-- The distribution of a field of `Hʳ` with real continuous representative `G` is the
complexification of the `L²` class of `G`. -/
private theorem toDistr_eq_compLpₗᵢ {r : ℝ} (hr : (finrank ℝ E : ℝ) < 2 * r)
    {y : H^{r}(E, E_ℂ)} {G : E → E}
    (hy : ∀ x, toZeroAtInfty hr y x = complexificationOfRealₗᵢ E (G x)) :
    y.toDistr = (complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume
      ((memLp_two_of_toZeroAtInfty_eq_complexificationOfReal hr hy).toLp G) := by
  have hG2 := memLp_two_of_toZeroAtInfty_eq_complexificationOfReal hr hy
  rw [← toTemperedDistribution_inclusionLp (nonneg_of_finrank_lt_two_mul hr),
    inclusionLp_eq_compLp_toLp_of_toZeroAtInfty_eq_complexificationOfReal hr hy]
  congr 1
  refine Lp.ext ?_
  filter_upwards [(complexificationOfRealₗᵢ E).toContinuousLinearMap.coeFn_compLp
      (hG2.toLp G), LinearIsometry.coeFn_compLpₗᵢ (complexificationOfRealₗᵢ E) (hG2.toLp G)]
    with x h₁ h₂
  rw [h₁, h₂]
  rfl

/-- The `L²` Leray projection of the real field `G` of `y` is the real field of `ℙy`. -/
private theorem ae_eq_of_lerayProjectionCLM {r : ℝ} (hr : (finrank ℝ E : ℝ) < 2 * r)
    {y : H^{r}(E, E_ℂ)} {G Q : E → E}
    (hy : ∀ x, toZeroAtInfty hr y x = complexificationOfRealₗᵢ E (G x))
    (hQ : ∀ x, toZeroAtInfty hr (lerayProjectionCLM r y) x = complexificationOfRealₗᵢ E (Q x)) :
    ⇑(lerayProjection volume
      ((memLp_two_of_toZeroAtInfty_eq_complexificationOfReal hr hy).toLp G)) =ᵐ[volume] Q := by
  have hG2 := memLp_two_of_toZeroAtInfty_eq_complexificationOfReal hr hy
  have hQ2 := memLp_two_of_toZeroAtInfty_eq_complexificationOfReal hr hQ
  have hy' := toDistr_eq_compLpₗᵢ hr hy
  have h₁ : (((complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume
      (lerayProjection volume (hG2.toLp G)) : Lp E_ℂ 2 (volume : Measure E)) : 𝓢'(E, E_ℂ)) =
      ((complexificationOfRealₗᵢ E).toContinuousLinearMap.compLp (hQ2.toLp Q) :
        Lp E_ℂ 2 (volume : Measure E)) := by
    rw [← toDistr_lerayProjectionCLM_eq_compLpₗᵢ_lerayProjection hy',
      ← inclusionLp_eq_compLp_toLp_of_toZeroAtInfty_eq_complexificationOfReal hr hQ,
      toTemperedDistribution_inclusionLp]
  rw [Lp.toTemperedDistribution_eq_toTemperedDistribution_iff] at h₁
  filter_upwards [h₁, LinearIsometry.coeFn_compLpₗᵢ (complexificationOfRealₗᵢ E)
      (lerayProjection volume (hG2.toLp G)),
    (complexificationOfRealₗᵢ E).toContinuousLinearMap.coeFn_compLp (hQ2.toLp Q),
    hQ2.coeFn_toLp] with x h₂ h₃ h₄ h₅
  rw [h₃, h₄, h₅] at h₂
  exact (complexificationOfRealₗᵢ E).injective h₂

/-- **The pressure.** For `r > d / 2` and a field `y ∈ Hʳ` whose continuous representative is the
complexification of a real field `G`, the continuous representative of the Leray projection `ℙy`
is the complexification of `G + ∇p` for a differentiable `p : E → ℝ`. This is the Helmholtz–Weyl
decomposition `G = ℙG - ∇p` of `L²`, where `∇p = ℙG - G` is continuous. -/
theorem exists_toZeroAtInfty_lerayProjectionCLM_eq {r : ℝ} (hr : (finrank ℝ E : ℝ) < 2 * r)
    {y : H^{r}(E, E_ℂ)} {G : E → E}
    (hy : ∀ x, toZeroAtInfty hr y x = complexificationOfRealₗᵢ E (G x)) :
    ∃ p : E → ℝ, Differentiable ℝ p ∧ ∀ x, toZeroAtInfty hr (lerayProjectionCLM r y) x =
      complexificationOfRealₗᵢ E (G x + ∇ p x) := by
  have hPc : complexConjCLM E r (lerayProjectionCLM r y) = lerayProjectionCLM r y := by
    rw [← lerayProjectionCLM_complexConjCLM, complexConjCLM_eq_self_of_toZeroAtInfty_eq hr hy]
  set Q : E → E := fun x ↦ complexificationReCLM E (toZeroAtInfty hr (lerayProjectionCLM r y) x)
  have hQ : ∀ x, toZeroAtInfty hr (lerayProjectionCLM r y) x = complexificationOfRealₗᵢ E (Q x) :=
    toZeroAtInfty_eq_complexificationOfReal_of_complexConjCLM_eq hr hPc
  have hG2 := memLp_two_of_toZeroAtInfty_eq_complexificationOfReal hr hy
  have hGc : Continuous G := by
    have h : G = fun x ↦ complexificationReCLM E (toZeroAtInfty hr y x) :=
      funext fun x ↦ by rw [hy, complexificationReCLM_complexificationOfRealₗᵢ]
    rw [h]
    exact (complexificationReCLM E).continuous.comp (toZeroAtInfty hr y).continuous
  have hQc : Continuous Q :=
    (complexificationReCLM E).continuous.comp (toZeroAtInfty hr _).continuous
  obtain ⟨q, hq⟩ := (lerayProjection_eq_iff_exists_hasWeakFDerivOn
    (lerayProjection_apply_mem (μ := (volume : Measure E)) (hG2.toLp G))).1 rfl
  have hae : ⇑(lerayProjection volume (hG2.toLp G)) =ᵐ[volume] Q :=
    ae_eq_of_lerayProjectionCLM hr hy hQ
  have hq' : HasWeakFDerivOn volume ⊤ q fun x ↦ innerSL ℝ (G x - Q x) := by
    refine hq.congr_ae_deriv ?_
    simp only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ]
    filter_upwards [Lp.coeFn_sub (hG2.toLp G) (lerayProjection volume (hG2.toLp G)),
      hG2.coeFn_toLp, hae] with x h₁ h₂ h₃
    rw [h₁, Pi.sub_apply, h₂, h₃]
  obtain ⟨g, -, -, hg⟩ := hq'.exists_contDiffOn_one_ae_eq
    ((innerSL ℝ).continuous.comp (hGc.sub hQc)).continuousOn
  have hgrad (x : E) : HasGradientAt (-g) (Q x - G x) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert (hg x (by simp)).neg using 1
    ext z
    simp only [InnerProductSpace.toDual_apply_apply, neg_apply,
      innerSL_apply_apply, inner_sub_left]
    ring
  refine ⟨-g, fun x ↦ (hgrad x).differentiableAt, fun x ↦ ?_⟩
  rw [hQ x, (hgrad x).gradient, add_sub_cancel]

/-! ### The limit field -/

/-- The nonlinear term `-ℙ((u · ∇) u) ∈ H^{s-1}` of `u ∈ Hˢ`. -/
private def nonlinearTerm (hs : (finrank ℝ E : ℝ) + 2 < 2 * s) (u : H^{s}(E, E_ℂ)) :
    H^{s - 1}(E, E_ℂ) :=
  -lerayProjectionCLM (s - 1) (convectiveCLM
    (by exact_mod_cast (by linarith : (finrank ℝ E : ℝ) < 2 * (s - 1)))
    (inclusion (by linarith) u) (inclusion (r := s - 1 + 1) (by linarith) u))

/-- The right side `-ℙ((u · ∇) u) + νΔu ∈ H^{s-2}` of the Navier–Stokes equations. -/
private def limitField (hs : (finrank ℝ E : ℝ) + 2 < 2 * s) (ν : ℝ) (u : H^{s}(E, E_ℂ)) :
    H^{s - 2}(E, E_ℂ) :=
  inclusion (by linarith) (nonlinearTerm hs u) +
    (ν : ℂ) • laplacianCLM (s - 2) (u.copy (s - 2 + 2) (by ring))

/-- For a band-limited real solenoidal field `x`, the convective term `(x · ∇) P_N x` of the
truncated equations is `(x · ∇) x` in `H^{s-1}`. -/
private theorem inclusion_convectiveCLM_truncationCLM (hs : (finrank ℝ E : ℝ) + 2 < 2 * s)
    {N : ℝ} {x : H^{s}(E, E_ℂ)} (hx : truncatedSolenoidalRealProjectionCLM N s x = x) :
    inclusion (r := s - 1) (by linarith) (convectiveCLM
      (by exact_mod_cast (by linarith : (finrank ℝ E : ℝ) < 2 * s)) x
        (truncationCLM N (s + 1) s x)) =
      convectiveCLM (by exact_mod_cast (by linarith : (finrank ℝ E : ℝ) < 2 * (s - 1)))
        (inclusion (by linarith) x) (inclusion (r := s - 1 + 1) (by linarith) x) := by
  have hs0 : (finrank ℝ E : ℝ) < 2 * s := by linarith
  have hs1 : (finrank ℝ E : ℝ) < 2 * (s - 1) := by linarith
  obtain ⟨-, -, hc⟩ := truncatedSolenoidalRealProjectionCLM_eq_self_iff.1 hx
  have hU := toZeroAtInfty_eq_complexificationOfReal_of_complexConjCLM_eq hs0 hc
  refine toZeroAtInfty_injective (hs := hs1) (ZeroAtInftyContinuousMap.ext fun z ↦ ?_)
  rw [toZeroAtInfty_inclusion (hs := hs0), toZeroAtInfty_convectiveCLM hs0 hU
      (toZeroAtInfty_truncationCLM_of_truncatedSolenoidalRealProjectionCLM_eq hs0 (by linarith)
        hx),
    toZeroAtInfty_convectiveCLM hs1
      (fun z ↦ by rw [toZeroAtInfty_inclusion (hs := hs0)]; exact hU z)
      (fun z ↦ by rw [toZeroAtInfty_inclusion (hs := hs0)]; exact hU z)]

/-- On a band-limited real solenoidal field `x`, the right side of the truncated equations differs
from that of the Navier–Stokes equations in `H^{s-2}` only by the high frequencies `‖ξ‖ > N` of the
nonlinear term. -/
private theorem norm_inclusion_truncatedNavierStokesField_sub_le
    (hs : (finrank ℝ E : ℝ) + 2 < 2 * s) (ν : ℝ) {N : ℝ} (hN : 0 ≤ N) {x : H^{s}(E, E_ℂ)}
    (hx : truncatedSolenoidalRealProjectionCLM N s x = x) :
    ‖inclusion (r := s - 2) (by linarith) (truncatedNavierStokesField (by linarith) ν N x) -
      limitField hs ν x‖ ≤ (1 + N ^ 2) ^ (-(1 / 2) : ℝ) * ‖nonlinearTerm hs x‖ := by
  obtain ⟨hN', -, -⟩ := truncatedSolenoidalRealProjectionCLM_eq_self_iff.1 hx
  have h₁ : inclusion (r := s - 2) (by linarith) (truncationCLM N s s (lerayProjectionCLM s
      (convectiveCLM (by exact_mod_cast (by linarith : (finrank ℝ E : ℝ) < 2 * s)) x
        (truncationCLM N (s + 1) s x)))) =
      -truncationCLM N (s - 2) (s - 1) (nonlinearTerm hs x) := by
    rw [inclusion_truncationCLM, ← truncationCLM_inclusion (s := s - 1) (by linarith),
      ← lerayProjectionCLM_inclusion, inclusion_convectiveCLM_truncationCLM hs hx, nonlinearTerm,
      map_neg, neg_neg]
  rw [truncatedNavierStokesField_def, map_add, map_neg, map_smul, h₁,
    inclusion_laplacianTruncationCLM_eq hN', limitField, neg_neg, add_sub_add_right_eq_sub,
    norm_sub_rev]
  have h := norm_inclusion_sub_truncationCLM_le (r := s - 2) (s := s - 1) (by linarith) hN
    (nonlinearTerm hs x)
  rwa [show (s - 2 - (s - 1)) / 2 = -(1 / 2) by ring] at h

/-- The nonlinear term is quadratic. -/
private theorem exists_norm_nonlinearTerm_le (hs : (finrank ℝ E : ℝ) + 2 < 2 * s) :
    ∃ K, 0 ≤ K ∧ ∀ x y : H^{s}(E, E_ℂ), ‖nonlinearTerm hs x‖ ≤ K * ‖x‖ ^ 2 ∧
      ‖nonlinearTerm hs x - nonlinearTerm hs y‖ ≤ K * (‖x‖ + ‖y‖) * ‖x - y‖ := by
  set β := convectiveCLM (E := E)
    (by exact_mod_cast (by linarith : (finrank ℝ E : ℝ) < 2 * (s - 1)))
  set j : H^{s}(E, E_ℂ) →L[ℂ] H^{s - 1}(E, E_ℂ) := inclusion (by linarith)
  set k : H^{s}(E, E_ℂ) →L[ℂ] H^{s - 1 + 1}(E, E_ℂ) := inclusion (by linarith)
  have hn (z : H^{s}(E, E_ℂ)) :
      nonlinearTerm hs z = -lerayProjectionCLM (s - 1) (β (j z) (k z)) := rfl
  have hB (z₁ z₂ : H^{s}(E, E_ℂ)) : ‖β (j z₁) (k z₂)‖ ≤ ‖β‖ * ‖z₁‖ * ‖z₂‖ :=
    (β.le_opNorm₂ _ _).trans (by gcongr <;> exact norm_inclusion_apply_le _ _)
  refine ⟨‖β‖, β.opNorm_nonneg, fun x y ↦ ⟨?_, ?_⟩⟩
  · rw [hn, norm_neg, sq, ← mul_assoc]
    exact (norm_lerayProjectionCLM_apply_le _).trans (hB x x)
  · have hβ : nonlinearTerm hs x - nonlinearTerm hs y =
        -lerayProjectionCLM (s - 1) (β (j (x - y)) (k x) + β (j y) (k (x - y))) := by
      rw [hn, hn]
      simp only [map_sub, sub_apply, map_add]
      abel
    rw [hβ, norm_neg]
    refine (norm_lerayProjectionCLM_apply_le _).trans ((norm_add_le _ _).trans ?_)
    calc _ ≤ ‖β‖ * ‖x - y‖ * ‖x‖ + ‖β‖ * ‖y‖ * ‖x - y‖ := add_le_add (hB _ _) (hB _ _)
      _ = ‖β‖ * (‖x‖ + ‖y‖) * ‖x - y‖ := by ring

/-- The limit field is locally Lipschitz. -/
private theorem exists_norm_limitField_sub_le (hs : (finrank ℝ E : ℝ) + 2 < 2 * s) :
    ∃ K, 0 ≤ K ∧ ∀ (ν : ℝ) (x y : H^{s}(E, E_ℂ)), ‖nonlinearTerm hs x‖ ≤ K * ‖x‖ ^ 2 ∧
      ‖limitField hs ν x - limitField hs ν y‖ ≤ K * (‖x‖ + ‖y‖ + |ν|) * ‖x - y‖ := by
  obtain ⟨K, hK, h⟩ := exists_norm_nonlinearTerm_le hs
  set Δ := laplacianCLM (E := E) (F := E_ℂ) (s - 2)
  refine ⟨K + ‖Δ‖, by positivity, fun ν x y ↦ ⟨(h x y).1.trans (by gcongr; simp), ?_⟩⟩
  have hd : limitField hs ν x - limitField hs ν y = inclusion (r := s - 2) (by linarith)
      (nonlinearTerm hs x - nonlinearTerm hs y) +
        (ν : ℂ) • Δ ((x - y).copy (s - 2 + 2) (by ring)) := by
    simp only [limitField, map_sub, copy_sub, smul_sub, Δ]
    abel
  have hΔ : ‖(ν : ℂ) • Δ ((x - y).copy (s - 2 + 2) (by ring))‖ ≤ |ν| * ‖Δ‖ * ‖x - y‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
    gcongr
    exact (Δ.le_opNorm _).trans_eq (by rw [norm_copy])
  rw [hd]
  calc _ ≤ K * (‖x‖ + ‖y‖) * ‖x - y‖ + |ν| * ‖Δ‖ * ‖x - y‖ :=
        (norm_add_le _ _).trans (add_le_add ((norm_inclusion_apply_le _ _).trans (h x y).2) hΔ)
    _ ≤ _ := by
        nlinarith [mul_nonneg (mul_nonneg hK (abs_nonneg ν)) (norm_nonneg (x - y)),
          mul_nonneg (mul_nonneg (norm_nonneg Δ) (add_nonneg (norm_nonneg x) (norm_nonneg y)))
            (norm_nonneg (x - y))]

/-- The limit field is continuous, by its local Lipschitz bound. -/
private theorem continuous_limitField (hs : (finrank ℝ E : ℝ) + 2 < 2 * s) (ν : ℝ) :
    Continuous (limitField hs ν) := by
  obtain ⟨K, -, h⟩ := exists_norm_limitField_sub_le hs
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have h₁ : Tendsto (fun y ↦ K * (‖y‖ + ‖x‖ + |ν|) * ‖y - x‖) (𝓝 x) (𝓝 0) := by
    have hc : Continuous fun y : H^{s}(E, E_ℂ) ↦ K * (‖y‖ + ‖x‖ + |ν|) * ‖y - x‖ := by fun_prop
    simpa using hc.tendsto x
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun y ↦ (h ν y x).2) h₁

/-- `(1 + n²)^{-1/2} → 0`. -/
private theorem tendsto_one_add_sq_rpow_neg_half :
    Tendsto (fun n : ℕ ↦ (1 + (n : ℝ) ^ 2) ^ (-(1 / 2) : ℝ)) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
    (tendsto_atTop_mono (fun n : ℕ ↦ (by nlinarith [sq_nonneg ((n : ℝ) - 1)] :
      (n : ℝ) ≤ 1 + (n : ℝ) ^ 2)) tendsto_natCast_atTop_atTop)

/-- If bounded solutions of the truncated equations at the levels `n` converge uniformly on
`[0, T]`, then so do their time derivatives in `H^{s-2}`, to the limit field of the limit. -/
private theorem tendstoUniformlyOn_limitField (hs : (finrank ℝ E : ℝ) + 2 < 2 * s)
    {ν T R : ℝ} {u : ℕ → ℝ → H^{s}(E, E_ℂ)} {w : ℝ → H^{s}(E, E_ℂ)}
    (hu : ∀ n : ℕ, IsTruncatedNavierStokesSolution (by linarith) ν n T (u n))
    (hR : ∀ n : ℕ, ∀ t ∈ Icc 0 T, ‖u n t‖ ≤ R) (hwR : ∀ t ∈ Icc 0 T, ‖w t‖ ≤ R)
    (hw : TendstoUniformlyOn u w atTop (Icc 0 T)) :
    TendstoUniformlyOn (fun (n : ℕ) t ↦ inclusion (r := s - 2) (by linarith)
      (truncatedNavierStokesField (by linarith) ν n (u n t)))
      (fun t ↦ limitField hs ν (w t)) atTop (Icc 0 T) := by
  obtain ⟨K, hK, hKb⟩ := exists_norm_limitField_sub_le hs
  rw [Metric.tendstoUniformlyOn_iff] at hw ⊢
  intro ε hε
  set A := K * (|R| + |R| + |ν|) + 1
  have hA : 0 < A := by positivity
  filter_upwards [(tendsto_one_add_sq_rpow_neg_half.mul_const (K * |R| ^ 2)).eventually
    (gt_mem_nhds (by rw [zero_mul]; positivity : 0 * (K * |R| ^ 2) < ε / 2)),
    hw (ε / 2 / A) (by positivity)] with n hn₁ hn₂ t ht
  have hu' : ‖u n t‖ ≤ |R| := (hR n t ht).trans (le_abs_self R)
  have hw' : ‖w t‖ ≤ |R| := (hwR t ht).trans (le_abs_self R)
  have e₁ := norm_inclusion_truncatedNavierStokesField_sub_le hs ν (Nat.cast_nonneg n)
    ((hu n).truncatedSolenoidalRealProjectionCLM_eq t ht)
  have e₃ : ‖nonlinearTerm hs (u n t)‖ ≤ K * |R| ^ 2 :=
    (hKb ν (u n t) (w t)).1.trans (by gcongr)
  have e₄ : ‖u n t - w t‖ < ε / 2 / A := by rw [← dist_eq_norm, dist_comm]; exact hn₂ t ht
  have e₅ : K * (‖u n t‖ + ‖w t‖ + |ν|) ≤ A - 1 := by
    simp only [A, add_sub_cancel_right]; gcongr
  have e₆ : (A - 1) * (ε / 2 / A) ≤ ε / 2 := by
    calc (A - 1) * (ε / 2 / A) ≤ A * (ε / 2 / A) := by gcongr; linarith
      _ = ε / 2 := by field_simp
  rw [dist_comm, dist_eq_norm]
  calc _ ≤ ‖inclusion (r := s - 2) (by linarith)
        (truncatedNavierStokesField (by linarith) ν n (u n t)) - limitField hs ν (u n t)‖ +
        ‖limitField hs ν (u n t) - limitField hs ν (w t)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < ε / 2 + ε / 2 := by
        refine add_lt_add_of_lt_of_le ((e₁.trans (mul_le_mul_of_nonneg_left e₃
          (Real.rpow_nonneg (by positivity) _))).trans_lt hn₁) ?_
        exact (hKb ν _ _).2.trans ((mul_le_mul e₅ e₄.le (norm_nonneg _)
          (by simp only [A, add_sub_cancel_right]; positivity)).trans e₆)
    _ = ε := by ring

/-! ### Limits of solutions of the truncated equations -/

/-- Limits of band-limited real solenoidal fields are real and solenoidal. -/
private theorem lerayProjectionCLM_eq_and_complexConjCLM_eq_of_tendsto {N : ℕ → ℝ}
    {v : ℕ → H^{s}(E, E_ℂ)} {y : H^{s}(E, E_ℂ)}
    (hv : ∀ n, truncatedSolenoidalRealProjectionCLM (N n) s (v n) = v n)
    (hy : Tendsto v atTop (𝓝 y)) : lerayProjectionCLM s y = y ∧ complexConjCLM E s y = y := by
  have h (n : ℕ) := truncatedSolenoidalRealProjectionCLM_eq_self_iff.1 (hv n)
  exact ⟨tendsto_nhds_unique (((lerayProjectionCLM s).continuous.tendsto _).comp hy)
      (hy.congr fun n ↦ (h n).2.1.symm),
    tendsto_nhds_unique (((complexConjCLM E s).continuous.tendsto _).comp hy)
      (hy.congr fun n ↦ (h n).2.2.symm)⟩

/-- A solution of the truncated equations is differentiable in `H^{s-2}`. -/
private theorem hasDerivWithinAt_inclusion_of_isTruncatedNavierStokesSolution
    (hs : (finrank ℝ E : ℝ) + 2 < 2 * s) {ν N T τ : ℝ} {u : ℝ → H^{s}(E, E_ℂ)}
    (hu : IsTruncatedNavierStokesSolution (by linarith) ν N T u) (hτ : τ ∈ Icc 0 T) :
    HasDerivWithinAt (fun τ ↦ inclusion (r := s - 2) (by linarith) (u τ))
      (inclusion (r := s - 2) (by linarith) (truncatedNavierStokesField (by linarith) ν N (u τ)))
      (Icc 0 T) τ := by
  have h := ((inclusion (r := s - 2) (by linarith)).restrictScalars ℝ).hasFDerivAt
    |>.comp_hasDerivWithinAt τ (hu.hasDerivWithinAt τ hτ)
  simpa only [ContinuousLinearMap.coe_restrictScalars', Function.comp_def] using h

/-- **Uniform limits of solutions of the truncated equations are `Hˢ` solutions.** If bounded
solutions `u n` of the truncated equations at the levels `n` converge uniformly on `[0, T]` in
`Hˢ` to `w`, then the continuous representatives of `w` form an `Hˢ` solution of the Navier–Stokes
equations on `[0, T]`, with a pressure given by the Helmholtz–Weyl decomposition. -/
private theorem exists_isNavierStokesHsSolution_of_tendstoUniformlyOn
    (hs : (finrank ℝ E : ℝ) / 2 + 1 < s) {ν T R : ℝ} {u : ℕ → ℝ → H^{s}(E, E_ℂ)}
    {w : ℝ → H^{s}(E, E_ℂ)}
    (hu : ∀ n : ℕ, IsTruncatedNavierStokesSolution (by linarith) ν n T (u n))
    (hR : ∀ n : ℕ, ∀ t ∈ Icc 0 T, ‖u n t‖ ≤ R) (hw : TendstoUniformlyOn u w atTop (Icc 0 T)) :
    ∃ (U : ℝ → E → E) (p : ℝ → E → ℝ), IsNavierStokesHsSolution hs ν 0 T U p ∧
      ∀ t ∈ Icc 0 T, ∀ x, toZeroAtInfty (by linarith) (w t) x =
        complexificationOfRealₗᵢ E (U t x) := by
  have hs' : (finrank ℝ E : ℝ) + 2 < 2 * s := by linarith
  have hs0 : (finrank ℝ E : ℝ) < 2 * s := by linarith
  have hs1 : (finrank ℝ E : ℝ) < 2 * (s - 1) := by linarith
  have hpt (t : ℝ) (ht : t ∈ Icc 0 T) : Tendsto (fun n ↦ u n t) atTop (𝓝 (w t)) :=
    hw.tendsto_at ht
  have hS (t : ℝ) (ht : t ∈ Icc 0 T) :
      lerayProjectionCLM s (w t) = w t ∧ complexConjCLM E s (w t) = w t :=
    lerayProjectionCLM_eq_and_complexConjCLM_eq_of_tendsto
      (fun n ↦ (hu n).truncatedSolenoidalRealProjectionCLM_eq t ht) (hpt t ht)
  set U : ℝ → E → E := fun t x ↦ complexificationReCLM E (toZeroAtInfty hs0 (w t) x)
  have hU (t : ℝ) (ht : t ∈ Icc 0 T) (x : E) :
      toZeroAtInfty hs0 (w t) x = complexificationOfRealₗᵢ E (U t x) :=
    toZeroAtInfty_eq_complexificationOfReal_of_complexConjCLM_eq hs0 (hS t ht).2 x
  have hU₁ (t : ℝ) (ht : t ∈ Icc 0 T) (r : ℝ) (hr : r ≤ s) (hr' : (finrank ℝ E : ℝ) < 2 * r)
      (x : E) : toZeroAtInfty hr' (inclusion hr (w t)) x = complexificationOfRealₗᵢ E (U t x) := by
    rw [toZeroAtInfty_inclusion (hs := hs0)]
    exact hU t ht x
  choose! p hp hpe using fun t (ht : t ∈ Icc 0 T) ↦
    exists_toZeroAtInfty_lerayProjectionCLM_eq hs1 (toZeroAtInfty_convectiveCLM hs1
      (hU₁ t ht (s - 1) (by linarith) hs1) (hU₁ t ht (s - 1 + 1) (by linarith) (by linarith)))
  have hwc : ContinuousOn w (Icc 0 T) := hw.continuousOn (Frequently.of_forall fun n t ht ↦
    ((hu n).hasDerivWithinAt t ht).continuousWithinAt)
  have hwR (t : ℝ) (ht : t ∈ Icc 0 T) : ‖w t‖ ≤ R :=
    le_of_tendsto' (hpt t ht).norm fun n ↦ hR n t ht
  have hf (n : ℕ) (τ : ℝ) (hτ : τ ∈ Icc 0 T) : HasDerivWithinAt
      (fun τ ↦ inclusion (r := s - 2) (by linarith) (u n τ))
      (inclusion (r := s - 2) (by linarith) (truncatedNavierStokesField (by linarith) ν n (u n τ)))
      (Icc 0 T) τ :=
    hasDerivWithinAt_inclusion_of_isTruncatedNavierStokesSolution hs' (hu n) hτ
  have hfg (τ : ℝ) (hτ : τ ∈ Icc 0 T) : Tendsto (fun n ↦ inclusion (r := s - 2) (by linarith)
      (u n τ)) atTop (𝓝 (inclusion (r := s - 2) (by linarith) (w τ))) :=
    ((inclusion (r := s - 2) (by linarith)).continuous.tendsto _).comp (hpt τ hτ)
  have hd (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivWithinAt
      (fun τ ↦ inclusion (r := s - 2) (by linarith) (w τ)) (limitField hs' ν (w t)) (Icc 0 T) t :=
    hasDerivWithinAt_of_tendstoUniformlyOn (convex_Icc 0 T) hf hfg
      (tendstoUniformlyOn_limitField hs' hu hR hwR hw)
      ((continuous_limitField hs' ν).comp_continuousOn hwc) ht
  have hn (t : ℝ) (ht : t ∈ Icc 0 T) (x : E) :
      toZeroAtInfty (s := s - 1) (by linarith) (nonlinearTerm hs' (w t)) x =
        complexificationOfRealₗᵢ E (-(fderiv ℝ (U t) x (U t x) + ∇ (p t) x)) := by
    rw [nonlinearTerm, map_neg, neg_apply, hpe t ht x]
    exact (map_neg (complexificationOfRealₗᵢ E) _).symm
  have hw' (t : ℝ) : limitField hs' ν (w t) = inclusion (by linarith) (nonlinearTerm hs' (w t)) +
      (ν : ℂ) • laplacianCLM (s - 2) ((w t).copy (s - 2 + 2) (by ring)) := rfl
  have hdiv (t : ℝ) (ht : t ∈ Icc 0 T) (x : E) : LinearMap.trace ℝ E (fderiv ℝ (U t) x) = 0 :=
    trace_fderiv_eq_zero_of_lerayProjectionCLM_eq_self hs' (hU t ht) (hS t ht).1 x
  exact ⟨U, p, ⟨⟨w, fun t ↦ limitField hs' ν (w t), fun t ↦ nonlinearTerm hs' (w t), hwc,
    (continuous_limitField hs' ν).comp_continuousOn hwc, hd, hU, hn, fun t _ ↦ hw' t⟩, hdiv,
    fun t ht ↦ hp t ht⟩, hU⟩

/-- A time-step condition `2 C T b ≤ 1` persists for smaller `C` and `b`. -/
private theorem two_mul_mul_mul_le {C C' T a b : ℝ} (hC : 0 ≤ C) (hCC' : C ≤ C') (ha : 0 ≤ a)
    (hab : a ≤ b) (h : 2 * C' * T * b ≤ 1) : 2 * C * T * a ≤ 1 := by
  rcases le_or_gt 0 T with hT | hT
  · nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul hCC' hab ha (hC.trans hCC')) hT]
  · nlinarith [mul_nonneg hC ha]

/-- The Riccati bound `a / (1 - c a)` increases with `a` and `c`. -/
private theorem div_one_sub_mul_le {a b c d : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hc : 0 ≤ c)
    (hcd : c ≤ d) (h : d * b < 1) : a / (1 - c * a) ≤ b / (1 - d * b) :=
  div_le_div₀ (ha.trans hab) hab (by linarith)
    (by nlinarith [mul_le_mul hcd hab ha (hc.trans hcd)])

/-- **The truncated solutions converge.** For a real solenoidal `b ∈ Hˢ`, `s > d / 2 + 1`, and
`2 C T ‖b‖ ≤ 1`, the solutions of the truncated equations at the levels `n` with data `P_n b`
converge uniformly on `[0, T]` in `Hˢ`, to a path `w` with `w(0) = b` and the Riccati bound. -/
private theorem exists_tendstoUniformlyOn_isTruncatedNavierStokesSolution
    (hs : (finrank ℝ E : ℝ) / 2 + 1 < s) :
    ∃ C, 0 ≤ C ∧ ∀ {ν T : ℝ} {b : H^{s}(E, E_ℂ)}, 0 ≤ ν → lerayProjectionCLM s b = b →
      complexConjCLM E s b = b → 2 * C * T * ‖b‖ ≤ 1 →
      ∃ (u : ℕ → ℝ → H^{s}(E, E_ℂ)) (w : ℝ → H^{s}(E, E_ℂ)),
        (∀ n : ℕ, u n 0 = truncationCLM n s s b) ∧
        (∀ n : ℕ, IsTruncatedNavierStokesSolution (by linarith) ν n T (u n)) ∧
        (∀ n : ℕ, ∀ t ∈ Icc 0 T, ‖u n t‖ ≤ 2 * ‖b‖) ∧ TendstoUniformlyOn u w atTop (Icc 0 T) ∧
        w 0 = b ∧ ∀ t ∈ Icc 0 T, ‖w t‖ ≤ ‖b‖ / (1 - C * t * ‖b‖) ∧ ‖w t‖ ≤ 2 * ‖b‖ := by
  have hs' : (finrank ℝ E : ℝ) + 2 < 2 * s := by linarith
  obtain ⟨C₀, hC₀, hex⟩ := exists_isTruncatedNavierStokesSolution hs'
  obtain ⟨C₁, hC₁, hCauchy⟩ := uniformCauchySeqOn_of_isTruncatedNavierStokesSolution hs'
  refine ⟨max C₀ C₁, le_max_of_le_left hC₀, fun {ν T b} hν hP hc hT ↦ ?_⟩
  have hb := norm_nonneg b
  have hS (n : ℕ) : truncatedSolenoidalRealProjectionCLM n s (truncationCLM n s s b) =
      truncationCLM n s s b := by
    rw [← truncatedSolenoidalRealProjectionCLM_eq_truncationCLM hP hc,
      truncatedSolenoidalRealProjectionCLM_truncatedSolenoidalRealProjectionCLM]
  have hd (n : ℕ) : ‖truncationCLM n s s b‖ ≤ ‖b‖ :=
    norm_truncationCLM_apply_le_of_le le_rfl _ _
  choose u hu0 hu hub using fun n : ℕ ↦ hex hν n (hS n)
    (two_mul_mul_mul_le hC₀ (le_max_left C₀ C₁) (norm_nonneg _) (hd n) hT)
  have hub2 (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) : ‖u n t‖ ≤ 2 * ‖b‖ :=
    (hub n t ht).2.trans (by linarith [hd n])
  have hcau := hCauchy hν hP hc (two_mul_mul_mul_le hC₁ (le_max_right C₀ C₁) hb le_rfl hT) hu0
    hu hub2
  have hw : TendstoUniformlyOn u (fun t ↦ limUnder atTop fun n ↦ u n t) atTop (Icc 0 T) :=
    hcau.tendstoUniformlyOn_of_tendsto fun t ht ↦ (hcau.cauchySeq ht).tendsto_limUnder
  refine ⟨u, _, hu0, hu, hub2, hw, ?_, fun t ht ↦ ⟨?_,
    le_of_tendsto' (hw.tendsto_at ht).norm fun n ↦ hub2 n t ht⟩⟩
  · simp only [hu0]
    exact (tendsto_truncationCLM_self b).limUnder_eq
  · have hCt : max C₀ C₁ * t * ‖b‖ < 1 := by
      nlinarith [mul_le_mul_of_nonneg_left ht.2 (mul_nonneg (le_max_of_le_left hC₀ :
        0 ≤ max C₀ C₁) hb)]
    refine le_of_tendsto' (hw.tendsto_at ht).norm fun n ↦ (hub n t ht).1.trans ?_
    exact div_one_sub_mul_le (norm_nonneg _) (hd n) (mul_nonneg hC₀ ht.1)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) ht.1) hCt

/-! ### Kato's theorem -/

/-- **Kato's theorem: local existence of `Hˢ` solutions of the Navier–Stokes and Euler equations.**
Let `s > d / 2 + 1`. There is `C ≥ 0` such that for every viscosity `ν ≥ 0`, every real solenoidal
`w₀ ∈ Hˢ` and every `T` with `2 C T ‖w₀‖ ≤ 1`, there is an `Hˢ` solution `u` of the Navier–Stokes
equations on `[0, T]`, with a pressure `p`, whose lift `w` to `Hˢ` is continuous with `w(0) = w₀`
and satisfies the Riccati bound `‖w(t)‖ ≤ ‖w₀‖ / (1 - C t ‖w₀‖) ≤ 2 ‖w₀‖`. Neither `C` nor the
time of existence depends on `ν`; `ν = 0` gives the Euler equations. -/
theorem exists_isNavierStokesHsSolution (hs : (finrank ℝ E : ℝ) / 2 + 1 < s) :
    ∃ C, 0 ≤ C ∧ ∀ {ν T : ℝ} {w₀ : H^{s}(E, E_ℂ)}, 0 ≤ ν → lerayProjectionCLM s w₀ = w₀ →
      complexConjCLM E s w₀ = w₀ → 2 * C * T * ‖w₀‖ ≤ 1 →
      ∃ (w : ℝ → H^{s}(E, E_ℂ)) (u : ℝ → E → E) (p : ℝ → E → ℝ),
        IsNavierStokesHsSolution hs ν 0 T u p ∧ w 0 = w₀ ∧ ContinuousOn w (Icc 0 T) ∧
        (∀ t ∈ Icc 0 T, ∀ x, toZeroAtInfty (by linarith) (w t) x =
          complexificationOfRealₗᵢ E (u t x)) ∧
        ∀ t ∈ Icc 0 T, ‖w t‖ ≤ ‖w₀‖ / (1 - C * t * ‖w₀‖) ∧ ‖w t‖ ≤ 2 * ‖w₀‖ := by
  obtain ⟨C, hC, h⟩ := exists_tendstoUniformlyOn_isTruncatedNavierStokesSolution hs
  refine ⟨C, hC, fun {ν T w₀} hν hP hc hT ↦ ?_⟩
  obtain ⟨u, w, -, hu, hub, hw, hw0, hwb⟩ := h hν hP hc hT
  obtain ⟨U, p, hU, hUw⟩ := exists_isNavierStokesHsSolution_of_tendstoUniformlyOn hs hu hub hw
  exact ⟨w, U, p, hU, hw0, hw.continuousOn (Frequently.of_forall fun n t ht ↦
    ((hu n).hasDerivWithinAt t ht).continuousWithinAt), hUw, hwb⟩

/-! ### Solenoidal data and uniqueness -/

/-- A field of `Hˢ`, `s > d / 2 + 1`, whose continuous representative is a real divergence-free
field is solenoidal: the Leray projection fixes it. This is the converse of
`BesselPotentialSpace.trace_fderiv_eq_zero_of_lerayProjectionCLM_eq_self`. -/
theorem lerayProjectionCLM_eq_self_of_trace_fderiv_eq_zero (hs : (finrank ℝ E : ℝ) + 2 < 2 * s)
    {w : H^{s}(E, E_ℂ)} {U : E → E}
    (hw : ∀ x, toZeroAtInfty (by linarith) w x = complexificationOfRealₗᵢ E (U x))
    (hdiv : ∀ x, LinearMap.trace ℝ E (fderiv ℝ U x) = 0) : lerayProjectionCLM s w = w := by
  have hs0 : (finrank ℝ E : ℝ) < 2 * s := by linarith
  have hU1 : ContDiff ℝ 1 U :=
    contDiff_of_toZeroAtInfty_eq_complexificationOfReal hs0 (by push_cast; linarith) hw
  have hU2 := memLp_two_of_toZeroAtInfty_eq_complexificationOfReal hs0 hw
  have hsol : hU2.toLp U ∈ solenoidalLp E 2 volume := by
    rw [mem_solenoidalLp_iff_integral_inner_eq_zero (μ := volume)]
    intro φ
    have hdivU : IsSolenoidalOn (volume : Measure E) ⊤ U :=
      hU1.contDiffOn.isSolenoidalOn_iff.2 fun x _ ↦ hdiv x
    rw [← (isSolenoidalOn_iff.1 hdivU).2 φ]
    exact integral_congr_ae (hU2.coeFn_toLp.mono fun x hx ↦ by simp only [hx])
  have hw' := toDistr_eq_compLpₗᵢ hs0 hw
  refine BesselPotentialSpace.ext ?_
  rw [toDistr_lerayProjectionCLM_eq_compLpₗᵢ_lerayProjection hw',
    lerayProjection_eq_self_iff.2 hsol, hw']

/-- The data of an `Hˢ` solution are real and solenoidal. -/
private theorem data_of_isNavierStokesHsSolution (hs : (finrank ℝ E : ℝ) / 2 + 1 < s)
    {ν T : ℝ} {w : ℝ → H^{s}(E, E_ℂ)} {u : ℝ → E → E} {p : ℝ → E → ℝ}
    (hu : IsNavierStokesHsSolution hs ν 0 T u p)
    (hw : ∀ t ∈ Icc 0 T, ∀ x, toZeroAtInfty (by linarith) (w t) x =
      complexificationOfRealₗᵢ E (u t x)) (hT : 0 ≤ T) :
    lerayProjectionCLM s (w 0) = w 0 ∧ complexConjCLM E s (w 0) = w 0 :=
  ⟨lerayProjectionCLM_eq_self_of_trace_fderiv_eq_zero (by linarith) (hw 0 ⟨le_rfl, hT⟩)
    (hu.trace_fderiv_eq_zero 0 ⟨le_rfl, hT⟩),
    complexConjCLM_eq_self_of_toZeroAtInfty_eq (by linarith) (hw 0 ⟨le_rfl, hT⟩)⟩

/-- Two `Hˢ` solutions, `s ≥ 2`, with the same data have the same lift to `Hˢ`. -/
private theorem eqOn_of_isNavierStokesHsSolution (hs : (finrank ℝ E : ℝ) / 2 + 1 < s)
    {ν T : ℝ} (hν : 0 ≤ ν) (hs2 : 2 ≤ s) {w w' : ℝ → H^{s}(E, E_ℂ)} {u u' : ℝ → E → E}
    {p p' : ℝ → E → ℝ} (hu : IsNavierStokesHsSolution hs ν 0 T u p)
    (hu' : IsNavierStokesHsSolution hs ν 0 T u' p')
    (hw : ∀ t ∈ Icc 0 T, ∀ x, toZeroAtInfty (by linarith) (w t) x =
      complexificationOfRealₗᵢ E (u t x))
    (hw' : ∀ t ∈ Icc 0 T, ∀ x, toZeroAtInfty (by linarith) (w' t) x =
      complexificationOfRealₗᵢ E (u' t x)) (h0 : w 0 = w' 0) : EqOn w w' (Icc 0 T) := by
  intro t ht
  have hT : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have hu0 : u 0 = u' 0 := funext fun x ↦ (complexificationOfRealₗᵢ E).injective
    (by rw [← hw 0 hT, ← hw' 0 hT, h0])
  have hut := hu.eqOn hν hs2 hu' hu0 ht
  refine toZeroAtInfty_injective (hs := (by linarith : (finrank ℝ E : ℝ) < 2 * s))
    (ZeroAtInftyContinuousMap.ext fun x ↦ ?_)
  rw [hw t ht, hw' t ht, hut]

/-- **Every `Hˢ` solution with small data is the limit of the truncated solutions.** -/
private theorem exists_tendstoUniformlyOn_of_isNavierStokesHsSolution
    (hs : (finrank ℝ E : ℝ) / 2 + 1 < s) (hs2 : 2 ≤ s) :
    ∃ C, 0 ≤ C ∧ ∀ {ν T : ℝ} {w : ℝ → H^{s}(E, E_ℂ)} {u : ℝ → E → E} {p : ℝ → E → ℝ}, 0 ≤ ν →
      IsNavierStokesHsSolution hs ν 0 T u p →
      (∀ t ∈ Icc 0 T, ∀ x, toZeroAtInfty (by linarith) (w t) x =
        complexificationOfRealₗᵢ E (u t x)) → 2 * C * T * ‖w 0‖ ≤ 1 → 0 ≤ T →
      ∃ v : ℕ → ℝ → H^{s}(E, E_ℂ), (∀ n : ℕ, v n 0 = truncationCLM n s s (w 0)) ∧
        (∀ n : ℕ, IsTruncatedNavierStokesSolution (by linarith) ν n T (v n)) ∧
        (∀ n : ℕ, ∀ t ∈ Icc 0 T, ‖v n t‖ ≤ 2 * ‖w 0‖) ∧ TendstoUniformlyOn v w atTop (Icc 0 T) ∧
        ∀ t ∈ Icc 0 T, ‖w t‖ ≤ 2 * ‖w 0‖ := by
  obtain ⟨C, hC, h⟩ := exists_tendstoUniformlyOn_isTruncatedNavierStokesSolution hs
  refine ⟨C, hC, fun {ν T w u p} hν hu hw hT hT0 ↦ ?_⟩
  obtain ⟨hP, hc⟩ := data_of_isNavierStokesHsSolution hs hu hw hT0
  obtain ⟨v, w', hv0, hv, hvb, hvw, hw'0, hw'b⟩ := h hν hP hc hT
  obtain ⟨U, p', hU, hUw⟩ := exists_isNavierStokesHsSolution_of_tendstoUniformlyOn hs hv hvb hvw
  have he := eqOn_of_isNavierStokesHsSolution hs hν hs2 hU hu hUw hw hw'0
  exact ⟨v, hv0, hv, hvb, hvw.congr_right he, fun t ht ↦ by rw [← he ht]; exact (hw'b t ht).2⟩

/-! ### Continuous dependence on the data -/

/-- **Continuous dependence on the data.** Let `s > d / 2 + 1`, `s ≥ 2`. There is `C ≥ 0` such
that for `ν ≥ 0`, `Hˢ` solutions `u` and `us k` of the Navier–Stokes equations on `[0, T]` with
lifts `w` and `ws k` to `Hˢ`, `2 C T ‖w(0)‖ < 1` and `ws k (0) → w(0)` in `Hˢ`, the lifts
converge: `ws k → w` uniformly on `[0, T]` in `Hˢ`. -/
theorem tendstoUniformlyOn_of_isNavierStokesHsSolution (hs : (finrank ℝ E : ℝ) / 2 + 1 < s)
    (hs2 : 2 ≤ s) :
    ∃ C, 0 ≤ C ∧ ∀ {ν T : ℝ} {w : ℝ → H^{s}(E, E_ℂ)} {ws : ℕ → ℝ → H^{s}(E, E_ℂ)}
      {u : ℝ → E → E} {p : ℝ → E → ℝ} {us : ℕ → ℝ → E → E} {ps : ℕ → ℝ → E → ℝ}, 0 ≤ ν →
      IsNavierStokesHsSolution hs ν 0 T u p →
      (∀ k, IsNavierStokesHsSolution hs ν 0 T (us k) (ps k)) →
      (∀ t ∈ Icc 0 T, ∀ x, toZeroAtInfty (by linarith) (w t) x =
        complexificationOfRealₗᵢ E (u t x)) →
      (∀ k, ∀ t ∈ Icc 0 T, ∀ x, toZeroAtInfty (by linarith) (ws k t) x =
        complexificationOfRealₗᵢ E (us k t x)) →
      2 * C * T * ‖w 0‖ < 1 → Tendsto (fun k ↦ ws k 0) atTop (𝓝 (w 0)) →
      TendstoUniformlyOn ws w atTop (Icc 0 T) := by
  have hs' : (finrank ℝ E : ℝ) + 2 < 2 * s := by linarith
  obtain ⟨C₁, hC₁, happ⟩ := exists_tendstoUniformlyOn_of_isNavierStokesHsSolution hs hs2
  obtain ⟨C₂, hC₂, hmod⟩ := exists_norm_sub_lt_of_isTruncatedNavierStokesSolution hs'
  refine ⟨max C₁ C₂, le_max_of_le_left hC₁,
    fun {ν T w ws u p us ps} hν hu hus hw hws hT hlim ↦ ?_⟩
  rcases lt_or_ge T 0 with hT0 | hT0
  · rw [Icc_eq_empty (by linarith)]
    exact tendstoUniformlyOn_empty
  have hle {c : H^{s}(E, E_ℂ)} {C' : ℝ} (hC' : 0 ≤ C') (hCC : C' ≤ max C₁ C₂)
      (h : 2 * max C₁ C₂ * T * ‖c‖ < 1) : 2 * C' * T * ‖c‖ ≤ 1 :=
    two_mul_mul_mul_le hC' hCC (norm_nonneg _) le_rfl h.le
  obtain ⟨v, hv0, hv, hvb, hvw, -⟩ := happ hν hu hw (hle hC₁ (le_max_left _ _) hT) hT0
  obtain ⟨hP, hc⟩ := data_of_isNavierStokesHsSolution hs hu hw hT0
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨η, hη, m, hm⟩ := hmod hν hP hc (hle hC₂ (le_max_right _ _) hT) hv0 hv hvb (ε / 2)
    (half_pos hε)
  filter_upwards [(hlim.norm.const_mul (2 * max C₁ C₂ * T)).eventually (gt_mem_nhds hT),
    (tendsto_iff_norm_sub_tendsto_zero.1 hlim).eventually (gt_mem_nhds hη)] with k hk₁ hk₂ t ht
  obtain ⟨vs, hvs0, hvs, hvsb, hvsw, -⟩ :=
    happ hν (hus k) (hws k) (hle hC₁ (le_max_left _ _) hk₁) hT0
  obtain ⟨hP', hc'⟩ := data_of_isNavierStokesHsSolution hs (hus k) (hws k) hT0
  have h := hm hP' hc' (hle hC₂ (le_max_right _ _) hk₁) hk₂ hvs0 hvs hvsb
  rw [dist_comm, dist_eq_norm]
  exact (le_of_tendsto ((hvsw.tendsto_at ht).sub (hvw.tendsto_at ht)).norm
    (eventually_atTop.2 ⟨m, fun n hn ↦ (h n hn t ht).le⟩)).trans_lt (half_lt_self hε)

/-! ### The inviscid limit -/

/-- On band-limited fields, `‖Δ_N x‖_{L²} ≤ ‖Δ‖ ‖x‖_{Hˢ}` for `s ≥ 2`. -/
private theorem norm_inclusion_laplacianTruncationCLM_le (hs2 : 2 ≤ s) {N : ℝ}
    {x : H^{s}(E, E_ℂ)} (hx : truncationCLM N s s x = x) :
    ‖inclusion (r := 0) (by linarith) (laplacianTruncationCLM N s x)‖ ≤
      ‖laplacianCLM (E := E) (F := E_ℂ) (s - 2)‖ * ‖x‖ := by
  rw [← inclusion_inclusion (r := s - 2) (by linarith) (by linarith),
    inclusion_laplacianTruncationCLM_eq hx]
  exact (norm_inclusion_apply_le _ _).trans
    ((ContinuousLinearMap.le_opNorm _ _).trans_eq (by rw [norm_copy]))

/-- **The rate of the inviscid limit in `L²`.** Let `s > d / 2 + 1`, `s ≥ 2`. There is `C ≥ 0`
such that `Hˢ` solutions `u` of the Navier–Stokes equations with `ν ≥ 0` and `ue` of the Euler
equations on `[0, T]` with the same data, lifts `w` and `we` to `Hˢ` and `2 C T ‖w(0)‖ ≤ 1`
satisfy `‖w(t) - we(t)‖_{L²} ≤ C ν t ‖w(0)‖ exp (C ‖w(0)‖ t)` and `‖w(t)‖, ‖we(t)‖ ≤ 2 ‖w(0)‖`.
Unlike `TauCeti.IsNavierStokesHsSolution.eLpNorm_sub_le_of_eq_of_isEulerHsSolution`, this needs
no bound on `Δ ue`. -/
theorem norm_inclusion_sub_le_of_isNavierStokesHsSolution (hs : (finrank ℝ E : ℝ) / 2 + 1 < s)
    (hs2 : 2 ≤ s) :
    ∃ C, 0 ≤ C ∧ ∀ {ν T : ℝ} {w we : ℝ → H^{s}(E, E_ℂ)} {u ue : ℝ → E → E}
      {p pe : ℝ → E → ℝ}, 0 ≤ ν → IsNavierStokesHsSolution hs ν 0 T u p →
      IsNavierStokesHsSolution hs 0 0 T ue pe →
      (∀ t ∈ Icc 0 T, ∀ x, toZeroAtInfty (by linarith) (w t) x =
        complexificationOfRealₗᵢ E (u t x)) →
      (∀ t ∈ Icc 0 T, ∀ x, toZeroAtInfty (by linarith) (we t) x =
        complexificationOfRealₗᵢ E (ue t x)) → w 0 = we 0 → 2 * C * T * ‖w 0‖ ≤ 1 →
      ∀ t ∈ Icc 0 T, ‖inclusion (r := 0) (by linarith) (w t - we t)‖ ≤
        C * ν * t * ‖w 0‖ * Real.exp (C * ‖w 0‖ * t) ∧ ‖w t‖ ≤ 2 * ‖w 0‖ ∧
          ‖we t‖ ≤ 2 * ‖w 0‖ := by
  have hs' : (finrank ℝ E : ℝ) + 2 < 2 * s := by linarith
  obtain ⟨C₁, hC₁, happ⟩ := exists_tendstoUniformlyOn_of_isNavierStokesHsSolution hs hs2
  obtain ⟨CD, -, hD⟩ := exists_norm_inclusion_sub_le_of_isTruncatedNavierStokesSolution hs'
  set Δ := ‖laplacianCLM (E := E) (F := E_ℂ) (s - 2)‖
  refine ⟨max C₁ (max (2 * Δ) (2 * CD)), by positivity,
    fun {ν T w we u ue p pe} hν hu hue hw hwe h0 hT t ht ↦ ?_⟩
  have hT0 : 0 ≤ T := ht.1.trans ht.2
  have hT₁ : 2 * C₁ * T * ‖w 0‖ ≤ 1 :=
    two_mul_mul_mul_le hC₁ (le_max_left _ _) (norm_nonneg _) le_rfl hT
  obtain ⟨v, hv0, hv, hvb, hvw, hwb⟩ := happ hν hu hw hT₁ hT0
  obtain ⟨ve, hve0, hve, hveb, hvew, hweb⟩ := happ le_rfl hue hwe (by rw [← h0]; exact hT₁) hT0
  have key (n : ℕ) : ‖inclusion (r := 0) (by linarith) (v n t - ve n t)‖ ≤
      ν * (Δ * (2 * ‖w 0‖)) * t * Real.exp (CD * (2 * ‖w 0‖) * t) := by
    have h := hD le_rfl le_rfl (hv n) (hve n) (R := 2 * ‖w 0‖) (c := ν * (Δ * (2 * ‖w 0‖)))
      (fun τ hτ ↦ (hveb n τ hτ).trans_eq (by rw [h0])) (fun τ hτ ↦ by
        rw [sub_self, norm_zero, zero_add, sub_zero, abs_of_nonneg hν]
        exact mul_le_mul_of_nonneg_left ((norm_inclusion_laplacianTruncationCLM_le hs2
          (truncatedSolenoidalRealProjectionCLM_eq_self_iff.1
            ((hv n).truncatedSolenoidalRealProjectionCLM_eq τ hτ)).1).trans
              (mul_le_mul_of_nonneg_left (hvb n τ hτ) (norm_nonneg _))) hν) t ht
    rwa [hv0, hve0, ← h0, sub_self, map_zero, norm_zero, zero_add] at h
  have hlim : Tendsto (fun n : ℕ ↦ ‖inclusion (r := 0) (by linarith) (v n t - ve n t)‖) atTop
      (𝓝 ‖inclusion (r := 0) (by linarith) (w t - we t)‖) :=
    (((inclusion (r := 0) (by linarith)).continuous.tendsto _).comp
      ((hvw.tendsto_at ht).sub (hvew.tendsto_at ht))).norm
  refine ⟨(le_of_tendsto' hlim key).trans ?_, hwb t ht, (hweb t ht).trans_eq (by rw [h0])⟩
  have hw0 := norm_nonneg (w 0)
  have h₁ : 2 * Δ ≤ max C₁ (max (2 * Δ) (2 * CD)) := le_max_of_le_right (le_max_left _ _)
  have h₂ : 2 * CD ≤ max C₁ (max (2 * Δ) (2 * CD)) := le_max_of_le_right (le_max_right _ _)
  calc ν * (Δ * (2 * ‖w 0‖)) * t * Real.exp (CD * (2 * ‖w 0‖) * t) =
      2 * Δ * ν * t * ‖w 0‖ * Real.exp (2 * CD * (‖w 0‖ * t)) := by ring_nf
    _ ≤ max C₁ (max (2 * Δ) (2 * CD)) * ν * t * ‖w 0‖ *
        Real.exp (max C₁ (max (2 * Δ) (2 * CD)) * (‖w 0‖ * t)) := by
      gcongr
      all_goals first | exact ht.1 | exact mul_nonneg hw0 ht.1 |
        exact mul_nonneg (mul_nonneg (mul_nonneg (le_max_of_le_left hC₁) hν) ht.1) hw0
    _ = _ := by ring_nf

/-- **The inviscid limit.** Let `s > d / 2 + 1`, `s ≥ 2` and `r < s`. There is `C ≥ 0` such that
for `Hˢ` solutions `u ν` of the Navier–Stokes equations with viscosities `ν ≥ 0` on `[0, T]` with
the same data, lifts `w ν` to `Hˢ` and `2 C T ‖w 0 (0)‖ ≤ 1`, the solutions converge to the
solution `w 0` of the Euler equations as `ν → 0`, uniformly on `[0, T]` in `Hʳ`. The rate is a
power of `ν`, by interpolation between the `L²` rate and the bound in `Hˢ`. -/
theorem tendstoUniformlyOn_inclusion_of_isNavierStokesHsSolution
    (hs : (finrank ℝ E : ℝ) / 2 + 1 < s) (hs2 : 2 ≤ s) :
    ∃ C, 0 ≤ C ∧ ∀ {T r : ℝ} {w : ℝ → ℝ → H^{s}(E, E_ℂ)} {u : ℝ → ℝ → E → E}
      {p : ℝ → ℝ → E → ℝ} (hr : r < s),
      (∀ ν, 0 ≤ ν → IsNavierStokesHsSolution hs ν 0 T (u ν) (p ν)) →
      (∀ ν, 0 ≤ ν → ∀ t ∈ Icc 0 T, ∀ x, toZeroAtInfty (by linarith) (w ν t) x =
        complexificationOfRealₗᵢ E (u ν t x)) → (∀ ν, 0 ≤ ν → w ν 0 = w 0 0) →
      2 * C * T * ‖w 0 0‖ ≤ 1 →
      TendstoUniformlyOn (fun ν t ↦ inclusion hr.le (w ν t)) (fun t ↦ inclusion hr.le (w 0 t))
        (𝓝[≥] 0) (Icc 0 T) := by
  obtain ⟨C, hC, h⟩ := norm_inclusion_sub_le_of_isNavierStokesHsSolution hs hs2
  refine ⟨C, hC, fun {T r w u p} hr hu hw h0 hT ↦ ?_⟩
  have hpos : 0 < s := by linarith
  set r' := max r 0
  have hr' : r' < s := max_lt hr hpos
  set θ := r' / s
  have hθ : θ ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (le_max_right _ _) hpos.le, (div_le_one hpos).2 hr'.le⟩
  have hθ1 : 0 < 1 - θ := by rw [sub_pos]; exact (div_lt_one hpos).2 hr'
  set b := ‖w 0 0‖
  set K := C * T * b * Real.exp (C * b * T)
  have hbound (ν : ℝ) (hν : 0 ≤ ν) (t : ℝ) (ht : t ∈ Icc 0 T) :
      ‖inclusion hr.le (w ν t) - inclusion hr.le (w 0 t)‖ ≤
        (ν * K) ^ (1 - θ) * (4 * b) ^ θ := by
    have hb := norm_nonneg (w 0 0)
    have hT0 : 0 ≤ T := ht.1.trans ht.2
    obtain ⟨h₁, h₂, h₃⟩ := h hν (hu ν hν) (hu 0 le_rfl) (hw ν hν) (hw 0 le_rfl) (h0 ν hν)
      (by rwa [h0 ν hν]) t ht
    rw [h0 ν hν] at h₁ h₂ h₃
    have hK : ‖inclusion (r := 0) (by linarith) (w ν t - w 0 t)‖ ≤ ν * K := by
      refine h₁.trans ?_
      calc C * ν * t * b * Real.exp (C * b * t) ≤ C * ν * T * b * Real.exp (C * b * T) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht.2
              (mul_nonneg hC hν)) hb) (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2
                (mul_nonneg hC hb))) (Real.exp_pos _).le
              (mul_nonneg (mul_nonneg (mul_nonneg hC hν) hT0) hb)
        _ = ν * K := by ring
    have he : ‖w ν t - w 0 t‖ ≤ 4 * b := (norm_sub_le _ _).trans (by linarith)
    rw [← map_sub, ← inclusion_inclusion (r := r') hr'.le (le_max_left r 0)]
    refine (norm_inclusion_apply_le _ _).trans
      ((norm_inclusion_le_norm_inclusion_rpow_mul_norm_rpow (r := 0) (le_max_right r 0) hr'.le hθ
        (by rw [mul_zero, zero_add, div_mul_cancel₀ _ hpos.ne']) _).trans ?_)
    exact mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) hK hθ1.le)
      (Real.rpow_le_rpow (norm_nonneg _) he hθ.1) (Real.rpow_nonneg (norm_nonneg _) _)
      (Real.rpow_nonneg (mul_nonneg hν (by positivity)) _)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hc : Continuous fun ν : ℝ ↦ (ν * K) ^ (1 - θ) * (4 * b) ^ θ := by
    have := Real.continuous_rpow_const (q := 1 - θ) hθ1.le
    fun_prop
  have hlim := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ici 0))
  rw [zero_mul, Real.zero_rpow hθ1.ne', zero_mul] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds hε), self_mem_nhdsWithin] with ν hν₁ hν₂ t ht
  rw [dist_comm, dist_eq_norm]
  exact (hbound ν hν₂ t ht).trans_lt hν₁

end TauCeti
