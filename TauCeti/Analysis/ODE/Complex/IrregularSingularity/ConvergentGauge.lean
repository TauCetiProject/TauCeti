/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.Complex.IrregularSingularity.SectorialSolution
public import TauCeti.RingTheory.PowerSeries.HasFPowerSeriesOnBall
import TauCeti.Analysis.Asymptotics.Expansion.Poincare
import TauCeti.Analysis.Calculus.Deriv.Matrix
import TauCeti.Analysis.Complex.Taylor.Basic
import TauCeti.Analysis.Convex.SimplyConnected
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.ODE.Complex.Continuation
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.Basic
import TauCeti.Analysis.SpecialFunctions.Complex.Log.Deriv
import Mathlib.Analysis.Complex.Convex

/-!
# Convergent formal gauges and sectorial solutions

A formal gauge `T` between two systems `z^(r+1) Y' = A(z) Y` and `z^(r+1) Y' = D(z) Y` is a matrix
of power series, which in general diverge when `r ≥ 1`. This file treats the case in which every
entry of `T` converges, that is, has positive radius of convergence.

If `A` and `D` are holomorphic on the disc `|z| < ρ`, then the entries of `T` converge on that whole
disc, and the sum `T(z)` solves the gauge equation there. In the coordinate `z = exp ζ` the gauge
equation is a linear system on a half-plane, whose solutions extend from a smaller half-plane, and
the extension keeps the periods of the exponential function by the identity theorem.

For the normal form `D = diag(Λ)` it follows that `ζ ↦ T(exp ζ)` is a sectorial solution on every
sector. Sectorial solutions on sectors of opening larger than `π / r` are unique, so each of them is
the sum of the convergent gauge, and any two of them agree where both are defined: there is no
Stokes phenomenon when the formal gauge converges.

## Main results

* `TauCeti.isFormalGauge_taylorMatrix_iff`: the Taylor matrix of an analytic matrix function `F` is
  a formal gauge exactly when `F` solves the gauge equation near the origin.
* `TauCeti.IsFormalGauge.ofReal_le_radius`: a convergent formal gauge between systems holomorphic
  on the disc of radius `ρ` has radius of convergence at least `ρ`.
* `TauCeti.IsFormalGauge.smul_deriv_evalScalar_eq`: its sum solves the gauge equation on this disc.
* `TauCeti.IsFormalGauge.isSectorialSolution_evalScalar`: at a fixed parameter, the sum of a
  convergent formal gauge is a sectorial solution on every sector.
* `TauCeti.IsSectorialSolution.eq_evalScalar`: a sectorial solution on a sector of opening larger
  than `π / r` is the sum of the formal gauge, if the latter converges.
* `TauCeti.IsSectorialSolution.eq_of_forall_radius_pos`: two sectorial solutions on sectors of
  opening larger than `π / r` agree on the overlap, if the formal gauge converges.

## References

* M. Loday-Richaud, *Divergent Series, Summability and Resurgence II*, Lecture Notes in
  Mathematics 2154, Springer, 2016, Theorems 3.5.5 and 3.5.6, pp. 96–97.
-/

public section

open Complex Filter Matrix Metric Polynomial PowerSeries Set
open scoped ENNReal Real Topology

namespace TauCeti

section Germ

variable {𝕜 B m n : Type*} [NontriviallyNormedField 𝕜] [NormedCommRing B] [NormedAlgebra 𝕜 B]
  [CompleteSpace B] [Fintype m] [Fintype n]

/-- **Analytic gauges.** Let `A`, `D` and `F` be matrix functions with entries analytic at `0`. The
Taylor matrix of `F` is a formal gauge of rank `r` from the system of `D` to the system of `A` if
and only if `z^(r+1) F'(z) = A(z) F(z) - F(z) D(z)` for all `z` near `0`. -/
theorem isFormalGauge_taylorMatrix_iff {r : ℕ} {A : 𝕜 → Matrix m m B} {D : 𝕜 → Matrix n n B}
    {F : 𝕜 → Matrix m n B} (hA : ∀ i j, AnalyticAt 𝕜 (fun z ↦ A z i j) 0)
    (hD : ∀ i j, AnalyticAt 𝕜 (fun z ↦ D z i j) 0)
    (hF : ∀ i j, AnalyticAt 𝕜 (fun z ↦ F z i j) 0) :
    IsFormalGauge r (taylorMatrix A 0) (taylorMatrix D 0) (taylorMatrix F 0) ↔
      ∀ᶠ z in 𝓝 0, ∀ i j,
        z ^ (r + 1) • deriv (fun w ↦ F w i j) z = (A z * F z - F z * D z) i j := by
  have hX : AnalyticAt 𝕜 (fun z : 𝕜 ↦ algebraMap 𝕜 B z) 0 := (algebraMapCLM 𝕜 B).analyticAt 0
  have hAF (i : m) (j : n) : ∀ k ∈ Finset.univ,
      AnalyticAt 𝕜 ((fun z ↦ A z i k) * fun z ↦ F z k j) 0 := fun k _ ↦ (hA i k).mul (hF k j)
  have hFD (i : m) (j : n) : ∀ k ∈ Finset.univ,
      AnalyticAt 𝕜 ((fun z ↦ F z i k) * fun z ↦ D z k j) 0 := fun k _ ↦ (hF i k).mul (hD k j)
  have hAF' (i : m) (j : n) := Finset.univ.analyticAt_sum (hAF i j)
  have hFD' (i : m) (j : n) := Finset.univ.analyticAt_sum (hFD i j)
  rw [isFormalGauge_iff, ← Matrix.ext_iff]
  simp only [eventually_all]
  refine forall₂_congr fun i j ↦ ?_
  -- both sides of entry `(i, j)` are Taylor series of analytic functions
  have hl : ((PowerSeries.X ^ (r + 1) : B⟦X⟧) • (taylorMatrix F 0).powerSeriesDerivative) i j =
      taylorSeries ((fun z : 𝕜 ↦ algebraMap 𝕜 B z) ^ (r + 1) * deriv fun w ↦ F w i j) 0 := by
    rw [Matrix.smul_apply, powerSeriesDerivative_apply, taylorMatrix_apply,
      derivative_taylorSeries (hF i j), taylorSeries_mul (hX.pow _) (hF i j).deriv,
      taylorSeries_pow hX, taylorSeries_algebraMap_zero, smul_eq_mul]
  have hr : (taylorMatrix A 0 * taylorMatrix F 0 - taylorMatrix F 0 * taylorMatrix D 0) i j =
      taylorSeries ((∑ k, (fun z ↦ A z i k) * fun z ↦ F z k j) -
        ∑ k, (fun z ↦ F z i k) * fun z ↦ D z k j) 0 := by
    rw [taylorSeries_sub (hAF' i j) (hFD' i j), taylorSeries_sum _ (hAF i j),
      taylorSeries_sum _ (hFD i j), Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
    simp only [taylorMatrix_apply, taylorSeries_mul (hA _ _) (hF _ _),
      taylorSeries_mul (hF _ _) (hD _ _)]
  rw [hl, hr, taylorSeries_inj ((hX.pow _).mul (hF i j).deriv) ((hAF' i j).sub (hFD' i j))]
  refine eventually_congr (Eventually.of_forall fun z ↦ ?_)
  simp only [Pi.mul_apply, Pi.pow_apply, Pi.sub_apply, Finset.sum_apply, Matrix.sub_apply,
    Matrix.mul_apply, Algebra.smul_def, map_pow]

end Germ

section Disc

variable {ι B : Type*} [Fintype ι] [NormedCommRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
  {r : ℕ} {ρ : ℝ} {A D : ℂ → Matrix ι ι B} {T : Matrix ι ι B⟦X⟧}

omit [CompleteSpace B] in
/-- In the coordinate `z = exp ζ` the gauge equation `z^(r+1) F' = A F - F D` becomes
`dF/dζ = exp(-r ζ) (A F - F D)`. -/
private lemma hasDerivAt_comp_cexp {F : ℂ → Matrix ι ι B} {ζ : ℂ} {i j : ι}
    (hF : DifferentiableAt ℂ (fun w ↦ F w i j) (cexp ζ))
    (h : cexp ζ ^ (r + 1) • deriv (fun w ↦ F w i j) (cexp ζ) =
      (A (cexp ζ) * F (cexp ζ) - F (cexp ζ) * D (cexp ζ)) i j) :
    HasDerivAt (fun ξ ↦ F (cexp ξ) i j)
      ((cexp (-(r * ζ)) • (A (cexp ζ) * F (cexp ζ) - F (cexp ζ) * D (cexp ζ))) i j) ζ := by
  rw [Matrix.smul_apply, ← h, smul_smul, pow_succ, ← exp_natCast_mul, ← mul_assoc,
    ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  exact hF.hasDerivAt.scomp ζ (Complex.hasDerivAt_exp ζ)

/-- The preimage of a disc about `0` under the exponential function, a half-plane, is
simply connected. -/
private lemma isSimplyConnected_exp_preimage_ball (hρ : 0 < ρ) :
    IsSimplyConnected (cexp ⁻¹' ball 0 ρ) := by
  rw [Complex.exp_preimage_ball_zero hρ]
  exact (convex_halfSpace_re_lt _).isSimplyConnected ⟨((Real.log ρ - 1 : ℝ) : ℂ), by simp⟩

open scoped Matrix.Norms.Operator in
/-- A solution of the gauge equation in the logarithmic coordinate on the half-plane `|exp ζ| < ε`
extends to a holomorphic function on the half-plane `|exp ζ| < ρ`. -/
private lemma exists_eqOn_comp_cexp (hρ : 0 < ρ)
    (hA : ∀ i j, DifferentiableOn ℂ (fun z ↦ A z i j) (ball 0 ρ))
    (hD : ∀ i j, DifferentiableOn ℂ (fun z ↦ D z i j) (ball 0 ρ)) {ε : ℝ} (hε : 0 < ε)
    (hερ : ε ≤ ρ) {F : ℂ → Matrix ι ι B} (hF : ∀ ζ, cexp ζ ∈ ball 0 ε → ∀ i j,
      HasDerivAt (fun ξ ↦ F (cexp ξ) i j)
        ((cexp (-(r * ζ)) • (A (cexp ζ) * F (cexp ζ) - F (cexp ζ) * D (cexp ζ))) i j) ζ) :
    ∃ v : ℂ → Matrix ι ι B, (∀ i j, DifferentiableOn ℂ (fun ζ ↦ v ζ i j) (cexp ⁻¹' ball 0 ρ)) ∧
      EqOn v (fun ζ ↦ F (cexp ζ)) (cexp ⁻¹' ball 0 ε) := by
  classical
  let U (δ : ℝ) : Set ℂ := cexp ⁻¹' ball 0 δ
  have hUo (δ : ℝ) : IsOpen (U δ) := isOpen_ball.preimage continuous_exp
  let K : ℂ → Matrix ι ι B →L[ℂ] Matrix ι ι B := fun ζ ↦ cexp (-(r * ζ)) •
    (ContinuousLinearMap.mul ℂ _ (A (cexp ζ)) - (ContinuousLinearMap.mul ℂ _).flip (D (cexp ζ)))
  have hmat {M : ℂ → Matrix ι ι B} (hM : ∀ i j, DifferentiableOn ℂ (fun z ↦ M z i j) (ball 0 ρ)) :
      DifferentiableOn ℂ (fun ζ ↦ M (cexp ζ)) (U ρ) := by
    have hM' : DifferentiableOn ℂ M (ball 0 ρ) := fun z hz ↦
      (Matrix.hasDerivAt_of_entries fun i j ↦ ((hM i j).differentiableAt
        (isOpen_ball.mem_nhds hz)).hasDerivAt).differentiableAt.differentiableWithinAt
    exact hM'.comp Complex.differentiable_exp.differentiableOn fun ζ hζ ↦ hζ
  have hKd : DifferentiableOn ℂ K (U ρ) := by
    have h : Differentiable ℂ fun ζ : ℂ ↦ cexp (-(r * ζ)) := by fun_prop
    exact h.differentiableOn.smul
      (((ContinuousLinearMap.mul ℂ _).differentiable.comp_differentiableOn (hmat hA)).sub
        ((ContinuousLinearMap.mul ℂ _).flip.differentiable.comp_differentiableOn (hmat hD)))
  have hζ₀ : ((Real.log (ε / 2) : ℝ) : ℂ) ∈ U ε := by
    simp [U, norm_exp, Real.exp_log (half_pos hε), hε]
  have hUερ : U ε ⊆ U ρ := preimage_mono (ball_subset_ball hερ)
  obtain ⟨v, hv, hv₀, -⟩ := exists_hasDerivAt_clm_apply_add_of_isSimplyConnected (hUo ρ)
    (isSimplyConnected_exp_preimage_ball hρ) hKd (differentiableOn_const 0) (hUερ hζ₀)
    (F (cexp (Real.log (ε / 2) : ℝ)))
  obtain ⟨w, -, -, huniq⟩ := exists_hasDerivAt_clm_apply_add_of_isSimplyConnected (hUo ε)
    (isSimplyConnected_exp_preimage_ball hε) (hKd.mono hUερ) (differentiableOn_const 0) hζ₀
    (F (cexp (Real.log (ε / 2) : ℝ)))
  refine ⟨v, fun i j ζ hζ ↦ ((analyticAt_apply_apply i j (v ζ)).differentiableAt.comp ζ
    (hv ζ hζ).differentiableAt).differentiableWithinAt, ?_⟩
  exact (huniq v (fun ζ hζ ↦ hv ζ (hUερ hζ)) hv₀).trans (huniq _ (fun ζ hζ ↦ by
    rw [add_zero]
    exact Matrix.hasDerivAt_of_entries (hF ζ hζ)) rfl).symm

/-- If `ζ ↦ f(exp ζ)` extends holomorphically to the half-plane `|exp ζ| < ρ`, then the radius of
`f` is at least `ρ`. -/
private lemma ofReal_le_radius_of_eqOn {f : B⟦X⟧} (hf : 0 < f.radius) {v : ℂ → B} {ε : ℝ}
    (hε : 0 < ε) (hερ : ε ≤ ρ) (hv : DifferentiableOn ℂ v (cexp ⁻¹' ball 0 ρ))
    (hvf : EqOn v (fun ζ ↦ f.evalScalar (cexp ζ)) (cexp ⁻¹' ball 0 ε)) :
    ENNReal.ofReal ρ ≤ f.radius := by
  have hρ : 0 < ρ := hε.trans_le hερ
  have hUo : IsOpen (cexp ⁻¹' ball 0 ρ) := isOpen_ball.preimage continuous_exp
  have hUε : IsOpen (cexp ⁻¹' ball 0 ε) := isOpen_ball.preimage continuous_exp
  have hζ₀ : ((Real.log (ε / 2) : ℝ) : ℂ) ∈ cexp ⁻¹' ball 0 ε := by
    simp [norm_exp, Real.exp_log (half_pos hε), hε]
  -- `v` has the periods of the exponential function, by the identity theorem
  have hper (ζ ζ' : ℂ) (hζ : cexp ζ ∈ ball 0 ρ) (h : cexp ζ = cexp ζ') : v ζ = v ζ' := by
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h.symm
    have hshift (ξ : ℂ) : cexp (ξ + n * (2 * π * I)) = cexp ξ :=
      Complex.exp_eq_exp_iff_exists_int.2 ⟨n, rfl⟩
    have hv' : DifferentiableOn ℂ (fun ξ ↦ v (ξ + n * (2 * π * I))) (cexp ⁻¹' ball 0 ρ) :=
      hv.comp (by fun_prop) fun ξ hξ ↦ by rwa [mem_preimage, hshift]
    rw [hn]
    refine (hv.analyticOnNhd hUo).eqOn_of_preconnected_of_eventuallyEq (hv'.analyticOnNhd hUo)
      (isSimplyConnected_exp_preimage_ball hρ).isPathConnected.isConnected.isPreconnected
      (preimage_mono (ball_subset_ball hερ) hζ₀)
      (eventually_of_mem (hUε.mem_nhds hζ₀) fun ξ hξ ↦ ?_) hζ
    beta_reduce
    rw [hvf hξ, hvf (show cexp (ξ + n * (2 * π * I)) ∈ ball 0 ε by rwa [hshift])]
    simp only [hshift]
  -- so `f` extends to a holomorphic function on the disc of radius `ρ`
  let g : ℂ → B := Function.update (fun z ↦ v (Complex.log z)) 0 (f.evalScalar (0 : ℂ))
  have hg₀ (z : ℂ) (hz : z ≠ 0) : g z = v (Complex.log z) := Function.update_of_ne hz ..
  have hgf : g =ᶠ[𝓝 0] fun z ↦ f.evalScalar z := by
    filter_upwards [ball_mem_nhds 0 hε] with z hz
    rcases eq_or_ne z 0 with rfl | hz₀
    · exact Function.update_self ..
    · rw [hg₀ z hz₀, hvf (by rwa [mem_preimage, exp_log hz₀])]
      simp only [exp_log hz₀]
  have hfan : AnalyticAt ℂ (fun z : ℂ ↦ f.evalScalar z) 0 :=
    (hasFPowerSeriesOnBall_evalScalar hf).analyticAt
  have hg : DifferentiableOn ℂ g (eball 0 (ENNReal.ofReal ρ)) := by
    rw [eball_ofReal]
    intro z hz
    rcases eq_or_ne z 0 with rfl | hz₀
    · exact (hfan.congr hgf.symm).differentiableAt.differentiableWithinAt
    · refine (((hv.comp_clog_of_exp_eq hper).differentiableAt
        ((isOpen_ball.sdiff isClosed_singleton).mem_nhds ⟨hz, hz₀⟩)).congr_of_eventuallyEq
          ?_).differentiableWithinAt
      exact (eventually_ne_nhds hz₀).mono hg₀
  have := (hg.hasFPowerSeriesOnBall_eball (ENNReal.ofReal_pos.2 hρ)).le_radius_taylorSeries
  rwa [taylorSeries_congr hgf, taylorSeries_evalScalar hf] at this

omit [Fintype ι] in
private lemma analyticAt_map_evalScalar (hrad : ∀ i j, 0 < (T i j).radius) (i j : ι) :
    AnalyticAt ℂ (fun z : ℂ ↦ T.map (fun f ↦ f.evalScalar z) i j) 0 :=
  (hasFPowerSeriesOnBall_evalScalar (hrad i j)).analyticAt

omit [Fintype ι] in
private lemma taylorMatrix_map_evalScalar (hrad : ∀ i j, 0 < (T i j).radius) :
    taylorMatrix (fun z : ℂ ↦ T.map fun f ↦ f.evalScalar z) 0 = T := by
  ext i j : 1
  rw [taylorMatrix_apply]
  exact taylorSeries_evalScalar (hrad i j)

/-- The gauge equation for the sum near the origin. -/
private lemma eventually_gauge (hρ : 0 < ρ)
    (hT : IsFormalGauge r (taylorMatrix A 0) (taylorMatrix D 0) T)
    (hA : ∀ i j, DifferentiableOn ℂ (fun z ↦ A z i j) (ball 0 ρ))
    (hD : ∀ i j, DifferentiableOn ℂ (fun z ↦ D z i j) (ball 0 ρ))
    (hrad : ∀ i j, 0 < (T i j).radius) :
    ∀ᶠ z : ℂ in 𝓝 0, ∀ i j, z ^ (r + 1) • deriv (fun w : ℂ ↦ (T i j).evalScalar w) z =
      (A z * T.map (·.evalScalar z) - T.map (·.evalScalar z) * D z) i j :=
  (isFormalGauge_taylorMatrix_iff (fun i j ↦ (hA i j).analyticAt (ball_mem_nhds 0 hρ))
    (fun i j ↦ (hD i j).analyticAt (ball_mem_nhds 0 hρ)) (analyticAt_map_evalScalar hrad)).1
      ((taylorMatrix_map_evalScalar hrad).symm ▸ hT)

/-- **Radius of convergence of a formal gauge.** Let `T` be a formal gauge between systems whose
matrices are holomorphic on the disc of radius `ρ`. If all entries of `T` have positive radius of
convergence, then their radii are at least `ρ`. -/
theorem IsFormalGauge.ofReal_le_radius
    (hT : IsFormalGauge r (taylorMatrix A 0) (taylorMatrix D 0) T)
    (hA : ∀ i j, DifferentiableOn ℂ (fun z ↦ A z i j) (ball 0 ρ))
    (hD : ∀ i j, DifferentiableOn ℂ (fun z ↦ D z i j) (ball 0 ρ))
    (hrad : ∀ i j, 0 < (T i j).radius) (i j : ι) : ENNReal.ofReal ρ ≤ (T i j).radius := by
  classical
  rcases le_or_gt ρ 0 with hρ | hρ
  · simp [ENNReal.ofReal_of_nonpos hρ]
  have hdiff : ∀ᶠ z : ℂ in 𝓝 0, ∀ i j,
      DifferentiableAt ℂ (fun w : ℂ ↦ T.map (·.evalScalar w) i j) z := by
    simp only [eventually_all]
    exact fun i j ↦ (analyticAt_map_evalScalar hrad i j).eventually_analyticAt.mono
      fun z hz ↦ hz.differentiableAt
  obtain ⟨ε', hε', hεz⟩ :=
    eventually_nhds_iff_ball.1 ((eventually_gauge hρ hT hA hD hrad).and hdiff)
  obtain ⟨ε, hε, hεε', hερ⟩ : ∃ ε > 0, ε ≤ ε' ∧ ε ≤ ρ :=
    ⟨min ε' ρ, lt_min hε' hρ, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨v, hv, hvF⟩ := exists_eqOn_comp_cexp (r := r) (F := fun z ↦ T.map (·.evalScalar z))
    hρ hA hD hε hερ fun ζ hζ i j ↦ hasDerivAt_comp_cexp
      ((hεz _ (ball_subset_ball hεε' hζ)).2 i j) ((hεz _ (ball_subset_ball hεε' hζ)).1 i j)
  exact ofReal_le_radius_of_eqOn (hrad i j) hε hερ (hv i j) fun ζ hζ ↦ by
    simp only [hvF hζ, map_apply]

/-- The sum `T(z)` of a convergent formal gauge between systems holomorphic on the disc of radius
`ρ` solves the gauge equation `z^(r+1) T'(z) = A(z) T(z) - T(z) D(z)` on this disc. -/
theorem IsFormalGauge.smul_deriv_evalScalar_eq
    (hT : IsFormalGauge r (taylorMatrix A 0) (taylorMatrix D 0) T)
    (hA : ∀ i j, DifferentiableOn ℂ (fun z ↦ A z i j) (ball 0 ρ))
    (hD : ∀ i j, DifferentiableOn ℂ (fun z ↦ D z i j) (ball 0 ρ))
    (hrad : ∀ i j, 0 < (T i j).radius) {z : ℂ} (hz : z ∈ ball 0 ρ) (i j : ι) :
    z ^ (r + 1) • deriv (fun w : ℂ ↦ (T i j).evalScalar w) z =
      (A z * T.map (·.evalScalar z) - T.map (·.evalScalar z) * D z) i j := by
  have hρ : 0 < ρ := pos_of_mem_ball hz
  have hF (i j : ι) : DifferentiableOn ℂ (fun w : ℂ ↦ (T i j).evalScalar w) (ball 0 ρ) := by
    have h := (hasFPowerSeriesOnBall_evalScalar (𝕜 := ℂ) (hrad i j)).differentiableOn
    exact h.mono (eball_ofReal (X := ℂ) ▸ eball_subset_eball (hT.ofReal_le_radius hA hD hrad i j))
  have hl : DifferentiableOn ℂ
      (fun z : ℂ ↦ z ^ (r + 1) • deriv (fun w : ℂ ↦ (T i j).evalScalar w) z) (ball 0 ρ) :=
    (by fun_prop : Differentiable ℂ fun z : ℂ ↦ z ^ (r + 1)).differentiableOn.smul
      ((hF i j).deriv isOpen_ball)
  have hr : DifferentiableOn ℂ (fun z : ℂ ↦
      (A z * T.map (·.evalScalar z) - T.map (·.evalScalar z) * D z) i j) (ball 0 ρ) := by
    simp only [Matrix.sub_apply, Matrix.mul_apply, map_apply]
    exact (DifferentiableOn.fun_sum fun k _ ↦ (hA i k).mul (hF k j)).sub
      (DifferentiableOn.fun_sum fun k _ ↦ (hF i k).mul (hD k j))
  exact (hl.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
    (hr.analyticOnNhd isOpen_ball) (convex_ball 0 ρ).isPreconnected (mem_ball_self hρ)
    ((eventually_gauge hρ hT hA hD hrad).mono fun z h ↦ h i j) hz

end Disc

section Sectorial

variable {ι B P : Type*} [Fintype ι] [DecidableEq ι] [NormedCommRing B] [NormedAlgebra ℂ B]
  [NormedAddCommGroup P] [NormedSpace ℂ P] {r : ℕ} {ρ : ℝ} {A : ℂ → P → Matrix ι ι B}
  {T : P → Matrix ι ι B⟦X⟧} {Λ : P → ι → B[X]} {u : P}

/-- **A convergent formal gauge is a sectorial solution.** If at the parameter `u` the system is
holomorphic on the disc of radius `ρ` and all entries of the formal gauge `T u` have positive radius
of convergence, then `ζ ↦ T(u)(exp ζ)` is a sectorial solution at `u` on every sector of radius
`R ≤ ρ`, whatever its opening. -/
theorem IsFormalGauge.isSectorialSolution_evalScalar [CompleteSpace B]
    (hT : IsFormalGauge r (taylorMatrix (fun z ↦ A z u) 0) (normalFormMatrix (Λ u)) (T u))
    (hA : ∀ i j, DifferentiableOn ℂ (fun z ↦ A z u i j) (ball 0 ρ))
    (hrad : ∀ i j, 0 < (T u i j).radius) (a b : ℝ) {R : ℝ} (hR : 0 < R) (hRρ : R ≤ ρ) :
    IsSectorialSolution r {u} A Λ T a b R fun ζ v ↦ (T v).map (·.evalScalar (cexp ζ)) := by
  let D : ℂ → Matrix ι ι B := fun z ↦ diagonal fun k ↦ (Λ u k).eval (algebraMap ℂ B z)
  have hD (i j : ι) : Differentiable ℂ fun z ↦ D z i j := by
    rcases eq_or_ne i j with rfl | hij
    · simp only [D, diagonal_apply_eq]
      simp only [eval_eq_sum_range]
      have h : Differentiable ℂ fun z ↦ algebraMap ℂ B z := (algebraMapCLM ℂ B).differentiable
      fun_prop
    · simp only [D, diagonal_apply_ne _ hij]
      exact differentiable_const 0
  have hDT : taylorMatrix D 0 = normalFormMatrix (Λ u) := by
    ext i j : 1
    rcases eq_or_ne i j with rfl | hij
    · simp only [taylorMatrix_apply, D, diagonal_apply_eq, normalFormMatrix_apply_eq,
        taylorSeries_eval_algebraMap_zero]
    · simp only [taylorMatrix_apply, D, diagonal_apply_ne _ hij, normalFormMatrix_apply_ne _ hij,
        taylorSeries_const, map_zero]
  rw [← hDT] at hT
  have hsum (i j : ι) := hasFPowerSeriesOnBall_evalScalar (𝕜 := ℂ) (hrad i j)
  have hF (i j : ι) : DifferentiableOn ℂ (fun z : ℂ ↦ (T u i j).evalScalar z) (ball 0 ρ) :=
    (hsum i j).differentiableOn.mono (eball_ofReal (X := ℂ) ▸
      eball_subset_eball (hT.ofReal_le_radius hA (fun i j ↦ (hD i j).differentiableOn) hrad i j))
  have hmem {ζ : ℂ} (hζ : ζ ∈ logSector a b R) : cexp ζ ∈ ball 0 ρ := by
    rw [mem_ball_zero_iff, norm_exp]
    exact ((Real.lt_log_iff_exp_lt hR).1 (mem_logSector.1 hζ).1).trans_le hRρ
  refine ⟨fun i j ↦ ?_, ?_, fun i j ↦ ?_⟩
  · have h : DifferentiableOn ℂ (fun p : ℂ × P ↦ (T u i j).evalScalar (cexp p.1))
        (logSector a b R ×ˢ {u}) :=
      (hF i j).comp (by fun_prop) fun p hp ↦ hmem hp.1
    refine h.congr fun p hp ↦ ?_
    rw [map_apply, mem_singleton_iff.1 hp.2]
  · rintro v rfl ζ hζ i j
    exact hasDerivAt_comp_cexp (A := fun z ↦ A z v) (D := D)
      (F := fun z ↦ (T v).map (·.evalScalar z))
      ((hF i j).differentiableAt (isOpen_ball.mem_nhds (hmem hζ)))
      (hT.smul_deriv_evalScalar_eq hA (fun i j ↦ (hD i j).differentiableOn) hrad (hmem hζ) i j)
  · refine (hasSectorialExpansion_singleton_iff ..).2 fun a' b' _ _ ↦ ?_
    have h := ((hsum i j).hasFPowerSeriesAt.hasAsymptoticExpansion_zero.congr_coeff
      fun n ↦ coeff_mkPiRingSeries ..).comp_tendsto (tendsto_cexp_logSubsectorFilter a' b')
    simpa only [← Complex.exp_natCast_mul, Function.comp_def, map_apply] using h

variable [FiniteDimensional ℂ B] [IsLocalRing B] {U V : Set P} {χ : B →ₐ[ℂ] ℂ} {a b R : ℝ}
  {F : ℂ → P → Matrix ι ι B}

/-- If the formal gauge `T u` converges, then every sectorial solution on a sector of opening larger
than `π / r` is equal at `u` to the sum of `T u`, at the points `z = exp ζ` of the sector with
`|z| < ρ`. -/
theorem IsSectorialSolution.eq_evalScalar (h : IsSectorialSolution r V A Λ T a b R F)
    (hA : IsNormalFormFamily r ρ U χ A T Λ) (hab : π / r < b - a) (hu : u ∈ V) (huU : u ∈ U)
    (hrad : ∀ i j, 0 < (T u i j).radius) {ζ : ℂ} (hζ : ζ ∈ logSector a b R)
    (hζρ : ζ.re < Real.log ρ) : F ζ u = (T u).map (·.evalScalar (cexp ζ)) := by
  have : CompleteSpace B := FiniteDimensional.completeSpace ℂ B
  have h' : IsSectorialSolution r V A Λ T a b (Real.exp (Real.log R)) F :=
    { differentiableOn := by simpa only [logSector_exp_log] using h.differentiableOn
      hasDerivAt := by simpa only [logSector_exp_log] using h.hasDerivAt
      hasSectorialExpansion := h.hasSectorialExpansion }
  have hAu (i j : ι) : DifferentiableOn ℂ (fun z ↦ A z u i j) (ball 0 ρ) :=
    (hA.differentiableOn i j).comp (f := fun z ↦ (z, u)) (by fun_prop) fun z hz ↦ ⟨hz, huU⟩
  -- compare the two solutions on the sector of radius `R' = min R ρ`
  let R' := Real.exp (min (Real.log R) (Real.log ρ))
  have hR'ρ : R' ≤ ρ :=
    (Real.exp_le_exp.2 (min_le_right _ _)).trans_eq (Real.exp_log hA.radius_pos)
  refine sectorialSolution_unique hA (singleton_subset_iff.2 huU) hab
    (h'.mono (singleton_subset_iff.2 hu) le_rfl le_rfl (Real.exp_pos _)
      (Real.exp_le_exp.2 (min_le_left _ _)))
    ((hA.isFormalGauge u huU).isSectorialSolution_evalScalar hAu hrad a b (Real.exp_pos _)
      hR'ρ) u rfl ζ ?_
  rw [mem_logSector] at hζ ⊢
  exact ⟨by simpa using ⟨hζ.1, hζρ⟩, hζ.2⟩

/-- **No Stokes phenomenon for convergent gauges.** If the formal gauge `T u` converges, then any
two sectorial solutions on sectors of opening larger than `π / r` agree at `u` on the overlap of
their sectors. -/
theorem IsSectorialSolution.eq_of_forall_radius_pos {V₁ V₂ : Set P} {a₁ b₁ R₁ a₂ b₂ R₂ : ℝ}
    {F₁ F₂ : ℂ → P → Matrix ι ι B} (h₁ : IsSectorialSolution r V₁ A Λ T a₁ b₁ R₁ F₁)
    (h₂ : IsSectorialSolution r V₂ A Λ T a₂ b₂ R₂ F₂) (hA : IsNormalFormFamily r ρ U χ A T Λ)
    (hab₁ : π / r < b₁ - a₁) (hab₂ : π / r < b₂ - a₂) (huU : u ∈ U) (hu₁ : u ∈ V₁) (hu₂ : u ∈ V₂)
    (hrad : ∀ i j, 0 < (T u i j).radius) {ζ : ℂ}
    (hζ : ζ ∈ logSector a₁ b₁ R₁ ∩ logSector a₂ b₂ R₂) : F₁ ζ u = F₂ ζ u := by
  -- the overlap is again a sector
  have hinter : logSector (max a₁ a₂) (min b₁ b₂) (Real.exp (min (Real.log R₁) (Real.log R₂))) =
      logSector a₁ b₁ R₁ ∩ logSector a₂ b₂ R₂ := by
    ext ξ
    simp only [mem_logSector, mem_inter_iff, Real.log_exp, lt_min_iff, mem_Ioo, max_lt_iff]
    tauto
  have hd {V : Set P} {a b R : ℝ} {F : ℂ → P → Matrix ι ι B}
      (h : IsSectorialSolution r V A Λ T a b R F) (hu : u ∈ V) (i j : ι) :
      DifferentiableOn ℂ (fun ξ ↦ F ξ u i j) (logSector a b R) := fun ξ hξ ↦
    (h.hasDerivAt u hu ξ hξ i j).differentiableAt.differentiableWithinAt
  rw [← hinter] at hζ
  ext i j
  have hdiff : DifferentiableOn ℂ (fun ξ ↦ F₁ ξ u i j - F₂ ξ u i j)
      (logSector (max a₁ a₂) (min b₁ b₂) (Real.exp (min (Real.log R₁) (Real.log R₂)))) := by
    rw [hinter]
    exact ((hd h₁ hu₁ i j).mono inter_subset_left).sub ((hd h₂ hu₂ i j).mono inter_subset_right)
  refine sub_eq_zero.1 (hdiff.eqOn_zero_logSector (c := ζ.im)
    (T := min (Real.log ρ) (min (Real.log R₁) (Real.log R₂))) (mem_logSector.1 hζ).2
    (fun t ht ↦ ?_) hζ)
  -- both solutions are the sum of the gauge near the origin
  have hmem : (t + ζ.im * I : ℂ) ∈ logSector a₁ b₁ R₁ ∩ logSector a₂ b₂ R₂ := by
    rw [← hinter, mem_logSector]
    have h₁ := (lt_min_iff.1 ht).2
    have h₂ := (mem_logSector.1 hζ).2
    simpa using And.intro h₁ h₂
  have hre : (t + ζ.im * I : ℂ).re < Real.log ρ := by simpa using (lt_min_iff.1 ht).1
  rw [h₁.eq_evalScalar hA hab₁ hu₁ huU hrad hmem.1 hre,
    h₂.eq_evalScalar hA hab₂ hu₂ huU hrad hmem.2 hre, sub_self]

end Sectorial

end TauCeti
