/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.PrescribedPowerSums
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Topology.MetricSpace.UniformConvergence
import TauCeti.Analysis.Polynomial.Monic.OfCoeff
import TauCeti.Analysis.Polynomial.ContinuityOfRoots.Holder
import TauCeti.Analysis.Polynomial.PrescribedPowerSums
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.Bochner.Dirac
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.MeasureTheory.Measure.FiniteMeasure.Basic
import TauCeti.MeasureTheory.Measure.Prokhorov
import TauCeti.Probability.Moments.CompactDeterminacy
import TauCeti.Topology.Compactness.Compact
import TauCeti.Topology.UniformSpace.Ascoli
import TauCeti.Topology.UniformSpace.HeineCantor

/-!
# Measures with small Newton variance are close to their root counting measures

Let `σ = μ - ν` be a signed measure on `ℂ`, given by two finite measures `μ` and `ν` carried by
the closed disc of radius `R`, with total mass `μ(ℂ) - ν(ℂ) = m`. Its moments `Mₖ = ∫ wᵏ dσ`
determine, through Newton's identities, the monic polynomial `P_σ = TauCeti.newtonPolynomial M m`
whose roots `R_σ`, counted with multiplicity, have power sums `M₁, …, Mₘ`. When `σ` is the
counting measure of `m` points, `R_σ` consists of these points. This file proves the
corresponding **compact moment lemma**: if the negative part `ν` has small mass and the *Newton
variance* `∫ |P_σ(w)|² dμ(w)` is small, then `σ` is uniformly close, in the bounded-Lipschitz
distance, to the counting measure `∑_{V ∈ R_σ} δ_V` of the roots of `P_σ`
(`TauCeti.exists_forall_abs_integral_sub_sum_roots_le`). The tolerance depends only on `m`, `R`
and the required accuracy; no rate is asserted. The same holds against any fixed continuous test
function (`TauCeti.exists_forall_norm_integral_sub_sum_roots_le`), for instance the mixed
monomials `wˡ * conj w`, which compares the mixed moments `∫ wˡ * conj w dσ` with
`∑_{V ∈ R_σ} Vˡ * conj V`.

In the large-parameter analysis of the Seiberg–Witten equations near a pseudoholomorphic curve,
`σ` is the normalized curvature density on a normal disc, and these statements identify it with
the counting measure of the algebraic roots of its moment polynomial, uniformly over the
fibres.

The proof is by compactness. Along an ultrafilter, the measures `μ` and the root counting
measures converge narrowly (Prokhorov's theorem on a disc), the moments and the coefficients of
`P_σ` converge, and both limits are carried by the finitely many roots of the limiting
polynomial: for `μ` because the limiting Newton variance vanishes, for the roots by continuity.
Both limits have the same first `m` moments, so they agree by the invertibility of the Vandermonde
matrix (`TauCeti.Measure.ext_of_forall_lt_card_integral_pow_eq_of_support`, in
`TauCeti.Probability.Moments.CompactDeterminacy`).

**Small tails.** The measure `μ` need not be carried by the disc `B` of radius `R`: it suffices
that its moments of order at most `m` are integrable and that its tails `∫_{Bᶜ} |w|ᵏ dμ`, `k ≤ m`,
are small, with the Newton variance taken over `B`
(`TauCeti.exists_forall_abs_integral_sub_sum_roots_le_of_setIntegral_compl_le`); the compact moment
lemma is its case of measures carried by `B`. Moving the mass of
`μ` outside `B` to the origin gives the measure `μ|_B + μ(Bᶜ) δ₀`, carried by a disc. This changes
the moments of order at most `m`, and the integrals of bounded test functions, only by amounts
bounded by the tails. Along an ultrafilter the moments of both measures then have the same limit,
the roots of the two Newton polynomials are matched within any prescribed distance by continuity of
roots (`Polynomial.eventually_rel_roots_norm_sub_lt`), and the compactness argument applies to the
moved measures. This covers densities positive everywhere with rapidly decaying tails, such as
the dilated flux densities of plane vortices.

Independently of any smallness, the moments satisfy `|M_k| ≤ V Rᵏ` with `V = μ(ℂ) + ν(ℂ)`, so the
`j`-th Newton coefficient `b_j` of the moments is at most `((V + 1) R)ʲ` and every root of `P_σ`
lies in the disc of radius `2 (V + 1) R` (`TauCeti.norm_newtonCoeff_integral_pow_sub_le`,
`TauCeti.norm_le_of_mem_roots_newtonPolynomial_integral_pow_sub`). These bounds hold for every
signed measure of bounded variation on the disc, before `P_σ` is known to describe its mass.

The Newton variance is stable under perturbation of the moments: if a moment sequence `M` is
within `δ Rᵏ` of a sequence `M'` with `‖M' k‖ ≤ V Rᵏ`, then the mean square of the Newton
polynomial of `M` against a finite measure `μ` carried by the disc is at most twice that of `M'`
plus `2 μ(ℂ) ((m + 1) δ ((2V + 3) R)ᵐ)²` (`TauCeti.integral_norm_eval_newtonPolynomial_sq_le`).

## Main results

* `TauCeti.exists_forall_abs_integral_sub_sum_roots_le`: the compact moment lemma, in the
  bounded-Lipschitz distance.
* `TauCeti.exists_forall_norm_integral_sub_sum_roots_le`: the same against a fixed continuous
  test function.
* `TauCeti.integrable_of_continuousOn_of_measure_compl_closedBall_eq_zero`,
  `TauCeti.norm_integral_le_of_measure_compl_closedBall_eq_zero`: functions continuous on the disc
  are integrable against finite measures carried by it, and a bound on the disc bounds the
  integral by the mass.
* `TauCeti.exists_forall_abs_integral_sub_sum_roots_le_of_setIntegral_compl_le`: the compact
  moment lemma for measures with small tails outside the disc.
* `TauCeti.norm_integral_pow_sub_le`: the moments of `σ` are bounded by `(μ(ℂ) + ν(ℂ)) Rᵏ`.
* `TauCeti.norm_newtonCoeff_integral_pow_sub_le`,
  `TauCeti.norm_le_of_mem_roots_newtonPolynomial_integral_pow_sub`: the coefficients of `P_σ` and
  its roots are bounded in terms of `R` and the bound `μ(ℂ) + ν(ℂ)` on the total variation of `σ`
  alone.
* `TauCeti.integral_norm_eval_newtonPolynomial_sq_le`: the Newton variance against a nearby
  moment sequence.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918.
-/

public section

noncomputable section

open MeasureTheory Filter Topology Metric Set Polynomial
open scoped NNReal BoundedContinuousFunction

namespace TauCeti

/-! ### The compactness argument -/

/-- The lower coefficients of `newtonPolynomial M m` (`TauCeti.newtonPolynomial_eq_monicOfCoeff`)
depend continuously on `M`. -/
private lemma continuous_newtonPolynomial_lowerCoeff (m : ℕ) :
    Continuous fun (M : ℕ → ℂ) (i : Fin m) => (-1 : ℂ) ^ (m - i) * newtonCoeff M (m - i) :=
  continuous_pi fun _ => continuous_const.mul (continuous_newtonCoeff _)

/-- The roots of the Newton polynomials of a convergent family of sequences stay in a bounded
set, by Cauchy's bound `TauCeti.Polynomial.norm_lt_of_isRoot_monicOfCoeff`. -/
private lemma exists_eventually_forall_mem_roots_norm_le {ι : Type*} {L : Filter ι}
    {M : ι → ℕ → ℂ} {M₀ : ℕ → ℂ} (hM : Tendsto M L (𝓝 M₀)) (m : ℕ) :
    ∃ B, 0 ≤ B ∧ ∀ᶠ i in L, ∀ r ∈ (newtonPolynomial (M i) m).roots, ‖r‖ ≤ B := by
  have hc := continuous_newtonPolynomial_lowerCoeff m
  refine ⟨‖fun i : Fin m => (-1 : ℂ) ^ (m - i) * newtonCoeff M₀ (m - i)‖ + 2, by positivity, ?_⟩
  filter_upwards [(((continuous_norm.comp hc).tendsto M₀).comp hM).eventually
    (eventually_le_nhds (lt_add_one _))] with i hi r hr
  have hroot := (mem_roots (monic_newtonPolynomial (M i) m).ne_zero).1 hr
  rw [newtonPolynomial_eq_monicOfCoeff] at hroot
  have := Polynomial.norm_lt_of_isRoot_monicOfCoeff _ hroot
  simp only [Function.comp_apply] at hi
  linarith

/-- The Newton variance integrands `|P_M(w)|²` of a convergent family of sequences `M` converge
uniformly on discs. -/
private lemma tendstoUniformlyOn_norm_eval_newtonPolynomial_sq {ι : Type*} {L : Filter ι}
    {M : ι → ℕ → ℂ} {M₀ : ℕ → ℂ} (hM : Tendsto M L (𝓝 M₀)) (m : ℕ) (B : ℝ) :
    TendstoUniformlyOn (fun i w => ‖(newtonPolynomial (M i) m).eval w‖ ^ 2)
      (fun w => ‖(newtonPolynomial M₀ m).eval w‖ ^ 2) L (closedBall 0 B) := by
  have hΦ : Continuous fun q : (ℕ → ℂ) × ℂ => (newtonPolynomial q.1 m).eval q.2 := by
    simp_rw [newtonPolynomial_eq_monicOfCoeff]
    exact continuousOn_univ.1 (Polynomial.continuousOn_eval_monicOfCoeff _
      ((continuous_newtonPolynomial_lowerCoeff m).comp continuous_fst).continuousOn
      continuous_snd.continuousOn)
  exact Continuous.tendstoUniformlyOn_of_tendsto
    (Φ := fun M w => ‖(newtonPolynomial M m).eval w‖ ^ 2) ((continuous_norm.comp hΦ).pow 2)
    (isCompact_closedBall 0 B) hM

/-- On the disc of radius `R`, the powers `wᵏ` are bounded by `Rᵏ`. -/
theorem norm_pow_le_of_mem_closedBall {R : ℝ} {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) R)
    (k : ℕ) : ‖w ^ k‖ ≤ R ^ k := by
  rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 hw) k

/-- A function continuous on the closed disc of radius `R` is integrable against every finite
measure carried by that disc. -/
theorem integrable_of_continuousOn_of_measure_compl_closedBall_eq_zero {F : Type*}
    [NormedAddCommGroup F] {μ : Measure ℂ} [IsFiniteMeasure μ] {R : ℝ}
    (hμR : μ (closedBall 0 R)ᶜ = 0) {h : ℂ → F} (hh : ContinuousOn h (closedBall 0 R)) :
    Integrable h μ := by
  rw [← Measure.restrict_eq_self_of_ae_mem (s := closedBall 0 R) (mem_ae_iff.2 hμR)]
  exact hh.integrableOn_compact (isCompact_closedBall 0 R)

/-- A function bounded by `C` on the closed disc of radius `R` integrates against a finite
measure `μ` carried by that disc to at most `C μ(ℂ)`. -/
theorem norm_integral_le_of_measure_compl_closedBall_eq_zero {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {μ : Measure ℂ} [IsFiniteMeasure μ] {R : ℝ}
    (hμR : μ (closedBall 0 R)ᶜ = 0) {h : ℂ → F} {C : ℝ} (hC : ∀ w ∈ closedBall 0 R, ‖h w‖ ≤ C) :
    ‖∫ w, h w ∂μ‖ ≤ C * μ.real univ :=
  norm_integral_le_of_norm_le_const <|
    (show ∀ᵐ w ∂μ, w ∈ closedBall (0 : ℂ) R from mem_ae_iff.2 hμR).mono hC

/-- The moments of `σ = μ - ν`, for finite measures carried by the closed disc of radius `R`,
satisfy `|∫ wᵏ dσ| ≤ (μ(ℂ) + ν(ℂ)) Rᵏ`. -/
theorem norm_integral_pow_sub_le {μ ν : Measure ℂ} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {R : ℝ} (hμR : μ (closedBall 0 R)ᶜ = 0) (hνR : ν (closedBall 0 R)ᶜ = 0)
    (k : ℕ) : ‖∫ w, w ^ k ∂μ - ∫ w, w ^ k ∂ν‖ ≤ (μ.real univ + ν.real univ) * R ^ k := by
  have hbound {ρ : Measure ℂ} [IsFiniteMeasure ρ] (hρ : ρ (closedBall 0 R)ᶜ = 0) :
      ‖∫ w, w ^ k ∂ρ‖ ≤ R ^ k * ρ.real univ :=
    norm_integral_le_of_measure_compl_closedBall_eq_zero hρ fun _ hw =>
      norm_pow_le_of_mem_closedBall hw k
  calc ‖∫ w, w ^ k ∂μ - ∫ w, w ^ k ∂ν‖ ≤ ‖∫ w, w ^ k ∂μ‖ + ‖∫ w, w ^ k ∂ν‖ := norm_sub_le _ _
    _ ≤ R ^ k * μ.real univ + R ^ k * ν.real univ := add_le_add (hbound hμR) (hbound hνR)
    _ = (μ.real univ + ν.real univ) * R ^ k := by ring

/-- The moments of the signed measures `μ i - ν i`, carried by a disc and of eventually bounded
masses, converge along an ultrafilter. -/
private lemma exists_tendsto_moments {ι : Type*} {U : Ultrafilter ι} {R : ℝ} (hR : 0 ≤ R)
    {μ ν : ι → Measure ℂ} [∀ i, IsFiniteMeasure (μ i)] [∀ i, IsFiniteMeasure (ν i)]
    (hμR : ∀ i, μ i (closedBall 0 R)ᶜ = 0) (hνR : ∀ i, ν i (closedBall 0 R)ᶜ = 0) {C : ℝ}
    (hC : ∀ᶠ i in U, (μ i).real univ ≤ C ∧ (ν i).real univ ≤ C) :
    ∃ M₀ : ℕ → ℂ, Tendsto (fun i k => ∫ w, w ^ k ∂μ i - ∫ w, w ^ k ∂ν i) U (𝓝 M₀) := by
  have hlim (k : ℕ) : ∃ c, Tendsto (fun i => ∫ w, w ^ k ∂μ i - ∫ w, w ^ k ∂ν i) U (𝓝 c) := by
    obtain ⟨c, -, hc⟩ := IsCompact.exists_tendsto_of_eventually_mem (U := U)
      (isCompact_closedBall (0 : ℂ) (2 * C * R ^ k)) <| hC.mono fun i hi => by
        rw [mem_closedBall_zero_iff]
        exact (norm_integral_pow_sub_le (hμR i) (hνR i) k).trans
          (by nlinarith [pow_nonneg hR k, hi.1, hi.2])
    exact ⟨c, hc⟩
  choose M₀ hM₀ using hlim
  exact ⟨M₀, tendsto_pi_nhds.2 hM₀⟩

/-- The root counting measure of the Newton polynomial of the moments of `μ - ν` has total mass
`m`, and moments of order at most `m` equal those of `μ - ν`. -/
private lemma integral_pow_sum_roots_newtonPolynomial {μ ν : Measure ℂ}
    {m : ℕ} (hmass : μ.real univ - ν.real univ = m) {k : ℕ} (hk : k ≤ m) :
    ∫ w, w ^ k ∂((newtonPolynomial (fun k => ∫ w, w ^ k ∂μ - ∫ w, w ^ k ∂ν) m).roots.map
      Measure.dirac).sum = ∫ w, w ^ k ∂μ - ∫ w, w ^ k ∂ν := by
  rw [Multiset.integral_sum_map_dirac]
  rcases Nat.eq_zero_or_pos k with rfl | hk₀
  · simp only [pow_zero, integral_const, Complex.real_smul, mul_one, Multiset.map_const',
      Multiset.sum_replicate, nsmul_eq_mul, card_roots_newtonPolynomial]
    exact_mod_cast hmass.symm
  · exact sum_map_pow_roots_newtonPolynomial _ hk₀ hk

/-- Along an ultrafilter, the moments converge, and the measures `μ i` and the root counting
measures of the Newton polynomials converge narrowly to limits carried by a common disc. -/
private lemma exists_tendsto_finiteMeasure_roots {ι : Type*} {U : Ultrafilter ι} {m : ℕ} {R : ℝ}
    (hR : 0 ≤ R) {μ ν : ι → Measure ℂ} [∀ i, IsFiniteMeasure (μ i)] [∀ i, IsFiniteMeasure (ν i)]
    (hμR : ∀ i, μ i (closedBall 0 R)ᶜ = 0) (hνR : ∀ i, ν i (closedBall 0 R)ᶜ = 0)
    (hmass : ∀ i, (μ i).real univ - (ν i).real univ = m)
    (hν : Tendsto (fun i => (ν i).real univ) U (𝓝 0))
    {τ : ι → Measure ℂ} [∀ i, IsFiniteMeasure (τ i)]
    (hτ : ∀ i, τ i = ((newtonPolynomial (fun k => ∫ w, w ^ k ∂μ i - ∫ w, w ^ k ∂ν i) m).roots.map
      Measure.dirac).sum) :
    ∃ (M₀ : ℕ → ℂ) (B : ℝ) (ρ ρ' : FiniteMeasure ℂ),
      Tendsto (fun i k => ∫ w, w ^ k ∂μ i - ∫ w, w ^ k ∂ν i) U (𝓝 M₀) ∧
      (∀ i, μ i (closedBall 0 B)ᶜ = 0) ∧
      (∀ᶠ i in U, τ i (closedBall 0 B)ᶜ = 0) ∧
      (ρ : Measure ℂ) (closedBall 0 B)ᶜ = 0 ∧ (ρ' : Measure ℂ) (closedBall 0 B)ᶜ = 0 ∧
      Tendsto (β := FiniteMeasure ℂ) (fun i => ⟨μ i, inferInstance⟩) U (𝓝 ρ) ∧
      Tendsto (β := FiniteMeasure ℂ) (fun i => ⟨τ i, inferInstance⟩) U (𝓝 ρ') := by
  have hν1 : ∀ᶠ i in U, (ν i).real univ ≤ 1 := hν.eventually (eventually_le_nhds one_pos)
  have hμmass : ∀ i, (μ i).real univ = m + (ν i).real univ := fun i => by linarith [hmass i]
  obtain ⟨M₀, hM⟩ := exists_tendsto_moments hR hμR hνR (C := m + 1) <|
    hν1.mono fun i hi => ⟨by rw [hμmass]; linarith, by linarith⟩
  obtain ⟨B₀, _, hroots⟩ := exists_eventually_forall_mem_roots_norm_le hM m
  set B := max B₀ R
  have hBK : IsCompact (closedBall (0 : ℂ) B) := isCompact_closedBall 0 B
  have hμB (i : ι) : μ i (closedBall 0 B)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.2 (closedBall_subset_closedBall (le_max_right _ _)))
      (hμR i)
  have hτB : ∀ᶠ i in U, τ i (closedBall 0 B)ᶜ = 0 := hroots.mono fun i hi => by
    rw [hτ]
    exact Multiset.sum_map_dirac_apply_eq_zero measurableSet_closedBall.compl fun z hz hzB =>
      hzB (mem_closedBall_zero_iff.2 ((hi z hz).trans (le_max_left _ _)))
  obtain ⟨ρ, hρB, hρ⟩ := exists_tendsto_finiteMeasure_of_eventually_measure_compl_eq_zero
    (μs := fun i => (⟨μ i, inferInstance⟩ : FiniteMeasure ℂ)) hBK (C := m + 1) <|
    hν1.mono fun i hi => ⟨hμB i, by
      simp only [FiniteMeasure.toMeasure_mk, hμmass]; linarith⟩
  obtain ⟨ρ', hρ'B, hρ'⟩ := exists_tendsto_finiteMeasure_of_eventually_measure_compl_eq_zero
    (μs := fun i => (⟨τ i, inferInstance⟩ : FiniteMeasure ℂ)) hBK (C := m) <|
    hτB.mono fun i hi => ⟨hi, by simp [hτ]⟩
  exact ⟨M₀, B, ρ, ρ', hM, hμB, hτB, hρB, hρ'B, hρ, hρ'⟩

/-- Two finite measures carried by a disc, with the same moments of order at most `m` and with
vanishing mean squared value of the Newton polynomial of these moments, are equal. -/
private lemma measure_eq_of_integral_pow_eq_of_integral_norm_eval_newtonPolynomial_sq_eq_zero
    {M₀ : ℕ → ℂ} {m : ℕ} {B : ℝ} {ρ ρ' : Measure ℂ} [IsFiniteMeasure ρ] [IsFiniteMeasure ρ']
    (hρB : ρ (closedBall 0 B)ᶜ = 0) (hρ'B : ρ' (closedBall 0 B)ᶜ = 0)
    (hρmom : ∀ k ≤ m, ∫ w, w ^ k ∂ρ = M₀ k) (hρ'mom : ∀ k ≤ m, ∫ w, w ^ k ∂ρ' = M₀ k)
    (hρvar : ∫ w, ‖(newtonPolynomial M₀ m).eval w‖ ^ 2 ∂ρ = 0)
    (hρ'var : ∫ w, ‖(newtonPolynomial M₀ m).eval w‖ ^ 2 ∂ρ' = 0) : ρ = ρ' := by
  set P₀ := newtonPolynomial M₀ m
  have hP₀ : P₀ ≠ 0 := (monic_newtonPolynomial M₀ m).ne_zero
  have hcard : P₀.roots.toFinset.card ≤ m :=
    (Multiset.toFinset_card_le _).trans (card_roots_newtonPolynomial M₀ m).le
  have hP₀cont : Continuous fun w => ‖P₀.eval w‖ ^ 2 := (continuous_norm.comp P₀.continuous).pow 2
  have hroots₀ {ρ₀ : Measure ℂ} [IsFiniteMeasure ρ₀] (hρ₀B : ρ₀ (closedBall 0 B)ᶜ = 0)
      (hρ₀var : ∫ w, ‖P₀.eval w‖ ^ 2 ∂ρ₀ = 0) : ρ₀ (↑P₀.roots.toFinset)ᶜ = 0 := by
    exact MeasureTheory.measure_compl_roots_eq_zero_of_integral_norm_eval_sq_eq_zero hP₀
      (integrable_of_continuousOn_of_measure_compl_closedBall_eq_zero hρ₀B hP₀cont.continuousOn)
      hρ₀var
  exact Measure.ext_of_forall_lt_card_integral_pow_eq_of_support
    P₀.roots.toFinset (hroots₀ hρB hρvar) (hroots₀ hρ'B hρ'var) fun k hk => by
      rw [hρmom k (by omega), hρ'mom k (by omega)]

/-- If the measures `μ i` and the root counting measures `τ i` converge narrowly to limits carried
by a disc and the Newton variances tend to zero, then the signed integrals minus the root sums tend
to zero. -/
private theorem tendsto_integral_sub_sum_roots_of_tendsto_finiteMeasure {𝕜 : Type*} [RCLike 𝕜]
    {ι : Type*} {U : Ultrafilter ι} {m : ℕ} {R : ℝ} {μ ν : ι → Measure ℂ}
    [∀ i, IsFiniteMeasure (μ i)] [∀ i, IsFiniteMeasure (ν i)]
    (hνR : ∀ i, ν i (closedBall 0 R)ᶜ = 0)
    (hmass : ∀ i, (μ i).real univ - (ν i).real univ = m)
    (hν : Tendsto (fun i => (ν i).real univ) U (𝓝 0))
    (hvar : Tendsto (fun i => ∫ w, ‖(newtonPolynomial
      (fun k => ∫ w, w ^ k ∂μ i - ∫ w, w ^ k ∂ν i) m).eval w‖ ^ 2 ∂μ i) U (𝓝 0))
    {f : ι → ℂ → 𝕜} {g : ℂ → 𝕜} (hf : ∀ i, Continuous (f i)) (hg : Continuous g)
    (hfg : ∀ B, TendstoUniformlyOn f g U (closedBall 0 B))
    {τ : ι → Measure ℂ} [∀ i, IsFiniteMeasure (τ i)]
    (hτ : ∀ i, τ i = ((newtonPolynomial (fun k => ∫ w, w ^ k ∂μ i - ∫ w, w ^ k ∂ν i) m).roots.map
      Measure.dirac).sum)
    {M₀ : ℕ → ℂ} {B : ℝ} {ρ ρ' : FiniteMeasure ℂ}
    (hM : Tendsto (fun i k => ∫ w, w ^ k ∂μ i - ∫ w, w ^ k ∂ν i) U (𝓝 M₀))
    (hμB : ∀ i, μ i (closedBall 0 B)ᶜ = 0)
    (hτB : ∀ᶠ i in U, τ i (closedBall 0 B)ᶜ = 0)
    (hρB : (ρ : Measure ℂ) (closedBall 0 B)ᶜ = 0) (hρ'B : (ρ' : Measure ℂ) (closedBall 0 B)ᶜ = 0)
    (hρ : Tendsto (β := FiniteMeasure ℂ) (fun i => ⟨μ i, inferInstance⟩) U (𝓝 ρ))
    (hρ' : Tendsto (β := FiniteMeasure ℂ) (fun i => ⟨τ i, inferInstance⟩) U (𝓝 ρ')) :
    Tendsto (fun i => ∫ w, f i w ∂μ i - ∫ w, f i w ∂ν i - ((newtonPolynomial
      (fun k => ∫ w, w ^ k ∂μ i - ∫ w, w ^ k ∂ν i) m).roots.map (f i)).sum) U (𝓝 0) := by
  set M : ι → ℕ → ℂ := fun i k => ∫ w, w ^ k ∂μ i - ∫ w, w ^ k ∂ν i
  set P : ι → ℂ[X] := fun i => newtonPolynomial (M i) m
  have hP2 := tendstoUniformlyOn_norm_eval_newtonPolynomial_sq hM m
  have hconst {h : ℂ → ℂ} : TendstoUniformlyOn (fun _ : ι => h) h U (closedBall 0 B) :=
    fun _ hu => Eventually.of_forall fun _ _ _ => refl_mem_uniformity hu
  -- The limits `ρ` and `ρ'` have the same moments of order at most `m`, namely `M₀`.
  have hρmom (k : ℕ) : ∫ w, w ^ k ∂(ρ : Measure ℂ) = M₀ k := by
    have hνk : Tendsto (fun i => ∫ w, w ^ k ∂ν i) U (𝓝 0) :=
      MeasureTheory.tendsto_integral_of_tendsto_measureReal_univ hνR hν
        (.of_forall fun _ _ hw => norm_pow_le_of_mem_closedBall hw k)
    refine tendsto_nhds_unique (FiniteMeasure.tendsto_integral_of_tendstoUniformlyOn_closedBall hρ
      (.of_forall hμB) hρB (fun _ => (continuous_pow k).continuousOn)
      (continuous_pow k).continuousOn hconst) ?_
    simpa [M] using ((tendsto_pi_nhds.1 hM k).add hνk)
  have hρ'mom (k : ℕ) (hk : k ≤ m) : ∫ w, w ^ k ∂(ρ' : Measure ℂ) = M₀ k :=
    tendsto_nhds_unique (FiniteMeasure.tendsto_integral_of_tendstoUniformlyOn_closedBall hρ'
      hτB hρ'B (fun _ => (continuous_pow k).continuousOn) (continuous_pow k).continuousOn hconst)
      ((tendsto_pi_nhds.1 hM k).congr fun i => by
        simp only [FiniteMeasure.toMeasure_mk]
        rw [hτ]
        exact (integral_pow_sum_roots_newtonPolynomial (hmass i) hk).symm)
  -- Both limits have vanishing Newton variance for the limiting polynomial.
  have hPcont (i : ι) : Continuous fun w => ‖(P i).eval w‖ ^ 2 :=
    (continuous_norm.comp (P i).continuous).pow 2
  have hP₀cont : Continuous fun w => ‖(newtonPolynomial M₀ m).eval w‖ ^ 2 :=
    (continuous_norm.comp (newtonPolynomial M₀ m).continuous).pow 2
  have hρvar : ∫ w, ‖(newtonPolynomial M₀ m).eval w‖ ^ 2 ∂(ρ : Measure ℂ) = 0 :=
    tendsto_nhds_unique (FiniteMeasure.tendsto_integral_of_tendstoUniformlyOn_closedBall hρ
      (.of_forall hμB) hρB (fun i => (hPcont i).continuousOn) hP₀cont.continuousOn (hP2 B)) hvar
  have hρ'var : ∫ w, ‖(newtonPolynomial M₀ m).eval w‖ ^ 2 ∂(ρ' : Measure ℂ) = 0 :=
    tendsto_nhds_unique (FiniteMeasure.tendsto_integral_of_tendstoUniformlyOn_closedBall hρ'
      hτB hρ'B (fun i => (hPcont i).continuousOn) hP₀cont.continuousOn (hP2 B))
      (tendsto_const_nhds.congr fun i =>
        by
        simp only [FiniteMeasure.toMeasure_mk]
        rw [hτ]
        exact (Polynomial.integral_norm_eval_sq_sum_roots_eq_zero _).symm)
  have hρρ' : (ρ : Measure ℂ) = ρ' :=
    measure_eq_of_integral_pow_eq_of_integral_norm_eval_newtonPolynomial_sq_eq_zero hρB hρ'B
      (fun k _ => hρmom k) hρ'mom hρvar hρ'var
  -- Compare the three terms with their limits; the integrals against `ν i` vanish in the limit.
  have hT₁ : Tendsto (fun i => ∫ w, f i w ∂μ i) U (𝓝 (∫ w, g w ∂(ρ : Measure ℂ))) :=
    FiniteMeasure.tendsto_integral_of_tendstoUniformlyOn_closedBall hρ (.of_forall hμB) hρB
      (fun i => (hf i).continuousOn) hg.continuousOn (hfg B)
  have hT₂ := MeasureTheory.tendsto_integral_of_tendsto_measureReal_univ_of_tendstoUniformlyOn
    (isCompact_closedBall 0 R) hνR hν hg.continuousOn (hfg R)
  have hT₃ : Tendsto (fun i => ((P i).roots.map (f i)).sum) U
      (𝓝 (∫ w, g w ∂(ρ' : Measure ℂ))) :=
    (FiniteMeasure.tendsto_integral_of_tendstoUniformlyOn_closedBall hρ' hτB hρ'B
      (fun i => (hf i).continuousOn) hg.continuousOn (hfg B)).congr fun i => by
      simp [P, M, hτ, Multiset.integral_sum_map_dirac]
  simpa [hρρ'] using (hT₁.sub hT₂).sub hT₃

/-- The compactness core of the moment lemma, along an ultrafilter: if the negative masses and the
Newton variances tend to zero, then the signed measures and the root counting measures have the
same limit against test functions converging uniformly on discs. -/
private theorem tendsto_integral_sub_sum_roots {𝕜 : Type*} [RCLike 𝕜] {ι : Type*}
    {U : Ultrafilter ι} {m : ℕ} {R : ℝ} (hR : 0 ≤ R) {μ ν : ι → Measure ℂ}
    [∀ i, IsFiniteMeasure (μ i)] [∀ i, IsFiniteMeasure (ν i)]
    (hμR : ∀ i, μ i (closedBall 0 R)ᶜ = 0) (hνR : ∀ i, ν i (closedBall 0 R)ᶜ = 0)
    (hmass : ∀ i, (μ i).real univ - (ν i).real univ = m)
    (hν : Tendsto (fun i => (ν i).real univ) U (𝓝 0))
    (hvar : Tendsto (fun i => ∫ w, ‖(newtonPolynomial
      (fun k => ∫ w, w ^ k ∂μ i - ∫ w, w ^ k ∂ν i) m).eval w‖ ^ 2 ∂μ i) U (𝓝 0))
    {f : ι → ℂ → 𝕜} {g : ℂ → 𝕜} (hf : ∀ i, Continuous (f i)) (hg : Continuous g)
    (hfg : ∀ B, TendstoUniformlyOn f g U (closedBall 0 B)) :
    Tendsto (fun i => ∫ w, f i w ∂μ i - ∫ w, f i w ∂ν i - ((newtonPolynomial
      (fun k => ∫ w, w ^ k ∂μ i - ∫ w, w ^ k ∂ν i) m).roots.map (f i)).sum) U (𝓝 0) := by
  obtain ⟨M₀, B, ρ, ρ', hM, hμB, hτB, hρB, hρ'B, hρ, hρ'⟩ :=
    exists_tendsto_finiteMeasure_roots hR hμR hνR hmass hν fun _ => rfl
  exact tendsto_integral_sub_sum_roots_of_tendsto_finiteMeasure hνR hmass hν hvar hf hg hfg
    (fun _ => rfl) hM hμB hτB hρB hρ'B hρ hρ'

/-- The sequential form of the compactness core, used for
`TauCeti.exists_forall_norm_integral_sub_sum_roots_le`: for data whose negative masses and Newton
variances are at most `1 / (n + 1)`, some index satisfies any required accuracy, against test
functions converging uniformly on discs along an ultrafilter. -/
private lemma exists_norm_integral_sub_sum_roots_lt {𝕜 : Type*} [RCLike 𝕜] {m : ℕ} {R : ℝ}
    {μ ν : ℕ → Measure ℂ} [∀ n, IsFiniteMeasure (μ n)] [∀ n, IsFiniteMeasure (ν n)]
    (hμR : ∀ n, μ n (closedBall 0 R)ᶜ = 0) (hνR : ∀ n, ν n (closedBall 0 R)ᶜ = 0)
    (hmass : ∀ n, (μ n).real univ - (ν n).real univ = m)
    (hνδ : ∀ n, (ν n).real univ ≤ 1 / (n + 1))
    (hvar : ∀ n, ∫ w, ‖(newtonPolynomial
      (fun k => ∫ w, w ^ k ∂μ n - ∫ w, w ^ k ∂ν n) m).eval w‖ ^ 2 ∂μ n ≤ 1 / (n + 1))
    {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop) {f : ℕ → ℂ → 𝕜} {g : ℂ → 𝕜}
    (hf : ∀ n, Continuous (f n)) (hg : Continuous g)
    (hfg : ∀ B, TendstoUniformlyOn f g U (closedBall 0 B)) {ε : ℝ} (hε : 0 < ε) :
    ∃ n, ‖∫ w, f n w ∂μ n - ∫ w, f n w ∂ν n - ((newtonPolynomial
      (fun k => ∫ w, w ^ k ∂μ n - ∫ w, w ^ k ∂ν n) m).roots.map (f n)).sum‖ < ε := by
  have hsub : (closedBall (0 : ℂ) (max R 0))ᶜ ⊆ (closedBall 0 R)ᶜ :=
    compl_subset_compl.2 (closedBall_subset_closedBall (le_max_left _ _))
  have hδ : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) U (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left hU
  have h := tendsto_integral_sub_sum_roots (U := U) (le_max_right R 0)
    (fun n => measure_mono_null hsub (hμR n)) (fun n => measure_mono_null hsub (hνR n)) hmass
    (squeeze_zero (fun n => measureReal_nonneg) hνδ hδ)
    (squeeze_zero (fun n => integral_nonneg fun w => by positivity) hvar hδ) hf hg hfg
  simpa using (Metric.tendsto_nhds.1 h ε hε).exists

/-- **The compact moment lemma against a fixed continuous test function.** For a continuous
`g : ℂ → 𝕜` and every accuracy `ε > 0` there is a tolerance `δ > 0`, depending only on `g`, `m`,
`R` and `ε`, with the following property. If `σ = μ - ν` is a signed measure on `ℂ`, given by
finite measures `μ`, `ν` carried by the closed disc of radius `R`, with total mass `m`, negative
mass `ν(ℂ)` at most `δ` and Newton variance `∫ |P(w)|² dμ(w)` at most `δ`, then the integral of
`g` against `σ` is within `ε` of the sum of `g` over the roots of `P`. For
`g(w) = wˡ * conj w` this compares the mixed moments of `σ` with those of the roots. -/
theorem exists_forall_norm_integral_sub_sum_roots_le {𝕜 : Type*} [RCLike 𝕜] (m : ℕ) (R : ℝ)
    {g : ℂ → 𝕜} (hg : Continuous g) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (μ ν : Measure ℂ) [IsFiniteMeasure μ] [IsFiniteMeasure ν],
      μ (closedBall 0 R)ᶜ = 0 → ν (closedBall 0 R)ᶜ = 0 →
      μ.real univ - ν.real univ = m → ν.real univ ≤ δ →
      ∫ w, ‖(newtonPolynomial (fun k => ∫ w, w ^ k ∂μ - ∫ w, w ^ k ∂ν) m).eval w‖ ^ 2 ∂μ ≤ δ →
        ‖∫ w, g w ∂μ - ∫ w, g w ∂ν -
          ((newtonPolynomial (fun k => ∫ w, w ^ k ∂μ - ∫ w, w ^ k ∂ν) m).roots.map g).sum‖ ≤
          ε := by
  by_contra! h
  choose μ ν hμ hν hμR hνR hmass hνδ hvar hgε using
    fun n : ℕ => h (1 / (n + 1)) Nat.one_div_pos_of_nat
  obtain ⟨n, hn⟩ := exists_norm_integral_sub_sum_roots_lt (f := fun _ => g) hμR hνR hmass hνδ
    hvar (Ultrafilter.of_le atTop) (fun _ => hg) hg
    (fun B u hu => Eventually.of_forall fun _ _ _ => refl_mem_uniformity hu) hε
  exact (hgε n).not_gt hn

/-! ### Measures with small tails -/

section Tail

variable {μ : Measure ℂ} {R : ℝ}

/-- Moving the mass outside the closed disc `B` of radius `R` to the origin changes the `k`-th
moment of `μ` by at most `μ(Bᶜ) + ∫_{Bᶜ} |w|ᵏ dμ`. -/
private lemma norm_integral_pow_sub_integral_restrict_add_smul_dirac_le {k : ℕ}
    (hk : Integrable (fun w : ℂ => w ^ k) μ) :
    ‖∫ w, w ^ k ∂μ -
        ∫ w, w ^ k ∂(μ.restrict (closedBall 0 R) + (μ (closedBall 0 R)ᶜ).toNNReal •
          Measure.dirac 0)‖ ≤
      μ.real (closedBall 0 R)ᶜ + ∫ w in (closedBall 0 R)ᶜ, ‖w‖ ^ k ∂μ := by
  refine (norm_integral_sub_integral_restrict_add_smul_dirac_le
    measurableSet_closedBall hk).trans ?_
  rw [add_comm]
  refine add_le_add ?_ ?_
  · exact mul_le_of_le_one_right measureReal_nonneg (by rcases k with _ | k <;> simp)
  · simpa only [norm_pow] using
      norm_integral_le_integral_norm (μ := μ.restrict (closedBall 0 R)ᶜ) fun w : ℂ => w ^ k

end Tail

/-- If two families of sequences converge to the same limit, the sums of `1`-Lipschitz functions
over the roots of their Newton polynomials of degree `m`, counted with multiplicity, become
close. -/
private lemma tendsto_sum_map_roots_newtonPolynomial_sub {ι : Type*} {L : Filter ι} {m : ℕ}
    {M M' : ι → ℕ → ℂ} {M₀ : ℕ → ℂ} (hM : Tendsto M L (𝓝 M₀)) (hM' : Tendsto M' L (𝓝 M₀))
    {f : ι → ℂ → ℝ} (hf : ∀ i, LipschitzWith 1 (f i)) :
    Tendsto (fun i => ((newtonPolynomial (M i) m).roots.map (f i)).sum -
      ((newtonPolynomial (M' i) m).roots.map (f i)).sum) L (𝓝 0) := by
  have hcoeff : ∀ j ≤ m, ContinuousAt (fun M : ℕ → ℂ => (newtonPolynomial M m).coeff j) M₀ :=
    fun j _ => by
      simp_rw [newtonPolynomial_eq_monicOfCoeff]
      exact ((Polynomial.continuous_coeff_monicOfCoeff j).comp
        (continuous_newtonPolynomial_lowerCoeff m)).continuousAt
  have hdeg : ∀ᶠ M in 𝓝 M₀, (newtonPolynomial M m).degree = m := .of_forall fun M => by
    rw [degree_eq_natDegree (monic_newtonPolynomial M m).ne_zero, natDegree_newtonPolynomial]
  rw [Metric.tendsto_nhds]
  intro η hη
  have hθ : 0 < η / (2 * (m + 1)) := by positivity
  filter_upwards [hM.eventually (eventually_rel_roots_norm_sub_lt hcoeff hdeg hθ),
    hM'.eventually (eventually_rel_roots_norm_sub_lt hcoeff hdeg hθ)] with i h h'
  -- Roots matched within `θ` give sums of a `1`-Lipschitz function within `m θ`.
  have h₁ := (h.mono fun _ _ _ _ h => (dist_eq_norm _ _).trans_le h.le).norm_sum_map_sub_sum_map_le
    (hf i)
  have h₂ := (h'.mono fun _ _ _ _ h => (dist_eq_norm _ _).trans_le h.le).norm_sum_map_sub_sum_map_le
    (hf i)
  simp only [NNReal.coe_one, one_mul, Real.norm_eq_abs] at h₁ h₂
  rw [card_roots_newtonPolynomial] at h₁ h₂
  rw [Real.dist_eq, sub_zero]
  calc _ ≤ |((newtonPolynomial M₀ m).roots.map (f i)).sum -
          ((newtonPolynomial (M i) m).roots.map (f i)).sum| +
        |((newtonPolynomial M₀ m).roots.map (f i)).sum -
          ((newtonPolynomial (M' i) m).roots.map (f i)).sum| := by
        rw [abs_sub_comm (((newtonPolynomial M₀ m).roots.map (f i)).sum)]
        exact abs_sub_le _ _ _
    _ ≤ m * (η / (2 * (m + 1))) + m * (η / (2 * (m + 1))) := add_le_add h₁ h₂
    _ < η := by
      rw [← two_mul, ← mul_assoc, mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

/-- Along a filter, let the moments of order `k ≤ m` of `μ i` be integrable with tails outside the
closed disc `B` of radius `R` tending to zero. If the moments of `μ i - ν i` with the mass of `μ i`
outside `B` moved to the origin converge to `M₀`, then so do the sequences that take the moments of
`μ i - ν i` itself in the orders `k ≤ m`. -/
private lemma tendsto_ite_moments_of_tendsto_setIntegral_compl {ι : Type*} {L : Filter ι}
    {m : ℕ} {R : ℝ} {μ ν : ι → Measure ℂ}
    (hint : ∀ i, ∀ k ≤ m, Integrable (fun w : ℂ => w ^ k) (μ i))
    (htail : ∀ k ≤ m, Tendsto (fun i => ∫ w in (closedBall 0 R)ᶜ, ‖w‖ ^ k ∂μ i) L (𝓝 0))
    {M₀ : ℕ → ℂ} (hM : Tendsto (fun i k => ∫ w, w ^ k ∂((μ i).restrict (closedBall 0 R) +
      ((μ i) (closedBall 0 R)ᶜ).toNNReal • Measure.dirac 0) - ∫ w, w ^ k ∂ν i) L (𝓝 M₀)) :
    Tendsto (fun i k => if k ≤ m then ∫ w, w ^ k ∂μ i - ∫ w, w ^ k ∂ν i else
      ∫ w, w ^ k ∂((μ i).restrict (closedBall 0 R) + ((μ i) (closedBall 0 R)ᶜ).toNNReal •
        Measure.dirac 0) - ∫ w, w ^ k ∂ν i) L (𝓝 M₀) := tendsto_pi_nhds.2 fun k => by
  have hk' := tendsto_pi_nhds.1 hM k
  by_cases hk : k ≤ m
  · have ht : Tendsto (fun i => (μ i).real (closedBall 0 R)ᶜ) L (𝓝 0) := by
      simpa using htail 0 (Nat.zero_le m)
    have hdiff := squeeze_zero_norm
      (fun i => norm_integral_pow_sub_integral_restrict_add_smul_dirac_le (hint i k hk))
      (by simpa using ht.add (htail k hk))
    simpa [hk] using hk'.add hdiff
  · simpa [hk] using hk'

/-- Along a filter, let the mass of `μ i` outside the closed disc `B` of radius `R` tend to zero,
and let `M' i` and `Mt i` converge to the same limit. If the variances of the Newton polynomials of
the `Mt i` against `μ i` over `B` tend to zero, so do the variances of those of the `M' i` against
`μ i` with its mass outside `B` moved to the origin. -/
private lemma tendsto_integral_norm_eval_sq_restrict_add_smul_dirac {ι : Type*} {L : Filter ι}
    {m : ℕ} {R R₀ C : ℝ} (hR₀ : 0 ≤ R₀) (hBR₀ : closedBall (0 : ℂ) R ⊆ closedBall 0 R₀)
    {μ : ι → Measure ℂ} [∀ i, IsFiniteMeasure (μ i)] {M' Mt : ι → ℕ → ℂ} {M₀ : ℕ → ℂ}
    (hM' : Tendsto M' L (𝓝 M₀)) (hMt : Tendsto Mt L (𝓝 M₀))
    (ht : Tendsto (fun i => (μ i).real (closedBall 0 R)ᶜ) L (𝓝 0))
    (hμ : ∀ᶠ i in L, (μ i).real univ ≤ C)
    (hvar : Tendsto (fun i => ∫ w in closedBall 0 R,
      ‖(newtonPolynomial (Mt i) m).eval w‖ ^ 2 ∂μ i) L (𝓝 0)) :
    Tendsto (fun i => ∫ w, ‖(newtonPolynomial (M' i) m).eval w‖ ^ 2
      ∂((μ i).restrict (closedBall 0 R) + ((μ i) (closedBall 0 R)ᶜ).toNNReal •
        Measure.dirac 0)) L (𝓝 0) := by
  have hcont (N : ℕ → ℂ) : Continuous fun w => ‖(newtonPolynomial N m).eval w‖ ^ 2 :=
    (newtonPolynomial N m).continuous.norm.pow 2
  have hint (N : ℕ → ℂ) (i : ι) :
      IntegrableOn (fun w => ‖(newtonPolynomial N m).eval w‖ ^ 2) (closedBall 0 R) (μ i) :=
    (hcont N).continuousOn.integrableOn_compact (isCompact_closedBall 0 R)
  have hu' := tendstoUniformlyOn_norm_eval_newtonPolynomial_sq hM' m R₀
  -- The point term vanishes in the limit.
  have h0 : Tendsto (fun i => (μ i).real (closedBall 0 R)ᶜ •
      ‖(newtonPolynomial (M' i) m).eval 0‖ ^ 2) L (𝓝 0) := by
    simpa using ht.smul (hu'.tendsto_at (mem_closedBall_self hR₀))
  -- On the disc, the two variance integrands are uniformly close.
  have hd : Tendsto (fun i => ∫ w in closedBall 0 R, ‖(newtonPolynomial (M' i) m).eval w‖ ^ 2 ∂μ i
      - ∫ w in closedBall 0 R, ‖(newtonPolynomial (Mt i) m).eval w‖ ^ 2 ∂μ i) L (𝓝 0) := by
    have hu := Metric.tendstoUniformlyOn_iff.1
      (hu'.sub (tendstoUniformlyOn_norm_eval_newtonPolynomial_sq hMt m R₀))
    rw [Metric.tendsto_nhds]
    intro η hη
    have hη' : 0 < η / (|C| + 1) := by positivity
    filter_upwards [hu _ hη', hμ] with i hi hμi
    rw [dist_zero_right, ← integral_sub (hint _ i) (hint _ i)]
    calc _ ≤ η / (|C| + 1) * (μ i).real (closedBall 0 R) :=
          norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) fun w hw => by
            have h := hi w (hBR₀ hw)
            simp only [sub_self, Pi.sub_apply, dist_zero_left] at h
            exact h.le
      _ ≤ η / (|C| + 1) * |C| := mul_le_mul_of_nonneg_left
          ((measureReal_mono (subset_univ _)).trans (hμi.trans (le_abs_self C))) hη'.le
      _ < η := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [abs_nonneg C]
  have h := (hd.add hvar).add h0
  rw [add_zero, add_zero] at h
  refine h.congr fun i => ?_
  rw [integral_restrict_add_smul_dirac (hint _ i)]
  ring

/-- The compactness core of the moment lemma with small tails, along an ultrafilter: the mass of
`μ i` outside the closed disc `B` of radius `R` is moved to the origin, which changes the moments
of order at most `m`, the Newton polynomials and the integrals of bounded test functions only by
amounts tending to zero, and the core `TauCeti.tendsto_integral_sub_sum_roots` applies to the
resulting measures, carried by a disc. -/
private theorem tendsto_integral_sub_sum_roots_of_tendsto_setIntegral_compl {ι : Type*}
    {U : Ultrafilter ι} {m : ℕ} {R : ℝ} {μ ν : ι → Measure ℂ} [∀ i, IsFiniteMeasure (μ i)]
    [∀ i, IsFiniteMeasure (ν i)] (hint : ∀ i, ∀ k ≤ m, Integrable (fun w : ℂ => w ^ k) (μ i))
    (htail : ∀ k ≤ m, Tendsto (fun i => ∫ w in (closedBall 0 R)ᶜ, ‖w‖ ^ k ∂μ i) U (𝓝 0))
    (hνR : ∀ i, ν i (closedBall 0 R)ᶜ = 0) (hmass : ∀ i, (μ i).real univ - (ν i).real univ = m)
    (hν : Tendsto (fun i => (ν i).real univ) U (𝓝 0))
    (hvar : Tendsto (fun i => ∫ w in closedBall 0 R, ‖(newtonPolynomial
      (fun k => ∫ w, w ^ k ∂μ i - ∫ w, w ^ k ∂ν i) m).eval w‖ ^ 2 ∂μ i) U (𝓝 0))
    {f : ι → ℂ → ℝ} {g : ℂ → ℝ} (hfL : ∀ i, LipschitzWith 1 (f i)) (hfb : ∀ i w, |f i w| ≤ 1)
    (hg : Continuous g) (hfg : ∀ B, TendstoUniformlyOn f g U (closedBall 0 B)) :
    Tendsto (fun i => ∫ w, f i w ∂μ i - ∫ w, f i w ∂ν i - ((newtonPolynomial
      (fun k => ∫ w, w ^ k ∂μ i - ∫ w, w ^ k ∂ν i) m).roots.map (f i)).sum) U (𝓝 0) := by
  have hR₀ : (0 : ℝ) ≤ max R 0 := le_max_right R 0
  have hBR₀ : closedBall (0 : ℂ) R ⊆ closedBall 0 (max R 0) :=
    closedBall_subset_closedBall (le_max_left R 0)
  -- The measures `μ' i` carry the mass of `μ i` outside the disc at the origin.
  set μ' : ι → Measure ℂ := fun i => (μ i).restrict (closedBall 0 R) +
    ((μ i) (closedBall 0 R)ᶜ).toNNReal • Measure.dirac 0 with hμ'
  have : ∀ i, IsFiniteMeasure (μ' i) := fun i => by rw [hμ']; infer_instance
  have hμ'R (i : ι) : μ' i (closedBall 0 (max R 0))ᶜ = 0 :=
    restrict_add_smul_dirac_apply_compl_eq_zero _ measurableSet_closedBall hBR₀
      (mem_closedBall_self hR₀)
  have hνR₀ (i : ι) : ν i (closedBall 0 (max R 0))ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.2 hBR₀) (hνR i)
  have hmass' (i : ι) : (μ' i).real univ - (ν i).real univ = m := by
    rw [hμ', measureReal_univ_restrict_add_smul_dirac measurableSet_closedBall, hmass]
  have hν₁ : ∀ᶠ i in U, (ν i).real univ ≤ 1 := hν.eventually (eventually_le_nhds one_pos)
  have ht : Tendsto (fun i => (μ i).real (closedBall 0 R)ᶜ) U (𝓝 0) := by
    simpa using htail 0 (Nat.zero_le m)
  -- The moments of the `μ' i` converge, and those of the `μ i` of order at most `m` have the
  -- same limits.
  obtain ⟨M₀, hM'₀⟩ := exists_tendsto_moments hR₀ hμ'R hνR₀ (U := U) (C := m + 1) <|
    hν₁.mono fun i hi => ⟨by linarith [hmass' i], by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]⟩
  set Mt : ι → ℕ → ℂ := fun i k => if k ≤ m then ∫ w, w ^ k ∂μ i - ∫ w, w ^ k ∂ν i
    else ∫ w, w ^ k ∂μ' i - ∫ w, w ^ k ∂ν i with hMt
  have hMt₀ : Tendsto Mt U (𝓝 M₀) :=
    tendsto_ite_moments_of_tendsto_setIntegral_compl hint htail hM'₀
  have hPM (i : ι) : newtonPolynomial (fun k => ∫ w, w ^ k ∂μ i - ∫ w, w ^ k ∂ν i) m =
      newtonPolynomial (Mt i) m :=
    newtonPolynomial_congr fun k _ hk => by simp [hMt, hk]
  -- The Newton variances of the `μ' i` tend to zero.
  have hvar' := tendsto_integral_norm_eval_sq_restrict_add_smul_dirac hR₀ hBR₀ hM'₀ hMt₀ ht
    (hν₁.mono fun i hi => (by linarith [hmass i] : (μ i).real univ ≤ m + 1))
    (hvar.congr fun i => by rw [hPM i])
  -- Compare the three terms with those for the `μ' i`.
  have hmain := tendsto_integral_sub_sum_roots hR₀ hμ'R hνR₀ hmass' hν hvar'
    (fun i => (hfL i).continuous) hg hfg
  have hfμ : Tendsto (fun i => ∫ w, f i w ∂μ i - ∫ w, f i w ∂μ' i) U (𝓝 0) := by
    refine squeeze_zero_norm (a := fun i => 2 * 1 * (μ i).real (closedBall 0 R)ᶜ)
      (fun i => ?_) (by simpa using ht.const_mul 2)
    exact norm_integral_sub_integral_restrict_add_smul_dirac_le_of_norm_le measurableSet_closedBall
      ((integrable_const (1 : ℝ)).mono' (hfL i).continuous.aestronglyMeasurable
        (.of_forall fun w => hfb i w)) fun w => (Real.norm_eq_abs _).trans_le (hfb i w)
  have h := (hmain.add hfμ).add
    (tendsto_sum_map_roots_newtonPolynomial_sub (m := m) hM'₀ hMt₀ hfL)
  rw [add_zero, add_zero] at h
  refine h.congr fun i => ?_
  rw [hPM i]
  ring

/-- **The compact moment lemma with small tails.** For every accuracy `ε > 0` there is a tolerance
`δ > 0`, depending only on `m`, `R` and `ε`, with the following property. Let `σ = μ - ν` be a
signed measure on `ℂ`, given by finite measures `μ` and `ν`, with `ν` carried by the closed disc
`B` of radius `R` and `μ` having integrable moments `∫ wᵏ dμ` of order `k ≤ m`, small tails
`∫_{Bᶜ} |w|ᵏ dμ ≤ δ` for `k ≤ m`, total mass `μ(ℂ) - ν(ℂ) = m`, negative mass `ν(ℂ) ≤ δ`, and
Newton variance over the disc `∫_B |P(w)|² dμ(w) ≤ δ`, where `P` is the Newton polynomial of
degree `m` of the moments `∫ wᵏ dσ`. Then for every `1`-Lipschitz `f : ℂ → ℝ` bounded by `1`, the
integral of `f` against `σ` is within `ε` of the sum of `f` over the roots of `P`, counted with
multiplicity. For measures carried by `B` this is
`TauCeti.exists_forall_abs_integral_sub_sum_roots_le`. -/
theorem exists_forall_abs_integral_sub_sum_roots_le_of_setIntegral_compl_le (m : ℕ) (R : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (μ ν : Measure ℂ) [IsFiniteMeasure μ] [IsFiniteMeasure ν],
      (∀ k ≤ m, Integrable (fun w : ℂ => w ^ k) μ) →
      (∀ k ≤ m, ∫ w in (closedBall 0 R)ᶜ, ‖w‖ ^ k ∂μ ≤ δ) → ν (closedBall 0 R)ᶜ = 0 →
      μ.real univ - ν.real univ = m → ν.real univ ≤ δ →
      ∫ w in closedBall 0 R,
        ‖(newtonPolynomial (fun k => ∫ w, w ^ k ∂μ - ∫ w, w ^ k ∂ν) m).eval w‖ ^ 2 ∂μ ≤ δ →
      ∀ f : ℂ → ℝ, LipschitzWith 1 f → (∀ w, |f w| ≤ 1) →
        |∫ w, f w ∂μ - ∫ w, f w ∂ν -
          ((newtonPolynomial (fun k => ∫ w, w ^ k ∂μ - ∫ w, w ^ k ∂ν) m).roots.map f).sum| ≤
          ε := by
  by_contra! h
  choose μ ν hμ hν hint htail hνR hmass hνδ hvar f hfL hfb hfε using
    fun n : ℕ => h (1 / (n + 1)) Nat.one_div_pos_of_nat
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hδ : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) U (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Ultrafilter.of_le atTop)
  -- The test functions have a pointwise limit along `U`, which is `1`-Lipschitz.
  have hlim (w : ℂ) : ∃ c, Tendsto (fun n => f n w) U (𝓝 c) := by
    obtain ⟨c, -, hc⟩ := (isCompact_Icc (a := -1) (b := 1)).exists_tendsto_of_eventually_mem
      (U := U) (Eventually.of_forall fun n => abs_le.1 (hfb n w))
    exact ⟨c, hc⟩
  choose g hg using hlim
  have hgL : LipschitzWith 1 g := LipschitzWith.of_dist_le_mul fun x y =>
    le_of_tendsto ((hg x).dist (hg y)) (Eventually.of_forall fun n => (hfL n).dist_le_mul x y)
  have h0 := tendsto_integral_sub_sum_roots_of_tendsto_setIntegral_compl hint
    (fun k hk => squeeze_zero (fun n => setIntegral_nonneg measurableSet_closedBall.compl
      fun _ _ => by positivity) (fun n => htail n k hk) hδ) hνR hmass
    (squeeze_zero (fun n => measureReal_nonneg) hνδ hδ)
    (squeeze_zero (fun n => setIntegral_nonneg measurableSet_closedBall fun _ _ => by positivity)
      hvar hδ) hfL hfb hgL.continuous
    (fun B => ((LipschitzWith.uniformEquicontinuous f 1 hfL).equicontinuous.equicontinuousOn
      _).tendstoUniformlyOn_of_tendsto (isCompact_closedBall 0 B) fun w _ => hg w)
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.1 h0 ε hε).exists
  rw [Real.dist_eq, sub_zero] at hn
  exact (hfε n).not_gt hn

/-- **The compact moment lemma.** For every accuracy `ε > 0` there is a tolerance `δ > 0`,
depending only on `m`, `R` and `ε`, with the following property. Let `σ = μ - ν` be a signed
measure on `ℂ`, given by finite measures `μ`, `ν` carried by the closed disc of radius `R`,
with total mass `μ(ℂ) - ν(ℂ) = m`, negative mass `ν(ℂ) ≤ δ`, and Newton variance
`∫ |P(w)|² dμ(w) ≤ δ`, where `P` is the Newton polynomial of degree `m` of the moments
`∫ wᵏ dσ`. Then for every `1`-Lipschitz `f : ℂ → ℝ` bounded by `1`, the integral of `f`
against `σ` is within `ε` of the sum of `f` over the roots of `P`, counted with multiplicity.
That is, `σ` is within `ε` of the counting measure of these roots in the bounded-Lipschitz
distance. It is the case of
`TauCeti.exists_forall_abs_integral_sub_sum_roots_le_of_setIntegral_compl_le` for measures
carried by the disc, where the tails vanish. -/
theorem exists_forall_abs_integral_sub_sum_roots_le (m : ℕ) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (μ ν : Measure ℂ) [IsFiniteMeasure μ] [IsFiniteMeasure ν],
      μ (closedBall 0 R)ᶜ = 0 → ν (closedBall 0 R)ᶜ = 0 →
      μ.real univ - ν.real univ = m → ν.real univ ≤ δ →
      ∫ w, ‖(newtonPolynomial (fun k => ∫ w, w ^ k ∂μ - ∫ w, w ^ k ∂ν) m).eval w‖ ^ 2 ∂μ ≤ δ →
      ∀ f : ℂ → ℝ, LipschitzWith 1 f → (∀ w, |f w| ≤ 1) →
        |∫ w, f w ∂μ - ∫ w, f w ∂ν -
          ((newtonPolynomial (fun k => ∫ w, w ^ k ∂μ - ∫ w, w ^ k ∂ν) m).roots.map f).sum| ≤
          ε := by
  obtain ⟨δ, hδ, h⟩ := exists_forall_abs_integral_sub_sum_roots_le_of_setIntegral_compl_le m R hε
  refine ⟨δ, hδ, fun μ ν _ _ hμR hνR hmass hνδ hvar => ?_⟩
  -- The tails vanish and the variance over the disc is the full variance.
  have hμ : μ.restrict (closedBall 0 R) = μ := Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 hμR)
  refine h μ ν (fun k _ => ?_) (fun k _ => ?_) hνR hmass hνδ (by rwa [hμ])
  · rw [← hμ]
    exact (continuous_pow k).continuousOn.integrableOn_compact (isCompact_closedBall 0 R)
  · rw [setIntegral_measure_zero _ hμR]
    exact hδ.le

/-! ### Bounds from the total variation -/

/-- **Newton coefficients of a signed measure on a disc.** Let `σ = μ - ν` be given by finite
measures carried by the closed disc of radius `R ≥ 0`, with total variation at most
`V = μ(ℂ) + ν(ℂ)`. The `j`-th Newton coefficient of the moments `∫ wᵏ dσ` is bounded by
`((V + 1) R)ʲ`. -/
theorem norm_newtonCoeff_integral_pow_sub_le {μ ν : Measure ℂ} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {R : ℝ} (hR : 0 ≤ R) (hμR : μ (closedBall 0 R)ᶜ = 0)
    (hνR : ν (closedBall 0 R)ᶜ = 0) (j : ℕ) :
    ‖newtonCoeff (fun k => ∫ w, w ^ k ∂μ - ∫ w, w ^ k ∂ν) j‖ ≤
      ((μ.real univ + ν.real univ + 1) * R) ^ j :=
  norm_newtonCoeff_le (by positivity) hR fun k _ _ => norm_integral_pow_sub_le hμR hνR k

/-- **Roots of the Newton polynomial of a signed measure on a disc.** Let `σ = μ - ν` be given by
finite measures carried by the closed disc of radius `R ≥ 0`, with total variation at most
`V = μ(ℂ) + ν(ℂ)`. Every root of the Newton polynomial of degree `m` of the moments `∫ wᵏ dσ` lies
in the closed disc of radius `2 (V + 1) R`. -/
theorem norm_le_of_mem_roots_newtonPolynomial_integral_pow_sub {μ ν : Measure ℂ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {R : ℝ} (hR : 0 ≤ R) (hμR : μ (closedBall 0 R)ᶜ = 0)
    (hνR : ν (closedBall 0 R)ᶜ = 0) {m : ℕ} {z : ℂ}
    (hz : z ∈ (newtonPolynomial (fun k => ∫ w, w ^ k ∂μ - ∫ w, w ^ k ∂ν) m).roots) :
    ‖z‖ ≤ 2 * ((μ.real univ + ν.real univ + 1) * R) :=
  norm_le_of_mem_roots_newtonPolynomial (by positivity) hR
    (fun k _ _ => norm_integral_pow_sub_le hμR hνR k) hz

/-- **Newton variance against a nearby moment sequence.** Let `μ` be a finite measure carried by
the closed disc of radius `R`, and let `M`, `M'` be sequences with `‖M' k‖ ≤ V Rᵏ` and
`‖M k - M' k‖ ≤ δ Rᵏ` for `1 ≤ k ≤ m`, where `V ≥ 0` and `0 ≤ δ ≤ 1`. Then the mean square
`∫ |P(w)|² dμ` of the Newton polynomial `P` of degree `m` of `M` is at most twice that of the
Newton polynomial of `M'`, plus `2 μ(ℂ) ((m + 1) δ ((2V + 3) R)ᵐ)²`. -/
theorem integral_norm_eval_newtonPolynomial_sq_le {μ : Measure ℂ} [IsFiniteMeasure μ]
    {R V δ : ℝ} (hV : 0 ≤ V) (hδ₀ : 0 ≤ δ) (hδ : δ ≤ 1)
    (hμR : μ (closedBall 0 R)ᶜ = 0) {M M' : ℕ → ℂ} {m : ℕ}
    (hM' : ∀ k ≠ 0, k ≤ m → ‖M' k‖ ≤ V * R ^ k) (hM : ∀ k ≠ 0, k ≤ m → ‖M k - M' k‖ ≤ δ * R ^ k) :
    ∫ w, ‖(newtonPolynomial M m).eval w‖ ^ 2 ∂μ ≤
      2 * ∫ w, ‖(newtonPolynomial M' m).eval w‖ ^ 2 ∂μ +
        2 * μ.real univ * ((m + 1) * δ * ((2 * V + 3) * R) ^ m) ^ 2 := by
  set E := (m + 1) * δ * ((2 * V + 3) * R) ^ m
  have hae : ∀ᵐ w ∂μ, w ∈ closedBall (0 : ℂ) R := mem_ae_iff.2 (by rwa [compl_def] at hμR)
  have hint : Integrable (fun w => ‖(newtonPolynomial M' m).eval w‖ ^ 2) μ :=
    integrable_of_continuousOn_of_measure_compl_closedBall_eq_zero hμR
      ((newtonPolynomial M' m).continuous.norm.pow 2).continuousOn
  -- On the disc, `|P|² ≤ 2 |P'|² + 2 |P - P'|²` and `|P - P'| ≤ E`.
  have hpt : ∀ᵐ w ∂μ, ‖(newtonPolynomial M m).eval w‖ ^ 2 ≤
      2 * ‖(newtonPolynomial M' m).eval w‖ ^ 2 + 2 * E ^ 2 := hae.mono fun w hw => by
    have hE : ‖(newtonPolynomial M m).eval w - (newtonPolynomial M' m).eval w‖ ≤ E :=
      norm_eval_newtonPolynomial_sub_eval_newtonPolynomial_le hV hδ₀ hδ hM' hM
        (mem_closedBall_zero_iff.1 hw)
    have h₁ := pow_le_pow_left₀ (norm_nonneg _)
      (norm_le_insert' ((newtonPolynomial M m).eval w) ((newtonPolynomial M' m).eval w)) 2
    have h₂ := pow_le_pow_left₀ (norm_nonneg _) hE 2
    nlinarith [sq_nonneg (‖(newtonPolynomial M' m).eval w‖ -
      ‖(newtonPolynomial M m).eval w - (newtonPolynomial M' m).eval w‖)]
  calc ∫ w, ‖(newtonPolynomial M m).eval w‖ ^ 2 ∂μ ≤
        ∫ w, (2 * ‖(newtonPolynomial M' m).eval w‖ ^ 2 + 2 * E ^ 2) ∂μ :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ => by positivity)
          ((hint.const_mul 2).add (integrable_const _)) hpt
    _ = 2 * ∫ w, ‖(newtonPolynomial M' m).eval w‖ ^ 2 ∂μ + 2 * μ.real univ * E ^ 2 := by
      rw [integral_add (hint.const_mul 2) (integrable_const _), integral_const_mul,
        integral_const, smul_eq_mul]
      ring

end TauCeti
