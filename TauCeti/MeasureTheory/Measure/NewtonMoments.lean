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
import TauCeti.Analysis.Polynomial.ContinuityOfRoots.Holder
import TauCeti.Analysis.Polynomial.Monic.OfCoeff
import TauCeti.Analysis.Polynomial.PrescribedPowerSums
import TauCeti.MeasureTheory.Integral.Bochner.Basic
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

Independently of any smallness, the moments satisfy `|M_k| ≤ V Rᵏ` with `V = μ(ℂ) + ν(ℂ)`, so the
`j`-th Newton coefficient `b_j` of the moments is at most `((V + 1) R)ʲ` and every root of `P_σ`
lies in the disc of radius `2 (V + 1) R` (`TauCeti.norm_newtonCoeff_integral_pow_sub_le`,
`TauCeti.norm_le_of_mem_roots_newtonPolynomial_integral_pow_sub`). These bounds hold for every
signed measure of bounded variation on the disc, before `P_σ` is known to describe its mass.

The compact moment lemma extends to positive measures `μ` of mass `m` that are not carried by the
disc but have small tails: if `‖w‖ᵐ` is integrable, the tails `∫_{‖w‖ > R} ‖w‖ᵏ dμ`, `k ≤ m`,
and the Newton variance on the disc are small, then `μ` is close to the counting measure of the
roots of its Newton polynomial
(`TauCeti.exists_forall_abs_integral_sub_sum_roots_le_of_setIntegral_compl_le`). The proof moves
the mass outside the disc to the origin. This changes the moments by at most the tails, the
coefficients of the Newton polynomial by a proportional amount
(`TauCeti.norm_coeff_newtonPolynomial_sub_le`), and its roots by a Hölder-small amount
(Ostrowski's theorem `Polynomial.Monic.rel_roots_norm_sub_le`), and the compact moment lemma
applies to the truncated measure. Densities of plane vortices dilated towards their zeros are of
this kind.

## Main results

* `TauCeti.exists_forall_abs_integral_sub_sum_roots_le`: the compact moment lemma, in the
  bounded-Lipschitz distance.
* `TauCeti.exists_forall_norm_integral_sub_sum_roots_le`: the same against a fixed continuous
  test function.
* `TauCeti.exists_forall_abs_integral_sub_sum_roots_le_of_setIntegral_compl_le`: the moment
  lemma for positive measures with small tails outside the disc.
* `TauCeti.norm_integral_pow_sub_le`: the moments of `σ` are bounded by `(μ(ℂ) + ν(ℂ)) Rᵏ`.
* `TauCeti.norm_newtonCoeff_integral_pow_sub_le`,
  `TauCeti.norm_le_of_mem_roots_newtonPolynomial_integral_pow_sub`: the coefficients of `P_σ` and
  its roots are bounded in terms of `R` and the bound `μ(ℂ) + ν(ℂ)` on the total variation of `σ`
  alone.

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
private lemma norm_pow_le_of_mem_closedBall {R : ℝ} {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) R)
    (k : ℕ) : ‖w ^ k‖ ≤ R ^ k := by
  rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 hw) k

/-- The moments of `σ = μ - ν`, for finite measures carried by the closed disc of radius `R`,
satisfy `|∫ wᵏ dσ| ≤ (μ(ℂ) + ν(ℂ)) Rᵏ`. -/
theorem norm_integral_pow_sub_le {μ ν : Measure ℂ} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {R : ℝ} (hμR : μ (closedBall 0 R)ᶜ = 0) (hνR : ν (closedBall 0 R)ᶜ = 0)
    (k : ℕ) : ‖∫ w, w ^ k ∂μ - ∫ w, w ^ k ∂ν‖ ≤ (μ.real univ + ν.real univ) * R ^ k := by
  have hbound {ρ : Measure ℂ} [IsFiniteMeasure ρ] (hρ : ρ (closedBall 0 R)ᶜ = 0) :
      ‖∫ w, w ^ k ∂ρ‖ ≤ R ^ k * ρ.real univ :=
    norm_integral_le_of_norm_le_const <| Filter.mem_of_superset (mem_ae_iff.2 hρ) fun _ hw =>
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
    refine MeasureTheory.measure_compl_roots_eq_zero_of_integral_norm_eval_sq_eq_zero hP₀ ?_ hρ₀var
    rw [← Measure.restrict_eq_self_of_ae_mem (s := closedBall 0 B) (mem_ae_iff.2 hρ₀B)]
    exact hP₀cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 B)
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

/-- The sequential form of the compactness core used by both public statements: for data whose
negative masses and Newton variances are at most `1 / (n + 1)`, some index satisfies any required
accuracy, against test functions converging uniformly on discs along an ultrafilter. -/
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

/-- **The compact moment lemma.** For every accuracy `ε > 0` there is a tolerance `δ > 0`,
depending only on `m`, `R` and `ε`, with the following property. Let `σ = μ - ν` be a signed
measure on `ℂ`, given by finite measures `μ`, `ν` carried by the closed disc of radius `R`,
with total mass `μ(ℂ) - ν(ℂ) = m`, negative mass `ν(ℂ) ≤ δ`, and Newton variance
`∫ |P(w)|² dμ(w) ≤ δ`, where `P` is the Newton polynomial of degree `m` of the moments
`∫ wᵏ dσ`. Then for every `1`-Lipschitz `f : ℂ → ℝ` bounded by `1`, the integral of `f`
against `σ` is within `ε` of the sum of `f` over the roots of `P`, counted with multiplicity.
That is, `σ` is within `ε` of the counting measure of these roots in the bounded-Lipschitz
distance. -/
theorem exists_forall_abs_integral_sub_sum_roots_le (m : ℕ) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (μ ν : Measure ℂ) [IsFiniteMeasure μ] [IsFiniteMeasure ν],
      μ (closedBall 0 R)ᶜ = 0 → ν (closedBall 0 R)ᶜ = 0 →
      μ.real univ - ν.real univ = m → ν.real univ ≤ δ →
      ∫ w, ‖(newtonPolynomial (fun k => ∫ w, w ^ k ∂μ - ∫ w, w ^ k ∂ν) m).eval w‖ ^ 2 ∂μ ≤ δ →
      ∀ f : ℂ → ℝ, LipschitzWith 1 f → (∀ w, |f w| ≤ 1) →
        |∫ w, f w ∂μ - ∫ w, f w ∂ν -
          ((newtonPolynomial (fun k => ∫ w, w ^ k ∂μ - ∫ w, w ^ k ∂ν) m).roots.map f).sum| ≤
          ε := by
  by_contra! h
  choose μ ν hμ hν hμR hνR hmass hνδ hvar f hfL hfb hfε using
    fun n : ℕ => h (1 / (n + 1)) Nat.one_div_pos_of_nat
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  -- The test functions have a pointwise limit along `U`, which is `1`-Lipschitz.
  have hlim (w : ℂ) : ∃ c, Tendsto (fun n => f n w) U (𝓝 c) := by
    obtain ⟨c, -, hc⟩ := (isCompact_Icc (a := -1) (b := 1)).exists_tendsto_of_eventually_mem
      (U := U) (Eventually.of_forall fun n => abs_le.1 (hfb n w))
    exact ⟨c, hc⟩
  choose g hg using hlim
  have hgL : LipschitzWith 1 g := LipschitzWith.of_dist_le_mul fun x y =>
    le_of_tendsto ((hg x).dist (hg y)) (Eventually.of_forall fun n => (hfL n).dist_le_mul x y)
  obtain ⟨n, hn⟩ := exists_norm_integral_sub_sum_roots_lt hμR hνR hmass hνδ hvar
    (Ultrafilter.of_le atTop) (fun n => (hfL n).continuous) hgL.continuous
    (fun B => ((LipschitzWith.uniformEquicontinuous f 1 hfL).equicontinuous.equicontinuousOn
      _).tendstoUniformlyOn_of_tendsto (isCompact_closedBall 0 B) fun w _ => hg w) hε
  exact (hfε n).not_gt hn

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


/-! ### Measures with small tails -/

section Tail

/-- The truncation `μ|_B + μ(Bᶜ) δ₀` of a measure `μ` to the closed disc `B` of radius `R`: the
mass of `μ` outside `B` is moved to the origin. -/
private def truncate (μ : Measure ℂ) (R : ℝ) : Measure ℂ :=
  μ.restrict (closedBall 0 R) + (μ (closedBall 0 R)ᶜ).toNNReal • Measure.dirac 0

private lemma isFiniteMeasure_truncate (μ : Measure ℂ) [IsFiniteMeasure μ] (R : ℝ) :
    IsFiniteMeasure (truncate μ R) := by
  unfold truncate
  infer_instance

/-- For `R ≥ 0` the truncation is carried by the closed disc of radius `R`. -/
private lemma truncate_compl_closedBall {μ : Measure ℂ} {R : ℝ} (hR : 0 ≤ R) :
    truncate μ R (closedBall 0 R)ᶜ = 0 := by
  rw [truncate, FunLike.coe_add, Pi.add_apply,
    Measure.restrict_apply measurableSet_closedBall.compl, compl_inter_self, measure_empty,
    zero_add, FunLike.coe_smul, Pi.smul_apply,
    Measure.dirac_apply' _ measurableSet_closedBall.compl,
    indicator_of_notMem (by simpa using hR), smul_zero]

/-- The integral of a continuous function against the truncation is its integral over the disc
plus `μ(Bᶜ)` times its value at the origin. -/
private lemma integral_truncate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (μ : Measure ℂ) [IsFiniteMeasure μ] (R : ℝ) {φ : ℂ → E}
    (hφ : Continuous φ) :
    ∫ w, φ w ∂truncate μ R = ∫ w in closedBall 0 R, φ w ∂μ + μ.real (closedBall 0 R)ᶜ • φ 0 := by
  rw [truncate, integral_add_measure
    (hφ.continuousOn.integrableOn_compact (isCompact_closedBall 0 R))
    ((integrable_dirac (by simp)).smul_measure_nnreal), integral_smul_nnreal_measure,
    integral_dirac, NNReal.smul_def, ENNReal.coe_toNNReal_eq_toReal, measureReal_def]

/-- For a function integrable against `μ`, the integrals against `μ` and its truncation differ by
the integral outside the disc minus `μ(Bᶜ)` times the value at the origin. -/
private lemma integral_sub_integral_truncate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {μ : Measure ℂ} [IsFiniteMeasure μ] (R : ℝ) {φ : ℂ → E}
    (hφ : Continuous φ) (hφi : Integrable φ μ) :
    ∫ w, φ w ∂μ - ∫ w, φ w ∂truncate μ R =
      ∫ w in (closedBall 0 R)ᶜ, φ w ∂μ - μ.real (closedBall 0 R)ᶜ • φ 0 := by
  rw [integral_truncate μ R hφ, ← integral_add_compl measurableSet_closedBall hφi]
  abel

/-- The truncation has the mass of `μ`. -/
private lemma measureReal_truncate_univ (μ : Measure ℂ) [IsFiniteMeasure μ] (R : ℝ) :
    (truncate μ R).real univ = μ.real univ := by
  have h := integral_truncate μ R (φ := fun _ ↦ (1 : ℝ)) continuous_const
  simp only [integral_const, smul_eq_mul, mul_one] at h
  rw [h, measureReal_restrict_apply_univ,
    measureReal_add_measureReal_compl measurableSet_closedBall]

/-- The integrals of a `1`-Lipschitz function bounded by `1` against `μ` and its truncation differ
by at most `2 μ(Bᶜ)`. -/
private lemma abs_integral_sub_integral_truncate_le {μ : Measure ℂ} [IsFiniteMeasure μ] (R : ℝ)
    {f : ℂ → ℝ} (hf : LipschitzWith 1 f) (hfb : ∀ w, |f w| ≤ 1) :
    |∫ w, f w ∂μ - ∫ w, f w ∂truncate μ R| ≤ 2 * μ.real (closedBall 0 R)ᶜ := by
  have hfi : Integrable f μ :=
    .of_bound hf.continuous.aestronglyMeasurable 1 (Eventually.of_forall hfb)
  rw [integral_sub_integral_truncate R hf.continuous hfi, smul_eq_mul]
  have h₁ : |∫ w in (closedBall 0 R)ᶜ, f w ∂μ| ≤ μ.real (closedBall 0 R)ᶜ := by
    simpa [measureReal_restrict_apply_univ] using
      norm_integral_le_of_norm_le_const (μ := μ.restrict (closedBall 0 R)ᶜ)
        (Eventually.of_forall fun w ↦ (Real.norm_eq_abs (f w)).le.trans (hfb w))
  have h₂ : |μ.real (closedBall 0 R)ᶜ * f 0| ≤ μ.real (closedBall 0 R)ᶜ := by
    rw [abs_mul, abs_of_nonneg measureReal_nonneg]
    exact mul_le_of_le_one_right measureReal_nonneg (hfb 0)
  linarith [abs_sub (∫ w in (closedBall 0 R)ᶜ, f w ∂μ) (μ.real (closedBall 0 R)ᶜ * f 0)]

/-- On a finite measure, `‖w‖ᵐ` integrable makes every `wᵏ` with `k ≤ m` integrable, since
`‖w‖ᵏ ≤ 1 + ‖w‖ᵐ`. -/
private lemma integrable_pow_of_integrable_norm_pow {μ : Measure ℂ} [IsFiniteMeasure μ]
    {m k : ℕ} (hk : k ≤ m) (hμ : Integrable (fun w ↦ ‖w‖ ^ m) μ) :
    Integrable (fun w : ℂ ↦ w ^ k) μ := by
  refine ((integrable_const (1 : ℝ)).add hμ).mono' (continuous_pow k).aestronglyMeasurable
    (Eventually.of_forall fun w ↦ ?_)
  rw [norm_pow, Pi.add_apply]
  rcases le_total ‖w‖ 1 with h | h
  · linarith [pow_le_one₀ (norm_nonneg w) h (n := k), pow_nonneg (norm_nonneg w) m]
  · linarith [pow_le_pow_right₀ h hk]

/-- The moments `∫ wᵏ dμ`, `1 ≤ k ≤ m`, of `μ` and of its truncation differ by at most the tail
`∫_{‖w‖ > R} ‖w‖ᵏ dμ`. -/
private lemma norm_integral_pow_sub_integral_pow_truncate_le {μ : Measure ℂ} [IsFiniteMeasure μ]
    (R : ℝ) {m k : ℕ} (hk₀ : k ≠ 0) (hk : k ≤ m) (hμ : Integrable (fun w ↦ ‖w‖ ^ m) μ) :
    ‖∫ w, w ^ k ∂μ - ∫ w, w ^ k ∂truncate μ R‖ ≤ ∫ w in (closedBall 0 R)ᶜ, ‖w‖ ^ k ∂μ := by
  rw [integral_sub_integral_truncate R (continuous_pow k)
    (integrable_pow_of_integrable_norm_pow hk hμ), zero_pow hk₀, smul_zero, sub_zero]
  simpa only [norm_pow] using norm_integral_le_integral_norm (μ := μ.restrict (closedBall 0 R)ᶜ)
    fun w : ℂ ↦ w ^ k

/-- The values at a point of norm at most `ρ ≥ 1` of two polynomials of degree at most `n`, whose
coefficients differ by at most `η`, differ by at most `(n + 1) η ρⁿ`. -/
private lemma norm_eval_sub_eval_le {f g : ℂ[X]} {n : ℕ} (hf : f.natDegree ≤ n)
    (hg : g.natDegree ≤ n) {η ρ : ℝ} (hη : ∀ i, ‖g.coeff i - f.coeff i‖ ≤ η) (hρ : 1 ≤ ρ)
    {w : ℂ} (hw : ‖w‖ ≤ ρ) : ‖g.eval w - f.eval w‖ ≤ (n + 1) * η * ρ ^ n := by
  have hlt : (g - f).natDegree < n + 1 :=
    Nat.lt_succ_of_le ((natDegree_sub_le g f).trans (max_le hg hf))
  rw [← eval_sub, eval_eq_sum_range' hlt]
  refine (norm_sum_le _ _).trans
    ((Finset.sum_le_sum (g := fun _ ↦ η * ρ ^ n) fun i hi ↦ ?_).trans_eq (by simp [mul_assoc]))
  rw [norm_mul, norm_pow, coeff_sub]
  exact mul_le_mul (hη i) ((pow_le_pow_left₀ (norm_nonneg _) hw i).trans
    (pow_le_pow_right₀ hρ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))))
    (by positivity) ((norm_nonneg _).trans (hη i))

/-- If two multisets are matched one-to-one with matched points at distance at most `r`, the sums
of a `1`-Lipschitz function over them differ by at most `r` times their cardinality. -/
private lemma abs_sum_map_sub_sum_map_le_of_rel {s t : Multiset ℂ} {r : ℝ}
    (h : s.Rel (fun a z ↦ ‖a - z‖ ≤ r) t) {f : ℂ → ℝ} (hf : LipschitzWith 1 f) :
    |(s.map f).sum - (t.map f).sum| ≤ Multiset.card s * r := by
  induction h with
  | zero => simp
  | @cons a z s t haz _ ih =>
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons,
      Multiset.card_cons, Nat.cast_succ, add_mul, one_mul,
      show f a + (s.map f).sum - (f z + (t.map f).sum) =
        ((s.map f).sum - (t.map f).sum) + (f a - f z) by ring]
    refine (abs_add_le _ _).trans (add_le_add ih ?_)
    have h := hf.dist_le_mul a z
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm] at h
    exact h.trans haz

/-- The Newton variance of the truncation, for polynomials `f` and `g` of degree at most `m`
whose coefficients differ by at most `η`: on the disc `‖g‖² ≤ 2 ‖f‖² + 2 ((m + 1) η (R + 1)ᵐ)²`,
and the origin carries the mass `μ(Bᶜ)` with the value `g(0)`, the constant coefficient. -/
private lemma integral_norm_eval_sq_truncate_le {μ : Measure ℂ} [IsFiniteMeasure μ] {R : ℝ}
    (hR : 0 ≤ R) {f g : ℂ[X]} {m : ℕ} (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ m) {η : ℝ}
    (hη : ∀ i, ‖g.coeff i - f.coeff i‖ ≤ η) :
    ∫ w, ‖g.eval w‖ ^ 2 ∂truncate μ R ≤
      2 * ∫ w in closedBall 0 R, ‖f.eval w‖ ^ 2 ∂μ +
        2 * ((m + 1) * η * (R + 1) ^ m) ^ 2 * μ.real univ +
        μ.real (closedBall 0 R)ᶜ * ‖g.coeff 0‖ ^ 2 := by
  set c := (m + 1) * η * (R + 1) ^ m
  rw [integral_truncate μ R (by fun_prop : Continuous fun w ↦ ‖g.eval w‖ ^ 2), smul_eq_mul,
    ← coeff_zero_eq_eval_zero]
  have hpt (w : ℂ) (hw : w ∈ closedBall (0 : ℂ) R) :
      ‖g.eval w‖ ^ 2 ≤ 2 * ‖f.eval w‖ ^ 2 + 2 * c ^ 2 := by
    have h := norm_eval_sub_eval_le hf hg hη (by linarith : (1 : ℝ) ≤ R + 1)
      ((mem_closedBall_zero_iff.1 hw).trans (by linarith))
    have h' : ‖g.eval w‖ ≤ ‖f.eval w‖ + c := (norm_le_norm_sub_add _ _).trans (by linarith)
    nlinarith [norm_nonneg (g.eval w), norm_nonneg (f.eval w), sq_nonneg (‖f.eval w‖ - c)]
  have hint (p : ℂ[X]) : IntegrableOn (fun w ↦ ‖p.eval w‖ ^ 2) (closedBall 0 R) μ :=
    (by fun_prop : Continuous fun w ↦ ‖p.eval w‖ ^ 2).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 R)
  have hB : ∫ w in closedBall 0 R, ‖g.eval w‖ ^ 2 ∂μ ≤
      2 * ∫ w in closedBall 0 R, ‖f.eval w‖ ^ 2 ∂μ + 2 * c ^ 2 * μ.real univ := by
    calc _ ≤ ∫ w in closedBall 0 R, (2 * ‖f.eval w‖ ^ 2 + 2 * c ^ 2) ∂μ :=
          setIntegral_mono_on (hint g) (((hint f).const_mul 2).fun_add
            (integrable_const (2 * c ^ 2))) measurableSet_closedBall hpt
      _ = 2 * ∫ w in closedBall 0 R, ‖f.eval w‖ ^ 2 ∂μ +
            μ.real (closedBall 0 R) * (2 * c ^ 2) := by
          rw [integral_add ((hint f).const_mul 2) (integrable_const (2 * c ^ 2)),
            integral_const_mul,
            setIntegral_const, smul_eq_mul]
      _ ≤ _ := by
          rw [mul_comm (μ.real _)]
          gcongr <;> first | exact subset_univ _ | exact measure_ne_top μ univ
  linarith

/-- Let `μ` have mass `m`, `‖w‖ᵐ` integrable and tails `∫_{‖w‖ > R} ‖w‖ᵏ dμ` at most `δ ≤ 1` for
`1 ≤ k ≤ m`. Then the Newton polynomials `P` of the moments of `μ` and `P'` of those of its
truncation have coefficients within `δ (2A + 3)ᵐ` of each other, with `A = m (R + 1)ᵐ`, and the
lower coefficients of `P'` are bounded by `((m + 1) (R + 1))ᵐ`. -/
private lemma norm_coeff_newtonPolynomial_truncate_le {μ : Measure ℂ} [IsFiniteMeasure μ] {R : ℝ}
    (hR : 0 ≤ R) {m : ℕ} (hmass : μ.real univ = m) (hμ : Integrable (fun w ↦ ‖w‖ ^ m) μ)
    {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ : δ ≤ 1)
    (htail : ∀ k ≤ m, ∫ w in (closedBall 0 R)ᶜ, ‖w‖ ^ k ∂μ ≤ δ) :
    (∀ i, ‖(newtonPolynomial (fun k ↦ ∫ w, w ^ k ∂μ) m).coeff i -
        (newtonPolynomial (fun k ↦ ∫ w, w ^ k ∂truncate μ R) m).coeff i‖ ≤
        δ * (2 * (m * (R + 1) ^ m) + 3) ^ m) ∧
      ∀ i < m, ‖(newtonPolynomial (fun k ↦ ∫ w, w ^ k ∂truncate μ R) m).coeff i‖ ≤
        ((m + 1) * (R + 1)) ^ m := by
  have := isFiniteMeasure_truncate μ R
  have hmass' : (truncate μ R).real univ + (0 : Measure ℂ).real univ = m := by
    rw [measureReal_truncate_univ, hmass, measureReal_zero_apply, add_zero]
  -- The moments of the truncation are those of a measure of mass `m` on the disc.
  have hmom (k : ℕ) : ∫ w, w ^ k ∂truncate μ R =
      ∫ w, w ^ k ∂truncate μ R - ∫ w, w ^ k ∂(0 : Measure ℂ) := by
    rw [integral_zero_measure, sub_zero]
  refine ⟨norm_coeff_newtonPolynomial_sub_le (by positivity) hδ₀ hδ (fun k _ hk ↦ ?_)
    fun k hk₀ hk ↦ (norm_integral_pow_sub_integral_pow_truncate_le R hk₀ hk hμ).trans
      (htail k hk), fun i hi ↦ ?_⟩
  · rw [hmom]
    refine (norm_integral_pow_sub_le (truncate_compl_closedBall hR) (by simp) k).trans ?_
    rw [hmass']
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ hR (by linarith) k).trans
      (pow_le_pow_right₀ (by linarith) hk)) (Nat.cast_nonneg m)
  · obtain ⟨j, hj, rfl⟩ : ∃ j ≤ m, i = m - j := ⟨m - i, Nat.sub_le m i, by omega⟩
    rw [coeff_newtonPolynomial_sub _ hj, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
      one_mul, funext hmom]
    refine (norm_newtonCoeff_integral_pow_sub_le hR (truncate_compl_closedBall hR) (by simp)
      j).trans ?_
    rw [hmass']
    exact (pow_le_pow_left₀ (by positivity) (by gcongr; linarith) j).trans
      (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)) hj)

/-- If the coefficients of the Newton polynomials `P` and `P'` of degree `m` differ by at most
`η`, and those of `P'` below the degree are bounded by `B`, then the sums of a `1`-Lipschitz
function over their roots differ by at most `m (2m - 1) (m η (B + 2)^(m-1))^(1/m)`, the distance
of matched roots given by Ostrowski's theorem `Polynomial.Monic.rel_roots_norm_sub_le`. -/
private lemma abs_sum_roots_newtonPolynomial_sub_le {M M' : ℕ → ℂ} {m : ℕ} {η B : ℝ} (hη : η ≤ 1)
    (hcoeff : ∀ i, ‖(newtonPolynomial M m).coeff i - (newtonPolynomial M' m).coeff i‖ ≤ η)
    (hB : ∀ i < m, ‖(newtonPolynomial M' m).coeff i‖ ≤ B) {f : ℂ → ℝ} (hf : LipschitzWith 1 f) :
    |((newtonPolynomial M' m).roots.map f).sum - ((newtonPolynomial M m).roots.map f).sum| ≤
      m * ((2 * m - 1) * (m * η * (B + 1 + 1) ^ (m - 1)) ^ (m⁻¹ : ℝ)) := by
  have hrel := Monic.rel_roots_norm_sub_le (monic_newtonPolynomial M' m)
    (monic_newtonPolynomial M m) (by simp) (B := B + 1)
    (fun i hi ↦ (hB i (by simpa using hi)).trans (by linarith))
    (fun i hi ↦ (norm_le_norm_sub_add _ ((newtonPolynomial M' m).coeff i)).trans
      (by linarith [hcoeff i, hB i (by simpa using hi)])) (fun i _ ↦ hcoeff i)
  rw [natDegree_newtonPolynomial] at hrel
  simpa only [card_roots_newtonPolynomial] using abs_sum_map_sub_sum_map_le_of_rel hrel hf

/-- A tolerance `δ > 0` with `δ c ≤ 1`, `δ K ≤ δ₁`, `2 δ ≤ ε / 3` and `m r(δ) ≤ ε / 3` for the
root-matching distance `r(δ) = (2m - 1) (m δ c (B + 2)^(m-1))^(1/m)`, which tends to `0` with
`δ`. -/
private lemma exists_pos_tolerance (m : ℕ) {c K B δ₁ ε : ℝ} (hδ₁ : 0 < δ₁) (hε : 0 < ε) :
    ∃ δ, (((δ * c ≤ 1 ∧ δ * K ≤ δ₁) ∧ δ * 2 ≤ ε / 3) ∧
      m * ((2 * m - 1) * (m * (δ * c) * (B + 1 + 1) ^ (m - 1)) ^ (m⁻¹ : ℝ)) ≤ ε / 3) ∧
        0 < δ := by
  have hlin (a b : ℝ) (hb : 0 < b) : ∀ᶠ δ in 𝓝 (0 : ℝ), δ * a ≤ b :=
    ((continuous_id.mul continuous_const).tendsto' 0 0 (by simp)).eventually_le_const hb
  have hr : Tendsto (fun δ : ℝ ↦
      m * ((2 * m - 1) * (m * (δ * c) * (B + 1 + 1) ^ (m - 1)) ^ (m⁻¹ : ℝ))) (𝓝 0) (𝓝 0) := by
    rcases eq_or_ne m 0 with hm | hm
    · simp [hm]
    have hc : ContinuousAt (fun δ : ℝ ↦
        m * ((2 * m - 1) * (m * (δ * c) * (B + 1 + 1) ^ (m - 1)) ^ (m⁻¹ : ℝ))) 0 :=
      continuousAt_const.mul (continuousAt_const.mul
        ((Real.continuousAt_rpow_const _ _ (Or.inr (by positivity))).comp (by fun_prop)))
    simpa [Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.2 hm))] using hc.tendsto
  exact (((((hlin c 1 one_pos).and (hlin K δ₁ hδ₁)).and (hlin 2 _ (by positivity))).and
    (hr.eventually_le_const (by positivity))).filter_mono
      (nhdsWithin_le_nhds (s := Ioi 0))).and self_mem_nhdsWithin |>.exists

/-- **The moment lemma with small tails.** For every accuracy `ε > 0` there is a tolerance
`δ > 0`, depending only on `m`, `R ≥ 0` and `ε`, with the following property. Let `μ` be a finite
measure on `ℂ` of total mass `m`, with `‖w‖ᵐ` integrable, whose tails
`∫_{‖w‖ > R} ‖w‖ᵏ dμ(w)` for `k ≤ m` and whose Newton variance `∫_{‖w‖ ≤ R} |P(w)|² dμ(w)` on
the disc are at most `δ`, where `P` is the Newton polynomial of degree `m` of the moments
`∫ wᵏ dμ`. Then for every `1`-Lipschitz `f : ℂ → ℝ` bounded by `1`, the integral of `f` against
`μ` is within `ε` of the sum of `f` over the roots of `P`, counted with multiplicity: `μ` is
within `ε` of the counting measure of these roots in the bounded-Lipschitz distance.

This is the compact moment lemma `TauCeti.exists_forall_abs_integral_sub_sum_roots_le` for a
positive measure that need not be carried by the disc, but whose mass and moments outside the
disc are small. -/
theorem exists_forall_abs_integral_sub_sum_roots_le_of_setIntegral_compl_le (m : ℕ) {R : ℝ}
    (hR : 0 ≤ R) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (μ : Measure ℂ) [IsFiniteMeasure μ], μ.real univ = m →
      Integrable (fun w ↦ ‖w‖ ^ m) μ →
      (∀ k ≤ m, ∫ w in (closedBall 0 R)ᶜ, ‖w‖ ^ k ∂μ ≤ δ) →
      ∫ w in closedBall 0 R, ‖(newtonPolynomial (fun k ↦ ∫ w, w ^ k ∂μ) m).eval w‖ ^ 2 ∂μ ≤ δ →
      ∀ f : ℂ → ℝ, LipschitzWith 1 f → (∀ w, |f w| ≤ 1) →
        |∫ w, f w ∂μ - ((newtonPolynomial (fun k ↦ ∫ w, w ^ k ∂μ) m).roots.map f).sum| ≤ ε := by
  -- The truncation `μ'` of `μ` to the disc satisfies the hypotheses of the compact moment lemma,
  -- with tolerance `δ₁`, once `δ` is small. Its integral of `f` is within `2 δ` of that of `μ`,
  -- and the roots of its Newton polynomial are within `r δ` of those of `P`.
  obtain ⟨δ₁, hδ₁, hlemma⟩ := exists_forall_abs_integral_sub_sum_roots_le m R (ε := ε / 3)
    (by positivity)
  set c₁ : ℝ := (2 * (m * (R + 1) ^ m) + 3) ^ m
  set B : ℝ := ((m + 1) * (R + 1)) ^ m
  set c₂ : ℝ := (m + 1) * c₁ * (R + 1) ^ m
  have hc₁ : 1 ≤ c₁ := one_le_pow₀ (by linarith [(by positivity : (0 : ℝ) ≤ m * (R + 1) ^ m)])
  obtain ⟨δ, ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, hδ⟩ := exists_pos_tolerance m (c := c₁)
    (K := 2 + 2 * c₂ ^ 2 * m + B ^ 2) (B := B) hδ₁ hε
  refine ⟨δ, hδ, fun μ _ hmass hμ htail hvar f hf hfb ↦ ?_⟩
  have hδ₁' : δ ≤ 1 := (le_mul_of_one_le_right hδ.le hc₁).trans h₁
  have := isFiniteMeasure_truncate μ R
  have hcompl : μ.real (closedBall 0 R)ᶜ ≤ δ := by
    simpa only [pow_zero, setIntegral_const, smul_eq_mul, mul_one] using htail 0 (Nat.zero_le m)
  obtain ⟨hcoeff, hb'⟩ := norm_coeff_newtonPolynomial_truncate_le hR hmass hμ hδ.le hδ₁' htail
  -- The Newton variance of the truncation is at most `δ (2 + 2 c₂² m + B²) ≤ δ₁`.
  have hvar' : ∫ w, ‖(newtonPolynomial (fun k ↦ ∫ w, w ^ k ∂truncate μ R) m).eval w‖ ^ 2
      ∂truncate μ R ≤ δ₁ := by
    refine (integral_norm_eval_sq_truncate_le hR (natDegree_newtonPolynomial _ m).le
      (natDegree_newtonPolynomial _ m).le (fun i ↦ by rw [norm_sub_rev]; exact hcoeff i)).trans
      (le_trans ?_ h₂)
    have h0 : ‖(newtonPolynomial (fun k ↦ ∫ w, w ^ k ∂truncate μ R) m).coeff 0‖ ≤ B := by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · have h := (monic_newtonPolynomial (fun k ↦ ∫ w, w ^ k ∂truncate μ R) 0).coeff_natDegree
        rw [natDegree_newtonPolynomial] at h
        simp [h, B]
      · exact hb' 0 hm
    rw [hmass, show (m + 1) * (δ * c₁) * (R + 1) ^ m = δ * c₂ by ring]
    nlinarith [hvar, hcompl, mul_le_mul hcompl (pow_le_pow_left₀ (norm_nonneg _) h0 2)
      (by positivity) hδ.le, measureReal_nonneg (μ := μ) (s := (closedBall 0 R)ᶜ),
      mul_le_mul_of_nonneg_left hδ₁' (by positivity : (0 : ℝ) ≤ δ * c₂ ^ 2 * m)]
  have hmain := hlemma (truncate μ R) 0 (truncate_compl_closedBall hR) (by simp)
    (by rw [measureReal_truncate_univ, hmass, measureReal_zero_apply, sub_zero])
    (by simpa using hδ₁.le) (by simpa only [integral_zero_measure, sub_zero] using hvar') f hf hfb
  simp only [integral_zero_measure, sub_zero] at hmain
  have hroots := abs_sum_roots_newtonPolynomial_sub_le h₁ hcoeff hb' hf
  have htrunc := abs_integral_sub_integral_truncate_le R hf hfb (μ := μ)
  calc _ = |(∫ w, f w ∂μ - ∫ w, f w ∂truncate μ R) + (∫ w, f w ∂truncate μ R -
        ((newtonPolynomial (fun k ↦ ∫ w, w ^ k ∂truncate μ R) m).roots.map f).sum) +
        (((newtonPolynomial (fun k ↦ ∫ w, w ^ k ∂truncate μ R) m).roots.map f).sum -
          ((newtonPolynomial (fun k ↦ ∫ w, w ^ k ∂μ) m).roots.map f).sum)| := by ring_nf
    _ ≤ 2 * δ + ε / 3 + ε / 3 := by
        refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ hmain))
          (hroots.trans h₄))
        linarith
    _ ≤ ε := by linarith

end Tail

end TauCeti
