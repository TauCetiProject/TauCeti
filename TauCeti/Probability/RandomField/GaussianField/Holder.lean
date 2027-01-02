/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Holder
public import TauCeti.Probability.RandomField.GaussianField.Dudley
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.MeasureTheory.Integral.Lebesgue.RootGrowth
import TauCeti.Probability.RandomField.GaussianField.Basic
import TauCeti.Probability.RandomField.LogModulus
import TauCeti.Topology.MetricSpace.Holder

/-!
# Hölder continuity of Gaussian fields

Let `f : E → Ω → ℝ` be a Gaussian field on a finite-dimensional real normed space `E` (for
instance `ℝ^N`) whose canonical pseudometric `d(s, t) = (E (f s − f t)²)^{1/2}` satisfies the
Hölder modulus `d(s, t) ≤ C ‖s − t‖^α` with `α > 0` on every ball, with `C` depending on the
ball. Then `f` has a modification whose paths are `γ`-Hölder on every ball, for every `γ < α`. For
Brownian motion `d(s, t) = |s − t|^{1/2}`, which gives every exponent `γ < 1/2`; by Lévy's modulus
of continuity the exponent `1/2` itself fails, so the strict inequality `γ < α` cannot be dropped.
The field need not be centred.

## Main results

* `ProbabilityTheory.IsGaussianProcess.ae_exists_holderOnWith`: on a countable bounded set `S`,
  almost every path of `f` is `γ`-Hölder on `S`, for each `γ < α`.
* `ProbabilityTheory.IsGaussianProcess.exists_holder_modification`: **the Hölder criterion**, a
  modification with measurable coordinates whose every path is `γ`-Hölder on every closed ball
  about the origin, for every `γ < α`.

## Implementation notes

The proof replaces the Kolmogorov–Chentsov theorem of the textbook route by Dudley's modulus
bound. A Hölder modulus makes the entropy integral small,
`∫_0^δ H(ε)^{1/2} dε ≤ a δ + K δ^{1−θ}` for any `θ > 0`
(`TauCeti.exists_entropyIntegral_le_of_holderModulus`), so Dudley's bound
(`ProbabilityTheory.IsGaussianProcess.lintegral_iSup_enorm_sub_le_entropyIntegral`) makes the
expected modulus of the centred field over pairs of a countable set at distance at most `2^{−k}`
at most a multiple of `2^{−kβ}` with `β = α (1 − θ) > γ`. Markov's inequality and the
Borel–Cantelli lemma (`MeasureTheory.ae_eventually_lt_pow_of_limsup_lintegral_lt`) show that
almost surely this modulus is eventually below `2^{−kγ}`, a Hölder bound between nearby points;
the means are `α`-Hölder since `|E f s − E f t| ≤ d(s, t)`.

The modification is built as in the continuity theorem
(`ProbabilityTheory.IsGaussianProcess.exists_continuous_modification_of_entropyIntegral`), along
chosen points `π n t` of a countable dense set `D` converging to `t`. On a measurable event of full
probability the paths of a measurable version are `γ`-Hölder on `D ∩ closedBall 0 m` for every
integer `m` and every `γ` in a sequence increasing to `α`. On that event the modification is the
limit along the `π n t`, which on each ball is the Hölder extension from `D ∩ closedBall 0 m`
(`HolderOnWith.extendFrom_closure`); off that event it is `0`.

## References

* R. J. Adler and J. E. Taylor, *Random Fields and Geometry*, Springer, 2007, Theorem 1.3.5,
  (1.3.9), p. 15, and Corollary 1.3.4, (1.3.8), p. 14.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TauCeti
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory.IsGaussianProcess

variable {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {f : E → Ω → ℝ} {C α : ℝ}

/-- Dudley's bound at dyadic scales: on a countable bounded set `S` where `d(s, t) ≤ C ‖s − t‖^α`
with `α > 0`, for every `β < α` the mean of the supremum of the increments of the centred field
between points of `S` at distance at most `2^{−k}` is at most `B 2^{−kβ}`, for some `B > 0`. -/
private theorem exists_lintegral_iSup_le {S : Set E} (hf : IsGaussianProcess (fun t : S ↦ f t) P)
    (hS : S.Countable) (hSb : Bornology.IsBounded S)
    (hd : ∀ s ∈ S, ∀ t ∈ S, canonicalDist f P s t ≤ C * dist s t ^ α) (hα : 0 < α) {β : ℝ}
    (hβ : β < α) :
    ∃ B > 0, ∀ k : ℕ, ∫⁻ ω, ⨆ p ∈ {p : S × S | dist (p.1 : E) p.2 ≤ (2⁻¹ : ℝ) ^ k},
      ‖(f p.2 ω - P[f p.2]) - (f p.1 ω - P[f p.1])‖ₑ ∂P ≤
        ENNReal.ofReal (B * ((2⁻¹ : ℝ) ^ β) ^ k) := by
  have : Countable S := hS.to_subtype
  -- Only `max C 0 ≥ 0` matters: replace `C` by it.
  obtain ⟨C, hC, hd⟩ : ∃ C' : ℝ, 0 ≤ C' ∧
      ∀ s ∈ S, ∀ t ∈ S, canonicalDist f P s t ≤ C' * dist s t ^ α :=
    ⟨max C 0, le_max_right C 0, fun s hs t ht ↦
      (hd s hs t ht).trans (by gcongr; exact le_max_left C 0)⟩
  -- The entropy integral is `O(δ^{1−θ})`, with `α (1 − θ) = β`.
  set θ := 1 - β / α with hθdef
  have hθ : 0 < θ := by rw [hθdef, sub_pos, div_lt_one hα]; exact hβ
  have hβθ : α * (1 - θ) = β := by rw [hθdef]; field_simp; ring
  obtain ⟨a, K, ha, hK, hJ⟩ := TauCeti.exists_entropyIntegral_le_of_holderModulus hSb hα hd hθ
  refine ⟨30 * (a * C + K * C ^ (1 - θ)) + 1, by positivity, fun k ↦ ?_⟩
  set q : ℝ := (2⁻¹ : ℝ) ^ k
  have hq0 : 0 < q := by positivity
  refine (hf.lintegral_iSup_enorm_sub_le_entropyIntegral (to_countable _)
    (δ := C * q ^ α) fun p hp ↦ by
      rw [canonicalDist_comp]
      exact (hd _ p.1.property _ p.2.property).trans (by gcongr; exact hp)).trans ?_
  refine (mul_le_mul_right (hJ _) 30).trans ?_
  rw [← ENNReal.ofReal_ofNat 30, ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hqβ : q ^ α ≤ q ^ β :=
    Real.rpow_le_rpow_of_exponent_ge hq0 (pow_le_one₀ (by norm_num) (by norm_num)) hβ.le
  rw [Real.mul_rpow hC (by positivity), ← Real.rpow_mul hq0.le, hβθ,
    show ((2⁻¹ : ℝ) ^ β) ^ k = q ^ β from Real.rpow_pow_comm (by norm_num) _ _]
  nlinarith [mul_le_mul_of_nonneg_left hqβ (mul_nonneg ha hC),
    show 0 ≤ K * C ^ (1 - θ) * q ^ β by positivity, show 0 ≤ q ^ β by positivity]

/-- The dyadic step of the Hölder criterion: on a countable bounded set `S` where
`d(s, t) ≤ C ‖s − t‖^α`, almost surely, for all large `k`, the increments of the centred field
between points of `S` at distance at most `2^{−k}` are less than `2^{−kγ}`. -/
private theorem ae_eventually_abs_sub_lt {S : Set E} (hf : IsGaussianProcess (fun t : S ↦ f t) P)
    (hS : S.Countable) (hSb : Bornology.IsBounded S)
    (hd : ∀ s ∈ S, ∀ t ∈ S, canonicalDist f P s t ≤ C * dist s t ^ α) {γ : ℝ≥0}
    (hγ : (γ : ℝ) < α) :
    ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ∀ s ∈ S, ∀ t ∈ S, dist s t ≤ (2⁻¹ : ℝ) ^ k →
      |(f s ω - P[f s]) - (f t ω - P[f t])| < ((2⁻¹ : ℝ) ^ k) ^ (γ : ℝ) := by
  have : Countable S := hS.to_subtype
  -- The means of the dyadic moduli `M k` are at most `B 2^{−kβ}`, with `γ < β < α`.
  obtain ⟨β, hγβ, hβα⟩ := exists_between hγ
  obtain ⟨B, hB, hMle⟩ := exists_lintegral_iSup_le hf hS hSb hd (γ.coe_nonneg.trans_lt hγ) hβα
  set X : S → Ω → ℝ := fun t ω ↦ f t ω - P[f t]
  set R : ℕ → Set (S × S) := fun k ↦ {p | dist (p.1 : E) p.2 ≤ (2⁻¹ : ℝ) ^ k}
  set M : ℕ → Ω → ℝ≥0∞ := fun k ω ↦ ⨆ p ∈ R k, ‖X p.2 ω - X p.1 ω‖ₑ
  have hM (k : ℕ) : AEMeasurable (M k) P := AEMeasurable.biSup _ (R k).to_countable fun p _ ↦
    (((hf.aemeasurable _).sub_const _).sub ((hf.aemeasurable _).sub_const _)).eNorm
  -- The means decay at the rate `2^{−β} < 2^{−γ}`: `B^{1/k} 2^{−β} → 2^{−β}`.
  have hlim : limsup (fun k : ℕ ↦ (∫⁻ ω, M k ω ∂P) ^ (k : ℝ)⁻¹) atTop <
      ENNReal.ofReal ((2⁻¹ : ℝ) ^ (γ : ℝ)) := by
    have ht : Tendsto (fun k : ℕ ↦ B ^ (k : ℝ)⁻¹ * (2⁻¹ : ℝ) ^ β) atTop
        (𝓝 ((2⁻¹ : ℝ) ^ β)) := by
      simpa using ((Real.continuousAt_const_rpow hB.ne').tendsto.comp
        tendsto_natCast_atTop_atTop.inv_tendsto_atTop).mul_const ((2⁻¹ : ℝ) ^ β)
    refine (limsup_le_limsup (v := fun k : ℕ ↦ ENNReal.ofReal (B ^ (k : ℝ)⁻¹ * (2⁻¹ : ℝ) ^ β))
      ?_).trans_lt ?_
    · filter_upwards [eventually_gt_atTop 0] with k hk
      refine (ENNReal.rpow_le_rpow (hMle k) (by positivity)).trans_eq ?_
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
        Real.mul_rpow hB.le (by positivity), Real.pow_rpow_inv_natCast (by positivity) hk.ne']
    · rw [(ENNReal.tendsto_ofReal ht).limsup_eq, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
      exact Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) hγβ
  -- Markov's inequality and the Borel–Cantelli lemma.
  filter_upwards [ae_eventually_lt_pow_of_limsup_lintegral_lt hM hlim] with ω hω
  filter_upwards [hω] with k hk s hs t ht hst
  rw [← ENNReal.ofReal_pow (by positivity), Real.rpow_pow_comm (by norm_num)] at hk
  have hmem : ((⟨t, ht⟩, ⟨s, hs⟩) : S × S) ∈ R k := by
    simp only [R, mem_ofPred_eq]
    rw [dist_comm]
    exact hst
  have hlt := (le_biSup (fun p : S × S ↦ ‖X p.2 ω - X p.1 ω‖ₑ) hmem).trans_lt hk
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hlt
  exact hlt

/-- **Hölder paths on a countable set.** Let `f` be a real field on a finite-dimensional real
normed space, Gaussian on a countable bounded set `S`, whose canonical pseudometric satisfies
`d(s, t) ≤ C ‖s − t‖^α` on `S`. Then for every `γ < α`, almost every path of `f` is `γ`-Hölder
on `S`. The field need not be centred. -/
theorem ae_exists_holderOnWith {S : Set E} (hf : IsGaussianProcess (fun t : S ↦ f t) P)
    (hS : S.Countable) (hSb : Bornology.IsBounded S)
    (hd : ∀ s ∈ S, ∀ t ∈ S, canonicalDist f P s t ≤ C * dist s t ^ α) {γ : ℝ≥0}
    (hγ : (γ : ℝ) < α) :
    ∀ᵐ ω ∂P, ∃ K : ℝ≥0, HolderOnWith K γ (fun t ↦ f t ω) S := by
  have := hf.isProbabilityMeasure
  have hd' : ∀ s ∈ S, ∀ t ∈ S, canonicalDist f P s t ≤ max C 0 * dist s t ^ α :=
    fun s hs t ht ↦ (hd s hs t ht).trans (by gcongr; exact le_max_left C 0)
  filter_upwards [ae_eventually_abs_sub_lt hf hS hSb hd hγ] with ω hω
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 hω
  -- A Hölder bound between points at distance less than `2^{−k₀}`, with constant `2^γ + C`.
  refine hSb.isCompact_closure.totallyBounded.subset subset_closure
    |>.exists_holderOnWith_of_dist_lt (K := (2 ^ (γ : ℝ) + max C 0).toNNReal) (β := γ)
      (δ := ((2⁻¹ : ℝ) ^ k₀).toNNReal) (fun s hs t ht hst ↦ ?_) le_rfl (by positivity)
  rw [Real.coe_toNNReal _ (by positivity)] at hst
  rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq]
  rcases eq_or_ne s t with rfl | hne
  · simp only [sub_self, abs_zero]
    positivity
  have hx : 0 < dist s t := dist_pos.2 hne
  have hx1 : dist s t ≤ 1 := hst.le.trans (pow_le_one₀ (by norm_num) (by norm_num))
  obtain ⟨k, hk1, hk2⟩ :=
    exists_nat_pow_near_of_lt_one hx hx1 (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num)
  have hkk : k₀ ≤ k := by
    have := (pow_lt_pow_iff_right_of_lt_one₀ (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num)).1
      (hk1.trans hst)
    omega
  -- The centred increment, at the dyadic scale `2^{−k}` of `‖s − t‖`.
  have hq : ((2⁻¹ : ℝ) ^ k) ^ (γ : ℝ) ≤ 2 ^ (γ : ℝ) * dist s t ^ (γ : ℝ) := by
    rw [show (2⁻¹ : ℝ) ^ k = 2 * 2⁻¹ ^ (k + 1) by ring, Real.mul_rpow (by norm_num) (by positivity)]
    gcongr
  -- The means: `|E f s − E f t| ≤ d(s, t) ≤ C ‖s − t‖^α ≤ C ‖s − t‖^γ`.
  have hm : |P[f s] - P[f t]| ≤ max C 0 * dist s t ^ (γ : ℝ) :=
    (hf.isSecondOrderField.abs_integral_sub_integral_le_canonicalDist ⟨s, hs⟩ ⟨t, ht⟩).trans
      ((canonicalDist_comp f P Subtype.val _ _).trans_le <| (hd' s hs t ht).trans <|
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hx hx1 hγ.le)
          (le_max_right C 0))
  calc |f s ω - f t ω| = |((f s ω - P[f s]) - (f t ω - P[f t])) + (P[f s] - P[f t])| := by
        congr 1
        ring
    _ ≤ |(f s ω - P[f s]) - (f t ω - P[f t])| + |P[f s] - P[f t]| := abs_add_le _ _
    _ ≤ 2 ^ (γ : ℝ) * dist s t ^ (γ : ℝ) + max C 0 * dist s t ^ (γ : ℝ) :=
        add_le_add ((hk₀ k hkk s hs t ht hk2).le.trans hq) hm
    _ = _ := by ring

/-- A countable set `D` of points approximating every point of `E`: points `π n t ∈ D` within
distance `1` of `t` that converge to `t`, so that `π n t ∈ closedBall 0 r` whenever
`‖t‖ + 1 ≤ r`. -/
private theorem exists_countable_approx : ∃ D : Set E, D.Countable ∧ ∃ π : ℕ → E → E,
    (∀ n t, ∀ {r : ℝ}, ‖t‖ + 1 ≤ r → π n t ∈ D ∩ closedBall 0 r) ∧
      ∀ t, Tendsto (fun n ↦ π n t) atTop (𝓝 t) := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense E
  choose π hπ hπD using fun (n : ℕ) (t : E) ↦
    Metric.dense_iff.mp hDd t (1 / (n + 1)) (by positivity)
  refine ⟨D, hDc, π, fun n t {r} hr ↦ ⟨hπD n t, mem_closedBall_zero_iff.2 ?_⟩, fun t ↦ ?_⟩
  · have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [n.cast_nonneg (α := ℝ)]
    have h2 := norm_le_insert' (π n t) t
    rw [← dist_eq_norm] at h2
    linarith [mem_ball.1 (hπ n t)]
  · exact tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg)
      (fun n ↦ (mem_ball.1 (hπ n t)).le) tendsto_one_div_add_atTop_nhds_zero_nat)

/-- The event of full probability behind the Hölder criterion: for a version `g` of `f` and a
countable set `D`, for every integer radius `m` and every exponent `γs j < α`, the path of `g` is
`γs j`-Hölder on `D ∩ closedBall 0 m`. -/
private theorem ae_forall_exists_holderOnWith (hf : IsGaussianProcess f P)
    (hd : ∀ R : ℝ, ∃ C : ℝ, ∀ s ∈ closedBall (0 : E) R, ∀ t ∈ closedBall 0 R,
      canonicalDist f P s t ≤ C * dist s t ^ α) {D : Set E} (hD : D.Countable)
    {g : E → Ω → ℝ} (hg : ∀ t, f t =ᵐ[P] g t) {γs : ℕ → ℝ≥0} (hγs : ∀ j, (γs j : ℝ) < α) :
    ∀ᵐ ω ∂P, ∀ m j : ℕ, ∃ K : ℝ≥0,
      HolderOnWith K (γs j) (fun s ↦ g s ω) (D ∩ closedBall 0 m) := by
  have hagree : ∀ᵐ ω ∂P, ∀ s ∈ D, f s ω = g s ω := (ae_ball_iff hD).mpr fun s _ ↦ hg s
  refine ae_all_iff.2 fun m ↦ ae_all_iff.2 fun j ↦ ?_
  obtain ⟨C, hC⟩ := hd m
  filter_upwards [hagree, (hf.restrict (D ∩ closedBall 0 m)).ae_exists_holderOnWith
    (hD.mono inter_subset_left) (isBounded_closedBall.subset inter_subset_right)
    (fun s hs t ht ↦ hC s hs.2 t ht.2) (hγs j)] with ω h₁ ⟨K, hK⟩
  exact ⟨K, fun s hs t ht ↦ by simpa only [← h₁ s hs.1, ← h₁ t ht.1] using hK s hs t ht⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Under a Hölder modulus on every ball a field is continuous in `L²(P)`, so an almost sure limit
of its values along points `π n ∈ closedBall 0 (‖t‖ + 1)` converging to `t` is a version of
`f t`. -/
private theorem ae_eq_of_tendsto (hf : IsGaussianProcess f P) (hα : 0 < α)
    (hd : ∀ R : ℝ, ∃ C : ℝ, ∀ s ∈ closedBall (0 : E) R, ∀ t ∈ closedBall 0 R,
      canonicalDist f P s t ≤ C * dist s t ^ α) {π : ℕ → E} {t : E}
    (hπR : ∀ n, π n ∈ closedBall 0 (‖t‖ + 1)) (hπ : Tendsto π atTop (𝓝 t)) {y : Ω → ℝ}
    (hy : ∀ᵐ ω ∂P, Tendsto (fun n ↦ f (π n) ω) atTop (𝓝 (y ω))) : y =ᵐ[P] f t := by
  obtain ⟨C, hC⟩ := hd (‖t‖ + 1)
  have ht : t ∈ closedBall (0 : E) (‖t‖ + 1) := mem_closedBall_zero_iff.2 (by linarith)
  refine hf.isSecondOrderField.ae_eq_of_tendsto_canonicalDist
    (squeeze_zero (fun _ ↦ canonicalDist_nonneg ..) (fun n ↦ hC _ (hπR n) _ ht) ?_) hy
  simpa [Real.zero_rpow hα.ne'] using ((Real.continuousAt_rpow_const 0 α
    (Or.inr hα.le)).tendsto.comp (tendsto_iff_dist_tendsto_zero.1 hπ)).const_mul C

/-- **The Hölder criterion.** Let `f` be a Gaussian field on a finite-dimensional real normed
space `E` (for instance `ℝ^N`) whose canonical pseudometric satisfies `d(s, t) ≤ C ‖s − t‖^α` on
every closed ball about the origin, with a constant `C` depending on the ball. Then `f` has a
modification with measurable coordinates whose every path is `γ`-Hölder on every closed ball about
the origin, for every `γ < α`. The field need not be centred. -/
theorem exists_holder_modification (hf : IsGaussianProcess f P)
    (hd : ∀ R : ℝ, ∃ C : ℝ, ∀ s ∈ closedBall (0 : E) R, ∀ t ∈ closedBall 0 R,
      canonicalDist f P s t ≤ C * dist s t ^ α) :
    ∃ f' : E → Ω → ℝ, (∀ t, Measurable (f' t)) ∧ (∀ t, f' t =ᵐ[P] f t) ∧
      ∀ ω, ∀ γ : ℝ≥0, (γ : ℝ) < α → ∀ R : ℝ, ∃ K : ℝ≥0,
        HolderOnWith K γ (fun t ↦ f' t ω) (closedBall 0 R) := by
  -- For `α ≤ 0` there is no exponent `γ`, and a measurable version of `f` will do.
  rcases le_or_gt α 0 with hα | hα
  · exact ⟨fun t ↦ (hf.aemeasurable t).mk (f t), fun t ↦ (hf.aemeasurable t).measurable_mk,
      fun t ↦ (hf.aemeasurable t).ae_eq_mk.symm,
      fun ω γ hγ ↦ absurd hγ (by linarith [γ.coe_nonneg])⟩
  obtain ⟨D, hDc, π, hball, hπt⟩ := exists_countable_approx (E := E)
  have hcl (t : E) {r : ℝ} (hr : ‖t‖ + 1 ≤ r) : t ∈ closure (D ∩ closedBall 0 r) :=
    mem_closure_of_tendsto (hπt t) (Eventually.of_forall fun n ↦ hball n t hr)
  -- Exponents `γs j ∈ (0, α)` increasing to `α`, and a measurable version `f₀` of `f`, with
  -- `γs j`-Hölder paths on each `D ∩ closedBall 0 m` on a measurable event `G` of full measure.
  obtain ⟨γs, -, hγs, hγlim⟩ := exists_seq_strictMono_tendsto' (Real.toNNReal_pos.2 hα)
  have hγα (j : ℕ) : (γs j : ℝ) < α := Real.lt_toNNReal_iff_coe_lt.1 (hγs j).2
  set f₀ : E → Ω → ℝ := fun t ↦ (hf.aemeasurable t).mk (f t)
  obtain ⟨G, hGae, hGm, hG⟩ := (ae_forall_exists_holderOnWith hf hd hDc
    (fun t ↦ (hf.aemeasurable t).ae_eq_mk) hγα).exists_measurable_mem
  -- On `G` the values along `π n t` converge to the Hölder extension from `D ∩ closedBall 0 m`.
  have hext (ω : Ω) (hω : ω ∈ G) (m : ℕ) (t : E) (ht : ‖t‖ + 1 ≤ m) :
      Tendsto (fun n ↦ f₀ (π n t) ω) atTop
        (𝓝 (extendFrom (D ∩ closedBall 0 m) (fun s ↦ f₀ s ω) t)) := by
    obtain ⟨K, hK⟩ := hG ω hω m 0
    exact (hK.tendsto_extendFrom (hγs 0).1 (hcl t ht)).comp
      (tendsto_nhdsWithin_iff.2 ⟨hπt t, Eventually.of_forall fun n ↦ hball n t ht⟩)
  have hm (r : ℝ) : r + 1 ≤ ((⌈r⌉₊ + 1 : ℕ) : ℝ) := by push_cast; linarith [Nat.le_ceil r]
  -- The modification: on `G` the limit along the `π n t`, and `0` off `G`.
  set f' : E → Ω → ℝ := fun t ↦ G.indicator fun ω ↦ limUnder atTop fun n ↦ f₀ (π n t) ω
  have hlim (ω : Ω) (hω : ω ∈ G) (t : E) :
      Tendsto (fun n ↦ f₀ (π n t) ω) atTop (𝓝 (f' t ω)) := by
    simpa only [f', indicator_of_mem hω] using tendsto_nhds_limUnder ⟨_, hext ω hω _ t (hm _)⟩
  refine ⟨f', fun t ↦ ?_, fun t ↦ ?_, fun ω γ hγ R ↦ ?_⟩
  · -- Measurability: `f' t` is the pointwise limit of `1_G f₀ (π n t)`.
    refine measurable_of_tendsto_metrizable (f := fun n ↦ G.indicator (f₀ (π n t)))
      (fun n ↦ (hf.aemeasurable _).measurable_mk.indicator hGm) (tendsto_pi_nhds.mpr fun ω ↦ ?_)
    by_cases hω : ω ∈ G
    · simpa [indicator_of_mem hω] using hlim ω hω t
    · simp [f', indicator_of_notMem hω]
  · refine ae_eq_of_tendsto hf hα hd (fun n ↦ (hball n t le_rfl).2) (hπt t) ?_
    filter_upwards [(ae_ball_iff hDc).mpr fun s _ ↦ (hf.aemeasurable s).ae_eq_mk, hGae]
      with ω h₁ hω
    simpa only [h₁ _ (hball _ t le_rfl).1] using hlim ω hω t
  obtain hω | hω := (em (ω ∈ G)).symm
  · exact ⟨0, fun x _ y _ ↦ by simp [f', indicator_of_notMem hω]⟩
  -- On `G`, `f'` agrees on `closedBall 0 R` with a Hölder extension, of an exponent `γs j > γ`.
  obtain ⟨j, hj⟩ := ((tendsto_order.1 hγlim).1 γ (Real.lt_toNNReal_iff_coe_lt.2 hγ)).exists
  obtain ⟨K, hK⟩ := hG ω hω (⌈R⌉₊ + 1) j
  have hRm (t : E) (ht : t ∈ closedBall 0 R) : ‖t‖ + 1 ≤ ((⌈R⌉₊ + 1 : ℕ) : ℝ) :=
    (add_le_add_left (mem_closedBall_zero_iff.1 ht) 1).trans (hm R)
  have hH : HolderOnWith K (γs j) (fun t ↦ f' t ω) (closedBall 0 R) :=
    ((hK.extendFrom_closure (hγs j).1).2.mono fun t ht ↦ hcl t (hRm t ht)).congr fun t ht ↦
      tendsto_nhds_unique (hext ω hω _ t (hRm t ht)) (hlim ω hω t)
  exact HolderOnWith.exists_holderOnWith_of_le ⟨K, hH⟩ hj.le isBounded_closedBall

end ProbabilityTheory.IsGaussianProcess
