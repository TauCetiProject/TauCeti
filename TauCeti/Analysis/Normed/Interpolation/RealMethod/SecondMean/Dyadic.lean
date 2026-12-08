/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.Basic
import Mathlib.MeasureTheory.Function.Floor
import TauCeti.Analysis.Normed.Interpolation.Exponent

/-!
# The diagonal second mean is bounded by the `K`-method norm

For a compatible couple `(X₀, X₁)` of Banach spaces, `0 < θ < 1` and `1 ≤ p ≤ ∞`, every element
`x` of the real interpolation space `(X₀, X₁)_{θ,p}` has a mean representation
`x = ∫₀^∞ u(t) dt / t` whose two weighted norms with the common exponent `p` are controlled by
its `K`-method norm. Consequently

`secondMean θ p p x ≤ (1 + e) ‖x‖_{θ,p}`

(`TauCeti.CompatibleCouple.secondMean_le_kMethodENorm`), and every element of
`(X₀, X₁)_{θ,p}` has finite diagonal second mean
(`TauCeti.CompatibleCouple.secondMean_lt_top_of_mem_kMethod`). This is one half of the
equivalence of the diagonal second mean with the `K`-method norm.

The representation is piecewise constant on the intervals `[e ^ n, e ^ (n + 1))`, `n ∈ ℤ`, which
have mass one for `dt / t`. If `x = aₙ + bₙ` is a near-optimal decomposition for `K(e ^ n, x)`,
then `aₙ₊₁ - aₙ = bₙ - bₙ₊₁` lies in the intersection, and these differences telescope to `x`,
because `aₙ → 0` as `n → -∞` and `bₙ → 0` as `n → ∞` for `0 < θ < 1`.

## References

* J.-L. Lions and J. Peetre, *Sur une classe d'espaces d'interpolation*, Publ. Math. IHÉS 19
  (1964), Chapter I.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, Appendix C.3 (Theorem C.3.14).
-/

public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TauCeti.CompatibleCouple

variable {𝕜 X₀ X₁ V : Type*} [NormedField 𝕜]
  [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀] [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁]
  [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] [ContinuousAdd V]
  {C : CompatibleCouple 𝕜 X₀ X₁ V} {θ : ℝ} {p : ℝ≥0∞} {x : C.SumSpace}

/-- For `t > 0`, `⌊log t⌋` is the index of the interval `[e ^ n, e ^ (n + 1))` containing `t`. -/
private theorem floor_log_eq_iff {t : ℝ} (ht : 0 < t) (n : ℤ) :
    ⌊Real.log t⌋ = n ↔ t ∈ Ico (Real.exp n) (Real.exp (n + 1)) := by
  rw [Int.floor_eq_iff, Real.le_log_iff_exp_le ht, Real.log_lt_iff_lt_exp ht, mem_Ico]

/-- Near-optimal decompositions `x = aₙ + bₙ` for `K(e ^ n, x)`, `n ∈ ℤ`, within a factor
`c > 1`. -/
private theorem exists_decomposition_le [T1Space V] (hx : x ≠ 0) {c : ℝ} (hc : 1 < c) :
    ∃ (a : ℤ → X₀) (b : ℤ → X₁), (∀ n, C.fstToSum (a n) + C.sndToSum (b n) = x) ∧
      ∀ n : ℤ, ‖a n‖ + Real.exp n * ‖b n‖ ≤ c * C.kFunctional (Real.exp n) x := by
  have h (n : ℤ) : ∃ ab : X₀ × X₁, C.fstToSum ab.1 + C.sndToSum ab.2 = x ∧
      ‖ab.1‖ + Real.exp n * ‖ab.2‖ ≤ c * C.kFunctional (Real.exp n) x := by
    have hK : 0 < C.kFunctional (Real.exp n) x :=
      (kFunctional_nonneg (Real.exp_pos _).le).lt_of_ne
        fun h ↦ hx ((kFunctional_eq_zero_iff (Real.exp_pos _)).1 h.symm)
    obtain ⟨a, b, hab, hlt⟩ :=
      (kFunctional_lt_iff (Real.exp_pos _).le).1 (lt_mul_left hK hc)
    exact ⟨(a, b), hab, hlt.le⟩
  choose ab hab hle using h
  exact ⟨fun n ↦ (ab n).1, fun n ↦ (ab n).2, hab, hle⟩

/-- The pointwise bounds on one piece `aₙ₊₁ - aₙ = bₙ - bₙ₊₁`, at a point `t` of
`[e ^ n, e ^ (n + 1))`. -/
private theorem norm_sub_le_of_mem_Ico {c s t : ℝ} (hc : 0 ≤ c) (hs : 0 < s)
    (ht : t ∈ Ico s (Real.exp 1 * s)) {a₀ a₁ : X₀} {b₀ b₁ : X₁}
    (h₀ : ‖a₀‖ + s * ‖b₀‖ ≤ c * C.kFunctional s x)
    (h₁ : ‖a₁‖ + Real.exp 1 * s * ‖b₁‖ ≤ c * C.kFunctional (Real.exp 1 * s) x) :
    ‖a₁ - a₀‖ ≤ c * (1 + Real.exp 1) * C.kFunctional t x ∧
      t * ‖b₀ - b₁‖ ≤ c * (1 + Real.exp 1) * C.kFunctional t x := by
  obtain ⟨hst, hts⟩ := ht
  have ht0 : 0 < t := hs.trans_le hst
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hs' : 0 < Real.exp 1 * s := by positivity
  have hK := kFunctional_nonneg (C := C) (u := x) ht0.le
  -- `K(s) ≤ K(t)`, `K(e s) ≤ e K(t)` and `(t / (e s)) K(e s) ≤ K(t)`
  have hKs : C.kFunctional s x ≤ C.kFunctional t x := kFunctional_mono hs.le hst x
  have hKes : C.kFunctional (Real.exp 1 * s) x ≤ Real.exp 1 * C.kFunctional t x := by
    refine (kFunctional_le_max_mul ht0 hs'.le x).trans (mul_le_mul_of_nonneg_right
      (max_le he ((div_le_iff₀ ht0).2 (by nlinarith))) hK)
  have hKes' : t / (Real.exp 1 * s) * C.kFunctional (Real.exp 1 * s) x ≤ C.kFunctional t x := by
    have := min_mul_kFunctional_le hs' ht0.le x
    rwa [min_eq_right ((div_le_one hs').2 hts.le)] at this
  have hb₀ : 0 ≤ ‖b₀‖ := norm_nonneg _
  have hb₁ : 0 ≤ ‖b₁‖ := norm_nonneg _
  constructor
  · calc ‖a₁ - a₀‖ ≤ ‖a₁‖ + ‖a₀‖ := norm_sub_le _ _
      _ ≤ c * C.kFunctional (Real.exp 1 * s) x + c * C.kFunctional s x := by
          nlinarith [mul_nonneg hs'.le hb₁, mul_nonneg hs.le hb₀]
      _ ≤ c * (Real.exp 1 * C.kFunctional t x) + c * C.kFunctional t x := by gcongr
      _ = c * (1 + Real.exp 1) * C.kFunctional t x := by ring
  · have hb₀' : t * ‖b₀‖ ≤ Real.exp 1 * (c * C.kFunctional t x) :=
      calc t * ‖b₀‖ ≤ Real.exp 1 * (s * ‖b₀‖) := by nlinarith
        _ ≤ Real.exp 1 * (c * C.kFunctional s x) :=
            mul_le_mul_of_nonneg_left (by linarith [norm_nonneg a₀]) (by positivity)
        _ ≤ Real.exp 1 * (c * C.kFunctional t x) := by gcongr
    have hb₁' : t * ‖b₁‖ ≤ c * C.kFunctional t x :=
      calc t * ‖b₁‖ = t / (Real.exp 1 * s) * (Real.exp 1 * s * ‖b₁‖) := by field_simp
        _ ≤ t / (Real.exp 1 * s) * (c * C.kFunctional (Real.exp 1 * s) x) :=
            mul_le_mul_of_nonneg_left (by linarith [norm_nonneg a₁]) (by positivity)
        _ = c * (t / (Real.exp 1 * s) * C.kFunctional (Real.exp 1 * s) x) := by ring
        _ ≤ c * C.kFunctional t x := by gcongr
    calc t * ‖b₀ - b₁‖ ≤ t * ‖b₀‖ + t * ‖b₁‖ := by
          rw [← mul_add]; exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) ht0.le
      _ ≤ Real.exp 1 * (c * C.kFunctional t x) + c * C.kFunctional t x := add_le_add hb₀' hb₁'
      _ = c * (1 + Real.exp 1) * C.kFunctional t x := by ring

/-- The pointwise bounds on the piece with index `n = ⌊log t⌋` at a point `t > 0`. -/
private theorem norm_sub_le_of_floor_log {c : ℝ} (hc : 0 ≤ c) {a : ℤ → X₀} {b : ℤ → X₁}
    (hle : ∀ n : ℤ, ‖a n‖ + Real.exp n * ‖b n‖ ≤ c * C.kFunctional (Real.exp n) x)
    {t : ℝ} (ht : 0 < t) :
    ‖a (⌊Real.log t⌋ + 1) - a ⌊Real.log t⌋‖ ≤ c * (1 + Real.exp 1) * C.kFunctional t x ∧
      t * ‖b ⌊Real.log t⌋ - b (⌊Real.log t⌋ + 1)‖ ≤ c * (1 + Real.exp 1) * C.kFunctional t x := by
  have hI := (floor_log_eq_iff ht ⌊Real.log t⌋).1 rfl
  rw [Real.exp_add, mul_comm (Real.exp (⌊Real.log t⌋ : ℝ)) (Real.exp 1)] at hI
  have h₁ := hle (⌊Real.log t⌋ + 1)
  push_cast at h₁
  rw [Real.exp_add, mul_comm (Real.exp (⌊Real.log t⌋ : ℝ)) (Real.exp 1)] at h₁
  exact norm_sub_le_of_mem_Ico hc (Real.exp_pos _) hI (hle ⌊Real.log t⌋) h₁

/-- For `0 < θ < 1` and `x` of finite `K`-method norm, the decompositions `x = aₙ + bₙ` controlled
by `K(e ^ n, x)` satisfy `aₙ → x` as `n → ∞` (since `bₙ → 0` in `X₁`) and `aₙ → 0` as `n → -∞`. -/
private theorem tendsto_of_decomposition [T1Space V] (hθ : θ ∈ Ioo 0 1) (hp : 1 ≤ p)
    (hx : C.kMethodENorm θ p x < ⊤) {c : ℝ} (hc : 0 ≤ c) {a : ℤ → X₀} {b : ℤ → X₁}
    (hab : ∀ n, C.fstToSum (a n) + C.sndToSum (b n) = x)
    (hle : ∀ n : ℤ, ‖a n‖ + Real.exp n * ‖b n‖ ≤ c * C.kFunctional (Real.exp n) x) :
    Tendsto (fun N : ℕ ↦ C.fstToSum (a N)) atTop (𝓝 x) ∧
      Tendsto (fun N : ℕ ↦ C.fstToSum (a (-N))) atTop (𝓝 0) := by
  -- `K(t, x) ≤ M t ^ θ` for all `t > 0`
  have : Fact (1 ≤ p) := ⟨hp⟩
  set y := KMethodSpace.mk x (mem_kMethod_iff.2 hx)
  set M := (kMethodConst θ p).toReal⁻¹ * ‖y‖
  have hM (t : ℝ) (ht : 0 < t) : C.kFunctional t x ≤ M * Real.exp (Real.log t * θ) := by
    have h := KMethodSpace.rpow_mul_kFunctional_le_norm y ht
    rw [KMethodSpace.toSumₗ_mk, Real.rpow_neg ht.le, inv_mul_le_iff₀ (by positivity)] at h
    rwa [Real.exp_mul, Real.exp_log ht, mul_comm M]
  constructor
  · rw [← tendsto_sub_nhds_zero_iff]
    refine squeeze_zero_norm (a := fun N : ℕ ↦ c * M * Real.exp ((θ - 1) * N)) (fun N ↦ ?_) ?_
    · have h := hle N
      have hK := mul_le_mul_of_nonneg_left (hM _ (Real.exp_pos N)) hc
      push_cast at h
      rw [Real.log_exp] at hK
      have hb : ‖C.fstToSum (a N) - x‖ ≤ ‖b N‖ := by
        rw [← hab N, sub_add_cancel_left, norm_neg]
        exact C.norm_sndToSum_le _
      rw [show (θ - 1) * (N : ℝ) = N * θ - N by ring, Real.exp_sub, mul_div_assoc',
        le_div_iff₀ (Real.exp_pos _)]
      nlinarith [norm_nonneg (a N), norm_nonneg (b N), Real.exp_pos (N : ℝ)]
    · have h := (Real.tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg
        (by linarith [hθ.2] : θ - 1 < 0))).const_mul (c * M)
      rwa [mul_zero] at h
  · refine squeeze_zero_norm (a := fun N : ℕ ↦ c * M * Real.exp (-θ * N)) (fun N ↦ ?_) ?_
    · have h := hle (-N)
      have hK := mul_le_mul_of_nonneg_left (hM _ (Real.exp_pos (-N : ℤ))) hc
      push_cast at h hK
      rw [Real.log_exp, show -(N : ℝ) * θ = -θ * N by ring] at hK
      nlinarith [C.norm_fstToSum_le (a (-N)), norm_nonneg (b (-N)), Real.exp_pos (-(N : ℝ))]
    · have h := (Real.tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg
        (by linarith [hθ.1] : -θ < 0))).const_mul (c * M)
      rwa [mul_zero] at h

/-- A pointwise bound by a multiple of `t ^ (-θ) K(t, x)` bounds an `L^p(dt / t)` norm by the same
multiple of the `K`-method norm. -/
private theorem eLpNorm_le_ofReal_mul_kMethodENorm {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f multHaar) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ t > 0, ‖f t‖ ≤ M * (t ^ (-θ) * C.kFunctional t x)) :
    eLpNorm f p multHaar ≤ ENNReal.ofReal M * C.kMethodENorm θ p x := by
  calc eLpNorm f p multHaar ≤ eLpNorm (M • fun t ↦ t ^ (-θ) * C.kFunctional t x) p multHaar :=
        eLpNorm_mono_ae_real hf (ae_pos_multHaar.mono fun t ht ↦ h t ht)
    _ = ENNReal.ofReal M * C.kMethodENorm θ p x := by
        rw [eLpNorm_const_smul, Real.eNorm_of_nonneg hM, kMethodENorm_def]

variable [NormedAlgebra ℝ 𝕜] [NormedSpace ℝ X₀] [IsScalarTower ℝ 𝕜 X₀] [NormedSpace ℝ X₁]
  [IsScalarTower ℝ 𝕜 X₁] [T1Space V]

/-- **Telescoping mean representations.** If the values `v n` of an intersection-valued sequence
are the increments `A (n + 1) - A n` of a sequence in the sum space tending to `x` at `+∞` and to
`0` at `-∞`, then the function equal to `v n` on `[e ^ n, e ^ (n + 1))` represents `x`, provided it
is integrable in the sum space. -/
private theorem isMeanRepresentation_comp_floor_log [CompleteSpace X₀] [CompleteSpace X₁]
    {v : ℤ → C.inter} {A : ℤ → C.SumSpace}
    (hv : ∀ n, C.fstToSum (C.interFst (v n)) = A (n + 1) - A n)
    (hA : Tendsto (fun N : ℕ ↦ A N) atTop (𝓝 x)) (hA' : Tendsto (fun N : ℕ ↦ A (-N)) atTop (𝓝 0))
    (hint : Integrable (fun t ↦ C.fstToSum (C.interFst (v ⌊Real.log t⌋))) multHaar) :
    C.IsMeanRepresentation (fun t ↦ v ⌊Real.log t⌋) x := by
  refine isMeanRepresentation_iff.2 ⟨(StronglyMeasurable.of_discrete.comp_measurable
    Real.measurable_log.floor).aestronglyMeasurable, hint, ?_⟩
  set s : ℤ → Set ℝ := fun n ↦ Ico (Real.exp n) (Real.exp (n + 1))
  have hpos (n : ℤ) {t : ℝ} (ht : t ∈ s n) : 0 < t := (Real.exp_pos _).trans_le ht.1
  have hdisj : Pairwise (Function.onFun Disjoint s) := fun m n hmn ↦
    Set.disjoint_left.2 fun t hm hn ↦ hmn (((floor_log_eq_iff (hpos m hm) m).2 hm).symm.trans
      ((floor_log_eq_iff (hpos n hn) n).2 hn))
  -- each interval has mass one, and the representation is constant there
  have hset (n : ℤ) : ∫ t in s n, C.fstToSum (C.interFst (v ⌊Real.log t⌋)) ∂multHaar =
      A (n + 1) - A n := by
    rw [setIntegral_congr_fun measurableSet_Ico (g := fun _ ↦ C.fstToSum (C.interFst (v n)))
      fun t ht ↦ by simp only [(floor_log_eq_iff (hpos n ht) n).2 ht], setIntegral_const,
      measureReal_def, multHaar_Ico (Real.exp_pos _) (Real.exp_le_exp.2 (by linarith)),
      Real.log_exp, Real.log_exp, add_sub_cancel_left, ENNReal.ofReal_one, ENNReal.toReal_one,
      one_smul, hv]
  have hunion : multHaar.restrict (⋃ n, s n) = multHaar :=
    Measure.restrict_eq_self_of_ae_mem (ae_pos_multHaar.mono fun t ht ↦
      mem_iUnion.2 ⟨_, (floor_log_eq_iff ht _).1 rfl⟩)
  have hsum : HasSum (fun n ↦ A (n + 1) - A n)
      (∫ t, C.fstToSum (C.interFst (v ⌊Real.log t⌋)) ∂multHaar) := by
    have h := hasSum_integral_iUnion (fun n ↦ measurableSet_Ico) hdisj hint.integrableOn
    rw [hunion] at h
    convert h using 1
    exact (funext hset).symm
  -- the symmetric partial sums telescope to `A N - A (-N)`
  have hpartial (N : ℕ) : ∑ k ∈ Finset.range N, ((A ((k : ℤ) + 1) - A k) +
      (A (-((k : ℤ) + 1) + 1) - A (-((k : ℤ) + 1)))) = A N - A (-N) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, show -((N : ℤ) + 1) + 1 = -N by ring]
      push_cast
      abel
  have hlim := hsum.nat_add_neg_add_one.tendsto_sum_nat
  simp only [hpartial] at hlim
  exact tendsto_nhds_unique hlim (by simpa using hA.sub hA')

/-- The bound `secondMean θ p p x ≤ c (1 + e) ‖x‖_{θ,p}` for every `c > 1`. -/
private theorem secondMean_le_of_one_lt [CompleteSpace X₀] [CompleteSpace X₁]
    (hθ : θ ∈ Ioo 0 1) (hp : 1 ≤ p) (hx : C.kMethodENorm θ p x < ⊤) {c : ℝ} (hc : 1 < c) :
    C.secondMean θ p p x ≤ ENNReal.ofReal (c * (1 + Real.exp 1)) * C.kMethodENorm θ p x := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  obtain ⟨a, b, hab, hle⟩ := exists_decomposition_le hx0 hc
  -- the pieces `aₙ₊₁ - aₙ = bₙ - bₙ₊₁` of the intersection
  have hmem (n : ℤ) : (a (n + 1) - a n, b n - b (n + 1)) ∈ C.inter := by
    have h (m : ℤ) : C.embed₀ (a m) = C.sumSpaceEmbed x - C.embed₁ (b m) := by
      rw [← hab m]; simp
    simp only [mem_inter_iff, map_sub, h]
    abel
  set v : ℤ → C.inter := fun n ↦ ⟨_, hmem n⟩
  set u : ℝ → C.inter := fun t ↦ v ⌊Real.log t⌋
  have hc0 : 0 ≤ c := zero_le_one.trans hc.le
  have hM' : 0 ≤ c * (1 + Real.exp 1) := by positivity
  have hpt (t : ℝ) (ht : 0 < t) := norm_sub_le_of_floor_log hc0 hle ht
  have hmeas : AEStronglyMeasurable u multHaar :=
    ((StronglyMeasurable.of_discrete (f := v)).comp_measurable
      Real.measurable_log.floor).aestronglyMeasurable
  have h₀ :
      C.meanENormFst θ p u ≤ ENNReal.ofReal (c * (1 + Real.exp 1)) * C.kMethodENorm θ p x := by
    rw [meanENormFst_def]
    refine eLpNorm_le_ofReal_mul_kMethodENorm
      (aestronglyMeasurable_rpow_mul_norm_interFst hmeas _) hM' fun t ht ↦ ?_
    rw [Real.norm_of_nonneg (by positivity)]
    have := mul_le_mul_of_nonneg_left (hpt t ht).1 (Real.rpow_nonneg ht.le (-θ))
    simp only [u, v, interFst_apply]
    linarith
  have h₁ :
      C.meanENormSnd θ p u ≤ ENNReal.ofReal (c * (1 + Real.exp 1)) * C.kMethodENorm θ p x := by
    rw [meanENormSnd_def]
    refine eLpNorm_le_ofReal_mul_kMethodENorm
      (aestronglyMeasurable_rpow_mul_norm_interSnd hmeas _) hM' fun t ht ↦ ?_
    rw [Real.norm_of_nonneg (by positivity), sub_eq_add_neg, Real.rpow_add ht, Real.rpow_one]
    have := mul_le_mul_of_nonneg_left (hpt t ht).2 (Real.rpow_nonneg ht.le (-θ))
    simp only [u, v, interSnd_apply]
    linarith
  have hfin := ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := c * (1 + Real.exp 1))) hx
  obtain ⟨hdecay₀, hdecay₁⟩ := tendsto_of_decomposition hθ hp hx hc0 hab hle
  have hrep : C.IsMeanRepresentation u x :=
    isMeanRepresentation_comp_floor_log (A := fun n ↦ C.fstToSum (a n))
      (fun n ↦ by simp [v]) hdecay₀ hdecay₁
      (integrable_fstToSum_of_meanENorm_lt_top hθ hp hp hmeas (h₀.trans_lt hfin)
        (h₁.trans_lt hfin))
  exact (secondMean_le hrep).trans (max_le h₀ h₁)

variable [CompleteSpace X₀] [CompleteSpace X₁]

/-- **The diagonal second mean is dominated by the `K`-method norm.** For `0 < θ < 1` and
`1 ≤ p ≤ ∞`, `secondMean θ p p x ≤ (1 + e) ‖x‖_{θ,p}` for every element `x` of the sum space; the
right side is infinite unless `x ∈ (X₀, X₁)_{θ,p}`. -/
theorem secondMean_le_kMethodENorm (hθ : θ ∈ Ioo 0 1) (hp : 1 ≤ p) (x : C.SumSpace) :
    C.secondMean θ p p x ≤ ENNReal.ofReal (1 + Real.exp 1) * C.kMethodENorm θ p x := by
  rcases eq_or_ne (C.kMethodENorm θ p x) ⊤ with hx | hx
  · rw [hx, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']
    exact le_top
  have hlim : Tendsto (fun c : ℝ ↦ ENNReal.ofReal (c * (1 + Real.exp 1)) * C.kMethodENorm θ p x)
      (𝓝[>] 1) (𝓝 (ENNReal.ofReal (1 + Real.exp 1) * C.kMethodENorm θ p x)) := by
    refine ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal ?_) (Or.inr hx)
    simpa only [one_mul] using ((Continuous.tendsto (f := fun c : ℝ ↦ c * (1 + Real.exp 1))
      (by fun_prop) 1).mono_left nhdsWithin_le_nhds)
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun c hc ↦
    secondMean_le_of_one_lt hθ hp (lt_top_iff_ne_top.2 hx) hc)

/-- For `0 < θ < 1` and `1 ≤ p ≤ ∞`, every element of the real interpolation space
`(X₀, X₁)_{θ,p}` has finite diagonal second mean. -/
theorem secondMean_lt_top_of_mem_kMethod (hθ : θ ∈ Ioo 0 1) (hp : 1 ≤ p)
    (hx : x ∈ C.kMethod θ p) : C.secondMean θ p p x < ⊤ :=
  (secondMean_le_kMethodENorm hθ hp x).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (mem_kMethod_iff.1 hx))

end TauCeti.CompatibleCouple
