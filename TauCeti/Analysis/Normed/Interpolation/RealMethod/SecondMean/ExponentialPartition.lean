/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.Basic
import Mathlib.MeasureTheory.Function.Floor
import TauCeti.Analysis.Normed.Interpolation.Exponent
import TauCeti.Analysis.Normed.Interpolation.RealMethod.Density
import TauCeti.Analysis.SpecialFunctions.Log.Floor

/-!
# The second mean is bounded by the `K`-method norm: equal exponents and an infinite exponent

Let `(X₀, X₁)` be a compatible couple of normed spaces in a T₁ ambient space `V` whose sum space
`X₀ + X₁` is complete (for instance when `X₀` and `X₁` are Banach spaces), and let `0 < θ < 1`
and `1 ≤ p ≤ ∞`. Every element `x` of the real interpolation space `(X₀, X₁)_{θ,p}` has a mean
representation `x = ∫₀^∞ u(t) dt / t` whose two weighted norms with the common exponent `p` are
controlled by its `K`-method norm. Consequently

`secondMean θ p p x ≤ (1 + e) ‖x‖_{θ,p}`

(`TauCeti.CompatibleCouple.secondMean_le_one_add_exp_one_mul_kMethodENorm`), and every element of
`(X₀, X₁)_{θ,p}` has finite diagonal second mean
(`TauCeti.CompatibleCouple.secondMean_lt_top_of_mem_kMethod`). This is one half of the
equivalence of the diagonal second mean with the `K`-method norm.

The representation is piecewise constant on the intervals `[e ^ n, e ^ (n + 1))`, `n ∈ ℤ`, which
have mass one for `dt / t`. If `x = aₙ + bₙ` is a near-optimal decomposition for `K(e ^ n, x)`,
then `aₙ₊₁ - aₙ = bₙ - bₙ₊₁` lies in the intersection, and these differences telescope to `x`
in the sum space. Indeed, finiteness of the `K`-method norm gives `K(t, x) ≤ M t ^ θ`
(`TauCeti.CompatibleCouple.KMethodSpace.kFunctional_le_rpow_mul`), so with `0 < θ < 1` the bounds
`‖aₙ‖ ≤ c K(e ^ n, x)` and `‖bₙ‖ ≤ c e ^ (-n) K(e ^ n, x)` give `aₙ → 0` in the sum space as
`n → -∞` and `bₙ → 0` in `X₁`, hence `aₙ → x` in the sum space, as `n → ∞`.

The same partition handles the exponents `p₀ < ∞` and `p₁ = ∞`. Let `1 ≤ p₀ < ∞` and
`1 / p = (1 - θ) / p₀`. Then

`secondMean θ p₀ ∞ x ≤ 4 e ‖x‖_{θ,p}`

(`TauCeti.CompatibleCouple.secondMean_top_le_four_mul_exp_one_mul_kMethodENorm`), and since
`4 e < 12` this is the bound `M(x) ≤ 12 K(x)` of Lions and Peetre for these exponents. Every
element of `(X₀, X₁)_{θ,p}` has finite second mean with the exponents `p₀` and `∞`
(`TauCeti.CompatibleCouple.secondMean_top_lt_top_of_mem_kMethod`). The decompositions are now
taken at level points `t n` of the antitone function `t ↦ K(t, x) / t`, where it equals
`l e ^ (-n (1 - θ))`, rather than at `e ^ n`. This makes the second weighted norm, an essential
supremum, at most `c l (e ^ (1 - θ) + 1)` on every piece. The first weighted norm reduces to
`∑ₙ (t n e ^ (-n)) ^ p₀`. Writing `t n ^ p₀` as an integral over `(0, t n]` and summing the
geometric series of the levels above `K(t, x) / t` bounds this sum by `2 ^ p₀`, uniformly in
`θ`, once `l` is the `K`-method norm. When `K(t, x) / t` stays bounded as `t → 0` the small levels
are not attained, so the construction is applied to `K(t, x) + κ t ψ(t)` for a fixed weight `ψ`,
and `κ → 0`.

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
  -- `K(s) ≤ K(t)` and `K(e s) ≤ e K(t)`
  have hKs : C.kFunctional s x ≤ C.kFunctional t x := kFunctional_mono hs.le hst x
  have hKes : C.kFunctional (Real.exp 1 * s) x ≤ Real.exp 1 * C.kFunctional t x := by
    refine (kFunctional_le_max_mul ht0 hs'.le x).trans (mul_le_mul_of_nonneg_right
      (max_le he ((div_le_iff₀ ht0).2 (by nlinarith))) hK)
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
    have hb₁' : t * ‖b₁‖ ≤ c * C.kFunctional t x := mul_norm_le_mul_kFunctional hc ht0 hts.le h₁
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
  have hI := (Real.floor_log_eq_iff_mem_Ico ht ⌊Real.log t⌋).1 rfl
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
  -- `K(t, x) ≤ t ^ θ M` for all `t > 0`
  have : Fact (1 ≤ p) := ⟨hp⟩
  set y := KMethodSpace.mk x (mem_kMethod_iff.2 hx)
  set M := (kMethodConst θ p).toReal⁻¹ * ‖y‖
  have hM (t : ℝ) (ht : 0 < t) : C.kFunctional t x ≤ t ^ θ * M := by
    have h := KMethodSpace.kFunctional_le_rpow_mul y ht
    rwa [KMethodSpace.toSumₗ_mk] at h
  constructor
  · rw [← tendsto_sub_nhds_zero_iff]
    refine squeeze_zero_norm (a := fun N : ℕ ↦ c * M * Real.exp ((θ - 1) * N)) (fun N ↦ ?_) ?_
    · have h := hle N
      have hK := mul_le_mul_of_nonneg_left (hM _ (Real.exp_pos N)) hc
      -- `(e ^ N) ^ θ = e ^ ((θ - 1) N) e ^ N`
      have hexp : Real.exp N ^ θ = Real.exp ((θ - 1) * N) * Real.exp N := by
        rw [← Real.exp_mul, ← Real.exp_add]
        ring_nf
      push_cast at h
      rw [hexp] at hK
      have hb : ‖C.fstToSum (a N) - x‖ ≤ ‖b N‖ := by
        rw [← hab N, sub_add_cancel_left, norm_neg]
        exact C.norm_sndToSum_le _
      refine hb.trans (le_of_mul_le_mul_right ?_ (Real.exp_pos (N : ℝ)))
      nlinarith [norm_nonneg (a N)]
    · have h := (Real.tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg
        (by linarith [hθ.2] : θ - 1 < 0))).const_mul (c * M)
      rwa [mul_zero] at h
  · refine squeeze_zero_norm (a := fun N : ℕ ↦ c * M * Real.exp (-θ * N)) (fun N ↦ ?_) ?_
    · have h := hle (-N)
      have hK := mul_le_mul_of_nonneg_left (hM _ (Real.exp_pos (-N : ℤ))) hc
      -- `(e ^ (-N)) ^ θ = e ^ (-θ N)`
      have hexp : Real.exp (-N) ^ θ = Real.exp (-θ * N) := by
        rw [← Real.exp_mul, neg_mul, mul_comm, neg_mul]
      push_cast at h hK
      rw [hexp] at hK
      nlinarith [C.norm_fstToSum_le (a (-N)), norm_nonneg (b (-N)), Real.exp_pos (-(N : ℝ))]
    · have h := (Real.tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg
        (by linarith [hθ.1] : -θ < 0))).const_mul (c * M)
      rwa [mul_zero] at h

/-- A pointwise bound by a multiple of `t ^ (-θ) K(t, x)` bounds an `L^p(dt / t)` norm by the same
multiple of the `K`-method norm. -/
private theorem eLpNorm_le_ofReal_mul_kMethodENorm {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f multHaar) {M : ℝ}
    (h : ∀ t > 0, ‖f t‖ ≤ M * (t ^ (-θ) * C.kFunctional t x)) :
    eLpNorm f p multHaar ≤ ENNReal.ofReal M * C.kMethodENorm θ p x := by
  rw [kMethodENorm_def]
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul hf (ae_pos_multHaar.mono fun t ht ↦ ?_) p
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _) (kFunctional_nonneg ht.le))]
  exact h t ht

/-! ### An infinite second exponent: level points -/

section InfiniteExponent

variable {p₀ : ℝ≥0∞}

/-- Along the two-sided geometric sequence `e ^ (-n a)`, the terms `e ^ (-n P₀)` over a set of
indices with `e ^ (-n a) ≤ y` sum to at most `y ^ (P₀ / a) / (1 - e ^ (-P₀))`. -/
private theorem tsum_indicator_ofReal_exp_le {a P₀ y : ℝ} (ha : 0 < a) (hP₀ : 0 < P₀)
    (hy : 0 < y) {S : Set ℤ} (hS : ∀ n ∈ S, Real.exp (-(n * a)) ≤ y) :
    ∑' n, S.indicator (fun n : ℤ ↦ ENNReal.ofReal (Real.exp (-(n * P₀)))) n ≤
      ENNReal.ofReal (y ^ (P₀ / a) * (1 - Real.exp (-P₀))⁻¹) := by
  set f : ℤ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (Real.exp (-(n * P₀)))
  set j : ℤ := ⌈-Real.log y / a⌉
  have hr : 0 < 1 - Real.exp (-P₀) := sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))
  -- every index in `S` is at least `j`, and the indices `n ≥ j` are the `j + k`, `k ∈ ℕ`
  have hj (n : ℤ) (hn : n ∈ S) : j ≤ n := Int.ceil_le.2 <| by
    rw [div_le_iff₀ ha, neg_le]
    exact (Real.le_log_iff_exp_le hy).2 (hS n hn)
  have hinj : Function.Injective fun k : ℕ ↦ j + k := fun k k' h ↦ by simpa using h
  have hshift : ∑' n, {n : ℤ | j ≤ n}.indicator f n = ∑' k : ℕ, f (j + k) := by
    rw [← hinj.tsum_eq fun n hn ↦ ?_]
    · exact tsum_congr fun k ↦ indicator_of_mem (by simp) f
    · have hjn : j ≤ n := by
        by_contra h
        exact hn (indicator_of_notMem (show n ∉ {n : ℤ | j ≤ n} from h) f)
      exact ⟨(n - j).toNat, by simp [Int.toNat_of_nonneg (sub_nonneg.2 hjn)]⟩
  calc ∑' n, S.indicator f n ≤ ∑' n, {n : ℤ | j ≤ n}.indicator f n :=
        tsum_le_tsum fun n ↦ indicator_le_indicator_of_subset (fun m hm ↦ hj m hm)
          (fun _ ↦ bot_le) n
    _ = ∑' k : ℕ, ENNReal.ofReal (Real.exp (-(j * P₀))) * ENNReal.ofReal (Real.exp (-P₀)) ^ k := by
        rw [hshift]
        refine tsum_congr fun k ↦ ?_
        rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
          ← Real.exp_natCast_mul, ← Real.exp_add]
        simp only [f]
        congr 2
        push_cast
        ring
    _ = ENNReal.ofReal (Real.exp (-(j * P₀)) * (1 - Real.exp (-P₀))⁻¹) := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_sub _ (Real.exp_pos _).le, ← ENNReal.ofReal_inv_of_pos hr,
          ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (inv_nonneg.2 hr.le))
        rw [Real.rpow_def_of_pos hy]
        refine Real.exp_le_exp.2 ?_
        have h1 : -Real.log y ≤ j * a := (div_le_iff₀ ha).1 (Int.le_ceil _)
        rw [mul_div_assoc', le_div_iff₀ ha]
        nlinarith

/-- `P₀ / (1 - e ^ (-P₀)) ≤ 2 ^ P₀` for `P₀ ≥ 1`. -/
private theorem mul_inv_one_sub_exp_neg_le {P₀ : ℝ} (hP₀ : 1 ≤ P₀) :
    P₀ * (1 - Real.exp (-P₀))⁻¹ ≤ 2 ^ P₀ := by
  have hr : 0 < 1 - Real.exp (-P₀) := sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))
  have h2 : 1 + P₀ ≤ 2 ^ P₀ := by
    have := one_add_mul_self_le_rpow_one_add (s := 1) (by norm_num) hP₀
    norm_num at this
    linarith
  -- `e ^ (-P₀) (P₀ + 1) ≤ e ^ (-P₀) e ^ P₀ = 1`
  have h3 : Real.exp (-P₀) * (P₀ + 1) ≤ 1 :=
    calc Real.exp (-P₀) * (P₀ + 1) ≤ Real.exp (-P₀) * Real.exp P₀ :=
          mul_le_mul_of_nonneg_left (Real.add_one_le_exp P₀) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [← div_eq_mul_inv, div_le_iff₀ hr]
  nlinarith [mul_le_mul_of_nonneg_right h2 hr.le]

/-- At a point `s > 0`, only the level points `t n ≥ s` contribute to
`∑ₙ e ^ (-n P₀) s ^ P₀ 1_{s ≤ t n}`, and for them `l e ^ (-n a) ≤ F(s)`. -/
private theorem tsum_indicator_Iic_le {t : ℤ → ℝ} {F : ℝ → ℝ} {a l P₀ : ℝ} (ha : 0 < a)
    (hl : 0 < l) (hP₀ : 0 < P₀) (hF : AntitoneOn F (Ioi 0)) (ht : ∀ n, 0 < t n)
    (hFt : ∀ n, F (t n) = l * Real.exp (-(n * a))) {s : ℝ} (hs : 0 < s) :
    ∑' n, (Iic (t n)).indicator
        (fun s ↦ ENNReal.ofReal (Real.exp (-(n * P₀))) * ENNReal.ofReal (s ^ P₀)) s ≤
      ENNReal.ofReal ((s ^ a * F s / l) ^ (P₀ / a) * (1 - Real.exp (-P₀))⁻¹) := by
  set g : ℤ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (Real.exp (-(n * P₀)))
  change ∑' n, (Iic (t n)).indicator (fun s ↦ g n * ENNReal.ofReal (s ^ P₀)) s ≤ _
  have heq (n : ℤ) : (Iic (t n)).indicator (fun s ↦ g n * ENNReal.ofReal (s ^ P₀)) s =
      ENNReal.ofReal (s ^ P₀) * {n | s ≤ t n}.indicator g n := by
    by_cases h : s ≤ t n <;> simp [indicator, h, mul_comm]
  have hle (n : ℤ) (hn : n ∈ {n | s ≤ t n}) : l * Real.exp (-(n * a)) ≤ F s := by
    have := hF hs (ht n) hn
    rwa [hFt] at this
  simp_rw [heq, ENNReal.tsum_mul_left]
  rcases le_or_gt (F s) 0 with hFs | hFs
  · have hempty : {n | s ≤ t n} = ∅ := eq_empty_iff_forall_notMem.2 fun n hn ↦ by
      nlinarith [hle n hn, mul_pos hl (Real.exp_pos (-(n * a)))]
    simp [hempty]
  · calc ENNReal.ofReal (s ^ P₀) * ∑' n, {n | s ≤ t n}.indicator g n
        ≤ ENNReal.ofReal (s ^ P₀) *
            ENNReal.ofReal ((F s / l) ^ (P₀ / a) * (1 - Real.exp (-P₀))⁻¹) := by
          gcongr
          exact tsum_indicator_ofReal_exp_le ha hP₀ (div_pos hFs hl)
            fun n hn ↦ (le_div_iff₀' hl).2 (hle n hn)
      _ = _ := by
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _), ← mul_assoc, mul_div_assoc,
            Real.mul_rpow (Real.rpow_nonneg hs.le _) (div_pos hFs hl).le,
            ← Real.rpow_mul hs.le, mul_div_cancel₀ _ ha.ne']

/-- **Summing over level points.** Let `F` be antitone on `(0, ∞)` and let `t n > 0`, `n ∈ ℤ`, be
points at which `F` takes the values `l e ^ (-n a)`. Then
`∑ₙ (t n e ^ (-n)) ^ P₀ ≤ 2 ^ P₀ ∫ (s ^ a F(s) / l) ^ (P₀ / a) ds / s`: each `t n ^ P₀` is an
integral over `(0, t n]`, and at a point `s` only the levels `l e ^ (-n a) ≤ F(s)` contribute. -/
private theorem tsum_ofReal_mul_exp_rpow_le {t : ℤ → ℝ} {F : ℝ → ℝ} {a l P₀ : ℝ} (ha : 0 < a)
    (hl : 0 < l) (hP₀ : 1 ≤ P₀) (hF : AntitoneOn F (Ioi 0)) (ht : ∀ n, 0 < t n)
    (hFt : ∀ n, F (t n) = l * Real.exp (-(n * a))) :
    ∑' n, ENNReal.ofReal (t n * Real.exp (-n)) ^ P₀ ≤
      ENNReal.ofReal (2 ^ P₀) * ∫⁻ s, ENNReal.ofReal ((s ^ a * F s / l) ^ (P₀ / a)) ∂multHaar := by
  have hP₀0 : 0 < P₀ := zero_lt_one.trans_le hP₀
  set g : ℤ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (Real.exp (-(n * P₀)))
  set D : ℝ := (1 - Real.exp (-P₀))⁻¹
  have hD : 0 ≤ D := inv_nonneg.2 (sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))).le
  -- `(t n e ^ (-n)) ^ P₀ = P₀ e ^ (-n P₀) ∫_{s ≤ t n} s ^ P₀ ds / s`
  have hterm (n : ℤ) : ENNReal.ofReal (t n * Real.exp (-n)) ^ P₀ = ENNReal.ofReal P₀ *
      ∫⁻ s, (Iic (t n)).indicator (fun s ↦ g n * ENNReal.ofReal (s ^ P₀)) s ∂multHaar := by
    rw [lintegral_indicator measurableSet_Iic, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_Iic_multHaar_rpow hP₀0 (ht n), ENNReal.ofReal_rpow_of_nonneg
        (mul_pos (ht n) (Real.exp_pos _)).le hP₀0.le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul hP₀0.le, Real.mul_rpow (ht n).le (Real.exp_pos _).le, ← Real.exp_mul]
    congr 1
    field_simp
  have hpt (s : ℝ) (hs : 0 < s) := tsum_indicator_Iic_le ha hl hP₀0 hF ht hFt hs
  calc ∑' n, ENNReal.ofReal (t n * Real.exp (-n)) ^ P₀
      = ENNReal.ofReal P₀ * ∫⁻ s, ∑' n,
          (Iic (t n)).indicator (fun s ↦ g n * ENNReal.ofReal (s ^ P₀)) s ∂multHaar := by
        simp_rw [hterm]
        rw [ENNReal.tsum_mul_left]
        exact congrArg _ (lintegral_tsum fun n ↦
          (Measurable.indicator (by fun_prop) measurableSet_Iic).aemeasurable).symm
    _ ≤ ENNReal.ofReal P₀ *
          ∫⁻ s, ENNReal.ofReal ((s ^ a * F s / l) ^ (P₀ / a) * D) ∂multHaar :=
        by
          gcongr ENNReal.ofReal P₀ * ?_
          exact lintegral_mono_ae (ae_pos_multHaar.mono hpt)
    _ = ENNReal.ofReal (P₀ * D) *
          ∫⁻ s, ENNReal.ofReal ((s ^ a * F s / l) ^ (P₀ / a)) ∂multHaar := by
        simp_rw [ENNReal.ofReal_mul' hD]
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
        ring
    _ ≤ _ := by
        rw [ENNReal.ofReal_mul hP₀0.le]
        gcongr
        rw [← ENNReal.ofReal_mul hP₀0.le]
        exact ENNReal.ofReal_le_ofReal (mul_inv_one_sub_exp_neg_le hP₀)

/-- **Level points.** If `k t / t` is continuous on `(0, ∞)`, antitone, tends to `∞` at `0` and
to `0` at `∞`, then for `l > 0` there are points `t n > 0`, `n ∈ ℤ`, increasing in `n`, with
`k (t n) / t n = l e ^ (-n (1 - θ))`. -/
private theorem exists_levels (hθ : θ < 1) {k : ℝ → ℝ} (hcont : ContinuousOn k (Ioi 0))
    (hanti : AntitoneOn (fun s ↦ k s / s) (Ioi 0))
    (h0 : Tendsto (fun s ↦ k s / s) (𝓝[>] 0) atTop) (hinf : Tendsto (fun s ↦ k s / s) atTop (𝓝 0))
    {l : ℝ} (hl : 0 < l) :
    ∃ t : ℤ → ℝ, (∀ n, 0 < t n) ∧ (∀ n, k (t n) / t n = l * Real.exp (-(n * (1 - θ)))) ∧
      ∀ n, t n ≤ t (n + 1) := by
  have hF : ContinuousOn (fun s ↦ k s / s) (Ioi 0) :=
    hcont.div continuousOn_id fun s hs ↦ (ne_of_gt hs)
  -- the intermediate value theorem on `[r, s]` with `k r / r ≥ y > k s / s`
  have hex (n : ℤ) : ∃ t, 0 < t ∧ k t / t = l * Real.exp (-(n * (1 - θ))) := by
    have hy : 0 < l * Real.exp (-(n * (1 - θ))) := by positivity
    obtain ⟨r, hyr, hr⟩ :=
      ((h0.eventually (eventually_ge_atTop _)).and self_mem_nhdsWithin).exists
    obtain ⟨s, hsy, hrs⟩ :=
      ((hinf.eventually (gt_mem_nhds hy)).and (eventually_gt_atTop r)).exists
    obtain ⟨t, ht, hkt⟩ := intermediate_value_Icc' hrs.le
      (hF.mono fun t ht ↦ lt_of_lt_of_le hr ht.1) ⟨hsy.le, hyr⟩
    exact ⟨t, lt_of_lt_of_le hr ht.1, hkt⟩
  choose t ht hkt using hex
  refine ⟨t, ht, hkt, fun n ↦ le_of_not_gt fun h ↦ ?_⟩
  -- the levels decrease strictly in `n`, while `k t / t` is antitone
  have hlt : l * Real.exp (-((n + 1 : ℤ) * (1 - θ))) < l * Real.exp (-(n * (1 - θ))) :=
    mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (by push_cast; nlinarith)) hl
  have := hanti (ht (n + 1)) (ht n) h.le
  simp only [hkt] at this
  linarith

variable {k : ℝ → ℝ} {c l : ℝ} {t : ℤ → ℝ} {a : ℤ → X₀} {b : ℤ → X₁}

/-- At a level point, the second part of a decomposition satisfies
`‖b n‖ ≤ c l e ^ (-n (1 - θ))`. -/
private theorem norm_le_of_levels (hc : 0 ≤ c) (hkK : ∀ s, 0 < s → C.kFunctional s x ≤ k s)
    (ht : ∀ n, 0 < t n) (hkt : ∀ n, k (t n) / t n = l * Real.exp (-(n * (1 - θ))))
    (hle : ∀ n, ‖a n‖ + t n * ‖b n‖ ≤ c * C.kFunctional (t n) x) (n : ℤ) :
    ‖b n‖ ≤ c * (l * Real.exp (-(n * (1 - θ)))) := by
  rw [← hkt n, mul_div_assoc', le_div_iff₀ (ht n)]
  nlinarith [hle n, norm_nonneg (a n), mul_le_mul_of_nonneg_left (hkK _ (ht n)) hc]

/-- The first weighted norm of the piece `a (n + 1) - a n` at a point of `[e ^ n, e ^ (n + 1))`. -/
private theorem rpow_neg_mul_norm_sub_le (hθ : θ ∈ Ioo 0 1) (hc : 0 ≤ c)
    (hkK : ∀ s, 0 < s → C.kFunctional s x ≤ k s) (ht : ∀ n, 0 < t n)
    (hkt : ∀ n, k (t n) / t n = l * Real.exp (-(n * (1 - θ)))) (htmono : ∀ n, t n ≤ t (n + 1))
    (hle : ∀ n, ‖a n‖ + t n * ‖b n‖ ≤ c * C.kFunctional (t n) x) {n : ℤ} {s : ℝ}
    (hs : s ∈ Ico (Real.exp n) (Real.exp (n + 1))) :
    s ^ (-θ) * ‖a (n + 1) - a n‖ ≤
      2 * c * l * Real.exp θ * (t (n + 1) * Real.exp (-((n + 1 : ℤ) : ℝ))) := by
  have ha (m : ℤ) : ‖a m‖ ≤ c * C.kFunctional (t m) x := by
    nlinarith [hle m, ht m, norm_nonneg (b m)]
  -- `K(t n) ≤ K(t (n + 1)) ≤ k (t (n + 1)) = l e ^ (-(n + 1) (1 - θ)) t (n + 1)`
  have hK : C.kFunctional (t n) x ≤ C.kFunctional (t (n + 1)) x :=
    kFunctional_mono (ht n).le (htmono n) x
  have hk : k (t (n + 1)) = l * Real.exp (-((n + 1 : ℤ) * (1 - θ))) * t (n + 1) := by
    rw [← hkt, div_mul_cancel₀ _ (ht _).ne']
  have hsθ : s ^ (-θ) ≤ Real.exp (-(n * θ)) :=
    calc s ^ (-θ) ≤ Real.exp n ^ (-θ) :=
          Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) hs.1 (by linarith [hθ.1])
      _ = _ := by rw [← Real.exp_mul]; ring_nf
  have hnorm : ‖a (n + 1) - a n‖ ≤ 2 * c * k (t (n + 1)) :=
    calc ‖a (n + 1) - a n‖ ≤ ‖a (n + 1)‖ + ‖a n‖ := norm_sub_le _ _
      _ ≤ 2 * c * k (t (n + 1)) := by
          nlinarith [ha (n + 1), ha n, mul_le_mul_of_nonneg_left hK hc,
            mul_le_mul_of_nonneg_left (hkK _ (ht (n + 1))) hc]
  have hexp : Real.exp (-(n * θ)) * Real.exp (-((n + 1 : ℤ) * (1 - θ))) =
      Real.exp θ * Real.exp (-((n + 1 : ℤ) : ℝ)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    push_cast
    ring_nf
  calc s ^ (-θ) * ‖a (n + 1) - a n‖ ≤ Real.exp (-(n * θ)) * (2 * c * k (t (n + 1))) :=
        mul_le_mul hsθ hnorm (norm_nonneg _) (Real.exp_pos _).le
    _ = _ := by
        rw [hk]
        linear_combination (2 * c * l * t (n + 1)) * hexp

/-- The second weighted norm of the piece `b n - b (n + 1)` at a point of `[e ^ n, e ^ (n + 1))`. -/
private theorem rpow_one_sub_mul_norm_sub_le (hθ : θ ∈ Ioo 0 1) (hc : 0 ≤ c)
    (hkK : ∀ s, 0 < s → C.kFunctional s x ≤ k s) (ht : ∀ n, 0 < t n)
    (hkt : ∀ n, k (t n) / t n = l * Real.exp (-(n * (1 - θ))))
    (hle : ∀ n, ‖a n‖ + t n * ‖b n‖ ≤ c * C.kFunctional (t n) x) {n : ℤ} {s : ℝ}
    (hs : s ∈ Ico (Real.exp n) (Real.exp (n + 1))) :
    s ^ (1 - θ) * ‖b n - b (n + 1)‖ ≤ c * l * (Real.exp (1 - θ) + 1) := by
  have hs0 : 0 < s := (Real.exp_pos _).trans_le hs.1
  have hb := norm_le_of_levels hc hkK ht hkt hle
  have hsθ : s ^ (1 - θ) ≤ Real.exp ((n + 1) * (1 - θ)) := by
    rw [Real.exp_mul]
    exact Real.rpow_le_rpow hs0.le hs.2.le (by linarith [hθ.2])
  have hexp₀ : Real.exp ((n + 1) * (1 - θ)) * Real.exp (-(n * (1 - θ))) = Real.exp (1 - θ) := by
    rw [← Real.exp_add]
    ring_nf
  have hexp₁ : Real.exp ((n + 1) * (1 - θ)) * Real.exp (-((n + 1 : ℤ) * (1 - θ))) = 1 := by
    rw [← Real.exp_add]
    push_cast
    simp
  calc s ^ (1 - θ) * ‖b n - b (n + 1)‖ ≤ Real.exp ((n + 1) * (1 - θ)) *
        (c * (l * Real.exp (-(n * (1 - θ)))) +
          c * (l * Real.exp (-((n + 1 : ℤ) * (1 - θ))))) :=
        mul_le_mul hsθ ((norm_sub_le _ _).trans (add_le_add (hb n) (hb (n + 1))))
          (norm_nonneg _) (Real.exp_pos _).le
    _ = _ := by linear_combination (c * l) * hexp₀ + (c * l) * hexp₁

/-- The decompositions at the level points telescope: `aₙ → x` in the sum space as `n → ∞`, since
`bₙ → 0` in `X₁`, and `aₙ → 0` as `n → -∞`, since then `t n → 0` and `k (t n) → 0`. -/
private theorem tendsto_fstToSum_of_levels (hθ : θ ∈ Ioo 0 1) (hc : 0 ≤ c) (hl : 0 < l)
    (hkK : ∀ s, 0 < s → C.kFunctional s x ≤ k s) (hanti : AntitoneOn (fun s ↦ k s / s) (Ioi 0))
    (hk0 : Tendsto k (𝓝[>] 0) (𝓝 0)) (ht : ∀ n, 0 < t n)
    (hkt : ∀ n, k (t n) / t n = l * Real.exp (-(n * (1 - θ))))
    (hab : ∀ n, C.fstToSum (a n) + C.sndToSum (b n) = x)
    (hle : ∀ n, ‖a n‖ + t n * ‖b n‖ ≤ c * C.kFunctional (t n) x) :
    Tendsto (fun N : ℕ ↦ C.fstToSum (a N)) atTop (𝓝 x) ∧
      Tendsto (fun N : ℕ ↦ C.fstToSum (a (-N))) atTop (𝓝 0) := by
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ.2
  have hlin : Tendsto (fun N : ℕ ↦ (N : ℝ) * (1 - θ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const h1θ
  constructor
  · rw [← tendsto_sub_nhds_zero_iff]
    refine squeeze_zero_norm (a := fun N : ℕ ↦ c * (l * Real.exp (-(N * (1 - θ)))))
      (fun N ↦ ?_) ?_
    · have hb : ‖C.fstToSum (a N) - x‖ ≤ ‖b N‖ := by
        rw [← hab N, sub_add_cancel_left, norm_neg]
        exact C.norm_sndToSum_le _
      exact_mod_cast hb.trans (norm_le_of_levels hc hkK ht hkt hle N)
    · simpa using ((Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin).const_mul l).const_mul c
  · -- `t (-N) → 0`: the levels `l e ^ (N (1 - θ))` exceed `k ε / ε`, and `k t / t` is antitone
    have htend : Tendsto (fun N : ℕ ↦ t (-N)) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨tendsto_order.2 ⟨fun y hy ↦
        Eventually.of_forall fun N ↦ hy.trans (ht _), fun ε hε ↦ ?_⟩,
        Eventually.of_forall fun N ↦ ht _⟩
      filter_upwards [((Real.tendsto_exp_atTop.comp hlin).const_mul_atTop hl).eventually_gt_atTop
        (k ε / ε)] with N hN
      by_contra! h
      have := hanti hε (ht _) h
      simp only [hkt] at this
      push_cast at this
      simp only [Function.comp_apply, neg_mul, neg_neg] at this hN
      linarith
    refine squeeze_zero_norm (a := fun N : ℕ ↦ c * k (t (-N))) (fun N ↦ ?_) ?_
    · calc ‖C.fstToSum (a (-N))‖ ≤ ‖a (-N)‖ := C.norm_fstToSum_le _
        _ ≤ c * C.kFunctional (t (-N)) x := by nlinarith [hle (-N), ht (-N), norm_nonneg (b (-N))]
        _ ≤ c * k (t (-N)) := mul_le_mul_of_nonneg_left (hkK _ (ht _)) hc
    · simpa using (hk0.comp htend).const_mul c

omit [ContinuousAdd V] in
/-- A first weighted norm bounded at each `s > 0` by `B τ(⌊log s⌋ + 1)` is at most `2 B` when
`∑ τ ^ p₀ ≤ 2 ^ p₀`. -/
private theorem meanENormFst_le_of_le_floor_log (hp₀ : 1 ≤ p₀) (hp₀_top : p₀ ≠ ∞)
    {u : ℝ → C.inter} (hmeas : AEStronglyMeasurable u multHaar) {τ : ℤ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hu : ∀ s, 0 < s → s ^ (-θ) * ‖C.interFst (u s)‖ ≤ B * τ (⌊Real.log s⌋ + 1))
    (hτ : ∑' m, ENNReal.ofReal (τ m) ^ p₀.toReal ≤ ENNReal.ofReal (2 ^ p₀.toReal)) :
    C.meanENormFst θ p₀ u ≤ ENNReal.ofReal (2 * B) := by
  have hp₀0 : p₀ ≠ 0 := (zero_lt_one.trans_le hp₀).ne'
  have hP : 0 < p₀.toReal := ENNReal.toReal_pos hp₀0 hp₀_top
  rw [meanENormFst_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀0 hp₀_top
    (aestronglyMeasurable_rpow_mul_norm_interFst hmeas _)]
  calc (∫⁻ s, ‖s ^ (-θ) * ‖C.interFst (u s)‖‖ₑ ^ p₀.toReal ∂multHaar) ^ (1 / p₀.toReal)
      ≤ (∫⁻ s, ENNReal.ofReal (B * τ (⌊Real.log s⌋ + 1)) ^ p₀.toReal ∂multHaar) ^
          (1 / p₀.toReal) := by
        refine ENNReal.rpow_le_rpow (lintegral_mono_ae (ae_pos_multHaar.mono fun s hs ↦ ?_))
          (by positivity)
        rw [Real.eNorm_eq_ofReal (mul_nonneg (Real.rpow_nonneg hs.le _) (norm_nonneg _))]
        exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hu s hs)) hP.le
    _ = (∑' n : ℤ, ENNReal.ofReal (B * τ (n + 1)) ^ p₀.toReal) ^ (1 / p₀.toReal) := by
        rw [lintegral_multHaar_comp_floor_log fun n ↦ ENNReal.ofReal (B * τ (n + 1)) ^ p₀.toReal]
    _ = (ENNReal.ofReal B ^ p₀.toReal * ∑' m, ENNReal.ofReal (τ m) ^ p₀.toReal) ^
          (1 / p₀.toReal) := by
        rw [← (Equiv.addRight (1 : ℤ)).tsum_eq fun m ↦ ENNReal.ofReal (τ m) ^ p₀.toReal,
          ← ENNReal.tsum_mul_left]
        refine congrArg (· ^ (1 / p₀.toReal)) (tsum_congr fun n ↦ ?_)
        rw [ENNReal.ofReal_mul hB, ENNReal.mul_rpow_of_nonneg _ _ hP.le, Equiv.coe_addRight]
    _ ≤ (ENNReal.ofReal B ^ p₀.toReal * ENNReal.ofReal (2 ^ p₀.toReal)) ^ (1 / p₀.toReal) := by
        gcongr
    _ = ENNReal.ofReal (2 * B) := by
        rw [ENNReal.ofReal_rpow_of_nonneg hB hP.le,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hB _), ← Real.mul_rpow hB zero_le_two,
          ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (mul_nonneg hB zero_le_two) _)
            (by positivity), ← Real.rpow_mul (mul_nonneg hB zero_le_two),
          mul_one_div_cancel hP.ne', Real.rpow_one, mul_comm]

/-- From `1 / p = (1 - θ) / p₀` with `1 ≤ p₀ < ∞`: `p = p₀ / (1 - θ)`. -/
private theorem eq_ofReal_div_of_inv_eq (hθ : θ ∈ Ioo 0 1) (hp₀ : 1 ≤ p₀) (hp₀_top : p₀ ≠ ∞)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹) : p = ENNReal.ofReal (p₀.toReal / (1 - θ)) := by
  have hP₀ : 0 < p₀.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp₀).ne' hp₀_top
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ.2
  have hp₀eq : p₀ = ENNReal.ofReal p₀.toReal := (ENNReal.ofReal_toReal hp₀_top).symm
  rw [hp₀eq, ← ENNReal.ofReal_inv_of_pos hP₀, ← ENNReal.ofReal_mul h1θ.le] at hp
  rw [← inv_inv p, hp, ← ENNReal.ofReal_inv_of_pos (by positivity)]
  congr 1
  field_simp

/-- From `1 / p = (1 - θ) / p₀` with `1 ≤ p₀ < ∞`: `1 ≤ p < ∞`. -/
private theorem one_le_and_ne_top_of_inv_eq (hθ : θ ∈ Ioo 0 1) (hp₀ : 1 ≤ p₀)
    (hp₀_top : p₀ ≠ ∞) (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹) : 1 ≤ p ∧ p ≠ ∞ := by
  have hpP := eq_ofReal_div_of_inv_eq hθ hp₀ hp₀_top hp
  refine ⟨?_, hpP ▸ ENNReal.ofReal_ne_top⟩
  rw [hpP, ENNReal.one_le_ofReal, le_div_iff₀ (sub_pos.2 hθ.2)]
  nlinarith [hθ.1, ENNReal.toReal_mono hp₀_top hp₀, ENNReal.toReal_one]

/-- If `‖t ^ (-θ) k t‖_{L^p(dt / t)} ≤ l`, then `∫ (t ^ (1 - θ) (k t / t) / l) ^ p dt / t ≤ 1`. -/
private theorem lintegral_le_one_of_eLpNorm_le (hθ : θ ∈ Ioo 0 1) (hp₀ : 1 ≤ p₀)
    (hp₀_top : p₀ ≠ ∞) (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹) (hk : ∀ s, 0 < s → 0 ≤ k s)
    (hkmeas : AEStronglyMeasurable (fun s ↦ s ^ (-θ) * k s) multHaar) (hl : 0 < l)
    (hN : eLpNorm (fun s ↦ s ^ (-θ) * k s) p multHaar ≤ ENNReal.ofReal l) :
    ∫⁻ s, ENNReal.ofReal ((s ^ (1 - θ) * (k s / s) / l) ^ (p₀.toReal / (1 - θ))) ∂multHaar ≤ 1 := by
  set P := p₀.toReal / (1 - θ)
  have hP : 0 < P :=
    div_pos (ENNReal.toReal_pos (zero_lt_one.trans_le hp₀).ne' hp₀_top) (sub_pos.2 hθ.2)
  have hlP : 0 < l ^ P := Real.rpow_pos_of_pos hl P
  rw [eq_ofReal_div_of_inv_eq hθ hp₀ hp₀_top hp, eLpNorm_eq_lintegral_rpow_eNorm_toReal
    (ENNReal.ofReal_pos.2 hP).ne' ENNReal.ofReal_ne_top hkmeas, ENNReal.toReal_ofReal hP.le] at hN
  -- `∫ ‖t ^ (-θ) k t‖ ^ P ≤ l ^ P`
  have h1 : ∫⁻ s, ‖s ^ (-θ) * k s‖ₑ ^ P ∂multHaar ≤ ENNReal.ofReal (l ^ P) := by
    have := ENNReal.rpow_le_rpow hN hP.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hP.ne', ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg hl.le hP.le] at this
  calc ∫⁻ s, ENNReal.ofReal ((s ^ (1 - θ) * (k s / s) / l) ^ P) ∂multHaar
      = ∫⁻ s, ‖s ^ (-θ) * k s‖ₑ ^ P * ENNReal.ofReal (l ^ P)⁻¹ ∂multHaar := by
        refine lintegral_congr_ae (ae_pos_multHaar.mono fun s hs ↦ ?_)
        have hy : 0 ≤ s ^ (-θ) * k s := mul_nonneg (Real.rpow_nonneg hs.le _) (hk s hs)
        have hid : s ^ (1 - θ) * (k s / s) = s ^ (-θ) * k s := by
          rw [Real.rpow_sub hs, Real.rpow_one, Real.rpow_neg hs.le]
          field_simp
        dsimp only
        rw [hid, Real.eNorm_eq_ofReal hy, ENNReal.ofReal_rpow_of_nonneg hy hP.le,
          Real.div_rpow hy hl.le, div_eq_mul_inv, ENNReal.ofReal_mul (Real.rpow_nonneg hy _)]
    _ = (∫⁻ s, ‖s ^ (-θ) * k s‖ₑ ^ P ∂multHaar) * ENNReal.ofReal (l ^ P)⁻¹ :=
        lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (l ^ P) * ENNReal.ofReal (l ^ P)⁻¹ := by gcongr
    _ = 1 := by
        rw [← ENNReal.ofReal_mul hlP.le, mul_inv_cancel₀ hlP.ne', ENNReal.ofReal_one]

/-- The weight `ψ(t) = (t ^ (θ - 1) min t⁻¹ 1) ^ (1 / 2)`. It is antitone on `(0, ∞)`, tends to
`∞` at `0` and to `0` at `∞`, and `t ^ (-θ) t ψ(t) = (t ^ (-θ) min 1 t) ^ (1 / 2)` lies in every
`L^p(dt / t)`. Adding a small multiple of `t ψ(t)` to the `K`-functional makes `k t / t` take
every positive value. -/
private def levelWeight (θ t : ℝ) : ℝ :=
  (t ^ (θ - 1) * min t⁻¹ 1) ^ (2⁻¹ : ℝ)

private theorem levelWeight_nonneg {t : ℝ} (ht : 0 < t) : 0 ≤ levelWeight θ t :=
  Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _) (le_min (inv_nonneg.2 ht.le)
    zero_le_one)) _

private theorem antitoneOn_levelWeight (hθ : θ ≤ 1) : AntitoneOn (levelWeight θ) (Ioi 0) := by
  intro r (hr : 0 < r) t (ht : 0 < t) hrt
  exact Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg ht.le _)
      (le_min (inv_nonneg.2 ht.le) zero_le_one))
    (mul_le_mul (Real.rpow_le_rpow_of_nonpos hr hrt (by linarith))
      (min_le_min_right 1 (inv_anti₀ hr hrt)) (le_min (inv_nonneg.2 ht.le) zero_le_one)
      (Real.rpow_nonneg hr.le _)) (by norm_num)

private theorem continuousOn_levelWeight : ContinuousOn (levelWeight θ) (Ioi 0) := by
  have hinv : ContinuousOn (fun t : ℝ ↦ t⁻¹) (Ioi 0) :=
    continuousOn_inv₀.mono (subset_compl_singleton_iff.2 (lt_irrefl (0 : ℝ)))
  exact ((continuousOn_id.rpow_const fun t ht ↦ Or.inl (ne_of_gt ht)).mul
    (continuous_min.comp_continuousOn (hinv.prodMk continuousOn_const))).rpow_const
    fun _ _ ↦ Or.inr (by norm_num)

private theorem tendsto_levelWeight_nhdsGT_zero (hθ : θ < 1) :
    Tendsto (levelWeight θ) (𝓝[>] 0) atTop := by
  -- on `(0, 1)`, `ψ(t) = t ^ ((θ - 1) / 2)`
  have h : (fun t : ℝ ↦ t ^ ((θ - 1) / 2)) =ᶠ[𝓝[>] 0] levelWeight θ := by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    rw [levelWeight, min_eq_right ((one_le_inv₀ ht.1).2 ht.2.le), mul_one,
      ← Real.rpow_mul ht.1.le]
    ring_nf
  exact (tendsto_rpow_neg_nhdsGT_zero (by linarith)).congr' h

private theorem tendsto_levelWeight_atTop (hθ : θ < 1) : Tendsto (levelWeight θ) atTop (𝓝 0) := by
  -- `ψ(t) ≤ t ^ (-(1 - θ) / 2)`
  refine squeeze_zero' ((eventually_gt_atTop 0).mono fun t ht ↦ levelWeight_nonneg ht)
    ((eventually_gt_atTop 0).mono fun t ht ↦ ?_)
    (tendsto_rpow_neg_atTop (by linarith : 0 < (1 - θ) / 2))
  rw [levelWeight, show -((1 - θ) / 2) = (θ - 1) * 2⁻¹ by ring, Real.rpow_mul ht.le]
  exact Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg ht.le _)
      (le_min (inv_nonneg.2 ht.le) zero_le_one))
    (mul_le_of_le_one_right (Real.rpow_nonneg ht.le _) (min_le_right _ _)) (by norm_num)

private theorem tendsto_mul_levelWeight_nhdsGT_zero (hθ : 0 < θ) :
    Tendsto (fun t ↦ t * levelWeight θ t) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun t : ℝ ↦ t ^ (θ / 2)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow (by positivity : θ / 2 ≠ 0)] using
      ((Real.continuousAt_rpow_const 0 (θ / 2) (Or.inr (by positivity))).tendsto).mono_left
        nhdsWithin_le_nhds
  -- `t ψ(t) ≤ t (t ^ (θ - 1) t⁻¹) ^ (1 / 2) = t ^ (θ / 2)`
  refine squeeze_zero' (eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) ↦
    mul_nonneg ht.le (levelWeight_nonneg ht)) (eventually_mem_nhdsWithin.mono fun t ht ↦ ?_) h
  have ht : 0 < t := ht
  calc t * levelWeight θ t ≤ t * (t ^ (θ - 1) * t⁻¹) ^ (2⁻¹ : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg ht.le _)
          (le_min (inv_nonneg.2 ht.le) zero_le_one)) (mul_le_mul_of_nonneg_left
            (min_le_left _ _) (Real.rpow_nonneg ht.le _)) (by norm_num)) ht.le
    _ = t ^ (1 : ℝ) * t ^ ((θ - 2) * 2⁻¹) := by
        rw [Real.rpow_one, Real.rpow_mul ht.le, ← Real.rpow_neg_one t, ← Real.rpow_add ht]
        ring_nf
    _ = t ^ (θ / 2) := by
        rw [← Real.rpow_add ht]
        ring_nf

/-- `t ^ (-θ) (t ψ(t)) = (t ^ (-θ) min 1 t) ^ (1 / 2)` for `t > 0`. -/
private theorem rpow_neg_mul_mul_levelWeight {t : ℝ} (ht : 0 < t) :
    t ^ (-θ) * (t * levelWeight θ t) = (t ^ (-θ) * min 1 t) ^ (2⁻¹ : ℝ) := by
  have key (y z : ℝ) (hy : 0 ≤ y) (hz : 0 ≤ z) :
      y * z ^ (2⁻¹ : ℝ) = (y ^ (2 : ℝ) * z) ^ (2⁻¹ : ℝ) := by
    rw [Real.mul_rpow (Real.rpow_nonneg hy _) hz, ← Real.rpow_mul hy,
      mul_inv_cancel₀ two_ne_zero, Real.rpow_one]
  have e1 : t ^ (-θ) * t = t ^ (1 - θ) := by
    rw [show 1 - θ = -θ + 1 by ring, Real.rpow_add ht, Real.rpow_one]
  have e2 : t * min t⁻¹ 1 = min 1 t := by
    rw [mul_min_of_nonneg _ _ ht.le, mul_inv_cancel₀ ht.ne', mul_one]
  have e3 : (t ^ (1 - θ)) ^ (2 : ℝ) * t ^ (θ - 1) = t ^ (1 - θ) := by
    rw [← Real.rpow_mul ht.le, ← Real.rpow_add ht]
    ring_nf
  have hm : 0 ≤ t ^ (θ - 1) * min t⁻¹ 1 :=
    mul_nonneg (Real.rpow_nonneg ht.le _) (le_min (inv_nonneg.2 ht.le) zero_le_one)
  rw [levelWeight, ← mul_assoc, e1, key _ _ (Real.rpow_nonneg ht.le _) hm]
  congr 1
  rw [← mul_assoc, e3, ← e2, ← mul_assoc, e1]

private theorem eLpNorm_rpow_neg_mul_mul_levelWeight_lt_top (hθ : θ ∈ Ioo 0 1) (q : ℝ≥0∞) :
    eLpNorm (fun t ↦ t ^ (-θ) * (t * levelWeight θ t)) q multHaar < ⊤ := by
  have hf : AEStronglyMeasurable (fun t : ℝ ↦ t ^ (-θ) * min 1 t) multHaar :=
    ((measurable_id.pow_const _).mul (measurable_const.min measurable_id)).aestronglyMeasurable
  have hae : (fun t ↦ t ^ (-θ) * (t * levelWeight θ t)) =ᵐ[multHaar]
      fun t ↦ ‖t ^ (-θ) * min 1 t‖ ^ (2⁻¹ : ℝ) := ae_pos_multHaar.mono fun t (ht : 0 < t) ↦ by
    dsimp only
    rw [rpow_neg_mul_mul_levelWeight ht, Real.norm_of_nonneg
      (mul_nonneg (Real.rpow_nonneg ht.le _) (le_min zero_le_one ht.le))]
  rw [eLpNorm_congr_ae hae, eLpNorm_norm_rpow _ hf (by norm_num), ← kMethodConst_def]
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (kMethodConst_lt_top hθ _).ne

/-- Minkowski's inequality for the majorant `K(t, x) + κ t ψ(t)` of the `K`-functional. -/
private theorem eLpNorm_rpow_neg_mul_add_le (hθ : θ ∈ Ioo 0 1) (hp1 : 1 ≤ p)
    (hx : C.kMethodENorm θ p x ≠ ⊤) {κ : ℝ} (hκ : 0 ≤ κ) :
    eLpNorm (fun s ↦ s ^ (-θ) * (C.kFunctional s x + κ * (s * levelWeight θ s))) p multHaar ≤
      ENNReal.ofReal ((C.kMethodENorm θ p x).toReal + κ *
        (eLpNorm (fun t ↦ t ^ (-θ) * (t * levelWeight θ t)) p multHaar).toReal) := by
  have hfun : (fun s ↦ s ^ (-θ) * (C.kFunctional s x + κ * (s * levelWeight θ s))) =
      (fun s ↦ s ^ (-θ) * C.kFunctional s x) + κ • fun s ↦ s ^ (-θ) * (s * levelWeight θ s) := by
    ext s
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hfun]
  refine (eLpNorm_add_le hp1).trans_eq ?_
  rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hκ, ← kMethodENorm_def,
    ENNReal.ofReal_add ENNReal.toReal_nonneg (mul_nonneg hκ ENNReal.toReal_nonneg),
    ENNReal.ofReal_mul hκ, ENNReal.ofReal_toReal hx,
    ENNReal.ofReal_toReal (eLpNorm_rpow_neg_mul_mul_levelWeight_lt_top hθ p).ne]

end InfiniteExponent

variable [NormedAlgebra ℝ 𝕜] [NormedSpace ℝ X₀] [IsScalarTower ℝ 𝕜 X₀] [NormedSpace ℝ X₁]
  [IsScalarTower ℝ 𝕜 X₁] [T1Space V]

/-- **Telescoping mean representations.** If the values `v n` of an intersection-valued sequence
are the increments `A (n + 1) - A n` of a sequence in the sum space tending to `x` at `+∞` and to
`0` at `-∞`, then the function equal to `v n` on `[e ^ n, e ^ (n + 1))` represents `x`, provided it
is integrable in the sum space. -/
private theorem isMeanRepresentation_comp_floor_log [CompleteSpace C.SumSpace]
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
    Set.disjoint_left.2 fun t hm hn ↦
      hmn (((Real.floor_log_eq_iff_mem_Ico (hpos m hm) m).2 hm).symm.trans
        ((Real.floor_log_eq_iff_mem_Ico (hpos n hn) n).2 hn))
  -- each interval has mass one, and the representation is constant there
  have hmass (n : ℤ) : multHaar.real (s n) = 1 := by
    rw [measureReal_def, multHaar_Ico (Real.exp_pos _) (Real.exp_le_exp.2 (by linarith)),
      Real.log_exp, Real.log_exp, add_sub_cancel_left, ENNReal.ofReal_one, ENNReal.toReal_one]
  have hset (n : ℤ) : ∫ t in s n, C.fstToSum (C.interFst (v ⌊Real.log t⌋)) ∂multHaar =
      A (n + 1) - A n := by
    have hcongr : Set.EqOn (fun t ↦ C.fstToSum (C.interFst (v ⌊Real.log t⌋)))
        (fun _ ↦ C.fstToSum (C.interFst (v n))) (s n) := fun t ht ↦ by
      simp only [(Real.floor_log_eq_iff_mem_Ico (hpos n ht) n).2 ht]
    rw [setIntegral_congr_fun measurableSet_Ico hcongr, setIntegral_const, hmass, one_smul, hv]
  have hunion : multHaar.restrict (⋃ n, s n) = multHaar :=
    Measure.restrict_eq_self_of_ae_mem (ae_pos_multHaar.mono fun t ht ↦
      mem_iUnion.2 ⟨_, (Real.floor_log_eq_iff_mem_Ico ht _).1 rfl⟩)
  have hsum : HasSum (fun n ↦ A (n + 1) - A n)
      (∫ t, C.fstToSum (C.interFst (v ⌊Real.log t⌋)) ∂multHaar) := by
    have h := hasSum_integral_iUnion (fun n ↦ measurableSet_Ico) hdisj hint.integrableOn
    rw [hunion] at h
    convert h using 1
    exact (funext hset).symm
  -- the symmetric partial sums telescope to `A N - A (-N)`
  have hpartial (N : ℕ) : ∑ k ∈ Finset.range N, ((A ((k : ℤ) + 1) - A k) +
      (A (-((k : ℤ) + 1) + 1) - A (-((k : ℤ) + 1)))) = A N - A (-N) := by
    have hidx (k : ℤ) : -(k + 1) + 1 = -k := by ring
    have h := Finset.sum_range_sub (fun k : ℕ ↦ A k - A (-(k : ℤ))) N
    simp only [Nat.cast_zero, neg_zero, sub_self, sub_zero, Nat.cast_add, Nat.cast_one] at h
    rw [← h]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hidx]
    abel
  have hlim := hsum.nat_add_neg_add_one.tendsto_sum_nat
  simp only [hpartial] at hlim
  exact tendsto_nhds_unique hlim (by simpa using hA.sub hA')

/-- The bound `secondMean θ p p x ≤ c (1 + e) ‖x‖_{θ,p}` for every `c > 1`. -/
private theorem secondMean_le_mul_kMethodENorm_of_one_lt [CompleteSpace C.SumSpace]
    (hθ : θ ∈ Ioo 0 1) (hp : 1 ≤ p) (hx : C.kMethodENorm θ p x < ⊤) {c : ℝ} (hc : 1 < c) :
    C.secondMean θ p p x ≤ ENNReal.ofReal (c * (1 + Real.exp 1)) * C.kMethodENorm θ p x := by
  -- near-optimal decompositions `x = aₙ + bₙ` for `K(e ^ n, x)`, `n ∈ ℤ`
  obtain ⟨a₀, a₁, ha, hle₀⟩ := exists_decomposition_le_mul hc x
  set a : ℤ → X₀ := fun n ↦ a₀ (Real.exp n)
  set b : ℤ → X₁ := fun n ↦ a₁ (Real.exp n)
  have hab (n : ℤ) : C.fstToSum (a n) + C.sndToSum (b n) = x := ha _ (Real.exp_pos n)
  have hle (n : ℤ) : ‖a n‖ + Real.exp n * ‖b n‖ ≤ c * C.kFunctional (Real.exp n) x :=
    hle₀ _ (Real.exp_pos n)
  -- the pieces `aₙ₊₁ - aₙ = bₙ - bₙ₊₁` of the intersection
  have hmem (n : ℤ) : (a (n + 1) - a n, b n - b (n + 1)) ∈ C.inter := by
    have h (m : ℤ) : C.embed₀ (a m) = C.sumSpaceEmbed x - C.embed₁ (b m) := by
      rw [← hab m]; simp
    simp only [mem_inter_iff, map_sub, h]
    abel
  set v : ℤ → C.inter := fun n ↦ ⟨_, hmem n⟩
  set u : ℝ → C.inter := fun t ↦ v ⌊Real.log t⌋
  have hc0 : 0 ≤ c := zero_le_one.trans hc.le
  have hpt (t : ℝ) (ht : 0 < t) := norm_sub_le_of_floor_log hc0 hle ht
  have hmeas : AEStronglyMeasurable u multHaar :=
    ((StronglyMeasurable.of_discrete (f := v)).comp_measurable
      Real.measurable_log.floor).aestronglyMeasurable
  have h₀ :
      C.meanENormFst θ p u ≤ ENNReal.ofReal (c * (1 + Real.exp 1)) * C.kMethodENorm θ p x := by
    rw [meanENormFst_def]
    refine eLpNorm_le_ofReal_mul_kMethodENorm
      (aestronglyMeasurable_rpow_mul_norm_interFst hmeas _) fun t ht ↦ ?_
    rw [Real.norm_of_nonneg (by positivity)]
    have := mul_le_mul_of_nonneg_left (hpt t ht).1 (Real.rpow_nonneg ht.le (-θ))
    simp only [u, v, interFst_apply]
    linarith
  have h₁ :
      C.meanENormSnd θ p u ≤ ENNReal.ofReal (c * (1 + Real.exp 1)) * C.kMethodENorm θ p x := by
    rw [meanENormSnd_def]
    refine eLpNorm_le_ofReal_mul_kMethodENorm
      (aestronglyMeasurable_rpow_mul_norm_interSnd hmeas _) fun t ht ↦ ?_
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

variable [CompleteSpace C.SumSpace]

/-- **The diagonal second mean is dominated by the `K`-method norm.** For a compatible couple in
a T₁ ambient space with complete sum space, `0 < θ < 1` and `1 ≤ p ≤ ∞`,
`secondMean θ p p x ≤ (1 + e) ‖x‖_{θ,p}` for every element `x` of the sum space; the right side
is infinite unless `x ∈ (X₀, X₁)_{θ,p}`. -/
theorem secondMean_le_one_add_exp_one_mul_kMethodENorm (hθ : θ ∈ Ioo 0 1) (hp : 1 ≤ p)
    (x : C.SumSpace) :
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
    secondMean_le_mul_kMethodENorm_of_one_lt hθ hp (lt_top_iff_ne_top.2 hx) hc)

/-- For a compatible couple in a T₁ ambient space with complete sum space, `0 < θ < 1` and
`1 ≤ p ≤ ∞`, every element of the real interpolation space `(X₀, X₁)_{θ,p}` has finite diagonal
second mean. -/
theorem secondMean_lt_top_of_mem_kMethod (hθ : θ ∈ Ioo 0 1) (hp : 1 ≤ p)
    (hx : x ∈ C.kMethod θ p) : C.secondMean θ p p x < ⊤ :=
  (secondMean_le_one_add_exp_one_mul_kMethodENorm hθ hp x).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (mem_kMethod_iff.1 hx))

/-! ### An infinite second exponent: the construction -/

section InfiniteExponent

variable {p₀ : ℝ≥0∞} {k : ℝ → ℝ} {c l : ℝ} {t : ℤ → ℝ} {a : ℤ → X₀} {b : ℤ → X₁}

/-- **The construction.** Near-optimal decompositions at level points of `k t / t` give a mean
representation, piecewise constant on the intervals `[e ^ n, e ^ (n + 1))`, whose weighted norms
with the exponents `p₀` and `∞` are at most `4 e c l`. -/
private theorem secondMean_top_le_of_levels (hθ : θ ∈ Ioo 0 1)
    (hp₀ : 1 ≤ p₀) (hp₀_top : p₀ ≠ ∞) (hc : 0 ≤ c) (hl : 0 < l)
    (hkK : ∀ s, 0 < s → C.kFunctional s x ≤ k s) (hanti : AntitoneOn (fun s ↦ k s / s) (Ioi 0))
    (hk0 : Tendsto k (𝓝[>] 0) (𝓝 0))
    (hI : ∫⁻ s, ENNReal.ofReal ((s ^ (1 - θ) * (k s / s) / l) ^ (p₀.toReal / (1 - θ)))
      ∂multHaar ≤ 1)
    (ht : ∀ n, 0 < t n) (hkt : ∀ n, k (t n) / t n = l * Real.exp (-(n * (1 - θ))))
    (htmono : ∀ n, t n ≤ t (n + 1)) (hab : ∀ n, C.fstToSum (a n) + C.sndToSum (b n) = x)
    (hle : ∀ n, ‖a n‖ + t n * ‖b n‖ ≤ c * C.kFunctional (t n) x) :
    C.secondMean θ p₀ ∞ x ≤ ENNReal.ofReal (4 * Real.exp 1 * c * l) := by
  -- the pieces `a (n + 1) - a n = b n - b (n + 1)` of the intersection
  have hmem (n : ℤ) : (a (n + 1) - a n, b n - b (n + 1)) ∈ C.inter := by
    have h (m : ℤ) : C.embed₀ (a m) = C.sumSpaceEmbed x - C.embed₁ (b m) := by
      rw [← hab m]; simp
    simp only [mem_inter_iff, map_sub, h]
    abel
  set v : ℤ → C.inter := fun n ↦ ⟨_, hmem n⟩
  set u : ℝ → C.inter := fun s ↦ v ⌊Real.log s⌋
  have hmeas : AEStronglyMeasurable u multHaar :=
    ((StronglyMeasurable.of_discrete (f := v)).comp_measurable
      Real.measurable_log.floor).aestronglyMeasurable
  have hIco (s : ℝ) (hs : 0 < s) :
      s ∈ Ico (Real.exp ⌊Real.log s⌋) (Real.exp (⌊Real.log s⌋ + 1)) :=
    (Real.floor_log_eq_iff_mem_Ico hs _).1 rfl
  have hsum := (tsum_ofReal_mul_exp_rpow_le (sub_pos.2 hθ.2) hl
    (by simpa using ENNReal.toReal_mono hp₀_top hp₀) hanti ht hkt).trans
      ((by gcongr : ENNReal.ofReal (2 ^ p₀.toReal) * _ ≤
        ENNReal.ofReal (2 ^ p₀.toReal) * 1).trans_eq (mul_one _))
  have h₀ : C.meanENormFst θ p₀ u ≤ ENNReal.ofReal (4 * Real.exp 1 * c * l) := by
    refine (meanENormFst_le_of_le_floor_log hp₀ hp₀_top hmeas (B := 2 * c * l * Real.exp θ)
      (by positivity) (fun s hs ↦ by
        simpa [u, v, interFst_apply] using
          rpow_neg_mul_norm_sub_le hθ hc hkK ht hkt htmono hle (hIco s hs)) hsum).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have := Real.exp_le_exp.2 hθ.2.le
    nlinarith [mul_nonneg hc hl.le]
  have h₁ : C.meanENormSnd θ ∞ u ≤ ENNReal.ofReal (4 * Real.exp 1 * c * l) := by
    rw [meanENormSnd_def,
      eLpNorm_exponent_top (aestronglyMeasurable_rpow_mul_norm_interSnd hmeas _)]
    refine eLpNormEssSup_le_of_ae_bound (ae_pos_multHaar.mono fun s hs ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hs.le _) (norm_nonneg _))]
    refine (show s ^ (1 - θ) * ‖C.interSnd (u s)‖ ≤ c * l * (Real.exp (1 - θ) + 1) by
      simpa [u, v, interSnd_apply] using
        rpow_one_sub_mul_norm_sub_le hθ hc hkK ht hkt hle (hIco s hs)).trans ?_
    have h4 : Real.exp (1 - θ) + 1 ≤ 4 * Real.exp 1 := by
      have := Real.exp_le_exp.2 (show 1 - θ ≤ 1 by linarith [hθ.1])
      linarith [Real.add_one_le_exp (1 : ℝ)]
    nlinarith [mul_le_mul_of_nonneg_left h4 (mul_nonneg hc hl.le)]
  have hfin := ENNReal.ofReal_lt_top (r := 4 * Real.exp 1 * c * l)
  obtain ⟨hdecay₀, hdecay₁⟩ := tendsto_fstToSum_of_levels hθ hc hl hkK hanti hk0 ht hkt hab hle
  have hrep : C.IsMeanRepresentation u x :=
    isMeanRepresentation_comp_floor_log (A := fun n ↦ C.fstToSum (a n))
      (fun n ↦ by simp [v]) hdecay₀ hdecay₁
      (integrable_fstToSum_of_meanENorm_lt_top hθ hp₀ le_top hmeas (h₀.trans_lt hfin)
        (h₁.trans_lt hfin))
  exact (secondMean_le hrep).trans (max_le h₀ h₁)

/-- **The bound for a majorant of the `K`-functional.** Let `k ≥ K(·, x)` on `(0, ∞)`, with `k`
continuous there and tending to `0` at `0`, and with `k t / t` antitone, tending to `∞` at `0` and
to `0` at `∞`. Then `secondMean θ p₀ ∞ x ≤ 4 e c l` for every `c > 1` and every `l > 0` above the
`L^p(dt / t)` norm of `t ^ (-θ) k t`. -/
private theorem secondMean_top_le_of_kFunctional_le (hθ : θ ∈ Ioo 0 1) (hp₀ : 1 ≤ p₀)
    (hp₀_top : p₀ ≠ ∞) (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹)
    (hkK : ∀ s, 0 < s → C.kFunctional s x ≤ k s) (hcont : ContinuousOn k (Ioi 0))
    (hanti : AntitoneOn (fun s ↦ k s / s) (Ioi 0))
    (h0 : Tendsto (fun s ↦ k s / s) (𝓝[>] 0) atTop) (hinf : Tendsto (fun s ↦ k s / s) atTop (𝓝 0))
    (hk0 : Tendsto k (𝓝[>] 0) (𝓝 0)) (hc : 1 < c) (hl : 0 < l)
    (hN : eLpNorm (fun s ↦ s ^ (-θ) * k s) p multHaar ≤ ENNReal.ofReal l) :
    C.secondMean θ p₀ ∞ x ≤ ENNReal.ofReal (4 * Real.exp 1 * c * l) := by
  obtain ⟨t, ht, hkt, htmono⟩ := exists_levels hθ.2 hcont hanti h0 hinf hl
  obtain ⟨a₀, a₁, ha, hle⟩ := exists_decomposition_le_mul hc x
  have hkmeas : AEStronglyMeasurable (fun s ↦ s ^ (-θ) * k s) multHaar :=
    ((continuousOn_id.rpow_const fun s hs ↦ Or.inl (ne_of_gt hs)).mul
      hcont).aestronglyMeasurable_multHaar
  exact secondMean_top_le_of_levels hθ hp₀ hp₀_top (zero_lt_one.trans hc).le hl hkK hanti hk0
    (lintegral_le_one_of_eLpNorm_le hθ hp₀ hp₀_top hp
      (fun s hs ↦ (kFunctional_nonneg hs.le).trans (hkK s hs)) hkmeas hl hN)
    ht hkt htmono (a := fun n ↦ a₀ (t n)) (b := fun n ↦ a₁ (t n)) (fun n ↦ ha _ (ht n))
    fun n ↦ hle _ (ht n)

/-- For `κ > 0`, the majorant `K(t, x) + κ t ψ(t)` of the `K`-functional gives
`secondMean θ p₀ ∞ x ≤ 4 e (1 + κ) (‖x‖_{θ,p} + κ G + κ)`, where `G` is the norm of
`t ^ (-θ) t ψ(t)`. -/
private theorem secondMean_top_le_add_mul (hθ : θ ∈ Ioo 0 1) (hp₀ : 1 ≤ p₀) (hp₀_top : p₀ ≠ ∞)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹) (hx : C.kMethodENorm θ p x ≠ ⊤) {κ : ℝ}
    (hκ : 0 < κ) :
    C.secondMean θ p₀ ∞ x ≤ ENNReal.ofReal (4 * Real.exp 1 * (1 + κ) *
      ((C.kMethodENorm θ p x).toReal + κ *
        (eLpNorm (fun t ↦ t ^ (-θ) * (t * levelWeight θ t)) p multHaar).toReal + κ)) := by
  obtain ⟨hp1, hp_top⟩ := one_le_and_ne_top_of_inv_eq hθ hp₀ hp₀_top hp
  have : Fact (1 ≤ p) := ⟨hp1⟩
  -- `t ^ (-θ) K(t, x) → 0` at `0` and at `∞`
  set y := KMethodSpace.mk x (mem_kMethod_iff.2 (lt_top_iff_ne_top.2 hx))
  have hy : KMethodSpace.toSumₗ y = x := KMethodSpace.toSumₗ_mk _ _
  have h0 := KMethodSpace.tendsto_rpow_neg_mul_kFunctional_nhdsGT_zero hθ hp_top y
  have hinf := KMethodSpace.tendsto_rpow_neg_mul_kFunctional_atTop hθ hp_top y
  rw [hy] at h0 hinf
  have hdiv (s : ℝ) (hs : 0 < s) : (C.kFunctional s x + κ * (s * levelWeight θ s)) / s =
      C.kFunctional s x / s + κ * levelWeight θ s := by
    field_simp
  refine secondMean_top_le_of_kFunctional_le hθ hp₀ hp₀_top hp
    (k := fun s ↦ C.kFunctional s x + κ * (s * levelWeight θ s))
    (fun s hs ↦ le_add_of_nonneg_right (mul_nonneg hκ.le
      (mul_nonneg hs.le (levelWeight_nonneg hs))))
    ((continuousOn_kFunctional x).add (continuousOn_const.mul
      (continuousOn_id.mul continuousOn_levelWeight)))
    (fun r (hr : 0 < r) t (ht : 0 < t) hrt ↦ by
      simp only [hdiv r hr, hdiv t ht]
      exact add_le_add (antitoneOn_kFunctional_div x hr ht hrt)
        (mul_le_mul_of_nonneg_left (antitoneOn_levelWeight hθ.2.le hr ht hrt) hκ.le))
    (tendsto_atTop_mono' _ (eventually_mem_nhdsWithin.mono fun s (hs : 0 < s) ↦ by
        simp only [hdiv s hs]
        exact le_add_of_nonneg_left (div_nonneg (kFunctional_nonneg hs.le) hs.le))
      ((tendsto_levelWeight_nhdsGT_zero hθ.2).const_mul_atTop hκ))
    ?_ ?_ (by linarith) (add_pos_of_nonneg_of_pos (add_nonneg ENNReal.toReal_nonneg
      (mul_nonneg hκ.le ENNReal.toReal_nonneg)) hκ)
    ((eLpNorm_rpow_neg_mul_add_le hθ hp1 hx hκ.le).trans (ENNReal.ofReal_le_ofReal (by linarith)))
  · -- `K(t, x) / t = t ^ (θ - 1) (t ^ (-θ) K(t, x)) → 0` at `∞`
    refine Tendsto.congr' ((eventually_gt_atTop 0).mono fun s hs ↦ (hdiv s hs).symm) ?_
    have hK : (fun s ↦ s ^ (-(1 - θ)) * (s ^ (-θ) * C.kFunctional s x)) =ᶠ[atTop]
        fun s ↦ C.kFunctional s x / s := (eventually_gt_atTop 0).mono fun s (hs : 0 < s) ↦ by
      dsimp only
      rw [← mul_assoc, ← Real.rpow_add hs, show -(1 - θ) + -θ = -1 by ring, Real.rpow_neg_one,
        inv_mul_eq_div]
    simpa using (((tendsto_rpow_neg_atTop (sub_pos.2 hθ.2)).mul hinf).congr' hK).add
      ((tendsto_levelWeight_atTop hθ.2).const_mul κ)
  · -- `K(t, x) = t ^ θ (t ^ (-θ) K(t, x)) → 0` at `0`
    have hθ0 : Tendsto (fun s : ℝ ↦ s ^ θ) (𝓝[>] 0) (𝓝 0) := by
      simpa [Real.zero_rpow hθ.1.ne'] using
        ((Real.continuousAt_rpow_const 0 θ (Or.inr hθ.1.le)).tendsto).mono_left nhdsWithin_le_nhds
    have hK : (fun s ↦ s ^ θ * (s ^ (-θ) * C.kFunctional s x)) =ᶠ[𝓝[>] 0]
        fun s ↦ C.kFunctional s x := eventually_mem_nhdsWithin.mono fun s (hs : 0 < s) ↦ by
      dsimp only
      rw [← mul_assoc, ← Real.rpow_add hs, add_neg_cancel, Real.rpow_zero, one_mul]
    simpa using ((hθ0.mul h0).congr' hK).add
      ((tendsto_mul_levelWeight_nhdsGT_zero hθ.1).const_mul κ)

/-- **The second mean with an infinite second exponent is bounded by the `K`-method norm.** For a
compatible couple in a T₁ ambient space with complete sum space, `0 < θ < 1`, `1 ≤ p₀ < ∞` and
`1 / p = (1 - θ) / p₀`, every element `x` of the sum space satisfies
`secondMean θ p₀ ∞ x ≤ 4 e ‖x‖_{θ,p}`; the right side is infinite unless `x ∈ (X₀, X₁)_{θ,p}`.
Since `4 e < 12`, this is the bound `M(x) ≤ 12 K(x)` of Lions and Peetre for these exponents. -/
theorem secondMean_top_le_four_mul_exp_one_mul_kMethodENorm (hθ : θ ∈ Ioo 0 1) (hp₀ : 1 ≤ p₀)
    (hp₀_top : p₀ ≠ ∞) (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹) (x : C.SumSpace) :
    C.secondMean θ p₀ ∞ x ≤ ENNReal.ofReal (4 * Real.exp 1) * C.kMethodENorm θ p x := by
  rcases eq_or_ne (C.kMethodENorm θ p x) ⊤ with hx | hx
  · rw [hx, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']
    exact le_top
  set N := (C.kMethodENorm θ p x).toReal
  set G := (eLpNorm (fun t ↦ t ^ (-θ) * (t * levelWeight θ t)) p multHaar).toReal
  -- let `κ → 0` in `secondMean_top_le_add_mul`
  have hlim : Tendsto (fun κ : ℝ ↦ ENNReal.ofReal (4 * Real.exp 1 * (1 + κ) * (N + κ * G + κ)))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal (4 * Real.exp 1) * C.kMethodENorm θ p x)) := by
    have hc : Continuous fun κ : ℝ ↦ 4 * Real.exp 1 * (1 + κ) * (N + κ * G + κ) := by fun_prop
    rw [← ENNReal.ofReal_toReal hx, ← ENNReal.ofReal_mul (by positivity)]
    simpa using (ENNReal.tendsto_ofReal (hc.tendsto 0)).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun κ hκ ↦
    secondMean_top_le_add_mul hθ hp₀ hp₀_top hp hx hκ)

/-- For `0 < θ < 1`, `1 ≤ p₀ < ∞` and `1 / p = (1 - θ) / p₀`, every element of the real
interpolation space `(X₀, X₁)_{θ,p}` has finite second mean with the exponents `p₀` and `∞`. -/
theorem secondMean_top_lt_top_of_mem_kMethod (hθ : θ ∈ Ioo 0 1) (hp₀ : 1 ≤ p₀)
    (hp₀_top : p₀ ≠ ∞) (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹) (hx : x ∈ C.kMethod θ p) :
    C.secondMean θ p₀ ∞ x < ⊤ :=
  (secondMean_top_le_four_mul_exp_one_mul_kMethodENorm hθ hp₀ hp₀_top hp x).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (mem_kMethod_iff.1 hx))

end InfiniteExponent

end TauCeti.CompatibleCouple
