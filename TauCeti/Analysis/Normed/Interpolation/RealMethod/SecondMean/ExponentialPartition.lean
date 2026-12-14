/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Normed.Interpolation.RealMethod.Density
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.SumIntegralComparisons.LevelPoints
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.MeasureTheory.Function.LpSeminorm.Count
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.Topology.Order.IntermediateValue
import TauCeti.Analysis.SpecialFunctions.Log.Floor

/-!
# The second mean is bounded by the `K`-method norm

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

The same partition handles the exponents `p₀` and `p₁ = ∞`. Let `1 ≤ p₀ ≤ ∞` and
`1 / p = (1 - θ) / p₀`. Then

`secondMean θ p₀ ∞ x ≤ 4 e ‖x‖_{θ,p}`

(`TauCeti.CompatibleCouple.secondMean_top_le_four_mul_exp_one_mul_kMethodENorm`), and since
`4 e < 12` this is the bound `M(x) ≤ 12 K(x)` of Lions and Peetre for these exponents. Every
element of `(X₀, X₁)_{θ,p}` has finite second mean with the exponents `p₀` and `∞`
(`TauCeti.CompatibleCouple.secondMean_top_lt_top_of_mem_kMethod`). For `p₀ = ∞` this is the
diagonal case. For `p₀ < ∞` the decompositions are taken at level points `t n` of the
antitone function `t ↦ K(t, x) / t`, where it equals `l e ^ (-n (1 - θ))`, rather than at
`e ^ n`. This makes the second weighted norm, an essential
supremum, at most `c l (e ^ (1 - θ) + 1)` on every piece. The first weighted norm reduces to
`∑ₙ (t n e ^ (-n)) ^ p₀`. Writing `t n ^ p₀` as an integral over `(0, t n]` and summing, at
each `t`, the geometric series of the levels at or below `K(t, x) / t` bounds this sum by
`2 ^ p₀`, uniformly in `θ`, once `l` is the `K`-method norm
(`TauCeti.tsum_ofReal_mul_exp_rpow_le`; the level points come from
`ContinuousOn.exists_monotone_eq_of_antitoneOn`). When `K(t, x) / t` stays bounded as `t → 0`
the large levels are not attained, so the construction is applied to `K(t, x) + κ t ψ(t)` for a
fixed weight `ψ`, and `κ → 0`.

For all exponents `1 ≤ p₀ ≤ p₁ ≤ ∞` and `1 / p = (1 - θ) / p₀ + θ / p₁`, Lions and Peetre's bound

`secondMean θ p₀ p₁ x ≤ 12 ‖x‖_{θ,p}`

holds (`TauCeti.CompatibleCouple.secondMean_le_twelve_mul_kMethodENorm`). For `p₁ < ∞` write
`p / p₀ = β + ρ₁` and `p / p₁ = ρ₁`, so that `β ≥ 0`, `ρ₁ > 0` and `(1 - θ) β + ρ₁ = 1`, and let
`N` be the `K`-method norm of `x ≠ 0`. The decompositions are taken at the level points `t n` of
`t ↦ (K(t, x) / (N t)) ^ β t ^ (-ρ₁)`, where it equals `e ^ (-n)`; this function is continuous,
antitone, and maps `(0, ∞)` onto `(0, ∞)` because `ρ₁ > 0`, so no perturbation is needed. For
`p₀ = p₁` the level points are `e ^ n`, and for `p₁ = ∞` the levels of `K(t, x) / t` above. With
`h n = t n ^ (-θ) K(t n, x) / N`, the weighted values of the piece on `[e ^ n, e ^ (n + 1))` are
at most `2 c e ^ θ N h (n + 1) ^ (β + ρ₁)` and `2 c e ^ (1 - θ) N h n ^ ρ₁`, so the two weighted
norms are at most multiples of `‖h‖_{ℓ^p} ^ (p / p₀)` and `‖h‖_{ℓ^p} ^ (p / p₁)`. Consecutive level
points are at least a factor `e ^ (1 / p)` apart, and on `[t n, t n e ^ (1 / p))` the integrand
`t ^ (-θ) K(t, x)` is at least `e ^ (-θ / p)` times its value at `t n`, so `‖h‖_{ℓ^p} ≤ e`. The
second mean is at most the weighted geometric mean of the two weighted norms
(`TauCeti.CompatibleCouple.secondMean_le_rpow_mul_rpow`), which gives the constant
`2 c e ^ (3 / 2) < 12` for `c` close to `1`.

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

/-- For `0 < θ < 1`, `x` of finite `K`-method norm and points `t n > 0` with `t n → ∞` as `n → ∞`
and `t n → 0` as `n → -∞`, decompositions `x = aₙ + bₙ` controlled by `K(t n, x)` satisfy `aₙ → x`
as `n → ∞` (since `bₙ → 0` in `X₁`) and `aₙ → 0` as `n → -∞`. -/
private theorem tendsto_of_decomposition [T1Space V] (hθ : θ ∈ Ioo 0 1) (hp : 1 ≤ p)
    (hx : C.kMethodENorm θ p x < ⊤) {c : ℝ} (hc : 0 ≤ c) {t : ℤ → ℝ} (ht : ∀ n, 0 < t n)
    (htop : Tendsto (fun N : ℕ ↦ t N) atTop atTop)
    (hbot : Tendsto (fun N : ℕ ↦ t (-N)) atTop (𝓝 0)) {a : ℤ → X₀} {b : ℤ → X₁}
    (hab : ∀ n, C.fstToSum (a n) + C.sndToSum (b n) = x)
    (hle : ∀ n, ‖a n‖ + t n * ‖b n‖ ≤ c * C.kFunctional (t n) x) :
    Tendsto (fun N : ℕ ↦ C.fstToSum (a N)) atTop (𝓝 x) ∧
      Tendsto (fun N : ℕ ↦ C.fstToSum (a (-N))) atTop (𝓝 0) := by
  -- `K(s, x) ≤ s ^ θ M` for all `s > 0`
  have : Fact (1 ≤ p) := ⟨hp⟩
  set y := KMethodSpace.mk x (mem_kMethod_iff.2 hx)
  set M := (kMethodConst θ p).toReal⁻¹ * ‖y‖
  have hM (s : ℝ) (hs : 0 < s) : C.kFunctional s x ≤ s ^ θ * M := by
    have h := KMethodSpace.kFunctional_le_rpow_mul y hs
    rwa [KMethodSpace.toSumₗ_mk] at h
  constructor
  · -- `‖aₙ - x‖ ≤ ‖bₙ‖ ≤ c K(t n, x) / t n ≤ c M (t n) ^ (θ - 1)`
    rw [← tendsto_sub_nhds_zero_iff]
    refine squeeze_zero_norm (a := fun N : ℕ ↦ c * M * t N ^ (-(1 - θ))) (fun N ↦ ?_) ?_
    · have hb : ‖C.fstToSum (a N) - x‖ ≤ ‖b N‖ := by
        rw [← hab N, sub_add_cancel_left, norm_neg]
        exact C.norm_sndToSum_le _
      have hK := mul_le_mul_of_nonneg_left (hM _ (ht N)) hc
      rw [show θ = -(1 - θ) + 1 by ring, Real.rpow_add_one (ht N).ne'] at hK
      refine hb.trans (le_of_mul_le_mul_right ?_ (ht N))
      nlinarith [hle N, norm_nonneg (a N)]
    · simpa using ((tendsto_rpow_neg_atTop (sub_pos.2 hθ.2)).comp htop).const_mul (c * M)
  · -- `‖aₙ‖ ≤ c K(t n, x) ≤ c M (t n) ^ θ`
    refine squeeze_zero_norm (a := fun N : ℕ ↦ c * M * t (-N) ^ θ) (fun N ↦ ?_) ?_
    · have hK := mul_le_mul_of_nonneg_left (hM _ (ht (-N))) hc
      nlinarith [C.norm_fstToSum_le (a (-N)), hle (-N), norm_nonneg (b (-N)), ht (-N)]
    · simpa [Real.zero_rpow hθ.1.ne'] using
        ((Real.continuousAt_rpow_const 0 θ (Or.inr hθ.1.le)).tendsto.comp hbot).const_mul (c * M)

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

/-- The pieces `(aₙ₊₁ - aₙ, bₙ - bₙ₊₁)` of decompositions `x = aₙ + bₙ`, as elements of the
intersection: `aₙ₊₁ - aₙ = bₙ - bₙ₊₁` in the ambient space. -/
private def telescopingPiece {a : ℤ → X₀} {b : ℤ → X₁}
    (hab : ∀ n, C.fstToSum (a n) + C.sndToSum (b n) = x) (n : ℤ) : C.inter :=
  ⟨(a (n + 1) - a n, b n - b (n + 1)), by
    have h (m : ℤ) : C.embed₀ (a m) = C.sumSpaceEmbed x - C.embed₁ (b m) := by
      rw [← hab m]; simp
    simp only [mem_inter_iff, map_sub, h]
    abel⟩

private theorem interFst_telescopingPiece {a : ℤ → X₀} {b : ℤ → X₁}
    (hab : ∀ n, C.fstToSum (a n) + C.sndToSum (b n) = x) (n : ℤ) :
    C.interFst (telescopingPiece hab n) = a (n + 1) - a n :=
  C.interFst_apply _

private theorem interSnd_telescopingPiece {a : ℤ → X₀} {b : ℤ → X₁}
    (hab : ∀ n, C.fstToSum (a n) + C.sndToSum (b n) = x) (n : ℤ) :
    C.interSnd (telescopingPiece hab n) = b n - b (n + 1) :=
  C.interSnd_apply _

/-- The first weighted value of the piece `a (n + 1) - a n` at a point `s ≥ e ^ n`, when
`‖a m‖ ≤ c K m` and `K n ≤ K (n + 1)`. -/
private theorem rpow_neg_mul_norm_sub_le_of_le (hθ : 0 ≤ θ) {c : ℝ} (hc : 0 ≤ c) {a : ℤ → X₀}
    {K : ℤ → ℝ} {n : ℤ} {s : ℝ} (hs : Real.exp n ≤ s) (ha : ∀ m, ‖a m‖ ≤ c * K m)
    (hK : K n ≤ K (n + 1)) :
    s ^ (-θ) * ‖a (n + 1) - a n‖ ≤
      2 * c * Real.exp θ * (Real.exp (-(((n + 1 : ℤ) : ℝ) * θ)) * K (n + 1)) := by
  -- `s ^ (-θ) ≤ e ^ (-n θ) = e ^ θ e ^ (-(n + 1) θ)` and `‖a (n + 1) - a n‖ ≤ 2 c K (n + 1)`
  have hsθ : s ^ (-θ) ≤ Real.exp θ * Real.exp (-(((n + 1 : ℤ) : ℝ) * θ)) :=
    calc s ^ (-θ) ≤ Real.exp n ^ (-θ) :=
          Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) hs (neg_nonpos.2 hθ)
      _ = _ := by
          rw [← Real.exp_mul, ← Real.exp_add]
          push_cast
          ring_nf
  have hdiff : ‖a (n + 1) - a n‖ ≤ 2 * c * K (n + 1) := by
    nlinarith [norm_sub_le (a (n + 1)) (a n), ha n, ha (n + 1)]
  calc s ^ (-θ) * ‖a (n + 1) - a n‖ ≤
        (Real.exp θ * Real.exp (-(((n + 1 : ℤ) : ℝ) * θ))) * (2 * c * K (n + 1)) :=
        mul_le_mul hsθ hdiff (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- The second weighted value of the piece `b n - b (n + 1)` at a point `0 < s ≤ e ^ (n + 1)`, when
`‖b m‖ ≤ c L m` and `L (n + 1) ≤ L n`. -/
private theorem rpow_one_sub_mul_norm_sub_le_of_le (hθ : θ ≤ 1) {c : ℝ} (hc : 0 ≤ c)
    {b : ℤ → X₁} {L : ℤ → ℝ} {n : ℤ} {s : ℝ} (hs0 : 0 < s) (hs : s ≤ Real.exp (n + 1))
    (hb : ∀ m, ‖b m‖ ≤ c * L m) (hL : L (n + 1) ≤ L n) :
    s ^ (1 - θ) * ‖b n - b (n + 1)‖ ≤
      2 * c * Real.exp (1 - θ) * (Real.exp (n * (1 - θ)) * L n) := by
  -- `s ^ (1 - θ) ≤ e ^ ((n + 1) (1 - θ))` and `‖b n - b (n + 1)‖ ≤ 2 c L n`
  have hsθ : s ^ (1 - θ) ≤ Real.exp (1 - θ) * Real.exp (n * (1 - θ)) :=
    calc s ^ (1 - θ) ≤ Real.exp (n + 1) ^ (1 - θ) :=
          Real.rpow_le_rpow hs0.le hs (sub_nonneg.2 hθ)
      _ = _ := by
          rw [← Real.exp_mul, ← Real.exp_add]
          ring_nf
  have hdiff : ‖b n - b (n + 1)‖ ≤ 2 * c * L n := by
    nlinarith [norm_sub_le (b n) (b (n + 1)), hb n, hb (n + 1)]
  calc s ^ (1 - θ) * ‖b n - b (n + 1)‖ ≤
        (Real.exp (1 - θ) * Real.exp (n * (1 - θ))) * (2 * c * L n) :=
        mul_le_mul hsθ hdiff (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-! ### An infinite second exponent: level points -/

section InfiniteExponent

variable {p₀ : ℝ≥0∞} {k : ℝ → ℝ} {c l : ℝ} {t : ℤ → ℝ} {a : ℤ → X₀} {b : ℤ → X₁}

/-- At a level point, the second part of a decomposition satisfies
`‖b n‖ ≤ c l e ^ (-n (1 - θ))`. -/
private theorem norm_le_of_levels (hc : 0 ≤ c) (hkK : ∀ s, 0 < s → C.kFunctional s x ≤ k s)
    (ht : ∀ n, 0 < t n) (hkt : ∀ n, k (t n) / t n = l * Real.exp (-(n * (1 - θ))))
    (hle : ∀ n, ‖a n‖ + t n * ‖b n‖ ≤ c * C.kFunctional (t n) x) (n : ℤ) :
    ‖b n‖ ≤ c * (l * Real.exp (-(n * (1 - θ)))) := by
  rw [← hkt n, mul_div_assoc', le_div_iff₀ (ht n)]
  nlinarith [hle n, norm_nonneg (a n), mul_le_mul_of_nonneg_left (hkK _ (ht n)) hc]

/-- The first weighted norm of the piece `a (n + 1) - a n` at a point `s ≥ e ^ n`. -/
private theorem rpow_neg_mul_norm_sub_le (hθ : 0 ≤ θ) (hc : 0 ≤ c)
    (hkK : ∀ s, 0 < s → C.kFunctional s x ≤ k s) (ht : ∀ n, 0 < t n)
    (hkt : ∀ n, k (t n) / t n = l * Real.exp (-(n * (1 - θ)))) (htmono : ∀ n, t n ≤ t (n + 1))
    (hle : ∀ n, ‖a n‖ + t n * ‖b n‖ ≤ c * C.kFunctional (t n) x) {n : ℤ} {s : ℝ}
    (hs : Real.exp n ≤ s) :
    s ^ (-θ) * ‖a (n + 1) - a n‖ ≤
      2 * c * l * Real.exp θ * (t (n + 1) * Real.exp (-((n + 1 : ℤ) : ℝ))) := by
  have ha (m : ℤ) : ‖a m‖ ≤ c * C.kFunctional (t m) x := by
    nlinarith [hle m, ht m, norm_nonneg (b m)]
  -- `K(t (n + 1)) ≤ k (t (n + 1)) = l e ^ (-(n + 1) (1 - θ)) t (n + 1)`
  have hk : Real.exp (-(((n + 1 : ℤ) : ℝ) * θ)) * k (t (n + 1)) =
      l * (t (n + 1) * Real.exp (-((n + 1 : ℤ) : ℝ))) := by
    rw [← div_mul_cancel₀ (k (t (n + 1))) (ht (n + 1)).ne', hkt, mul_comm l, mul_assoc,
      ← mul_assoc (Real.exp _), ← Real.exp_add]
    ring_nf
  calc s ^ (-θ) * ‖a (n + 1) - a n‖ ≤ 2 * c * Real.exp θ *
        (Real.exp (-(((n + 1 : ℤ) : ℝ) * θ)) * C.kFunctional (t (n + 1)) x) :=
        rpow_neg_mul_norm_sub_le_of_le hθ hc hs ha (kFunctional_mono (ht n).le (htmono n) x)
    _ ≤ 2 * c * Real.exp θ * (Real.exp (-(((n + 1 : ℤ) : ℝ) * θ)) * k (t (n + 1))) := by
        gcongr
        exact hkK _ (ht _)
    _ = _ := by
        rw [hk]
        ring

/-- The second weighted norm of the piece `b n - b (n + 1)` at a point of `[e ^ n, e ^ (n + 1))`. -/
private theorem rpow_one_sub_mul_norm_sub_le (hθ : θ ≤ 1) (hc : 0 ≤ c)
    (hkK : ∀ s, 0 < s → C.kFunctional s x ≤ k s) (ht : ∀ n, 0 < t n)
    (hkt : ∀ n, k (t n) / t n = l * Real.exp (-(n * (1 - θ))))
    (hle : ∀ n, ‖a n‖ + t n * ‖b n‖ ≤ c * C.kFunctional (t n) x) {n : ℤ} {s : ℝ}
    (hs : s ∈ Ico (Real.exp n) (Real.exp (n + 1))) :
    s ^ (1 - θ) * ‖b n - b (n + 1)‖ ≤ c * l * (Real.exp (1 - θ) + 1) := by
  have hs0 : 0 < s := (Real.exp_pos _).trans_le hs.1
  have hb := norm_le_of_levels hc hkK ht hkt hle
  have hsθ : s ^ (1 - θ) ≤ Real.exp ((n + 1) * (1 - θ)) := by
    rw [Real.exp_mul]
    exact Real.rpow_le_rpow hs0.le hs.2.le (sub_nonneg.2 hθ)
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
private theorem tendsto_fstToSum_of_levels (hθ : θ < 1) (hc : 0 ≤ c) (hl : 0 < l)
    (hkK : ∀ s, 0 < s → C.kFunctional s x ≤ k s) (hanti : AntitoneOn (fun s ↦ k s / s) (Ioi 0))
    (hk0 : Tendsto k (𝓝[>] 0) (𝓝 0)) (ht : ∀ n, 0 < t n)
    (hkt : ∀ n, k (t n) / t n = l * Real.exp (-(n * (1 - θ))))
    (hab : ∀ n, C.fstToSum (a n) + C.sndToSum (b n) = x)
    (hle : ∀ n, ‖a n‖ + t n * ‖b n‖ ≤ c * C.kFunctional (t n) x) :
    Tendsto (fun N : ℕ ↦ C.fstToSum (a N)) atTop (𝓝 x) ∧
      Tendsto (fun N : ℕ ↦ C.fstToSum (a (-N))) atTop (𝓝 0) := by
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ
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
private theorem meanENormFst_le_of_le_floor_log (hp₀0 : p₀ ≠ 0) (hp₀_top : p₀ ≠ ∞)
    {u : ℝ → C.inter} (hmeas : AEStronglyMeasurable u multHaar) {τ : ℤ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hu : ∀ s, 0 < s → s ^ (-θ) * ‖C.interFst (u s)‖ ≤ B * τ (⌊Real.log s⌋ + 1))
    (hτ : ∑' m, ENNReal.ofReal (τ m) ^ p₀.toReal ≤ ENNReal.ofReal (2 ^ p₀.toReal)) :
    C.meanENormFst θ p₀ u ≤ ENNReal.ofReal (2 * B) := by
  have hP : 0 < p₀.toReal := ENNReal.toReal_pos hp₀0 hp₀_top
  calc C.meanENormFst θ p₀ u ≤ eLpNorm (fun n : ℤ ↦ ENNReal.ofReal B * ENNReal.ofReal (τ (n + 1)))
        p₀ Measure.count := by
        rw [meanENormFst_def]
        refine eLpNorm_multHaar_le_eLpNorm_count_of_le_floor_log
          (aestronglyMeasurable_rpow_mul_norm_interFst hmeas _) (fun s hs ↦ ?_) p₀
        rw [Real.eNorm_eq_ofReal (mul_nonneg (Real.rpow_nonneg hs.le _) (norm_nonneg _)),
          eNorm_eq_self]
        exact (ENNReal.ofReal_le_ofReal (hu s hs)).trans_eq (ENNReal.ofReal_mul hB)
    _ = ENNReal.ofReal B * eLpNorm (fun m ↦ ENNReal.ofReal (τ m)) p₀ Measure.count := by
        rw [eLpNorm_const_mul_ennreal_of_pos (pos_iff_ne_zero.2 hp₀0)]
        exact congrArg _ (eLpNorm_comp_equiv_count (Equiv.addRight 1) fun m ↦ ENNReal.ofReal (τ m))
    _ ≤ ENNReal.ofReal B * ENNReal.ofReal (2 ^ p₀.toReal) ^ (1 / p₀.toReal) := by
        rw [eLpNorm_count_eq_tsum hp₀0 hp₀_top]
        simp_rw [eNorm_eq_self]
        gcongr
    _ = ENNReal.ofReal (2 * B) := by
        rw [← ENNReal.ofReal_rpow_of_nonneg zero_le_two hP.le, one_div,
          ENNReal.rpow_rpow_inv hP.ne', ← ENNReal.ofReal_mul hB, mul_comm]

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
  have he : -((1 - θ) / 2) = (θ - 1) * 2⁻¹ := by ring
  rw [levelWeight, he, Real.rpow_mul ht.le]
  exact Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg ht.le _)
      (le_min (inv_nonneg.2 ht.le) zero_le_one))
    (mul_le_of_le_one_right (Real.rpow_nonneg ht.le _) (min_le_right _ _)) (by norm_num)

private theorem tendsto_mul_levelWeight_nhdsGT_zero (hθ : 0 < θ) :
    Tendsto (fun t ↦ t * levelWeight θ t) (𝓝[>] 0) (𝓝 0) := by
  have h := tendsto_rpow_nhdsGT_zero (half_pos hθ)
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
    rw [Real.mul_rpow (Real.rpow_nonneg hy _) hz, Real.rpow_rpow_inv hy two_ne_zero]
  have e1 : t ^ (-θ) * t = t ^ (1 - θ) := by
    rw [sub_eq_neg_add, Real.rpow_add ht, Real.rpow_one]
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

/-! ### Finite exponents: level points -/

section FiniteExponents

variable {β ρ₁ N : ℝ}

/-- Points `t n > 0` at which a positive function `F`, antitone on `(0, ∞)`, takes the values
`e ^ (-n)` tend to `∞` as `n → ∞` and to `0` as `n → -∞`. -/
private theorem tendsto_of_antitoneOn_eq_exp_neg {F : ℝ → ℝ} (hanti : AntitoneOn F (Ioi 0))
    (hF : ∀ s, 0 < s → 0 < F s) {t : ℤ → ℝ} (ht : ∀ n, 0 < t n)
    (hFt : ∀ n : ℤ, F (t n) = Real.exp (-n)) :
    Tendsto (fun n : ℕ ↦ t n) atTop atTop ∧ Tendsto (fun n : ℕ ↦ t (-n)) atTop (𝓝 0) := by
  refine ⟨tendsto_atTop.2 fun s ↦ ?_, tendsto_order.2
    ⟨fun y hy ↦ Eventually.of_forall fun n ↦ hy.trans (ht _), fun s hs ↦ ?_⟩⟩
  · -- the levels `e ^ (-n)` fall below `F (max s 1)`, and `F` is antitone
    have hs' : 0 < max s 1 := lt_max_of_lt_right one_pos
    filter_upwards [(Real.tendsto_exp_neg_atTop_nhds_zero.comp
      tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds (hF _ hs'))] with n hn
    by_contra! h
    have := hanti (ht n) hs' (h.le.trans (le_max_left s 1))
    rw [hFt] at this
    simp only [Function.comp_apply, Int.cast_natCast] at this hn
    linarith
  · -- the levels `e ^ n` exceed `F s`, and `F` is antitone
    filter_upwards [(Real.tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop
      (F s)] with n hn
    by_contra! h
    have := hanti hs (ht _) h
    rw [hFt] at this
    simp only [Function.comp_apply, Int.cast_neg, Int.cast_natCast, neg_neg] at this hn
    linarith

/-- For `x ≠ 0`, `N > 0`, `β ≥ 0` and `ρ₁ > 0`, the function
`F(s) = (K(s, x) / (N s)) ^ β s ^ (-ρ₁)` is continuous and antitone on `(0, ∞)`, tends to `∞` at
`0` and to `0` at `∞`. So it has level points `t n`, `n ∈ ℤ`, with `F (t n) = e ^ (-n)`; they
increase, and tend to `∞` as `n → ∞` and to `0` as `n → -∞`. -/
private theorem exists_levels_of_pos [T1Space V] (hx : x ≠ 0) (hN : 0 < N) (hβ : 0 ≤ β)
    (hρ₁ : 0 < ρ₁) :
    ∃ t : ℤ → ℝ, (∀ n, 0 < t n) ∧
      (∀ n : ℤ, (C.kFunctional (t n) x / (N * t n)) ^ β * t n ^ (-ρ₁) = Real.exp (-n)) ∧
      Monotone t ∧ Tendsto (fun n : ℕ ↦ t n) atTop atTop ∧
      Tendsto (fun n : ℕ ↦ t (-n)) atTop (𝓝 0) := by
  set G : ℝ → ℝ := fun s ↦ C.kFunctional s x / (N * s)
  set F : ℝ → ℝ := fun s ↦ G s ^ β * s ^ (-ρ₁)
  have hG (s : ℝ) (hs : 0 < s) : 0 < G s :=
    div_pos ((kFunctional_nonneg hs.le).lt_of_ne' fun h ↦ hx ((kFunctional_eq_zero_iff hs).1 h))
      (mul_pos hN hs)
  have hF (s : ℝ) (hs : 0 < s) : 0 < F s :=
    mul_pos (Real.rpow_pos_of_pos (hG s hs) _) (Real.rpow_pos_of_pos hs _)
  have hGanti : AntitoneOn G (Ioi 0) := fun r hr s hs hrs ↦ by
    simp only [G, mul_comm N, ← div_div]
    exact div_le_div_of_nonneg_right (antitoneOn_kFunctional_div x hr hs hrs) hN.le
  have hanti : AntitoneOn F (Ioi 0) := fun r (hr : 0 < r) s (hs : 0 < s) hrs ↦
    mul_le_mul (Real.rpow_le_rpow (hG s hs).le (hGanti hr hs hrs) hβ)
      (Real.rpow_le_rpow_of_nonpos hr hrs (neg_nonpos.2 hρ₁.le)) (Real.rpow_nonneg hs.le _)
      (Real.rpow_nonneg (hG r hr).le _)
  have hcont : ContinuousOn F (Ioi 0) :=
    (((continuousOn_kFunctional x).div (continuousOn_const.mul continuousOn_id)
      fun s (hs : 0 < s) ↦ (mul_pos hN hs).ne').rpow_const fun s hs ↦ Or.inl (hG s hs).ne').mul
      (continuousOn_id.rpow_const fun s (hs : 0 < s) ↦ Or.inl hs.ne')
  -- on `(0, 1]` and on `[1, ∞)`, `F` compares with `G 1 ^ β s ^ (-ρ₁)`
  have h0 : Tendsto F (𝓝[>] 0) atTop := by
    refine tendsto_atTop_mono' _ ?_
      ((tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.2 hρ₁)).const_mul_atTop
        (Real.rpow_pos_of_pos (hG 1 one_pos) β))
    filter_upwards [Ioc_mem_nhdsGT one_pos] with s hs
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hG 1 one_pos).le
      (hGanti hs.1 one_pos hs.2) hβ) (Real.rpow_nonneg hs.1.le _)
  have hinf : Tendsto F atTop (𝓝 0) := by
    refine squeeze_zero' ((eventually_gt_atTop 0).mono fun s hs ↦ (hF s hs).le)
      ((eventually_ge_atTop 1).mono fun s hs ↦ ?_)
      (by simpa using (tendsto_rpow_neg_atTop hρ₁).const_mul (G 1 ^ β))
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hG s (one_pos.trans_le hs)).le
      (hGanti one_pos (one_pos.trans_le hs) hs) hβ) (Real.rpow_nonneg (zero_le_one.trans hs) _)
  obtain ⟨t, ht, hFt, hmono⟩ := hcont.exists_monotone_eq_of_antitoneOn hanti h0 hinf
    (y := fun n : ℤ ↦ Real.exp (-n)) (fun n ↦ Real.exp_pos _)
    fun m n hmn ↦ Real.exp_le_exp.2 (neg_le_neg (Int.cast_le.2 hmn))
  exact ⟨t, ht, hFt, hmono, tendsto_of_antitoneOn_eq_exp_neg hanti hF ht hFt⟩

/-- The logarithm of the level equation `(K / (N T)) ^ β T ^ (-ρ₁) = e ^ (-n)`. -/
private theorem log_eq_of_level {T K n : ℝ} (hT : 0 < T) (hK : 0 < K) (hN : 0 < N)
    (hF : (K / (N * T)) ^ β * T ^ (-ρ₁) = Real.exp (-n)) :
    β * (Real.log K - (Real.log N + Real.log T)) - ρ₁ * Real.log T = -n := by
  have h := congrArg Real.log hF
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity),
    Real.log_rpow hT, Real.log_div hK.ne' (by positivity), Real.log_mul hN.ne' hT.ne',
    Real.log_exp] at h
  linarith

/-- At a level point `T` with `(K / (N T)) ^ β T ^ (-ρ₁) = e ^ (-n)`, where
`(1 - θ) β + ρ₁ = 1`, the two weighted values `e ^ (-n θ) K` and `e ^ (n (1 - θ)) K / T` are
`N h ^ (β + ρ₁)` and `N h ^ ρ₁` for `h = T ^ (-θ) K / N`. -/
private theorem level_eq {θ T K n : ℝ} (hT : 0 < T) (hK : 0 < K) (hN : 0 < N)
    (hρ : (1 - θ) * β + ρ₁ = 1) (hF : (K / (N * T)) ^ β * T ^ (-ρ₁) = Real.exp (-n)) :
    Real.exp (-(n * θ)) * K = N * (T ^ (-θ) * K / N) ^ (β + ρ₁) ∧
      Real.exp (n * (1 - θ)) * (K / T) = N * (T ^ (-θ) * K / N) ^ ρ₁ := by
  have hlog := log_eq_of_level hT hK hN hF
  have hh : Real.log (T ^ (-θ) * K / N) = -θ * Real.log T + Real.log K - Real.log N := by
    rw [Real.log_div (by positivity) hN.ne', Real.log_mul (by positivity) hK.ne', Real.log_rpow hT]
  constructor <;>
    refine Real.log_injOn_pos (mem_Ioi.2 (by positivity)) (mem_Ioi.2 (by positivity)) ?_
  · rw [Real.log_mul (Real.exp_pos _).ne' hK.ne', Real.log_exp, Real.log_mul hN.ne' (by positivity),
      Real.log_rpow (by positivity), hh]
    linear_combination (-θ) * hlog + (Real.log N - Real.log K) * hρ
  · rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.log_div hK.ne' hT.ne',
      Real.log_mul hN.ne' (by positivity), Real.log_rpow (by positivity), hh]
    linear_combination (1 - θ) * hlog + (Real.log T - Real.log K + Real.log N) * hρ

/-- Consecutive level points are at least a factor `e ^ (1 / (β + ρ₁))` apart. -/
private theorem mul_exp_inv_le_of_level {T T' K K' n : ℝ} (hT : 0 < T) (hT' : 0 < T') (hK : 0 < K)
    (hKK : K ≤ K') (hN : 0 < N) (hβ : 0 ≤ β) (hβρ : 0 < β + ρ₁)
    (hF : (K / (N * T)) ^ β * T ^ (-ρ₁) = Real.exp (-n))
    (hF' : (K' / (N * T')) ^ β * T' ^ (-ρ₁) = Real.exp (-(n + 1))) :
    T * Real.exp (β + ρ₁)⁻¹ ≤ T' := by
  have h := log_eq_of_level hT hK hN hF
  have h' := log_eq_of_level hT' (hK.trans_le hKK) hN hF'
  have hk := Real.log_le_log hK hKK
  have hgap : 1 ≤ (β + ρ₁) * (Real.log T' - Real.log T) := by
    nlinarith [mul_nonneg hβ (sub_nonneg.2 hk)]
  rw [← Real.exp_log hT, ← Real.exp_log hT', ← Real.exp_add, Real.exp_le_exp]
  linarith [(inv_le_iff_one_le_mul₀' hβρ).2 hgap]

/-- On `[T, T e ^ (1 / P))`, the `K`-method integrand `g(s) = s ^ (-θ) K(s, x)` is at least
`e ^ (-θ / P) g(T)`, so `e ^ (-θ) g(T) ^ P ≤ g(s) ^ P`. -/
private theorem ofReal_exp_neg_mul_eNorm_rpow_le (hθ : 0 ≤ θ) {P T s : ℝ} (hP : 0 < P)
    (hT : 0 < T) (hs : s ∈ Ico T (T * Real.exp P⁻¹)) :
    ENNReal.ofReal (Real.exp (-θ)) * ‖T ^ (-θ) * C.kFunctional T x‖ₑ ^ P ≤
      ‖s ^ (-θ) * C.kFunctional s x‖ₑ ^ P := by
  have hs0 : 0 < s := hT.trans_le hs.1
  have hg (r : ℝ) (hr : 0 < r) : 0 ≤ r ^ (-θ) * C.kFunctional r x :=
    mul_nonneg (Real.rpow_nonneg hr.le _) (kFunctional_nonneg hr.le)
  have h1 : Real.exp (-θ / P) * T ^ (-θ) ≤ s ^ (-θ) :=
    calc Real.exp (-θ / P) * T ^ (-θ) = (T * Real.exp P⁻¹) ^ (-θ) := by
          rw [Real.mul_rpow hT.le (Real.exp_pos _).le, ← Real.exp_mul, mul_comm]
          ring_nf
      _ ≤ s ^ (-θ) := Real.rpow_le_rpow_of_nonpos hs0 hs.2.le (neg_nonpos.2 hθ)
  have h2 : Real.exp (-θ / P) * (T ^ (-θ) * C.kFunctional T x) ≤ s ^ (-θ) * C.kFunctional s x := by
    rw [← mul_assoc]
    exact mul_le_mul h1 (kFunctional_mono hT.le hs.1 x) (kFunctional_nonneg hT.le)
      (Real.rpow_nonneg hs0.le _)
  have h3 : Real.exp (-θ) * (T ^ (-θ) * C.kFunctional T x) ^ P =
      (Real.exp (-θ / P) * (T ^ (-θ) * C.kFunctional T x)) ^ P := by
    rw [Real.mul_rpow (Real.exp_pos _).le (hg T hT), ← Real.exp_mul, div_mul_cancel₀ _ hP.ne']
  rw [Real.eNorm_of_nonneg (hg T hT), Real.eNorm_of_nonneg (hg s hs0),
    ENNReal.ofReal_rpow_of_nonneg (hg T hT) hP.le, ENNReal.ofReal_rpow_of_nonneg (hg s hs0) hP.le,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, h3]
  exact ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow (mul_nonneg (Real.exp_pos _).le (hg T hT)) h2 hP.le)

/-- Let `t n > 0` increase by at least the factor `e ^ (1 / P)` at each step, where `P = q.toReal`
for a finite exponent `q ≠ 0`. Then the values `t n ^ (-θ) K(t n, x)` of the `K`-method integrand
have `ℓ^q` norm at most `(P e ^ θ) ^ (1 / P) ‖x‖_{θ,q}`: on `[t n, t n e ^ (1 / P))`, a set of
mass `1 / P`, the integrand is at least `e ^ (-θ / P)` times its value at `t n`. -/
private theorem eLpNorm_count_le_kMethodENorm (hθ : 0 ≤ θ) {q : ℝ≥0∞} (hq : q ≠ 0)
    (hq_top : q ≠ ∞) {t : ℤ → ℝ} (ht : ∀ n, 0 < t n) (hmono : Monotone t)
    (hgap : ∀ n, t n * Real.exp q.toReal⁻¹ ≤ t (n + 1)) :
    eLpNorm (fun n ↦ t n ^ (-θ) * C.kFunctional (t n) x) q Measure.count ≤
      ENNReal.ofReal ((q.toReal * Real.exp θ) ^ q.toReal⁻¹) * C.kMethodENorm θ q x := by
  set P := q.toReal
  have hP : 0 < P := ENNReal.toReal_pos hq hq_top
  set g : ℝ → ℝ := fun s ↦ s ^ (-θ) * C.kFunctional s x
  set J : ℤ → Set ℝ := fun n ↦ Ico (t n) (t n * Real.exp P⁻¹)
  have hJ (n : ℤ) : multHaar (J n) = ENNReal.ofReal P⁻¹ := by
    rw [multHaar_Ico (ht n) (le_mul_of_one_le_right (ht n).le
        (Real.one_le_exp (inv_nonneg.2 hP.le))), Real.log_mul (ht n).ne' (Real.exp_pos _).ne',
      Real.log_exp, add_sub_cancel_left]
  -- the sets `J n ⊆ [t n, t (n + 1))` are disjoint
  have hdisj : Pairwise (Function.onFun Disjoint J) := by
    have key (m n : ℤ) (hmn : m < n) : Disjoint (J m) (J n) := Set.disjoint_left.2 fun s hm hn ↦
      (hm.2.trans_le ((hgap m).trans (hmono (Int.add_one_le_iff.2 hmn)))).not_ge hn.1
    intro m n hmn
    rcases hmn.lt_or_gt with h | h
    · exact key m n h
    · exact (key n m h).symm
  -- on `J n`, `g ≥ e ^ (-θ / P) g (t n)`
  have hlow (n : ℤ) (s : ℝ) (hs : s ∈ J n) :
      ENNReal.ofReal (Real.exp (-θ)) * ‖g (t n)‖ₑ ^ P ≤ ‖g s‖ₑ ^ P :=
    ofReal_exp_neg_mul_eNorm_rpow_le hθ hP (ht n) hs
  have hconst : ENNReal.ofReal (P * Real.exp θ) * ENNReal.ofReal (Real.exp (-θ)) *
      ENNReal.ofReal P⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), Real.exp_neg]
    field_simp
    exact ENNReal.ofReal_one
  have hsum : ∑' n, ‖g (t n)‖ₑ ^ P ≤
      ENNReal.ofReal (P * Real.exp θ) * ∫⁻ s, ‖g s‖ₑ ^ P ∂multHaar :=
    calc ∑' n, ‖g (t n)‖ₑ ^ P = ∑' n, ENNReal.ofReal (P * Real.exp θ) *
          ∫⁻ _ in J n, ENNReal.ofReal (Real.exp (-θ)) * ‖g (t n)‖ₑ ^ P ∂multHaar := by
          refine tsum_congr fun n ↦ ?_
          rw [setLIntegral_const, hJ]
          calc ‖g (t n)‖ₑ ^ P = (ENNReal.ofReal (P * Real.exp θ) *
                ENNReal.ofReal (Real.exp (-θ)) * ENNReal.ofReal P⁻¹) * ‖g (t n)‖ₑ ^ P := by
                rw [hconst, one_mul]
            _ = _ := by ring
      _ ≤ ∑' n, ENNReal.ofReal (P * Real.exp θ) * ∫⁻ s in J n, ‖g s‖ₑ ^ P ∂multHaar :=
          tsum_le_tsum fun n ↦ by gcongr _ * ?_; exact setLIntegral_mono' measurableSet_Ico (hlow n)
      _ = ENNReal.ofReal (P * Real.exp θ) * ∫⁻ s in ⋃ n, J n, ‖g s‖ₑ ^ P ∂multHaar := by
          rw [ENNReal.tsum_mul_left, lintegral_iUnion (fun n ↦ measurableSet_Ico) hdisj]
      _ ≤ _ := by gcongr _ * ?_; exact setLIntegral_le_lintegral _ _
  rw [eLpNorm_count_eq_tsum hq hq_top, kMethodENorm_def,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hq hq_top
      (aestronglyMeasurable_rpow_neg_mul_kFunctional θ x),
    ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (inv_nonneg.2 hP.le), one_div,
    ← ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hP.le)]
  exact ENNReal.rpow_le_rpow hsum (inv_nonneg.2 hP.le)

end FiniteExponents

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
  refine isMeanRepresentation_iff.2
    ⟨(stronglyMeasurable_comp_floor_log v).aestronglyMeasurable, hint, ?_⟩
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

/-- Let `x = aₙ + bₙ` be decompositions with `aₙ → x` as `n → ∞` and `aₙ → 0` as `n → -∞` in the
sum space. The function equal to `(aₙ₊₁ - aₙ, bₙ - bₙ₊₁)` on `[e ^ n, e ^ (n + 1))` is a mean
representation of `x` as soon as its two weighted norms are finite. -/
private theorem isMeanRepresentation_telescopingPiece [CompleteSpace C.SumSpace]
    (hθ : θ ∈ Ioo 0 1) {p₀ p₁ : ℝ≥0∞} (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁) {a : ℤ → X₀} {b : ℤ → X₁}
    (hab : ∀ n, C.fstToSum (a n) + C.sndToSum (b n) = x)
    (hA : Tendsto (fun N : ℕ ↦ C.fstToSum (a N)) atTop (𝓝 x))
    (hA' : Tendsto (fun N : ℕ ↦ C.fstToSum (a (-N))) atTop (𝓝 0))
    (h₀ : C.meanENormFst θ p₀ (fun t ↦ telescopingPiece hab ⌊Real.log t⌋) < ⊤)
    (h₁ : C.meanENormSnd θ p₁ (fun t ↦ telescopingPiece hab ⌊Real.log t⌋) < ⊤) :
    C.IsMeanRepresentation (fun t ↦ telescopingPiece hab ⌊Real.log t⌋) x :=
  isMeanRepresentation_comp_floor_log (A := fun n ↦ C.fstToSum (a n))
    (fun n ↦ by rw [interFst_telescopingPiece, map_sub]) hA hA'
    (integrable_fstToSum_of_meanENorm_lt_top hθ hp₀ hp₁
      (stronglyMeasurable_comp_floor_log _).aestronglyMeasurable h₀ h₁)

/-- **The partition construction.** Let `x = aₙ + bₙ` be decompositions with `aₙ → x` as
`n → ∞` and `aₙ → 0` as `n → -∞` in the sum space. The representation equal to
`(aₙ₊₁ - aₙ, bₙ - bₙ₊₁)` on `[e ^ n, e ^ (n + 1))` bounds the second mean by every finite common
bound `B` of its two weighted norms. -/
private theorem secondMean_le_of_telescopingPiece [CompleteSpace C.SumSpace] (hθ : θ ∈ Ioo 0 1)
    {p₀ p₁ : ℝ≥0∞} (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁) {a : ℤ → X₀} {b : ℤ → X₁}
    (hab : ∀ n, C.fstToSum (a n) + C.sndToSum (b n) = x)
    (hA : Tendsto (fun N : ℕ ↦ C.fstToSum (a N)) atTop (𝓝 x))
    (hA' : Tendsto (fun N : ℕ ↦ C.fstToSum (a (-N))) atTop (𝓝 0)) {B : ℝ≥0∞} (hB : B < ⊤)
    (h₀ : C.meanENormFst θ p₀ (fun t ↦ telescopingPiece hab ⌊Real.log t⌋) ≤ B)
    (h₁ : C.meanENormSnd θ p₁ (fun t ↦ telescopingPiece hab ⌊Real.log t⌋) ≤ B) :
    C.secondMean θ p₀ p₁ x ≤ B :=
  (secondMean_le (isMeanRepresentation_telescopingPiece hθ hp₀ hp₁ hab hA hA' (h₀.trans_lt hB)
    (h₁.trans_lt hB))).trans (max_le h₀ h₁)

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
  set u : ℝ → C.inter := fun t ↦ telescopingPiece hab ⌊Real.log t⌋
  have hc0 : 0 ≤ c := zero_le_one.trans hc.le
  have hpt (t : ℝ) (ht : 0 < t) := norm_sub_le_of_floor_log hc0 hle ht
  have hmeas : AEStronglyMeasurable u multHaar :=
    (stronglyMeasurable_comp_floor_log _).aestronglyMeasurable
  have h₀ :
      C.meanENormFst θ p u ≤ ENNReal.ofReal (c * (1 + Real.exp 1)) * C.kMethodENorm θ p x := by
    rw [meanENormFst_def]
    refine eLpNorm_le_ofReal_mul_kMethodENorm
      (aestronglyMeasurable_rpow_mul_norm_interFst hmeas _) fun t ht ↦ ?_
    rw [Real.norm_of_nonneg (by positivity)]
    have := mul_le_mul_of_nonneg_left (hpt t ht).1 (Real.rpow_nonneg ht.le (-θ))
    simp only [u, interFst_telescopingPiece]
    linarith
  have h₁ :
      C.meanENormSnd θ p u ≤ ENNReal.ofReal (c * (1 + Real.exp 1)) * C.kMethodENorm θ p x := by
    rw [meanENormSnd_def]
    refine eLpNorm_le_ofReal_mul_kMethodENorm
      (aestronglyMeasurable_rpow_mul_norm_interSnd hmeas _) fun t ht ↦ ?_
    rw [Real.norm_of_nonneg (by positivity), sub_eq_add_neg, Real.rpow_add ht, Real.rpow_one]
    have := mul_le_mul_of_nonneg_left (hpt t ht).2 (Real.rpow_nonneg ht.le (-θ))
    simp only [u, interSnd_telescopingPiece]
    linarith
  obtain ⟨hdecay₀, hdecay₁⟩ := tendsto_of_decomposition hθ hp hx hc0 (t := fun n : ℤ ↦ Real.exp n)
    (fun n ↦ Real.exp_pos n) (by simpa using tendsto_natCast_atTop_atTop)
    (by simpa using tendsto_natCast_atTop_atTop) hab hle
  exact secondMean_le_of_telescopingPiece hθ hp hp hab hdecay₀ hdecay₁
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hx) h₀ h₁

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
  set u : ℝ → C.inter := fun s ↦ telescopingPiece hab ⌊Real.log s⌋
  have hmeas : AEStronglyMeasurable u multHaar :=
    (stronglyMeasurable_comp_floor_log _).aestronglyMeasurable
  have hIco (s : ℝ) (hs : 0 < s) :
      s ∈ Ico (Real.exp ⌊Real.log s⌋) (Real.exp (⌊Real.log s⌋ + 1)) :=
    (Real.floor_log_eq_iff_mem_Ico hs _).1 rfl
  have hp₀0 : p₀ ≠ 0 := (zero_lt_one.trans_le hp₀).ne'
  have hsum := (tsum_ofReal_mul_exp_rpow_le (sub_pos.2 hθ.2) hl
    (ENNReal.toReal_pos hp₀0 hp₀_top) hanti fun n _ ↦ (hkt n).ge).trans
      ((by gcongr : ENNReal.ofReal (2 ^ p₀.toReal) * _ ≤
        ENNReal.ofReal (2 ^ p₀.toReal) * 1).trans_eq (mul_one _))
  have h₀ : C.meanENormFst θ p₀ u ≤ ENNReal.ofReal (4 * Real.exp 1 * c * l) := by
    refine (meanENormFst_le_of_le_floor_log hp₀0 hp₀_top hmeas (B := 2 * c * l * Real.exp θ)
      (by positivity) (fun s hs ↦ by
        simpa only [u, interFst_telescopingPiece] using
          rpow_neg_mul_norm_sub_le hθ.1.le hc hkK ht hkt htmono hle (hIco s hs).1) hsum).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have := Real.exp_le_exp.2 hθ.2.le
    nlinarith [mul_nonneg hc hl.le]
  have h₁ : C.meanENormSnd θ ∞ u ≤ ENNReal.ofReal (4 * Real.exp 1 * c * l) := by
    rw [meanENormSnd_def,
      eLpNorm_exponent_top (aestronglyMeasurable_rpow_mul_norm_interSnd hmeas _)]
    refine eLpNormEssSup_le_of_ae_bound (ae_pos_multHaar.mono fun s hs ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hs.le _) (norm_nonneg _))]
    have hs₁ : s ^ (1 - θ) * ‖C.interSnd (u s)‖ ≤ c * l * (Real.exp (1 - θ) + 1) := by
      simpa only [u, interSnd_telescopingPiece] using
        rpow_one_sub_mul_norm_sub_le hθ.2.le hc hkK ht hkt hle (hIco s hs)
    refine hs₁.trans ?_
    have h4 : Real.exp (1 - θ) + 1 ≤ 4 * Real.exp 1 := by
      have := Real.exp_le_exp.2 (sub_le_self 1 hθ.1.le)
      linarith [Real.add_one_le_exp (1 : ℝ)]
    nlinarith [mul_le_mul_of_nonneg_left h4 (mul_nonneg hc hl.le)]
  obtain ⟨hdecay₀, hdecay₁⟩ := tendsto_fstToSum_of_levels hθ.2 hc hl hkK hanti hk0 ht hkt hab hle
  exact secondMean_le_of_telescopingPiece hθ hp₀ le_top hab hdecay₀ hdecay₁ ENNReal.ofReal_lt_top
    h₀ h₁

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
  -- level points `t n` with `k (t n) / t n = l e ^ (-n (1 - θ))`
  obtain ⟨t, ht, hkt, htmono⟩ :=
    ContinuousOn.exists_monotone_eq_of_antitoneOn (F := fun s ↦ k s / s)
      (hcont.div continuousOn_id fun s hs ↦ ne_of_gt hs) hanti h0 hinf
      (y := fun n : ℤ ↦ l * Real.exp (-(n * (1 - θ)))) (fun n ↦ by positivity)
      fun m n hmn ↦ mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg
        (mul_le_mul_of_nonneg_right (Int.cast_le.2 hmn) (sub_pos.2 hθ.2).le))) hl.le
  obtain ⟨a₀, a₁, ha, hle⟩ := exists_decomposition_le_mul hc x
  have hkmeas : AEStronglyMeasurable (fun s ↦ s ^ (-θ) * k s) multHaar :=
    ((continuousOn_id.rpow_const fun s hs ↦ Or.inl (ne_of_gt hs)).mul
      hcont).aestronglyMeasurable_multHaar
  have hp₀0 : p₀ ≠ 0 := (zero_lt_one.trans_le hp₀).ne'
  set P := p₀.toReal / (1 - θ)
  have hP : 0 < P := div_pos (ENNReal.toReal_pos hp₀0 hp₀_top) (sub_pos.2 hθ.2)
  have hpP : p = ENNReal.ofReal P := eq_ofReal_toReal_div_of_inv_eq_mul_inv hp₀_top hθ.2 hp
  -- `∫ (t ^ (1 - θ) (k t / t) / l) ^ P dt / t = l ^ (-P) ∫ (t ^ (-θ) k t) ^ P dt / t ≤ 1`
  have hI : ∫⁻ s, ENNReal.ofReal ((s ^ (1 - θ) * (k s / s) / l) ^ P) ∂multHaar ≤ 1 := by
    have h := lintegral_rpow_sub_mul_rpow_enorm_le 0 (hpP ▸ (ENNReal.ofReal_pos.2 hP).ne')
      (hpP ▸ ENNReal.ofReal_ne_top) (ENNReal.ofReal_pos.2 hl).ne' ENNReal.ofReal_ne_top hkmeas hN
    rw [ENNReal.rpow_zero, hpP, ENNReal.toReal_ofReal hP.le, zero_sub] at h
    refine le_of_eq_of_le (lintegral_congr_ae (ae_pos_multHaar.mono fun s (hs : 0 < s) ↦ ?_)) h
    have hy : 0 ≤ s ^ (-θ) * k s :=
      mul_nonneg (Real.rpow_nonneg hs.le _) ((kFunctional_nonneg hs.le).trans (hkK s hs))
    have hid : s ^ (1 - θ) * (k s / s) = s ^ (-θ) * k s := by
      rw [Real.rpow_sub hs, Real.rpow_one, Real.rpow_neg hs.le]
      field_simp
    dsimp only
    rw [hid, Real.eNorm_eq_ofReal hy, ENNReal.ofReal_rpow_of_nonneg hy hP.le,
      ENNReal.ofReal_rpow_of_pos hl, ← ENNReal.ofReal_mul (Real.rpow_nonneg hl.le _),
      Real.div_rpow hy hl.le, Real.rpow_neg hl.le, div_eq_inv_mul]
  exact secondMean_top_le_of_levels hθ hp₀ hp₀_top (zero_lt_one.trans hc).le hl hkK hanti hk0 hI
    ht hkt (fun n ↦ htmono (Int.le_add_one le_rfl)) (a := fun n ↦ a₀ (t n))
    (b := fun n ↦ a₁ (t n)) (fun n ↦ ha _ (ht n)) fun n ↦ hle _ (ht n)

/-- For `κ > 0`, the majorant `K(t, x) + κ t ψ(t)` of the `K`-functional gives
`secondMean θ p₀ ∞ x ≤ 4 e (1 + κ) (‖x‖_{θ,p} + κ G + κ)`, where `G` is the norm of
`t ^ (-θ) t ψ(t)`. -/
private theorem secondMean_top_le_add_mul (hθ : θ ∈ Ioo 0 1) (hp₀ : 1 ≤ p₀) (hp₀_top : p₀ ≠ ∞)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹) (hx : C.kMethodENorm θ p x ≠ ⊤) {κ : ℝ}
    (hκ : 0 < κ) :
    C.secondMean θ p₀ ∞ x ≤ ENNReal.ofReal (4 * Real.exp 1 * (1 + κ) *
      ((C.kMethodENorm θ p x).toReal + κ *
        (eLpNorm (fun t ↦ t ^ (-θ) * (t * levelWeight θ t)) p multHaar).toReal + κ)) := by
  obtain ⟨⟨hp₀p, -⟩, hp_top⟩ := mem_Icc_and_ne_top_of_inv_eq le_top hp₀_top hθ (by simpa using hp)
  have hp1 : 1 ≤ p := hp₀.trans hp₀p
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
      have he : -(1 - θ) + -θ = -1 := by ring
      rw [← mul_assoc, ← Real.rpow_add hs, he, Real.rpow_neg_one,
        inv_mul_eq_div]
    simpa using (((tendsto_rpow_neg_atTop (sub_pos.2 hθ.2)).mul hinf).congr' hK).add
      ((tendsto_levelWeight_atTop hθ.2).const_mul κ)
  · -- `K(t, x) = t ^ θ (t ^ (-θ) K(t, x)) → 0` at `0`
    have hθ0 := tendsto_rpow_nhdsGT_zero hθ.1
    have hK : (fun s ↦ s ^ θ * (s ^ (-θ) * C.kFunctional s x)) =ᶠ[𝓝[>] 0]
        fun s ↦ C.kFunctional s x := eventually_mem_nhdsWithin.mono fun s (hs : 0 < s) ↦ by
      dsimp only
      rw [← mul_assoc, ← Real.rpow_add hs, add_neg_cancel, Real.rpow_zero, one_mul]
    simpa using ((hθ0.mul h0).congr' hK).add
      ((tendsto_mul_levelWeight_nhdsGT_zero hθ.1).const_mul κ)

/-- **The second mean with an infinite second exponent is bounded by the `K`-method norm.** For a
compatible couple in a T₁ ambient space with complete sum space, `0 < θ < 1`, `1 ≤ p₀ ≤ ∞` and
`1 / p = (1 - θ) / p₀`, every element `x` of the sum space satisfies
`secondMean θ p₀ ∞ x ≤ 4 e ‖x‖_{θ,p}`; the right side is infinite unless `x ∈ (X₀, X₁)_{θ,p}`.
Since `4 e < 12`, this is the bound `M(x) ≤ 12 K(x)` of Lions and Peetre for these exponents. -/
theorem secondMean_top_le_four_mul_exp_one_mul_kMethodENorm (hθ : θ ∈ Ioo 0 1) (hp₀ : 1 ≤ p₀)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹) (x : C.SumSpace) :
    C.secondMean θ p₀ ∞ x ≤ ENNReal.ofReal (4 * Real.exp 1) * C.kMethodENorm θ p x := by
  rcases eq_or_ne p₀ ∞ with rfl | hp₀_top
  · -- for `p₀ = ∞` also `p = ∞`, the diagonal case, and `1 + e ≤ 4 e`
    obtain rfl : p = ∞ := by simpa using hp
    refine (secondMean_le_one_add_exp_one_mul_kMethodENorm hθ le_top x).trans ?_
    gcongr
    linarith [Real.one_le_exp zero_le_one (x := 1)]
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

/-- For `0 < θ < 1`, `1 ≤ p₀ ≤ ∞` and `1 / p = (1 - θ) / p₀`, every element of the real
interpolation space `(X₀, X₁)_{θ,p}` has finite second mean with the exponents `p₀` and `∞`. -/
theorem secondMean_top_lt_top_of_mem_kMethod (hθ : θ ∈ Ioo 0 1) (hp₀ : 1 ≤ p₀)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹) (hx : x ∈ C.kMethod θ p) :
    C.secondMean θ p₀ ∞ x < ⊤ :=
  (secondMean_top_le_four_mul_exp_one_mul_kMethodENorm hθ hp₀ hp x).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (mem_kMethod_iff.1 hx))

end InfiniteExponent

/-! ### Finite exponents: the construction -/

section FiniteExponents

variable {p₀ p₁ : ℝ≥0∞}

omit [NormedAlgebra ℝ 𝕜] [NormedSpace ℝ X₀] [IsScalarTower ℝ 𝕜 X₀] [NormedSpace ℝ X₁]
  [IsScalarTower ℝ 𝕜 X₁] [T1Space V] [CompleteSpace C.SumSpace] in
/-- A function bounded at each `s > 0` by `A h(⌊log s⌋ + k) ^ ρ`, with `h ≥ 0`, has
`L^q(dt / t)` seminorm at most `A ‖h‖_{ℓ^r} ^ ρ` when `q ρ = r`. -/
private theorem eLpNorm_le_of_le_rpow_floor_log {f : ℝ → ℝ} (hf : AEStronglyMeasurable f multHaar)
    {h : ℤ → ℝ} (hh : ∀ n, 0 ≤ h n) {A ρ : ℝ} (hA : 0 ≤ A) (hρ : 0 < ρ) (k : ℤ)
    {q r : ℝ≥0∞} (hqr : q * ENNReal.ofReal ρ = r)
    (hfh : ∀ s, 0 < s → ‖f s‖ ≤ A * h (⌊Real.log s⌋ + k) ^ ρ) :
    eLpNorm f q multHaar ≤ ENNReal.ofReal A * eLpNorm h r Measure.count ^ ρ :=
  calc eLpNorm f q multHaar ≤ eLpNorm (fun n ↦ A * h (n + k) ^ ρ) q Measure.count :=
        eLpNorm_multHaar_le_eLpNorm_count_of_le_floor_log hf (fun s hs ↦ eNorm_le_iff_norm_le.2
          ((hfh s hs).trans_eq
            (Real.norm_of_nonneg (mul_nonneg hA (Real.rpow_nonneg (hh _) _))).symm)) q
    _ = ENNReal.ofReal A * eLpNorm (fun n ↦ h n ^ ρ) q Measure.count := by
        rw [show (fun n ↦ A * h (n + k) ^ ρ) = A • fun n ↦ h (n + k) ^ ρ from rfl,
          eLpNorm_const_smul, Real.eNorm_of_nonneg hA]
        exact congrArg _ (eLpNorm_comp_equiv_count (Equiv.addRight k) fun n ↦ h n ^ ρ)
    _ = ENNReal.ofReal A * eLpNorm h r Measure.count ^ ρ := by
        rw [← hqr, ← eLpNorm_norm_rpow h .of_discrete hρ]
        simp only [Real.norm_of_nonneg (hh _)]

omit [NormedAlgebra ℝ 𝕜] [NormedSpace ℝ X₀] [IsScalarTower ℝ 𝕜 X₀] [NormedSpace ℝ X₁]
  [IsScalarTower ℝ 𝕜 X₁] [T1Space V] [CompleteSpace C.SumSpace] in
/-- The weighted norms of the representation built from decompositions at level points: with
`h n = t n ^ (-θ) K(t n, x) / N` and `Λ = ‖h‖_{ℓ^p}`, the first weighted norm is at most
`2 c e ^ θ N Λ ^ (β + ρ₁)` and the second at most `2 c e ^ (1 - θ) N Λ ^ ρ₁`. -/
private theorem meanENorm_telescopingPiece_le_of_levels (hθ : θ ∈ Ioo 0 1) {β ρ₁ N c : ℝ}
    (hβ : 0 ≤ β) (hρ₁ : 0 < ρ₁) (hρ : (1 - θ) * β + ρ₁ = 1) (hN : 0 < N) (hc : 0 ≤ c)
    (hp₀p : p₀ * ENNReal.ofReal (β + ρ₁) = p) (hp₁p : p₁ * ENNReal.ofReal ρ₁ = p)
    {t : ℤ → ℝ} (ht : ∀ n, 0 < t n) (hmono : Monotone t) (hK : ∀ n, 0 < C.kFunctional (t n) x)
    (hFt : ∀ n : ℤ, (C.kFunctional (t n) x / (N * t n)) ^ β * t n ^ (-ρ₁) = Real.exp (-n))
    {a : ℤ → X₀} {b : ℤ → X₁} (hab : ∀ n, C.fstToSum (a n) + C.sndToSum (b n) = x)
    (hle : ∀ n, ‖a n‖ + t n * ‖b n‖ ≤ c * C.kFunctional (t n) x) :
    C.meanENormFst θ p₀ (fun s ↦ telescopingPiece hab ⌊Real.log s⌋) ≤
        ENNReal.ofReal (2 * c * Real.exp θ * N) * eLpNorm
          (fun n ↦ t n ^ (-θ) * C.kFunctional (t n) x / N) p Measure.count ^ (β + ρ₁) ∧
      C.meanENormSnd θ p₁ (fun s ↦ telescopingPiece hab ⌊Real.log s⌋) ≤
        ENNReal.ofReal (2 * c * Real.exp (1 - θ) * N) * eLpNorm
          (fun n ↦ t n ^ (-θ) * C.kFunctional (t n) x / N) p Measure.count ^ ρ₁ := by
  set K : ℤ → ℝ := fun n ↦ C.kFunctional (t n) x
  have hh (n : ℤ) : 0 ≤ t n ^ (-θ) * K n / N :=
    div_nonneg (mul_nonneg (Real.rpow_nonneg (ht n).le _) (hK n).le) hN.le
  have heq (n : ℤ) : Real.exp (-(n * θ)) * K n = N * (t n ^ (-θ) * K n / N) ^ (β + ρ₁) ∧
      Real.exp (n * (1 - θ)) * (K n / t n) = N * (t n ^ (-θ) * K n / N) ^ ρ₁ :=
    level_eq (ht n) (hK n) hN hρ (hFt n)
  have hmeas : AEStronglyMeasurable (fun s ↦ telescopingPiece hab ⌊Real.log s⌋) multHaar :=
    (stronglyMeasurable_comp_floor_log _).aestronglyMeasurable
  have hIco (s : ℝ) (hs : 0 < s) :
      s ∈ Ico (Real.exp ⌊Real.log s⌋) (Real.exp (⌊Real.log s⌋ + 1)) :=
    (Real.floor_log_eq_iff_mem_Ico hs _).1 rfl
  have hKmono (n : ℤ) : K n ≤ K (n + 1) :=
    kFunctional_mono (ht n).le (hmono (Int.le_add_one le_rfl)) x
  have hKanti (n : ℤ) : K (n + 1) / t (n + 1) ≤ K n / t n :=
    antitoneOn_kFunctional_div x (ht n) (ht (n + 1)) (hmono (Int.le_add_one le_rfl))
  have ha (n : ℤ) : ‖a n‖ ≤ c * K n := by nlinarith [hle n, ht n, norm_nonneg (b n)]
  have hb (n : ℤ) : ‖b n‖ ≤ c * (K n / t n) := by
    rw [mul_div_assoc', le_div_iff₀ (ht n)]
    nlinarith [hle n, norm_nonneg (a n)]
  constructor
  · rw [meanENormFst_def]
    refine eLpNorm_le_of_le_rpow_floor_log (aestronglyMeasurable_rpow_mul_norm_interFst hmeas _)
      hh (by positivity) (by linarith) 1 hp₀p fun s hs ↦ ?_
    rw [Real.norm_of_nonneg (by positivity), interFst_telescopingPiece, mul_assoc _ N,
      ← (heq _).1]
    exact rpow_neg_mul_norm_sub_le_of_le hθ.1.le hc (hIco s hs).1 ha (hKmono _)
  · rw [meanENormSnd_def]
    refine eLpNorm_le_of_le_rpow_floor_log (aestronglyMeasurable_rpow_mul_norm_interSnd hmeas _)
      hh (by positivity) hρ₁ 0 hp₁p fun s hs ↦ ?_
    rw [Real.norm_of_nonneg (by positivity), interSnd_telescopingPiece, add_zero, mul_assoc _ N,
      ← (heq _).2]
    exact rpow_one_sub_mul_norm_sub_le_of_le hθ.2.le hc hs (hIco s hs).2.le hb (hKanti _)

/-- For `θ ∈ [0, 1]`, `(1 - θ) ρ₀ + θ ρ₁ = 1` and `Λ ≤ e`, weighted norms bounded by
`B e ^ θ Λ ^ ρ₀` and `B e ^ (1 - θ) Λ ^ ρ₁` have weighted geometric mean at most `B e ^ (3 / 2)`. -/
private theorem rpow_mul_rpow_le_of_le {ρ₀ ρ₁ B : ℝ} (hθ : θ ∈ Icc 0 1) (hρ₀ : 0 ≤ ρ₀)
    (hρ₁ : 0 ≤ ρ₁) (hρ : (1 - θ) * ρ₀ + θ * ρ₁ = 1) (hB : 0 ≤ B) {Λ A₀ A₁ : ℝ≥0∞}
    (hΛ : Λ ≤ ENNReal.ofReal (Real.exp 1)) (h₀ : A₀ ≤ ENNReal.ofReal (B * Real.exp θ) * Λ ^ ρ₀)
    (h₁ : A₁ ≤ ENNReal.ofReal (B * Real.exp (1 - θ)) * Λ ^ ρ₁) :
    A₀ ^ (1 - θ) * A₁ ^ θ ≤ ENNReal.ofReal (B * Real.exp (3 / 2)) := by
  have hθ' : 0 ≤ 1 - θ := sub_nonneg.2 hθ.2
  -- `Λ ^ ρ ≤ e ^ ρ`
  have hpow {ρ : ℝ} (hρ : 0 ≤ ρ) (y : ℝ) (hy : 0 ≤ y) :
      ENNReal.ofReal y * Λ ^ ρ ≤ ENNReal.ofReal (y * Real.exp ρ) := by
    rw [ENNReal.ofReal_mul hy, ← Real.exp_one_rpow ρ,
      ← ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos 1).le hρ]
    gcongr
  calc A₀ ^ (1 - θ) * A₁ ^ θ ≤ ENNReal.ofReal (B * Real.exp θ * Real.exp ρ₀) ^ (1 - θ) *
        ENNReal.ofReal (B * Real.exp (1 - θ) * Real.exp ρ₁) ^ θ :=
        mul_le_mul' (ENNReal.rpow_le_rpow (h₀.trans (hpow hρ₀ _ (by positivity))) hθ')
          (ENNReal.rpow_le_rpow (h₁.trans (hpow hρ₁ _ (by positivity))) hθ.1)
    _ = ENNReal.ofReal (B * Real.exp (2 * θ * (1 - θ) + 1)) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hθ',
          ENNReal.ofReal_rpow_of_nonneg (by positivity) hθ.1, ← ENNReal.ofReal_mul (by positivity),
          mul_assoc, mul_assoc, Real.mul_rpow hB (by positivity), Real.mul_rpow hB (by positivity),
          ← Real.exp_add, ← Real.exp_add, ← Real.exp_mul, ← Real.exp_mul]
        congr 1
        rw [mul_mul_mul_comm, ← Real.rpow_add' hB (by linarith), sub_add_cancel, Real.rpow_one,
          ← Real.exp_add]
        congr 2
        linear_combination hρ
    _ ≤ ENNReal.ofReal (B * Real.exp (3 / 2)) := by
        gcongr
        nlinarith [sq_nonneg (2 * θ - 1)]

omit [NormedAlgebra ℝ 𝕜] [NormedSpace ℝ X₀] [IsScalarTower ℝ 𝕜 X₀] [NormedSpace ℝ X₁]
  [IsScalarTower ℝ 𝕜 X₁] [T1Space V] [CompleteSpace C.SumSpace] in
/-- At the level points of `(K(s, x) / (N s)) ^ β s ^ (-ρ₁)` with `β + ρ₁ ≤ p.toReal`, where `N` is
the `K`-method norm of `x`, the normalized values `t n ^ (-θ) K(t n, x) / N` of the `K`-method
integrand have `ℓ^p` norm at most `e`. -/
private theorem eLpNorm_div_le_exp_one_of_levels (hθ : θ ∈ Ioo 0 1) (hP : 0 < p.toReal)
    (hp_top : p ≠ ∞) {β ρ₁ : ℝ} (hβ : 0 ≤ β) (hρ₁ : 0 < ρ₁) (hβp : β + ρ₁ ≤ p.toReal)
    (hN : 0 < (C.kMethodENorm θ p x).toReal) (hx : C.kMethodENorm θ p x ≠ ⊤) {t : ℤ → ℝ}
    (ht : ∀ n, 0 < t n) (hmono : Monotone t) (hK : ∀ n, 0 < C.kFunctional (t n) x)
    (hFt : ∀ n : ℤ, (C.kFunctional (t n) x / ((C.kMethodENorm θ p x).toReal * t n)) ^ β *
      t n ^ (-ρ₁) = Real.exp (-n)) :
    eLpNorm (fun n ↦ t n ^ (-θ) * C.kFunctional (t n) x / (C.kMethodENorm θ p x).toReal) p
      Measure.count ≤ ENNReal.ofReal (Real.exp 1) := by
  set N := (C.kMethodENorm θ p x).toReal
  set P := p.toReal
  have hβρ : 0 < β + ρ₁ := by linarith
  have hgap (n : ℤ) : t n * Real.exp P⁻¹ ≤ t (n + 1) :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (inv_anti₀ hβρ hβp)) (ht n).le).trans
      (mul_exp_inv_le_of_level (ht n) (ht (n + 1)) (hK n)
        (kFunctional_mono (ht n).le (hmono (Int.le_add_one le_rfl)) x) hN hβ hβρ
        (hFt n) (by simpa using hFt (n + 1)))
  have h := eLpNorm_count_le_kMethodENorm (C := C) (x := x) hθ.1.le
    (fun h ↦ hP.ne' (by simp [P, h])) hp_top ht hmono hgap
  -- `(P e ^ θ) ^ (1 / P) ≤ (e ^ P) ^ (1 / P) = e`
  have hc : (P * Real.exp θ) ^ P⁻¹ ≤ Real.exp 1 := by
    have hle : P * Real.exp θ ≤ Real.exp P :=
      calc P * Real.exp θ ≤ Real.exp (P - 1) * Real.exp 1 :=
            mul_le_mul (by linarith [Real.add_one_le_exp (P - 1)]) (Real.exp_le_exp.2 hθ.2.le)
              (Real.exp_pos _).le (Real.exp_pos _).le
        _ = Real.exp P := by rw [← Real.exp_add, sub_add_cancel]
    calc (P * Real.exp θ) ^ P⁻¹ ≤ Real.exp P ^ P⁻¹ :=
          Real.rpow_le_rpow (by positivity) hle (inv_nonneg.2 hP.le)
      _ = Real.exp 1 := by rw [← Real.exp_mul, mul_inv_cancel₀ hP.ne']
  rw [show (fun n ↦ t n ^ (-θ) * C.kFunctional (t n) x / N) =
      N⁻¹ • fun n ↦ t n ^ (-θ) * C.kFunctional (t n) x by ext n; simp [div_eq_inv_mul],
    eLpNorm_const_smul, Real.eNorm_of_nonneg (inv_nonneg.2 hN.le)]
  calc ENNReal.ofReal N⁻¹ * eLpNorm (fun n ↦ t n ^ (-θ) * C.kFunctional (t n) x) p Measure.count
      ≤ ENNReal.ofReal N⁻¹ * (ENNReal.ofReal ((P * Real.exp θ) ^ P⁻¹) * ENNReal.ofReal N) := by
        rw [ENNReal.ofReal_toReal hx]
        gcongr
    _ = ENNReal.ofReal ((P * Real.exp θ) ^ P⁻¹) := by
        rw [mul_comm (ENNReal.ofReal N⁻¹), mul_assoc, ← ENNReal.ofReal_mul hN.le,
          mul_inv_cancel₀ hN.ne', ENNReal.ofReal_one, mul_one]
    _ ≤ ENNReal.ofReal (Real.exp 1) := ENNReal.ofReal_le_ofReal hc

/-- **The construction for finite exponents.** Let `β ≥ 0` and `ρ₁ > 0` with
`(1 - θ) β + ρ₁ = 1`, `p₀ (β + ρ₁) = p`, `p₁ ρ₁ = p` and `β + ρ₁ ≤ p < ∞`. Near-optimal
decompositions at the level points of `(K(s, x) / (N s)) ^ β s ^ (-ρ₁)`, where `N` is the `K`-method
norm of `x`, give a mean representation of `x`, piecewise constant on the intervals
`[e ^ n, e ^ (n + 1))`, so `secondMean θ p₀ p₁ x ≤ 2 c e ^ (3 / 2) N` for every `c > 1`. -/
private theorem secondMean_le_mul_kMethodENorm_of_levels (hθ : θ ∈ Ioo 0 1) (hp₀ : 1 ≤ p₀)
    {β ρ₁ : ℝ} (hβ : 0 ≤ β) (hρ₁ : 0 < ρ₁) (hρ : (1 - θ) * β + ρ₁ = 1)
    (hp₀p : p₀ * ENNReal.ofReal (β + ρ₁) = p) (hp₁p : p₁ * ENNReal.ofReal ρ₁ = p) (hp_top : p ≠ ∞)
    (hβp : β + ρ₁ ≤ p.toReal) (hx : C.kMethodENorm θ p x ≠ ⊤) {c : ℝ} (hc : 1 < c) :
    C.secondMean θ p₀ p₁ x ≤ ENNReal.ofReal (2 * c * Real.exp (3 / 2)) * C.kMethodENorm θ p x := by
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [secondMean_zero]
    exact zero_le
  have hβρ : 1 ≤ β + ρ₁ := by nlinarith [hθ.1]
  have hp : 1 ≤ p := by
    rw [← hp₀p, ← mul_one 1]
    exact mul_le_mul' hp₀ (ENNReal.one_le_ofReal.2 hβρ)
  have hp₁ : 1 ≤ p₁ := by
    refine hp.trans (hp₁p ▸ mul_le_of_le_one_right' (ENNReal.ofReal_le_one.2 ?_))
    nlinarith [hθ.2]
  have hP : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp_top
  set N := (C.kMethodENorm θ p x).toReal
  have hN : 0 < N := ENNReal.toReal_pos
    ((kMethodENorm_eq_zero_iff (zero_lt_one.trans_le hp).ne').not.2 hx0) hx
  obtain ⟨t, ht, hFt, hmono, htop, hbot⟩ := exists_levels_of_pos (C := C) hx0 hN hβ hρ₁
  have hK (n : ℤ) : 0 < C.kFunctional (t n) x :=
    (kFunctional_nonneg (ht n).le).lt_of_ne' fun h ↦ hx0 ((kFunctional_eq_zero_iff (ht n)).1 h)
  obtain ⟨a₀, a₁, ha, hle⟩ := exists_decomposition_le_mul hc x
  have hab (n : ℤ) : C.fstToSum (a₀ (t n)) + C.sndToSum (a₁ (t n)) = x := ha _ (ht n)
  have hc0 : 0 ≤ c := zero_le_one.trans hc.le
  obtain ⟨h₀, h₁⟩ := meanENorm_telescopingPiece_le_of_levels hθ hβ hρ₁ hρ hN hc0 hp₀p hp₁p ht
    hmono hK hFt hab fun n ↦ hle _ (ht n)
  set Λ := eLpNorm (fun n ↦ t n ^ (-θ) * C.kFunctional (t n) x / N) p Measure.count
  have hΛ : Λ ≤ ENNReal.ofReal (Real.exp 1) :=
    eLpNorm_div_le_exp_one_of_levels hθ hP hp_top hβ hρ₁ hβp hN hx ht hmono hK hFt
  have hΛtop : Λ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hΛ
  obtain ⟨hdecay₀, hdecay₁⟩ := tendsto_of_decomposition hθ hp (lt_top_iff_ne_top.2 hx) hc0 ht
    htop hbot hab fun n ↦ hle _ (ht n)
  have hrep := isMeanRepresentation_telescopingPiece hθ hp₀ hp₁ hab hdecay₀ hdecay₁
    (h₀.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by linarith) hΛtop)))
    (h₁.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.rpow_lt_top_of_nonneg hρ₁.le hΛtop)))
  refine (secondMean_le_rpow_mul_rpow hθ (zero_lt_one.trans_le hp₀).ne'
    (zero_lt_one.trans_le hp₁).ne' hrep).trans ?_
  rw [← ENNReal.ofReal_toReal hx, ← ENNReal.ofReal_mul (by positivity),
    show 2 * c * Real.exp (3 / 2) * N = 2 * c * N * Real.exp (3 / 2) by ring]
  refine rpow_mul_rpow_le_of_le (ρ₀ := β + ρ₁) ⟨hθ.1.le, hθ.2.le⟩ (by linarith) hρ₁.le
    (by linear_combination hρ) (by positivity) hΛ ?_ ?_
  · rwa [show 2 * c * N * Real.exp θ = 2 * c * Real.exp θ * N by ring]
  · rwa [show 2 * c * N * Real.exp (1 - θ) = 2 * c * Real.exp (1 - θ) * N by ring]

/-- **The second mean is bounded by the `K`-method norm** (Lions and Peetre; Hytönen, van Neerven,
Veraar and Weis, Theorem C.3.14). For a compatible couple in a T₁ ambient space with complete sum
space, `0 < θ < 1`, exponents `1 ≤ p₀ ≤ p₁ ≤ ∞` and `1 / p = (1 - θ) / p₀ + θ / p₁`, every element
`x` of the sum space satisfies `secondMean θ p₀ p₁ x ≤ 12 ‖x‖_{θ,p}`; the right side is infinite
unless `x ∈ (X₀, X₁)_{θ,p}`. -/
theorem secondMean_le_twelve_mul_kMethodENorm (hθ : θ ∈ Ioo 0 1) (hp₀ : 1 ≤ p₀) (hle : p₀ ≤ p₁)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (x : C.SumSpace) :
    C.secondMean θ p₀ p₁ x ≤ 12 * C.kMethodENorm θ p x := by
  rcases eq_or_ne p₁ ∞ with rfl | hp₁
  · -- the infinite second exponent, with `4 e < 12`
    rw [ENNReal.inv_top, mul_zero, add_zero] at hp
    refine (secondMean_top_le_four_mul_exp_one_mul_kMethodENorm hθ hp₀ hp x).trans ?_
    gcongr
    rw [show (12 : ℝ≥0∞) = ENNReal.ofReal 12 by norm_num]
    exact ENNReal.ofReal_le_ofReal (by linarith [Real.exp_one_lt_three])
  rcases eq_or_ne (C.kMethodENorm θ p x) ⊤ with hx | hx
  · rw [hx, ENNReal.mul_top (by norm_num)]
    exact le_top
  have hp₀0 : p₀ ≠ 0 := (zero_lt_one.trans_le hp₀).ne'
  have hp₀_top : p₀ ≠ ∞ := ne_top_of_le_ne_top hp₁ hle
  obtain ⟨r₀, r₁, hr₀, hr₁, hr, hp₀r, hp₁r⟩ := exists_mul_ofReal_eq_of_inv_eq hp₀0
    (zero_lt_one.trans_le (hp₀.trans hle)).ne' hp₀_top hp₁ hθ hp
  have hp_top : p ≠ ∞ := (mem_Icc_and_ne_top_of_inv_eq hle hp₀_top hθ hp).2
  -- in real terms `P = P₀ r₀ = P₁ r₁` with `1 ≤ P₀ ≤ P₁`, so `r₁ ≤ r₀ ≤ P`
  have hP₀ : p.toReal = p₀.toReal * r₀ := by
    rw [← hp₀r, ENNReal.toReal_mul, ENNReal.toReal_ofReal hr₀.le]
  have hP₁ : p.toReal = p₁.toReal * r₁ := by
    rw [← hp₁r, ENNReal.toReal_mul, ENNReal.toReal_ofReal hr₁.le]
  have h1 : 1 ≤ p₀.toReal := by simpa using ENNReal.toReal_mono hp₀_top hp₀
  have h2 : p₀.toReal ≤ p₁.toReal := ENNReal.toReal_mono hp₁ hle
  have hr₁₀ : r₁ ≤ r₀ := by nlinarith
  refine (secondMean_le_mul_kMethodENorm_of_levels hθ hp₀ (β := r₀ - r₁) (sub_nonneg.2 hr₁₀) hr₁
    (by linear_combination hr) (by rwa [sub_add_cancel]) hp₁r hp_top
    (by rw [sub_add_cancel]; nlinarith) hx (c := 11 / 10) (by norm_num)).trans ?_
  gcongr
  rw [show (12 : ℝ≥0∞) = ENNReal.ofReal 12 by norm_num]
  refine ENNReal.ofReal_le_ofReal ?_
  -- `e ^ (3 / 2) ≤ 60 / 11`, since `(e ^ (3 / 2)) ^ 2 = e ^ 3 < 27`
  have he : Real.exp (3 / 2) * Real.exp (3 / 2) = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    norm_num
  nlinarith [Real.exp_pos (3 / 2), Real.exp_pos 1, Real.exp_one_lt_three]

end FiniteExponents

end TauCeti.CompatibleCouple
