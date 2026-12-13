/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.Basic
import TauCeti.Analysis.Normed.Interpolation.Exponent
import TauCeti.Analysis.SpecialFunctions.Log.Floor
import TauCeti.Order.Filter.AtTopBot.IntSequence

/-!
# Telescoping mean representations

A sequence `v n` of elements of the intersection `X₀ ∩ X₁` whose images in the sum space telescope,
`v n = A (n + 1) - A n` with `A n → x` at `+∞` and `A n → 0` at `-∞`, gives a mean representation
of `x` equal to `v n` on `[e ^ n, e ^ (n + 1))`, provided it is integrable
(`TauCeti.CompatibleCouple.isMeanRepresentation_comp_floor_log`). This is how decompositions of
`x` along a sequence of parameters produce mean representations, and hence bounds on the second
mean.

## Main definitions and results

* `TauCeti.CompatibleCouple.telescopingPiece`: the increments `(aₙ₊₁ - aₙ, bₙ - bₙ₊₁)` of
  decompositions `x = aₙ + bₙ`, as elements of the intersection.
* `TauCeti.CompatibleCouple.tendsto_fstToSum_of_norm_add_exp_mul_norm_le`: for `0 < θ < 1` and
  `x` of finite `K`-method norm, decompositions controlled by the `K`-functional at parameters
  `e ^ sₙ` with consecutive `sₙ` uniformly apart satisfy `aₙ → x` as `n → ∞` and `aₙ → 0` as
  `n → -∞`.
* `TauCeti.CompatibleCouple.isMeanRepresentation_comp_floor_log`: telescoping sequences give mean
  representations.
-/

public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TauCeti.CompatibleCouple

variable {𝕜 X₀ X₁ V : Type*} [NormedField 𝕜]
  [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀] [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁]
  [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] [ContinuousAdd V]
  {C : CompatibleCouple 𝕜 X₀ X₁ V} {x : C.SumSpace}

section Decompositions

variable {a : ℤ → X₀} {b : ℤ → X₁}

/-- The increments `(aₙ₊₁ - aₙ, bₙ - bₙ₊₁)` of decompositions `x = aₙ + bₙ`, as elements of the
intersection: `aₙ₊₁ - aₙ = bₙ - bₙ₊₁` in the sum space. -/
def telescopingPiece (hab : ∀ n, C.fstToSum (a n) + C.sndToSum (b n) = x) (n : ℤ) : C.inter :=
  ⟨(a (n + 1) - a n, b n - b (n + 1)), by
    have h (m : ℤ) : C.embed₀ (a m) = C.sumSpaceEmbed x - C.embed₁ (b m) := by
      rw [← hab m]; simp
    simp only [mem_inter_iff, map_sub, h]
    abel⟩

/-- A telescoping piece, as a pair, is `(aₙ₊₁ - aₙ, bₙ - bₙ₊₁)`. This is the `simp` form; the
coordinate projections `interFst` and `interSnd` simplify to the components of the pair. -/
@[simp]
theorem coe_telescopingPiece (hab : ∀ n, C.fstToSum (a n) + C.sndToSum (b n) = x) (n : ℤ) :
    (telescopingPiece hab n : X₀ × X₁) = (a (n + 1) - a n, b n - b (n + 1)) :=
  (rfl)

/-- The `X₀`-coordinate of a telescoping piece is `aₙ₊₁ - aₙ`. -/
theorem interFst_telescopingPiece (hab : ∀ n, C.fstToSum (a n) + C.sndToSum (b n) = x)
    (n : ℤ) : C.interFst (telescopingPiece hab n) = a (n + 1) - a n :=
  C.interFst_apply _

/-- The `X₁`-coordinate of a telescoping piece is `bₙ - bₙ₊₁`. -/
theorem interSnd_telescopingPiece (hab : ∀ n, C.fstToSum (a n) + C.sndToSum (b n) = x)
    (n : ℤ) : C.interSnd (telescopingPiece hab n) = b n - b (n + 1) :=
  C.interSnd_apply _

/-- For `0 < θ < 1`, `x` of finite `K`-method norm and parameters `e ^ sₙ` with consecutive `sₙ`
at least `δ > 0` apart, decompositions `x = aₙ + bₙ` with
`‖aₙ‖ + e ^ sₙ ‖bₙ‖ ≤ c K(e ^ sₙ, x)` satisfy `aₙ → x` as `n → ∞` (since `bₙ → 0` in `X₁`) and
`aₙ → 0` as `n → -∞` in the sum space. -/
theorem tendsto_fstToSum_of_norm_add_exp_mul_norm_le [T1Space V] {θ : ℝ} {p : ℝ≥0∞}
    (hθ : θ ∈ Ioo 0 1) (hp : 1 ≤ p) (hx : C.kMethodENorm θ p x < ⊤) {c : ℝ} (hc : 0 ≤ c)
    {s : ℤ → ℝ} {δ : ℝ} (hδ : 0 < δ) (hsδ : ∀ n, s n + δ ≤ s (n + 1))
    (hab : ∀ n, C.fstToSum (a n) + C.sndToSum (b n) = x)
    (hle : ∀ n : ℤ, ‖a n‖ + Real.exp (s n) * ‖b n‖ ≤ c * C.kFunctional (Real.exp (s n)) x) :
    Tendsto (fun N : ℕ ↦ C.fstToSum (a N)) atTop (𝓝 x) ∧
      Tendsto (fun N : ℕ ↦ C.fstToSum (a (-N))) atTop (𝓝 0) := by
  have hs : Tendsto (fun N : ℕ ↦ s N) atTop atTop :=
    (tendsto_atTop_of_add_le_succ hδ hsδ).comp tendsto_natCast_atTop_atTop
  have hs' : Tendsto (fun N : ℕ ↦ s (-N)) atTop atBot :=
    (tendsto_atBot_of_add_le_succ hδ hsδ).comp
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  -- `K(t, x) ≤ M t ^ θ` for all `t > 0`
  have : Fact (1 ≤ p) := ⟨hp⟩
  set y := KMethodSpace.mk x (mem_kMethod_iff.2 hx)
  obtain ⟨M, hM⟩ : ∃ M, ∀ r, C.kFunctional (Real.exp r) x ≤ M * Real.exp (r * θ) := by
    refine ⟨(kMethodConst θ p).toReal⁻¹ * ‖y‖, fun r ↦ ?_⟩
    have h := KMethodSpace.kFunctional_le_rpow_mul y (Real.exp_pos r)
    rwa [KMethodSpace.toSumₗ_mk, ← Real.exp_mul, mul_comm (Real.exp _)] at h
  constructor
  · rw [← tendsto_sub_nhds_zero_iff]
    refine squeeze_zero_norm (a := fun N : ℕ ↦ c * M * Real.exp ((θ - 1) * s N))
      (fun N ↦ ?_) ?_
    · have h := hle N
      have hK := mul_le_mul_of_nonneg_left (hM (s N)) hc
      have hb : ‖C.fstToSum (a N) - x‖ ≤ ‖b N‖ := by
        rw [← hab N, sub_add_cancel_left, norm_neg]
        exact C.norm_sndToSum_le _
      have hN : (θ - 1) * s N = s N * θ - s N := by ring
      rw [hN, Real.exp_sub, mul_div_assoc',
        le_div_iff₀ (Real.exp_pos _)]
      nlinarith [norm_nonneg (a N), norm_nonneg (b N), Real.exp_pos (s N)]
    · have h := (Real.tendsto_exp_atBot.comp (hs.const_mul_atTop_of_neg
        (by linarith [hθ.2] : θ - 1 < 0))).const_mul (c * M)
      rwa [mul_zero] at h
  · refine squeeze_zero_norm (a := fun N : ℕ ↦ c * M * Real.exp (θ * s (-N))) (fun N ↦ ?_) ?_
    · have h := hle (-N)
      have hK := mul_le_mul_of_nonneg_left (hM (s (-N))) hc
      rw [mul_comm (s _) θ] at hK
      nlinarith [C.norm_fstToSum_le (a (-N)), norm_nonneg (b (-N)), Real.exp_pos (s (-N))]
    · have h := (Real.tendsto_exp_atBot.comp (hs'.const_mul_atBot hθ.1)).const_mul (c * M)
      rwa [mul_zero] at h

end Decompositions

variable [NormedAlgebra ℝ 𝕜] [NormedSpace ℝ X₀] [IsScalarTower ℝ 𝕜 X₀] [NormedSpace ℝ X₁]
  [IsScalarTower ℝ 𝕜 X₁] [T1Space V]

/-- **Telescoping mean representations.** If the values `v n` of an intersection-valued sequence
are the increments `A (n + 1) - A n` of a sequence in the sum space tending to `x` at `+∞` and to
`0` at `-∞`, then the function equal to `v n` on `[e ^ n, e ^ (n + 1))` represents `x`, provided it
is integrable in the sum space. -/
theorem isMeanRepresentation_comp_floor_log [CompleteSpace C.SumSpace]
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
    rw [measureReal_def, multHaar_Ico_exp_add, ENNReal.ofReal_one, ENNReal.toReal_one]
  have hset (n : ℤ) : ∫ t in s n, C.fstToSum (C.interFst (v ⌊Real.log t⌋)) ∂multHaar =
      A (n + 1) - A n := by
    have hcongr : Set.EqOn (fun t ↦ C.fstToSum (C.interFst (v ⌊Real.log t⌋)))
        (fun _ ↦ C.fstToSum (C.interFst (v n))) (s n) := fun t ht ↦ by
      simp only [(Real.floor_log_eq_iff_mem_Ico (hpos n ht) n).2 ht]
    rw [setIntegral_congr_fun measurableSet_Ico hcongr, setIntegral_const, hmass, one_smul, hv]
  have hsum : HasSum (fun n ↦ A (n + 1) - A n)
      (∫ t, C.fstToSum (C.interFst (v ⌊Real.log t⌋)) ∂multHaar) := by
    have h := hasSum_integral_iUnion (fun n ↦ measurableSet_Ico) hdisj hint.integrableOn
    rw [multHaar_restrict_iUnion_Ico_exp] at h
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

end TauCeti.CompatibleCouple
