/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Transform.Maximal.PredictableJumps
public import TauCeti.Probability.Martingale.Transform.OperatorField.Basic
import TauCeti.Analysis.Normed.Module.Dual.Functoriality
import TauCeti.Probability.Martingale.Transform.Maximal.ConjugateFactor
import TauCeti.Probability.Martingale.Transform.Normalization
import TauCeti.Probability.Martingale.Transform.OperatorField.DualBound
import TauCeti.Probability.Martingale.Transform.OperatorField.Duality
import TauCeti.Probability.Martingale.Transform.OperatorField.FiniteLevels
import TauCeti.Probability.Martingale.Transform.WeakOne.TwoSided

/-!
# Comparison of strong transform bounds on finite binary filtrations

Let `F` be a finite binary filtration through the horizon `b` (`TauCeti.BinaryFiltrationThrough`):
it reveals finitely many independent fair bits, one per positive time, and stays flat after the
last split. Every martingale for `F` has predictable jump norms through `b`. Paley–Walsh
filtrations are examples (`TauCeti.IsPaleyWalshFiltration.binaryFiltrationThrough`). Suppose
that an operator-valued martingale transform `T` satisfies the strong bound
`‖T g‖_q ≤ K ‖g_b'‖_q` on every finite test `g` on a window `[a', b']`, for one exponent
`1 < q < ∞`. This file bounds `T` at every other exponent `1 < p < ∞` on every window `[a, b]`
ending at the horizon, for the martingales that are almost everywhere constant up to time `a`,
by the smaller of two factors:

* the direct binary factor at `p, q`,
  `2 ^ (1 / p + 1 / q + 1) * (3 * exp 1 + 1) * (1 + p / q) * p'`;
* the same factor at the conjugate exponents `p', q'`, obtained from the adjoint transform.

For the second factor, the coefficients are first normalized, so that their orbits are bounded
by `K`, and then replaced by coefficients that are strongly predictable in operator norm and have
strongly predictable Banach adjoints (`TauCeti.exists_predictable_adjoint_coefficients`). The
strong bound passes to the adjoint transform at `q'`
(`TauCeti.eLpNorm_martingaleTransform_adjoint_le_of_bound`). The binary estimate for martingales
with predictable jump norms (`TauCeti.BinaryFiltrationThrough.eLpNorm_transform_le`)
extrapolates it to `p'`, and duality (`TauCeti.eLpNorm_martingaleTransform_le_of_adjoint_bound`)
returns to `p`. Since the levels of `F` up to time zero are trivial up to null sets, every
martingale agrees almost everywhere on a window `[0, k]` with a finite test, so the bound on finite
tests extends to all martingales on these windows, which is what the two duality theorems need.
For the same reason a transform started at a time `a` agrees almost everywhere with the one started
at time zero when the horizon is nonnegative. When the horizon is negative, both the transform and
the terminal value are almost everywhere constant, so the bound at `q` is the bound at `p`.

The minimum of the two factors is at most `8 * (3 * exp 1 + 1) * (p / q + p' / q')`
(`TauCeti.min_binary_extrapolation_constants_le`).

## Main results

* `TauCeti.BinaryFiltrationThrough.eLpNorm_martingaleTransform_le_min`: a strong bound `K` at `q`
  on finite tests bounds the transform at `p` by the minimum of the direct and the adjoint binary
  factors, times `K`.
* `TauCeti.BinaryFiltrationThrough.eLpNorm_martingaleTransform_le`: the same with the factor
  `8 * (3 * exp 1 + 1) * (p / q + p' / q')`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, proof of Theorem 3.5.4 and Lemma 3.5.15, pp. 223–234.
-/

public section

open MeasureTheory Finset
open scoped ENNReal NNReal

namespace TauCeti

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} {F : Filtration ℤ m} {n : ℕ} {b : ℤ}

namespace BinaryFiltrationThrough

section Comparison

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  {z : Ω → E →L[ℝ] Y} {v : ℤ → Ω → E →L[ℝ] Y} {K : ℝ≥0}

omit [CompleteSpace Y] in
/-- For coefficients supported in the window `(0, n]`, strong bounds `K` at `q` for the
transforms started at time zero on the windows `[0, k]` with `k ≤ n` give the weak Hardy bound
`K` on every window `[a, b]` for the tests vanishing up to time `a`. -/
private theorem eLorentzNorm_sum_le_of_window (hF : BinaryFiltrationThrough μ F n)
    (hsupp : ∀ j ∉ Ioc (0 : ℤ) n, v j = 0) {q : ℝ}
    (hwin : ∀ k : ℤ, 0 ≤ k → k ≤ n → ∀ g : ℤ → Ω → E, MartingaleOnCover g F μ →
      eLpNorm (martingaleTransform z v 0 g k) (.ofReal q) μ ≤ K * eLpNorm (g k) (.ofReal q) μ)
    {a b : ℤ} {u : ℤ → Ω → E} (hu : MartingaleOnCover u F μ) (hua : ∀ j ≤ a, u j = 0) :
    eLorentzNorm (fun ω ↦ ∑ j ∈ Ioc a b, v j ω (u j ω - u (j - 1) ω)) (.ofReal q) ∞ μ ≤
      K * eLpNorm (runningMax u b) (.ofReal q) μ := by
  rcases lt_or_ge b 0 with hb | hb
  · have hzero : (fun ω ↦ ∑ j ∈ Ioc a b, v j ω (u j ω - u (j - 1) ω)) = 0 := by
      ext ω
      exact sum_eq_zero fun j hj ↦ by simp [hsupp j (by simp at hj ⊢; omega)]
    rw [hzero, eLorentzNorm_zero]
    exact zero_le
  -- Only the differences in `(max a 0, min b n]` contribute, and `u 0 = 0` almost everywhere.
  set b' : ℤ := min b n
  have hu0 : u 0 =ᵐ[μ] 0 := by
    rcases le_total 0 a with ha | ha
    · exact .of_forall fun ω ↦ by simp [hua 0 ha]
    · filter_upwards [hF.ae_eq_of_nonpos (Int.natCast_nonneg n) hu ha] with ω hω
      simp [← hω, hua a le_rfl]
  have hsum : (fun ω ↦ ∑ j ∈ Ioc a b, v j ω (u j ω - u (j - 1) ω)) =ᵐ[μ]
      martingaleTransform z v 0 u b' := by
    filter_upwards [hu0] with ω hω
    rw [martingaleTransform_apply, hω, Pi.zero_apply, map_zero, zero_add]
    refine sum_congr_of_eq_on_inter (fun j hj hj' ↦ ?_) (fun j hj hj' ↦ ?_) fun _ _ _ ↦ rfl
    · simp [hsupp j (by simp [b'] at hj hj' ⊢; omega)]
    · rw [hua j (by simp [b'] at hj hj'; omega), hua (j - 1) (by simp [b'] at hj hj'; omega),
        sub_self, map_zero]
  calc
    _ ≤ eLpNorm (fun ω ↦ ∑ j ∈ Ioc a b, v j ω (u j ω - u (j - 1) ω)) (.ofReal q) μ :=
      eLorentzNorm_top_le_eLpNorm
    _ = eLpNorm (martingaleTransform z v 0 u b') (.ofReal q) μ := eLpNorm_congr_ae hsum
    _ ≤ K * eLpNorm (u b') (.ofReal q) μ :=
      hwin b' (le_min hb (by positivity)) (min_le_right _ _) u hu
    _ ≤ K * eLpNorm (runningMax u b) (.ofReal q) μ := by
      gcongr
      exact eLpNorm_le_eLpNorm_runningMax (min_le_left _ _)
        hu.stronglyAdapted.stronglyMeasurable.aestronglyMeasurable

omit [CompleteSpace Y] in
/-- The binary estimate for coefficients bounded by `K` in operator norm and supported in the
window `(0, n]`, given strong bounds `K` at `q` for the transforms started at time zero on the
windows `[0, k]` with `k ≤ n`. -/
private theorem eLpNorm_martingaleTransform_le_of_window
    (hF : BinaryFiltrationThrough μ F n)
    (hz : ∀ x, StronglyMeasurable[F 0] fun ω ↦ z ω x)
    (hv : ∀ j x, StronglyMeasurable[F (j - 1)] fun ω ↦ v j ω x)
    (hzK : ∀ ω, ‖z ω‖ ≤ K) (hvK : ∀ j ω, ‖v j ω‖ ≤ K)
    (hsupp : ∀ j ∉ Ioc (0 : ℤ) n, v j = 0) {q : ℝ} (hq : 1 ≤ q)
    (hwin : ∀ k : ℤ, 0 ≤ k → k ≤ n → ∀ g : ℤ → Ω → E, MartingaleOnCover g F μ →
      eLpNorm (martingaleTransform z v 0 g k) (.ofReal q) μ ≤ K * eLpNorm (g k) (.ofReal q) μ)
    {p : ℝ} (hp : 1 < p) {f : ℤ → Ω → E} (hf : MartingaleOnCover f F μ) :
    eLpNorm (martingaleTransform z v 0 f n) (.ofReal p) μ ≤
      ENNReal.ofReal (2 ^ (p⁻¹ + q⁻¹ + 1) * (3 * Real.exp 1 + 1) * (1 + p / q) *
        (p / (p - 1))) * K * eLpNorm (f n) (.ofReal p) μ := by
  have := hF.isProbabilityMeasure
  have hKL : (K : ℝ) ≤ 2 ^ (ENNReal.ofReal q).toReal⁻¹ * K :=
    le_mul_of_one_le_left K.coe_nonneg (Real.one_le_rpow (by norm_num) (by positivity))
  have h := hF.eLpNorm_transform_le (v := v) (q := .ofReal q) (K := K) (L := K)
    (by positivity) ENNReal.ofReal_ne_top hp
    (fun _ _ _ _ hu hua _ _ ↦ eLorentzNorm_sum_le_of_window hF hsupp hwin hu hua) hKL hf
    (g := martingaleTransform z v 0 f)
    (fun j hj ↦ stronglyMeasurable_martingaleTransform
      (fun i _ ↦ hf.stronglyAdapted i) (mem_Icc.1 hj).1 hz
      fun i _ x ↦ (hv i x).mono (F.mono (by omega)))
    (.of_forall fun ω ↦ by
      rw [martingaleTransform_of_le z v le_rfl]
      exact (z ω).le_of_opNorm_le (hzK ω) _)
    (fun j hj ↦ .of_forall fun ω ↦ by
      have h := martingaleTransform_add_one z v 0 (n := j - 1)
        (by have := (mem_Ioc.1 hj).1; omega) f ω
      rw [sub_add_cancel] at h
      rw [h, add_sub_cancel_left])
    (fun j _ ↦ .of_forall fun ω ↦ (v j ω).le_of_opNorm_le (hvK j ω) _)
  rwa [ENNReal.toReal_ofReal (by linarith)] at h

omit [CompleteSpace Y] in
/-- A strong bound on finite tests gives the same bound on every window `[a, k]` through the
horizon for every martingale on a cover almost everywhere constant up to time `a`. -/
private theorem eLpNorm_martingaleTransform_le_of_finiteTest (hF : BinaryFiltrationThrough μ F b)
    {q : ℝ≥0∞}
    (hK : ∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃g : ℤ → Ω → E⦄, MartingaleOnCover g F μ →
      (∀ j ≤ a, g j = g a) → (∀ j, b ≤ j → g j = g b) → MemLp (g b) q μ →
      eLpNorm (martingaleTransform z v a g b) q μ ≤ K * eLpNorm (g b) q μ)
    {a k : ℤ} (hak : a ≤ k) (hkb : k ≤ b) {f : ℤ → Ω → E} (hf : MartingaleOnCover f F μ)
    (hfa : ∀ j ≤ a, f j =ᵐ[μ] f a) :
    eLpNorm (martingaleTransform z v a f k) q μ ≤ K * eLpNorm (f k) q μ := by
  have := hF.isProbabilityMeasure
  have h := hf.eLorentzNorm_transform_le_of_ae_eq hak hfa (r := q)
    (hF.memLp_of_stronglyAdapted hf.stronglyAdapted hkb q) (z := z) (v := v)
    fun g hg hga hgb hgq ↦ by
      rw [eLorentzNorm_self, ← funext (martingaleTransform_apply z v a g k)]
      exact hK hak hg hga hgb hgq
  rwa [eLorentzNorm_self, ← funext (martingaleTransform_apply z v a f k)] at h

/-- Normalized coefficients that are bounded by `K` in operator norm, strongly predictable with
strongly predictable Banach adjoints and supported in the window `(0, n]`, and that define the same
transform up to time `n` of every martingale on a cover. -/
private theorem exists_adjoint_coefficients (hF : BinaryFiltrationThrough μ F n)
    (hz : ∀ x, StronglyMeasurable[⨅ j, F j] fun ω ↦ z ω x)
    (hv : ∀ j x, StronglyMeasurable[F (j - 1)] fun ω ↦ v j ω x)
    {q : ℝ≥0∞} (hq : 1 ≤ q) (hqt : q ≠ ∞)
    (hK : ∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃g : ℤ → Ω → E⦄, MartingaleOnCover g F μ →
      (∀ j ≤ a, g j = g a) → (∀ j, b ≤ j → g j = g b) → MemLp (g b) q μ →
      eLpNorm (martingaleTransform z v a g b) q μ ≤ K * eLpNorm (g b) q μ) :
    ∃ (z' : Ω → E →L[ℝ] Y) (v' : ℤ → Ω → E →L[ℝ] Y),
      StronglyMeasurable[F 0] z' ∧ (∀ j, StronglyMeasurable[F (j - 1)] (v' j)) ∧
      (∀ ω, ‖z' ω‖ ≤ K) ∧ (∀ j ω, ‖v' j ω‖ ≤ K) ∧
      StronglyMeasurable[F 0] (fun ω ↦ (ContinuousLinearMap.precomp ℝ (z' ω) :
        StrongDual ℝ Y →L[ℝ] StrongDual ℝ E)) ∧
      (∀ j, StronglyMeasurable[F (j - 1)] (fun ω ↦ (ContinuousLinearMap.precomp ℝ (v' j ω) :
        StrongDual ℝ Y →L[ℝ] StrongDual ℝ E))) ∧
      (∀ j ∉ Ioc (0 : ℤ) n, v' j = 0) ∧
      ∀ f : ℤ → Ω → E, MartingaleOnCover f F μ → ∀ k : ℤ, k ≤ n →
        martingaleTransform z' v' 0 f k =ᵐ[μ] martingaleTransform z v 0 f k := by
  have := hF.isProbabilityMeasure
  obtain ⟨z₁, v₁, hz₁, hv₁, -, -, -, -, hzv₁, hbd, -⟩ :=
    exists_normalized_transform_coefficients (μ := μ) hz hv
  -- The normalized orbits are bounded by `K`.
  have hL := hbd q K hq hqt fun a b hab g hg hga hgb hgq ↦ (hK hab hg hga hgb hgq).trans <| by
    gcongr
    exact eLpNorm_le_eLpNorm_runningMax le_rfl hgq.aestronglyMeasurable
  have hnorm {y : Y} {x : E} (h : ‖y‖ₑ ≤ K * ‖x‖ₑ) : ‖y‖ ≤ K * ‖x‖ := by
    rw [eNorm_eq_nnNorm, eNorm_eq_nnNorm, ← ENNReal.coe_mul, ENNReal.coe_le_coe] at h
    exact_mod_cast h
  -- Every level through the horizon is generated by finitely many cells.
  have hcells {j : ℤ} (hj : j ≤ n) : ∃ (k : ℕ) (D : Fin k → Set Ω),
      (∀ i, MeasurableSet[F j] (D i)) ∧ Pairwise (Function.onFun Disjoint D) ∧
      ∀ A, MeasurableSet[F j] A → ∃ I : Set (Fin k), A =ᵐ[μ] ⋃ i ∈ I, D i := by
    obtain ⟨k, D, hD, hdisj, -, hae⟩ := dyadicLevel_iff.1 (hF.dyadicLevel hj)
    exact ⟨2 ^ k, D, fun i ↦ (hD i).1, hdisj, hae⟩
  obtain ⟨z₂, v₂, hz₂, hv₂, hz₂K, hv₂K, hz₂', hv₂', hsupp, heq₂⟩ :=
    exists_predictable_adjoint_coefficients (μ := μ) (F := F) (a := 0) (b := n) (K₀ := K)
      (K := fun _ ↦ K) (hcells (Int.natCast_nonneg n))
      (fun j hj ↦ hcells (by have := (mem_Ioc.1 hj).2; omega))
      (fun x ↦ ((hz₁ x).mono (iInf_le _ 0)).aestronglyMeasurable)
      (fun x ↦ (hL x).1.mono fun _ h ↦ hnorm h)
      (fun j _ x ↦ (hv₁ j x).aestronglyMeasurable)
      (fun j _ x ↦ ((hL x).2 j).mono fun _ h ↦ hnorm h)
  refine ⟨z₂, v₂, hz₂, hv₂, hz₂K, hv₂K, hz₂', hv₂', hsupp, fun f hf k hkn ↦ ?_⟩
  have haesm (j : ℤ) : AEStronglyMeasurable (f j) μ :=
    hf.stronglyAdapted.stronglyMeasurable.aestronglyMeasurable
  exact (heq₂ f (haesm 0) k hkn fun j _ ↦ haesm j).trans
    (hzv₁ f hf 1 0 le_rfl ENNReal.one_ne_top
      (hF.memLp_of_stronglyAdapted hf.stronglyAdapted (Int.natCast_nonneg n) 1) 0
      (fun j hj ↦ hF.ae_eq_of_nonpos (Int.natCast_nonneg n) hf hj) k)

omit [CompleteSpace Y] in
/-- The adjoint route: coefficients bounded by `K` in operator norm, supported in the window
`(0, n]` and with strongly predictable Banach adjoints, with strong bounds `K` at `q` on the
windows `[0, k]`, satisfy the binary estimate at the conjugate exponents `p', q'`. -/
private theorem eLpNorm_martingaleTransform_le_of_adjoint_window
    (hF : BinaryFiltrationThrough μ F n) (hz : StronglyMeasurable[F 0] z)
    (hv : ∀ j, StronglyMeasurable[F (j - 1)] (v j)) (hzK : ∀ ω, ‖z ω‖ ≤ K)
    (hvK : ∀ j ω, ‖v j ω‖ ≤ K)
    (hz' : StronglyMeasurable[F 0] (fun ω ↦ (ContinuousLinearMap.precomp ℝ (z ω) :
      StrongDual ℝ Y →L[ℝ] StrongDual ℝ E)))
    (hv' : ∀ j, StronglyMeasurable[F (j - 1)] (fun ω ↦ (ContinuousLinearMap.precomp ℝ (v j ω) :
      StrongDual ℝ Y →L[ℝ] StrongDual ℝ E)))
    (hsupp : ∀ j ∉ Ioc (0 : ℤ) n, v j = 0) {q : ℝ} (hq : 1 < q)
    (hwin : ∀ k : ℤ, 0 ≤ k → k ≤ n → ∀ g : ℤ → Ω → E, MartingaleOnCover g F μ →
      eLpNorm (martingaleTransform z v 0 g k) (.ofReal q) μ ≤ K * eLpNorm (g k) (.ofReal q) μ)
    {p : ℝ} (hp : 1 < p) {f : ℤ → Ω → E} (hf : MartingaleOnCover f F μ) :
    eLpNorm (martingaleTransform z v 0 f n) (.ofReal p) μ ≤
      ENNReal.ofReal (2 ^ ((p / (p - 1))⁻¹ + (q / (q - 1))⁻¹ + 1) * (3 * Real.exp 1 + 1) *
        (1 + (p / (p - 1)) / (q / (q - 1))) * p) * K * eLpNorm (f n) (.ofReal p) μ := by
  have := hF.isProbabilityMeasure
  have hpc : p.HolderConjugate (p / (p - 1)) := (Real.holderConjugate_iff_eq_conjExponent hp).2 rfl
  have hqc : q.HolderConjugate (q / (q - 1)) := (Real.holderConjugate_iff_eq_conjExponent hq).2 rfl
  have := hpc.ennrealOfReal
  have := hqc.ennrealOfReal
  have hzx (x : E) : StronglyMeasurable[F 0] fun ω ↦ z ω x :=
    StronglyMeasurable.apply_continuousLinearMap hz x
  have hvx (j : ℤ) (x : E) : StronglyMeasurable[F (j - 1)] fun ω ↦ v j ω x :=
    StronglyMeasurable.apply_continuousLinearMap (hv j) x
  have hzC : ∃ C, ∀ x, ∀ᵐ ω ∂μ, ‖z ω x‖ ≤ C * ‖x‖ :=
    ⟨K, fun x ↦ .of_forall fun ω ↦ (z ω).le_of_opNorm_le (hzK ω) x⟩
  have hvC (j : ℤ) : ∃ C, ∀ x, ∀ᵐ ω ∂μ, ‖v j ω x‖ ≤ C * ‖x‖ :=
    ⟨K, fun x ↦ .of_forall fun ω ↦ (v j ω).le_of_opNorm_le (hvK j ω) x⟩
  have hz'x (l : StrongDual ℝ Y) : StronglyMeasurable[F 0] fun ω ↦ l.comp (z ω) :=
    StronglyMeasurable.apply_continuousLinearMap hz' l
  have hv'x (j : ℤ) (l : StrongDual ℝ Y) : StronglyMeasurable[F (j - 1)] fun ω ↦ l.comp (v j ω) :=
    StronglyMeasurable.apply_continuousLinearMap (hv' j) l
  -- The adjoint transform has the strong bound `K` at `q'` on the windows `[0, k]` ...
  have hwin' (k : ℤ) (hk : 0 ≤ k) (hkn : k ≤ n) (g : ℤ → Ω → StrongDual ℝ Y)
      (hg : MartingaleOnCover g F μ) :
      eLpNorm (martingaleTransform (fun ω ↦ ContinuousLinearMap.precomp ℝ (z ω))
        (fun j ω ↦ ContinuousLinearMap.precomp ℝ (v j ω)) 0 g k) (.ofReal (q / (q - 1))) μ ≤
        K * eLpNorm (g k) (.ofReal (q / (q - 1))) μ :=
    eLpNorm_martingaleTransform_adjoint_le_of_bound (p := .ofReal q) hk hzx hzC
      (fun j _ x ↦ hvx j x) (fun j _ ↦ hvC j) hz'x
      (fun j _ l ↦ (hv'x j l).mono (F.mono (by omega))) (fun g hg _ ↦ hwin k hk hkn g hg)
      hg (hF.memLp_of_stronglyAdapted hg.stronglyAdapted hkn _)
  -- ... hence the binary estimate at `p'`, which returns to `p` by duality.
  have h := eLpNorm_martingaleTransform_le_of_adjoint_bound (p := .ofReal p)
    (q := .ofReal (p / (p - 1))) (by positivity : (0 : ℤ) ≤ n) hzx hzC (fun j _ x ↦ hvx j x)
    (fun j _ ↦ hvC j)
    (fun g hg _ ↦ eLpNorm_martingaleTransform_le_of_window hF hz'x hv'x
      (fun ω ↦ (ContinuousLinearMap.norm_precomp (z ω)).trans_le (hzK ω))
      (fun j ω ↦ (ContinuousLinearMap.norm_precomp (v j ω)).trans_le (hvK j ω))
      (fun j hj ↦ by ext ω l x; simp [hsupp j hj]) hqc.symm.lt.le hwin' hpc.symm.lt hg) hf
    (hF.memLp_of_stronglyAdapted hf.stronglyAdapted le_rfl _)
  rwa [← hpc.symm.conjugate_eq] at h

/-- The window `[0, n]` case of
`TauCeti.BinaryFiltrationThrough.eLpNorm_martingaleTransform_le_min`, for every martingale on a
cover. No bounds on the coefficients and no measurability of their
adjoints are assumed: from the bound on finite tests and the finitely many cells of each level,
coefficients bounded by `K` with strongly predictable adjoints can be chosen without changing the
transform almost everywhere on the window. -/
private theorem eLpNorm_martingaleTransform_zero_le_min (hF : BinaryFiltrationThrough μ F n)
    (hz : ∀ x, StronglyMeasurable[⨅ j, F j] fun ω ↦ z ω x)
    (hv : ∀ j x, StronglyMeasurable[F (j - 1)] fun ω ↦ v j ω x)
    {q : ℝ} (hq : 1 < q)
    (hK : ∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃g : ℤ → Ω → E⦄, MartingaleOnCover g F μ →
      (∀ j ≤ a, g j = g a) → (∀ j, b ≤ j → g j = g b) → MemLp (g b) (.ofReal q) μ →
      eLpNorm (martingaleTransform z v a g b) (.ofReal q) μ ≤ K * eLpNorm (g b) (.ofReal q) μ)
    {p : ℝ} (hp : 1 < p) {f : ℤ → Ω → E} (hf : MartingaleOnCover f F μ) :
    eLpNorm (martingaleTransform z v 0 f n) (.ofReal p) μ ≤
      ENNReal.ofReal (min (2 ^ (p⁻¹ + q⁻¹ + 1) * (3 * Real.exp 1 + 1) *
          (1 + p / q) * (p / (p - 1)))
        (2 ^ ((p / (p - 1))⁻¹ + (q / (q - 1))⁻¹ + 1) * (3 * Real.exp 1 + 1) *
          (1 + (p / (p - 1)) / (q / (q - 1))) * p)) * K * eLpNorm (f n) (.ofReal p) μ := by
  have := hF.isProbabilityMeasure
  have hq1 : (1 : ℝ≥0∞) ≤ .ofReal q := ENNReal.one_le_ofReal.2 hq.le
  obtain ⟨z', v', hz', hv', hz'K, hv'K, hz'', hv'', hsupp, heq⟩ :=
    exists_adjoint_coefficients (Y := Y) hF hz hv hq1 ENNReal.ofReal_ne_top hK
  rw [← eLpNorm_congr_ae (heq f hf n le_rfl)]
  -- The new coefficients satisfy the strong bound at `q` on the windows `[0, k]`.
  have hwin (k : ℤ) (hk : 0 ≤ k) (hkn : k ≤ n) (g : ℤ → Ω → E) (hg : MartingaleOnCover g F μ) :
      eLpNorm (martingaleTransform z' v' 0 g k) (.ofReal q) μ ≤
        K * eLpNorm (g k) (.ofReal q) μ := by
    rw [eLpNorm_congr_ae (heq g hg k hkn)]
    exact eLpNorm_martingaleTransform_le_of_finiteTest hF hK hk hkn hg
      fun j hj ↦ hF.ae_eq_of_nonpos (Int.natCast_nonneg n) hg hj
  have hdir := eLpNorm_martingaleTransform_le_of_window hF
    (StronglyMeasurable.apply_continuousLinearMap hz')
    (fun j ↦ StronglyMeasurable.apply_continuousLinearMap (hv' j))
    hz'K hv'K hsupp hq.le hwin hp hf
  have hadj := eLpNorm_martingaleTransform_le_of_adjoint_window hF hz' hv' hz'K hv'K hz'' hv''
    hsupp hq hwin hp hf
  -- The better of the two factors.
  exact min_rec' (fun c ↦ eLpNorm (martingaleTransform z' v' 0 f n) (.ofReal p) μ ≤
    ENNReal.ofReal c * K * eLpNorm (f n) (.ofReal p) μ) hdir hadj

/-- **Comparison of strong transform bounds on finite binary filtrations.** Let `F` be a finite
binary filtration through the horizon `b`, let the orbits of `z` be measurable for the tail
σ-algebra and those of each `v j` at time `j - 1`, and let `1 < p, q < ∞`. Suppose that the
transform satisfies the strong bound `‖T g‖_q ≤ K ‖g b'‖_q` on every finite test `g` on a window
`[a', b']`. Then every martingale on a cover `f` almost everywhere constant up to a time `a ≤ b`,
which lies in every `Lᵖ` through the horizon, satisfies `‖T f‖_p ≤ c K ‖f b‖_p` for the transform
`T f = z (f a) + ∑_{a < j ≤ b} v j (f j - f (j - 1))`, where `c` is the minimum of the direct
binary factor `2 ^ (1 / p + 1 / q + 1) (3 e + 1) (1 + p / q) p'` and the same factor at the
conjugate exponents `p' = p / (p - 1)` and `q' = q / (q - 1)`, whose Doob factor `p'' = p`.

For `a ≤ 0 ≤ b` the constancy up to time `a` is automatic
(`TauCeti.BinaryFiltrationThrough.ae_eq_of_nonpos`). No bounds on the coefficients and no
measurability of their adjoints are assumed. -/
theorem eLpNorm_martingaleTransform_le_min (hF : BinaryFiltrationThrough μ F b)
    (hz : ∀ x, StronglyMeasurable[⨅ j, F j] fun ω ↦ z ω x)
    (hv : ∀ j x, StronglyMeasurable[F (j - 1)] fun ω ↦ v j ω x)
    {q : ℝ} (hq : 1 < q)
    (hK : ∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃g : ℤ → Ω → E⦄, MartingaleOnCover g F μ →
      (∀ j ≤ a, g j = g a) → (∀ j, b ≤ j → g j = g b) → MemLp (g b) (.ofReal q) μ →
      eLpNorm (martingaleTransform z v a g b) (.ofReal q) μ ≤ K * eLpNorm (g b) (.ofReal q) μ)
    {p : ℝ} (hp : 1 < p) {a : ℤ} (hab : a ≤ b) {f : ℤ → Ω → E} (hf : MartingaleOnCover f F μ)
    (hfa : ∀ j ≤ a, f j =ᵐ[μ] f a) :
    eLpNorm (martingaleTransform z v a f b) (.ofReal p) μ ≤
      ENNReal.ofReal (min (2 ^ (p⁻¹ + q⁻¹ + 1) * (3 * Real.exp 1 + 1) *
          (1 + p / q) * (p / (p - 1)))
        (2 ^ ((p / (p - 1))⁻¹ + (q / (q - 1))⁻¹ + 1) * (3 * Real.exp 1 + 1) *
          (1 + (p / (p - 1)) / (q / (q - 1))) * p)) * K * eLpNorm (f b) (.ofReal p) μ := by
  have := hF.isProbabilityMeasure
  rcases le_or_gt 0 b with hb | hb
  · -- Up to null sets `f` is constant up to time `max a 0`, so the transform started at `a` is
    -- the one started at zero.
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hb
    have heq : martingaleTransform z v a f n =ᵐ[μ] martingaleTransform z v 0 f n := by
      rcases le_total a 0 with ha | ha
      · exact martingaleTransform_ae_eq_of_constant_before ha fun j hj ↦
          hF.ae_eq_of_nonpos hb hf (mem_Icc.1 hj).2
      · exact (martingaleTransform_ae_eq_of_constant_before ha fun j hj ↦
          hfa j (mem_Icc.1 hj).2).symm
    rw [eLpNorm_congr_ae heq]
    exact eLpNorm_martingaleTransform_zero_le_min hF hz hv hq hK hp hf
  -- For a negative horizon both sides are almost everywhere constant, so the bound at `q` is the
  -- bound at `p`, and both factors are at least one.
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.2 (by linarith)).ne'
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 (by linarith)).ne'
  have hT := hF.ae_eq_integral_of_stronglyMeasurable hb.le le_rfl
    (stronglyMeasurable_martingaleTransform (fun j _ ↦ hf.stronglyAdapted j) hab
      (fun x ↦ (hz x).mono (iInf_le _ a)) fun j _ x ↦ (hv j x).mono (F.mono (by omega)))
  have hfb := hF.ae_eq_integral_of_stronglyMeasurable hb.le le_rfl (hf.stronglyAdapted b)
  have hTq := eLpNorm_martingaleTransform_le_of_finiteTest hF hK hab le_rfl hf hfa
  rw [eLpNorm_congr_ae hT, eLpNorm_congr_ae hfb] at hTq ⊢
  simp only [eLpNorm_const _ hp0 (NeZero.ne μ), eLpNorm_const _ hq0 (NeZero.ne μ), measure_univ,
    ENNReal.one_rpow, mul_one] at hTq ⊢
  rw [mul_assoc]
  exact hTq.trans (le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2
    (one_le_min_binary_extrapolation_constants hp hq)))

/-- **Binary comparison of strong transform bounds.** Let `F` be a finite binary filtration
through the horizon `b`, let the orbits of `z` be measurable for the tail σ-algebra and those of
each `v j` at time `j - 1`, and let `1 < p, q < ∞`. If the transform satisfies the strong bound
`‖T g‖_q ≤ K ‖g b'‖_q` on every finite test `g` on a window `[a', b']`, then every martingale on a
cover `f` almost everywhere constant up to a time `a ≤ b` satisfies
`‖T f‖_p ≤ 8 (3 e + 1) (p / q + p' / q') K ‖f b‖_p` for the transform
`T f = z (f a) + ∑_{a < j ≤ b} v j (f j - f (j - 1))`, where `p' = p / (p - 1)` and
`q' = q / (q - 1)`. The coefficient `8 (3 e + 1) < 74` does not depend on `p`, `q`, the window
or the Banach spaces, and the factor `p / q + p' / q'` equals `2` at `p = q`. -/
theorem eLpNorm_martingaleTransform_le (hF : BinaryFiltrationThrough μ F b)
    (hz : ∀ x, StronglyMeasurable[⨅ j, F j] fun ω ↦ z ω x)
    (hv : ∀ j x, StronglyMeasurable[F (j - 1)] fun ω ↦ v j ω x)
    {q : ℝ} (hq : 1 < q)
    (hK : ∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃g : ℤ → Ω → E⦄, MartingaleOnCover g F μ →
      (∀ j ≤ a, g j = g a) → (∀ j, b ≤ j → g j = g b) → MemLp (g b) (.ofReal q) μ →
      eLpNorm (martingaleTransform z v a g b) (.ofReal q) μ ≤ K * eLpNorm (g b) (.ofReal q) μ)
    {p : ℝ} (hp : 1 < p) {a : ℤ} (hab : a ≤ b) {f : ℤ → Ω → E} (hf : MartingaleOnCover f F μ)
    (hfa : ∀ j ≤ a, f j =ᵐ[μ] f a) :
    eLpNorm (martingaleTransform z v a f b) (.ofReal p) μ ≤
      ENNReal.ofReal (8 * (3 * Real.exp 1 + 1) * (p / q + (p / (p - 1)) / (q / (q - 1)))) * K *
        eLpNorm (f b) (.ofReal p) μ :=
  (hF.eLpNorm_martingaleTransform_le_min (Y := Y) hz hv hq hK hp hab hf hfa).trans <| by
    gcongr
    exact min_binary_extrapolation_constants_le hp hq

end Comparison

end BinaryFiltrationThrough

end TauCeti
