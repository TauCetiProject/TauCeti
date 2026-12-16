/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Transform.Maximal.PredictableJumps
public import TauCeti.Probability.Martingale.Transform.OperatorField.Basic
import TauCeti.Probability.Martingale.OnCover.TwoSidedStopping
import TauCeti.Probability.Martingale.Transform.Normalization
import TauCeti.Probability.Martingale.Transform.OperatorField.DualBound
import TauCeti.Probability.Martingale.Transform.OperatorField.Duality
import TauCeti.Probability.Martingale.Transform.OperatorField.FiniteLevels

/-!
# Comparison of strong transform bounds on Paley–Walsh filtrations

Let `F` be a Paley–Walsh filtration, so that every martingale for `F` has predictable jump norms.
Suppose that an operator-valued martingale transform `T` satisfies the strong bound
`‖T g‖_q ≤ K ‖g_b‖_q` on every finite test `g` on a window `[a, b]`, for one exponent
`1 < q < ∞`. This file bounds `T` at every other exponent `1 < p < ∞` on the window `[0, n]` by
the smaller of two factors:

* the direct binary factor at `p, q`,
  `2 ^ (1 / p + 1 / q + 1) * (3 * exp 1 + 1) * (1 + p / q) * p'`;
* the same factor at the conjugate exponents `p', q'`, obtained from the adjoint transform.

For the second factor, the coefficients are first normalized, so that their orbits are bounded
by `K`, and then replaced by coefficients that are strongly predictable in operator norm and have
strongly predictable Banach adjoints (`TauCeti.exists_predictable_adjoint_coefficients`). The
strong bound passes to the adjoint transform at `q'`
(`TauCeti.eLpNorm_martingaleTransform_adjoint_le_of_bound`). The binary estimate for martingales
with predictable jump norms (`TauCeti.IsPaleyWalshFiltration.eLpNorm_transform_le`) extrapolates
it to `p'`, and duality (`TauCeti.eLpNorm_martingaleTransform_le_of_adjoint_bound`) returns to
`p`. Since the nonpositive levels of a Paley–Walsh filtration are trivial, every martingale is a
finite test on the windows `[0, k]`, which is what the two duality theorems need.

## Main results

* `TauCeti.IsPaleyWalshFiltration.integrable_zero_of_martingaleOnCover`,
  `TauCeti.IsPaleyWalshFiltration.ae_eq_of_nonpos`: a martingale on a cover for a Paley–Walsh
  filtration is integrable at time zero and does not move before time zero.
* `TauCeti.IsPaleyWalshFiltration.eLpNorm_martingaleTransform_le_min`: a strong bound `K` at `q`
  on finite tests bounds the transform at `p` by the minimum of the direct and the adjoint binary
  factors, times `K`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, proof of Theorem 3.5.4 and Lemma 3.5.15, pp. 223–234.
-/

public section

open MeasureTheory Finset
open scoped ENNReal NNReal

namespace TauCeti

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} {F : Filtration ℤ m}
  {r : ℕ → Ω → Bool}

namespace IsPaleyWalshFiltration

section Nonpositive

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- A martingale on a cover for a Paley–Walsh filtration is integrable at time zero, since the
level at time zero is trivial up to null sets. -/
theorem integrable_zero_of_martingaleOnCover (hF : IsPaleyWalshFiltration μ F r)
    {f : ℤ → Ω → E} (hf : MartingaleOnCover f F μ) : Integrable (f 0) μ := by
  have := hF.iIndepFun.isProbabilityMeasure
  obtain ⟨A, hA, hAU, hAi⟩ := sigmaIntegrable_def.1 (hf.sigmaIntegrable (le_refl (0 : ℤ)))
  obtain ⟨k, hk⟩ : ∃ k, μ (A k) ≠ 0 := by
    by_contra! h
    simpa [hAU] using measure_iUnion_null h
  -- A set of the level at time zero agrees almost everywhere with `∅` or with the whole space.
  obtain ⟨t, ⟨s, -, rfl⟩, hAt⟩ := hF.exists_ae_eq_comap 0 (A k) (hA k)
  rcases (bitPrefix r (0 : ℤ).toNat ⁻¹' s).eq_empty_or_nonempty with he | ⟨ω, hω⟩
  · exact absurd (by rw [measure_congr hAt, he, measure_empty]) hk
  · have huniv : bitPrefix r (0 : ℤ).toNat ⁻¹' s = Set.univ := Set.eq_univ_of_forall fun ω' ↦ by
      have : bitPrefix r (0 : ℤ).toNat ω' = bitPrefix r (0 : ℤ).toNat ω :=
        funext fun i ↦ absurd i.isLt (by simp)
      rwa [Set.mem_preimage, this]
    rw [huniv] at hAt
    exact integrableOn_univ.1 ((hAi k).congr_set_ae hAt.symm)

/-- A martingale on a cover for a Paley–Walsh filtration is almost everywhere constant up to
time zero. -/
theorem ae_eq_of_nonpos (hF : IsPaleyWalshFiltration μ F r) {f : ℤ → Ω → E}
    (hf : MartingaleOnCover f F μ) {j : ℤ} (hj : j ≤ 0) : f j =ᵐ[μ] f 0 := by
  have := hF.iIndepFun.isProbabilityMeasure
  have h0 := hF.integrable_zero_of_martingaleOnCover hf
  exact ((hf.isRelativeCondExp hj).ae_eq_condExp h0).trans <|
    (hF.condExp_ae_eq_condExp_zero hj _).trans <| .of_eq <|
      condExp_of_stronglyMeasurable (F.le 0) (hf.stronglyAdapted 0) h0

end Nonpositive

section Comparison

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  {z : Ω → E →L[ℝ] Y} {v : ℤ → Ω → E →L[ℝ] Y} {K : ℝ≥0}

omit [CompleteSpace Y] in
/-- On a window `[a, b]`, a sum of terms supported in `(0, n]` and vanishing up to time `a` is
the sum over `(0, min b n]`. -/
private theorem sum_Ioc_eq_sum_Ioc_zero_min {G : Type*} [AddCommMonoid G] {t : ℤ → G}
    {a b : ℤ} {n : ℕ} (hsupp : ∀ j ∉ Ioc (0 : ℤ) n, t j = 0) (ha : ∀ j ≤ a, t j = 0) :
    ∑ j ∈ Ioc a b, t j = ∑ j ∈ Ioc 0 (min b n), t j := by
  refine (sum_subset (s₁ := Ioc (max a 0) (min b n)) (fun j hj ↦ by simp at hj ⊢; omega)
      fun j hj hj' ↦ hsupp j (by simp at hj hj' ⊢; omega)).symm.trans
    (sum_subset (fun j hj ↦ by simp at hj ⊢; omega)
      fun j hj hj' ↦ ha j (by simp at hj hj' ⊢; omega))

omit [CompleteSpace Y] in
/-- For coefficients supported in the window `(0, n]`, strong bounds `K` at `q` for the
transforms started at time zero on the windows `[0, k]` with `k ≤ n` give the weak Hardy bound
`K` on every window `[a, b]` for the tests vanishing up to time `a`. -/
private theorem eLorentzNorm_sum_le_of_window (hF : IsPaleyWalshFiltration μ F r) {n : ℕ}
    (hsupp : ∀ j ∉ Ioc (0 : ℤ) n, v j = 0) {q : ℝ} (hq : 1 ≤ q)
    (hwin : ∀ k : ℤ, 0 ≤ k → k ≤ n → ∀ g : ℤ → Ω → E, MartingaleOnCover g F μ →
      MemLp (g k) (.ofReal q) μ →
        eLpNorm (martingaleTransform z v 0 g k) (.ofReal q) μ ≤ K * eLpNorm (g k) (.ofReal q) μ)
    {a b : ℤ} {u : ℤ → Ω → E} (hu : MartingaleOnCover u F μ) (hua : ∀ j ≤ a, u j = 0)
    (huq : MemLp (u b) (.ofReal q) μ) :
    eLorentzNorm (fun ω ↦ ∑ j ∈ Ioc a b, v j ω (u j ω - u (j - 1) ω)) (.ofReal q) ∞ μ ≤
      K * eLpNorm (runningMax u b) (.ofReal q) μ := by
  have := hF.iIndepFun.isProbabilityMeasure
  have hq1 : (1 : ℝ≥0∞) ≤ .ofReal q := ENNReal.one_le_ofReal.2 hq
  rcases lt_or_ge b 0 with hb | hb
  · have hzero : (fun ω ↦ ∑ j ∈ Ioc a b, v j ω (u j ω - u (j - 1) ω)) = 0 := by
      ext ω
      exact sum_eq_zero fun j hj ↦ by simp [hsupp j (by simp at hj ⊢; omega)]
    rw [hzero, eLorentzNorm_zero]
    exact zero_le
  -- Only the differences in `(max a 0, min b n]` contribute, and `u 0 = 0` almost everywhere.
  set b' : ℤ := min b n
  have hub' : MemLp (u b') (.ofReal q) μ := hu.memLp_of_le (min_le_left _ _) hq1 huq
  have hu0 : u 0 =ᵐ[μ] 0 := by
    rcases le_total 0 a with ha | ha
    · exact .of_forall fun ω ↦ by simp [hua 0 ha]
    · filter_upwards [hF.ae_eq_of_nonpos hu ha] with ω hω
      simp [← hω, hua a le_rfl]
  have hsum : (fun ω ↦ ∑ j ∈ Ioc a b, v j ω (u j ω - u (j - 1) ω)) =ᵐ[μ]
      martingaleTransform z v 0 u b' := by
    filter_upwards [hu0] with ω hω
    rw [martingaleTransform_apply, hω, Pi.zero_apply, map_zero, zero_add]
    exact sum_Ioc_eq_sum_Ioc_zero_min (fun j hj ↦ by simp [hsupp j hj]) fun j hj ↦ by
      rw [hua j hj, hua (j - 1) (by omega), sub_self, map_zero]
  calc
    _ ≤ eLpNorm (fun ω ↦ ∑ j ∈ Ioc a b, v j ω (u j ω - u (j - 1) ω)) (.ofReal q) μ :=
      eLorentzNorm_top_le_eLpNorm
    _ = eLpNorm (martingaleTransform z v 0 u b') (.ofReal q) μ := eLpNorm_congr_ae hsum
    _ ≤ K * eLpNorm (u b') (.ofReal q) μ :=
      hwin b' (le_min hb (by positivity)) (min_le_right _ _) u hu hub'
    _ ≤ K * eLpNorm (runningMax u b) (.ofReal q) μ := by
      gcongr
      exact eLpNorm_mono_eNorm hub'.aestronglyMeasurable fun ω ↦ by
        rw [eNorm_eq_self]
        exact eNorm_le_runningMax (min_le_left _ _)

omit [CompleteSpace Y] in
/-- The binary estimate for coefficients bounded by `K` in operator norm and supported in the
window `(0, n]`, given strong bounds `K` at `q` for the transforms started at time zero on the
windows `[0, k]` with `k ≤ n`. -/
private theorem eLpNorm_martingaleTransform_le_of_window
    (hF : IsPaleyWalshFiltration μ F r)
    (hz : ∀ x, StronglyMeasurable[F 0] fun ω ↦ z ω x)
    (hv : ∀ j x, StronglyMeasurable[F (j - 1)] fun ω ↦ v j ω x)
    (hzK : ∀ ω, ‖z ω‖ ≤ K) (hvK : ∀ j ω, ‖v j ω‖ ≤ K) {n : ℕ}
    (hsupp : ∀ j ∉ Ioc (0 : ℤ) n, v j = 0) {q : ℝ} (hq : 1 ≤ q)
    (hwin : ∀ k : ℤ, 0 ≤ k → k ≤ n → ∀ g : ℤ → Ω → E, MartingaleOnCover g F μ →
      MemLp (g k) (.ofReal q) μ →
        eLpNorm (martingaleTransform z v 0 g k) (.ofReal q) μ ≤ K * eLpNorm (g k) (.ofReal q) μ)
    {p : ℝ} (hp : 1 < p) {f : ℤ → Ω → E} (hf : MartingaleOnCover f F μ)
    (hfn : MemLp (f n) (.ofReal p) μ) :
    eLpNorm (martingaleTransform z v 0 f n) (.ofReal p) μ ≤
      ENNReal.ofReal (2 ^ (p⁻¹ + q⁻¹ + 1) * (3 * Real.exp 1 + 1) * (1 + p / q) *
        (p / (p - 1))) * K * eLpNorm (f n) (.ofReal p) μ := by
  have := hF.iIndepFun.isProbabilityMeasure
  -- Replace `f` by the martingale generated by `f n`, which agrees with `f` up to time `n`.
  set G : ℤ → Ω → E := fun j ↦ μ[f n | F j]
  have hG : Martingale G F μ := martingale_condExp _ _ _
  have hfG (j : ℤ) (hj : j ≤ n) : f j =ᵐ[μ] G j :=
    (hf.isRelativeCondExp hj).ae_eq_condExp (hfn.integrable (ENNReal.one_le_ofReal.2 hp.le))
  rw [eLpNorm_congr_ae (martingaleTransform_congr_ae (hfG 0 (by positivity))
    fun j hj ↦ hfG j (mem_Ioc.1 hj).2), eLpNorm_congr_ae (hfG n le_rfl)]
  have hKL : (K : ℝ) ≤ 2 ^ (ENNReal.ofReal q).toReal⁻¹ * K :=
    le_mul_of_one_le_left K.coe_nonneg (Real.one_le_rpow (by norm_num) (by positivity))
  have h := hF.eLpNorm_transform_le (v := v) (q := .ofReal q) (K := K) (L := K)
    (by positivity) ENNReal.ofReal_ne_top hp
    (fun _ _ _ _ hu hua _ huq ↦ eLorentzNorm_sum_le_of_window hF hsupp hq hwin hu hua huq) hKL hG n
    (g := martingaleTransform z v 0 G)
    (fun j hj ↦ stronglyMeasurable_martingaleTransform
      (fun i _ ↦ hG.stronglyAdapted i) (mem_Icc.1 hj).1 hz
      fun i _ x ↦ (hv i x).mono (F.mono (by omega)))
    (.of_forall fun ω ↦ by
      rw [martingaleTransform_of_le z v le_rfl]
      exact (z ω).le_of_opNorm_le (hzK ω) _)
    (fun j hj ↦ .of_forall fun ω ↦ by
      have h := martingaleTransform_add_one z v 0 (n := j - 1)
        (by have := (mem_Ioc.1 hj).1; omega) G ω
      rw [sub_add_cancel] at h
      rw [h, add_sub_cancel_left])
    (fun j _ ↦ .of_forall fun ω ↦ (v j ω).le_of_opNorm_le (hvK j ω) _)
  rwa [ENNReal.toReal_ofReal (by linarith)] at h

omit [CompleteSpace Y] in
/-- A strong bound on finite tests gives the same bound for every martingale on a cover on the
windows `[0, k]`, since such a martingale is almost everywhere constant up to time zero. -/
private theorem eLpNorm_martingaleTransform_le_of_finiteTest (hF : IsPaleyWalshFiltration μ F r)
    {q : ℝ≥0∞}
    (hK : ∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃g : ℤ → Ω → E⦄, MartingaleOnCover g F μ →
      (∀ j ≤ a, g j = g a) → (∀ j, b ≤ j → g j = g b) → MemLp (g b) q μ →
      eLpNorm (martingaleTransform z v a g b) q μ ≤ K * eLpNorm (g b) q μ)
    {f : ℤ → Ω → E} (hf : MartingaleOnCover f F μ) {k : ℤ} (hk : 0 ≤ k)
    (hfk : MemLp (f k) q μ) :
    eLpNorm (martingaleTransform z v 0 f k) q μ ≤ K * eLpNorm (f k) q μ := by
  have := hF.iIndepFun.isProbabilityMeasure
  obtain ⟨G, hG, hGa, hGb, hfG⟩ := hf.exists_ae_eq_window hk
    fun j hj ↦ hF.ae_eq_of_nonpos hf hj
  have hGk := hfG k hk le_rfl
  rw [eLpNorm_congr_ae (martingaleTransform_congr_ae (hfG 0 le_rfl hk)
    fun j hj ↦ hfG j (mem_Ioc.1 hj).1.le (mem_Ioc.1 hj).2), eLpNorm_congr_ae hGk]
  exact hK hk hG hGa hGb (hfk.ae_eq hGk)

/-- Normalized coefficients that are bounded by `K` in operator norm and strongly predictable
with strongly predictable Banach adjoints on the window `(0, n]`, and that define the same
transform up to time `n` of every martingale on a cover with an `Lˢ` level, `1 ≤ s < ∞`. -/
private theorem exists_adjoint_coefficients_window (hF : IsPaleyWalshFiltration μ F r)
    (hz : ∀ x, StronglyMeasurable[⨅ j, F j] fun ω ↦ z ω x)
    (hv : ∀ j x, StronglyMeasurable[F (j - 1)] fun ω ↦ v j ω x)
    {q : ℝ≥0∞} (hq : 1 ≤ q) (hqt : q ≠ ∞)
    (hK : ∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃g : ℤ → Ω → E⦄, MartingaleOnCover g F μ →
      (∀ j ≤ a, g j = g a) → (∀ j, b ≤ j → g j = g b) → MemLp (g b) q μ →
      eLpNorm (martingaleTransform z v a g b) q μ ≤ K * eLpNorm (g b) q μ)
    (n : ℕ) :
    ∃ (z' : Ω → E →L[ℝ] Y) (v' : ℤ → Ω → E →L[ℝ] Y),
      StronglyMeasurable[F 0] z' ∧ (∀ j ∈ Ioc (0 : ℤ) n, StronglyMeasurable[F (j - 1)] (v' j)) ∧
      (∀ ω, ‖z' ω‖ ≤ K) ∧ (∀ j ω, ‖v' j ω‖ ≤ K) ∧
      StronglyMeasurable[F 0] (fun ω ↦ (ContinuousLinearMap.precomp ℝ (z' ω) :
        StrongDual ℝ Y →L[ℝ] StrongDual ℝ E)) ∧
      (∀ j ∈ Ioc (0 : ℤ) n, StronglyMeasurable[F (j - 1)]
        (fun ω ↦ (ContinuousLinearMap.precomp ℝ (v' j ω) :
          StrongDual ℝ Y →L[ℝ] StrongDual ℝ E))) ∧
      ∀ f : ℤ → Ω → E, MartingaleOnCover f F μ → ∀ s : ℝ≥0∞, 1 ≤ s → s ≠ ∞ → ∀ k : ℤ, k ≤ n →
        MemLp (f k) s μ →
          martingaleTransform z' v' 0 f k =ᵐ[μ] martingaleTransform z v 0 f k := by
  have := hF.iIndepFun.isProbabilityMeasure
  obtain ⟨z₁, v₁, hz₁, hv₁, -, -, -, -, hzv₁, hbd, -⟩ :=
    exists_normalized_transform_coefficients (μ := μ) hz hv
  -- The normalized orbits are bounded by `K`.
  have hL := hbd q K hq hqt fun a b hab g hg hga hgb hgq ↦ (hK hab hg hga hgb hgq).trans <| by
    gcongr
    exact eLpNorm_mono_eNorm hgq.aestronglyMeasurable fun ω ↦ by
      rw [eNorm_eq_self]; exact eNorm_le_runningMax le_rfl
  have hnorm {y : Y} {x : E} (h : ‖y‖ₑ ≤ K * ‖x‖ₑ) : ‖y‖ ≤ K * ‖x‖ := by
    rw [eNorm_eq_nnNorm, eNorm_eq_nnNorm, ← ENNReal.coe_mul, ENNReal.coe_le_coe] at h
    exact_mod_cast h
  -- Every level of a Paley–Walsh filtration is generated by finitely many cells.
  have hcells (j : ℤ) : ∃ (k : ℕ) (D : Fin k → Set Ω), (∀ i, MeasurableSet[F j] (D i)) ∧
      Pairwise (Function.onFun Disjoint D) ∧
      ∀ A, MeasurableSet[F j] A → ∃ I : Set (Fin k), A =ᵐ[μ] ⋃ i ∈ I, D i := by
    obtain ⟨k, D, hD, hdisj, -, hae⟩ := dyadicLevel_iff.1 (hF.dyadicLevel j)
    exact ⟨2 ^ k, D, fun i ↦ (hD i).1, hdisj, hae⟩
  obtain ⟨z₂, v₂, hz₂, hv₂, hz₂K, hv₂K, hz₂', hv₂', heq₂⟩ :=
    exists_predictable_adjoint_coefficients (μ := μ) (F := F) (a := 0) (b := n) (K₀ := K)
      (K := fun _ ↦ K) (hcells 0) (fun j _ ↦ hcells (j - 1))
      (fun x ↦ ((hz₁ x).mono (iInf_le _ 0)).aestronglyMeasurable)
      (fun x ↦ (hL x).1.mono fun _ h ↦ hnorm h)
      (fun j _ x ↦ (hv₁ j x).aestronglyMeasurable)
      (fun j _ x ↦ ((hL x).2 j).mono fun _ h ↦ hnorm h)
  refine ⟨z₂, v₂, hz₂, hv₂, hz₂K, hv₂K, hz₂', hv₂', fun f hf s hs hst k hkn hfk ↦ ?_⟩
  have haesm (j : ℤ) : AEStronglyMeasurable (f j) μ :=
    ((hf.stronglyAdapted j).mono (F.le j)).aestronglyMeasurable
  exact (heq₂ f (haesm 0) k hkn fun j _ ↦ haesm j).trans
    (hzv₁ f hf s k hs hst hfk 0 (fun j hj ↦ hF.ae_eq_of_nonpos hf hj) k)

/-- The coefficients of `exists_adjoint_coefficients_window`, extended by zero outside the window
`(0, n]`. -/
private theorem exists_adjoint_coefficients (hF : IsPaleyWalshFiltration μ F r)
    (hz : ∀ x, StronglyMeasurable[⨅ j, F j] fun ω ↦ z ω x)
    (hv : ∀ j x, StronglyMeasurable[F (j - 1)] fun ω ↦ v j ω x)
    {q : ℝ≥0∞} (hq : 1 ≤ q) (hqt : q ≠ ∞)
    (hK : ∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃g : ℤ → Ω → E⦄, MartingaleOnCover g F μ →
      (∀ j ≤ a, g j = g a) → (∀ j, b ≤ j → g j = g b) → MemLp (g b) q μ →
      eLpNorm (martingaleTransform z v a g b) q μ ≤ K * eLpNorm (g b) q μ)
    (n : ℕ) :
    ∃ (z' : Ω → E →L[ℝ] Y) (v' : ℤ → Ω → E →L[ℝ] Y),
      StronglyMeasurable[F 0] z' ∧ (∀ j, StronglyMeasurable[F (j - 1)] (v' j)) ∧
      (∀ ω, ‖z' ω‖ ≤ K) ∧ (∀ j ω, ‖v' j ω‖ ≤ K) ∧
      StronglyMeasurable[F 0] (fun ω ↦ (ContinuousLinearMap.precomp ℝ (z' ω) :
        StrongDual ℝ Y →L[ℝ] StrongDual ℝ E)) ∧
      (∀ j, StronglyMeasurable[F (j - 1)] (fun ω ↦ (ContinuousLinearMap.precomp ℝ (v' j ω) :
        StrongDual ℝ Y →L[ℝ] StrongDual ℝ E))) ∧
      (∀ j ∉ Ioc (0 : ℤ) n, v' j = 0) ∧
      ∀ f : ℤ → Ω → E, MartingaleOnCover f F μ → ∀ s : ℝ≥0∞, 1 ≤ s → s ≠ ∞ → ∀ k : ℤ, k ≤ n →
        MemLp (f k) s μ →
          martingaleTransform z' v' 0 f k =ᵐ[μ] martingaleTransform z v 0 f k := by
  classical
  obtain ⟨z₂, v₂, hz₂, hv₂, hz₂K, hv₂K, hz₂', hv₂', heq₂⟩ :=
    exists_adjoint_coefficients_window (Y := Y) hF hz hv hq hqt hK n
  let v₃ : ℤ → Ω → E →L[ℝ] Y := fun j ↦ if j ∈ Ioc (0 : ℤ) n then v₂ j else 0
  have hv₃ (j : ℤ) (hj : j ∈ Ioc (0 : ℤ) n) : v₃ j = v₂ j := ite_eq_left hj
  have hv₃' (j : ℤ) (hj : j ∉ Ioc (0 : ℤ) n) : v₃ j = 0 := ite_eq_right hj
  refine ⟨z₂, v₃, hz₂, fun j ↦ ?_, hz₂K, fun j ω ↦ ?_, hz₂', fun j ↦ ?_, hv₃', ?_⟩
  · by_cases hj : j ∈ Ioc (0 : ℤ) n
    · exact hv₃ j hj ▸ hv₂ j hj
    · exact hv₃' j hj ▸ stronglyMeasurable_const
  · by_cases hj : j ∈ Ioc (0 : ℤ) n
    · exact hv₃ j hj ▸ hv₂K j ω
    · simp [hv₃' j hj]
  · by_cases hj : j ∈ Ioc (0 : ℤ) n
    · exact hv₃ j hj ▸ hv₂' j hj
    · have h0 : (fun ω ↦ (ContinuousLinearMap.precomp ℝ (v₃ j ω) :
          StrongDual ℝ Y →L[ℝ] StrongDual ℝ E)) = fun _ ↦ 0 := by
        ext ω l x
        simp [hv₃' j hj]
      exact h0 ▸ stronglyMeasurable_const
  · intro f hf s hs hst k hkn hfk
    -- Up to time `n` only the coefficients in the window are used.
    have h₃ : martingaleTransform z₂ v₃ 0 f k = martingaleTransform z₂ v₂ 0 f k := by
      ext ω
      simp only [martingaleTransform_apply]
      exact congrArg _ (sum_congr rfl fun j hj ↦ by
        rw [hv₃ j (by simp at hj ⊢; omega)])
    exact h₃ ▸ heq₂ f hf s hs hst k hkn hfk

omit [CompleteSpace Y] in
/-- The adjoint route: coefficients bounded by `K` in operator norm, supported in the window
`(0, n]` and with strongly predictable Banach adjoints, with strong bounds `K` at `q` on the
windows `[0, k]`, satisfy the binary estimate at the conjugate exponents `p', q'`. -/
private theorem eLpNorm_martingaleTransform_le_of_adjoint_window
    (hF : IsPaleyWalshFiltration μ F r) (hz : StronglyMeasurable[F 0] z)
    (hv : ∀ j, StronglyMeasurable[F (j - 1)] (v j)) (hzK : ∀ ω, ‖z ω‖ ≤ K)
    (hvK : ∀ j ω, ‖v j ω‖ ≤ K)
    (hz' : StronglyMeasurable[F 0] (fun ω ↦ (ContinuousLinearMap.precomp ℝ (z ω) :
      StrongDual ℝ Y →L[ℝ] StrongDual ℝ E)))
    (hv' : ∀ j, StronglyMeasurable[F (j - 1)] (fun ω ↦ (ContinuousLinearMap.precomp ℝ (v j ω) :
      StrongDual ℝ Y →L[ℝ] StrongDual ℝ E)))
    {n : ℕ} (hsupp : ∀ j ∉ Ioc (0 : ℤ) n, v j = 0) {q : ℝ} (hq : 1 < q)
    (hwin : ∀ k : ℤ, 0 ≤ k → k ≤ n → ∀ g : ℤ → Ω → E, MartingaleOnCover g F μ →
      MemLp (g k) (.ofReal q) μ →
        eLpNorm (martingaleTransform z v 0 g k) (.ofReal q) μ ≤ K * eLpNorm (g k) (.ofReal q) μ)
    {p : ℝ} (hp : 1 < p) {f : ℤ → Ω → E} (hf : MartingaleOnCover f F μ)
    (hfn : MemLp (f n) (.ofReal p) μ) :
    eLpNorm (martingaleTransform z v 0 f n) (.ofReal p) μ ≤
      ENNReal.ofReal (2 ^ ((p / (p - 1))⁻¹ + (q / (q - 1))⁻¹ + 1) * (3 * Real.exp 1 + 1) *
        (1 + (p / (p - 1)) / (q / (q - 1))) * p) * K * eLpNorm (f n) (.ofReal p) μ := by
  have := hF.iIndepFun.isProbabilityMeasure
  have hpc : p.HolderConjugate (p / (p - 1)) := .conjExponent hp
  have hqc : q.HolderConjugate (q / (q - 1)) := .conjExponent hq
  have := hpc.ennrealOfReal
  have := hqc.ennrealOfReal
  have hzx (x : E) : StronglyMeasurable[F 0] fun ω ↦ z ω x :=
    (ContinuousLinearMap.apply ℝ Y x).continuous.comp_stronglyMeasurable hz
  have hvx (j : ℤ) (x : E) : StronglyMeasurable[F (j - 1)] fun ω ↦ v j ω x :=
    (ContinuousLinearMap.apply ℝ Y x).continuous.comp_stronglyMeasurable (hv j)
  have hzC : ∃ C, ∀ x, ∀ᵐ ω ∂μ, ‖z ω x‖ ≤ C * ‖x‖ :=
    ⟨K, fun x ↦ .of_forall fun ω ↦ (z ω).le_of_opNorm_le (hzK ω) x⟩
  have hvC (j : ℤ) : ∃ C, ∀ x, ∀ᵐ ω ∂μ, ‖v j ω x‖ ≤ C * ‖x‖ :=
    ⟨K, fun x ↦ .of_forall fun ω ↦ (v j ω).le_of_opNorm_le (hvK j ω) x⟩
  have hz'x (l : StrongDual ℝ Y) : StronglyMeasurable[F 0] fun ω ↦ l.comp (z ω) :=
    (ContinuousLinearMap.apply ℝ (StrongDual ℝ E) l).continuous.comp_stronglyMeasurable hz'
  have hv'x (j : ℤ) (l : StrongDual ℝ Y) : StronglyMeasurable[F (j - 1)] fun ω ↦ l.comp (v j ω) :=
    (ContinuousLinearMap.apply ℝ (StrongDual ℝ E) l).continuous.comp_stronglyMeasurable (hv' j)
  -- Precomposition with an operator does not increase its norm.
  have hprec (L : E →L[ℝ] Y) (hL : ‖L‖ ≤ K) :
      ‖(ContinuousLinearMap.precomp ℝ L : StrongDual ℝ Y →L[ℝ] StrongDual ℝ E)‖ ≤ K :=
    ContinuousLinearMap.opNorm_le_bound _ K.coe_nonneg fun l ↦ by
      rw [ContinuousLinearMap.precomp_apply, mul_comm]
      exact (l.opNorm_comp_le L).trans (by gcongr)
  -- The adjoint transform has the strong bound `K` at `q'` on the windows `[0, k]` ...
  have hwin' (k : ℤ) (hk : 0 ≤ k) (hkn : k ≤ n) (g : ℤ → Ω → StrongDual ℝ Y)
      (hg : MartingaleOnCover g F μ) (hgk : MemLp (g k) (.ofReal (q / (q - 1))) μ) :
      eLpNorm (martingaleTransform (fun ω ↦ ContinuousLinearMap.precomp ℝ (z ω))
        (fun j ω ↦ ContinuousLinearMap.precomp ℝ (v j ω)) 0 g k) (.ofReal (q / (q - 1))) μ ≤
        K * eLpNorm (g k) (.ofReal (q / (q - 1))) μ :=
    eLpNorm_martingaleTransform_adjoint_le_of_bound (p := .ofReal q) hk hzx hzC
      (fun j _ x ↦ hvx j x) (fun j _ ↦ hvC j) hz'x
      (fun j _ l ↦ (hv'x j l).mono (F.mono (by omega))) (fun g hg hgk ↦ hwin k hk hkn g hg hgk)
      hg hgk
  -- ... hence the binary estimate at `p'`, which returns to `p` by duality.
  have h := eLpNorm_martingaleTransform_le_of_adjoint_bound (p := .ofReal p)
    (q := .ofReal (p / (p - 1))) (by positivity : (0 : ℤ) ≤ n) hzx hzC (fun j _ x ↦ hvx j x)
    (fun j _ ↦ hvC j)
    (fun g hg hgn ↦ eLpNorm_martingaleTransform_le_of_window hF hz'x hv'x
      (fun ω ↦ hprec _ (hzK ω)) (fun j ω ↦ hprec _ (hvK j ω))
      (fun j hj ↦ by ext ω l x; simp [hsupp j hj]) hqc.symm.lt.le hwin' hpc.symm.lt hg hgn) hf hfn
  rwa [show p / (p - 1) / (p / (p - 1) - 1) = p from hpc.symm.conjExponent_eq] at h

/-- **Comparison of strong transform bounds on Paley–Walsh filtrations.** Let `F` be a
Paley–Walsh filtration, let the orbits of `z` be measurable for the tail σ-algebra and those of
each `v j` at time `j - 1`, and let `1 < p, q < ∞`. Suppose that the transform satisfies the
strong bound `‖T g‖_q ≤ K ‖g b‖_q` on every finite test `g` on a window `[a, b]`. Then every
martingale on a cover `f` with `f n ∈ Lᵖ` satisfies `‖T f‖_p ≤ c K ‖f n‖_p` for the transform
`T f = z (f 0) + ∑_{0 < j ≤ n} v j (f j - f (j - 1))`, where `c` is the minimum of the direct
binary factor `2 ^ (1 / p + 1 / q + 1) (3 e + 1) (1 + p / q) p'` and the same factor at the
conjugate exponents `p' = p / (p - 1)` and `q' = q / (q - 1)`, whose Doob factor `p'' = p`.

No bounds on the coefficients and no measurability of their adjoints are assumed: both are
recovered from the bound on finite tests and the finitely many cells of each level. -/
theorem eLpNorm_martingaleTransform_le_min (hF : IsPaleyWalshFiltration μ F r)
    (hz : ∀ x, StronglyMeasurable[⨅ j, F j] fun ω ↦ z ω x)
    (hv : ∀ j x, StronglyMeasurable[F (j - 1)] fun ω ↦ v j ω x)
    {q : ℝ} (hq : 1 < q)
    (hK : ∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃g : ℤ → Ω → E⦄, MartingaleOnCover g F μ →
      (∀ j ≤ a, g j = g a) → (∀ j, b ≤ j → g j = g b) → MemLp (g b) (.ofReal q) μ →
      eLpNorm (martingaleTransform z v a g b) (.ofReal q) μ ≤ K * eLpNorm (g b) (.ofReal q) μ)
    {p : ℝ} (hp : 1 < p) {f : ℤ → Ω → E} (hf : MartingaleOnCover f F μ) (n : ℕ)
    (hfn : MemLp (f n) (.ofReal p) μ) :
    eLpNorm (martingaleTransform z v 0 f n) (.ofReal p) μ ≤
      ENNReal.ofReal (min (2 ^ (p⁻¹ + q⁻¹ + 1) * (3 * Real.exp 1 + 1) *
          (1 + p / q) * (p / (p - 1)))
        (2 ^ ((p / (p - 1))⁻¹ + (q / (q - 1))⁻¹ + 1) * (3 * Real.exp 1 + 1) *
          (1 + (p / (p - 1)) / (q / (q - 1))) * p)) * K * eLpNorm (f n) (.ofReal p) μ := by
  have := hF.iIndepFun.isProbabilityMeasure
  have hq1 : (1 : ℝ≥0∞) ≤ .ofReal q := ENNReal.one_le_ofReal.2 hq.le
  have hp1 : (1 : ℝ≥0∞) ≤ .ofReal p := ENNReal.one_le_ofReal.2 hp.le
  obtain ⟨z', v', hz', hv', hz'K, hv'K, hz'', hv'', hsupp, heq⟩ :=
    exists_adjoint_coefficients (Y := Y) hF hz hv hq1 ENNReal.ofReal_ne_top hK n
  rw [← eLpNorm_congr_ae (heq f hf _ hp1 ENNReal.ofReal_ne_top n le_rfl hfn)]
  -- The new coefficients satisfy the strong bound at `q` on the windows `[0, k]`.
  have hwin (k : ℤ) (hk : 0 ≤ k) (hkn : k ≤ n) (g : ℤ → Ω → E) (hg : MartingaleOnCover g F μ)
      (hgk : MemLp (g k) (.ofReal q) μ) :
      eLpNorm (martingaleTransform z' v' 0 g k) (.ofReal q) μ ≤
        K * eLpNorm (g k) (.ofReal q) μ := by
    rw [eLpNorm_congr_ae (heq g hg _ hq1 ENNReal.ofReal_ne_top k hkn hgk)]
    exact eLpNorm_martingaleTransform_le_of_finiteTest hF hK hg hk hgk
  have hdir := eLpNorm_martingaleTransform_le_of_window hF
    (fun x ↦ (ContinuousLinearMap.apply ℝ Y x).continuous.comp_stronglyMeasurable hz')
    (fun j x ↦ (ContinuousLinearMap.apply ℝ Y x).continuous.comp_stronglyMeasurable (hv' j))
    hz'K hv'K hsupp hq.le hwin hp hf hfn
  have hadj := eLpNorm_martingaleTransform_le_of_adjoint_window hF hz' hv' hz'K hv'K hz'' hv''
    hsupp hq hwin hp hf hfn
  -- The better of the two factors.
  rcases le_total (2 ^ (p⁻¹ + q⁻¹ + 1) * (3 * Real.exp 1 + 1) * (1 + p / q) * (p / (p - 1)))
    (2 ^ ((p / (p - 1))⁻¹ + (q / (q - 1))⁻¹ + 1) * (3 * Real.exp 1 + 1) *
      (1 + (p / (p - 1)) / (q / (q - 1))) * p) with h | h
  · rwa [min_eq_left h]
  · rwa [min_eq_right h]

end Comparison

end IsPaleyWalshFiltration

end TauCeti
