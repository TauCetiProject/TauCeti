/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.Symmetry
import TauCeti.Analysis.Normed.Module.Basic
import TauCeti.Analysis.Normed.Module.RademacherSum.TailContraction
import TauCeti.Data.Fintype.Sort
import TauCeti.MeasureTheory.Function.LpSeminorm.TailComparison
import TauCeti.MeasureTheory.Integral.Lebesgue.Encard
import TauCeti.Probability.IdentDistrib.Basic
import TauCeti.Probability.Independence.Basic
import TauCeti.Probability.Independence.Sign
import TauCeti.Probability.IndependentSeries.SymmetricMaximal

/-!
# The contraction principle in tail form

Let `Z i` be finitely many independent random vectors in a real or complex normed space `E`,
each field-symmetric (`TauCeti.SymmetricLaw`): its law is invariant under multiplication by every
scalar of norm one. For scalars `a i` with `‖a i‖ ≤ 1` and every real `t`,

  `P(t < ‖∑ i, a i • Z i‖) ≤ 2 P(t < ‖∑ i, Z i‖)`.

Integrating the tails against `p tᵖ⁻¹` gives the moment bound
`‖∑ i, a i • Z i‖ₚ ≤ 2 ^ (1 / p) ‖∑ i, Z i‖ₚ` for every `p > 0`, including `p < 1`,
where the constant one can fail: for independent real signs `r₁, r₂`, deleting `r₂` turns
`‖r₁ + r₂‖ₚ = 2 ^ (1 - 1 / p)` into `‖r₁‖ₚ = 1`. For `1 ≤ p ≤ ∞` the sharper bound with
constant one is `ProbabilityTheory.iIndepFun.eLpNorm_sum_smul_le_of_phase_invariant_except_one`.

The proof rotates away the phases of the coefficients, which does not change the joint law by
field symmetry. It then orders the remaining moduli decreasingly. Summation by parts writes the
contracted sum as a combination of partial sums of the reordered family with nonnegative weights
of total mass at most one. Hence the contracted sum has norm at most the largest norm of such a
partial sum. Lévy's inequality bounds the tail of that maximum by twice the tail of the full sum.

The complex estimate assumes invariance under every unit scalar. Sign symmetry alone does
not suffice in general. In complex `ℓ∞²` with independent real signs `r, s`, the summands
`r • (1, 1)` and `(s * I) • (1, -1)` are invariant under negation and their sum has norm `√2`
everywhere. Multiplying the second summand by `-I` gives a sum of norm `2` everywhere, so the
tail comparison fails at `t = 3 / 2`.

## Main results

* `TauCeti.measure_lt_norm_sum_smul_le_of_map_units_smul_eq`: for nonnegative contractions of
  a jointly sign-invariant family, the tail probability is at most twice the original one.
* `ProbabilityTheory.iIndepFun.measure_lt_norm_sum_smul_le`: the tail comparison with factor two.
* `ProbabilityTheory.iIndepFun.measure_lt_norm_sum_smul_le_of_aestronglyMeasurable`: the same
  comparison for almost everywhere strongly measurable summands in a space whose σ-algebra
  contains the open sets, which need not be separable.
* `ProbabilityTheory.iIndepFun.eLpNorm_sum_smul_le_two_rpow_inv_mul`: the moment comparison with
  factor `2 ^ (1 / p)` for every exponent.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II:
  Probabilistic Methods and Operator Theory*, Springer, 2017, Theorem 6.6.1, p. 47.
* M. Ledoux and M. Talagrand, *Probability in Banach Spaces*, Springer, 1991, Theorem 4.4
  (the case of Rademacher averages).
-/

public section

open MeasureTheory ProbabilityTheory Finset
open TauCeti
open TauCeti.Probability (partialSum partialSum_apply)
open scoped ENNReal

namespace ProbabilityTheory.iIndepFun

variable {Ω ι 𝕜 E : Type*} [MeasurableSpace Ω] [Fintype ι] [RCLike 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [MeasurableSpace E] [OpensMeasurableSpace E]
  [MeasurableAdd₂ E] [MeasurableConstSMul 𝕜 E] {μ : Measure Ω} {Z : ι → Ω → E}

/-- Rotating away the phases of the coefficients does not change the law of an independent sum
of field-symmetric random vectors, so its tails are those of the sum with coefficients
`‖a i‖`. -/
private theorem measure_lt_norm_sum_smul_eq_norm (hind : iIndepFun Z μ)
    (hsym : ∀ i, SymmetricLaw 𝕜 (Z i) μ) (a : ι → 𝕜) (t : ℝ) :
    μ {ω | t < ‖∑ i, a i • Z i ω‖} = μ {ω | t < ‖∑ i, ((‖a i‖ : ℝ) : 𝕜) • Z i ω‖} := by
  choose u hu hau using fun i ↦ RCLike.exists_norm_mul_eq_self (a i)
  have hφ : Measurable fun z : ι → E ↦ ∑ i, ((‖a i‖ : ℝ) : 𝕜) • z i :=
    Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).const_smul _
  have hid := (hind.identDistrib_smul_of_symmetricLaw hsym u hu).comp hφ
  have hs : MeasurableSet {x : E | t < ‖x‖} :=
    measurableSet_lt measurable_const continuous_norm.measurable
  simpa only [Function.comp_def, smul_smul, mul_comm _ (u _), hau, Set.preimage_ofPred_eq] using
    hid.measure_mem_eq hs

/-- The tail comparison for real coefficients in `[0, 1]`, listed in decreasing order along an
enumeration `e` of the index type. -/
private theorem measure_lt_norm_sum_smul_le_of_antitone (hind : iIndepFun Z μ)
    (hsym : ∀ i, SymmetricLaw 𝕜 (Z i) μ) {n : ℕ} (e : Fin n ≃ ι) {c : ι → ℝ}
    (hc₀ : ∀ i, 0 ≤ c i) (hc₁ : ∀ i, c i ≤ 1) (hc : Antitone (c ∘ e)) (t : ℝ) :
    μ {ω | t < ‖∑ i, (c i : 𝕜) • Z i ω‖} ≤ 2 * μ {ω | t < ‖∑ i, Z i ω‖} := by
  classical
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  have _ : IsScalarTower ℝ 𝕜 E := .restrictScalars ℝ 𝕜 E
  have : MeasurableNeg E :=
    ⟨by simpa only [neg_smul, one_smul] using measurable_const_smul (α := E) (-1 : 𝕜)⟩
  -- The reordered family, padded by zero after the first `n` indices, and its weights.
  let X : ℕ → Ω → E := fun k ω ↦ if hk : k < n then Z (e ⟨k, hk⟩) ω else 0
  let w : ℕ → ℝ := fun k ↦ if hk : k < n then c (e ⟨k, hk⟩) else 0
  have hXind : iIndepFun X μ := by
    let g : {k : ℕ | k < n} → ι := fun k ↦ e ⟨k.val, k.property⟩
    have hg : Function.Injective g := fun k l hkl ↦
      Subtype.ext (by simpa [g, Fin.ext_iff] using e.injective hkl)
    have hrestrict : (fun k : {k : ℕ | k < n} ↦ X k.val) = fun k ↦ Z (g k) := by
      funext k
      simp [X, g, show k.val < n from k.property]
    refine iIndepFun.of_subtype_of_ae_eq_const_outside (s := {k : ℕ | k < n}) ?_ fun k hk ↦
      ⟨0, Filter.Eventually.of_forall fun ω ↦ by simp_all [X]⟩
    rw [hrestrict]
    exact hind.precomp hg
  have hXsym (k : ℕ) (hk : k < n) : IdentDistrib (fun ω ↦ -X k ω) (X k) μ μ := by
    simpa [X, hk] using symmetricLaw_iff.1 (hsym (e ⟨k, hk⟩)) (-1) (by simp)
  -- By summation by parts, the contracted sum is no larger than some partial sum.
  have hsub : {ω | t < ‖∑ i, (c i : 𝕜) • Z i ω‖} ⊆
      {ω | ∃ k ≤ n, t < ‖partialSum X k ω‖} := by
    intro ω hω
    by_contra hcon
    simp only [Set.mem_ofPred_eq, not_exists, not_and, not_lt] at hω hcon
    have ht : 0 ≤ t := by simpa using hcon 0 (Nat.zero_le n)
    have hw : AntitoneOn w (Set.Iio n) := fun i hi j hj hij ↦ by
      simpa [w, Set.mem_Iio.1 hi, Set.mem_Iio.1 hj] using
        hc (show (⟨i, hi⟩ : Fin n) ≤ ⟨j, hj⟩ from hij)
    have hw₀ : 0 ≤ w (n - 1) := by simp only [w]; split_ifs <;> simp [hc₀]
    have hw₁ : w 0 ≤ 1 := by simp only [w]; split_ifs <;> simp [hc₁]
    have habel := TauCeti.norm_sum_range_smul_le_of_antitoneOn (a := fun k ↦ X k ω)
      (fun k hk ↦ by simpa [partialSum_apply] using hcon k hk) hw hw₀
    have heq : ∑ i, (c i : 𝕜) • Z i ω = ∑ k ∈ range n, w k • X k ω := by
      rw [← e.sum_comp, ← Fin.sum_univ_eq_sum_range (fun k ↦ w k • X k ω)]
      simp only [RCLike.real_smul_eq_coe_smul (K := 𝕜)]
      simp [w, X]
    rw [heq] at hω
    nlinarith
  have hsumX (ω : Ω) : partialSum X n ω = ∑ i, Z i ω := by
    rw [partialSum_apply, ← Fin.sum_univ_eq_sum_range (fun k ↦ X k ω), ← e.sum_comp]
    simp [X]
  calc μ {ω | t < ‖∑ i, (c i : 𝕜) • Z i ω‖}
      ≤ μ {ω | ∃ k ≤ n, t < ‖partialSum X k ω‖} := measure_mono hsub
    _ ≤ 2 * μ {ω | t < ‖partialSum X n ω‖} :=
        hXind.measure_exists_lt_norm_partialSum_le hXsym t
    _ = 2 * μ {ω | t < ‖∑ i, Z i ω‖} := by simp only [hsumX]

/-- **The contraction principle in tail form.** Let `Z i` be finitely many independent random
vectors in a real or complex normed space, each field-symmetric. For scalars with `‖a i‖ ≤ 1`
and every real `t`, `P(t < ‖∑ i, a i • Z i‖) ≤ 2 P(t < ‖∑ i, Z i‖)`. No moment or
integrability assumption is needed. -/
theorem measure_lt_norm_sum_smul_le (hind : iIndepFun Z μ)
    (hsym : ∀ i, SymmetricLaw 𝕜 (Z i) μ) {a : ι → 𝕜} (ha : ∀ i, ‖a i‖ ≤ 1) (t : ℝ) :
    μ {ω | t < ‖∑ i, a i • Z i ω‖} ≤ 2 * μ {ω | t < ‖∑ i, Z i ω‖} := by
  rw [measure_lt_norm_sum_smul_eq_norm hind hsym a t]
  -- Enumerate the indices so that the moduli `‖a i‖` decrease.
  obtain ⟨σ, hσ⟩ := Fintype.exists_equiv_fin_antitone_comp_symm fun i ↦ ‖a i‖
  exact measure_lt_norm_sum_smul_le_of_antitone hind hsym σ.symm (fun i ↦ norm_nonneg _) ha hσ t

end ProbabilityTheory.iIndepFun

/-! ### Strongly measurable summands

In a nonseparable space, addition need not be jointly Borel measurable. For a.e. strongly
measurable summands, `IdentDistrib.finsetSum` lets us transfer the joint law through summation.
Averaging the sign-cube bound then gives the comparison even for dependent vectors whose
joint law is invariant under coordinatewise sign changes. -/

namespace TauCeti

/-- For coefficients in `[0, 1]`, the contracted tail probability is at most twice the original
tail probability whenever all coordinatewise sign changes preserve the joint law. -/
theorem measure_lt_norm_sum_smul_le_of_map_units_smul_eq {Ω ι E : Type*}
    [MeasurableSpace Ω] [Fintype ι] [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure Ω} {X : ι → Ω → E}
    (hX : ∀ i, AEStronglyMeasurable (X i) μ)
    (hs : ∀ ε : ι → ℤˣ, μ.map (fun ω i ↦ ε i • X i ω) = μ.map (fun ω i ↦ X i ω))
    {a : ι → ℝ} (ha₀ : ∀ i, 0 ≤ a i) (ha₁ : ∀ i, a i ≤ 1) (t : ℝ) :
    μ {ω | t < ‖∑ i, a i • X i ω‖} ≤ 2 * μ {ω | t < ‖∑ i, X i ω‖} := by
  classical
  have hlaw (b : ι → ℝ) (ε : ι → ℤˣ) :
      IdentDistrib (fun ω ↦ ‖∑ i, b i • (ε i • X i ω)‖)
        (fun ω ↦ ‖∑ i, b i • X i ω‖) μ μ := by
    have hd : IdentDistrib (fun ω i ↦ ε i • X i ω) (fun ω i ↦ X i ω) μ μ :=
      ⟨.of_eval (fun i ↦ (hX i).aemeasurable.const_smul _),
        .of_eval (fun i ↦ (hX i).aemeasurable), hs ε⟩
    exact ((hd.comp (Measurable.of_eval fun i ↦ (measurable_pi_apply i).const_smul (b i)))
      |>.finsetSum univ (fun i _ ↦ ((hX i).const_smul (ε i)).const_smul (b i))).comp
        continuous_norm.measurable
  let P (b : ι → ℝ) (ε : ι → ℤˣ) (ω : Ω) := t < ‖∑ i, b i • (ε i • X i ω)‖
  have hI (b : ι → ℝ) :
      (∫⁻ ω, ({ε | P b ε ω}.encard : ℝ≥0∞) ∂μ) =
        Fintype.card (ι → ℤˣ) * μ {ω | t < ‖∑ i, b i • X i ω‖} := by
    rw [lintegral_encard_setOf_eq_tsum₀ μ (P := P b) fun ε ↦
      (hlaw b ε).aemeasurable_fst.nullMeasurableSet_preimage measurableSet_Ioi]
    have hm (ε : ι → ℤˣ) : μ {ω | P b ε ω} = μ {ω | t < ‖∑ i, b i • X i ω‖} :=
      (hlaw b ε).measure_mem_eq measurableSet_Ioi
    simp [hm, tsum_fintype]
  have hcount (ω : Ω) : ({ε | P a ε ω}.encard : ℝ≥0∞) ≤
      2 * ({ε | P (fun _ ↦ 1) ε ω}.encard : ℝ≥0∞) := by
    rw [← Set.coe_ncard_eq_encard, ← Set.coe_ncard_eq_encard]
    simp only [P, one_smul, smul_comm (a _) (_ : ℤˣ)]
    exact_mod_cast ncard_lt_norm_sum_smul_le_two_mul a (fun i ↦ X i ω) ha₀ ha₁ t
  have h := lintegral_mono (μ := μ) hcount
  rw [hI a, lintegral_const_mul' 2 _ (by norm_num), hI (fun _ ↦ 1)] at h
  simp only [one_smul] at h
  have hpos : (0 : ℝ≥0∞) < Fintype.card (ι → ℤˣ) := by exact_mod_cast Fintype.card_pos
  exact (ENNReal.mul_le_mul_iff_right hpos.ne' (by simp)).mp (by rwa [mul_left_comm 2] at h)

end TauCeti

namespace ProbabilityTheory.iIndepFun

variable {Ω ι 𝕜 E : Type*} [MeasurableSpace Ω] [Fintype ι] [RCLike 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [MeasurableSpace E] [OpensMeasurableSpace E]
  {μ : Measure Ω} {Z : ι → Ω → E}

/-- **The contraction principle in tail form** for almost everywhere strongly measurable
summands in a space whose σ-algebra contains the open sets, which need not be separable. Let
`Z i` be finitely many independent field-symmetric random vectors. For scalars with `‖a i‖ ≤ 1`
and every real `t`, `P(t < ‖∑ i, a i • Z i‖) ≤ 2 P(t < ‖∑ i, Z i‖)`. -/
theorem measure_lt_norm_sum_smul_le_of_aestronglyMeasurable (hind : iIndepFun Z μ)
    (hZ : ∀ i, AEStronglyMeasurable (Z i) μ) (hsym : ∀ i, SymmetricLaw 𝕜 (Z i) μ)
    {a : ι → 𝕜} (ha : ∀ i, ‖a i‖ ≤ 1) (t : ℝ) :
    μ {ω | t < ‖∑ i, a i • Z i ω‖} ≤ 2 * μ {ω | t < ‖∑ i, Z i ω‖} := by
  -- Independence and field symmetry pass to the coarser Borel σ-algebra, which then replaces
  -- the given one on `E`.
  have hid : @Measurable E E _ (borel E) id := measurable_id'' OpensMeasurableSpace.borel_le
  have hsym' (i : ι) (c : 𝕜) (hc : ‖c‖ = 1) := @IdentDistrib.comp _ _ _ _ _ _ _ (borel E) _ _ _ _
    _ (symmetricLaw_iff.1 (hsym i) c hc) hid
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  replace hind : iIndepFun Z μ := hind.comp (fun _ ↦ id) fun _ ↦ hid
  replace hsym (i : ι) : SymmetricLaw 𝕜 (Z i) μ := symmetricLaw_iff.2 (hsym' i)
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  have : IsScalarTower ℝ 𝕜 E := .restrictScalars ℝ 𝕜 E
  choose u hu hau using fun i ↦ RCLike.exists_norm_mul_eq_self (a i)
  let Y (i : ι) (ω : Ω) := u i • Z i ω
  have hY (i : ι) : AEStronglyMeasurable (Y i) μ := (hZ i).const_smul _
  have hindY : iIndepFun Y μ := hind.comp _ fun i ↦ measurable_const_smul (u i)
  have hsY (i : ι) : (μ.map (Y i)).IsNegInvariant := by
    dsimp only [Y]
    rw [(symmetricLaw_iff.1 (hsym i) (u i) (hu i)).map_eq]
    exact (symmetricLaw_real_iff.1 (hsym i).restrictScalars).2
  have h := measure_lt_norm_sum_smul_le_of_map_units_smul_eq hY
    (fun ε ↦ hindY.map_units_smul_eq (fun i ↦ (hY i).aemeasurable) fun i _ ↦ hsY i)
    (fun i ↦ norm_nonneg (a i)) ha t
  have hd := hind.identDistrib_smul_of_symmetricLaw hsym u hu
  have hsum : μ {ω | t < ‖∑ i, Y i ω‖} = μ {ω | t < ‖∑ i, Z i ω‖} :=
    ((hd.finsetSum univ fun i _ ↦ hY i).comp continuous_norm.measurable).measure_mem_eq
      measurableSet_Ioi
  simpa only [hsum, Y, RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_smul,
    mul_comm _ (u _), hau] using h

/-- **The contraction principle in moment form.** Let `Z i` be finitely many independent
field-symmetric, almost everywhere strongly measurable random vectors in a real or complex
normed space, which need not be separable. For scalars with `‖a i‖ ≤ 1` and every exponent `p`,
`‖∑ i, a i • Z i‖ₚ ≤ 2 ^ (1 / p) ‖∑ i, Z i‖ₚ`, where `1 / p` is read as `p.toReal⁻¹`, so that
the factor is `1` for `p = ∞`. This includes `0 < p < 1`, where the constant one can fail. -/
theorem eLpNorm_sum_smul_le_two_rpow_inv_mul (hind : iIndepFun Z μ)
    (hZ : ∀ i, AEStronglyMeasurable (Z i) μ) (hsym : ∀ i, SymmetricLaw 𝕜 (Z i) μ)
    {a : ι → 𝕜} (ha : ∀ i, ‖a i‖ ≤ 1) (p : ℝ≥0∞) :
    eLpNorm (fun ω ↦ ∑ i, a i • Z i ω) p μ ≤
      2 ^ p.toReal⁻¹ * eLpNorm (fun ω ↦ ∑ i, Z i ω) p μ :=
  eLpNorm_le_rpow_inv_mul_of_measure_lt_le
    (Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ (hZ i).const_smul (a i))
    (Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ hZ i)
    (fun t _ ↦ measure_lt_norm_sum_smul_le_of_aestronglyMeasurable hind hZ hsym ha t) p

end ProbabilityTheory.iIndepFun
