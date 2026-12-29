/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.HaarBasis.Basic

/-!
# Banach-valued Haar expansions on the unit interval

The scalar Haar functions, with vector-valued coefficients, expand every Bochner `Lᵖ`
function for `1 ≤ p < ∞`. The ordered partial sums are dyadic conditional expectations,
so this convergence includes the endpoint `p = 1` and requires no geometric assumption
on the Banach space. For mean-zero functions the constant term can be omitted.

We use the existing unnormalized Haar functions `haarFun`. The coefficient of a
cancellative Haar function is half the difference of the averages over its children;
equivalently it is the integral against that Haar function divided by its support's measure.
This gives the same projection as the `L²`-normalized Haar convention.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.2, pp. 287–290.
-/

public section

noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology unitInterval

namespace TauCeti.unitInterval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The vector coefficient of the unnormalized Haar function `haarFun n`.
The zeroth coefficient is the mean; a positive coefficient is half the difference
of the averages over the two children of `dyadicCell n`. -/
def haarCoeff (f : I → E) (n : ℕ) : E :=
  if n = 0 then ∫ x, f x else
    (2⁻¹ : ℝ) • ((⨍ x in dyadicCell (2 * n), f x) - ⨍ x in dyadicCell (2 * n + 1), f x)

/-- The constant Haar coefficient is the mean. -/
@[simp]
theorem haarCoeff_zero (f : I → E) : haarCoeff f 0 = ∫ x, f x := by
  simp [haarCoeff]

/-- A cancellative coefficient is half the difference of the child averages. -/
theorem haarCoeff_of_pos (f : I → E) {n : ℕ} (hn : 0 < n) :
    haarCoeff f n = (2⁻¹ : ℝ) •
      ((⨍ x in dyadicCell (2 * n), f x) - ⨍ x in dyadicCell (2 * n + 1), f x) := by
  simp [haarCoeff, hn.ne']

/-- Haar coefficients preserve addition of integrable functions. -/
theorem haarCoeff_add {f g : I → E} (hf : Integrable f) (hg : Integrable g) (n : ℕ) :
    haarCoeff (f + g) n = haarCoeff f n + haarCoeff g n := by
  by_cases hn : n = 0
  · simp [hn, integral_add hf hg]
  · simp only [haarCoeff, hn, ↓reduceIte,
      setAverage_add hf.integrableOn hg.integrableOn]
    module

/-- Haar coefficients preserve finite sums of integrable functions. -/
theorem haarCoeff_sum {ι : Type*} (s : Finset ι) (f : ι → I → E)
    (hf : ∀ i ∈ s, Integrable (f i)) (n : ℕ) :
    haarCoeff (fun x ↦ ∑ i ∈ s, f i x) n = ∑ i ∈ s, haarCoeff (f i) n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [haarCoeff]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [← Pi.add_def, haarCoeff_add (hf i (by simp))
      (integrable_finsetSum s fun j hj ↦ hf j (by simp [hj])),
      ih (fun j hj ↦ hf j (by simp [hj]))]

/-- Haar coefficients commute with real or complex scalar multiplication. -/
@[simp]
theorem haarCoeff_const_smul {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E]
    (c : 𝕜) (f : I → E) (n : ℕ) :
    haarCoeff (c • f) n = c • haarCoeff f n := by
  by_cases hn : n = 0
  · simp [hn, integral_smul]
  · simp only [haarCoeff, hn, ↓reduceIte, Pi.smul_apply, average_const_smul]
    rw [← smul_sub, smul_comm]

/-- Haar coefficients depend only on the almost-everywhere class of the function. -/
theorem haarCoeff_congr_ae {f g : I → E} (h : f =ᵐ[volume] g) (n : ℕ) :
    haarCoeff f n = haarCoeff g n := by
  by_cases hn : n = 0
  · simpa [hn] using integral_congr_ae h
  · simp only [haarCoeff, hn, ↓reduceIte,
      average_congr (ae_restrict_of_ae h)]

variable {f : I → E}

/-- A cancellative coefficient is the Bochner integral against the Haar function,
divided by the measure of its support. Integrability is required only on that support. -/
theorem haarCoeff_eq_integral {n : ℕ} (hf : IntegrableOn f (dyadicCell n)) (hn : 0 < n) :
    haarCoeff f n = (volume.real (dyadicCell n))⁻¹ • ∫ x, haarFun n x • f x := by
  rw [dyadicCell_eq_union hn] at hf
  have hleft := (hf.mono_set Set.subset_union_left).integrable_indicator
    (measurableSet_dyadicCell _)
  have hright := (hf.mono_set Set.subset_union_right).integrable_indicator
    (measurableSet_dyadicCell _)
  have hfun : (fun x ↦ haarFun n x • f x) =
      fun x ↦ (dyadicCell (2 * n)).indicator f x -
        (dyadicCell (2 * n + 1)).indicator f x := by
    ext x
    simp only [haarFun_of_ne_zero hn.ne', Pi.sub_apply, sub_smul,
      ← Set.indicator_smul_apply_left, Pi.one_apply, one_smul]
  rw [hfun, integral_sub hleft hright,
    integral_indicator (measurableSet_dyadicCell _),
    integral_indicator (measurableSet_dyadicCell _), haarCoeff_of_pos f hn]
  have hleft := volume_real_dyadicCell_two_mul_add (e := 0) hn two_pos
  have hright := volume_real_dyadicCell_two_mul_add hn one_lt_two
  simp only [add_zero] at hleft
  simp only [setAverage_eq, hleft, hright, inv_div, smul_sub, smul_smul]
  congr 1 <;> module

section

variable [CompleteSpace E] {m n : ℕ}

/-- The cancellative Haar coefficient of a vector on cell `m` vanishes for `m < 2 * n`.
Otherwise, the value of `haarFun n` at any point of the cell determines the sign,
with value zero for disjoint support. -/
theorem haarCoeff_indicator_dyadicCell (hn : 0 < n) {x : I} (hx : x ∈ dyadicCell m) (z : E) :
    haarCoeff ((dyadicCell m).indicator fun _ ↦ z) n =
      if m < 2 * n then 0 else
        (volume.real (dyadicCell m) / volume.real (dyadicCell n)) • (haarFun n x • z) := by
  have hi := (integrable_const (μ := volume) z).indicator (measurableSet_dyadicCell m)
  rw [haarCoeff_eq_integral hi.integrableOn hn, ← Set.indicator_smul,
    integral_indicator (measurableSet_dyadicCell m), integral_smul_const]
  split_ifs with h
  · rw [setIntegral_haarFun_eq_zero hn le_rfl (measurableSet_dyadicFiltration_dyadicCell h),
      zero_smul, smul_zero]
  · have he : Set.EqOn (haarFun n) (fun _ ↦ haarFun n x) (dyadicCell m) :=
      fun _ hy ↦ haarFun_eq_of_mem_dyadicCell (by omega) hy hx
    rw [setIntegral_congr_fun (measurableSet_dyadicCell m) he, setIntegral_const]
    simp only [smul_eq_mul, div_eq_inv_mul, smul_smul, mul_assoc]

/-- At the parent of either child the coefficient is half the vector, with positive
sign for the left child and negative sign for the right child. -/
@[simp]
theorem haarCoeff_indicator_dyadicCell_two_mul_add (hn : 0 < n) {e : ℕ} (he : e < 2) (z : E) :
    haarCoeff ((dyadicCell (2 * n + e)).indicator fun _ ↦ z) n =
      (-1 : ℝ) ^ e • ((2⁻¹ : ℝ) • z) := by
  obtain ⟨x, hx⟩ := nonempty_of_measure_ne_zero
    (volume_dyadicCell_ne_zero (show 0 < 2 * n + e by omega))
  have hs : haarFun n x = (-1 : ℝ) ^ e := by
    rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl
    · simpa using haarFun_eq_one hn hx
    · simpa using haarFun_eq_neg_one hn hx
  have hv : volume.real (dyadicCell n) ≠ 0 := by
    rw [volume_real_dyadicCell hn]
    positivity
  rw [haarCoeff_indicator_dyadicCell hn hx, ite_eq_right (by omega), hs,
    volume_real_dyadicCell_two_mul_add hn he, div_div_cancel_left₀ hv, smul_comm]

/-- A nonzero dyadic indicator has a nonzero coefficient at its parent, or at the
mean for the whole interval. Later coefficients vanish by `haarCoeff_indicator_dyadicCell`. -/
theorem haarCoeff_indicator_dyadicCell_div_two_ne_zero (hm : 0 < m) {z : E} (hz : z ≠ 0) :
    haarCoeff ((dyadicCell m).indicator fun _ ↦ z) (m / 2) ≠ 0 := by
  by_cases h : m = 1
  · subst m
    simpa [dyadicCell_one] using hz
  have he : m = 2 * (m / 2) + m % 2 := by omega
  have hc := haarCoeff_indicator_dyadicCell_two_mul_add (n := m / 2) (e := m % 2)
    (by omega) (by omega) z
  rw [← he] at hc
  rw [hc]
  exact smul_ne_zero (pow_ne_zero _ (by norm_num)) (smul_ne_zero (by norm_num) hz)

end

/-- The Haar coefficient maps separate the components of a vector-valued Haar expansion. -/
@[simp]
theorem haarCoeff_haarFun_smul [CompleteSpace E] (n m : ℕ) (z : E) :
    haarCoeff (fun x ↦ haarFun m x • z) n = if n = m then z else 0 := by
  have hint := ((memLp_haarFun 1 m).integrable le_rfl).smul_const z
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [haarCoeff_zero, integral_smul_const]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · simp [integral_haarFun hm, hm.ne]
  · rw [haarCoeff_eq_integral hint.integrableOn hn]
    simp_rw [smul_smul]
    rw [integral_smul_const]
    by_cases hnm : n = m
    · subst m
      rw [integral_haarFun_mul_self hn, inv_smul_smul₀]
      · simp
      · exact ENNReal.toReal_ne_zero.mpr ⟨volume_dyadicCell_ne_zero hn, measure_ne_top _ _⟩
    · rw [integral_haarFun_mul_of_ne hnm]
      simp [hnm]

/-- A finite Haar polynomial has the prescribed coefficients on its index set and zero
coefficients elsewhere. -/
@[simp]
theorem haarCoeff_finsetSum_haarFun_smul [CompleteSpace E]
    (s : Finset ℕ) (v : ℕ → E) (k : ℕ) :
    haarCoeff (fun x ↦ ∑ j ∈ s, haarFun j x • v j) k = if k ∈ s then v k else 0 := by
  rw [haarCoeff_sum s _ (fun j _ ↦
    ((memLp_haarFun 1 j).integrable le_rfl).smul_const _)]
  simp only [haarCoeff_haarFun_smul, Finset.sum_ite_eq]

/-- On each point, adding the next Haar component refines one dyadic average. -/
private theorem average_dyadicAtom_succ {N : ℕ} (hf : IntegrableOn f (dyadicCell N))
    (hN : 0 < N) (x : I) :
    (⨍ y in dyadicCell (dyadicAtom (N + 1) x), f y) =
      (⨍ y in dyadicCell (dyadicAtom N x), f y) + haarFun N x • haarCoeff f N := by
  have hmid := setAverage_dyadicCell_eq_half_smul_add hf hN
  rw [haarCoeff_of_pos f hN]
  by_cases hx : dyadicAtom (N + 1) x < 2 * N
  · rw [dyadicAtom_eq_of_lt_two_mul hx]
    have hnot : x ∉ dyadicCell N := by
      intro hc
      have hI : N ∈ Set.Ico N (2 * N) := ⟨le_rfl, by omega⟩
      have h := (dyadicAtom_eq_iff hI).2 hc
      have := (dyadicAtom_mem_Ico (by omega : 0 < N + 1) x).1
      rw [dyadicAtom_eq_of_lt_two_mul hx] at h
      omega
    rw [haarFun_eq_zero hN hnot, zero_smul, add_zero]
  · have hx' := not_lt.1 hx
    rw [dyadicAtom_eq_of_two_mul_le hN hx', hmid]
    have hlt := (dyadicAtom_mem_Ico (by omega : 0 < N + 1) x).2
    have hc := mem_dyadicCell_dyadicAtom (N + 1) x
    rcases (by omega : dyadicAtom (N + 1) x = 2 * N ∨
      dyadicAtom (N + 1) x = 2 * N + 1) with h | h
    · rw [h] at hc ⊢
      rw [haarFun_eq_one hN hc, one_smul, smul_add, smul_sub]
      module
    · rw [h] at hc ⊢
      rw [haarFun_eq_neg_one hN hc, neg_one_smul, smul_add, smul_sub]
      module

/-- Ordered Haar sums equal the averages on the current dyadic atoms, pointwise. -/
theorem sum_range_haarFun_smul_haarCoeff (hf : Integrable f) {N : ℕ} (hN : 0 < N) (x : I) :
    ∑ n ∈ Finset.range N, haarFun n x • haarCoeff f n =
      ⨍ y in dyadicCell (dyadicAtom N x), f y := by
  induction N, hN using Nat.le_induction with
  | base =>
    have h : dyadicAtom 1 x = 1 := by
      obtain ⟨hl, hu⟩ := dyadicAtom_mem_Ico (N := 1) (by omega) x
      omega
    simp [h, dyadicCell_one, average_eq_integral]
  | succ N hN ih =>
    rw [Finset.sum_range_succ, ih, average_dyadicAtom_succ hf.integrableOn hN]

/-- Ordered Banach-valued Haar sums are dyadic conditional expectations. -/
theorem sum_range_haarFun_smul_haarCoeff_ae_eq_condExp [CompleteSpace E]
    (hf : Integrable f) {N : ℕ} (hN : 0 < N) :
    (fun x ↦ ∑ n ∈ Finset.range N, haarFun n x • haarCoeff f n) =ᵐ[volume]
      volume[f | dyadicFiltration N] := by
  refine (Filter.EventuallyEq.of_eq (funext (sum_range_haarFun_smul_haarCoeff hf hN))).trans ?_
  exact (condExp_dyadicFiltration_ae_eq N hf).symm

/-- Every ordered Haar partial sum is contractive in the Bochner `Lᵖ` seminorm. -/
theorem eLpNorm_sum_range_haarFun_smul_haarCoeff_le [CompleteSpace E]
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hf : MemLp f p) (N : ℕ) :
    eLpNorm (fun x ↦ ∑ n ∈ Finset.range N, haarFun n x • haarCoeff f n) p volume ≤
      eLpNorm f p volume := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · rw [eLpNorm_congr_ae (sum_range_haarFun_smul_haarCoeff_ae_eq_condExp (hf.integrable hp) hN)]
    exact eLpNorm_condExp_le_eLpNorm f hp

/-- The ordered Haar expansion converges in every Bochner `Lᵖ`, `1 ≤ p < ∞`,
including the constant coefficient. -/
theorem tendsto_eLpNorm_sum_range_haarFun_smul_haarCoeff [CompleteSpace E]
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) (hf : MemLp f p) :
    Tendsto (fun N ↦ eLpNorm
      ((fun x ↦ ∑ n ∈ Finset.range N, haarFun n x • haarCoeff f n) - f) p volume)
      atTop (𝓝 0) := by
  refine (tendsto_eLpNorm_condExp_dyadicFiltration hp1 hp hf).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  exact eLpNorm_congr_ae
    ((sum_range_haarFun_smul_haarCoeff_ae_eq_condExp (hf.integrable hp1) hN).symm.sub
      Filter.EventuallyEq.rfl)

/-- For a mean-zero Bochner `Lᵖ` function the cancellative Haar expansion alone converges. -/
theorem tendsto_eLpNorm_sum_Ico_haarFun_smul_haarCoeff [CompleteSpace E]
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) (hf : MemLp f p) (hmean : ∫ x, f x = 0) :
    Tendsto (fun N ↦ eLpNorm
      ((fun x ↦ ∑ n ∈ Finset.Ico 1 N, haarFun n x • haarCoeff f n) - f) p volume)
      atTop (𝓝 0) := by
  refine (tendsto_eLpNorm_sum_range_haarFun_smul_haarCoeff hp1 hp hf).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  congr 1
  ext x
  have h := Finset.sum_range_add_sum_Ico (fun n ↦ haarFun n x • haarCoeff f n) hN
  simpa [hmean] using h.symm

end TauCeti.unitInterval
