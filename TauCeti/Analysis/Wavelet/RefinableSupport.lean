/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.LpSpace
public import TauCeti.Analysis.Wavelet.Multiresolution
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.Analysis.Fourier.FourierCharDeriv
import TauCeti.MeasureTheory.Function.L1Space.Integrable

/-!
# The support of a refinable function

Let `(hₙ)` be a finite mask, indexed by integers in `[a, b]`. A function `φ` on the line that
satisfies the refinement equation `φ = ∑ₙ hₙ φ(2 · - n)` is usually known only through the mask: it
is constructed from its Fourier transform, the infinite product `∏_{j ≥ 1} m(ξ / 2ʲ)` of the symbol
`m(ξ) = ½ ∑ₙ hₙ e^{-2πinξ}`. This file shows that `φ` vanishes almost everywhere outside `[a, b]`.
In particular the scaling function of a Daubechies mask of order `N`, which is indexed by
`0, …, 2N - 1`, has support in `[0, 2N - 1]`, and so its wavelet has compact support.

There are two versions. The first starts from the refinement equation and assumes that `φ` is
integrable. The second starts from the infinite product and assumes only `φ ∈ L²(ℝ)`; it then
gives integrability and, for a mask of sum `2`, the normalization `∫ φ = 1`.

Both use the transpose `g ↦ ½ ∑ₙ hₙ g((· + n) / 2)` of the refinement operator. Its iterates on a
test function `g` are uniformly bounded, by an estimate of the partial products of the symbol, and
at each point they eventually depend only on the values of `g` near `[a, b]`.

## Main results

* `TauCeti.ae_eq_zero_of_notMem_Icc_of_ae_eq_sum_smul`: the support of an integrable refinable
  function, and `TauCeti.ae_eq_zero_of_notMem_Icc_of_eq_sum_smul_waveletAtom`: the same for a
  refinement equation in `L²(ℝ)` in terms of the atoms `φ_{1,n}`.
* `TauCeti.ae_eq_zero_of_notMem_Icc_of_tendsto_prod_fourier`: the support of a function of `L²(ℝ)`
  whose Fourier transform is the infinite product of the symbol.
* `TauCeti.integrable_of_tendsto_prod_fourier`, `TauCeti.integral_eq_one_of_tendsto_prod_fourier`:
  such a function is integrable, with integral `1` if the mask has sum `2`.

## References

* A. Cohen, *Numerical Analysis of Wavelet Methods*, Studies in Mathematics and its Applications
  32, North-Holland, 2003, §2.7.
* I. Daubechies, *Ten Lectures on Wavelets*, CBMS-NSF Regional Conference Series in Applied
  Mathematics 61, SIAM, 1992, §6.2.
* I. Daubechies, J. C. Lagarias, *Two-scale difference equations I. Existence and global regularity
  of solutions*, SIAM J. Math. Anal. 22 (1991), 1388–1410.
-/

public section

open Filter Finset MeasureTheory Set
open scoped ContDiff FourierTransform Real SchwartzMap Topology

namespace TauCeti

variable {s : Finset ℤ} {h : ℤ → ℂ} {a b : ℝ}

/-- The symbol `m(ξ) = ½ ∑ₙ hₙ e^{-2πinξ}` of the mask. -/
private noncomputable def maskSymbol (s : Finset ℤ) (h : ℤ → ℂ) (ξ : ℝ) : ℂ :=
  (∑ n ∈ s, h n * 𝐞 (-(n * ξ))) / 2

private theorem continuous_maskSymbol (s : Finset ℤ) (h : ℤ → ℂ) : Continuous (maskSymbol s h) := by
  unfold maskSymbol
  fun_prop

private theorem maskSymbol_zero (s : Finset ℤ) (h : ℤ → ℂ) :
    maskSymbol s h 0 = (∑ n ∈ s, h n) / 2 := by
  simp [maskSymbol]

private theorem norm_maskSymbol_le (s : Finset ℤ) (h : ℤ → ℂ) (ξ : ℝ) :
    ‖maskSymbol s h ξ‖ ≤ (∑ n ∈ s, ‖h n‖) / 2 := by
  rw [maskSymbol, norm_div, Complex.norm_two]
  gcongr
  exact (norm_sum_le _ _).trans_eq (by simp)

/-- A symbol of modulus at most `1` at `0` is at most `exp(L |ξ|)`, for a Lipschitz constant `L`. -/
private theorem norm_maskSymbol_le_exp (hsum : ‖∑ n ∈ s, h n‖ ≤ 2) (ξ : ℝ) :
    ‖maskSymbol s h ξ‖ ≤ Real.exp ((π * ∑ n ∈ s, ‖h n‖ * |(n : ℝ)|) * |ξ|) := by
  have h₀ : ‖maskSymbol s h 0‖ ≤ 1 := by
    rw [maskSymbol_zero, norm_div, Complex.norm_two]
    linarith
  have h₁ : ‖maskSymbol s h ξ - maskSymbol s h 0‖ ≤ (π * ∑ n ∈ s, ‖h n‖ * |(n : ℝ)|) * |ξ| := by
    rw [maskSymbol, maskSymbol, ← sub_div, ← sum_sub_distrib, norm_div, Complex.norm_two,
      div_le_iff₀ two_pos]
    refine (norm_sum_le _ _).trans ?_
    rw [mul_sum, sum_mul, sum_mul]
    refine sum_le_sum fun n _ ↦ ?_
    rw [← mul_sub, norm_mul]
    refine (mul_le_mul_of_nonneg_left (Real.norm_fourierChar_sub_fourierChar_le _ _)
      (norm_nonneg _)).trans_eq ?_
    rw [mul_zero, neg_zero, sub_zero, abs_neg, abs_mul]
    ring
  calc ‖maskSymbol s h ξ‖ ≤ ‖maskSymbol s h ξ - maskSymbol s h 0‖ + ‖maskSymbol s h 0‖ :=
        norm_le_norm_sub_add _ _
    _ ≤ _ := (add_le_add h₁ h₀).trans (Real.add_one_le_exp _)

/-- The partial products of the dyadic dilates of the symbol are bounded on `[-1, 1]`, uniformly in
the number of factors. -/
private theorem norm_prod_maskSymbol_le_exp (hsum : ‖∑ n ∈ s, h n‖ ≤ 2) (k : ℕ) {ξ : ℝ}
    (hξ : |ξ| ≤ 1) : ‖∏ j ∈ range k, maskSymbol s h (ξ / 2 ^ (j + 1))‖ ≤
      Real.exp (π * ∑ n ∈ s, ‖h n‖ * |(n : ℝ)|) := by
  set L := π * ∑ n ∈ s, ‖h n‖ * |(n : ℝ)| with hL
  have hgeom : ∑ j ∈ range k, (1 / 2 : ℝ) ^ (j + 1) ≤ 1 := by
    have h := (summable_geometric_two' 1).sum_le_tsum (range k) fun _ _ ↦ by positivity
    rw [tsum_geometric_two'] at h
    refine (sum_congr rfl fun j _ ↦ ?_).trans_le h
    rw [pow_succ', one_div_pow, one_div_mul_one_div, div_div]
  rw [norm_prod]
  calc ∏ j ∈ range k, ‖maskSymbol s h (ξ / 2 ^ (j + 1))‖
      ≤ ∏ j ∈ range k, Real.exp (L * (1 / 2) ^ (j + 1)) := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦
          (norm_maskSymbol_le_exp hsum _).trans ?_
        rw [← hL, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (j + 1)), one_div_pow]
        gcongr
    _ = Real.exp (L * ∑ j ∈ range k, (1 / 2) ^ (j + 1)) := by rw [← Real.exp_sum, mul_sum]
    _ ≤ Real.exp L := Real.exp_le_exp.2 (mul_le_of_le_one_right (by positivity) hgeom)

/-- The partial products of the dyadic dilates of the symbol grow at most polynomially, uniformly
in the number of factors. -/
private theorem exists_norm_prod_maskSymbol_le (hsum : ‖∑ n ∈ s, h n‖ ≤ 2) :
    ∃ (D : ℝ) (M : ℕ), ∀ (k : ℕ) (ξ : ℝ),
      ‖∏ j ∈ range k, maskSymbol s h (ξ / 2 ^ (j + 1))‖ ≤ D * (1 + |ξ| ^ M) := by
  obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt ((∑ n ∈ s, ‖h n‖) / 2) (one_lt_two (α := ℝ))
  set L := π * ∑ n ∈ s, ‖h n‖ * |(n : ℝ)|
  have hL : 0 ≤ L := by positivity
  -- Each doubling of the range of frequencies costs one factor, which is at most `2 ^ M`.
  have key (r k : ℕ) (ξ : ℝ) (hξ : |ξ| ≤ 2 ^ r) :
      ‖∏ j ∈ range k, maskSymbol s h (ξ / 2 ^ (j + 1))‖ ≤ Real.exp L * (2 ^ M) ^ r := by
    induction r generalizing k ξ with
    | zero => simpa using norm_prod_maskSymbol_le_exp hsum k (by simpa using hξ)
    | succ r ih =>
      cases k with
      | zero =>
        simpa using one_le_mul_of_one_le_of_one_le (Real.one_le_exp hL)
          (one_le_pow₀ (n := r + 1) (one_le_pow₀ (n := M) (one_le_two (α := ℝ))))
      | succ k =>
        have hhalf : |ξ / 2| ≤ 2 ^ r := by
          rwa [abs_div, abs_two, div_le_iff₀ two_pos, ← pow_succ]
        have hprod : ∏ j ∈ range k, maskSymbol s h (ξ / 2 ^ (j + 1 + 1)) =
            ∏ j ∈ range k, maskSymbol s h (ξ / 2 / 2 ^ (j + 1)) :=
          prod_congr rfl fun j _ ↦ by rw [div_div, ← pow_succ']
        rw [prod_range_succ', hprod, norm_mul, pow_succ _ r, ← mul_assoc]
        gcongr
        · exact ih k (ξ / 2) hhalf
        · exact (norm_maskSymbol_le s h _).trans hM.le
  refine ⟨Real.exp L * 2 ^ M, M, fun k ξ ↦ ?_⟩
  rcases le_total |ξ| 1 with hξ | hξ
  · refine (key 0 k ξ (by simpa using hξ)).trans ?_
    rw [pow_zero, mul_assoc]
    gcongr
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two)
      (le_add_of_nonneg_right (by positivity))
  · obtain ⟨n, hn₁, hn₂⟩ := exists_nat_pow_near hξ one_lt_two
    refine (key (n + 1) k ξ hn₂.le).trans ?_
    rw [mul_assoc, pow_succ, ← pow_mul, mul_comm M n, pow_mul, mul_comm (_ ^ M) (2 ^ M)]
    gcongr
    exact (pow_le_pow_left₀ (by positivity) hn₁ M).trans (le_add_of_nonneg_left zero_le_one)

/-- The transpose of the refinement operator `φ ↦ ∑ₙ hₙ φ(2 · - n)`. -/
private noncomputable def transposeStep (s : Finset ℤ) (h : ℤ → ℂ) (g : ℝ → ℂ) (y : ℝ) : ℂ :=
  (∑ n ∈ s, h n * g ((y + n) / 2)) / 2

/-- The integrands in `transposeStep_iterate_eq_integral` are integrable. -/
private theorem integrable_prod_maskSymbol_mul (s : Finset ℤ) (h : ℤ → ℂ) (g : 𝓢(ℝ, ℂ)) (k : ℕ)
    (y : ℝ) : Integrable fun ξ ↦
      (∏ j ∈ range k, maskSymbol s h (ξ / 2 ^ (j + 1))) * 𝓕⁻ g ξ * 𝐞 (-(y * ξ / 2 ^ k)) := by
  have hc := continuous_maskSymbol s h
  have hP : Continuous fun ξ ↦ ∏ j ∈ range k, maskSymbol s h (ξ / 2 ^ (j + 1)) := by fun_prop
  have he : Continuous fun ξ : ℝ ↦ (𝐞 (-(y * ξ / 2 ^ k)) : ℂ) := by fun_prop
  refine (Integrable.bdd_mul (c := ((∑ n ∈ s, ‖h n‖) / 2) ^ k) (𝓕⁻ g).integrable
    hP.aestronglyMeasurable (.of_forall fun ξ ↦ ?_)).mul_bdd (c := 1)
      he.aestronglyMeasurable (.of_forall fun ξ ↦ by simp)
  rw [norm_prod]
  exact (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun _ _ ↦ norm_maskSymbol_le s h _).trans_eq
    (by rw [prod_const, card_range])

/-- The iterates of the transposed refinement operator on the Fourier side. -/
private theorem transposeStep_iterate_eq_integral (s : Finset ℤ) (h : ℤ → ℂ) (g : 𝓢(ℝ, ℂ)) (k : ℕ)
    (y : ℝ) : (transposeStep s h)^[k] g y =
      ∫ ξ, (∏ j ∈ range k, maskSymbol s h (ξ / 2 ^ (j + 1))) * 𝓕⁻ g ξ * 𝐞 (-(y * ξ / 2 ^ k)) := by
  induction k generalizing y with
  | zero =>
    have hg : 𝓕 (𝓕⁻ g) y = g y := by rw [FourierTransform.fourier_fourierInv_eq]
    rw [Function.iterate_zero, id, ← hg, SchwartzMap.fourier_coe, Real.fourier_eq']
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    simp [Real.fourierChar_apply, mul_comm, mul_left_comm]
  | succ k ih =>
    rw [Function.iterate_succ_apply', transposeStep]
    simp only [ih, ← integral_const_mul]
    rw [← integral_finsetSum _ fun n _ ↦ (integrable_prod_maskSymbol_mul s h g k _).const_mul _,
      ← integral_div]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    have hchar (n : ℤ) : (𝐞 (-((y + n) / 2 * ξ / 2 ^ k)) : ℂ) =
        𝐞 (-(n * (ξ / 2 ^ (k + 1)))) * 𝐞 (-(y * ξ / 2 ^ (k + 1))) := by
      rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul]
      congr 2
      field_simp
      ring
    simp only [hchar, prod_range_succ]
    rw [maskSymbol, ← mul_div_assoc, div_mul_eq_mul_div, div_mul_eq_mul_div, mul_sum, sum_mul,
      sum_mul]
    congr 1
    exact sum_congr rfl fun n _ ↦ by ring

/-- The integrands in `transposeStep_iterate_eq_integral` have a common integrable majorant. -/
private theorem exists_integrable_norm_le (hsum : ‖∑ n ∈ s, h n‖ ≤ 2) (g : 𝓢(ℝ, ℂ)) :
    ∃ B : ℝ → ℝ, Integrable B ∧ ∀ k y ξ,
      ‖(∏ j ∈ range k, maskSymbol s h (ξ / 2 ^ (j + 1))) * 𝓕⁻ g ξ * 𝐞 (-(y * ξ / 2 ^ k))‖ ≤
        B ξ := by
  obtain ⟨D, M, hD⟩ := exists_norm_prod_maskSymbol_le hsum
  refine ⟨fun ξ ↦ D * (‖𝓕⁻ g ξ‖ + ‖ξ‖ ^ M * ‖𝓕⁻ g ξ‖),
    ((𝓕⁻ g).integrable.norm.add ((𝓕⁻ g).integrable_pow_mul volume M)).const_mul D, fun k y ξ ↦ ?_⟩
  beta_reduce
  rw [norm_mul, norm_mul, Circle.norm_coe, mul_one, Real.norm_eq_abs, ← one_add_mul, ← mul_assoc]
  gcongr
  exact hD k ξ

/-- The iterates of the transposed refinement operator on a Schwartz function are uniformly
bounded. -/
private theorem exists_norm_transposeStep_iterate_le (hsum : ‖∑ n ∈ s, h n‖ ≤ 2) (g : 𝓢(ℝ, ℂ)) :
    ∃ C : ℝ, ∀ k y, ‖(transposeStep s h)^[k] g y‖ ≤ C := by
  obtain ⟨B, hB, hle⟩ := exists_integrable_norm_le hsum g
  refine ⟨∫ ξ, B ξ, fun k y ↦ ?_⟩
  rw [transposeStep_iterate_eq_integral]
  exact norm_integral_le_of_norm_le hB (.of_forall fun ξ ↦ hle k y ξ)

/-- If `g` has the value `v` on a neighbourhood of `[a, b]`, then the iterates of the transposed
refinement operator are constant on intervals that grow geometrically. -/
private theorem transposeStep_iterate_eq (hs : ∀ n ∈ s, (n : ℝ) ∈ Icc a b) {g : ℝ → ℂ}
    {ε : ℝ} {v : ℂ} (hg : ∀ x ∈ Icc (a - ε) (b + ε), g x = v) (k : ℕ) {y : ℝ}
    (hy : y ∈ Icc (a - 2 ^ k * ε) (b + 2 ^ k * ε)) :
    (transposeStep s h)^[k] g y = ((∑ n ∈ s, h n) / 2) ^ k * v := by
  induction k generalizing y with
  | zero => simpa using hg y (by simpa using hy)
  | succ k ih =>
    rw [Function.iterate_succ_apply', transposeStep, pow_succ', mul_assoc, div_mul_eq_mul_div,
      sum_mul]
    congr 1
    refine sum_congr rfl fun n hn ↦ ?_
    obtain ⟨h₁, h₂⟩ := hs n hn
    obtain ⟨h₃, h₄⟩ := hy
    rw [pow_succ] at h₃ h₄
    rw [ih ⟨by linarith, by linarith⟩]

/-- The intervals of `transposeStep_iterate_eq` exhaust the line. -/
private theorem eventually_mem_Icc {ε : ℝ} (hε : 0 < ε) (a b y : ℝ) :
    ∀ᶠ k : ℕ in atTop, y ∈ Icc (a - 2 ^ k * ε) (b + 2 ^ k * ε) := by
  have h := (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ))).atTop_mul_const hε
  filter_upwards [h.eventually_ge_atTop (a - y), h.eventually_ge_atTop (y - b)] with k h₁ h₂
  exact ⟨by linarith, by linarith⟩

/-- If the closed support of `g` does not meet `[a, b]`, then the iterates of the transposed
refinement operator are eventually zero at each point. -/
private theorem eventually_transposeStep_iterate_eq_zero (hs : ∀ n ∈ s, (n : ℝ) ∈ Icc a b)
    {g : ℝ → ℂ} (hg : tsupport g ⊆ (Icc a b)ᶜ) (y : ℝ) :
    ∀ᶠ k in atTop, (transposeStep s h)^[k] g y = 0 := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨n, hn⟩
  · filter_upwards [eventually_ge_atTop 1] with k hk
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
    simp [Function.iterate_succ_apply', transposeStep]
  have hab : a ≤ b := (hs n hn).1.trans (hs n hn).2
  obtain ⟨ε, hε, hsub⟩ := isCompact_Icc.exists_cthickening_subset_open
    (isClosed_tsupport g).isOpen_compl (subset_compl_comm.1 hg)
  have hzero (x : ℝ) (hx : x ∈ Icc (a - ε) (b + ε)) : g x = 0 := by
    refine image_eq_zero_of_notMem_tsupport (hsub ?_)
    refine Metric.mem_cthickening_of_dist_le x (projIcc a b hab x) ε _
      (projIcc a b hab x).property ?_
    rw [coe_projIcc, Real.dist_eq, abs_le]
    obtain ⟨h₁, h₂⟩ := hx
    constructor <;> rcases le_total b x with h₃ | h₃ <;> rcases le_total a x with h₄ | h₄ <;>
      simp [h₃, h₄, hab] <;> linarith
  filter_upwards [eventually_mem_Icc hε a b y] with k hk
  rw [transposeStep_iterate_eq hs hzero k hk, mul_zero]

private theorem continuous_transposeStep {g : ℝ → ℂ} (hg : Continuous g) :
    Continuous (transposeStep s h g) := by
  unfold transposeStep
  fun_prop

private theorem continuous_transposeStep_iterate {g : ℝ → ℂ} (hg : Continuous g) (k : ℕ) :
    Continuous ((transposeStep s h)^[k] g) :=
  Function.Iterate.rec Continuous hg (fun _ ↦ continuous_transposeStep) k

/-! ### Integrable refinable functions -/

section Integrable

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {φ : ℝ → E}

/-- The refinement operator and its transpose: if `φ` is refinable, replacing `g` by its image
under the transposed operator does not change the integral of `g φ`. -/
private theorem integral_transposeStep_smul
    (hφ : φ =ᵐ[volume] fun x ↦ ∑ n ∈ s, h n • φ (2 * x - n)) (hint : Integrable φ) {g : ℝ → ℂ}
    (hg : Continuous g) {C : ℝ} (hC : ∀ x, ‖g x‖ ≤ C) :
    ∫ x, transposeStep s h g x • φ x = ∫ x, g x • φ x := by
  have hdil (n : ℤ) : Integrable fun x : ℝ ↦ h n • g x • φ (2 * x - n) :=
    (((hint.comp_sub_right (n : ℝ)).comp_mul_left' two_ne_zero).bdd_smul C
      hg.aestronglyMeasurable (.of_forall hC)).smul (h n)
  have hstep (n : ℤ) : Integrable fun x : ℝ ↦ (h n / 2) • g ((x + n) / 2) • φ x :=
    (hint.bdd_smul C (φ := fun x : ℝ ↦ g ((x + n) / 2))
      (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun x ↦ hC _)).smul (h n / 2)
  have hsub (n : ℤ) : ∫ x, g x • φ (2 * x - n) = (1 / 2 : ℂ) • ∫ y, g ((y + n) / 2) • φ y := by
    have h₁ := Measure.integral_comp_mul_left (fun y ↦ g (y / 2) • φ (y - n)) 2
    have h₂ := integral_sub_right_eq_self (μ := volume) (fun y ↦ g ((y + n) / 2) • φ y) (n : ℝ)
    simp only [sub_add_cancel] at h₂
    simp only [mul_div_cancel_left₀ _ (two_ne_zero (α := ℝ))] at h₁
    rw [h₁, h₂, ← Complex.coe_smul]
    simp
  calc ∫ x, transposeStep s h g x • φ x = ∫ x, ∑ n ∈ s, (h n / 2) • g ((x + n) / 2) • φ x := by
        simp only [transposeStep, sum_div, sum_smul, smul_smul, div_mul_eq_mul_div]
    _ = ∑ n ∈ s, h n • ∫ x, g x • φ (2 * x - n) := by
        rw [integral_finsetSum _ fun n _ ↦ hstep n]
        refine sum_congr rfl fun n _ ↦ ?_
        rw [integral_smul, hsub, smul_smul, mul_one_div]
    _ = ∫ x, ∑ n ∈ s, h n • g x • φ (2 * x - n) := by
        rw [integral_finsetSum _ fun n _ ↦ hdil n]
        simp only [integral_smul]
    _ = ∫ x, g x • φ x := by
        refine integral_congr_ae (hφ.mono fun x hx ↦ ?_)
        simp only [hx, smul_sum, smul_comm (g x)]

/-- The integral of `g φ` does not change under iterates of the transposed refinement operator. -/
private theorem integral_transposeStep_iterate_smul
    (hφ : φ =ᵐ[volume] fun x ↦ ∑ n ∈ s, h n • φ (2 * x - n)) (hint : Integrable φ) {g : ℝ → ℂ}
    (hg : Continuous g) {C : ℝ} (hC : ∀ k x, ‖(transposeStep s h)^[k] g x‖ ≤ C) (k : ℕ) :
    ∫ x, (transposeStep s h)^[k] g x • φ x = ∫ x, g x • φ x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← ih, Function.iterate_succ']
    exact integral_transposeStep_smul hφ hint (continuous_transposeStep_iterate hg k) (hC k)

/-- A locally integrable function vanishes almost everywhere off `[a, b]` if its integrals against
the Schwartz functions with support off `[a, b]` vanish. -/
private theorem ae_eq_zero_of_forall_integral_schwartz_smul_eq_zero [CompleteSpace E]
    (hφ : LocallyIntegrable φ)
    (hzero : ∀ g : 𝓢(ℝ, ℂ), tsupport g ⊆ (Icc a b)ᶜ → ∫ x, g x • φ x = 0) :
    ∀ᵐ x, x ∉ Icc a b → φ x = 0 := by
  refine isClosed_Icc.isOpen_compl.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hφ.locallyIntegrableOn _) fun g hg hgc hgs ↦ ?_
  have h := hzero ((hgc.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hg)) ((tsupport_comp_subset Complex.ofReal_zero g).trans hgs)
  exact (integral_congr_ae (.of_forall fun x ↦ (Complex.coe_smul (g x) (φ x)).symm)).trans h

/-- **Support of a refinable function.** Let `φ` be integrable with `φ = ∑_{n ∈ s} hₙ φ(2 · - n)`
almost everywhere, for a mask indexed by integers in `[a, b]` with `|∑ₙ hₙ| ≤ 2`. Then `φ` vanishes
almost everywhere outside `[a, b]`.

The bound on the sum cannot be dropped: if `φ` is the cubic B-spline, the Hilbert transform of `φ'`
is integrable and refinable for twice the mask of `φ`, but does not have compact support. Neither
can integrability: the Hilbert transform of `φ` itself is square integrable and refinable for the
mask of `φ`. -/
theorem ae_eq_zero_of_notMem_Icc_of_ae_eq_sum_smul (hs : ∀ n ∈ s, (n : ℝ) ∈ Icc a b)
    (hsum : ‖∑ n ∈ s, h n‖ ≤ 2) (hφ : φ =ᵐ[volume] fun x ↦ ∑ n ∈ s, h n • φ (2 * x - n))
    (hint : Integrable φ) : ∀ᵐ x, x ∉ Icc a b → φ x = 0 := by
  -- Pass to the completion of `E`, in which the integrals below are defined.
  wlog hE : CompleteSpace E generalizing E
  · let ι := UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (E := E)
    refine (this (φ := fun x ↦ ι (φ x)) (hφ.mono fun x hx ↦ ?_)
      (ι.toContinuousLinearMap.integrable_comp hint) inferInstance).mono fun x hx hxab ↦ ?_
    · simp only [hx, map_sum, map_smul]
    · exact (map_eq_zero_iff ι ι.injective).1 (hx hxab)
  refine ae_eq_zero_of_forall_integral_schwartz_smul_eq_zero hint.locallyIntegrable fun G hGs ↦ ?_
  obtain ⟨C, hC⟩ := exists_norm_transposeStep_iterate_le hsum G
  have hlim : Tendsto (fun k ↦ ∫ x, (transposeStep s h)^[k] G x • φ x) atTop
      (𝓝 (∫ _ : ℝ, (0 : E))) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ C * ‖φ x‖) (fun k ↦ ?_)
      (hint.norm.const_mul C) (fun k ↦ .of_forall fun x ↦ ?_) (.of_forall fun x ↦ ?_)
    · exact (continuous_transposeStep_iterate G.continuous k).aestronglyMeasurable.smul
        hint.aestronglyMeasurable
    · rw [norm_smul]
      gcongr
      exact hC k x
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_transposeStep_iterate_eq_zero hs hGs x] with k hk
      rw [hk, zero_smul]
  simp only [integral_transposeStep_iterate_smul hφ hint G.continuous hC, integral_zero] at hlim
  exact tendsto_nhds_unique tendsto_const_nhds hlim

end Integrable

/-- **Support of a refinable function of `L²(ℝ)`.** If `φ` is integrable and satisfies the
refinement equation `φ = ∑_{n ∈ s} (hₙ / √2) φ_{1,n}` for a mask indexed by integers in `[a, b]`
with `|∑ₙ hₙ| ≤ 2`, then `φ` vanishes almost everywhere outside `[a, b]`. Integrability follows from
`∫ φ ≠ 0`, by `MeasureTheory.Integrable.of_integral_ne_zero`. -/
theorem ae_eq_zero_of_notMem_Icc_of_eq_sum_smul_waveletAtom {h : ℤ → ℝ} {φ : L2R}
    (hs : ∀ n ∈ s, (n : ℝ) ∈ Icc a b) (hsum : |∑ n ∈ s, h n| ≤ 2)
    (hφ : φ = ∑ n ∈ s, (h n / √2) • waveletAtom 1 n φ) (hint : Integrable φ) :
    ∀ᵐ x, x ∉ Icc a b → φ x = 0 := by
  have hatom : ∀ᵐ x : ℝ, ∀ n ∈ s,
      ((h n / √2) • waveletAtom 1 n φ : L2R) x = h n * φ (2 * x - n) := by
    refine (ae_ball_iff s.countable_toSet).2 fun n _ ↦ ?_
    filter_upwards [Lp.coeFn_smul (h n / √2) (waveletAtom 1 n φ), coeFn_waveletAtom 1 n φ]
      with x h₁ h₂
    rw [h₁, Pi.smul_apply, h₂, smul_eq_mul, Int.cast_one, zpow_one, ← Real.sqrt_eq_rpow,
      ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
  have href : (fun x ↦ (φ x : ℂ)) =ᵐ[volume]
      fun x ↦ ∑ n ∈ s, (h n : ℂ) • ((φ (2 * x - n) : ℝ) : ℂ) := by
    filter_upwards [Lp.ext_iff.1 hφ, Lp.coeFn_finsetSum s fun n ↦ (h n / √2) • waveletAtom 1 n φ,
      hatom] with x h₁ h₂ h₃
    rw [h₁, h₂, Finset.sum_apply, sum_congr rfl h₃]
    push_cast
    rfl
  refine (ae_eq_zero_of_notMem_Icc_of_ae_eq_sum_smul hs ?_ href hint.ofReal).mono
    fun x hx hxab ↦ Complex.ofReal_eq_zero.1 (hx hxab)
  rwa [← Complex.ofReal_sum, Complex.norm_real]

/-! ### Square-integrable functions whose transform is the infinite product of the symbol -/

variable {φ : Lp ℂ 2 (volume : Measure ℝ)}

/-- If the products converge to the transform of `φ`, the iterates converge to the pairing. -/
private theorem tendsto_transposeStep_iterate (hsum : ‖∑ n ∈ s, h n‖ ≤ 2)
    (hφ : ∀ᵐ ξ, Tendsto (fun k ↦ ∏ j ∈ range k, maskSymbol s h (ξ / 2 ^ (j + 1))) atTop
      (𝓝 ((𝓕 φ : Lp ℂ 2 (volume : Measure ℝ)) ξ))) (g : 𝓢(ℝ, ℂ)) :
    Tendsto (fun k ↦ (transposeStep s h)^[k] g 0) atTop (𝓝 (∫ x, g x * φ x)) := by
  have hpar : ∫ x, g x * φ x = ∫ ξ, (𝓕 φ : Lp ℂ 2 (volume : Measure ℝ)) ξ * 𝓕⁻ g ξ := by
    have h := congrArg (fun T ↦ T (𝓕⁻ g)) (Lp.fourier_toTemperedDistribution_eq φ)
    simpa [mul_comm] using h
  obtain ⟨B, hB, hle⟩ := exists_integrable_norm_le hsum g
  simp only [transposeStep_iterate_eq_integral, hpar]
  refine tendsto_integral_of_dominated_convergence B (fun k ↦
    (integrable_prod_maskSymbol_mul s h g k 0).aestronglyMeasurable) hB
    (fun k ↦ .of_forall fun ξ ↦ hle k 0 ξ) (hφ.mono fun ξ hξ ↦ ?_)
  simpa using hξ.mul_const (𝓕⁻ g ξ)

/-- The products can only converge to a nonzero limit if the factors tend to `1`. -/
private theorem sum_eq_two_of_tendsto {ξ : ℝ} {z : ℂ} (hz : z ≠ 0)
    (hlim : Tendsto (fun k ↦ ∏ j ∈ range k, maskSymbol s h (ξ / 2 ^ (j + 1))) atTop (𝓝 z)) :
    ∑ n ∈ s, h n = 2 := by
  have h₁ := (hlim.comp (tendsto_add_atTop_nat 1)).div hlim hz
  rw [div_self hz] at h₁
  have h₂ : Tendsto (fun k : ℕ ↦ maskSymbol s h (ξ / 2 ^ (k + 1))) atTop (𝓝 (maskSymbol s h 0)) :=
    ((continuous_maskSymbol s h).tendsto 0).comp (tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (tendsto_add_atTop_nat 1)))
  have h₃ : maskSymbol s h 0 = 1 := by
    refine tendsto_nhds_unique (h₂.congr' ?_) h₁
    filter_upwards [hlim.eventually_ne hz] with k hk
    simp [prod_range_succ, mul_div_cancel_left₀ _ hk]
  rwa [maskSymbol_zero, div_eq_one_iff_eq two_ne_zero] at h₃

/-- **Support of the function defined by a mask.** Suppose that the Fourier transform of
`φ ∈ L²(ℝ)` is almost everywhere the infinite product `∏_{j ≥ 1} m(ξ / 2ʲ)` of the symbol
`m(ξ) = ½ ∑_{n ∈ s} hₙ e^{-2πinξ}`, as the limit of its partial products. If the mask is indexed by
integers in `[a, b]`, then `φ` vanishes almost everywhere outside `[a, b]`. -/
theorem ae_eq_zero_of_notMem_Icc_of_tendsto_prod_fourier (hs : ∀ n ∈ s, (n : ℝ) ∈ Icc a b)
    (hφ : ∀ᵐ ξ, Tendsto (fun k ↦ ∏ j ∈ range k, (∑ n ∈ s, h n * 𝐞 (-(n * (ξ / 2 ^ (j + 1))))) / 2)
      atTop (𝓝 ((𝓕 φ : Lp ℂ 2 (volume : Measure ℝ)) ξ))) : ∀ᵐ x, x ∉ Icc a b → φ x = 0 := by
  by_cases h₀ : (𝓕 φ : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume] 0
  · have hzero : φ = 0 := by
      rw [← norm_eq_zero, ← Lp.norm_fourier_eq, (Lp.eq_zero_iff_ae_eq_zero).2 h₀, norm_zero]
    filter_upwards [(Lp.eq_zero_iff_ae_eq_zero).1 hzero] with x hx _ using hx
  obtain ⟨ξ, hne, hξ⟩ := ((not_eventually.1 h₀).and_eventually hφ).exists
  have hsum := sum_eq_two_of_tendsto hne hξ
  exact ae_eq_zero_of_forall_integral_schwartz_smul_eq_zero
    ((Lp.memLp φ).locallyIntegrable one_le_two) fun G hG ↦
      tendsto_nhds_unique (tendsto_transposeStep_iterate (by simp [hsum]) hφ G)
        (tendsto_const_nhds.congr' ((eventually_transposeStep_iterate_eq_zero hs hG 0).mono
          fun _ ↦ Eq.symm))

/-- A function of `L²(ℝ)` whose Fourier transform is almost everywhere the infinite product of the
symbol of a finite mask is integrable. -/
theorem integrable_of_tendsto_prod_fourier
    (hφ : ∀ᵐ ξ, Tendsto (fun k ↦ ∏ j ∈ range k, (∑ n ∈ s, h n * 𝐞 (-(n * (ξ / 2 ^ (j + 1))))) / 2)
      atTop (𝓝 ((𝓕 φ : Lp ℂ 2 (volume : Measure ℝ)) ξ))) : Integrable φ := by
  obtain ⟨a, ha⟩ := (s.finite_toSet.image ((↑) : ℤ → ℝ)).bddBelow
  obtain ⟨b, hb⟩ := (s.finite_toSet.image ((↑) : ℤ → ℝ)).bddAbove
  have hsupp := ae_eq_zero_of_notMem_Icc_of_tendsto_prod_fourier (a := a) (b := b)
    (fun n hn ↦ ⟨ha (mem_image_of_mem _ hn), hb (mem_image_of_mem _ hn)⟩) hφ
  exact (Lp.memLp φ).integrable_of_ae_notMem_eq_zero one_le_two measure_Icc_lt_top.ne hsupp

/-- A function of `L²(ℝ)` whose Fourier transform is almost everywhere the infinite product of the
symbol of a finite mask of sum `2` has integral `1`. -/
theorem integral_eq_one_of_tendsto_prod_fourier (hsum : ∑ n ∈ s, h n = 2)
    (hφ : ∀ᵐ ξ, Tendsto (fun k ↦ ∏ j ∈ range k, (∑ n ∈ s, h n * 𝐞 (-(n * (ξ / 2 ^ (j + 1))))) / 2)
      atTop (𝓝 ((𝓕 φ : Lp ℂ 2 (volume : Measure ℝ)) ξ))) : ∫ x, φ x = 1 := by
  obtain ⟨R, hR, hsR⟩ : ∃ R : ℝ, 0 < R ∧ ∀ n ∈ s, (n : ℝ) ∈ Icc (-R) R := by
    refine ⟨1 + ∑ n ∈ s, |(n : ℝ)|, by positivity, fun n hn ↦ abs_le.1 ?_⟩
    exact (single_le_sum (f := fun n : ℤ ↦ |(n : ℝ)|) (fun _ _ ↦ abs_nonneg _) hn).trans
      (le_add_of_nonneg_left zero_le_one)
  have hsupp := ae_eq_zero_of_notMem_Icc_of_tendsto_prod_fourier hsR hφ
  let β : ContDiffBump (0 : ℝ) := ⟨R + 1, R + 2, by positivity, by linarith⟩
  let G : 𝓢(ℝ, ℂ) := (β.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp β.contDiff)
  have hG (x : ℝ) (hx : x ∈ Icc (-R - 1) (R + 1)) : G x = 1 := by
    have : β x = 1 := β.one_of_mem_closedBall (by
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [hx.1], hx.2⟩)
    exact congrArg Complex.ofReal this
  have hGφ : ∫ x, G x * φ x = ∫ x, φ x := by
    refine integral_congr_ae (hsupp.mono fun x hx ↦ ?_)
    by_cases h : x ∈ Icc (-R) R
    · simp only [hG x ⟨by linarith [h.1], by linarith [h.2]⟩, one_mul]
    · simp only [hx h, mul_zero]
  rw [← hGφ]
  refine tendsto_nhds_unique (tendsto_transposeStep_iterate (by simp [hsum]) hφ G)
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_mem_Icc one_pos (-R) R 0] with k hk
  rw [transposeStep_iterate_eq hsR hG k hk, hsum, div_self two_ne_zero, one_pow, one_mul]

end TauCeti
