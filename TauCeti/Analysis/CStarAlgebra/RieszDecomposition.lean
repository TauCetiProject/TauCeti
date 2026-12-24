/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Star.Unitization
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.Unitization
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The Riesz decomposition in C⋆-algebras

Let `x` and `y₁, …, yₙ` be elements of a (possibly nonunital) C⋆-algebra with
`x x⋆ ≤ ∑ₖ yₖ yₖ⋆`. Then `x⋆ x = ∑ₖ tₖ tₖ⋆` for some `tₖ` with `tₖ⋆ tₖ ≤ yₖ⋆ yₖ`
(`TauCeti.exists_star_mul_self_eq_sum_of_mul_star_self_le_sum`). This is the Riesz decomposition
property of the positive cone. Since a right unit of `yₖ` is then a right unit of `tₖ`
(`StarOrderedRing.mul_eq_self_of_star_mul_self_le`), the decomposition moves right units of the
`yₖ` to the `tₖ`.

## The argument

Put `c = ∑ₖ yₖ yₖ⋆` and, for `ε > 0`, `κ_ε = (max c ε)^{-1/2}`, computed in the continuous
functional calculus of `c`. The elements `tₖ(ε) = x⋆ κ_ε yₖ` satisfy

* `∑ₖ tₖ(ε) tₖ(ε)⋆ = x⋆ (κ_ε c κ_ε) x`, which is within `ε` of `x⋆ x` since `x x⋆ ≤ c`;
* `tₖ(ε)⋆ tₖ(ε) ≤ yₖ⋆ (κ_ε c κ_ε) yₖ ≤ yₖ⋆ yₖ`, since `x x⋆ ≤ c` and `κ_ε c κ_ε ≤ 1`;
* `‖tₖ(ε) - tₖ(δ)‖ ≤ √ε + √δ`, since `t κ_ε(t)` is within `√ε` of `√t`.

All three come from one estimate: if `x x⋆ ≤ c` and `y y⋆ ≤ c`, then `‖x⋆ f(c) y‖` is at most the
supremum of `|t f(t)|` on the spectrum of `c`. So the `tₖ(ε)` converge as `ε → 0`, and their limits
`tₖ` have the two properties. The nonunital case reduces to the unital one in the unitization,
where `tₖ⋆ tₖ ≤ yₖ⋆ yₖ` forces the scalar part of `tₖ` to vanish.

## References

* G. K. Pedersen, *C⋆-Algebras and their Automorphism Groups*, Proposition 1.4.10.
-/

public section

open Filter Topology

namespace TauCeti

section Unital

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- The weight `t ↦ (max t ε)^{-1/2}` of the approximants in the Riesz decomposition. -/
private noncomputable def rieszWeight (ε t : ℝ) : ℝ := (√(max t ε))⁻¹

private theorem continuous_rieszWeight {ε : ℝ} (hε : 0 < ε) : Continuous (rieszWeight ε) :=
  (continuous_id.max continuous_const).sqrt.inv₀ fun _ ↦
    (Real.sqrt_pos.mpr (lt_max_of_lt_right hε)).ne'

/-- `t κ_ε(t)` is within `√ε` of `√t`. -/
private theorem abs_mul_rieszWeight_sub_sqrt_le {ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t) :
    |t * rieszWeight ε t - √t| ≤ √ε := by
  rcases le_total ε t with h | h
  · rw [rieszWeight, max_eq_left h, ← div_eq_mul_inv, Real.div_sqrt, sub_self, abs_zero]
    exact Real.sqrt_nonneg ε
  · rw [rieszWeight, max_eq_right h, ← div_eq_mul_inv]
    have hsε : √t ≤ √ε := Real.sqrt_le_sqrt h
    have hε' : 0 < √ε := Real.sqrt_pos.mpr hε
    have hdiv : t / √ε ≤ √t := by
      rw [div_le_iff₀ hε']
      calc t = √t * √t := (Real.mul_self_sqrt ht).symm
        _ ≤ √t * √ε := mul_le_mul_of_nonneg_left hsε (Real.sqrt_nonneg t)
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hdiv)]
    linarith [div_nonneg ht hε'.le]

/-- `κ_ε(t) t κ_ε(t) = t / max t ε` is at most `1`, and `t (1 - κ_ε(t) t κ_ε(t))` is at most `ε`
in absolute value. -/
private theorem rieszWeight_mul_self_mul {ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t) :
    rieszWeight ε t * t * rieszWeight ε t ≤ 1 ∧
      |t * (1 - rieszWeight ε t * t * rieszWeight ε t)| ≤ ε := by
  have hm : 0 < max t ε := lt_max_of_lt_right hε
  have hκ : rieszWeight ε t * t * rieszWeight ε t = t / max t ε := by
    rw [rieszWeight, mul_comm _ t, mul_assoc, ← mul_inv, Real.mul_self_sqrt hm.le, div_eq_mul_inv]
  rw [hκ]
  refine ⟨(div_le_one hm).mpr (le_max_left t ε), ?_⟩
  rcases le_total ε t with h | h
  · rw [max_eq_left h, div_self (hε.trans_le h).ne', sub_self, mul_zero, abs_zero]
    exact hε.le
  · rw [max_eq_right h, abs_of_nonneg (mul_nonneg ht (sub_nonneg.mpr ((div_le_one hε).mpr h)))]
    nlinarith [div_nonneg ht hε.le]

/-- **Compression estimate.** If `x x⋆ ≤ c` and `y y⋆ ≤ c`, then `‖x⋆ f(c) y‖` is at most the
supremum of `|t f(t)|` on the spectrum of `c`. -/
private theorem norm_star_mul_cfc_mul_le {c x y : A} (hc : 0 ≤ c) (hx : x * star x ≤ c)
    (hy : y * star y ≤ c) {f : ℝ → ℝ} (hf : ContinuousOn f (spectrum ℝ c)) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ t ∈ spectrum ℝ c, |t * f t| ≤ M) : ‖star x * cfc f c * y‖ ≤ M := by
  have hsqrt : ContinuousOn (fun t : ℝ ↦ √t * f t) (spectrum ℝ c) :=
    Real.continuous_sqrt.continuousOn.mul hf
  set F := cfc f c
  set P := cfc (fun t : ℝ ↦ √t * f t) c
  have hF : IsSelfAdjoint F := cfc_predicate f c
  have hP : IsSelfAdjoint P := cfc_predicate _ c
  -- `P = c^{1/2} F`, so `P P = F c F`.
  have hFcF : cfc (fun t : ℝ ↦ f t * t * f t) c = F * c * F := by
    rw [cfc_mul (fun t : ℝ ↦ f t * t) f c (hf.mul continuousOn_id) hf,
      cfc_mul f (fun t : ℝ ↦ t) c hf continuousOn_id, cfc_id' ℝ c]
  have hPP : P * P = F * c * F := by
    rw [← cfc_mul _ _ c hsqrt hsqrt, ← hFcF]
    refine cfc_congr fun t ht ↦ ?_
    have := Real.mul_self_sqrt (spectrum_nonneg_of_nonneg hc ht)
    linear_combination f t * f t * this
  have hPcP : P * c * P = cfc (fun t : ℝ ↦ √t * f t * t * (√t * f t)) c := by
    rw [cfc_mul (fun t : ℝ ↦ √t * f t * t) _ c (hsqrt.mul continuousOn_id) hsqrt,
      cfc_mul _ (fun t : ℝ ↦ t) c hsqrt continuousOn_id, cfc_id' ℝ c]
  have hFP : star (F * y) * c * (F * y) = star (P * y) * (P * y) := by
    simp only [star_mul, hF.star_eq, hP.star_eq]
    rw [show star y * P * (P * y) = star y * (P * P) * y by noncomm_ring, hPP]
    noncomm_ring
  have hsq : ‖star x * F * y‖ ^ 2 ≤ M ^ 2 := calc
    ‖star x * F * y‖ ^ 2 = ‖star (F * y) * (x * star x) * (F * y)‖ := by
      rw [sq, ← CStarRing.norm_star_mul_self]
      simp only [star_mul, star_star, hF.star_eq, mul_assoc]
    _ ≤ ‖star (F * y) * c * (F * y)‖ :=
      CStarAlgebra.norm_le_norm_of_le_of_nonneg (star_left_conjugate_le_conjugate hx _)
        (star_left_conjugate_nonneg (mul_star_self_nonneg x) _)
    _ = ‖P * (y * star y) * P‖ := by
      rw [hFP, CStarRing.norm_star_mul_self, ← CStarRing.norm_self_mul_star]
      congr 1
      simp only [star_mul, hP.star_eq]
      noncomm_ring
    _ ≤ ‖P * c * P‖ :=
      CStarAlgebra.norm_le_norm_of_le_of_nonneg (hP.conjugate_le_conjugate hy)
        (hP.conjugate_nonneg (mul_star_self_nonneg y))
    _ ≤ M ^ 2 := by
      rw [hPcP]
      refine norm_cfc_le (sq_nonneg M) fun t ht ↦ ?_
      have ht0 := spectrum_nonneg_of_nonneg hc ht
      have := Real.mul_self_sqrt ht0
      rw [Real.norm_eq_abs, show √t * f t * t * (√t * f t) = (t * f t) ^ 2 by
        linear_combination t * f t * f t * this, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (h t ht) 2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hM two_ne_zero).mp hsq

variable {ι : Type*} {s : Finset ι} {x : A} {y : ι → A}

/-- The approximants `x⋆ κ_ε yₖ` of `x⋆ x` and the `yₖ⋆ yₖ`. -/
private theorem rieszApprox_spec (h : x * star x ≤ ∑ k ∈ s, y k * star (y k)) {ε : ℝ}
    (hε : 0 < ε) :
    ‖star x * x - ∑ k ∈ s, star x * cfc (rieszWeight ε) (∑ k ∈ s, y k * star (y k)) * y k *
        star (star x * cfc (rieszWeight ε) (∑ k ∈ s, y k * star (y k)) * y k)‖ ≤ ε ∧
      ∀ k ∈ s, star (star x * cfc (rieszWeight ε) (∑ k ∈ s, y k * star (y k)) * y k) *
        (star x * cfc (rieszWeight ε) (∑ k ∈ s, y k * star (y k)) * y k) ≤ star (y k) * y k := by
  set c := ∑ k ∈ s, y k * star (y k)
  have hc : 0 ≤ c := Finset.sum_nonneg fun k _ ↦ mul_star_self_nonneg (y k)
  have hcont := (continuous_rieszWeight hε).continuousOn (s := spectrum ℝ c)
  set K := cfc (rieszWeight ε) c
  have hK : IsSelfAdjoint K := cfc_predicate _ c
  have hm : ContinuousOn (fun t ↦ rieszWeight ε t * t * rieszWeight ε t) (spectrum ℝ c) :=
    (hcont.mul continuousOn_id).mul hcont
  have hKcK : K * c * K = cfc (fun t ↦ rieszWeight ε t * t * rieszWeight ε t) c := by
    rw [cfc_mul (fun t ↦ rieszWeight ε t * t) (rieszWeight ε) c (hcont.mul continuousOn_id) hcont,
      cfc_mul (rieszWeight ε) (fun t : ℝ ↦ t) c hcont continuousOn_id, cfc_id' ℝ c]
  refine ⟨?_, fun k _ ↦ ?_⟩
  · -- `∑ₖ tₖ tₖ⋆ = x⋆ (K c K) x`, and `x⋆ (1 - K c K) x` has norm at most `ε`.
    have hsum : ∑ k ∈ s, star x * K * y k * star (star x * K * y k) = star x * (K * c * K) * x := by
      simp only [c, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [star_mul, star_star, hK.star_eq, mul_assoc]
    have h1 : star x * x - star x * (K * c * K) * x =
        star x * cfc (fun t ↦ 1 - rieszWeight ε t * t * rieszWeight ε t) c * x := by
      rw [cfc_sub (fun _ ↦ 1) _ c continuousOn_const hm, cfc_const_one ℝ c, hKcK]
      noncomm_ring
    rw [hsum, h1]
    exact norm_star_mul_cfc_mul_le hc h h (continuousOn_const.sub hm) hε.le fun t ht ↦
      (rieszWeight_mul_self_mul hε (spectrum_nonneg_of_nonneg hc ht)).2
  · -- `tₖ⋆ tₖ ≤ yₖ⋆ (K c K) yₖ ≤ yₖ⋆ yₖ`.
    calc star (star x * K * y k) * (star x * K * y k)
        = star (K * y k) * (x * star x) * (K * y k) := by
          simp only [star_mul, star_star, hK.star_eq, mul_assoc]
      _ ≤ star (K * y k) * c * (K * y k) := star_left_conjugate_le_conjugate h _
      _ = star (y k) * (K * c * K) * y k := by
          simp only [star_mul, hK.star_eq, mul_assoc]
      _ ≤ star (y k) * 1 * y k := by
          refine star_left_conjugate_le_conjugate ?_ (y k)
          rw [hKcK]
          exact cfc_le_one _ c fun t ht ↦
            (rieszWeight_mul_self_mul hε (spectrum_nonneg_of_nonneg hc ht)).1
      _ = star (y k) * y k := by rw [mul_one]

/-- The approximants `x⋆ κ_ε yₖ` form a Cauchy family as `ε → 0`. -/
private theorem norm_rieszApprox_sub_le (h : x * star x ≤ ∑ k ∈ s, y k * star (y k)) {k : ι}
    (hk : k ∈ s) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ‖star x * cfc (rieszWeight ε) (∑ k ∈ s, y k * star (y k)) * y k -
      star x * cfc (rieszWeight δ) (∑ k ∈ s, y k * star (y k)) * y k‖ ≤ √ε + √δ := by
  set c := ∑ k ∈ s, y k * star (y k)
  have hc : 0 ≤ c := Finset.sum_nonneg fun k _ ↦ mul_star_self_nonneg (y k)
  have hyc : y k * star (y k) ≤ c :=
    Finset.single_le_sum (f := fun k ↦ y k * star (y k)) (fun j _ ↦ mul_star_self_nonneg (y j)) hk
  have hcε := (continuous_rieszWeight hε).continuousOn (s := spectrum ℝ c)
  have hcδ := (continuous_rieszWeight hδ).continuousOn (s := spectrum ℝ c)
  rw [← sub_mul, ← mul_sub, ← cfc_sub _ _ c hcε hcδ]
  refine norm_star_mul_cfc_mul_le hc h hyc (hcε.sub hcδ) (by positivity) fun t ht ↦ ?_
  have ht0 := spectrum_nonneg_of_nonneg hc ht
  calc |t * (rieszWeight ε t - rieszWeight δ t)|
      = |(t * rieszWeight ε t - √t) - (t * rieszWeight δ t - √t)| := by ring_nf
    _ ≤ |t * rieszWeight ε t - √t| + |t * rieszWeight δ t - √t| := abs_sub _ _
    _ ≤ √ε + √δ := add_le_add (abs_mul_rieszWeight_sub_sqrt_le hε ht0)
        (abs_mul_rieszWeight_sub_sqrt_le hδ ht0)

/-- **Riesz decomposition**, unital case. -/
private theorem exists_star_mul_self_eq_sum_of_mul_star_self_le_sum_unital
    (h : x * star x ≤ ∑ k ∈ s, y k * star (y k)) :
    ∃ t : ι → A, star x * x = ∑ k ∈ s, t k * star (t k) ∧
      ∀ k ∈ s, star (t k) * t k ≤ star (y k) * y k := by
  set c := ∑ k ∈ s, y k * star (y k)
  set ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := Nat.one_div_pos_of_nat
  have hε0 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  set T : ℕ → ι → A := fun n k ↦ star x * cfc (rieszWeight (ε n)) c * y k
  -- The approximants converge.
  have hT (k : ι) (hk : k ∈ s) : CauchySeq fun n ↦ T n k := by
    refine cauchySeq_of_le_tendsto_0 (fun N ↦ 2 * √(ε N)) (fun n m N hn hm ↦ ?_) ?_
    · have hmono {n : ℕ} (hn : N ≤ n) : √(ε n) ≤ √(ε N) := Real.sqrt_le_sqrt <|
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
      rw [dist_eq_norm]
      linarith [norm_rieszApprox_sub_le h hk (hε n) (hε m), hmono hn, hmono hm]
    · simpa using (hε0.sqrt).const_mul 2
  set t : ι → A := fun k ↦ limUnder atTop fun n ↦ T n k
  have ht (k : ι) (hk : k ∈ s) : Tendsto (fun n ↦ T n k) atTop (𝓝 (t k)) :=
    (hT k hk).tendsto_limUnder
  refine ⟨t, tendsto_nhds_unique ?_ (tendsto_finsetSum s fun k hk ↦ (ht k hk).mul (ht k hk).star),
    fun k hk ↦ le_of_tendsto' ((ht k hk).star.mul (ht k hk)) fun n ↦
      (rieszApprox_spec h (hε n)).2 k hk⟩
  refine tendsto_iff_norm_sub_tendsto_zero.mpr <|
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hε0
  rw [norm_sub_rev]
  exact (rieszApprox_spec h (hε n)).1

end Unital

section NonUnital

open scoped ComplexOrder

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- An element of the unitization `t` with `t⋆ t ≤ a` for some `a` of `A` lies in `A`. -/
private theorem fst_eq_zero_of_star_mul_self_le {t : Unitization ℂ A} {a : A}
    (h : star t * t ≤ (a : Unitization ℂ A)) : t.fst = 0 := by
  have hnn : 0 ≤ (a : Unitization ℂ A) - star t * t := sub_nonneg.mpr h
  have := (Unitization.of_mem_starOrder (StarOrderedRing.nonneg_iff.mp hnn)).1
  simp only [Unitization.toProd_sub, Prod.fst_sub, Unitization.fst_inr, Unitization.fst_mul,
    Unitization.fst_star, RCLike.star_def, zero_sub, Left.nonneg_neg_iff] at this
  exact star_mul_self_eq_zero.mp (le_antisymm this (star_mul_self_nonneg _))

/-- **Riesz decomposition.** If `x x⋆ ≤ ∑ₖ yₖ yₖ⋆` in a C⋆-algebra, then `x⋆ x = ∑ₖ tₖ tₖ⋆` for
some `tₖ` with `tₖ⋆ tₖ ≤ yₖ⋆ yₖ`. -/
theorem exists_star_mul_self_eq_sum_of_mul_star_self_le_sum {ι : Type*} (s : Finset ι) {x : A}
    {y : ι → A} (h : x * star x ≤ ∑ k ∈ s, y k * star (y k)) :
    ∃ t : ι → A, star x * x = ∑ k ∈ s, t k * star (t k) ∧
      ∀ k ∈ s, star (t k) * t k ≤ star (y k) * y k := by
  have inr_finsetSum (f : ι → A) :
      ((∑ k ∈ s, f k : A) : Unitization ℂ A) = ∑ k ∈ s, (f k : Unitization ℂ A) :=
    map_sum (Unitization.inrNonUnitalAlgHom ℂ A) f s
  have h' : (x : Unitization ℂ A) * star (x : Unitization ℂ A) ≤
      ∑ k ∈ s, (y k : Unitization ℂ A) * star (y k : Unitization ℂ A) := by
    simpa [inr_finsetSum] using (Unitization.inr_le_inr_iff ℂ).mpr h
  obtain ⟨t, hteq, htle⟩ := exists_star_mul_self_eq_sum_of_mul_star_self_le_sum_unital h'
  -- Each `t k` lies in `A`, since `(t k)⋆ (t k) ≤ (y k)⋆ (y k)`.
  have hA (k : ι) (hk : k ∈ s) : ((t k).snd : Unitization ℂ A) = t k := by
    refine Unitization.ext ?_ rfl
    rw [Unitization.fst_inr, fst_eq_zero_of_star_mul_self_le (a := star (y k) * y k)
      (by simpa using htle k hk)]
  refine ⟨fun k ↦ (t k).snd, Unitization.inr_injective (R := ℂ) ?_, fun k hk ↦ ?_⟩
  · rw [inr_finsetSum, Unitization.inr_mul, Unitization.inr_star, hteq]
    exact Finset.sum_congr rfl fun k hk ↦ by simp only [Unitization.inr_mul, Unitization.inr_star,
      hA k hk]
  · refine (Unitization.inr_le_inr_iff ℂ).mp ?_
    simpa [hA k hk] using htle k hk

end NonUnital

end TauCeti
