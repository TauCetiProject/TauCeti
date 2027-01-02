/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.OrthogonalPolynomials.UnitCircle.Recursion
import TauCeti.Analysis.Complex.Circle.LaurentDensity

/-!
# The CMV basis

For a measure `μ` on the unit circle with monic orthogonal polynomials `Φₙ = monicOP μ n`, reversed
polynomials `Φₙ*` and `Pₙ = ∏_{j<n} (1 - |αⱼ|²)`, put `φₙ = Φₙ / √Pₙ` and `φₙ* = Φₙ* / √Pₙ`. The CMV
basis is the sequence of functions on the circle
`χ₂ₘ = z⁻ᵐ φ₂ₘ*`, `χ₂ₘ₊₁ = z⁻ᵐ φ₂ₘ₊₁`.
If `μ` is nontrivial, then `χ₀, ..., χₙ` span the same space of functions as the first `n + 1`
terms of `1, z, z⁻¹, z², z⁻², ...`. If moreover `μ` is a probability measure, then the `χₖ` are
orthonormal in `L²(μ)`; since the Laurent polynomials are dense there, they form an orthonormal
basis. This holds for every nontrivial probability measure, while the polynomials `φₙ` need not be
complete.

If finitely many points carry a nonzero finite measure `μ`, then `Pₙ = 0` for large `n`, and
`χₙ = 0` by the convention `x / 0 = 0`.

## Main definitions

* `TauCeti.cmvBasis μ k`: the function `χₖ` on the circle.
* `TauCeti.cmvHilbertBasis hμ`: the CMV basis as a Hilbert basis of `L²(μ)`, for a nontrivial
  probability measure `μ`.

## Main statements

* `TauCeti.cmvBasis_two_mul` and `TauCeti.cmvBasis_two_mul_add_one`: the formulas for `χ₂ₘ` and
  `χ₂ₘ₊₁`; `TauCeti.cmvBasis_zero`: `χ₀ = 1`; `TauCeti.continuous_cmvBasis`: the `χₖ` are
  continuous.
* `TauCeti.integral_conj_cmvBasis_mul_cmvBasis`: for a nontrivial measure,
  `∫ conj χᵢ χₖ dμ` is the total mass of `μ` for `i = k` and `0` otherwise.
* `TauCeti.span_cmvBasis_image_Iic`: for a nontrivial measure, `χ₀, ..., χₙ` span the Laurent
  polynomials with exponents from `-⌊n / 2⌋` to `⌈n / 2⌉`. For `n = 2m` these are the exponents from
  `-m` to `m`.
* `TauCeti.span_range_cmvBasis`: the `χₖ` span the Laurent polynomials.
* `TauCeti.cmvHilbertBasis_apply` and `TauCeti.coeFn_cmvHilbertBasis`: the `k`-th vector of
  `cmvHilbertBasis hμ` is the class of `χₖ`, and is almost everywhere equal to `χₖ`.
* `TauCeti.cmvHilbertBasis_repr`: the coefficients of `f ∈ L²(μ)` in the CMV basis are
  `∫ conj χₖ f dμ`.

## References

* B. Simon, *OPUC on one foot*, Bull. Amer. Math. Soc. 42 (2005), §5 of the preprint
  arXiv:math/0502485v1, Proposition 5.1.
* L. Golinskii, *Orthogonal polynomials on the unit circle*, Chapter 9 of M. E. H. Ismail (ed.),
  with assistance by W. Van Assche, *Encyclopedia of Special Functions: The Askey-Bateman Project*,
  Vol. 1, Cambridge University Press, 2020, pp. 199-241; pp. 221-222.
-/

public section

noncomputable section

open MeasureTheory Polynomial ComplexConjugate

namespace TauCeti

/-- The CMV basis of a measure `μ` on the unit circle: `χ₂ₘ = z⁻ᵐ φ₂ₘ*` and `χ₂ₘ₊₁ = z⁻ᵐ φ₂ₘ₊₁`,
where `φₙ` and `φₙ*` are `monicOP μ n` and its reversed polynomial, divided by
`√(verblunskyProd μ n)`. -/
def cmvBasis (μ : Measure Circle) (k : ℕ) (z : Circle) : ℂ :=
  (z : ℂ) ^ (-((k / 2 : ℕ) : ℤ)) *
    (if Even k then reversedPoly k (monicOP μ k) else monicOP μ k).eval (z : ℂ) /
      (Real.sqrt (verblunskyProd μ k) : ℂ)

variable {μ : Measure Circle}

theorem cmvBasis_def (μ : Measure Circle) (k : ℕ) (z : Circle) :
    cmvBasis μ k z = (z : ℂ) ^ (-((k / 2 : ℕ) : ℤ)) *
      (if Even k then reversedPoly k (monicOP μ k) else monicOP μ k).eval (z : ℂ) /
        (Real.sqrt (verblunskyProd μ k) : ℂ) := (rfl)

/-- `χ₂ₘ = z⁻ᵐ φ₂ₘ*`. -/
theorem cmvBasis_two_mul (μ : Measure Circle) (m : ℕ) (z : Circle) :
    cmvBasis μ (2 * m) z = (z : ℂ) ^ (-(m : ℤ)) *
      (reversedPoly (2 * m) (monicOP μ (2 * m))).eval (z : ℂ) /
        (Real.sqrt (verblunskyProd μ (2 * m)) : ℂ) := by
  rw [cmvBasis_def, ite_eq_left (even_two_mul m), Nat.mul_div_cancel_left m two_pos]

/-- `χ₂ₘ₊₁ = z⁻ᵐ φ₂ₘ₊₁`. -/
theorem cmvBasis_two_mul_add_one (μ : Measure Circle) (m : ℕ) (z : Circle) :
    cmvBasis μ (2 * m + 1) z = (z : ℂ) ^ (-(m : ℤ)) *
      (monicOP μ (2 * m + 1)).eval (z : ℂ) / (Real.sqrt (verblunskyProd μ (2 * m + 1)) : ℂ) := by
  rw [cmvBasis_def, ite_eq_right (Nat.not_even_two_mul_add_one m),
    (by omega : (2 * m + 1) / 2 = m)]

/-- The CMV basis starts with the constant function `1`. -/
@[simp]
theorem cmvBasis_zero (μ : Measure Circle) : cmvBasis μ 0 = 1 := by
  ext z
  simp [cmvBasis_def]

@[fun_prop]
theorem continuous_cmvBasis (μ : Measure Circle) (k : ℕ) : Continuous (cmvBasis μ k) := by
  simp only [funext (cmvBasis_def μ k)]
  fun_prop (disch := simp)

/-- The polynomial `√P z^⌊k/2⌋ χₖ` in the definition of the CMV basis. -/
private def cmvPoly (μ : Measure Circle) (k : ℕ) : ℂ[X] :=
  if Even k then reversedPoly k (monicOP μ k) else monicOP μ k

private theorem cmvPoly_of_even {k : ℕ} (hk : Even k) :
    cmvPoly μ k = reversedPoly k (monicOP μ k) := ite_eq_left hk

private theorem cmvPoly_of_not_even {k : ℕ} (hk : ¬Even k) : cmvPoly μ k = monicOP μ k :=
  ite_eq_right hk

private theorem cmvBasis_eq_cmvPoly (μ : Measure Circle) (k : ℕ) (z : Circle) :
    cmvBasis μ k z = (z : ℂ) ^ (-((k / 2 : ℕ) : ℤ)) * (cmvPoly μ k).eval (z : ℂ) /
      (Real.sqrt (verblunskyProd μ k) : ℂ) := cmvBasis_def μ k z

private theorem natDegree_cmvPoly_le (μ : Measure Circle) (k : ℕ) :
    (cmvPoly μ k).natDegree ≤ k := by
  by_cases hk : Even k
  · exact cmvPoly_of_even (μ := μ) hk ▸ natDegree_reversedPoly_le (natDegree_monicOP μ k).le
  · exact cmvPoly_of_not_even (μ := μ) hk ▸ (natDegree_monicOP μ k).le

/-! ## Orthogonality -/

/-- For `i ≤ k`, the inner product of `χᵢ` and `χₖ` is an inner product of polynomials. -/
private theorem integral_conj_cmvBasis_mul_eq (μ : Measure Circle) {i k : ℕ} (hik : i ≤ k) :
    ∫ z, conj (cmvBasis μ i z) * cmvBasis μ k z ∂μ =
      polyInner μ (X ^ (k / 2 - i / 2) * cmvPoly μ i) (cmvPoly μ k) /
        (Real.sqrt (verblunskyProd μ i) * Real.sqrt (verblunskyProd μ k)) := by
  rw [polyInner_def, ← integral_div]
  congr 1 with z
  have hz : conj ((z : ℂ) ^ (-((i / 2 : ℕ) : ℤ))) * (z : ℂ) ^ (-((k / 2 : ℕ) : ℤ)) =
      conj ((z : ℂ) ^ (k / 2 - i / 2)) := by
    -- Both sides are the power of `z` with exponent `i / 2 - k / 2`.
    have hexp : -((k / 2 - i / 2 : ℕ) : ℤ) = (i / 2 : ℕ) + -((k / 2 : ℕ) : ℤ) := by omega
    simp [← Circle.coe_inv_eq_conj, ← zpow_natCast, hexp, zpow_add₀]
  simp only [cmvBasis_eq_cmvPoly, map_div₀, map_mul, Complex.conj_ofReal, eval_mul, eval_pow,
    eval_X]
  rw [← hz]
  ring

/-- For `i < k`, the polynomials of `χᵢ` and `χₖ` are orthogonal after the shift to the common power
of `z`. -/
private theorem polyInner_cmvPoly_eq_zero {i k : ℕ} (hik : i < k) :
    polyInner μ (X ^ (k / 2 - i / 2) * cmvPoly μ i) (cmvPoly μ k) = 0 := by
  by_cases hfin : IsFiniteMeasure μ
  · have hdeg : (X ^ (k / 2 - i / 2) * cmvPoly μ i).natDegree ≤ k / 2 - i / 2 + i :=
      natDegree_mul_le.trans (add_le_add (natDegree_X_pow_le _) (natDegree_cmvPoly_le μ i))
    by_cases hk : Even k
    · -- The first polynomial has degree at most `k` and vanishes at `0`.
      obtain ⟨m, rfl⟩ := even_iff_two_dvd.1 hk
      rw [cmvPoly_of_even hk, polyInner_reversedPoly_monicOP_of_natDegree_le (by omega),
        coeff_X_pow_mul', ite_eq_right (by omega), map_zero, zero_mul]
    · -- The first polynomial has degree less than `k`.
      have hk' : k % 2 = 1 := Nat.not_even_iff.1 hk
      rw [cmvPoly_of_not_even hk, polyInner_monicOP_of_natDegree_le (by omega),
        coeff_eq_zero_of_natDegree_lt (by omega), map_zero, zero_mul]
  · -- All polynomials are monomials.
    have hmono (n : ℕ) : ∃ j, cmvPoly μ n = X ^ j := by
      by_cases hn : Even n
      · exact ⟨0, by rw [cmvPoly_of_even hn, monicOP_eq_X_pow_of_not_isFiniteMeasure hfin,
          reversedPoly_X_pow le_rfl, Nat.sub_self]⟩
      · exact ⟨n, by rw [cmvPoly_of_not_even hn, monicOP_eq_X_pow_of_not_isFiniteMeasure hfin]⟩
    obtain ⟨a, ha⟩ := hmono i
    obtain ⟨b, hb⟩ := hmono k
    rw [ha, hb, ← pow_add, polyInner_X_pow_X_pow_eq_zero_of_not_isFiniteMeasure hfin]

private theorem polyInner_cmvPoly_self (μ : Measure Circle) (k : ℕ) :
    polyInner μ (cmvPoly μ k) (cmvPoly μ k) = polyInner μ (monicOP μ k) (monicOP μ k) := by
  by_cases hk : Even k
  · rw [cmvPoly_of_even hk, polyInner_reversedPoly_reversedPoly μ (natDegree_monicOP μ k).le
      (natDegree_monicOP μ k).le]
  · rw [cmvPoly_of_not_even hk]

/-- **Orthogonality of the CMV basis.** For a nontrivial measure `μ` on the unit circle, the
functions `χₖ` are pairwise orthogonal, and the integral of `|χₖ|²` is the total mass of `μ`, read
as a real number. For a probability measure they are orthonormal. For a measure of infinite mass
all these integrals are `0`. -/
theorem integral_conj_cmvBasis_mul_cmvBasis (hμ : IsNontrivial μ) (i k : ℕ) :
    ∫ z, conj (cmvBasis μ i z) * cmvBasis μ k z ∂μ =
      if i = k then (μ.real Set.univ : ℂ) else 0 := by
  rcases lt_trichotomy i k with hik | rfl | hki
  · rw [integral_conj_cmvBasis_mul_eq μ hik.le, polyInner_cmvPoly_eq_zero hik, zero_div,
      ite_eq_right hik.ne]
  · have hP := verblunskyProd_pos hμ i
    have hP' : (verblunskyProd μ i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hP.ne'
    have hinner : polyInner μ (X ^ (i / 2 - i / 2) * cmvPoly μ i) (cmvPoly μ i) =
        μ.real Set.univ * verblunskyProd μ i := by
      simp [polyInner_cmvPoly_self, polyInner_monicOP_self hμ]
    rw [integral_conj_cmvBasis_mul_eq μ le_rfl, hinner, ← Complex.ofReal_mul √_,
      Real.mul_self_sqrt hP.le]
    simp [hP']
  · have hconj : ∫ z, conj (cmvBasis μ i z) * cmvBasis μ k z ∂μ =
        conj (∫ z, conj (cmvBasis μ k z) * cmvBasis μ i z ∂μ) := by
      rw [← integral_conj]
      simp only [map_mul, Complex.conj_conj, mul_comm]
    rw [hconj, integral_conj_cmvBasis_mul_eq μ hki.le, polyInner_cmvPoly_eq_zero hki, zero_div,
      map_zero, ite_eq_right hki.ne']

/-! ## The span -/

private theorem ofReal_sqrt_verblunskyProd_ne_zero (hμ : IsNontrivial μ) (k : ℕ) :
    (Real.sqrt (verblunskyProd μ k) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (verblunskyProd_pos hμ k)).ne'

/-- The expansion of `√Pₖ χₖ` in powers of `z`. -/
private theorem sqrt_smul_cmvBasis (hμ : IsNontrivial μ) (k : ℕ) :
    (Real.sqrt (verblunskyProd μ k) : ℂ) • cmvBasis μ k =
      ∑ i ∈ Finset.range (k + 1),
        (cmvPoly μ k).coeff i • fun z : Circle ↦ (z : ℂ) ^ ((i : ℤ) - (k / 2 : ℕ)) := by
  ext z
  rw [Pi.smul_apply, smul_eq_mul, cmvBasis_eq_cmvPoly,
    mul_div_cancel₀ _ (ofReal_sqrt_verblunskyProd_ne_zero hμ k),
    eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_cmvPoly_le μ k)), Finset.mul_sum,
    Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Pi.smul_apply, smul_eq_mul, sub_eq_neg_add, zpow_add₀ z.coe_ne_zero, zpow_natCast]
  ring

/-- The coefficient of the power of `z` that occurs in `χₖ` but not in `χ₀, ..., χₖ₋₁` is `1`, up to
the factor `√Pₖ`. -/
private theorem coeff_cmvPoly (μ : Measure Circle) (k : ℕ) :
    (cmvPoly μ k).coeff (if Even k then 0 else k) = 1 := by
  by_cases hk : Even k
  · rw [ite_eq_left hk, cmvPoly_of_even hk, coeff_zero_reversedPoly_monicOP]
  · rw [ite_eq_right hk, cmvPoly_of_not_even hk, coeff_monicOP_self]

/-- The powers `zʲ` with `-⌊n / 2⌋ ≤ j ≤ ⌈n / 2⌉` lie in the span of `χ₀, ..., χₙ`. -/
private theorem zpow_mem_span_cmvBasis_image_Iic (hμ : IsNontrivial μ) {n : ℕ} {j : ℤ}
    (hj : -((n / 2 : ℕ) : ℤ) ≤ j ∧ j ≤ ((n + 1) / 2 : ℕ)) :
    (fun z : Circle ↦ (z : ℂ) ^ j) ∈ Submodule.span ℂ (cmvBasis μ '' Set.Iic n) := by
  induction n generalizing j with
  | zero =>
    obtain rfl : j = 0 := by omega
    exact Submodule.subset_span ⟨0, Set.self_mem_Iic, by ext z; simp⟩
  | succ n ih =>
    have hmono : Submodule.span ℂ (cmvBasis μ '' Set.Iic n) ≤
        Submodule.span ℂ (cmvBasis μ '' Set.Iic (n + 1)) :=
      Submodule.span_mono (Set.image_mono (Set.Iic_subset_Iic.2 n.le_succ))
    by_cases hjn : -((n / 2 : ℕ) : ℤ) ≤ j ∧ j ≤ ((n + 1) / 2 : ℕ)
    · exact hmono (ih hjn)
    -- Otherwise `zʲ` is the new power in `χₙ₊₁`, and the others are covered by induction.
    obtain ⟨i₀, hi₀⟩ : ∃ i₀, i₀ = if Even (n + 1) then 0 else n + 1 := ⟨_, rfl⟩
    have hcoeff := coeff_cmvPoly μ (n + 1)
    rw [← hi₀] at hcoeff
    have hcase : i₀ ≤ n + 1 ∧ (i₀ : ℤ) - ((n + 1) / 2 : ℕ) = j ∧
        (i₀ = 0 ∧ 2 * ((n + 1) / 2) = n + 1 ∨ i₀ = n + 1 ∧ (n + 1) / 2 = n / 2) := by
      by_cases hn : Even (n + 1)
      · rw [ite_eq_left hn] at hi₀
        rw [Nat.even_iff] at hn
        omega
      · rw [ite_eq_right hn] at hi₀
        rw [Nat.not_even_iff] at hn
        omega
    have hexp := sqrt_smul_cmvBasis hμ (n + 1)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range_succ_iff.2 hcase.1), hcoeff, one_smul,
      hcase.2.1, ← sub_eq_iff_eq_add] at hexp
    rw [← hexp]
    refine Submodule.sub_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, Set.self_mem_Iic, rfl⟩))
      (Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ (hmono (ih ?_)))
    rw [Finset.mem_erase, Finset.mem_range_succ_iff] at hi
    omega

/-- **The span of the CMV basis.** For a nontrivial measure `μ` on the unit circle, `χ₀, ..., χₙ`
span the same space of functions as the powers `zʲ` with `-⌊n / 2⌋ ≤ j ≤ ⌈n / 2⌉`; for `n = 2m`
these are the powers `z⁻ᵐ, ..., zᵐ`. -/
theorem span_cmvBasis_image_Iic (hμ : IsNontrivial μ) (n : ℕ) :
    Submodule.span ℂ (cmvBasis μ '' Set.Iic n) =
      Submodule.span ℂ ((fun (j : ℤ) (z : Circle) ↦ (z : ℂ) ^ j) ''
        Set.Icc (-((n / 2 : ℕ) : ℤ)) ((n + 1) / 2 : ℕ)) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨k, hk, rfl⟩
    rw [Set.mem_Iic] at hk
    refine (Submodule.smul_mem_iff _ (ofReal_sqrt_verblunskyProd_ne_zero hμ k)).1 ?_
    rw [sqrt_smul_cmvBasis hμ]
    refine Submodule.sum_mem _ fun i hi ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ?_, rfl⟩)
    rw [Finset.mem_range] at hi
    rw [Set.mem_Icc]
    omega
  · rintro _ ⟨j, hj, rfl⟩
    exact zpow_mem_span_cmvBasis_image_Iic hμ hj

/-- For a nontrivial measure on the unit circle, the CMV basis spans the space of Laurent
polynomials, as functions on the circle. -/
theorem span_range_cmvBasis (hμ : IsNontrivial μ) :
    Submodule.span ℂ (Set.range (cmvBasis μ)) =
      Submodule.span ℂ (Set.range fun (j : ℤ) (z : Circle) ↦ (z : ℂ) ^ j) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨k, rfl⟩
    exact Submodule.span_mono (Set.image_subset_range _ _)
      ((span_cmvBasis_image_Iic hμ k).le (Submodule.subset_span ⟨k, Set.self_mem_Iic, rfl⟩))
  · rintro _ ⟨j, rfl⟩
    refine Submodule.span_mono (Set.image_subset_range _ _)
      ((span_cmvBasis_image_Iic hμ (2 * j.natAbs)).ge (Submodule.subset_span ⟨j, ?_, rfl⟩))
    rw [Set.mem_Icc]
    omega

/-! ## The Hilbert basis -/

/-- The function `z ↦ zʲ` is a combination of the `χₖ` in `C(Circle, ℂ)`. -/
private theorem circleCoordinateUnit_zpow_mem_span_cmvBasis (hμ : IsNontrivial μ) (j : ℤ) :
    (↑(circleCoordinateUnit ^ j) : C(Circle, ℂ)) ∈ Submodule.span ℂ
      (Set.range fun k ↦ (⟨cmvBasis μ k, continuous_cmvBasis μ k⟩ : C(Circle, ℂ))) := by
  -- Compare the underlying functions, for which this is `span_range_cmvBasis`.
  have hinj : Function.Injective (FunLike.coeLinearMap ℂ C(Circle, ℂ)) := by
    rw [FunLike.coe_coeLinearMap]
    exact DFunLike.coe_injective
  rw [← Submodule.comap_map_eq_of_injective hinj (Submodule.span ℂ _), Submodule.mem_comap,
    Submodule.map_span, ← Set.range_comp]
  have hj : ⇑(↑(circleCoordinateUnit ^ j) : C(Circle, ℂ)) = fun z : Circle ↦ (z : ℂ) ^ j :=
    funext (circleCoordinateUnit_zpow_apply j)
  simp only [Function.comp_def, FunLike.coeLinearMap_apply, ContinuousMap.coe_mk, hj]
  rw [span_range_cmvBasis hμ]
  exact Submodule.subset_span (Set.mem_range_self j)

section HilbertBasis

variable [IsProbabilityMeasure μ]

/-- The classes of the functions `χₖ` are orthonormal in `L²(μ)`. -/
private theorem orthonormal_toLp_cmvBasis (hμ : IsNontrivial μ) :
    Orthonormal ℂ fun k ↦ ContinuousMap.toLp 2 μ ℂ ⟨cmvBasis μ k, continuous_cmvBasis μ k⟩ := by
  rw [orthonormal_iff_ite]
  intro i k
  simp_rw [ContinuousMap.inner_toLp, ContinuousMap.coe_mk, mul_comm (cmvBasis μ k _)]
  rw [integral_conj_cmvBasis_mul_cmvBasis hμ, probReal_univ, Complex.ofReal_one]

/-- **The CMV basis is an orthonormal basis of `L²(μ)`**, for a nontrivial probability measure `μ`
on the unit circle. -/
def cmvHilbertBasis (hμ : IsNontrivial μ) : HilbertBasis ℕ ℂ (Lp ℂ 2 μ) :=
  HilbertBasis.mk (orthonormal_toLp_cmvBasis hμ)
    (topologicalClosure_span_toLp_eq_top_of_forall_zpow_mem
      (circleCoordinateUnit_zpow_mem_span_cmvBasis hμ) (by simp) μ).ge

/-- The `k`-th vector of `cmvHilbertBasis hμ` is the class of the continuous function `χₖ`. -/
@[simp]
theorem cmvHilbertBasis_apply (hμ : IsNontrivial μ) (k : ℕ) :
    cmvHilbertBasis hμ k =
      ContinuousMap.toLp 2 μ ℂ ⟨cmvBasis μ k, continuous_cmvBasis μ k⟩ := by
  rw [cmvHilbertBasis, HilbertBasis.coe_mk]

/-- The `k`-th vector of `cmvHilbertBasis hμ` is almost everywhere equal to `χₖ`. -/
theorem coeFn_cmvHilbertBasis (hμ : IsNontrivial μ) (k : ℕ) :
    cmvHilbertBasis hμ k =ᵐ[μ] cmvBasis μ k := by
  rw [cmvHilbertBasis_apply]
  exact ContinuousMap.coeFn_toLp μ _

/-- The `k`-th coefficient of `f ∈ L²(μ)` in the CMV basis is `∫ conj χₖ f dμ`. -/
theorem cmvHilbertBasis_repr (hμ : IsNontrivial μ) (f : Lp ℂ 2 μ) (k : ℕ) :
    (cmvHilbertBasis hμ).repr f k = ∫ z, conj (cmvBasis μ k z) * f z ∂μ := by
  rw [HilbertBasis.repr_apply_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_cmvHilbertBasis hμ k] with z hz
  rw [hz, RCLike.inner_apply, mul_comm]

end HilbertBasis

end TauCeti
