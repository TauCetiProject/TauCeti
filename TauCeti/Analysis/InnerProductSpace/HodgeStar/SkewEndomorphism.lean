/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Inner
public import TauCeti.Analysis.InnerProductSpace.HodgeStar.AlternatingForm
import TauCeti.Analysis.InnerProductSpace.AlternatingForm.SkewEndomorphism
import TauCeti.Analysis.InnerProductSpace.HodgeStar.ComplexStructure

/-!
# The skew endomorphism of a self-dual or anti-self-dual two-form

Let `W` be a four-dimensional oriented real inner product space. A two-form `ψ` on `W` is
represented by the skew endomorphism `K` with `ψ(u, w) = ⟪K u, w⟫`
(`TauCeti.Analysis.InnerProductSpace.AlternatingForm.SkewEndomorphism`). If `ψ` is self-dual or
anti-self-dual, then `K` is a multiple of an isometry, `|K u|² = (|ψ|² / 2) |u|²`. This is what
makes the constant in the following estimate smaller than the one given by the Cauchy–Schwarz
inequality for two-forms. Let `A` be a linear map from `W` to a real inner product space `V`, and
`J` a contraction of `V`. If the two-form `φ` is `φ(a, b) = ⟪J (A a), A b⟫`, then

`|⟨φ, ψ⟩| ≤ |A|²_HS |ψ| / (2 √2)`.

In the application `A = ∇χ` is the covariant derivative of a spinor `χ`, a section of a bundle of
Clifford modules with a parallel skew-adjoint complex structure `J`. The form `φ` is then the
quadratic part of the derivative of the current `⟪J χ, ∇χ⟫`, and the constant `1 / (2 √2)` is the
one which makes the energy density `|∇χ|²` cancel in Taubes's comparison of `|F⁻|` with
`(r / (4 √2)) (1 - |χ|²)` for the large-parameter Seiberg–Witten equations.

## Main results

* `ContinuousAlternatingMap.inner_apply_apply_of_formHodgeStar_eq_or_eq_neg`: the endomorphism of
  a self-dual or anti-self-dual two-form in dimension four is a multiple of an isometry.
* `ContinuousAlternatingMap.abs_apply_vecCons_le_of_formHodgeStar_eq_or_eq_neg`: the comass of
  such a form is at most `|ψ| / √2`.
* `ContinuousAlternatingMap.abs_alternatingFormInner_le_hilbertSchmidtInner_mul_sqrt`: the estimate
  above for a self-dual or anti-self-dual `ψ` in dimension four.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 2.
-/

public section

open Module TauCeti exteriorPower
open scoped RealInnerProductSpace

namespace ContinuousAlternatingMap

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {φ ψ : W [⋀^Fin 2]→L[ℝ] ℝ} {K : W →L[ℝ] W}

/-- In dimension four the metric dual `K` of a self-dual or anti-self-dual two-form `ψ` is a
multiple of an isometry, `⟪K u, K v⟫ = (|ψ|² / 2) ⟪u, v⟫`. -/
theorem inner_apply_apply_of_formHodgeStar_eq_or_eq_neg [Fact (finrank ℝ W = 4)]
    (o : Orientation ℝ W (Fin 4)) (hkl : 2 + 2 = finrank ℝ W)
    (hψ : o.formHodgeStar hkl ψ = ψ ∨ o.formHodgeStar hkl ψ = -ψ)
    (hK : ∀ u w, ψ ![u, w] = ⟪K u, w⟫) (u v : W) :
    ⟪K u, K v⟫ = alternatingFormInner W 2 ψ ψ / 2 * ⟪u, v⟫ := by
  have hF : o.hodgeStar hkl ((alternatingFormEquiv W 2).symm ψ) =
        (alternatingFormEquiv W 2).symm ψ ∨
      o.hodgeStar hkl ((alternatingFormEquiv W 2).symm ψ) =
        -(alternatingFormEquiv W 2).symm ψ := by
    rw [← o.alternatingFormEquiv_symm_formHodgeStar hkl]
    exact hψ.imp (fun h ↦ by rw [h]) fun h ↦ by rw [h, map_neg]
  have hKu (u : W) : K u = twoVectorContraction ((alternatingFormEquiv W 2).symm ψ) u :=
    ext_inner_right ℝ fun w ↦ by
      rw [← hK, inner_twoVectorContraction_apply, inner_alternatingFormEquiv_symm_ιMulti]
  rw [hKu, hKu, inner_twoVectorContraction_apply_twoVectorContraction_apply o hkl hF,
    alternatingFormInner_apply, real_inner_self_eq_norm_sq]

/-- **The comass of a self-dual or anti-self-dual two-form.** In dimension four a two-form `ψ` with
`⋆ψ = ±ψ` satisfies `|ψ(u, w)| ≤ (|ψ| / √2) |u| |w|`. For a general two-form the factor `1 / √2`
has to be replaced by `1`. -/
theorem abs_apply_vecCons_le_of_formHodgeStar_eq_or_eq_neg [Fact (finrank ℝ W = 4)]
    (o : Orientation ℝ W (Fin 4)) (hkl : 2 + 2 = finrank ℝ W)
    (hψ : o.formHodgeStar hkl ψ = ψ ∨ o.formHodgeStar hkl ψ = -ψ) (u w : W) :
    |ψ ![u, w]| ≤ √(alternatingFormInner W 2 ψ ψ) / √2 * ‖u‖ * ‖w‖ := by
  let K : W →L[ℝ] W := LinearMap.toContinuousLinearMap
    (twoVectorContraction ((alternatingFormEquiv W 2).symm ψ))
  have hK (u w : W) : ψ ![u, w] = ⟪K u, w⟫ := by
    rw [LinearMap.coe_toContinuousLinearMap', inner_twoVectorContraction_apply,
      inner_alternatingFormEquiv_symm_ιMulti]
  have hKu : ‖K u‖ = √(alternatingFormInner W 2 ψ ψ) / √2 * ‖u‖ := by
    rw [← Real.sqrt_div' _ zero_le_two, ← Real.sqrt_sq (norm_nonneg u),
      ← Real.sqrt_mul' _ (sq_nonneg _), ← real_inner_self_eq_norm_sq u,
      ← inner_apply_apply_of_formHodgeStar_eq_or_eq_neg o hkl hψ hK, real_inner_self_eq_norm_sq,
      Real.sqrt_sq (norm_nonneg _)]
  rw [hK, ← hKu]
  exact abs_real_inner_le_norm _ _

section Quadratic

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **The quadratic form of a linear map against a self-dual or anti-self-dual form.** Let `W` be
an oriented four-dimensional space, `A` a linear map from `W` to a real inner product space, and
`J` a contraction of the target. If `φ(a, b) = ⟪J (A a), A b⟫` and `⋆ψ = ±ψ`, then
`|⟨φ, ψ⟩| ≤ |A|²_HS |ψ| / (2 √2)`. -/
theorem abs_alternatingFormInner_le_hilbertSchmidtInner_mul_sqrt [Fact (finrank ℝ W = 4)]
    (o : Orientation ℝ W (Fin 4)) (hkl : 2 + 2 = finrank ℝ W)
    (hψ : o.formHodgeStar hkl ψ = ψ ∨ o.formHodgeStar hkl ψ = -ψ)
    {A : W →L[ℝ] V} {J : V → V} (hJ : ∀ v, ‖J v‖ ≤ ‖v‖)
    (hφ : ∀ a b, φ ![a, b] = ⟪J (A a), A b⟫) :
    |alternatingFormInner W 2 φ ψ| ≤
      A.hilbertSchmidtInner A * √(alternatingFormInner W 2 ψ ψ) / (2 * √2) := by
  let b := stdOrthonormalBasis ℝ W
  let K : W →L[ℝ] W := LinearMap.toContinuousLinearMap
    (twoVectorContraction ((alternatingFormEquiv W 2).symm ψ))
  have hK (u w : W) : ψ ![u, w] = ⟪K u, w⟫ := by
    rw [LinearMap.coe_toContinuousLinearMap', inner_twoVectorContraction_apply,
      inner_alternatingFormEquiv_symm_ιMulti]
  set e := A.hilbertSchmidtInner A
  have he : 0 ≤ e := A.hilbertSchmidtInner_self_nonneg
  -- Contracting the second index turns the pairing into `∑ᵢ ⟪J A eᵢ, A K eᵢ⟫`.
  have hsum : 2 * alternatingFormInner W 2 φ ψ = ∑ i, ⟪J (A (b i)), A (K (b i))⟫ := by
    rw [← b.sum_sum_apply_mul_apply_eq_two_mul_alternatingFormInner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hexp : A (K (b i)) = ∑ j, ⟪b j, K (b i)⟫ • A (b j) := by
      conv_lhs => rw [← b.sum_repr' (K (b i)), _root_.map_sum]
      simp only [map_smul]
    rw [hexp, inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hφ, hK, real_inner_smul_right, real_inner_comm (K (b i)), mul_comm]
  have hA : ∑ i, ‖A (b i)‖ ^ 2 = e := by
    simp only [e, ContinuousLinearMap.hilbertSchmidtInner_eq_sum _ _ b, real_inner_self_eq_norm_sq]
  have hAK : ∑ i, ‖A (K (b i))‖ ^ 2 = alternatingFormInner W 2 ψ ψ / 2 * e := by
    rw [← ContinuousLinearMap.hilbertSchmidtInner_comp_comp_of_inner_apply_apply
        (inner_apply_apply_of_formHodgeStar_eq_or_eq_neg o hkl hψ hK) A A,
      ContinuousLinearMap.hilbertSchmidtInner_eq_sum _ _ b]
    simp only [real_inner_self_eq_norm_sq, ContinuousLinearMap.comp_apply]
  have hbound : |2 * alternatingFormInner W 2 φ ψ| ≤
      √e * √(alternatingFormInner W 2 ψ ψ / 2 * e) := by
    rw [hsum, ← hAK, ← hA]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun i _ ↦ ?_).trans (Real.sum_mul_le_sqrt_mul_sqrt _ _ _))
    exact (abs_real_inner_le_norm _ _).trans (by gcongr; exact hJ _)
  rw [abs_mul, abs_two, mul_comm _ e, Real.sqrt_mul he, ← mul_assoc, Real.mul_self_sqrt he,
    Real.sqrt_div' _ zero_le_two] at hbound
  rw [show e * √(alternatingFormInner W 2 ψ ψ) / (2 * √2) =
    e * (√(alternatingFormInner W 2 ψ ψ) / √2) / 2 by ring, le_div_iff₀ two_pos]
  linarith

end Quadratic

end ContinuousAlternatingMap
