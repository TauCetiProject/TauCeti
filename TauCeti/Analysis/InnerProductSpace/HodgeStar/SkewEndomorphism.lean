/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Inner
public import TauCeti.Analysis.InnerProductSpace.HodgeStar.AlternatingForm
import TauCeti.Analysis.InnerProductSpace.Comass
import TauCeti.Analysis.InnerProductSpace.ExteriorPower.Trace
import TauCeti.Analysis.InnerProductSpace.HodgeStar.ComplexStructure
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Sum
import TauCeti.Topology.Algebra.Module.Alternating.Basic

/-!
# Norms of two-forms through their skew endomorphisms

Let `W` be a finite-dimensional real inner product space. A two-form `φ` on `W` is represented by
the skew endomorphism `K` with `φ(u, w) = ⟪K u, w⟫`. Summing over all ordered pairs of basis
vectors counts every increasing pair twice, so the inner product of two-forms is half the
Hilbert–Schmidt pairing of the endomorphisms,
`⟪K, L⟫_HS = 2 ⟨φ, ψ⟩`.

In dimension four the endomorphism `K` of a self-dual or anti-self-dual form `ψ` is a multiple of
an isometry, `|K u|² = (|ψ|² / 2) |u|²`. This is what makes the constant in the following estimate
smaller than the one given by the Cauchy–Schwarz inequality for two-forms. Let `A` be a linear map
from `W` to a real inner product space `V`, and `J` a contraction of `V`. If the two-form `φ` is
`φ(a, b) = ⟪J (A a), A b⟫`, then

`|⟨φ, ψ⟩| ≤ |A|²_HS |ψ| / (2 √2)`.

For `A = ∇σ` the covariant derivative of a section of a Hermitian line bundle and `J` the
multiplication by `i`, the form `φ` is the quadratic part of the derivative of the current
`⟪∇σ, i σ⟫`, and the constant `1 / (2 √2)` is the one which makes the energy density `|∇σ|²`
cancel in Taubes's comparison of `|F⁻|` with `(r / (4 √2)) (1 - |σ|²)` for the large-parameter
Seiberg–Witten equations.

## Main results

* `ContinuousAlternatingMap.hilbertSchmidtInner_eq_two_mul_alternatingFormInner`: the
  Hilbert–Schmidt pairing of the endomorphisms of two two-forms is twice their inner product.
* `ContinuousAlternatingMap.sqrt_alternatingFormInner_self_le_of_forall_abs_apply_le`: a bound
  `|φ(u, w)| ≤ B |u| |w|` gives `|φ| ≤ √(n choose 2) B` in dimension `n`.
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
  {φ ψ : W [⋀^Fin 2]→L[ℝ] ℝ} {K L : W →L[ℝ] W}

/-- **The inner product of two-forms over all ordered pairs**: in an orthonormal basis `(eᵢ)`,
`∑ᵢ ∑ⱼ φ(eᵢ, eⱼ) ψ(eᵢ, eⱼ) = 2 ⟨φ, ψ⟩`. -/
theorem sum_sum_apply_mul_apply_eq_two_mul_alternatingFormInner {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ W) (φ ψ : W [⋀^Fin 2]→L[ℝ] ℝ) :
    ∑ i, ∑ j, φ ![b i, b j] * ψ ![b i, b j] = 2 * alternatingFormInner W 2 φ ψ := by
  rw [alternatingFormInner_apply, ← b.sum_sum_inner_ιMulti_two_mul_inner_ιMulti_two]
  simp only [inner_alternatingFormEquiv_symm_ιMulti]

/-- **The Hilbert–Schmidt pairing of the metric duals of two two-forms** is twice the inner
product of the forms: if `φ(u, w) = ⟪K u, w⟫` and `ψ(u, w) = ⟪L u, w⟫`, then
`⟪K, L⟫_HS = 2 ⟨φ, ψ⟩`. -/
theorem hilbertSchmidtInner_eq_two_mul_alternatingFormInner
    (hK : ∀ u w, φ ![u, w] = ⟪K u, w⟫) (hL : ∀ u w, ψ ![u, w] = ⟪L u, w⟫) :
    K.hilbertSchmidtInner L = 2 * alternatingFormInner W 2 φ ψ := by
  let b := stdOrthonormalBasis ℝ W
  rw [← sum_sum_apply_mul_apply_eq_two_mul_alternatingFormInner b,
    ContinuousLinearMap.hilbertSchmidtInner_eq_sum _ _ b]
  simp only [hK, hL, b.real_sum_inner_mul_inner]

/-- A pointwise bound `|φ(u, w)| ≤ B |u| |w|` of a two-form on a space of dimension `n` gives
`|φ| ≤ √(n choose 2) B`. -/
theorem sqrt_alternatingFormInner_self_le_of_forall_abs_apply_le {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ u w, |φ ![u, w]| ≤ B * ‖u‖ * ‖w‖) :
    √(alternatingFormInner W 2 φ φ) ≤ √((finrank ℝ W).choose 2) * B := by
  refine φ.sqrt_alternatingFormInner_self_le.trans ?_
  gcongr
  refine ContinuousAlternatingMap.opNorm_le_bound _ hB fun v ↦ ?_
  have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [hv, Fin.prod_univ_two, ← mul_assoc]
  exact h _ _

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

section Quadratic

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Precomposition with the metric dual `K` of a self-dual or anti-self-dual two-form `ψ` in
dimension four scales the squared Hilbert–Schmidt norm by `|ψ|² / 2`. -/
theorem hilbertSchmidtInner_comp_self_of_formHodgeStar_eq_or_eq_neg [Fact (finrank ℝ W = 4)]
    (o : Orientation ℝ W (Fin 4)) (hkl : 2 + 2 = finrank ℝ W)
    (hψ : o.formHodgeStar hkl ψ = ψ ∨ o.formHodgeStar hkl ψ = -ψ)
    (hK : ∀ u w, ψ ![u, w] = ⟪K u, w⟫) (A : W →L[ℝ] V) :
    (A ∘L K).hilbertSchmidtInner (A ∘L K) =
      alternatingFormInner W 2 ψ ψ / 2 * A.hilbertSchmidtInner A := by
  let b := stdOrthonormalBasis ℝ W
  have hiso := inner_apply_apply_of_formHodgeStar_eq_or_eq_neg o hkl hψ hK
  set c := alternatingFormInner W 2 ψ ψ / 2
  have hc0 : 0 ≤ c := div_nonneg (alternatingFormInner_self_nonneg ψ) zero_le_two
  rcases hc0.eq_or_lt with h0 | hpos
  · have hK0 (u : W) : K u = 0 := by
      rw [← inner_self_eq_zero (𝕜 := ℝ), hiso, ← h0, zero_mul]
    rw [ContinuousLinearMap.hilbertSchmidtInner_eq_sum _ _ b, ← h0, zero_mul]
    simp [hK0]
  -- The vectors `K eᵢ / √c` form a second orthonormal basis.
  have hon : Orthonormal ℝ fun i ↦ (√c)⁻¹ • K (b i) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [real_inner_smul_left, real_inner_smul_right, hiso, orthonormal_iff_ite.1 b.orthonormal,
      ← mul_assoc, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt hc0, inv_mul_cancel₀ hpos.ne',
      one_mul]
  have : Nonempty (Fin (finrank ℝ W)) := ⟨⟨0, by rw [← hkl]; norm_num⟩⟩
  let b' := (basisOfOrthonormalOfCardEqFinrank hon (by simp)).toOrthonormalBasis (by simpa)
  have hb' (i) : K (b i) = √c • b' i := by
    simp [b', smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.2 hpos).ne']
  rw [ContinuousLinearMap.hilbertSchmidtInner_eq_sum _ _ b,
    ContinuousLinearMap.hilbertSchmidtInner_eq_sum _ _ b', Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ContinuousLinearMap.comp_apply, hb', map_smul, real_inner_smul_left, real_inner_smul_right,
    ← mul_assoc, Real.mul_self_sqrt hc0]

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
    rw [← sum_sum_apply_mul_apply_eq_two_mul_alternatingFormInner b]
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
    rw [← hilbertSchmidtInner_comp_self_of_formHodgeStar_eq_or_eq_neg o hkl hψ hK A,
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
