/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.DeRham.Symbol
public import TauCeti.Analysis.Pseudodifferential.Elliptic
public import TauCeti.Analysis.Sobolev.BesselPotential.Holder
public import TauCeti.Analysis.Sobolev.BesselPotential.SobolevEmbedding

/-!
# Checks for elliptic symbols and elliptic regularity

These examples test the conventions of elliptic symbols and of the elliptic regularity theory
against small explicit cases.

**The inverse of the principal symbol.** The scalar principal symbol `ξ²` on `ℝ`
(`TauCeti.HomogeneousSymbol.normRpow ℝ ℝ ℂ 2`) is elliptic, and its inverse
(`TauCeti.HomogeneousSymbol.inverse`) is a homogeneous symbol of degree `-2`.

* At `ξ = 2` the symbol is `4` and its inverse is `1 / 4`
  (`coefficient_inverse_normRpow_two_two`), and both products are `1`
  (`coefficient_normRpow_two_two_comp_inverse`).
* At `ξ = 0` the inverse takes the value `0` assigned to every homogeneous symbol at the zero
  covector (`coefficient_inverse_normRpow_two_zero`), and there it is not an inverse
  (`coefficient_inverse_comp_coefficient_normRpow_two_zero_ne_id`): the inverse equations are only
  asserted at nonzero covectors.

**The symbol of `d` on functions.** In the Fourier convention the exterior derivative on functions
has the symbol `σ(d)(ξ) c = i c ξ`, with `ξ` read as a `1`-form
(`TauCeti.HomogeneousSymbol.coefficient_extDeriv_zero_toLp_ofReal_one`).

* On `ℝ²`, at `ξ = (1, 0)`, the image of `σ(d)(ξ)` is the line spanned by `dx`
  (`range_coefficient_extDeriv_zero_single_zero`), of dimension `1` rather than the dimension `2`
  of the complex `1`-forms (`finrank_range_coefficient_extDeriv_zero_single_zero`,
  `finrank_complexification_oneForm`), so `σ(d)(ξ)` is not onto
  (`not_surjective_coefficient_extDeriv_zero_single_zero`) and `d` on functions is not elliptic
  (`not_isElliptic_extDeriv_zero_coordinateSpace_two`).
* On `ℝ`, at `ξ = 1`, the symbol sends `1` to `i dx` (`coefficient_extDeriv_zero_real_one`) and is
  invertible (`isInvertible_coefficient_extDeriv_zero_real_one`): `d` on functions is elliptic in
  dimension one (`isElliptic_extDeriv_zero_real`).

**The exponents of the nonlinear bootstrap.** For a first-order elliptic `D` on a
four-dimensional manifold and `D f = Q(f, f)` with `f ∈ W^{1,3}`, the bootstrap of
`TauCeti.Analysis.Pseudodifferential.NonlinearRegularity` uses the exponents `3 → 12 → 6`.

* The Sobolev embedding `H^{1,3}(ℝ⁴) ⊆ L^{12} = H^{0,12}`, since `1 / 12 = 1 / 3 - 1 / 4`
  (`memSobolev_zero_twelve_of_memSobolev_one_three`).
* Hölder's inequality for bilinear maps, `L^{12} × L^{12} → L^6`, since `1 / 6 = 1 / 12 + 1 / 12`
  (`memLp_six_of_memLp_twelve`).
* The Hölder embedding `W^{1,6}(ℝ⁴) ⊆ C^{0,1/3}`, of margin `1 - 4 / 6 = 1 / 3 > 0`
  (`exists_wkp_one_six_toCkHolderSpace_zero_one_third`), whereas `W^{1,3}(ℝ⁴)` has the negative
  margin `1 - 4 / 3` and no Hölder embedding of this kind (`not_le_one_sub_finrank_div_three`):
  the bootstrap cannot start from a bounded or Hölder solution.

## References

* M. E. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI*, September 2008,
  Lecture I, (4.1)–(4.6), and Lecture II, (5.1)–(5.8).
* R. A. Adams and J. J. F. Fournier, *Sobolev Spaces*, 2nd ed., Theorem 4.12.
-/

public section

open MeasureTheory Module TemperedDistribution
open scoped ENNReal NNReal SchwartzMap

namespace TauCeti.EllipticExample

open HomogeneousSymbol

/-! ### The inverse of the principal symbol `ξ²` -/

section Inverse

/-- The scalar principal symbol `ξ²` on `ℝ` is `4` at `ξ = 2`. -/
theorem coefficient_normRpow_two_eq_four (x : ℝ) :
    (normRpow ℝ ℝ ℂ 2).coefficient (x, 2) = (4 : ℝ) • ContinuousLinearMap.id ℂ ℂ := by
  rw [coefficient_normRpow_of_ne_zero _ _ _ two_ne_zero, Real.norm_two]
  norm_num

/-- **The inverse of `ξ²` at `ξ = 2` is `1 / 4`.** -/
theorem coefficient_inverse_normRpow_two_two (x : ℝ) :
    ((normRpow ℝ ℝ ℂ 2).inverse (isElliptic_normRpow ℝ ℝ ℂ 2)).coefficient (x, 2) =
      (1 / 4 : ℝ) • ContinuousLinearMap.id ℂ ℂ := by
  rw [coefficient_inverse]
  refine ((isElliptic_iff.1 (isElliptic_normRpow ℝ ℝ ℂ 2) x 2
    two_ne_zero).eq_inverse_of_comp_eq_id_left ?_).symm
  rw [coefficient_normRpow_two_eq_four, ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.comp_smul, ContinuousLinearMap.id_comp, smul_smul]
  norm_num

/-- At `ξ = 2`, both products of `ξ²` with its inverse are `1`. -/
theorem coefficient_normRpow_two_two_comp_inverse (x : ℝ) :
    (normRpow ℝ ℝ ℂ 2).coefficient (x, 2) ∘L
        ((normRpow ℝ ℝ ℂ 2).inverse (isElliptic_normRpow ℝ ℝ ℂ 2)).coefficient (x, 2) =
      ContinuousLinearMap.id ℂ ℂ ∧
    ((normRpow ℝ ℝ ℂ 2).inverse (isElliptic_normRpow ℝ ℝ ℂ 2)).coefficient (x, 2) ∘L
        (normRpow ℝ ℝ ℂ 2).coefficient (x, 2) =
      ContinuousLinearMap.id ℂ ℂ :=
  ⟨coefficient_comp_coefficient_inverse _ _ two_ne_zero,
    coefficient_inverse_comp_coefficient _ _ two_ne_zero⟩

/-- At the zero covector the inverse of `ξ²` takes the value `0`, as every homogeneous symbol
does. -/
theorem coefficient_inverse_normRpow_two_zero (x : ℝ) :
    ((normRpow ℝ ℝ ℂ 2).inverse (isElliptic_normRpow ℝ ℝ ℂ 2)).coefficient (x, 0) = 0 :=
  zero_covector _ x

/-- At the zero covector the inverse of `ξ²` is not an inverse: no inverse equation is asserted
there. -/
theorem coefficient_inverse_comp_coefficient_normRpow_two_zero_ne_id (x : ℝ) :
    ((normRpow ℝ ℝ ℂ 2).inverse (isElliptic_normRpow ℝ ℝ ℂ 2)).coefficient (x, 0) ∘L
        (normRpow ℝ ℝ ℂ 2).coefficient (x, 0) ≠
      ContinuousLinearMap.id ℂ ℂ := by
  rw [coefficient_inverse_normRpow_two_zero, ContinuousLinearMap.zero_comp]
  exact fun h ↦ by simpa using congr($h 1)

end Inverse

/-! ### The symbol of the exterior derivative on functions -/

section DeRham

/-- The `1`-form `dx` on `ℝ²`, the covector `(1, 0)` read as a complex `1`-form. -/
noncomputable abbrev dx : WithLp 2 (Complexification (⋀[ℝ]^1 (CoordinateSpace 2))) :=
  WithLp.toLp 2 (Complexification.ofReal
    ((exteriorPower.oneEquiv ℝ (CoordinateSpace 2)).symm (EuclideanSpace.single 0 1)))

/-- **On `ℝ²`, the image of the symbol of `d` on functions at `ξ = (1, 0)` is spanned by `dx`.** -/
theorem range_coefficient_extDeriv_zero_single_zero (x : CoordinateSpace 2) :
    LinearMap.range ((extDeriv (CoordinateSpace 2) (CoordinateSpace 2) 0).coefficient
      (x, EuclideanSpace.single 0 1)).toLinearMap = ℂ ∙ dx :=
  range_coefficient_extDeriv_zero x _

/-- On `ℝ²`, the image of the symbol of `d` on functions at `ξ = (1, 0)` has dimension `1`. -/
theorem finrank_range_coefficient_extDeriv_zero_single_zero (x : CoordinateSpace 2) :
    finrank ℂ (LinearMap.range ((extDeriv (CoordinateSpace 2) (CoordinateSpace 2) 0).coefficient
      (x, EuclideanSpace.single 0 1)).toLinearMap) = 1 :=
  finrank_range_coefficient_extDeriv_zero (by simp)

/-- The complex `1`-forms on `ℝ²` form a space of dimension `2`. -/
theorem finrank_complexification_oneForm :
    finrank ℂ (WithLp 2 (Complexification (⋀[ℝ]^1 (CoordinateSpace 2)))) = 2 := by
  rw [WithLp.finrank_complexification, (exteriorPower.oneEquiv ℝ (CoordinateSpace 2)).finrank_eq]
  simp

/-- On `ℝ²`, the symbol of `d` on functions at `ξ = (1, 0)` is not onto the `1`-forms. -/
theorem not_surjective_coefficient_extDeriv_zero_single_zero (x : CoordinateSpace 2) :
    ¬Function.Surjective ((extDeriv (CoordinateSpace 2) (CoordinateSpace 2) 0).coefficient
      (x, EuclideanSpace.single 0 1)) := by
  intro h
  have h' := finrank_range_coefficient_extDeriv_zero_single_zero x
  rw [LinearMap.range_eq_top.2 h, finrank_top] at h'
  exact absurd (h'.symm.trans finrank_complexification_oneForm) (by norm_num)

/-- On `ℝ²`, `d` on functions is not elliptic. -/
theorem not_isElliptic_extDeriv_zero_coordinateSpace_two :
    ¬(extDeriv (CoordinateSpace 2) (CoordinateSpace 2) 0).IsElliptic := by
  rw [isElliptic_extDeriv_zero_iff]
  simp

/-- **On `ℝ`, the symbol of `d` on functions at `ξ = 1` sends `1` to `i dx`.** -/
theorem coefficient_extDeriv_zero_real_one (x : ℝ) :
    (extDeriv ℝ ℝ 0).coefficient (x, 1)
        (WithLp.toLp 2 (Complexification.ofReal ((exteriorPower.zeroEquiv ℝ ℝ).symm 1))) =
      Complex.I • WithLp.toLp 2 (Complexification.ofReal ((exteriorPower.oneEquiv ℝ ℝ).symm 1)) :=
  coefficient_extDeriv_zero_toLp_ofReal_one (x, 1)

/-- On `ℝ`, `d` on functions is elliptic. -/
theorem isElliptic_extDeriv_zero_real : (extDeriv ℝ ℝ 0).IsElliptic := by
  rw [isElliptic_extDeriv_zero_iff]
  simp

/-- On `ℝ`, the symbol of `d` on functions at `ξ = 1` is invertible. -/
theorem isInvertible_coefficient_extDeriv_zero_real_one (x : ℝ) :
    ((extDeriv ℝ ℝ 0).coefficient (x, 1)).IsInvertible :=
  isElliptic_iff.1 isElliptic_extDeriv_zero_real x 1 one_ne_zero

end DeRham

/-! ### The exponents of the nonlinear bootstrap in dimension four -/

section Bootstrap

local instance : Fact (1 ≤ ((3 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ ((12 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩

/-- **The Sobolev embedding `H^{1,3}(ℝ⁴) ⊆ L^{12}`**, since `1 / 12 = 1 / 3 - 1 / 4`. -/
theorem memSobolev_zero_twelve_of_memSobolev_one_three {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [CompleteSpace F] {f : 𝓢'(CoordinateSpace 4, F)}
    (hf : f.MemSobolev 1 (3 : ℝ≥0)) :
    f.MemSobolev 0 (12 : ℝ≥0) := by
  refine MemSobolev.of_add_of_inv_eq (δ := 1) (p := 3) (q := 12) one_pos (by norm_num) ?_
    (by simpa using hf)
  simp only [finrank_euclideanSpace, Fintype.card_fin]
  norm_num

/-- **Hölder's inequality `L^{12} × L^{12} → L^6`** for a continuous bilinear map, since
`1 / 6 = 1 / 12 + 1 / 12`. -/
theorem memLp_six_of_memLp_twelve {U V W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (Q : U →L[ℝ] V →L[ℝ] W) {f : CoordinateSpace 4 → U} {g : CoordinateSpace 4 → V}
    (hf : MemLp f (12 : ℝ≥0) volume) (hg : MemLp g (12 : ℝ≥0) volume) :
    MemLp (fun x ↦ Q (f x) (g x)) (6 : ℝ≥0) volume := by
  have h : ((12 : ℝ≥0)⁻¹ + 12⁻¹ : ℝ≥0) = 6⁻¹ := by norm_num
  have : ENNReal.HolderTriple ((12 : ℝ≥0) : ℝ≥0∞) ((12 : ℝ≥0) : ℝ≥0∞) ((6 : ℝ≥0) : ℝ≥0∞) :=
    ⟨by exact_mod_cast h⟩
  exact Q.memLp_of_bilin _ hf hg

local instance : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- **The Hölder embedding `W^{1,6}(ℝ⁴) ⊆ C^{0,1/3}`**: its margin `1 - 4 / 6 = 1 / 3` is
positive, so every `W^{1,6}` function on `ℝ⁴` has a bounded `1 / 3`-Hölder continuous
representative, depending continuously on it. -/
theorem exists_wkp_one_six_toCkHolderSpace_zero_one_third :
    ∃ T : Wkp (volume : Measure (CoordinateSpace 4)) ⊤ 6 1 →L[ℝ]
        CkHolderSpace 0 (1 / 3) (CoordinateSpace 4) ℝ,
      ∀ u, (Wkp.value 1 u : CoordinateSpace 4 → ℝ) =ᵐ[volume] T u := by
  have h : ((0 : ℕ) : ℝ) + ((1 / 3 : ℝ≥0) : ℝ) ≤
      ((1 : ℕ) : ℝ) - finrank ℝ (CoordinateSpace 4) / (6 : ℝ≥0∞).toReal := by
    simp only [finrank_euclideanSpace, Fintype.card_fin]
    norm_num
  exact ⟨Wkp.toCkHolderSpace (by norm_num) (by norm_num) 1 0 (by norm_num) (by norm_num) h,
    fun u ↦ Wkp.value_ae_eq_toCkHolderSpace _ _ u⟩

/-- For `W^{1,3}(ℝ⁴)` the Hölder margin `1 - 4 / 3` is negative: no exponent `α ≥ 0` satisfies
the hypothesis `α ≤ 1 - n / p` of the Hölder embedding. -/
theorem not_le_one_sub_finrank_div_three (α : ℝ≥0) :
    ¬((α : ℝ) ≤ 1 - finrank ℝ (CoordinateSpace 4) / (3 : ℝ≥0∞).toReal) := by
  simp only [finrank_euclideanSpace, Fintype.card_fin, not_le]
  have := α.coe_nonneg
  norm_num
  linarith

end Bootstrap

end TauCeti.EllipticExample
