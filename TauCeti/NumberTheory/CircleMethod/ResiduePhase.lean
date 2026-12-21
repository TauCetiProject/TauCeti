/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Place.Expansion.Laurent.Basic
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic
public import TauCeti.NumberTheory.CircleMethod.HankelArc
public import TauCeti.NumberTheory.CircleMethod.MappingScheme
import TauCeti.Algebra.Polynomial.Bivariate.Basic
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import TauCeti.RingTheory.MvPolynomial.LineRestriction

/-!
# The residue phase of a polynomial mapping equation

Pair the first `k * d` coefficients of `f(g)` with a frequency vector `b`, where the tuple
`g` has prescribed leading vector `x` in degree `d`. In the geometric circle method this
phase is the function to which one applies an additive character.

We keep the phase as a formal polynomial in the lower coefficients of `g`. If `f` has
total degree at most `k`, its degree-`k` component alone contributes to the degree-`k`
component of the phase, and the prescribed leading vector drops out. This identifies the
part relevant to Weyl differencing even when the ground field is finite.

The degree calculation uses `MvPolynomial.coeff_aeval_C_mul_X` and
`MvPolynomial.coeff_eval₂_C_add_C_mul_X_of_totalDegree_le` to track a formal scaling
parameter. The Laurent formula uses the same `frequencyRatFunc` as Hankel approximation.

## References

* T. D. Browning and W. Sawin, *A geometric version of the circle method*, Ann. of Math.
  (2) 191 (2020), 893–948, §§2, 5–6.
-/

public noncomputable section

namespace TauCeti

open MvPolynomial

variable {σ R S : Type*} [CommSemiring R] [CommSemiring S]

section Degree

variable (d : ℕ) (f : MvPolynomial σ R) (x : σ → R)

-- Scaling all lower coefficients by a second variable turns the tuple into an affine
-- line over the polynomial ring in T. Swap the variables to put the scale on the outside.
private theorem swap_map_mappingPolynomial (j : σ) :
    Polynomial.Bivariate.swap ((mappingPolynomial d x j).map
      (eval₂Hom (Polynomial.C.comp C) (fun i ↦ Polynomial.C (X i) * Polynomial.X))) =
    Polynomial.C (Polynomial.C (C (x j)) * Polynomial.X ^ d) +
      Polynomial.C (mappingPolynomial d (0 : σ → R) j) * Polynomial.X := by
  simp only [mappingPolynomial_eq_C_mul_X_pow_add_sum, Polynomial.map_add,
    Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X,
    Polynomial.map_sum, eval₂Hom_C, RingHom.comp_apply, eval₂Hom_X', map_add, map_mul,
    map_pow, map_sum, Polynomial.Bivariate.swap_C_C, Polynomial.Bivariate.swap_Y,
    Polynomial.Bivariate.swap_X, Pi.zero_apply, map_zero, zero_mul, zero_add, Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_right_comm]

/-- In every coefficient of the mapping equation, the homogeneous part at a bound on
the degree of `f` is obtained by substituting only the variable part of the tuple into
the corresponding homogeneous part of `f`. -/
theorem homogeneousComponent_coeff_mappingEquation {k : ℕ} (hf : f.totalDegree ≤ k) (n : ℕ) :
    homogeneousComponent k ((mappingEquation d f x).coeff n) =
      (mappingEquation d (homogeneousComponent k f) 0).coeff n := by
  let A := MvPolynomial (Fin d × σ) R
  let scale : A →+* Polynomial A :=
    eval₂Hom (Polynomial.C.comp C) (fun i ↦ Polynomial.C (X i) * Polynomial.X)
  have hscale (p : MvPolynomial (Fin d × σ) R) :
      (scale p).coeff k = homogeneousComponent k p := by
    have h := coeff_aeval_C_mul_X (map (C : R →+* MvPolynomial (Fin d × σ) R) p) X k
    rw [← map_homogeneousComponent, eval_map, eval₂_eta, aeval_eq_eval₂Hom,
      Polynomial.algebraMap_eq, eval₂Hom_map_hom] at h
    exact h
  have hline : Polynomial.Bivariate.swap ((mappingEquation d f x).map scale) =
      eval₂Hom (Polynomial.C.comp (Polynomial.C.comp C))
        (fun j ↦ Polynomial.C (Polynomial.C (C (x j)) * Polynomial.X ^ d) +
          Polynomial.C (mappingPolynomial d (0 : σ → R) j) * Polynomial.X) f := by
    rw [map_mappingEquation, ← AlgEquiv.coe_toRingEquiv, ← RingEquiv.coe_toRingHom,
      map_eval₂Hom]
    refine eval₂Hom_congr ?_ (funext (swap_map_mappingPolynomial d x)) rfl
    ext1 c
    simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom, AlgEquiv.coe_toRingEquiv, scale,
      eval₂Hom_C, Polynomial.Bivariate.swap_C_C]
  rw [← hscale, ← Polynomial.coeff_map, ← Polynomial.coeff_coeff_swap, hline,
    coeff_eval₂_C_add_C_mul_X_of_totalDegree_le _ _ _ _ hf, mappingEquation_def,
    coe_eval₂Hom]

/-- Each coefficient equation has degree in the free variables at most the total degree
of the original equation, independently of the degree of the tuple. -/
theorem totalDegree_coeff_mappingEquation_le (n : ℕ) :
    ((mappingEquation d f x).coeff n).totalDegree ≤ f.totalDegree := by
  by_contra! h
  have he := homogeneousComponent_coeff_mappingEquation d f x h.le n
  rw [homogeneousComponent_eq_zero _ _ h, mappingEquation_zero, Polynomial.coeff_zero] at he
  exact homogeneousComponent_totalDegree_ne_zero _ (by intro hz; simp [hz] at h) he

end Degree

/-! ## The formal phase and its values -/

section Phase

variable (k d : ℕ) (f : MvPolynomial σ R) (x : σ → R)

/-- The phase as a polynomial in the free coefficients of the tuple, linear in the
frequency. Index `r` pairs the term of order `T^(-(r+1))` with the coefficient of `T^r`. -/
def residuePhasePolynomial :
    (Fin (k * d) → R) →ₗ[R] MvPolynomial (Fin d × σ) R :=
  Fintype.linearCombination R fun r : Fin (k * d) ↦ (mappingEquation d f x).coeff r

/-- The residue phase as a function of the lower coefficients, bundled linearly in `b`. -/
def residuePhase : (Fin (k * d) → R) →ₗ[R] ((Fin d × σ → R) → R) :=
  LinearMap.pi fun a ↦ (aeval a).toLinearMap.comp (residuePhasePolynomial k d f x)

/-- The joint polynomial on the product of coefficient space and frequency space. -/
def universalResiduePhase : MvPolynomial ((Fin d × σ) ⊕ Fin (k * d)) R :=
  ∑ r : Fin (k * d), X (Sum.inr r) * rename Sum.inl ((mappingEquation d f x).coeff r)

variable (b : Fin (k * d) → R) (a : Fin d × σ → R)

/-- The coefficient expansion of the formal phase. -/
theorem residuePhasePolynomial_apply :
    residuePhasePolynomial k d f x b =
      ∑ r : Fin (k * d), C (b r) * (mappingEquation d f x).coeff r := by
  simp only [residuePhasePolynomial, Fintype.linearCombination_apply, smul_eq_C_mul]

/-- A single frequency selects the corresponding coefficient equation. -/
@[simp]
theorem residuePhasePolynomial_single (r : Fin (k * d)) (c : R) :
    residuePhasePolynomial k d f x (Pi.single r c) = C c * (mappingEquation d f x).coeff r := by
  rw [residuePhasePolynomial, Fintype.linearCombination_apply_single, smul_eq_C_mul]

/-- Evaluating the formal phase gives its value at the chosen tuple. -/
@[simp]
theorem eval_residuePhasePolynomial :
    eval a (residuePhasePolynomial k d f x b) = residuePhase k d f x b a := by
  simp only [residuePhase, LinearMap.pi_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    aeval_eq_eval]

/-- The finite coefficient sum for the residue phase. -/
theorem residuePhase_apply : residuePhase k d f x b a =
    ∑ r : Fin (k * d), b r * eval a ((mappingEquation d f x).coeff r) := by
  rw [← eval_residuePhasePolynomial, residuePhasePolynomial_apply]
  simp only [map_sum, map_mul, eval_C]

/-- Evaluation at a frequency supported in one slot. -/
@[simp]
theorem residuePhase_single (r : Fin (k * d)) (c : R) :
    residuePhase k d f x (Pi.single r c) a = c * eval a ((mappingEquation d f x).coeff r) := by
  rw [← eval_residuePhasePolynomial, residuePhasePolynomial_single, map_mul, eval_C]

/-- A constant added to the hypersurface equation contributes exactly through
the first frequency, even when it has no effect on the leading form. -/
theorem residuePhase_add_C (h : 0 < k * d) (c : R) :
    residuePhase k d (f + C c) x b a = residuePhase k d f x b a + b ⟨0, h⟩ * c := by
  have he : mappingEquation d (f + C c) x = mappingEquation d f x + Polynomial.C (C c) := by
    simp [mappingEquation_def]
  simp only [residuePhase_apply, he, Polynomial.coeff_add, map_add, mul_add, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single (⟨0, h⟩ : Fin (k * d))]
  · simp
  · intro r _ hr
    have hr' : r.val ≠ 0 := fun eq ↦ hr (Fin.ext eq)
    simp [Polynomial.coeff_C, hr']
  · simp

/-- Expansion in frequency variables with coefficients in the tuple variables. -/
theorem universalResiduePhase_def : universalResiduePhase k d f x =
    ∑ r : Fin (k * d), X (Sum.inr r) * rename Sum.inl ((mappingEquation d f x).coeff r) :=
  (rfl)

/-- Specializing only the frequency recovers the formal polynomial in the free coefficients. -/
@[simp]
theorem aeval_universalResiduePhase :
    aeval (Sum.elim X (C ∘ b)) (universalResiduePhase k d f x) =
      residuePhasePolynomial k d f x b := by
  simp [universalResiduePhase_def, residuePhasePolynomial_apply, aeval_rename, Sum.elim_comp_inl,
    aeval_X_left_apply]

/-- Coefficient extension commutes with forming the formal phase. -/
@[simp]
theorem map_residuePhasePolynomial (φ : R →+* S) :
    map φ (residuePhasePolynomial k d f x b) =
      residuePhasePolynomial k d (map φ f) (φ ∘ x) (φ ∘ b) := by
  simp only [residuePhasePolynomial_apply, map_sum, map_mul, map_C, Function.comp_apply,
    ← Polynomial.coeff_map, map_mappingEquation_map]

/-- Extending coefficients preserves the joint phase polynomial. -/
@[simp]
theorem map_universalResiduePhase (φ : R →+* S) :
    map φ (universalResiduePhase k d f x) =
      universalResiduePhase k d (map φ f) (φ ∘ x) := by
  simp only [universalResiduePhase_def, map_sum, map_mul, map_X, map_rename,
    ← Polynomial.coeff_map, map_mappingEquation_map]

/-- Specializing both groups of variables gives the residue phase. -/
@[simp]
theorem eval_universalResiduePhase :
    eval (Sum.elim a b) (universalResiduePhase k d f x) = residuePhase k d f x b a := by
  simp only [universalResiduePhase_def, map_sum, map_mul, eval_X, Sum.elim_inr,
    eval_rename, Sum.elim_comp_inl, residuePhase_apply]

/-- The joint polynomial represents the phase over every coefficient algebra. -/
@[simp]
theorem eval₂_universalResiduePhase (φ : R →+* S)
    (u : Fin d × σ → S) (v : Fin (k * d) → S) :
    eval₂ φ (Sum.elim u v) (universalResiduePhase k d f x) =
      residuePhase k d (map φ f) (φ ∘ x) v u := by
  rw [eval₂_eq_eval_map, map_universalResiduePhase, eval_universalResiduePhase]

/-- The total degree in the lower coefficients is bounded independently of the frequency. -/
theorem totalDegree_residuePhasePolynomial_le :
    (residuePhasePolynomial k d f x b).totalDegree ≤ f.totalDegree := by
  rw [residuePhasePolynomial, Fintype.linearCombination_apply]
  exact totalDegree_finsetSum_le fun r _ ↦
    (totalDegree_smul_le _ _).trans (totalDegree_coeff_mappingEquation_le d f x r)

/-- Only the leading form of the hypersurface and the free part of the tuple contribute
in degree `k`. This holds even if the specialized phase has smaller degree. -/
theorem homogeneousComponent_residuePhasePolynomial (hf : f.totalDegree ≤ k) :
    homogeneousComponent k (residuePhasePolynomial k d f x b) =
      residuePhasePolynomial k d (homogeneousComponent k f) 0 b := by
  simp only [residuePhasePolynomial_apply, map_sum, homogeneousComponent_C_mul,
    homogeneousComponent_coeff_mappingEquation d f x hf]

/-- With incidence at infinity, the family of phase polynomials generates the defining
ideal of the mapping scheme. In particular, the phases detect its full scheme structure. -/
theorem mappingIdeal_eq_span_range_residuePhasePolynomial (hd : 0 < d)
    (hf : f.totalDegree ≤ k) (hx : eval x (homogeneousComponent k f) = 0) :
    mappingIdeal d f x = Ideal.span (Set.range (residuePhasePolynomial k d f x)) := by
  rw [mappingIdeal_eq_span_of_eval_eq_zero d f x hd hf hx]
  apply le_antisymm
  · apply Ideal.span_mono
    rintro _ ⟨r, rfl⟩
    exact ⟨Pi.single r 1, by simp⟩
  · rw [Ideal.span_le]
    rintro _ ⟨v, rfl⟩
    rw [residuePhasePolynomial_apply]
    exact Ideal.sum_mem _ fun r _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨r, rfl⟩)

end Phase

/-! ## Laurent coefficient at infinity -/

section Laurent

open Place

variable {K : Type*} [Field K]

/-- Pairing any polynomial with a truncated frequency extracts the coefficient of
`T⁻¹` in their product. The uniformizer at infinity is `T⁻¹`, so this is coefficient
one in the Laurent series. -/
theorem laurentCoeff_infty_frequencyRatFunc_mul {L : ℕ} (b : Fin L → K) (p : Polynomial K) :
    (infty K).laurentCoeff (degree_infty K) ord_infty_inv_X 1
      (frequencyRatFunc b * algebraMap (Polynomial K) (RatFunc K) p) =
      ∑ r : Fin L, b r * p.coeff r := by
  -- Clear the common denominator before expanding in the uniformizer.
  have hprod : frequencyRatFunc b * algebraMap (Polynomial K) (RatFunc K) p =
      algebraMap (Polynomial K) (RatFunc K) (p * frequencyNumerator b) *
        (RatFunc.X⁻¹) ^ L := by
    rw [frequencyRatFunc_eq_div, map_pow, RatFunc.algebraMap_X, div_eq_mul_inv, inv_pow,
      map_mul]
    ac_rfl
  rw [hprod]
  cases L with
  | zero =>
    have hz := degree_frequencyNumerator_lt b
    simp at hz
    simp [hz]
  | succ m =>
    -- After dividing by T^(m+1), exactly the term of degree m contributes.
    let q := p * frequencyNumerator b
    have hcoeff : (infty K).laurentCoeff (degree_infty K) ord_infty_inv_X 1
        (algebraMap (Polynomial K) (RatFunc K) q * (RatFunc.X⁻¹) ^ (m + 1)) = q.coeff m := by
      have hpow (n : ℕ) : (RatFunc.X : RatFunc K) ^ n = (RatFunc.X⁻¹) ^ (-(n : ℤ)) := by
        rw [zpow_neg, zpow_natCast, inv_pow, inv_inv]
      conv_lhs => rw [q.as_sum_support, map_sum, Finset.sum_mul, map_sum]
      simp only [RatFunc.algebraMap_monomial, hpow, ← RatFunc.algebraMap_eq_C,
        laurentCoeff_apply, map_mul, AlgHom.commutes, laurentSeriesExpansion_zpow_uniformizer,
        map_pow, laurentSeriesExpansion_uniformizer, HahnSeries.single_pow,
        mul_assoc, HahnSeries.single_mul_single, TauCeti.LaurentSeries.coeff_algebraMap_mul,
        one_pow, mul_one, nsmul_eq_mul]
      rw [Finset.sum_eq_single m]
      · rw [show -(m : ℤ) + ↑(m + 1 : ℕ) = 1 by omega, HahnSeries.coeff_single_same, mul_one]
      · intro n _ hn
        rw [HahnSeries.coeff_single_of_ne (by omega), mul_zero]
      · intro hm
        simp [Polynomial.notMem_support_iff.mp hm]
    rw [hcoeff]
    unfold q
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← coeff_frequencyNumerator b r, Nat.add_sub_cancel, mul_comm]

/-- The value of the phase is the residue coefficient of the frequency times the
specialized mapping equation. No incidence or smoothness assumption is needed. -/
theorem residuePhase_eq_laurentCoeff (k d : ℕ) (f : MvPolynomial σ K) (x : σ → K)
    (b : Fin (k * d) → K) (a : Fin d × σ → K) :
    residuePhase k d f x b a =
      (infty K).laurentCoeff (degree_infty K) ord_infty_inv_X 1
        (frequencyRatFunc b * algebraMap (Polynomial K) (RatFunc K)
          ((mappingEquation d f x).map (eval a))) := by
  simp only [laurentCoeff_infty_frequencyRatFunc_mul, Polynomial.coeff_map, residuePhase_apply]

end Laurent

end TauCeti
