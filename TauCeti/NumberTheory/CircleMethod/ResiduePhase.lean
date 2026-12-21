/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Laurent
public import TauCeti.NumberTheory.CircleMethod.HankelArc
public import TauCeti.NumberTheory.CircleMethod.MappingScheme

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
def jointResiduePhasePolynomial : MvPolynomial ((Fin d × σ) ⊕ Fin (k * d)) R :=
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
theorem jointResiduePhasePolynomial_def :
    jointResiduePhasePolynomial k d f x =
      ∑ r : Fin (k * d), X (Sum.inr r) * rename Sum.inl ((mappingEquation d f x).coeff r) :=
  (rfl)

/-- Specializing only the frequency recovers the formal polynomial in the free coefficients. -/
@[simp]
theorem aeval_jointResiduePhasePolynomial :
    aeval (Sum.elim X (C ∘ b)) (jointResiduePhasePolynomial k d f x) =
      residuePhasePolynomial k d f x b := by
  simp [jointResiduePhasePolynomial_def, residuePhasePolynomial_apply, aeval_rename,
    Sum.elim_comp_inl, aeval_X_left_apply]

/-- Coefficient extension commutes with forming the formal phase. -/
@[simp]
theorem map_residuePhasePolynomial (φ : R →+* S) :
    map φ (residuePhasePolynomial k d f x b) =
      residuePhasePolynomial k d (map φ f) (φ ∘ x) (φ ∘ b) := by
  simp only [residuePhasePolynomial_apply, map_sum, map_mul, map_C, Function.comp_apply,
    ← Polynomial.coeff_map, map_mappingEquation_map]

/-- Extending coefficients preserves the joint phase polynomial. -/
@[simp]
theorem map_jointResiduePhasePolynomial (φ : R →+* S) :
    map φ (jointResiduePhasePolynomial k d f x) =
      jointResiduePhasePolynomial k d (map φ f) (φ ∘ x) := by
  simp only [jointResiduePhasePolynomial_def, map_sum, map_mul, map_X, map_rename,
    ← Polynomial.coeff_map, map_mappingEquation_map]

/-- Specializing both groups of variables gives the residue phase. -/
@[simp]
theorem eval_jointResiduePhasePolynomial :
    eval (Sum.elim a b) (jointResiduePhasePolynomial k d f x) = residuePhase k d f x b a := by
  rw [← eval_residuePhasePolynomial, ← aeval_jointResiduePhasePolynomial]
  exact aeval_sumElim (jointResiduePhasePolynomial k d f x) b a

/-- The joint polynomial represents the phase over every coefficient algebra. -/
@[simp]
theorem eval₂_jointResiduePhasePolynomial (φ : R →+* S)
    (u : Fin d × σ → S) (v : Fin (k * d) → S) :
    eval₂ φ (Sum.elim u v) (jointResiduePhasePolynomial k d f x) =
      residuePhase k d (map φ f) (φ ∘ x) v u := by
  rw [eval₂_eq_eval_map, map_jointResiduePhasePolynomial, eval_jointResiduePhasePolynomial]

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
  rw [residuePhasePolynomial, ← LinearMap.coe_range, Fintype.range_linearCombination]
  exact (Submodule.span_span_of_tower R _ _).symm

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
    have hz : frequencyNumerator b = 0 := by simpa using degree_frequencyNumerator_lt b
    simp [hz]
  | succ m =>
    rw [laurentCoeff_infty_algebraMap_mul_inv_X_pow, Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← Fin.sum_univ_eq_sum_range]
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
