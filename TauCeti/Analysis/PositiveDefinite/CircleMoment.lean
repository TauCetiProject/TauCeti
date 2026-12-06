/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PositiveDefinite.Toeplitz
public import Mathlib.MeasureTheory.Group.Circle
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Moment sequences on the circle and their Toeplitz sections

The moment sequence of a measure `μ` on the unit circle is `circleMoment μ k = ∫ zᵏ dμ(z)` for
`k : ℤ`. For a finite measure, the quadratic form of the Toeplitz section of size `n` of the
moments is the integral of a squared modulus,
`∑ⱼ ∑ₖ conj(xⱼ) xₖ circleMoment μ (j - k) = ∫ |∑ⱼ conj(xⱼ) zʲ|² dμ(z)`,
because `z⁻¹ = conj z` on the circle. Hence every such section is positive semidefinite, and its
null vectors are the coefficient vectors of the polynomials of degree less than `n` that vanish
`μ`-almost everywhere. Since a nonzero polynomial has finitely many roots, the section is positive
definite exactly when no set of fewer than `n` points carries `μ`.

## Main results

* `TauCeti.star_dotProduct_toeplitzSection_circleMoment_mulVec`: the quadratic form of a Toeplitz
  section of the moments as the integral of a squared modulus.
* `TauCeti.posSemidef_toeplitzSection_circleMoment`: every Toeplitz section of the moments of a
  finite measure is positive semidefinite.
* `TauCeti.posDef_toeplitzSection_circleMoment_iff`: the section of size `n` is positive definite
  exactly when every finite set carrying `μ` has at least `n` points.
-/

public section

noncomputable section

open MeasureTheory Polynomial ComplexConjugate
open scoped ComplexOrder Matrix

namespace TauCeti

/-- The moment sequence `k ↦ ∫ zᵏ dμ(z)`, `k : ℤ`, of a measure `μ` on the unit circle. -/
def circleMoment (μ : Measure Circle) (k : ℤ) : ℂ :=
  ∫ z : Circle, (z : ℂ) ^ k ∂μ

/-- The defining formula of `TauCeti.circleMoment`. -/
theorem circleMoment_def (μ : Measure Circle) (k : ℤ) :
    circleMoment μ k = ∫ z : Circle, (z : ℂ) ^ k ∂μ := (rfl)

/-- The moment of order `0` is the total mass. -/
@[simp]
theorem circleMoment_zero (μ : Measure Circle) : circleMoment μ 0 = μ.real Set.univ := by
  simp [circleMoment_def]

/-- The moments of a measure that is not finite vanish: no power of `z` is integrable for it,
and the Bochner integral of a nonintegrable function is `0`. -/
theorem circleMoment_eq_zero_of_not_isFiniteMeasure {μ : Measure Circle}
    (hμ : ¬IsFiniteMeasure μ) (k : ℤ) : circleMoment μ k = 0 := by
  refine integral_undef fun hint ↦ hμ ?_
  have h := hint.norm
  simp only [norm_zpow, Circle.norm_coe, one_zpow, integrable_const_iff] at h
  exact h.resolve_left one_ne_zero

/-- Moments of opposite orders are complex conjugate, since `z⁻¹ = conj z` on the circle. -/
theorem circleMoment_neg (μ : Measure Circle) (k : ℤ) :
    circleMoment μ (-k) = conj (circleMoment μ k) := by
  rw [circleMoment_def, circleMoment_def, ← integral_conj]
  congr 1 with z
  rw [map_zpow₀, ← Circle.coe_inv_eq_conj, Circle.coe_inv, inv_zpow, zpow_neg]

/-- The Toeplitz sections of a moment sequence on the circle are Hermitian. -/
theorem isHermitian_toeplitzSection_circleMoment (μ : Measure Circle) (n : ℕ) :
    (toeplitzSection (circleMoment μ) n).IsHermitian :=
  isHermitian_toeplitzSection fun k _ ↦ circleMoment_neg μ k

private lemma continuous_coe_zpow (k : ℤ) : Continuous fun z : Circle ↦ (z : ℂ) ^ k :=
  (continuous_subtypeVal.comp (continuous_zpow (G := Circle) k)).congr fun z ↦
    Circle.coe_zpow z k

/-- The quadratic form of the Toeplitz section of size `n` of the moments of a finite measure `μ`
on the circle is `∫ |∑ⱼ conj(xⱼ) zʲ|² dμ(z)`. -/
theorem star_dotProduct_toeplitzSection_circleMoment_mulVec (μ : Measure Circle)
    [IsFiniteMeasure μ] {n : ℕ} (x : Fin n → ℂ) :
    star x ⬝ᵥ toeplitzSection (circleMoment μ) n *ᵥ x =
      ((∫ z : Circle, ‖∑ j, star (x j) * (z : ℂ) ^ (j : ℕ)‖ ^ 2 ∂μ : ℝ) : ℂ) := by
  have hpt (z : Circle) : ((‖∑ j, star (x j) * (z : ℂ) ^ (j : ℕ)‖ ^ 2 : ℝ) : ℂ) =
      ∑ j : Fin n, ∑ k : Fin n, star (x j) * ((z : ℂ) ^ ((j : ℤ) - (k : ℤ)) * x k) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Circle.coe_zpow, zpow_sub, Circle.coe_mul, Circle.coe_inv_eq_conj, zpow_natCast,
      zpow_natCast, Circle.coe_pow, Circle.coe_pow, map_mul, Complex.star_def, Complex.conj_conj]
    ring
  have hint (j k : Fin n) :
      Integrable (fun z : Circle ↦ star (x j) * ((z : ℂ) ^ ((j : ℤ) - (k : ℤ)) * x k)) μ :=
    Continuous.integrable_of_hasCompactSupport
      (continuous_const.mul ((continuous_coe_zpow _).mul continuous_const))
      (.of_compactSpace _)
  rw [← integral_complex_ofReal]
  simp_rw [hpt]
  rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hint j k]
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, toeplitzSection_apply,
    circleMoment_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_finsetSum _ fun k _ ↦ hint j k]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul, integral_mul_const]

/-- A vector is null for the quadratic form of the Toeplitz section of size `n` of the moments of
a finite measure `μ` exactly when the polynomial `∑ⱼ conj(xⱼ) zʲ` vanishes `μ`-almost
everywhere. -/
theorem star_dotProduct_toeplitzSection_circleMoment_mulVec_eq_zero_iff (μ : Measure Circle)
    [IsFiniteMeasure μ] {n : ℕ} (x : Fin n → ℂ) :
    star x ⬝ᵥ toeplitzSection (circleMoment μ) n *ᵥ x = 0 ↔
      ∀ᵐ z : Circle ∂μ, ∑ j, star (x j) * (z : ℂ) ^ (j : ℕ) = 0 := by
  have hcont : Continuous fun z : Circle ↦ ‖∑ j, star (x j) * (z : ℂ) ^ (j : ℕ)‖ ^ 2 := by
    fun_prop
  rw [star_dotProduct_toeplitzSection_circleMoment_mulVec, Complex.ofReal_eq_zero,
    integral_eq_zero_iff_of_nonneg (fun z ↦ by positivity)
      (hcont.integrable_of_hasCompactSupport (.of_compactSpace _))]
  simp [Filter.EventuallyEq]

/-- Every Toeplitz section of the moments of a measure on the circle is positive semidefinite.
For a measure that is not finite every moment is `0`, and so is every section. -/
theorem posSemidef_toeplitzSection_circleMoment (μ : Measure Circle) (n : ℕ) :
    (toeplitzSection (circleMoment μ) n).PosSemidef := by
  by_cases hμ : IsFiniteMeasure μ
  · refine .of_dotProduct_mulVec_nonneg (isHermitian_toeplitzSection_circleMoment μ n) fun x ↦ ?_
    rw [star_dotProduct_toeplitzSection_circleMoment_mulVec]
    exact_mod_cast integral_nonneg fun _ ↦ by positivity
  · have h0 : toeplitzSection (circleMoment μ) n = 0 := by
      ext i j
      simp [circleMoment_eq_zero_of_not_isFiniteMeasure hμ]
    rw [h0]
    exact Matrix.PosSemidef.zero

open scoped Classical in
private lemma sum_mul_pow_eq_eval_ofFn {n : ℕ} (c : Fin n → ℂ) (w : ℂ) :
    ∑ j, c j * w ^ (j : ℕ) = (ofFn n c).eval w := by
  simp [ofFn_eq_sum_monomial, eval_finsetSum]

/-- The Toeplitz section of size `n` of the moments of a finite measure `μ` on the circle is
positive definite if and only if every finite set `s` of points with `μ sᶜ = 0` has at least `n`
points. In particular every section is positive definite when no finite set carries `μ`. -/
theorem posDef_toeplitzSection_circleMoment_iff (μ : Measure Circle) [IsFiniteMeasure μ]
    (n : ℕ) :
    (toeplitzSection (circleMoment μ) n).PosDef ↔
      ∀ s : Finset Circle, μ (↑s)ᶜ = 0 → n ≤ s.card := by
  classical
  constructor
  · -- The monic polynomial with a simple root at each point of a set `s` carrying `μ` gives a null
    -- vector of the section when `#s < n`.
    intro hT s hs
    by_contra! hlt
    set P : ℂ[X] := ∏ z ∈ s, (X - C (z : ℂ))
    have hP : ofFn n (toFn n P) = P :=
      ofFn_comp_toFn_eq_id_of_natDegree_lt (by simpa [P] using hlt)
    have hPm : P.Monic := monic_prod_X_sub_C _ s
    have hx : star (toFn n P) ≠ 0 := fun h ↦ hPm.ne_zero <| by
      rw [← hP, star_eq_zero.mp h, map_zero]
    refine (hT.dotProduct_mulVec_pos hx).ne' <|
      (star_dotProduct_toeplitzSection_circleMoment_mulVec_eq_zero_iff μ _).mpr <|
        ae_iff.mpr <| measure_mono_null (fun z hz ↦ Set.mem_compl fun hzs ↦ hz ?_) hs
    rw [sum_mul_pow_eq_eval_ofFn]
    simp only [Pi.star_apply, star_star]
    rw [hP, eval_prod]
    exact Finset.prod_eq_zero hzs (by simp)
  · -- A null vector gives a nonzero polynomial of degree less than `n` vanishing `μ`-almost
    -- everywhere, whose roots on the circle form a set of fewer than `n` points carrying `μ`.
    intro h
    refine .of_dotProduct_mulVec_pos (isHermitian_toeplitzSection_circleMoment μ n) fun x hx ↦
      lt_of_le_of_ne ((posSemidef_toeplitzSection_circleMoment μ n).dotProduct_mulVec_nonneg x)
        fun h0 ↦ ?_
    set P : ℂ[X] := ofFn n (star x)
    have hP : P ≠ 0 := fun hP ↦ hx <| by
      simpa using injective_ofFn n (hP.trans (map_zero (ofFn n)).symm)
    have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (ne_zero_of_ofFn_ne_zero hP)
    let s : Finset Circle :=
      P.roots.toFinset.preimage (fun z : Circle ↦ (z : ℂ)) Circle.coe_injective.injOn
    have hmem (z : Circle) : z ∈ s ↔ P.eval (z : ℂ) = 0 :=
      Finset.mem_preimage.trans <| by rw [Multiset.mem_toFinset, mem_roots hP, IsRoot.def]
    have hs : μ (↑s)ᶜ = 0 := by
      have hae := (star_dotProduct_toeplitzSection_circleMoment_mulVec_eq_zero_iff μ x).mp h0.symm
      refine measure_mono_null (fun z hz ↦ Set.mem_ofPred.mpr fun hzero ↦ ?_) (ae_iff.mp hae)
      rw [sum_mul_pow_eq_eval_ofFn] at hzero
      exact hz ((hmem z).mpr hzero)
    have hcard : s.card < n :=
      calc s.card ≤ P.roots.toFinset.card :=
            Finset.card_le_card_of_injOn (fun z : Circle ↦ (z : ℂ))
              (fun z hz ↦ by simpa [mem_roots hP] using (hmem z).mp hz)
              Circle.coe_injective.injOn
        _ ≤ Multiset.card P.roots := Multiset.toFinset_card_le _
        _ ≤ P.natDegree := card_roots' P
        _ < n := ofFn_natDegree_lt hn _
    exact (h s hs).not_gt hcard

end TauCeti
