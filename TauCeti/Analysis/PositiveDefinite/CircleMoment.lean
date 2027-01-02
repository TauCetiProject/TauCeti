/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PositiveDefinite.Toeplitz
public import TauCeti.MeasureTheory.Group.Circle
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.MeasureTheory.Measure.Support
import TauCeti.Algebra.Polynomial.OfFn
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Vandermonde
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.MeasureTheory.Measure.Real
import TauCeti.MeasureTheory.Measure.Support
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Moment sequences on the circle and their Toeplitz sections

The moment sequence of a measure `μ` on the unit circle is `μ.circleMoment k = ∫ zᵏ dμ(z)` for
`k : ℤ`. For a finite measure, the quadratic form of the Toeplitz section of size `n` of the
moments is the integral of a squared modulus,
`∑ⱼ ∑ₖ conj(xⱼ) xₖ μ.circleMoment (j - k) = ∫ |∑ⱼ conj(xⱼ) zʲ|² dμ(z)`,
because `z⁻¹ = conj z` on the circle. Hence every such section is positive semidefinite, and its
null vectors are the conjugates of the coefficient vectors of the polynomials of degree less than
`n` that vanish `μ`-almost everywhere. Since a nonzero polynomial has finitely many roots, the
section is positive definite exactly when no set of fewer than `n` points carries `μ`.

A vector lies in the kernel of the section exactly when that polynomial vanishes on the support
of `μ`, so the kernel is that of the rectangular Vandermonde matrix of the conjugated support
points, and the section of size `n` has rank `min n |supp μ|`. For the atomic measure
`∑_{z ∈ s} w z δ_z` with weights positive on `s`, whose moments are `k ↦ ∑_{z ∈ s} w z zᵏ`, the
section of size `n` therefore has rank `min n |s|`.

The kernel, support-rank and atomic-rank results follow the formal organization of their Hankel
analogues `TauCeti.RepresentsUpTo.hankelMatrix_mulVec_eq_zero_iff`,
`TauCeti.RepresentsUpTo.rank_hankelMatrix_eq_min` and `TauCeti.rank_hankelMatrix_sum_mul_pow`
for moment sequences on the real line.

## Main results

* `MeasureTheory.Measure.star_dotProduct_toeplitzSection_circleMoment_mulVec`: the quadratic form
  of a Toeplitz section of the moments as the integral of a squared modulus.
* `MeasureTheory.Measure.posSemidef_toeplitzSection_circleMoment`: every Toeplitz section of the
  moments of a finite measure is positive semidefinite.
* `MeasureTheory.Measure.posDef_toeplitzSection_circleMoment_iff`: the section of size `n` is
  positive definite exactly when every finite set carrying `μ` has at least `n` points.
* `MeasureTheory.Measure.toeplitzSection_circleMoment_mulVec_eq_zero_iff`: the kernel of a section
  consists of the vectors whose polynomial vanishes on the support.
* `MeasureTheory.Measure.rank_toeplitzSection_circleMoment`: the section of size `n` has rank
  `min n |supp μ|`.
* `MeasureTheory.Measure.circleMoment_zero_measure`: all moments of the zero measure vanish.
* `MeasureTheory.Measure.circleMoment_add_measure`: the moments of a sum of two finite measures.
* `MeasureTheory.Measure.circleMoment_smul_measure` and
  `MeasureTheory.Measure.circleMoment_smul_nnreal_measure`: the moments of a multiple of a measure.
* `MeasureTheory.Measure.circleMoment_normalizedCircleArcLength`: the moments of normalized arc
  length.
* `MeasureTheory.Measure.circleMoment_finsetSum_smul_dirac`: the moments of `∑_{z ∈ s} w z δ_z`.
* `TauCeti.rank_toeplitzSection_sum_mul_zpow`: the section of size `n` of
  `k ↦ ∑_{z ∈ s} w z zᵏ`, with weights positive on `s`, has rank `min n |s|`.
-/

public section

noncomputable section

open MeasureTheory Polynomial ComplexConjugate TauCeti
open scoped ComplexOrder ENNReal Matrix NNReal

namespace MeasureTheory.Measure

/-- The moment sequence `k ↦ ∫ zᵏ dμ(z)`, `k : ℤ`, of a measure `μ` on the unit circle. -/
def circleMoment (μ : Measure Circle) (k : ℤ) : ℂ :=
  ∫ z : Circle, (z : ℂ) ^ k ∂μ

/-- The defining formula of `MeasureTheory.Measure.circleMoment`. -/
theorem circleMoment_def (μ : Measure Circle) (k : ℤ) :
    circleMoment μ k = ∫ z : Circle, (z : ℂ) ^ k ∂μ := (rfl)

/-- The moment of order `0` is the real-valued total mass `μ.real Set.univ`: the total mass for a
finite measure, and `0` for an infinite one. -/
@[simp]
theorem circleMoment_zero (μ : Measure Circle) : circleMoment μ 0 = μ.real Set.univ := by
  simp [circleMoment_def]

/-- All moments of the zero measure vanish. -/
@[simp]
theorem circleMoment_zero_measure (k : ℤ) : circleMoment (0 : Measure Circle) k = 0 := by
  simp [circleMoment_def]

/-- The moments of `μ + ν` are the sums of the moments, for finite measures. -/
@[simp]
theorem circleMoment_add_measure (μ ν : Measure Circle) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (k : ℤ) :
    circleMoment (μ + ν) k = circleMoment μ k + circleMoment ν k := by
  have hcont : Continuous fun z : Circle ↦ (z : ℂ) ^ k :=
    Continuous.zpow₀ (by fun_prop) k fun z ↦ .inl (Circle.coe_ne_zero z)
  have hint (ρ : Measure Circle) [IsFiniteMeasure ρ] :
      Integrable (fun z : Circle ↦ (z : ℂ) ^ k) ρ :=
    hcont.integrable_of_hasCompactSupport (.of_compactSpace _)
  simp only [circleMoment_def, integral_add_measure (hint μ) (hint ν)]

/-- The moments of `c • μ` are those of `μ` times `c`, read as `0` for `c = ∞`. -/
@[simp]
theorem circleMoment_smul_measure (c : ℝ≥0∞) (μ : Measure Circle) (k : ℤ) :
    circleMoment (c • μ) k = c.toReal * circleMoment μ k := by
  rw [circleMoment_def, integral_smul_measure, Complex.real_smul, circleMoment_def]

/-- Scaling a measure by a nonnegative real scales each moment by the same factor. -/
@[simp]
theorem circleMoment_smul_nnreal_measure (c : ℝ≥0) (μ : Measure Circle) (k : ℤ) :
    circleMoment (c • μ) k = c * circleMoment μ k := by
  rw [ENNReal.smul_def, circleMoment_smul_measure]
  simp

/-- The moments of a measure that is not finite vanish: no power of `z` is integrable for it,
and the Bochner integral of a nonintegrable function is `0`. -/
theorem circleMoment_eq_zero_of_not_isFiniteMeasure {μ : Measure Circle}
    (hμ : ¬IsFiniteMeasure μ) (k : ℤ) : circleMoment μ k = 0 := by
  refine integral_undef fun hint ↦ hμ ?_
  have h := hint.norm
  simp only [norm_zpow, Circle.norm_coe, one_zpow, integrable_const_iff] at h
  exact h.resolve_left one_ne_zero

/-- If the total mass of a measure is `0` as a real number, so that the measure is `0` or infinite,
then all its moments vanish. -/
theorem circleMoment_eq_zero_of_measureReal_univ_eq_zero {μ : Measure Circle}
    (hμ : μ.real Set.univ = 0) (k : ℤ) : circleMoment μ k = 0 := by
  rcases eq_zero_or_not_isFiniteMeasure_of_measureReal_univ_eq_zero hμ with rfl | hfin
  · exact circleMoment_zero_measure k
  · exact circleMoment_eq_zero_of_not_isFiniteMeasure hfin k

/-- Moments of opposite orders are complex conjugate, since `z⁻¹ = conj z` on the circle. -/
@[simp]
theorem circleMoment_neg (μ : Measure Circle) (k : ℤ) :
    circleMoment μ (-k) = conj (circleMoment μ k) := by
  rw [circleMoment_def, circleMoment_def, ← integral_conj]
  congr 1 with z
  rw [map_zpow₀, ← Circle.coe_inv_eq_conj, Circle.coe_inv, inv_zpow, zpow_neg]

/-- The Toeplitz sections of a moment sequence on the circle are Hermitian. -/
theorem isHermitian_toeplitzSection_circleMoment (μ : Measure Circle) (n : ℕ) :
    (toeplitzSection (circleMoment μ) n).IsHermitian :=
  isHermitian_toeplitzSection fun k _ ↦ circleMoment_neg μ k

/-- The quadratic form of the Toeplitz section of size `n` of the moments of a finite measure `μ`
on the circle is `∫ |∑ⱼ conj(xⱼ) zʲ|² dμ(z)`. -/
theorem star_dotProduct_toeplitzSection_circleMoment_mulVec (μ : Measure Circle)
    [IsFiniteMeasure μ] {n : ℕ} (x : Fin n → ℂ) :
    star x ⬝ᵥ toeplitzSection (circleMoment μ) n *ᵥ x =
      ((∫ z : Circle, ‖∑ j, star (x j) * (z : ℂ) ^ (j : ℕ)‖ ^ 2 ∂μ : ℝ) : ℂ) := by
  have hpt (z : Circle) : ((‖∑ j, star (x j) * (z : ℂ) ^ (j : ℕ)‖ ^ 2 : ℝ) : ℂ) =
      ∑ j : Fin n, ∑ k : Fin n, star (x j) * ((z : ℂ) ^ ((j : ℤ) - (k : ℤ)) * x k) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', _root_.map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    -- On the circle `z⁻¹ = conj z`, so `z ^ (j - k) = z ^ j * conj z ^ k`.
    simp [← Circle.coe_zpow, zpow_sub, ← Circle.coe_inv_eq_conj]
    ring
  have hint (j k : Fin n) :
      Integrable (fun z : Circle ↦ star (x j) * ((z : ℂ) ^ ((j : ℤ) - (k : ℤ)) * x k)) μ :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop (disch := simp))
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
    have hev : (ofFn n (toFn n P)).eval (z : ℂ) = 0 := by
      rw [hP, eval_prod]
      exact Finset.prod_eq_zero hzs (by simp)
    simpa only [eval_ofFn, Pi.star_apply, star_star] using hev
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
      refine hz ((hmem z).mpr ?_)
      simpa only [P, eval_ofFn, Pi.star_apply] using hzero
    have hcard : s.card < n :=
      calc s.card ≤ P.roots.toFinset.card :=
            Finset.card_le_card_of_injOn (fun z : Circle ↦ (z : ℂ))
              (fun z hz ↦ by simpa [mem_roots hP] using (hmem z).mp hz)
              Circle.coe_injective.injOn
        _ ≤ Multiset.card P.roots := Multiset.toFinset_card_le _
        _ ≤ P.natDegree := card_roots' P
        _ < n := ofFn_natDegree_lt hn _
    exact (h s hs).not_gt hcard

/-- A vector `x` lies in the kernel of the Toeplitz section of size `n` of the moments of a finite
measure `μ` on the circle exactly when the polynomial `∑ⱼ conj(xⱼ) zʲ` vanishes on the support
of `μ`. -/
theorem toeplitzSection_circleMoment_mulVec_eq_zero_iff (μ : Measure Circle) [IsFiniteMeasure μ]
    {n : ℕ} (x : Fin n → ℂ) :
    toeplitzSection (circleMoment μ) n *ᵥ x = 0 ↔
      ∀ z ∈ μ.support, ∑ j, star (x j) * (z : ℂ) ^ (j : ℕ) = 0 := by
  rw [← (posSemidef_toeplitzSection_circleMoment μ n).dotProduct_mulVec_zero_iff,
    star_dotProduct_toeplitzSection_circleMoment_mulVec_eq_zero_iff]
  exact ae_eq_iff_eqOn_support (g := fun _ ↦ 0) μ (by fun_prop) continuous_const

/-- **The rank of a Toeplitz section of a moment sequence.** The Toeplitz section of size `n` of
the moments of a finite measure `μ` on the circle has rank `min n |supp μ|`, where `|supp μ|` is
the cardinality of the support in `ℕ∞`. In particular every section has full rank when the
support is infinite. -/
theorem rank_toeplitzSection_circleMoment (μ : Measure Circle) [IsFiniteMeasure μ] (n : ℕ) :
    ((toeplitzSection (circleMoment μ) n).rank : ℕ∞) = min (n : ℕ∞) μ.support.encard := by
  -- the section has the kernel of the Vandermonde matrix of the conjugated support points
  set T := toeplitzSection (circleMoment μ) n
  set V := Matrix.rectVandermonde (fun z : μ.support ↦ conj ((z : Circle) : ℂ)) 1 n
  have hker : T.mulVecLin.ker = V.mulVecLin.ker := by
    ext x
    simp only [T, LinearMap.mem_ker, Matrix.mulVecLin_apply,
      toeplitzSection_circleMoment_mulVec_eq_zero_iff]
    simp only [V, funext_iff, Matrix.rectVandermonde_one_mulVec, Subtype.forall, Pi.zero_apply]
    refine forall₂_congr fun z _ ↦ ?_
    rw [← (starRingEnd ℂ).injective.eq_iff]
    simp [mul_comm]
  rw [Matrix.rank_eq_of_ker_mulVecLin_eq hker, Matrix.rank_rectVandermonde_one
    (v := fun z : μ.support ↦ conj ((z : Circle) : ℂ))
    ((starRingEnd ℂ).injective.comp (Circle.coe_injective.comp Subtype.val_injective)),
    ENat.card_coe_set_eq]

/-- The moments of a Dirac mass at `z` are the powers of `z`. -/
@[simp]
theorem circleMoment_dirac (z : Circle) (k : ℤ) : circleMoment (dirac z) k = (z : ℂ) ^ k := by
  simp [circleMoment_def]

/-- The moments of normalized arc length are `1` in order `0` and `0` in every other order. -/
@[simp]
theorem circleMoment_normalizedCircleArcLength (k : ℤ) :
    normalizedCircleArcLength.circleMoment k = if k = 0 then 1 else 0 := by
  have h := integral_circleDensityMeasure (φ := 1) aestronglyMeasurable_const
    (fun _ _ ↦ zero_le_one) fun z : ℂ ↦ z ^ k
  have h' := circleAverage_sub_zpow (c := 0) (R := 1) k
  simp only [sub_zero] at h'
  simpa [circleMoment_def, circleDensityMeasure_one, h'] using h

/-- The moments of the atomic measure `∑_{z ∈ s} w z δ_z`, with weights nonnegative on `s`, are
`k ↦ ∑_{z ∈ s} w z zᵏ`. -/
theorem circleMoment_finsetSum_smul_dirac (s : Finset Circle) {w : Circle → ℝ}
    (hw : ∀ z ∈ s, 0 ≤ w z) (k : ℤ) :
    circleMoment (∑ z ∈ s, ENNReal.ofReal (w z) • dirac z) k =
      ∑ z ∈ s, (w z : ℂ) * (z : ℂ) ^ k := by
  rw [circleMoment_def, integral_finsetSum_measure fun z _ ↦
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  rw [integral_smul_measure, ← circleMoment_def, circleMoment_dirac,
    ENNReal.toReal_ofReal (hw z hz), Complex.real_smul]

end MeasureTheory.Measure

namespace TauCeti

open MeasureTheory.Measure in
/-- **The ranks of an atomic moment sequence.** If the weights `w` are positive on the finite set
`s` of points of the circle, the Toeplitz section of size `n` of the moment sequence
`k ↦ ∑_{z ∈ s} w z zᵏ` of `∑_{z ∈ s} w z δ_z` has rank `min n |s|`. -/
theorem rank_toeplitzSection_sum_mul_zpow {s : Finset Circle} {w : Circle → ℝ}
    (hw : ∀ z ∈ s, 0 < w z) (n : ℕ) :
    (toeplitzSection (fun k ↦ ∑ z ∈ s, (w z : ℂ) * (z : ℂ) ^ k) n).rank = min n s.card := by
  have (z : Circle) : IsFiniteMeasure (ENNReal.ofReal (w z) • dirac z) :=
    (dirac z).smul_finite ENNReal.ofReal_ne_top
  have hrank := rank_toeplitzSection_circleMoment (∑ z ∈ s, ENNReal.ofReal (w z) • dirac z) n
  rw [support_finset_sum_smul_dirac s fun z hz ↦ (ENNReal.ofReal_pos.mpr (hw z hz)).ne',
    Set.encard_coe_eq_coe_finsetCard] at hrank
  rw [← funext (circleMoment_finsetSum_smul_dirac s fun z hz ↦ (hw z hz).le)]
  exact_mod_cast hrank.trans (Nat.mono_cast.map_min (a := n) (b := s.card)).symm

end TauCeti
