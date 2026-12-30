/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.FourierType.Dimension
public import TauCeti.Analysis.Fourier.FourierType.Torus
import TauCeti.Analysis.Fourier.FourierType.Duality
import TauCeti.Analysis.Fourier.FourierType.Interpolation
import TauCeti.Analysis.Fourier.Torus.FourierCoeff
import TauCeti.Analysis.Normed.Lp.Finsupp
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Data.ENNReal.Holder
import TauCeti.Data.ENNReal.Operations
import TauCeti.MeasureTheory.Function.LpSeminorm.Count
import TauCeti.MeasureTheory.Function.LpSeminorm.DiscreteCount
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Optimal Fourier bounds

`TauCeti.fourierENorm X V p q` is the optimal bound for the Fourier transform
`Lᵖ(V; X) → L^q(V; X)`, with value infinity when no bounded extension exists. For finite
source exponent it is the operator norm of the unique extension agreeing with the Fourier
integral on `L¹ ∩ Lᵖ`. In particular every finite optimal bound is attained
(`TauCeti.fourierBound_toNNReal_fourierENorm`). For conjugate exponents, a complex Banach space and
its dual have the same optimal bound (`TauCeti.fourierENorm_strongDual`).

Interpolation with the `L¹ → L∞` bound lowers the exponent: for `1 ≤ a ≤ p ≤ ∞` with conjugate
exponents `a'` and `p'`, the optimal bounds satisfy `F_(a) ≤ F_(p) ^ (p' / a')`
(`TauCeti.fourierENorm_le_rpow_of_le`).

For conjugate exponents `1 ≤ p ≤ 2` and `q = p'`, write `F_d` for this optimal bound on
`ℝᵈ`. The dimension comparison is

`(p ^ (1 / p) / q ^ (1 / q)) ^ ((d - 1) / 2) F₁ ≤ F_d ≤ F₁ ^ d`.

The statements include spaces without Fourier type, using extended nonnegative constants,
and the zero fibre. The convention `∞ ^ (1 / ∞) = 1` is implemented by `toReal`.

## Torus and lattice

For a finite index type `d`, `TauCeti.torusENorm X d p q` is the optimal constant `F_{𝕋ᵈ}(X)` in
the Fourier coefficient bound `Lᵖ(𝕋ᵈ; X) → ℓ^q(ℤᵈ; X)`, and `TauCeti.latticeENorm X d p q` is the
optimal constant `F_{ℤᵈ}(X)` in the synthesis bound `ℓᵖ(ℤᵈ; X) → L^q(𝕋ᵈ; X)`. They are the infima
of the bounds `TauCeti.TorusBound` and `TauCeti.LatticeBound`, and every finite value is attained
(`TauCeti.torusENorm_le_iff`, `TauCeti.latticeENorm_le_iff`). For conjugate exponents `p` and `q`
and a complex Banach space `X`, the constants satisfy the following, also when they are infinite.

* Duality: `F_{ℤᵈ}(X⋆) = F_{𝕋ᵈ}(X)` (`TauCeti.latticeENorm_strongDual`) and
  `F_{𝕋ᵈ}(X⋆) = F_{ℤᵈ}(X)` (`TauCeti.torusENorm_strongDual`).
* Comparison with `ℝᵈ`: `F_d(X) ≤ F_{𝕋ᵈ}(X)` and `F_d(X) ≤ F_{ℤᵈ}(X)` for `p < ∞`
  (`TauCeti.fourierENorm_le_torusENorm`, `TauCeti.fourierENorm_le_latticeENorm`). For
  `1 < p < ∞` also `F_{𝕋ᵈ}(X) ≤ C_q^(-d/q) F_d(X)` and `F_{ℤᵈ}(X) ≤ C_q^(-d/q) F_d(X)`
  (`TauCeti.torusENorm_le_mul_fourierENorm`, `TauCeti.latticeENorm_le_mul_fourierENorm`), where
  `C_q` is the infimum `TauCeti.sincLower q` of the periodized `q`-th powers of `sinc`.
* At `p = q = 2` the factor `C_2` is one, so the three constants agree
  (`TauCeti.torusENorm_two_two`, `TauCeti.latticeENorm_two_two`), and so do the bounds themselves
  (`TauCeti.torusBound_two_two_iff_fourierBound`,
  `TauCeti.latticeBound_two_two_iff_fourierBound`).

Constant functions show that the torus and lattice constants of a nonzero space are at least one.
Hence they are equal to one for the scalar field and `1 ≤ p ≤ 2` (`TauCeti.torusENorm_complex`,
`TauCeti.latticeENorm_complex`), so the constant one in the Hausdorff–Young inequality on the torus
is optimal.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, §2.4 (Fourier type, its interpolation and dimension comparison, and the passage
  between `ℝᵈ`, the torus and the lattice).
-/

public noncomputable section

open MeasureTheory Module UnitAddTorus
open scoped ENNReal NNReal FourierTransform

namespace TauCeti

/-- The optimal Fourier bound at `(p, q)`, or infinity if no bounded extension of the
Fourier integral from `L¹ ∩ Lᵖ` exists. -/
def fourierENorm (X V : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] : ℝ≥0∞ :=
  ⨅ (A : ℝ≥0) (_ : FourierBound X V p q A), (A : ℝ≥0∞)

/-! ### The optimal constant on Euclidean space -/

section Euclidean

variable {X V W : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {A : ℝ≥0}

/-- The optimal bound is the infimum of all finite Fourier bounds. -/
theorem fourierENorm_def : fourierENorm X V p q =
    ⨅ (A : ℝ≥0) (_ : FourierBound X V p q A), (A : ℝ≥0∞) := (rfl)

/-- Every Fourier bound bounds the optimal constant. -/
theorem FourierBound.fourierENorm_le (h : FourierBound X V p q A) :
    fourierENorm X V p q ≤ A :=
  iInf_le_of_le A (iInf_le_of_le h le_rfl)

/-- For finite source exponent, the optimal constant is the operator norm of any bounded
extension agreeing with the Fourier integral on `L¹ ∩ Lᵖ`. -/
theorem fourierENorm_eq_nnnorm (hp : p ≠ ∞)
    {U : Lp X p (volume : Measure V) →L[ℂ] Lp X q (volume : Measure V)}
    (hU : ∀ f : Lp X p (volume : Measure V), Integrable (f : V → X) →
      (U f : V → X) =ᵐ[volume] 𝓕 (f : V → X)) :
    fourierENorm X V p q = ‖U‖₊ := by
  refine le_antisymm (FourierBound.intro U le_rfl hU).fourierENorm_le ?_
  refine le_iInf fun A => le_iInf fun hA => ?_
  obtain ⟨U', hA, hU'⟩ := fourierBound_iff.1 hA
  obtain rfl := eq_of_forall_ae_eq_fourier hp hU hU'
  exact ENNReal.coe_le_coe.2 (by exact_mod_cast hA)

/-- The optimal constant is finite exactly when some finite Fourier bound exists. -/
theorem fourierENorm_lt_top_iff :
    fourierENorm X V p q < ∞ ↔ ∃ A : ℝ≥0, FourierBound X V p q A := by
  simp [fourierENorm, iInf_lt_iff]

/-- For finite source exponent, a finite constant is a Fourier bound exactly when it bounds
the optimal constant. This includes attainment of the infimum. -/
theorem fourierENorm_le_iff (hp : p ≠ ∞) :
    fourierENorm X V p q ≤ A ↔ FourierBound X V p q A := by
  refine ⟨fun h => ?_, FourierBound.fourierENorm_le⟩
  obtain ⟨B, hB⟩ := fourierENorm_lt_top_iff.1 (h.trans_lt ENNReal.coe_lt_top)
  obtain ⟨U, _, hU⟩ := fourierBound_iff.1 hB
  rw [fourierENorm_eq_nnnorm hp hU] at h
  exact .intro U (by exact_mod_cast ENNReal.coe_le_coe.1 h) hU

/-- For finite source exponent, a finite optimal constant is itself a Fourier bound. -/
theorem fourierBound_toNNReal_fourierENorm (hp : p ≠ ∞) (h : fourierENorm X V p q ≠ ∞) :
    FourierBound X V p q (fourierENorm X V p q).toNNReal :=
  (fourierENorm_le_iff hp).1 (by rw [ENNReal.coe_toNNReal h])

/-- **Duality for the optimal Fourier constant.** For conjugate exponents `p < ∞` and `q`, a
complex Banach space `X` and its dual `X⋆` have the same optimal Fourier bound at `(p, q)`,
including when it is infinite. -/
@[simp]
theorem fourierENorm_strongDual [CompleteSpace X] [p.HolderConjugate q] (hp : p ≠ ∞) :
    fourierENorm (StrongDual ℂ X) V p q = fourierENorm X V p q := by
  simp only [fourierENorm_def, fourierBound_strongDual_iff hp]

/-- **Lowering the exponent of the optimal Fourier constant.** For `1 ≤ a ≤ p`, with `q`
conjugate to `p` and `r` conjugate to `a`, the optimal constants satisfy
`F_(a, r) ≤ F_(p, q) ^ (q / r)`, including when `F_(p, q)` is infinite. At `a = 1` the
exponent is zero and the bound is one. -/
theorem fourierENorm_le_rpow_of_le [CompleteSpace X] [p.HolderConjugate q] {a r : ℝ≥0∞}
    [Fact (1 ≤ a)] [Fact (1 ≤ r)] [a.HolderConjugate r] (hap : a ≤ p) :
    fourierENorm X V a r ≤ fourierENorm X V p q ^ (q.toReal / r.toReal) := by
  by_cases ha : a = 1
  · subst a
    obtain rfl : r = ∞ := ENNReal.HolderConjugate.unique 1 r ∞
    simpa using (fourierBound_one_top : FourierBound X V 1 ∞ 1).fourierENorm_le
  have ha1 : 1 < a := lt_of_le_of_ne Fact.out (Ne.symm ha)
  have hq : 0 < q.toReal := ENNReal.toReal_pos (ENNReal.HolderConjugate.pos q p).ne'
    ((ENNReal.HolderConjugate.lt_top_iff_one_lt q p).2 (ha1.trans_le hap)).ne
  have hr : 0 < r.toReal := ENNReal.toReal_pos (ENNReal.HolderConjugate.pos r a).ne'
    ((ENNReal.HolderConjugate.lt_top_iff_one_lt r a).2 ha1).ne
  have hqr := div_pos hq hr
  -- Each Fourier bound `A` at `(p, q)` gives the bound `A ^ (q / r)` at `(a, r)`.
  simp only [fourierENorm_def (p := p), ENNReal.iInf_rpow_of_pos hqr]
  refine le_iInf₂ fun A hA => ?_
  simpa [ENNReal.coe_rpow_of_nonneg _ hqr.le] using (hA.of_le hap (r := r)).fourierENorm_le

/-- The optimal Fourier constant depends only on the dimension of the domain. -/
theorem fourierENorm_congr_of_finrank_eq (h : finrank ℝ V = finrank ℝ W) :
    fourierENorm X V p q = fourierENorm X W p q := by
  simp only [fourierENorm_def, fourierBound_congr_of_finrank_eq h]

/-- Iterating the transform in each coordinate bounds the optimal constant in dimension
`dim W` by the `dim W`-th power of the optimal constant in dimension one. -/
theorem fourierENorm_le_pow_finrank [CompleteSpace X] (hV : finrank ℝ V = 1)
    (hpq : p ≤ q) (hp : p ≠ ∞) :
    fourierENorm X W p q ≤ fourierENorm X V p q ^ finrank ℝ W := by
  by_cases h : fourierENorm X V p q = ∞
  · by_cases hW : finrank ℝ W = 0
    · simpa [hW] using
        (fourierBound_of_finrank_eq_zero (X := X) (p := p) (q := q) hW).fourierENorm_le
    · simp [h, hW]
  · have hb' :=
      ((fourierBound_toNNReal_fourierENorm hp h).pow_finrank (W := W) hV hpq hp).fourierENorm_le
    simpa only [ENNReal.coe_pow, ENNReal.coe_toNNReal h] using hb'

/-- Tensoring with a scalar Gaussian bounds the optimal constant on a lower-dimensional
space in terms of the one on the larger space. -/
theorem fourierENorm_le_mul_of_finrank_le [CompleteSpace X] (hp : p ≠ ∞)
    (hVW : finrank ℝ V ≤ finrank ℝ W) :
    fourierENorm X V p q ≤ fourierENorm X W p q *
      ENNReal.ofReal ((q.toReal ^ (q⁻¹).toReal / p.toReal ^ (p⁻¹).toReal) ^
        (((finrank ℝ W - finrank ℝ V : ℕ) : ℝ) / 2)) := by
  by_cases h : fourierENorm X W p q = ∞
  · rw [h, ENNReal.top_mul (by
      exact ne_of_gt (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos
        (div_pos (ENNReal.toReal_rpow_inv_toReal_pos (zero_lt_one.trans_le Fact.out).ne')
          (ENNReal.toReal_rpow_inv_toReal_pos (zero_lt_one.trans_le Fact.out).ne')) _)))]
    exact le_top
  · have hb' :=
      ((fourierBound_toNNReal_fourierENorm hp h).of_finrank_le (V := V) hp hVW).fourierENorm_le
    simpa only [ENNReal.coe_mul, ENNReal.coe_toNNReal h, ENNReal.ofNNReal_toNNReal] using hb'

/-- The two-sided dimension comparison for optimal Fourier type constants, including when
the constants are infinite. The endpoint `p = 1`, `q = ∞` uses `∞ ^ (1 / ∞) = 1`. -/
theorem fourierENorm_euclideanSpace_dimension [CompleteSpace X] {d : ℕ} (hd : 0 < d)
    (hp : p ≤ 2) (hpq : p⁻¹ + q⁻¹ = 1) :
    ENNReal.ofReal ((p.toReal ^ (p⁻¹).toReal / q.toReal ^ (q⁻¹).toReal) ^
        (((d : ℝ) - 1) / 2)) * fourierENorm X (EuclideanSpace ℝ (Fin 1)) p q ≤
        fourierENorm X (EuclideanSpace ℝ (Fin d)) p q ∧
      fourierENorm X (EuclideanSpace ℝ (Fin d)) p q ≤
        fourierENorm X (EuclideanSpace ℝ (Fin 1)) p q ^ d := by
  have : p.HolderConjugate q := (ENNReal.holderTriple_iff p q 1).2 (by rwa [inv_one])
  have hp' : p ≠ ∞ := (hp.trans_lt ENNReal.ofNat_lt_top).ne
  set a := p.toReal ^ (p⁻¹).toReal
  set b := q.toReal ^ (q⁻¹).toReal
  have ha : 0 < a := ENNReal.toReal_rpow_inv_toReal_pos (zero_lt_one.trans_le Fact.out).ne'
  have hb : 0 < b := ENNReal.toReal_rpow_inv_toReal_pos (zero_lt_one.trans_le Fact.out).ne'
  set k := ((d : ℝ) - 1) / 2
  have hab : (a / b) ^ k * (b / a) ^ k = 1 := by
    rw [← Real.mul_rpow (div_nonneg ha.le hb.le) (div_nonneg hb.le ha.le)]
    rw [div_mul_div_cancel₀ hb.ne', div_self ha.ne', Real.one_rpow]
  have hcast : (((d - 1 : ℕ) : ℝ)) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hd.ne'), Nat.cast_one]
  have hlow := fourierENorm_le_mul_of_finrank_le (X := X) (p := p) (q := q)
    (V := EuclideanSpace ℝ (Fin 1)) (W := EuclideanSpace ℝ (Fin d)) hp' (by simp; omega)
  simp only [finrank_euclideanSpace_fin, hcast] at hlow
  refine ⟨?_, ?_⟩
  · calc ENNReal.ofReal ((a / b) ^ k) * fourierENorm X (EuclideanSpace ℝ (Fin 1)) p q
        ≤ ENNReal.ofReal ((a / b) ^ k) *
            (fourierENorm X (EuclideanSpace ℝ (Fin d)) p q * ENNReal.ofReal ((b / a) ^ k)) :=
          mul_le_mul_right hlow _
      _ = (ENNReal.ofReal ((a / b) ^ k) * ENNReal.ofReal ((b / a) ^ k)) *
            fourierENorm X (EuclideanSpace ℝ (Fin d)) p q := by ac_rfl
      _ = fourierENorm X (EuclideanSpace ℝ (Fin d)) p q := by
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (div_nonneg ha.le hb.le) _), hab,
            ENNReal.ofReal_one, one_mul]
  · simpa only [finrank_euclideanSpace_fin] using
      fourierENorm_le_pow_finrank (X := X) (p := p) (q := q)
      (V := EuclideanSpace ℝ (Fin 1)) (W := EuclideanSpace ℝ (Fin d)) (by simp)
      (hp.trans (ENNReal.HolderConjugate.two_le hp)) hp'

end Euclidean

/-- The optimal torus bound `F_{𝕋ᵈ}(X)` at `(p, q)`: the infimum of the constants `A` with
`‖f̂‖_{ℓ^q(ℤᵈ; X)} ≤ A ‖f‖_{Lᵖ(𝕋ᵈ; X)}` for all `f ∈ Lᵖ(𝕋ᵈ; X)`, or infinity if there is none. -/
def torusENorm (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] (d : Type*) [Fintype d]
    (p q : ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ (A : ℝ≥0) (_ : TorusBound X d p q A), (A : ℝ≥0∞)

/-- The optimal lattice bound `F_{ℤᵈ}(X)` at `(p, q)`: the infimum of the constants `A` with
`‖∑ₙ eₙ • c n‖_{L^q(𝕋ᵈ; X)} ≤ A ‖c‖_{ℓᵖ(ℤᵈ; X)}` for all finitely supported `c : ℤᵈ →₀ X`, or
infinity if there is none. -/
def latticeENorm (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] (d : Type*) [Fintype d]
    (p q : ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ (A : ℝ≥0) (_ : LatticeBound X d p q A), (A : ℝ≥0∞)

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {d : Type*} [Fintype d]
  {p q : ℝ≥0∞} {A : ℝ≥0}

/-! ### The optimal torus and lattice constants as infima -/

/-- The optimal torus bound is the infimum of all finite torus bounds. -/
theorem torusENorm_def : torusENorm X d p q =
    ⨅ (A : ℝ≥0) (_ : TorusBound X d p q A), (A : ℝ≥0∞) := (rfl)

/-- The optimal lattice bound is the infimum of all finite lattice bounds. -/
theorem latticeENorm_def : latticeENorm X d p q =
    ⨅ (A : ℝ≥0) (_ : LatticeBound X d p q A), (A : ℝ≥0∞) := (rfl)

/-- Every torus bound bounds the optimal constant. -/
theorem TorusBound.torusENorm_le (h : TorusBound X d p q A) : torusENorm X d p q ≤ A :=
  iInf₂_le A h

/-- Every lattice bound bounds the optimal constant. -/
theorem LatticeBound.latticeENorm_le (h : LatticeBound X d p q A) : latticeENorm X d p q ≤ A :=
  iInf₂_le A h

/-- The optimal torus bound is finite exactly when some finite torus bound exists. -/
theorem torusENorm_lt_top_iff : torusENorm X d p q < ∞ ↔ ∃ A : ℝ≥0, TorusBound X d p q A := by
  simp [torusENorm, iInf_lt_iff]

/-- The optimal lattice bound is finite exactly when some finite lattice bound exists. -/
theorem latticeENorm_lt_top_iff :
    latticeENorm X d p q < ∞ ↔ ∃ A : ℝ≥0, LatticeBound X d p q A := by
  simp [latticeENorm, iInf_lt_iff]

/-- A finite constant is a torus bound exactly when it bounds the optimal constant. This includes
attainment of the infimum. -/
theorem torusENorm_le_iff : torusENorm X d p q ≤ A ↔ TorusBound X d p q A := by
  refine ⟨fun h ↦ torusBound_iff.2 fun f hf ↦ ?_, TorusBound.torusENorm_le⟩
  rw [torusENorm_def, iInf_subtype'] at h
  exact ENNReal.le_mul_of_iInf_le h ENNReal.coe_ne_top hf.eLpNorm_ne_top
    fun B ↦ B.property.eLpNorm_mFourierCoeff_le hf

/-- A finite constant is a lattice bound exactly when it bounds the optimal constant. This includes
attainment of the infimum. -/
theorem latticeENorm_le_iff : latticeENorm X d p q ≤ A ↔ LatticeBound X d p q A := by
  refine ⟨fun h ↦ latticeBound_iff.2 fun c ↦ ?_, LatticeBound.latticeENorm_le⟩
  rw [latticeENorm_def, iInf_subtype'] at h
  exact ENNReal.le_mul_of_iInf_le h ENNReal.coe_ne_top
    (AEStronglyMeasurable.of_discrete.memLp_count_iff.2 (c.memℓp p)).eLpNorm_ne_top
    fun B ↦ B.property.eLpNorm_finsupp_sum_mFourier_smul_le c

/-- A finite optimal torus constant is itself a torus bound. -/
theorem torusBound_toNNReal_torusENorm (h : torusENorm X d p q ≠ ∞) :
    TorusBound X d p q (torusENorm X d p q).toNNReal :=
  torusENorm_le_iff.1 (ENNReal.coe_toNNReal h).ge

/-- A finite optimal lattice constant is itself a lattice bound. -/
theorem latticeBound_toNNReal_latticeENorm (h : latticeENorm X d p q ≠ ∞) :
    LatticeBound X d p q (latticeENorm X d p q).toNNReal :=
  latticeENorm_le_iff.1 (ENNReal.coe_toNNReal h).ge

/-! ### Duality between the torus and the lattice -/

/-- **Lattice–torus duality.** For conjugate exponents `p` and `q`, the optimal torus bound of the
dual `X⋆` of a complex normed space `X` is the optimal lattice bound of `X`:
`F_{𝕋ᵈ}(X⋆) = F_{ℤᵈ}(X)`. -/
@[simp]
theorem torusENorm_strongDual [p.HolderConjugate q] :
    torusENorm (StrongDual ℂ X) d p q = latticeENorm X d p q := by
  simp only [torusENorm_def, latticeENorm_def, latticeBound_iff_torusBound_strongDual]

/-- **Torus–lattice duality.** For conjugate exponents `p` and `q`, the optimal lattice bound of the
dual `X⋆` of a complex Banach space `X` is the optimal torus bound of `X`:
`F_{ℤᵈ}(X⋆) = F_{𝕋ᵈ}(X)`. -/
@[simp]
theorem latticeENorm_strongDual [CompleteSpace X] [p.HolderConjugate q] :
    latticeENorm (StrongDual ℂ X) d p q = torusENorm X d p q := by
  simp only [torusENorm_def, latticeENorm_def, latticeBound_strongDual_iff_torusBound]

/-! ### Comparison of the torus and the lattice with Euclidean space -/

section Comparison

variable [CompleteSpace X] [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]

/-- For conjugate exponents `p < ∞` and `q`, the optimal Fourier bound of a complex Banach space on
`ℝᵈ` is at most its optimal torus bound: `F_d(X) ≤ F_{𝕋ᵈ}(X)`. -/
theorem fourierENorm_le_torusENorm (hp : p ≠ ∞) :
    fourierENorm X (EuclideanSpace ℝ d) p q ≤ torusENorm X d p q :=
  le_iInf₂ fun _ hA ↦ (hA.fourierBound hp).fourierENorm_le

/-- For conjugate exponents `p < ∞` and `q`, the optimal Fourier bound of a complex Banach space on
`ℝᵈ` is at most its optimal lattice bound: `F_d(X) ≤ F_{ℤᵈ}(X)`. -/
theorem fourierENorm_le_latticeENorm (hp : p ≠ ∞) :
    fourierENorm X (EuclideanSpace ℝ d) p q ≤ latticeENorm X d p q :=
  le_iInf₂ fun _ hA ↦ (hA.fourierBound hp).fourierENorm_le

/-- For conjugate exponents `1 < p < ∞` and `q`, the optimal lattice bound of a complex Banach space
is at most `C_q^(-d/q)` times its optimal Fourier bound on `ℝᵈ`: `F_{ℤᵈ}(X) ≤ C_q^(-d/q) F_d(X)`.
Here `C_q > 0` is the infimum over a period of the periodized `q`-th powers of `sinc`
(`TauCeti.sincLower`). -/
theorem latticeENorm_le_mul_fourierENorm (hp : 1 < p) (hp_top : p ≠ ∞) :
    latticeENorm X d p q ≤
      ENNReal.ofReal (sincLower q.toReal ^ (-(Fintype.card d : ℝ) / q.toReal)) *
        fourierENorm X (EuclideanSpace ℝ d) p q := by
  have hq : 1 < q.toReal := by
    simpa using ENNReal.toReal_strict_mono
      ((ENNReal.HolderConjugate.ne_top_iff_ne_one q p).2 hp.ne')
      ((ENNReal.HolderConjugate.lt_top_iff_one_lt p q).1 hp_top.lt_top)
  have hC := ENNReal.ofReal_pos.2
    (Real.rpow_pos_of_pos (sincLower_pos hq) (-(Fintype.card d : ℝ) / q.toReal))
  simp only [fourierENorm_def, ENNReal.mul_iInf_of_ne hC.ne' ENNReal.ofReal_ne_top]
  refine le_iInf₂ fun A hA ↦ ?_
  simpa only [ENNReal.coe_mul, mul_comm, ENNReal.ofReal] using
    (hA.latticeBound hp hp_top).latticeENorm_le

/-- For conjugate exponents `1 < p < ∞` and `q`, the optimal torus bound of a complex Banach space
is at most `C_q^(-d/q)` times its optimal Fourier bound on `ℝᵈ`: `F_{𝕋ᵈ}(X) ≤ C_q^(-d/q) F_d(X)`.
Here `C_q > 0` is the infimum over a period of the periodized `q`-th powers of `sinc`
(`TauCeti.sincLower`). -/
theorem torusENorm_le_mul_fourierENorm (hp : 1 < p) (hp_top : p ≠ ∞) :
    torusENorm X d p q ≤
      ENNReal.ofReal (sincLower q.toReal ^ (-(Fintype.card d : ℝ) / q.toReal)) *
        fourierENorm X (EuclideanSpace ℝ d) p q := by
  rw [← latticeENorm_strongDual, ← fourierENorm_strongDual hp_top]
  exact latticeENorm_le_mul_fourierENorm hp hp_top

/-- At `p = q = 2` the optimal torus bound of a complex Banach space is its optimal Fourier bound on
`ℝᵈ`. -/
theorem torusENorm_two_two :
    torusENorm X d 2 2 = fourierENorm X (EuclideanSpace ℝ d) 2 2 := by
  refine le_antisymm ?_ (fourierENorm_le_torusENorm ENNReal.ofNat_ne_top)
  simpa using torusENorm_le_mul_fourierENorm (X := X) (d := d) (p := 2) (q := 2)
    ENNReal.one_lt_two ENNReal.ofNat_ne_top

/-- At `p = q = 2` the optimal lattice bound of a complex Banach space is its optimal Fourier bound
on `ℝᵈ`. -/
theorem latticeENorm_two_two :
    latticeENorm X d 2 2 = fourierENorm X (EuclideanSpace ℝ d) 2 2 := by
  refine le_antisymm ?_ (fourierENorm_le_latticeENorm ENNReal.ofNat_ne_top)
  simpa using latticeENorm_le_mul_fourierENorm (X := X) (d := d) (p := 2) (q := 2)
    ENNReal.one_lt_two ENNReal.ofNat_ne_top

/-- At `p = q = 2` the torus bounds of a complex Banach space are its Fourier bounds on `ℝᵈ`, with
the same constants. -/
theorem torusBound_two_two_iff_fourierBound :
    TorusBound X d 2 2 A ↔ FourierBound X (EuclideanSpace ℝ d) 2 2 A := by
  rw [← torusENorm_le_iff, torusENorm_two_two, fourierENorm_le_iff (p := 2) ENNReal.ofNat_ne_top]

/-- At `p = q = 2` the lattice bounds of a complex Banach space are its Fourier bounds on `ℝᵈ`, with
the same constants. -/
theorem latticeBound_two_two_iff_fourierBound :
    LatticeBound X d 2 2 A ↔ FourierBound X (EuclideanSpace ℝ d) 2 2 A := by
  rw [← latticeENorm_le_iff, latticeENorm_two_two,
    fourierENorm_le_iff (p := 2) ENNReal.ofNat_ne_top]

end Comparison

/-! ### The torus and lattice constants of a nonzero space are at least one -/

/-- The optimal torus bound of a nonzero complex Banach space is at least one when `q ≠ 0`: a
constant function `x` has the single nonzero Fourier coefficient `x`. -/
theorem one_le_torusENorm [CompleteSpace X] [Nontrivial X] (hq : q ≠ 0) :
    1 ≤ torusENorm X d p q := by
  refine le_iInf₂ fun A hA ↦ ?_
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  refine (ENNReal.mul_le_mul_iff_left (eNorm_ne_zero.2 hx) eNorm_ne_top).1 ?_
  calc 1 * ‖x‖ₑ = ‖mFourierCoeff (fun _ : UnitAddTorus d ↦ x) 0‖ₑ := by simp
    _ ≤ eLpNorm (mFourierCoeff fun _ : UnitAddTorus d ↦ x) q Measure.count :=
        eNorm_le_eLpNorm_count _ 0 hq
    _ ≤ A * eLpNorm (fun _ : UnitAddTorus d ↦ x) p volume :=
        hA.eLpNorm_mFourierCoeff_le (memLp_const x)
    _ ≤ A * ‖x‖ₑ := by
        gcongr
        simpa using eLpNorm_le_of_ae_eNorm_bound (p := p)
          (aestronglyMeasurable_const (μ := (volume : Measure (UnitAddTorus d))) (b := x))
          (ae_of_all _ fun _ ↦ le_rfl)

/-- The optimal lattice bound of a nonzero complex normed space is at least one when `q ≠ 0`: the
family with the single nonzero coefficient `x` at `0` synthesizes the constant function `x`. -/
theorem one_le_latticeENorm [Nontrivial X] (hq : q ≠ 0) : 1 ≤ latticeENorm X d p q := by
  refine le_iInf₂ fun A hA ↦ ?_
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  refine (ENNReal.mul_le_mul_iff_left (eNorm_ne_zero.2 hx) eNorm_ne_top).1 ?_
  calc 1 * ‖x‖ₑ = eLpNorm (fun t : UnitAddTorus d ↦
          (Finsupp.single (0 : d → ℤ) x).sum fun n y ↦ mFourier n t • y) q volume := by
        simp [mFourier_zero, eLpNorm_const x hq (NeZero.ne _)]
    _ ≤ A * eLpNorm (Finsupp.single (0 : d → ℤ) x) p Measure.count :=
        hA.eLpNorm_finsupp_sum_mFourier_smul_le _
    _ ≤ A * ‖x‖ₑ := by
        gcongr
        simpa only [Finsupp.set_indicator_singleton] using
          eLpNorm_count_indicator_singleton_le (fun _ : d → ℤ ↦ x) 0 p

/-- For conjugate exponents `1 ≤ p ≤ 2` and `q`, the optimal torus bound of the scalar field is
one: the constant in the Hausdorff–Young inequality on the torus is optimal. -/
@[simp]
theorem torusENorm_complex [p.HolderConjugate q] (hp : p ≤ 2) : torusENorm ℂ d p q = 1 :=
  le_antisymm (by simpa using (torusBound_complex (d := d) (q := q) hp).torusENorm_le)
    (one_le_torusENorm (ENNReal.HolderConjugate.ne_zero q p))

/-- For conjugate exponents `1 ≤ p ≤ 2` and `q`, the optimal lattice bound of the scalar field is
one. -/
@[simp]
theorem latticeENorm_complex [p.HolderConjugate q] (hp : p ≤ 2) : latticeENorm ℂ d p q = 1 :=
  le_antisymm (by simpa using (latticeBound_complex (d := d) (q := q) hp).latticeENorm_le)
    (one_le_latticeENorm (ENNReal.HolderConjugate.ne_zero q p))

end TauCeti
