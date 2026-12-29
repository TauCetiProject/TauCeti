/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.RademacherSum.OptimalConstant.Basic
public import TauCeti.Analysis.Normed.Module.TypeCotype.Basic
public import TauCeti.Analysis.Normed.Module.TypeCotype.Mask
public import TauCeti.Analysis.Normed.Order.Lattice.Complexification.Space
public import TauCeti.Probability.Distributions.Steinhaus.PhaseLaw
import TauCeti.Analysis.Normed.Module.TypeCotype.Mask.Cotype
import TauCeti.Analysis.Normed.Module.TypeCotype.Synthesis.Lattice
import TauCeti.Analysis.Normed.Order.Lattice.Power.Synthesis
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.IdentDistrib.Basic
import TauCeti.Probability.RandomSums.MomentBound.Complex
import TauCeti.Probability.RandomSums.Norm.Orthogonal

/-!
# The contraction property of Banach lattices of finite cotype

In a Banach lattice of finite cotype, multiplying the vectors of a double random sum
`∑ i, ∑ j, εᵢ ε'ⱼ • x (i, j)` entrywise by scalars of absolute value at most one increases its
moments by at most a constant factor. Write `κ(q, p) = bestSignConstant q p` for the optimal sign
constants and `c(q)` for the cotype constant of the lattice. For `1 ≤ p, q < ∞` the full mask
constant `αₚ`, and with it the triangular one, is at most `6 (κ(2, 1) κ(p, 2q))² q c(q)`.

* `TauCeti.TypeCotype.maskConst_rademacherMeasure_le_mul_cot`: the bound for real signs in a
  real Banach lattice;
* `TauCeti.LatticeComplexification.maskConst_phaseLaw_le_mul_cot`: the same bound for
  independent phases in a complex Banach lattice.

Conversely, boundedness of triangular truncation forces finite cotype in every normed space. Hence
for a Banach lattice the full mask constant is finite if and only if the triangular one is, and if
and only if the lattice has finite cotype:

* `TauCeti.TypeCotype.maskConst_rademacherMeasure_lt_top_iff_exists_cot_lt_top` for real signs;
* `TauCeti.LatticeComplexification.maskConst_phaseLaw_lt_top_iff_exists_cot_lt_top` for phases.

The proof compares a double sum with the square function `(∑ |x (i, j)|²)^(1/2)`, whose norm does
not increase under such multipliers. The scalar Khintchine inequality, applied in the row and the
column variable, passes to the lattice by the synthesis bounds of
`TauCeti.Analysis.Normed.Module.TypeCotype.Synthesis.Lattice` and
`TauCeti.Analysis.Normed.Order.Lattice.Power.Synthesis`. For complex lattices the comparison uses
real signs and complex multipliers, and rotating the rows and columns by independent phases gives
the result for phases.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Theorem 7.5.20, pp. 145–146.
-/

public section

open MeasureTheory MeasureTheory.Measure TauCeti.Probability
open scoped ENNReal NNReal

namespace TauCeti

namespace TypeCotype

section Scalar

variable {𝕜 E ι κ : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [Fintype ι] [Fintype κ] {η : Measure 𝕜} {r : ℝ≥0∞} {K : ℝ≥0}

/-- The double random norm as a synthesis norm of the products of row and column coefficients. -/
private theorem doubleNorm_eq_eLpNorm_sum (x : ι × κ → E) :
    doubleNorm η r x =
      eLpNorm (fun z : (ι → 𝕜) × (κ → 𝕜) ↦ ∑ ij, (z.1 ij.1 * z.2 ij.2) • x ij) r
        ((Measure.pi fun _ ↦ η).prod (Measure.pi fun _ ↦ η)) := by
  simp only [doubleNorm_def, Fintype.sum_prod_type]

/-- Entrywise multipliers of an array can be absorbed in the products of row and column
coefficients. -/
private theorem doubleNorm_smul_eq_eLpNorm_sum (x : ι × κ → E) (a : ι × κ → 𝕜) :
    doubleNorm η r (a • x) =
      eLpNorm (fun z : (ι → 𝕜) × (κ → 𝕜) ↦ ∑ ij, (z.1 ij.1 * z.2 ij.2 * a ij) • x ij) r
        ((Measure.pi fun _ ↦ η).prod (Measure.pi fun _ ↦ η)) := by
  simp only [doubleNorm_eq_eLpNorm_sum, Pi.smul_apply', smul_smul]

variable [IsProbabilityMeasure η]

/-- The products of row and column coefficients are integrable. -/
private theorem integrable_mul (hη : ∀ᵐ z ∂η, ‖z‖ = 1) (ij : ι × κ) :
    Integrable (fun z : (ι → 𝕜) × (κ → 𝕜) ↦ z.1 ij.1 * z.2 ij.2)
      ((Measure.pi fun _ ↦ η).prod (Measure.pi fun _ ↦ η)) := by
  refine .of_bound (by fun_prop) 1 ?_
  filter_upwards [quasiMeasurePreserving_fst.ae (Measure.ae_pi_of_ae fun _ : ι ↦ hη),
    quasiMeasurePreserving_snd.ae (Measure.ae_pi_of_ae fun _ : κ ↦ hη)] with z h₁ h₂
  simp [h₁ ij.1, h₂ ij.2]

/-- For a centered unimodular law, the double random norm of a scalar array at moment two is its
Euclidean norm. -/
private theorem doubleNorm_two_eq_ofReal_norm (hη : ∀ᵐ z ∂η, ‖z‖ = 1) (h0 : ∫ z, z ∂η = 0)
    (c : ι × κ → 𝕜) : doubleNorm η 2 c = ENNReal.ofReal ‖WithLp.toLp 2 c‖ := by
  have h1 : eLpNorm id 2 η = 1 := by
    rw [eLpNorm_congr_norm_ae (g := fun _ ↦ (1 : ℝ)) aestronglyMeasurable_id
      aestronglyMeasurable_const (by simpa using hη)]
    simp [eLpNorm_const _ two_ne_zero (IsProbabilityMeasure.ne_zero η)]
  rw [doubleNorm_two_eq (.of_bound aestronglyMeasurable_id 1 (hη.mono fun _ hz ↦ hz.le)) h0, h1,
    one_pow, one_mul]

/-- The scalar Khintchine upper bound for a double sum with multipliers in the unit ball. -/
private theorem eLpNorm_sum_mul_smul_le (hη : ∀ᵐ z ∂η, ‖z‖ = 1) (h0 : ∫ z, z ∂η = 0)
    (hK : MomentBound η 𝕜 r 2 K) {a : ι × κ → 𝕜} (ha : ∀ ij, ‖a ij‖ ≤ 1) (c : ι × κ → 𝕜) :
    eLpNorm (fun z : (ι → 𝕜) × (κ → 𝕜) ↦ ∑ ij, (z.1 ij.1 * z.2 ij.2 * a ij) • c ij) r
        ((Measure.pi fun _ ↦ η).prod (Measure.pi fun _ ↦ η)) ≤
      (K : ℝ≥0∞) ^ 2 * ENNReal.ofReal ‖WithLp.toLp 2 c‖ := by
  rw [← doubleNorm_smul_eq_eLpNorm_sum]
  refine (hK.doubleNorm_le_of_ae_norm_eq_one hη (a • c)).trans ?_
  rw [doubleNorm_two_eq_ofReal_norm hη h0]
  gcongr
  simp only [PiLp.norm_eq_of_L2]
  gcongr with ij
  simpa using mul_le_of_le_one_left (norm_nonneg _) (ha ij)

/-- The scalar Khintchine lower bound for a double sum. -/
private theorem ofReal_norm_toLp_le_eLpNorm_sum (hη : ∀ᵐ z ∂η, ‖z‖ = 1) (h0 : ∫ z, z ∂η = 0)
    (hK : MomentBound η 𝕜 2 1 K) (c : ι × κ → 𝕜) :
    ENNReal.ofReal ‖WithLp.toLp 2 c‖ ≤ ((K ^ 2 : ℝ≥0) : ℝ≥0∞) *
      eLpNorm (fun z : (ι → 𝕜) × (κ → 𝕜) ↦ ∑ ij, (z.1 ij.1 * z.2 ij.2) • c ij) 1
        ((Measure.pi fun _ ↦ η).prod (Measure.pi fun _ ↦ η)) := by
  rw [← doubleNorm_eq_eLpNorm_sum, ENNReal.coe_pow, ← doubleNorm_two_eq_ofReal_norm hη h0]
  exact hK.doubleNorm_le_of_ae_norm_eq_one hη c

end Scalar

section Constants

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] {q : ℝ}

/-- The concavity constant at `2q` and the hypercontractive constant from `2` to `2q` together
cost at most `6q`. -/
private theorem lorentzEmbeddingConstant_mul_sq_le (hq : 1 ≤ q) :
    ENNReal.ofReal (q ^ (1 / q) * lorentzEmbeddingConstant q (2 * q)) *
      ((√((2 * q - 1) / (2 - 1))).toNNReal : ℝ≥0∞) ^ 2 ≤ 6 * .ofReal q := by
  have hK : ((√((2 * q - 1) / (2 - 1))).toNNReal : ℝ≥0∞) ^ 2 = .ofReal (2 * q - 1) := by
    rw [ENNReal.ofNNReal_toNNReal, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
      Real.sq_sqrt (div_nonneg (by linarith) (by norm_num))]
    congr 1
    norm_num
  calc _ ≤ ENNReal.ofReal 3 * .ofReal (2 * q - 1) := by
        rw [hK]
        gcongr
        exact rpow_mul_lorentzEmbeddingConstant_le_three hq le_rfl
    _ = ENNReal.ofReal (3 * (2 * q - 1)) := (ENNReal.ofReal_mul (by norm_num)).symm
    _ ≤ ENNReal.ofReal (6 * q) := ENNReal.ofReal_le_ofReal (by linarith)
    _ = 6 * .ofReal q := by rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]

/-- The common final step for real and complex lattices. For each array `x`, the number `U` is the
norm of the square function, which controls the double random norms of all arrays `a • x` at the
moment `2q` and is controlled by that of `x` at moment one. -/
private theorem maskConst_full_le_of_forall_exists {η : Measure 𝕜} [IsProbabilityMeasure η]
    (hη : ∀ᵐ z ∂η, ‖z‖ = 1) {p : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) {C : ℝ≥0∞} {K K' : ℝ≥0}
    (hK' : MomentBound η E p (.ofReal (2 * q)) K')
    (h : ∀ (k : ℕ) (x : Fin k × Fin k → E), ∃ U : ℝ≥0∞,
      (∀ a : Fin k × Fin k → 𝕜, (∀ ij, ‖a ij‖ ≤ 1) →
        doubleNorm η (.ofReal (2 * q)) (a • x) ≤
          ENNReal.ofReal (q ^ (1 / q) * lorentzEmbeddingConstant q (2 * q)) * C * U *
            ((√((2 * q - 1) / (2 - 1))).toNNReal : ℝ≥0∞) ^ 2) ∧
      U ≤ ((K ^ 2 : ℝ≥0) : ℝ≥0∞) * doubleNorm η 1 x) :
    maskConst E .full η p ≤ 6 * ((K * K' : ℝ≥0) : ℝ≥0∞) ^ 2 * .ofReal q * C := by
  refine maskConst_le_of_forall fun k x a ha ↦ ?_
  obtain ⟨U, hU, hUx⟩ := h k x
  have hmono : doubleNorm η 1 x ≤ doubleNorm η p x := by
    rw [doubleNorm_def, doubleNorm_def]
    exact eLpNorm_le_eLpNorm_of_exponent_le hp
  calc doubleNorm η p (a • x)
      ≤ (K' : ℝ≥0∞) ^ 2 * doubleNorm η (.ofReal (2 * q)) (a • x) :=
        hK'.doubleNorm_le_of_ae_norm_eq_one hη _
    _ ≤ (K' : ℝ≥0∞) ^ 2 * (ENNReal.ofReal (q ^ (1 / q) * lorentzEmbeddingConstant q (2 * q)) *
          C * (((K ^ 2 : ℝ≥0) : ℝ≥0∞) * doubleNorm η p x) *
            ((√((2 * q - 1) / (2 - 1))).toNNReal : ℝ≥0∞) ^ 2) := by
        grw [hU a (Mask.allowed_full_iff.1 ha), hUx, hmono]
    _ = ENNReal.ofReal (q ^ (1 / q) * lorentzEmbeddingConstant q (2 * q)) *
          ((√((2 * q - 1) / (2 - 1))).toNNReal : ℝ≥0∞) ^ 2 *
            (((K * K' : ℝ≥0) : ℝ≥0∞) ^ 2 * C * doubleNorm η p x) := by
        push_cast
        ring
    _ ≤ 6 * .ofReal q * (((K * K' : ℝ≥0) : ℝ≥0∞) ^ 2 * C * doubleNorm η p x) := by
        grw [lorentzEmbeddingConstant_mul_sq_le hq]
    _ = 6 * ((K * K' : ℝ≥0) : ℝ≥0∞) ^ 2 * .ofReal q * C * doubleNorm η p x := by ring

/-- It suffices to prove the bound for finite cotype constants. -/
private theorem le_mul_cot_of_forall {ν : Measure 𝕜} {p : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) {T : ℝ≥0∞}
    (h : ∀ C : ℝ≥0, cot E ν (.ofReal q) (.ofReal q) ≤ C →
      T ≤ 6 * ((bestSignConstant 2 1 * bestSignConstant p (2 * q) : ℝ≥0) : ℝ≥0∞) ^ 2 *
        .ofReal q * C) :
    T ≤ 6 * ((bestSignConstant 2 1 * bestSignConstant p (2 * q) : ℝ≥0) : ℝ≥0∞) ^ 2 * .ofReal q *
      cot E ν (.ofReal q) (.ofReal q) := by
  rcases eq_or_ne (cot E ν (.ofReal q) (.ofReal q)) ∞ with hC | hC
  · have h₀ : 0 < bestSignConstant 2 1 * bestSignConstant p (2 * q) :=
      mul_pos (zero_lt_one.trans_le (one_le_bestSignConstant one_pos two_pos))
        (zero_lt_one.trans_le (one_le_bestSignConstant (by linarith) (by linarith)))
    rw [hC, ENNReal.mul_top (by positivity)]
    exact le_top
  · simpa only [ENNReal.coe_toNNReal hC] using h _ (ENNReal.coe_toNNReal hC).ge

/-- A finite cotype constant at an extended exponent is one at a real exponent at least one. -/
private theorem exists_cot_ofReal_lt_top {ν : Measure 𝕜}
    (h : ∃ q : ℝ≥0∞, 2 ≤ q ∧ q < ∞ ∧ cot E ν q q < ∞) :
    ∃ q : ℝ, 1 ≤ q ∧ cot E ν (.ofReal q) (.ofReal q) < ∞ := by
  obtain ⟨q, hq2, hq, hc⟩ := h
  refine ⟨q.toReal, ?_, by rwa [ENNReal.ofReal_toReal hq.ne]⟩
  simpa using ENNReal.toReal_mono hq.ne (one_le_two.trans hq2)

end Constants

section Real

variable {E : Type*} [NormedAddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [HasSolidNorm E] [NormedSpace ℝ E] [IsOrderedModule ℝ E] [CompleteSpace E]
  {M : Mask} {p q : ℝ}

/-- **Contraction of double random sums in real Banach lattices.** The full mask constant of a real
Banach lattice for real signs at the moment `1 ≤ p < ∞` is at most `6 (κ(2, 1) κ(p, 2q))² q` times
its cotype constant at any exponent `1 ≤ q < ∞`, where `κ(r, s) = bestSignConstant r s`. The same
holds for the triangular mask constant. -/
theorem maskConst_rademacherMeasure_le_mul_cot (hp : 1 ≤ p) (hq : 1 ≤ q) :
    maskConst E M rademacherMeasure (.ofReal p) ≤
      6 * ((bestSignConstant 2 1 * bestSignConstant p (2 * q) : ℝ≥0) : ℝ≥0∞) ^ 2 * .ofReal q *
        cot E rademacherMeasure (.ofReal q) (.ofReal q) := by
  have hη := isUnitLaw_rademacherMeasure.ae_norm_eq_one
  have h0 := integral_id_rademacherMeasure
  have h₁ : MomentBound rademacherMeasure ℝ (.ofReal (2 * q)) 2
      (√((2 * q - 1) / (2 - 1))).toNNReal := by
    simpa using momentBound_rademacherMeasure_sqrt (E := ℝ) one_lt_two (by linarith : 2 ≤ 2 * q)
  have h₂ : MomentBound rademacherMeasure ℝ 2 1 (bestSignConstant 2 1) := by
    simpa using momentBound_rademacherMeasure_bestSignConstant (E := ℝ) one_pos two_pos
  refine maskConst_le_maskConst_full.trans (le_mul_cot_of_forall hp hq fun C hC ↦ ?_)
  refine maskConst_full_le_of_forall_exists hη (by simpa using hp) hq
    (momentBound_rademacherMeasure_bestSignConstant (by linarith) (by linarith)) fun k x ↦ ?_
  obtain ⟨u, hu, -⟩ := existsUnique_latticePower 2 x
  refine ⟨‖u‖ₑ, fun a ha ↦ ?_, ?_⟩
  · rw [doubleNorm_smul_eq_eLpNorm_sum]
    exact hu.eLpNorm_sum_smul_le_of_cot_le one_le_two (hη.mono fun _ hz ↦ hz.le) hq (by linarith)
      hC (fun ij ↦ by fun_prop) (eLpNorm_sum_mul_smul_le hη h0 h₁ ha)
  · rw [doubleNorm_eq_eLpNorm_sum]
    exact hu.eNorm_le_mul_eLpNorm_one_sum_smul one_le_two (integrable_mul hη)
      (ofReal_norm_toLp_le_eLpNorm_sum hη h0 h₂)

/-- **The contraction property of real Banach lattices.** At any positive finite moment, the full
or triangular mask constant of a real Banach lattice for real signs is finite if and only if the
lattice has finite cotype. -/
theorem maskConst_rademacherMeasure_lt_top_iff_exists_cot_lt_top (hp : 0 < p) :
    maskConst E M rademacherMeasure (.ofReal p) < ∞ ↔
      ∃ q : ℝ≥0∞, 2 ≤ q ∧ q < ∞ ∧ cot E rademacherMeasure q q < ∞ := by
  refine ⟨fun h ↦ exists_cot_rademacherMeasure_lt_top_of_maskConst_lower_lt_top
    (s := .ofReal p) (by simpa using hp) (maskConst_lower_le.trans_lt h), fun h ↦ ?_⟩
  obtain ⟨q, hq, hc⟩ := exists_cot_ofReal_lt_top h
  exact (maskConst_rademacherMeasure_lt_top_iff hp one_pos).2
    ((maskConst_rademacherMeasure_le_mul_cot le_rfl hq).trans_lt
      (ENNReal.mul_lt_top (by finiteness) hc))

end Real

end TypeCotype

namespace LatticeComplexification

open TypeCotype

variable {E Z : Type*} [NormedAddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [HasSolidNorm E] [NormedSpace ℝ E] [IsOrderedModule ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z] {M : Mask} {p q : ℝ}

/-- Real signs, viewed as complex coefficients, have a law invariant under negation. -/
private theorem isNegInvariant_map_ofReal :
    (rademacherMeasure.map Complex.ofReal).IsNegInvariant := by
  have hm : Measurable (Complex.ofReal : ℝ → ℂ) := by fun_prop
  refine ProbabilityTheory.IdentDistrib.isNegInvariant_map ⟨by fun_prop, by fun_prop, ?_⟩
  have h : (fun x : ℝ ↦ -(x : ℂ)) = Complex.ofReal ∘ Neg.neg := by
    ext
    simp
  rw [h, ← Measure.map_map hm measurable_neg, Measure.map_neg_eq_self]

/-- **Contraction of double random sums in complex Banach lattices.** The full mask constant of a
complex Banach lattice for independent phases at the moment `1 ≤ p < ∞` is at most
`6 (κ(2, 1) κ(p, 2q))² q` times its cotype constant at any exponent `1 ≤ q < ∞`, with the optimal
constants `κ(r, s) = bestSignConstant r s` for real signs. The same holds for the triangular mask
constant. -/
theorem maskConst_phaseLaw_le_mul_cot (L : LatticeComplexification E Z)
    (hp : 1 ≤ p) (hq : 1 ≤ q) :
    maskConst Z M phaseLaw (.ofReal p) ≤
      6 * ((bestSignConstant 2 1 * bestSignConstant p (2 * q) : ℝ≥0) : ℝ≥0∞) ^ 2 * .ofReal q *
        cot Z phaseLaw (.ofReal q) (.ofReal q) := by
  -- Compare phases with real signs, viewed as complex coefficients.
  let η : Measure ℂ := rademacherMeasure.map Complex.ofReal
  have : IsProbabilityMeasure η := inferInstanceAs (IsProbabilityMeasure (rademacherMeasure.map _))
  have : η.IsNegInvariant := isNegInvariant_map_ofReal
  have hη : ∀ᵐ z ∂η, ‖z‖ = 1 := ae_norm_eq_one_map_ofReal_rademacherMeasure
  have h0 : ∫ z, z ∂η = 0 := by
    rw [integral_map (by fun_prop) (by fun_prop), integral_complex_ofReal,
      integral_id_rademacherMeasure, Complex.ofReal_zero]
  have h₁ : MomentBound η ℂ (.ofReal (2 * q)) 2 (√((2 * q - 1) / (2 - 1))).toNNReal := by
    refine momentBound_map_ofReal_iff.2 ?_
    simpa using momentBound_rademacherMeasure_sqrt (E := ℂ) one_lt_two (by linarith : 2 ≤ 2 * q)
  have h₂ : MomentBound η ℂ 2 1 (bestSignConstant 2 1) := by
    refine momentBound_map_ofReal_iff.2 ?_
    simpa using momentBound_rademacherMeasure_bestSignConstant (E := ℂ) one_pos two_pos
  refine maskConst_le_maskConst_full.trans (le_mul_cot_of_forall hp hq fun C hC ↦ ?_)
  refine (maskConst_le_maskConst_of_symmetricLaw isUnitLaw_phaseLaw.symmetricLaw hη).trans ?_
  refine maskConst_full_le_of_forall_exists hη (by simpa using hp) hq
    (momentBound_map_ofReal_iff.2 <|
      momentBound_rademacherMeasure_bestSignConstant (by linarith) (by linarith)) fun k x ↦ ?_
  obtain ⟨u, hu, -⟩ := existsUnique_latticePower 2 fun ij ↦ L.modulus (x ij)
  refine ⟨‖u‖ₑ, fun a ha ↦ ?_, ?_⟩
  · rw [doubleNorm_smul_eq_eLpNorm_sum]
    exact L.eLpNorm_sum_smul_le_of_cot_le hu one_le_two
      (isUnitLaw_phaseLaw.ae_norm_eq_one.mono fun _ hz ↦ hz.le) hq (by linarith) hC
      (fun ij ↦ by fun_prop) (eLpNorm_sum_mul_smul_le hη h0 h₁ ha)
  · rw [doubleNorm_eq_eLpNorm_sum]
    exact L.eNorm_le_mul_eLpNorm_one_sum_smul hu one_le_two (integrable_mul hη)
      (ofReal_norm_toLp_le_eLpNorm_sum hη h0 h₂)

/-- **The contraction property of complex Banach lattices.** At any positive finite moment, the
full or triangular mask constant of a complex Banach lattice for independent phases is finite if
and only if the lattice has finite cotype. -/
theorem maskConst_phaseLaw_lt_top_iff_exists_cot_lt_top (L : LatticeComplexification E Z)
    (hp : 0 < p) :
    maskConst Z M phaseLaw (.ofReal p) < ∞ ↔
      ∃ q : ℝ≥0∞, 2 ≤ q ∧ q < ∞ ∧ cot Z phaseLaw q q < ∞ := by
  refine ⟨fun h ↦ exists_cot_phaseLaw_lt_top_of_maskConst_lower_lt_top
    (s := .ofReal p) (by simpa using hp) (maskConst_lower_le.trans_lt h), fun h ↦ ?_⟩
  obtain ⟨q, hq, hc⟩ := exists_cot_ofReal_lt_top h
  exact (maskConst_lt_top_iff_of_isUnitLaw_or_isStandardGaussianLaw
    (.inl isUnitLaw_phaseLaw) hp one_pos).2
      ((L.maskConst_phaseLaw_le_mul_cot le_rfl hq).trans_lt
        (ENNReal.mul_lt_top (by finiteness) hc))

end LatticeComplexification

end TauCeti
