/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.LatticeOverPairs.StandardLine
public import TauCeti.NumberTheory.NumberField.HermitianBundle.Degree.Line
import TauCeti.NumberTheory.NumberField.Minpoly
import TauCeti.NumberTheory.NumberField.WorkedExamples.Sqrt2.Units

/-!
# The covolume of the unit `1 + √2`

For an algebraic integer `θ` with minimal polynomial `X² - 2`, the element `1 + θ` generates
the whole integral line. Its Arakelov degree and its index bound are zero. The two Gram
determinants at the complex embeddings are `(1 + √2)²` and `(1 - √2)²`, so the smallest
covolume bound is strictly positive. This calculation also works in extensions of `ℚ(√2)`.
-/

public section

open NumberField Polynomial TauCeti.TwistedLattice
open scoped TensorProduct

namespace TauCeti.NumberField.Sqrt2

variable {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K}

/-- The squared norms of `1 + θ` in the trivial hermitian line take exactly two values. -/
theorem range_norm_sq_one_add (hmin : minpoly ℤ θ = X ^ 2 - 2) :
    (Set.range fun η : K →+* ℂ ↦
      ((HermitianMetric.trivial K).norm η (1 ⊗ₜ (1 + θ))) ^ 2) =
        {(1 + √2) ^ 2, (1 - √2) ^ 2} := by
  have he : (Set.range fun η : K →+* ℂ ↦ η (θ : K)) =
      {((√2 : ℝ) : ℂ), -((√2 : ℝ) : ℂ)} := by
    rw [Embeddings.range_eval_eq_rootSet_minpoly]
    ext z
    rw [mem_rootSet_of_ne (minpoly.ne_zero (IsIntegral.of_finite ℚ (θ : K))),
      RingOfIntegers.minpoly_rat_coe, hmin, aeval_map_algebraMap]
    have hsq : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    simp only [map_sub, map_pow, aeval_X, map_ofNat, sub_eq_zero, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    rw [← hsq, sq_eq_sq_iff_eq_or_eq_neg]
  let g : ℂ → ℝ := fun z ↦ ‖1 + z‖ ^ 2
  have hg (x : ℝ) : g x = (1 + x) ^ 2 := by
    rw [show g x = ‖((1 + x : ℝ) : ℂ)‖ ^ 2 by simp [g],
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp only [HermitianMetric.norm_trivial_tmul, map_add, map_one]
  change Set.range (g ∘ fun η : K →+* ℂ ↦ η (θ : K)) = _
  rw [Set.range_comp, he, Set.image_pair, hg, ← Complex.ofReal_neg, hg, sub_eq_add_neg]

/-- The largest of the two Gram determinants determines the sharp logarithmic bound. -/
theorem forall_norm_sq_one_add_le_iff (hmin : minpoly ℤ θ = X ^ 2 - 2) {c : ℝ} :
    (∀ η : K →+* ℂ, ((HermitianMetric.trivial K).norm η (1 ⊗ₜ (1 + θ))) ^ 2 ≤ Real.exp c) ↔
      2 * Real.log (1 + √2) ≤ c := by
  rw [← Set.forall_mem_range (p := fun y ↦ y ≤ Real.exp c), range_norm_sq_one_add hmin]
  have hle : (1 - √2) ^ 2 ≤ (1 + √2) ^ 2 := by nlinarith [Real.sqrt_nonneg 2]
  rw [Set.forall_mem_insert, Set.forall_mem_singleton, and_iff_left_of_imp hle.trans,
    ← Real.log_le_iff_le_exp (by positivity), Real.log_pow, Nat.cast_ofNat]

/-- The unit `1 + θ` generates the degree-zero integral line and has index at most zero.
Its exact covolume threshold is independent of the chosen embedding and excludes zero. -/
theorem one_add_degree_index_covolume (hmin : minpoly ℤ θ = X ^ 2 - 2) (f : K →+* ℂ) :
    Ideal.span ({1 + θ} : Set (𝓞 K)) = ⊤ ∧
    (HermitianMetric.trivial K).lineDegree = 0 ∧
    PrimePadicIso.IndexLe standardLine.integralVectors
      (fun _ : Unit ↦ f ((1 + θ : 𝓞 K) : K)) 0 ∧
    (∀ c : ℝ, standardLine.CovolumeLE (fun _ : Unit ↦ f ((1 + θ : 𝓞 K) : K)) c ↔
      2 * Real.log (1 + √2) ≤ c) ∧
    ¬ standardLine.CovolumeLE (fun _ : Unit ↦ f ((1 + θ : 𝓞 K) : K)) 0 := by
  have hc (c : ℝ) := (covolumeLE_standardLine_iff_forall_embedding f (1 + θ) (c := c)).trans
    (forall_norm_sq_one_add_le_iff hmin)
  refine ⟨Ideal.span_singleton_eq_top.mpr (isUnit_one_add hmin),
    HermitianMetric.lineDegree_trivial, indexLe_zero_standardLine_of_isIntegral
      ((1 + θ : 𝓞 K).isIntegral_coe.map f.toIntAlgHom), hc, ?_⟩
  rw [hc, not_le]
  exact mul_pos (by norm_num) (Real.log_pos (by norm_num))

end TauCeti.NumberField.Sqrt2
