/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.LatticeOverPairs.StandardLine.Hermitian
public import TauCeti.NumberTheory.NumberField.HermitianBundle.Degree.Line
import TauCeti.Algebra.Polynomial.XPow.SubC
import TauCeti.NumberTheory.NumberField.Minpoly
import TauCeti.NumberTheory.NumberField.WorkedExamples.Sqrt2.Units

/-!
# The covolume of the unit `1 + √2`

For an algebraic integer `θ` with minimal polynomial `X² - 2`, `Sqrt2.isUnit_one_add` shows
that `1 + θ` generates the integral line. The trivial hermitian line has degree zero by
`HermitianMetric.lineDegree_trivial`, and the singleton family has index at most zero.
By `NumberField.Embeddings.range_eval_eq_rootSet_minpoly`, the Gram determinants take exactly
two distinct values, `(1 + √2)²` and `(1 - √2)²`, even in extensions of `ℚ(√2)`.
The sharp covolume bound is `2 log(1 + √2)`.
-/

public section

open NumberField Polynomial TauCeti.TwistedLattice
open scoped TensorProduct

namespace TauCeti.NumberField.Sqrt2

variable {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K}

/-- The images of an integral root of `X² - 2` under all complex embeddings are `±√2`. -/
theorem range_embedding_of_minpoly_eq_X_sq_sub_two (hmin : minpoly ℤ θ = X ^ 2 - 2) :
    (Set.range fun η : K →+* ℂ ↦ η (θ : K)) = {((√2 : ℝ) : ℂ), -((√2 : ℝ) : ℂ)} := by
  rw [Embeddings.range_eval_eq_rootSet_minpoly, RingOfIntegers.minpoly_rat_coe,
    rootSet_map, hmin]
  ext z
  have hs : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [← C_ofNat, mem_rootSet_X_pow_sub_C two_ne_zero]
  simp only [map_ofNat, Set.mem_insert_iff, Set.mem_singleton_iff]
  rw [← hs, sq_eq_sq_iff_eq_or_eq_neg]

/-- The squared norms of `1 + θ` in the trivial hermitian line take exactly two values. -/
theorem range_norm_sq_one_add (hmin : minpoly ℤ θ = X ^ 2 - 2) :
    (Set.range fun η : K →+* ℂ ↦
      ((HermitianMetric.trivial K).norm η (1 ⊗ₜ (1 + θ))) ^ 2) =
        {(1 + √2) ^ 2, (1 - √2) ^ 2} := by
  have hg (x : ℝ) : ‖1 + (x : ℂ)‖ ^ 2 = (1 + x) ^ 2 := by
    simp only [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs,
      sq_abs]
  simp only [HermitianMetric.norm_trivial_tmul, map_add, map_one]
  rw [Set.range_comp' (fun z : ℂ ↦ ‖1 + z‖ ^ 2) (fun η : K →+* ℂ ↦ η (θ : K)),
    range_embedding_of_minpoly_eq_X_sq_sub_two hmin, Set.image_pair, hg, ← Complex.ofReal_neg,
    hg, sub_eq_add_neg]

/-- The Gram determinants are all at most `exp c` exactly when `2 log(1 + √2) ≤ c`. -/
theorem forall_norm_sq_one_add_le_iff (hmin : minpoly ℤ θ = X ^ 2 - 2) {c : ℝ} :
    (∀ η : K →+* ℂ, ((HermitianMetric.trivial K).norm η (1 ⊗ₜ (1 + θ))) ^ 2 ≤ Real.exp c) ↔
      2 * Real.log (1 + √2) ≤ c := by
  rw [← Set.forall_mem_range (p := fun y ↦ y ≤ Real.exp c), range_norm_sq_one_add hmin]
  have hle : (1 - √2) ^ 2 ≤ (1 + √2) ^ 2 := by nlinarith [Real.sqrt_nonneg 2]
  simp only [Set.forall_mem_insert, Set.forall_mem_singleton, and_iff_left_of_imp hle.trans]
  rw [← Real.log_le_iff_le_exp (by positivity), Real.log_pow, Nat.cast_ofNat]

/-- The sharp covolume threshold of the singleton `1 + θ` is `2 log(1 + √2)`. -/
theorem covolumeLE_one_add_iff (hmin : minpoly ℤ θ = X ^ 2 - 2) (f : K →+* ℂ) {c : ℝ} :
    standardLine.CovolumeLE (fun _ : Unit ↦ f ((1 + θ : 𝓞 K) : K)) c ↔
      2 * Real.log (1 + √2) ≤ c :=
  (covolumeLE_standardLine_iff_forall_norm_trivial f (1 + θ)).trans
    (forall_norm_sq_one_add_le_iff hmin)

/-- The singleton generates the degree-zero integral line and has index at most zero,
while its covolume exceeds the zero bound. -/
theorem indexLe_zero_and_not_covolumeLE_zero_one_add (hmin : minpoly ℤ θ = X ^ 2 - 2)
    (f : K →+* ℂ) :
    Ideal.span ({1 + θ} : Set (𝓞 K)) = ⊤ ∧
    (HermitianMetric.trivial K).lineDegree = 0 ∧
    PrimePadicIso.IndexLe standardLine.integralVectors
      (fun _ : Unit ↦ f ((1 + θ : 𝓞 K) : K)) 0 ∧
    ¬ standardLine.CovolumeLE (fun _ : Unit ↦ f ((1 + θ : 𝓞 K) : K)) 0 := by
  refine ⟨Ideal.span_singleton_eq_top.mpr (isUnit_one_add hmin), HermitianMetric.lineDegree_trivial,
    indexLe_zero_standardLine_of_isIntegral
      (fun _ ↦ (1 + θ : 𝓞 K).isIntegral_coe.map f.toIntAlgHom),
    ?_⟩
  rw [covolumeLE_one_add_iff hmin, not_le]
  exact mul_pos (by norm_num) (Real.log_pos (by norm_num))

end TauCeti.NumberField.Sqrt2
