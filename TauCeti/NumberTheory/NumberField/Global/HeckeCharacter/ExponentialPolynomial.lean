/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Shift
public import TauCeti.RepresentationTheory.Automorphic.CentralCharacter.ExponentialPolynomial
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Compact
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Splitting

/-!
# Translation-finite functions on the idele class group

Let `C_K` be the idele class group of a number field `K`. The logarithm `c ↦ log |c|` of the idele
norm is an additive character of `C_K`. It is a quotient map to `ℝ`, and its kernel, the group of
idele classes of norm one, is compact. So the general theorem on exponential polynomials
(`TauCeti.mem_range_exponentialPolynomial_iff`) applies: a continuous function on `C_K` whose
translates span a finite-dimensional space is a finite sum `∑ χ, χ(c) P_χ(log |c|)` with Hecke
characters `χ` and polynomials `P_χ`, and the polynomials are unique.

## Main results

* `TauCeti.GlobalNumberFields.isQuotientMap_log_ideleClassNorm`: the logarithm of the idele class
  norm is a quotient map.
* `TauCeti.GlobalNumberFields.mem_range_exponentialPolynomial_log_ideleClassNorm_iff`: the
  translation-finite continuous functions on `C_K`.
* `TauCeti.GlobalNumberFields.exponentialPolynomial_log_ideleClassNorm_injective`: uniqueness of the
  polynomials.
-/

public section

open NumberField Topology
open scoped NumberField NNReal

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]

/-- The logarithm of the idele class norm is additive. -/
theorem log_ideleClassNorm_mul (c c' : IdeleClassGroup (𝓞 K) K) :
    Real.log (ideleClassNorm (c * c') : ℝ≥0) =
      Real.log (ideleClassNorm c : ℝ≥0) + Real.log (ideleClassNorm c' : ℝ≥0) := by
  rw [map_mul, Units.val_mul, NNReal.coe_mul,
    Real.log_mul (coe_ideleClassNorm_pos c).ne' (coe_ideleClassNorm_pos c').ne']

/-- The logarithm of the idele class norm is a quotient map to the real line. -/
theorem isQuotientMap_log_ideleClassNorm :
    IsQuotientMap fun c : IdeleClassGroup (𝓞 K) K ↦ Real.log (ideleClassNorm c : ℝ≥0) := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  let e (t : ℝ) : ℝ≥0ˣ := Units.mk0 (Real.exp t).toNNReal (Real.toNNReal_pos.2 (Real.exp_pos t)).ne'
  have he : Continuous e := Units.isEmbedding_val₀.continuous_iff.2
    (continuous_real_toNNReal.comp Real.continuous_exp)
  refine .of_inverse (f := fun t ↦ ideleClassNormSection K w (e t))
    ((ideleClassNormSection K w).continuous.comp he) continuous_log_ideleClassNorm fun t ↦ ?_
  rw [ideleClassNorm_ideleClassNormSection, Units.val_mk0, Real.coe_toNNReal _ (Real.exp_pos t).le,
    Real.log_exp]

/-- The logarithm of the idele class norm vanishes exactly on the idele classes of norm one. -/
theorem log_ideleClassNorm_eq_zero_iff {c : IdeleClassGroup (𝓞 K) K} :
    Real.log (ideleClassNorm c : ℝ≥0) = 0 ↔ c ∈ IdeleClassGroup.normOne K := by
  rw [IdeleClassGroup.mem_normOne_iff, ← Units.val_eq_one, ← NNReal.coe_eq_one]
  refine ⟨Real.eq_one_of_pos_of_log_eq_zero (coe_ideleClassNorm_pos c), fun h ↦ ?_⟩
  rw [h, Real.log_one]

/-- **Translation-finite functions on the idele class group.** The continuous functions on `C_K`
whose translates span a finite-dimensional space are the finite sums `∑ χ, χ(c) P_χ(log |c|)` with
Hecke characters `χ` and polynomials `P_χ`. -/
theorem mem_range_exponentialPolynomial_log_ideleClassNorm_iff {f : IdeleClassGroup (𝓞 K) K → ℂ} :
    f ∈ LinearMap.range (exponentialPolynomial fun c ↦ Real.log (ideleClassNorm c : ℝ≥0)) ↔
      Continuous f ∧
        (Representation.rightRegular ℂ (IdeleClassGroup (𝓞 K) K) ℂ).IsGFinite f := by
  refine mem_range_exponentialPolynomial_iff log_ideleClassNorm_mul
    isQuotientMap_log_ideleClassNorm ?_
  convert IdeleClassGroup.isCompact_normOne K using 1
  exact Set.ext fun c ↦ log_ideleClassNorm_eq_zero_iff

/-- A function on the idele class group has at most one expansion `∑ χ, χ(c) P_χ(log |c|)`. -/
theorem exponentialPolynomial_log_ideleClassNorm_injective :
    Function.Injective (exponentialPolynomial (A := IdeleClassGroup (𝓞 K) K)
      fun c ↦ Real.log (ideleClassNorm c : ℝ≥0)) := by
  refine exponentialPolynomial_injective log_ideleClassNorm_mul ?_
  rw [isQuotientMap_log_ideleClassNorm.surjective.range_eq]
  exact Set.infinite_univ

end TauCeti.GlobalNumberFields
