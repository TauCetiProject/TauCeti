/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Module.Alternating.AlmostComplexType
import Mathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Precomposing a form of type `(p,q)` with the complex structure

Let `J` be a linear complex structure on a real normed space `V`, so `J (J v) = -v`. A
complex-valued alternating form `ω` of type `(p,q)` is an eigenvector, with eigenvalue
`(p - q) i`, of the derivation which applies `J` to one argument at a time. This file proves that
it is then an eigenvector of the operator which applies `J` to all arguments at once:

`ω(J v₁, …, J v_k) = i^p (-i)^q ω(v₁, …, v_k)`

(`ContinuousAlternatingMap.IsOfType.compContinuousLinearMap_self`). In particular the forms of
type `(p,p)` are `J`-invariant, and on forms of type `(p+1,p)` and `(p,p+1)` the inverse `-J` of
`J` acts as `-i` and `i` (`ContinuousAlternatingMap.IsOfType.compContinuousLinearMap_neg_succ_left`,
`ContinuousAlternatingMap.IsOfType.compContinuousLinearMap_neg_succ_right`), which is how the
operator `dᶜ = i (∂bar - ∂)` on forms of type `(p,p)` is `d` followed by precomposition with `-J`.

The proof integrates the derivation: along the rotations `R_t = cos t + (sin t) J` the function
`t ↦ ω(R_t v₁, …, R_t v_k)` has logarithmic derivative `(p - q) i`, and `R_(π/2) = J`.

## References

* Daniel Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer, 2005,
  Section 1.2.
-/

public section

open Complex Function

namespace ContinuousAlternatingMap

variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℂ F] {k p q : ℕ} {J : V →L[ℝ] V}
  {ω : V [⋀^Fin k]→L[ℝ] F}

/-- Along the rotations `cos t + (sin t) J`, the values of a form of type `(p,q)` satisfy the
linear equation `f' = (p - q) i f`. -/
private theorem IsOfType.hasDerivAt_apply_rotation (hJ : ∀ v, J (J v) = -v)
    (h : ω.IsOfType J p q) (v : Fin k → V) (t : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ω fun i ↦ Real.cos t • v i + Real.sin t • J (v i))
      ((((p : ℂ) - q) * I) • ω fun i ↦ Real.cos t • v i + Real.sin t • J (v i)) t := by
  set R : ℝ → Fin k → V := fun t i ↦ Real.cos t • v i + Real.sin t • J (v i)
  have hR (i : Fin k) : HasDerivAt (fun t ↦ R t i) (J (R t i)) t := by
    have h' := ((Real.hasDerivAt_cos t).smul_const (v i)).add
      ((Real.hasDerivAt_sin t).smul_const (J (v i)))
    convert h' using 1
    simp only [R, map_add, map_smul, hJ, smul_neg, neg_smul]
    abel
  have hf := (hasFDerivAt_const ω t).continuousAlternatingMap_apply fun i ↦ (hR i).hasFDerivAt
  have hd := hf.hasDerivAt
  convert hd using 1
  have hD := DFunLike.congr_fun h.alternatingDerivation_eq (R t)
  rw [ContinuousLinearMap.alternatingDerivation_apply, smul_apply] at hD
  rw [← hD]
  simp

/-- **The complex structure acts on forms of type `(p,q)` as `i^p (-i)^q`.** -/
theorem IsOfType.compContinuousLinearMap_self (hJ : ∀ v, J (J v) = -v) (h : ω.IsOfType J p q) :
    ω.compContinuousLinearMap J = (I ^ p * (-I) ^ q) • ω := by
  ext v
  set c : ℂ := ((p : ℂ) - q) * I
  set f : ℝ → F := fun t ↦ ω fun i ↦ Real.cos t • v i + Real.sin t • J (v i)
  -- `e^{-ct} f(t)` is constant.
  have hexp (t : ℝ) : HasDerivAt (fun t : ℝ ↦ exp (-c * t)) (exp (-c * t) * -c) t := by
    simpa using ((hasDerivAt_id (t : ℂ)).const_mul (-c)).cexp.comp_ofReal
  have hg (t : ℝ) : HasDerivAt (fun t : ℝ ↦ exp (-c * t) • f t) 0 t := by
    convert (hexp t).smul (h.hasDerivAt_apply_rotation hJ v t) using 1
    simp only [c]
    module
  have hconst := is_const_of_deriv_eq_zero (fun t ↦ (hg t).differentiableAt)
    (fun t ↦ (hg t).deriv) (Real.pi / 2) 0
  simp only [f, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_zero, Real.sin_zero, zero_smul,
    one_smul, zero_add, add_zero, ofReal_zero, mul_zero, exp_zero] at hconst
  rw [compContinuousLinearMap_apply, smul_apply, ← hconst, smul_smul]
  have hp : I ^ p = exp (p * (Real.pi / 2 * I)) := by
    rw [exp_natCast_mul, exp_pi_div_two_mul_I]
  have hq : (-I) ^ q = exp (q * (-Real.pi / 2 * I)) := by
    rw [exp_natCast_mul, exp_neg_pi_div_two_mul_I]
  have hE : I ^ p * (-I) ^ q * exp (-c * ((Real.pi / 2 : ℝ) : ℂ)) = 1 := by
    rw [hp, hq, ← exp_add, ← exp_add, ← exp_zero]
    congr 1
    simp only [c]
    push_cast
    ring
  rw [hE, one_smul]
  rfl

/-- The inverse `-J` of the complex structure acts on forms of type `(p,q)` as `(-i)^p i^q`. -/
theorem IsOfType.compContinuousLinearMap_neg (hJ : ∀ v, J (J v) = -v) (h : ω.IsOfType J p q) :
    ω.compContinuousLinearMap (-J) = ((-I) ^ p * I ^ q) • ω := by
  have h1 : (-I * I : ℂ) = 1 := by simp
  have hinv : ω.compContinuousLinearMap (-J) =
      ((-I) ^ p * I ^ q) • (ω.compContinuousLinearMap J).compContinuousLinearMap (-J) := by
    rw [h.compContinuousLinearMap_self hJ]
    ext v
    simp only [compContinuousLinearMap_apply, smul_apply, smul_smul]
    rw [show (-I) ^ p * I ^ q * (I ^ p * (-I) ^ q) = (-I * I) ^ p * (-I * I) ^ q by
      rw [mul_pow, mul_pow]; ring, h1, one_pow, one_pow, one_mul, one_smul]
  rw [hinv]
  congr 1
  ext v
  simp [comp_def, hJ]

/-- A form of type `(p,p)` is invariant under the complex structure. -/
theorem IsOfType.compContinuousLinearMap_self_of_eq (hJ : ∀ v, J (J v) = -v)
    (h : ω.IsOfType J p p) : ω.compContinuousLinearMap J = ω := by
  rw [h.compContinuousLinearMap_self hJ, ← mul_pow]
  simp

/-- The inverse `-J` of the complex structure acts as `-i` on forms of type `(p+1,p)`. -/
theorem IsOfType.compContinuousLinearMap_neg_succ_left (hJ : ∀ v, J (J v) = -v)
    (h : ω.IsOfType J (p + 1) p) : ω.compContinuousLinearMap (-J) = -I • ω := by
  rw [h.compContinuousLinearMap_neg hJ, pow_succ', mul_assoc, ← mul_pow]
  simp

/-- The inverse `-J` of the complex structure acts as `i` on forms of type `(p,p+1)`. -/
theorem IsOfType.compContinuousLinearMap_neg_succ_right (hJ : ∀ v, J (J v) = -v)
    (h : ω.IsOfType J p (p + 1)) : ω.compContinuousLinearMap (-J) = I • ω := by
  rw [h.compContinuousLinearMap_neg hJ, pow_succ, ← mul_assoc, ← mul_pow]
  simp

/-- On the sum of a form `ω` of type `(p+1,p)` and a form `ω'` of type `(p,p+1)`, precomposition
with `-J` is `i (ω' - ω)`. -/
theorem IsOfType.add_compContinuousLinearMap_neg {ω' : V [⋀^Fin k]→L[ℝ] F}
    (hJ : ∀ v, J (J v) = -v) (h : ω.IsOfType J (p + 1) p) (h' : ω'.IsOfType J p (p + 1)) :
    (ω + ω').compContinuousLinearMap (-J) = I • (ω' - ω) := by
  have hadd : (ω + ω').compContinuousLinearMap (-J) =
      ω.compContinuousLinearMap (-J) + ω'.compContinuousLinearMap (-J) := by
    ext v
    simp
  rw [hadd, h.compContinuousLinearMap_neg_succ_left hJ,
    h'.compContinuousLinearMap_neg_succ_right hJ]
  module

end ContinuousAlternatingMap
