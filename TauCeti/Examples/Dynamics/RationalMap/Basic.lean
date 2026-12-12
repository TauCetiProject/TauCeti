/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import TauCeti.Dynamics.RationalMap.Basic
public import TauCeti.Examples.Dynamics.RationalMap.HomogeneousLift

/-!
# Checks for rational self-maps of the projective line

* `z ↦ z²` has degree `2` (`TauCeti.Examples.RationalMap.degree_ofPolynomial_X_sq`).
* `(z²) ^ n = z ^ (2 ^ n)` in the monoid of rational maps, so iterates are equal as maps
  (`TauCeti.Examples.RationalMap.ofPolynomial_X_sq_pow`).
* The maps of degree `0` correspond bijectively to `ℙ¹(K)`, through the constant maps
  (`TauCeti.Examples.RationalMap.constEquiv`).
* The map with lift `(X₀² + 2 X₁², X₀ X₁)` has rational function `(X² + 2) / X`
  (`TauCeti.Examples.RationalMap.toRatFunc_mk_sqAddTwoDiv`).
* `z ↦ zⁿ` is not the identity for `n ≠ 1`; in particular `z ↦ zᵖ` over `𝔽_p` is not the identity
  as a rational map (`TauCeti.Examples.RationalMap.ofPolynomial_X_pow_ne_one`).
* The constant maps `0` and `∞` are different but have the same rational function `0`, so the
  rational function does not determine maps of degree `0`
  (`TauCeti.Examples.RationalMap.toRatFunc_const_zero_one`).
-/

open Polynomial
open scoped LinearAlgebra.Projectivization

public section

namespace TauCeti.Examples.RationalMap

open TauCeti.RationalMap

variable {K : Type*} [Field K]

/-- `z ↦ z²` has degree `2`. -/
theorem degree_ofPolynomial_X_sq : (ofPolynomial (X ^ 2 : K[X])).degree = 2 := by
  simp

/-- The iterates of `z ↦ z²` are the maps `z ↦ z ^ (2 ^ n)`, as rational maps. -/
theorem ofPolynomial_X_sq_pow (n : ℕ) :
    ofPolynomial (X ^ 2 : K[X]) ^ n = ofPolynomial (X ^ 2 ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, ← ofPolynomial_comp, X_pow_comp, ← pow_mul, ← pow_succ']

/-! ### Maps of degree zero -/

variable (K) in
/-- The constant map `ℙ¹ → ℙ¹` with value a point of `ℙ¹(K)`, the class of a constant lift of
degree zero. -/
noncomputable def const : ℙ K (Fin 2 → K) → TauCeti.RationalMap K :=
  Projectivization.lift (fun v ↦ mk (HomogeneousLift.ofConst v.val v.property)) <| by
    rintro ⟨-, hv⟩ ⟨w, hw⟩ t rfl
    have ht : t ≠ 0 := by rintro rfl; simp at hv
    refine (mk_eq_mk_iff.mpr ⟨Units.mk0 t ht, ?_⟩).symm
    ext i : 2
    simp [MvPolynomial.smul_eq_C_mul]

theorem const_mk (v : Fin 2 → K) (hv : v ≠ 0) :
    const K (Projectivization.mk K v hv) = mk (HomogeneousLift.ofConst v hv) :=
  (rfl)

theorem const_injective : Function.Injective (const K) := by
  intro P Q h
  induction P using Projectivization.ind with | h v hv =>
  induction Q using Projectivization.ind with | h w hw =>
  rw [const_mk, const_mk, mk_eq_mk_iff] at h
  obtain ⟨c, hc⟩ := h
  refine (Projectivization.mk_eq_mk_iff K v w hv hw).mpr ⟨c⁻¹, funext fun i ↦ ?_⟩
  have := congrArg (fun F ↦ F.eval 0 i) hc
  simp only [HomogeneousLift.smul_eval, HomogeneousLift.eval_ofConst, Pi.smul_apply] at this
  rw [Pi.smul_apply, ← this, ← Units.smul_def, inv_smul_smul]

/-- The constant maps are exactly the maps of degree zero. -/
theorem range_const : Set.range (const K) = {f | f.degree = 0} := by
  ext f
  refine ⟨?_, fun hf ↦ ?_⟩
  · rintro ⟨P, rfl⟩
    induction P using Projectivization.ind with | h v hv =>
    simp [const_mk]
  · induction f with | mk d F =>
    obtain rfl : d = 0 := by simpa using hf
    exact ⟨Projectivization.mk K _ (by simp [HomogeneousLift.eval_eq_zero_iff]),
      (congrArg mk F.eq_ofConst).symm⟩

variable (K) in
/-- **The maps of degree zero correspond to the points of `ℙ¹(K)`.** -/
noncomputable def constEquiv : ℙ K (Fin 2 → K) ≃ {f : TauCeti.RationalMap K // f.degree = 0} :=
  (Equiv.ofInjective _ const_injective).trans (Set.equivOfEq range_const)

/-- The rational function of the constant map `0 = [0 : 1]` and that of the constant map
`∞ = [1 : 0]` are both `0`, although the two maps are different. -/
theorem toRatFunc_const_zero_one :
    (const K (Projectivization.mk K ![0, 1] (by simp))).toRatFunc = 0 ∧
      (const K (Projectivization.mk K ![1, 0] (by simp))).toRatFunc = 0 ∧
      const K (Projectivization.mk K ![0, 1] (by simp)) ≠
        const K (Projectivization.mk K ![1, 0] (by simp)) := by
  refine ⟨by simp [const_mk, toRatFunc_mk], by simp [const_mk, toRatFunc_mk], fun h ↦ ?_⟩
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).mp (const_injective h)
  simpa using congrFun hc 1

/-! ### Rational functions -/

/-- The map with lift `(X₀² + 2 X₁², X₀ X₁)` has rational function `(X² + 2) / X`. -/
theorem toRatFunc_mk_sqAddTwoDiv :
    (mk HomogeneousLift.sqAddTwoDiv).toRatFunc =
      algebraMap ℚ[X] (RatFunc ℚ) (X ^ 2 + 2) / RatFunc.X := by
  rw [toRatFunc_mk, RatFunc.mk_eq_div, ← RatFunc.algebraMap_X]
  congr 2 <;> simp [map_ofNat]

/-- For `n ≠ 1` the map `z ↦ zⁿ` is not the identity: its degree is `n`. Over `𝔽_p` this applies
to `z ↦ zᵖ`, which fixes every point of `ℙ¹(𝔽_p)`. -/
theorem ofPolynomial_X_pow_ne_one {n : ℕ} (hn : n ≠ 1) : ofPolynomial (X ^ n : K[X]) ≠ 1 :=
  fun h ↦ hn (by simpa using congrArg TauCeti.RationalMap.degree h)

end TauCeti.Examples.RationalMap
