/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.NumberTheory.Height.Projectivization
public import TauCeti.NumberTheory.Height.Class
public import TauCeti.NumberTheory.Height.Matrix

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Heights under linear coordinate changes

Over a field `K` with admissible absolute values, a linear change of coordinates moves the
logarithmic height of a tuple, or of a point of projective space, by a bounded amount. For an
invertible matrix `T`, the heights of `T *ᵥ x` and `x` differ by at most
`totalWeight K * log #n` plus the larger of the entry heights of `T` and `T⁻¹`. More generally,
an injective linear map `f : K^ι → K^ι'` induces a map of projective spaces along which the
logarithmic height changes boundedly, since `f` has a linear left inverse. In the language of
height classes, `f` pulls the class of the logarithmic height on `ℙ(K^ι')` back to the class of
the logarithmic height on `ℙ(K^ι)`: the class of the height does not depend on the choice of
linear coordinates.

The bounds are stated for Mathlib's relative height `Height.logHeight`. The explicit constant
depends on the matrices only through their entry heights and `totalWeight K`. On passing to a
finite extension `L` of a number field `K`, both are multiplied by `[L : K]`
(`Matrix.logHeight_map_algebraMap` and `NumberField.totalWeight_eq_finrank`), so after dividing
by the degree the constant does not depend on `L`.

## Main results

* `Matrix.GeneralLinearGroup.abs_logHeight_mulVec_sub_le`: an invertible matrix changes the
  logarithmic height of a tuple by at most an explicit constant.
* `Projectivization.exists_abs_logHeight_map_sub_le`: an injective linear map changes the
  logarithmic height of projective points boundedly.
* `TauCeti.HeightClass.pullback_map_mk_logHeight`: the same statement for height classes.

## References

* B. Conrad, *Chow's K/k-image and K/k-trace, and the Lang–Néron theorem*, Enseign. Math. 52
  (2006), §9.
-/

public section

open Height AdmissibleAbsValues

variable {K : Type*} [Field K] [AdmissibleAbsValues K]

namespace Matrix.GeneralLinearGroup

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Invertible coordinate changes move heights boundedly.** An invertible matrix `T` changes
the logarithmic height of a tuple by at most `totalWeight K * log #n` plus the larger of the
entry heights of `T` and `T⁻¹`. -/
theorem abs_logHeight_mulVec_sub_le (T : GL n K) (x : n → K) :
    |Height.logHeight ((T : Matrix n n K) *ᵥ x) - Height.logHeight x| ≤
      totalWeight K * Real.log (Nat.card n) +
        max (T : Matrix n n K).logHeight (↑T⁻¹ : Matrix n n K).logHeight := by
  rw [← max_add_add_left]
  exact Matrix.abs_logHeight_mulVec_sub_le T.inv_mul x

end Matrix.GeneralLinearGroup

namespace Projectivization

variable {ι ι' : Type*} [Finite ι] [Finite ι']

/-- **Injective linear maps move projective heights boundedly.** An injective linear map
`f : K^ι → K^ι'` changes the logarithmic height of points of projective space by a bounded
amount along the induced map `ℙ(K^ι) → ℙ(K^ι')`. -/
theorem exists_abs_logHeight_map_sub_le {f : (ι → K) →ₗ[K] (ι' → K)}
    (hf : Function.Injective f) :
    ∃ C, ∀ x : Projectivization K (ι → K), |(map f hf x).logHeight - x.logHeight| ≤ C := by
  classical
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite ι'
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  have hBA : LinearMap.toMatrix' g * LinearMap.toMatrix' f = 1 := by
    rw [← LinearMap.toMatrix'_comp, hg, LinearMap.toMatrix'_id]
  refine ⟨max (totalWeight K * Real.log (Nat.card ι) + (LinearMap.toMatrix' f).logHeight)
    (totalWeight K * Real.log (Nat.card ι') + (LinearMap.toMatrix' g).logHeight), fun x ↦ ?_⟩
  rw [← x.mk_rep, map_mk, logHeight_mk, logHeight_mk, ← LinearMap.toMatrix'_mulVec]
  exact Matrix.abs_logHeight_mulVec_sub_le hBA x.rep

end Projectivization

namespace TauCeti.HeightClass

variable {ι ι' : Type*} [Finite ι] [Finite ι']

/-- **The class of the projective height is independent of linear coordinates.** Along the map
of projective spaces induced by an injective linear map, the class of the logarithmic height
pulls back to the class of the logarithmic height. -/
theorem pullback_map_mk_logHeight {f : (ι → K) →ₗ[K] (ι' → K)} (hf : Function.Injective f) :
    pullback (Projectivization.map f hf) (mk (Projectivization.logHeight (K := K))) =
      mk Projectivization.logHeight := by
  rw [pullback_mk, mk_eq_mk_iff]
  exact Projectivization.exists_abs_logHeight_map_sub_le hf

end TauCeti.HeightClass

/-! ### Examples -/

section Examples

open NumberField Matrix

/-- The shear `(x, y) ↦ (x, x + y)` and its inverse have entry height one over every number
field `K`, so it changes the relative height of a pair by at most `[K : ℚ] log 2`. -/
example (K : Type*) [Field K] [NumberField K] (x : Fin 2 → K) :
    |Height.logHeight (!![(1 : K), 0; 1, 1] *ᵥ x) - Height.logHeight x| ≤
      Module.finrank ℚ K * Real.log 2 := by
  have hBA : !![(1 : K), 0; -1, 1] * !![(1 : K), 0; 1, 1] = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hA : !![(1 : K), 0; 1, 1].logHeight = 0 := by
    have h : !![(1 : K), 0; 1, 1] = (!![(1 : ℤ), 0; 1, 1].map ((↑) : ℤ → ℚ)).map
        (algebraMap ℚ K) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    have h1 : (⨆ q : Fin 2 × Fin 2, |!![(1 : ℤ), 0; 1, 1] q.1 q.2|) = 1 :=
      le_antisymm (ciSup_le (by decide)) (le_ciSup_of_le (Finite.bddAbove_range _) (0, 0)
        (by decide))
    rw [h, Matrix.logHeight_map_algebraMap, Matrix.logHeight_map_intCast_eq (by decide), h1]
    simp
  have hB : !![(1 : K), 0; -1, 1].logHeight = 0 := by
    have h : !![(1 : K), 0; -1, 1] = (!![(1 : ℤ), 0; -1, 1].map ((↑) : ℤ → ℚ)).map
        (algebraMap ℚ K) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    have h1 : (⨆ q : Fin 2 × Fin 2, |!![(1 : ℤ), 0; -1, 1] q.1 q.2|) = 1 :=
      le_antisymm (ciSup_le (by decide)) (le_ciSup_of_le (Finite.bddAbove_range _) (0, 0)
        (by decide))
    rw [h, Matrix.logHeight_map_algebraMap, Matrix.logHeight_map_intCast_eq (by decide), h1]
    simp
  simpa [hA, hB, totalWeight_eq_finrank] using Matrix.abs_logHeight_mulVec_sub_le hBA x

/-- Over `ℚ` the shear attains its bound `log 2`: it sends `(1, 1)`, of height zero, to `(1, 2)`,
of height `log 2`. -/
example : Height.logHeight (!![(1 : ℚ), 0; 1, 1] *ᵥ ![1, 1]) - Height.logHeight ![(1 : ℚ), 1] =
    Real.log 2 := by
  have h1 : ![(1 : ℚ), 1] = 1 := by
    ext i; fin_cases i <;> rfl
  have h2 : !![(1 : ℚ), 0; 1, 1] *ᵥ ![1, 1] = ((↑) : ℤ → ℚ) ∘ ![1, 2] := by
    ext i; fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h3 : (⨆ i : Fin 2, |(![1, 2] : Fin 2 → ℤ) i|) = 2 :=
    le_antisymm (ciSup_le (by decide)) (le_ciSup_of_le (Finite.bddAbove_range _) 1 (by decide))
  rw [h2, h1, Rat.logHeight_eq_max_abs_of_gcd_eq_one (by decide), h3, Height.logHeight_one]
  simp

end Examples
