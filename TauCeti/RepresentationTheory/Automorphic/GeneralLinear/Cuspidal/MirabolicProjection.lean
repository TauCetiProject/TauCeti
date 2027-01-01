/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Automorphic.GeneralLinear.Cuspidal.Whittaker
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Corner

/-!
# The projection of a cuspidal function to the mirabolic subgroup of a smaller `GLₘ(𝔸)`

Let `K` be a number field with adeles `𝔸`, let `ψ` be a character of `𝔸` trivial on `K`, and let
`m ≤ n`. The standard parabolic subgroup of type `(m, 1, …, 1)` of `GLₙ` has as unipotent radical
the group `Y` of upper-unitriangular matrices whose upper left `m × m` block is the identity. For a
function `φ` on `GLₙ(𝔸)` the function

`(ℙ φ)(h) = ∫_{Y(K) \ Y(𝔸)} φ(y diag(h, I)) ψ(y_{m,m+1} + ⋯ + y_{n-1,n})⁻¹ dy`

on `GLₘ(𝔸)`, for the measure of total mass `1`, is used in the Rankin–Selberg integrals of
`GLₙ × GLₘ₋₁` in place of the restriction of `φ`. Its restriction to the mirabolic subgroup is
cuspidal if `φ` is, and its Whittaker coefficient is the restriction of that of `φ`.

Here it is defined by integrating over one column at a time, starting from the last: one step takes
`φ` to the function `h ↦ c_φ([[h, 0], [0, 1]])` of one variable less, for the last column
coefficient `c_φ` (`TauCeti.GlobalNumberFields.lastColumnCoefficient`). The projection of Cogdell's
lectures also has the factor `|det h| ^ (-(n - m) / 2)`, which is not part of the definition here.

## Main definitions

* `TauCeti.GlobalNumberFields.mirabolicProjection ψ k φ`: the projection to `GLₘ₊₁(𝔸)` of a function
  `φ` on `GLₘ₊ₖ₊₁(𝔸)`.

## Main results

* `TauCeti.GlobalNumberFields.continuous_mirabolicProjection`,
  `TauCeti.GlobalNumberFields.isLeftMirabolicInvariant_mirabolicProjection`,
  `TauCeti.GlobalNumberFields.hasVanishingConstantTerms_mirabolicProjection`: the projection
  preserves continuity, mirabolic invariance and the vanishing of constant terms.
* `TauCeti.GlobalNumberFields.whittakerCoefficient_mirabolicProjection`:
  `W_{ℙ φ}(h) = W_φ(diag(h, I))`.

## References

* J. W. Cogdell, *Lectures on L-functions, converse theorems, and functoriality for `GLₙ`*, in
  *Lectures on Automorphic L-functions*, Fields Institute Monographs 20 (2004), Lecture 5.
-/

public section

noncomputable section

open Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K] {m : ℕ}

/-- **The projection to the mirabolic subgroup**: for a function `φ` on `GLₘ₊ₖ₊₁(𝔸)`, the function
on `GLₘ₊₁(𝔸)` obtained from `h ↦ φ(diag(h, I))` by taking the coefficients for `ψ` along the last
`k` columns, one after the other. For `k = 0` it is `φ`. -/
def mirabolicProjection (ψ : AddChar 𝔸[K] Circle) :
    (k : ℕ) → (GL (Fin (m + k + 1)) 𝔸[K] → ℂ) → GL (Fin (m + 1)) 𝔸[K] → ℂ
  | 0, φ => φ
  | k + 1, φ => mirabolicProjection ψ k fun h : GL (Fin (m + k + 1)) 𝔸[K] ↦
      lastColumnCoefficient ψ φ (leftCornerGL h 0)

@[simp]
theorem mirabolicProjection_zero (ψ : AddChar 𝔸[K] Circle) (φ : GL (Fin (m + 1)) 𝔸[K] → ℂ) :
    mirabolicProjection ψ 0 φ = φ :=
  (rfl)

theorem mirabolicProjection_succ (ψ : AddChar 𝔸[K] Circle) (k : ℕ)
    (φ : GL (Fin (m + k + 2)) 𝔸[K] → ℂ) :
    mirabolicProjection ψ (k + 1) φ = mirabolicProjection ψ k fun h ↦
      lastColumnCoefficient ψ φ (leftCornerGL h 0) :=
  (rfl)

/-- The projection is homogeneous. -/
theorem mirabolicProjection_smul (ψ : AddChar 𝔸[K] Circle) (c : ℂ) {k : ℕ}
    (φ : GL (Fin (m + k + 1)) 𝔸[K] → ℂ) :
    mirabolicProjection ψ k (c • φ) = c • mirabolicProjection ψ k φ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [mirabolicProjection_succ, mirabolicProjection_succ, ← ih]
    exact congrArg _ (funext fun h ↦ by simp [lastColumnCoefficient_smul])

/-- **Right translation**: projecting `x ↦ φ(x diag(a, I))` gives the right translate of the
projection of `φ` by `a`. -/
theorem mirabolicProjection_comp_mul_stabilizeGL (ψ : AddChar 𝔸[K] Circle) {k : ℕ}
    (φ : GL (Fin (m + k + 1)) 𝔸[K] → ℂ) (a h : GL (Fin (m + 1)) 𝔸[K]) :
    mirabolicProjection ψ k (fun x ↦ φ (x * stabilizeGL 𝔸[K] (by omega) a)) h =
      mirabolicProjection ψ k φ (h * a) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [mirabolicProjection_succ, mirabolicProjection_succ, ← ih]
    refine congrFun (congrArg _ (funext fun h ↦ ?_)) h
    have hmul : leftCornerGL (h * stabilizeGL 𝔸[K] (by omega) a) 0 =
        leftCornerGL h 0 * stabilizeGL 𝔸[K] (by omega : m + 1 ≤ m + k + 2) a := by
      rw [leftCornerGL_zero, leftCornerGL_zero, map_mul, stabilizeGL_stabilizeGL]
    rw [hmul]
    exact lastColumnCoefficient_comp_mul_right ψ φ _ _

variable {ψ : AddChar 𝔸[K] Circle} {k : ℕ} {φ : GL (Fin (m + k + 1)) 𝔸[K] → ℂ}

/-- One step of the projection preserves mirabolic invariance. -/
private theorem isLeftMirabolicInvariant_lastColumnCoefficient_leftCornerGL_zero
    (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1) {φ : GL (Fin (k + 2)) 𝔸[K] → ℂ}
    (hφ : IsLeftMirabolicInvariant φ) : IsLeftMirabolicInvariant
      fun h : GL (Fin (k + 1)) 𝔸[K] ↦ lastColumnCoefficient ψ φ (leftCornerGL h 0) := by
  simpa using isLeftMirabolicInvariant_lastColumnCoefficient_leftCornerGL_zero_mul hK hφ 1

/-- The projection of a mirabolic invariant function is mirabolic invariant. -/
theorem isLeftMirabolicInvariant_mirabolicProjection (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1)
    (hφ : IsLeftMirabolicInvariant φ) :
    IsLeftMirabolicInvariant (mirabolicProjection (m := m) ψ k φ) := by
  induction k with
  | zero => simpa using hφ
  | succ k ih =>
    exact ih (isLeftMirabolicInvariant_lastColumnCoefficient_leftCornerGL_zero hK hφ)

/-- One step of the projection preserves continuity. -/
private theorem continuous_lastColumnCoefficient_leftCornerGL_zero (hψ : Continuous ψ)
    (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1) {φ : GL (Fin (k + 2)) 𝔸[K] → ℂ}
    (hc : Continuous φ) (hφ : IsLeftMirabolicInvariant φ) :
    Continuous fun h : GL (Fin (k + 1)) 𝔸[K] ↦ lastColumnCoefficient ψ φ (leftCornerGL h 0) :=
  (continuous_lastColumnCoefficient hψ hK hc
    (apply_leftCornerGL_one_map_mul hφ.upperUnitriangularGroupMap_mul)).comp
      (continuous_id.leftCornerGL continuous_const)

/-- The projection of a continuous mirabolic invariant function is continuous. -/
theorem continuous_mirabolicProjection (hψ : Continuous ψ)
    (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1) (hc : Continuous φ)
    (hφ : IsLeftMirabolicInvariant φ) : Continuous (mirabolicProjection (m := m) ψ k φ) := by
  induction k with
  | zero => simpa using hc
  | succ k ih =>
    exact ih (continuous_lastColumnCoefficient_leftCornerGL_zero hψ hK hc hφ)
      (isLeftMirabolicInvariant_lastColumnCoefficient_leftCornerGL_zero hK hφ)

/-- **The projection preserves cuspidality**: if the constant terms of `φ` along the standard
maximal parabolic subgroups vanish, then so do those of its projection. -/
theorem hasVanishingConstantTerms_mirabolicProjection (hψ : Continuous ψ)
    (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1) (hc : Continuous φ)
    (hφ : IsLeftMirabolicInvariant φ) (hcusp : HasVanishingConstantTerms φ) :
    HasVanishingConstantTerms (mirabolicProjection (m := m) ψ k φ) := by
  induction k with
  | zero => simpa using hcusp
  | succ k ih =>
    have hstep := hasVanishingConstantTerms_lastColumnCoefficient_leftCornerGL_zero_mul hψ hK hc
      hφ.upperUnitriangularGroupMap_mul hcusp 1
    simp only [mul_one] at hstep
    exact ih (continuous_lastColumnCoefficient_leftCornerGL_zero hψ hK hc hφ)
      (isLeftMirabolicInvariant_lastColumnCoefficient_leftCornerGL_zero hK hφ) hstep

/-- **The Whittaker coefficient of the projection** of `φ` at `h` is that of `φ` at
`diag(h, I)`. -/
theorem whittakerCoefficient_mirabolicProjection (hψ : Continuous ψ)
    (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1) (hc : Continuous φ)
    (hφ : IsLeftMirabolicInvariant φ) (h : GL (Fin (m + 1)) 𝔸[K]) :
    whittakerCoefficient ψ (mirabolicProjection ψ k φ) h =
      whittakerCoefficient ψ φ (stabilizeGL 𝔸[K] (by omega) h) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := whittakerCoefficient_leftCornerGL_zero_mul hψ hK hc
      (apply_leftCornerGL_one_map_mul hφ.upperUnitriangularGroupMap_mul)
      (stabilizeGL 𝔸[K] (by omega : m + 1 ≤ m + k + 1) h) 1
    simp only [mul_one] at hstep
    rw [leftCornerGL_zero, stabilizeGL_stabilizeGL] at hstep
    exact (ih (continuous_lastColumnCoefficient_leftCornerGL_zero hψ hK hc hφ)
      (isLeftMirabolicInvariant_lastColumnCoefficient_leftCornerGL_zero hK hφ)).trans hstep.symm

end TauCeti.GlobalNumberFields
