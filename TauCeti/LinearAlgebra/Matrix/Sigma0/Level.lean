/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Sigma0.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Congruence.Level.DoubleCoset
public import Mathlib.Algebra.Group.Submonoid.Units

/-!
# The monoids `Σ₀(I)`, `Σ₁(I)` and the congruence levels `K₀(I)`, `K₁(I)`

Let `O` be a commutative ring and `I` an ideal of `O`. The monoids `Σ₀(I)` (for `I` inside the
Jacobson radical) and `Σ₁(I)` of `2 × 2` matrices over `O` (`TauCeti.Matrix.sigma0Submonoid`,
`TauCeti.Matrix.sigma1Submonoid`) act on the coefficient modules of forms of level `K₀(I)` and
`K₁(I)`; the congruence levels `TauCeti.GL2K0 I` and `TauCeti.GL2K1 I` of `GL₂(O)` are their
invertible elements. This file proves that comparison and the compatibility of the two lower right
characters.

For `K₁(I)` the entry conditions are literally those of `Σ₁(I)`. For `K₀(I)` one also needs the
lower right entry `d` of an invertible matrix with `c ∈ I` to be a unit: `a d = det γ + b c` is a
unit plus an element of the Jacobson radical, hence a unit. Without the Jacobson hypothesis this
fails: over `ℤ` with `I = 2ℤ`, the matrix `!![1, 1; 2, 3]` has determinant `1` and lies in
`K₀(2)`, but its lower right entry `3` is not a unit of `ℤ`.

For an `R`-algebra `K` and `ϖ ∈ R` mapping to a unit `π` of `K`, the matrices
`x_c = !![π, 0; c, 1]` (`TauCeti.lowerTriRep`) are the images of the integral matrices
`!![ϖ, 0; c, 1]`. For `c ∈ I` these lie in `Σ₁(I)`, and so in `Σ₀(I)` when `I` lies in the
Jacobson radical. When `ϖ ∣ ρ` and `c = ρ α` with `α` running over representatives of the
residues modulo `ϖ`, the `x_c` are representatives of the right cosets of the double coset of
`diag(π, 1)` at the levels `K₀(ρ)` and `K₁(ρ)`, see
`TauCeti.GL2K0.doubleCoset_diagGL_eq_iUnion_rightCoset_lowerTriRep` and
`TauCeti.GL2K1.doubleCoset_diagGL_eq_iUnion_rightCoset_lowerTriRep`.

## Main results

* `TauCeti.GL2K0.mem_iff_val_mem_sigma0Submonoid`, `TauCeti.GL2K0.eq_units_sigma0Submonoid`: for `I`
  in the Jacobson radical, `K₀(I)` is the group of units of `Σ₀(I)`.
* `TauCeti.GL2K1.mem_iff_val_mem_sigma1Submonoid`, `TauCeti.GL2K1.eq_units_sigma1Submonoid`: `K₁(I)`
  is the group of units of `Σ₁(I)`.
* `TauCeti.GL2K0.lowerRight_eq_sigma0LowerRightChar`: the lower right character of `K₀(I)` is the
  restriction of that of `Σ₀(I)`.
* `TauCeti.coe_lowerTriRep_mem_map_sigma1Submonoid`: the coset representatives `x_c` with `c ∈ I`
  are images of elements of `Σ₁(I)`.

## References

* D. Jacobs, *Slopes of compact Hecke operators*, PhD thesis, Imperial College London (2003),
  §1.5–§1.6.
-/

public section

open Matrix TauCeti.Matrix

namespace TauCeti

variable {O : Type*} [CommRing O] {I : Ideal O}

/-! ### Units of `Σ₀(I)` and `Σ₁(I)` -/

/-- For `I` in the Jacobson radical, an invertible matrix lies in `K₀(I)` exactly when it lies in
`Σ₀(I)`: the lower right entry of an invertible matrix with lower left entry in `I` is a unit. -/
theorem GL2K0.mem_iff_val_mem_sigma0Submonoid (hI : I ≤ Ring.jacobson O) {g : GL (Fin 2) O} :
    g ∈ GL2K0 I ↔ (g : Matrix (Fin 2) (Fin 2) O) ∈ sigma0Submonoid I hI := by
  rw [GL2K0.mem_iff, mem_sigma0Submonoid_iff, iff_self_and]
  intro hc
  -- `d` is a unit modulo `I` (the lower right character), and units lift modulo `I ≤ J(O)`
  have := isLocalHom_of_le_jacobson hI
  let g₀ : GL2K0 I := ⟨g, GL2K0.mem_iff.mpr hc⟩
  exact IsUnit.of_map (Ideal.Quotient.mk I) _
    (GL2K0.val_lowerRight I g₀ ▸ (GL2K0.lowerRight I g₀).isUnit)

/-- An invertible matrix lies in `K₁(I)` exactly when it lies in `Σ₁(I)`. -/
theorem GL2K1.mem_iff_val_mem_sigma1Submonoid {g : GL (Fin 2) O} :
    g ∈ GL2K1 I ↔ (g : Matrix (Fin 2) (Fin 2) O) ∈ sigma1Submonoid I := by
  rw [GL2K1.mem_iff, mem_sigma1Submonoid_iff]

/-- For `I` in the Jacobson radical, the congruence level `K₀(I)` is the group of units of the
monoid `Σ₀(I)`. -/
theorem GL2K0.eq_units_sigma0Submonoid (hI : I ≤ Ring.jacobson O) :
    GL2K0 I = (sigma0Submonoid I hI).units := by
  ext g
  rw [Submonoid.mem_units_iff, ← GL2K0.mem_iff_val_mem_sigma0Submonoid hI,
    ← GL2K0.mem_iff_val_mem_sigma0Submonoid hI, inv_mem_iff, and_self]

/-- The congruence level `K₁(I)` is the group of units of the monoid `Σ₁(I)`. -/
theorem GL2K1.eq_units_sigma1Submonoid : GL2K1 I = (sigma1Submonoid I).units := by
  ext g
  rw [Submonoid.mem_units_iff, ← GL2K1.mem_iff_val_mem_sigma1Submonoid,
    ← GL2K1.mem_iff_val_mem_sigma1Submonoid, inv_mem_iff, and_self]

/-- The lower right character of `K₀(I)` is the lower right character of `Σ₀(I)` on its units. -/
theorem GL2K0.lowerRight_eq_sigma0LowerRightChar (hI : I ≤ Ring.jacobson O) (g : GL2K0 I) :
    GL2K0.lowerRight I g =
      sigma0LowerRightChar I hI
        ⟨((g : GL (Fin 2) O) : Matrix (Fin 2) (Fin 2) O),
          (GL2K0.mem_iff_val_mem_sigma0Submonoid hI).mp g.property⟩ :=
  Units.ext (by simp)

/-! ### The coset representatives of the double coset of `diag(π, 1)` -/

variable {R K : Type*} [CommRing R] [CommRing K] [Algebra R K] {ϖ : R} {π : Kˣ}

/-- For `c ∈ I`, the matrix `x_c = !![π, 0; c, 1]` is the image of an element of `Σ₁(I)`,
so also of `Σ₀(I)` when `I` lies in the Jacobson radical. For `ϖ ∣ ρ` and `c = ρ α` with `α`
running over representatives of the residues modulo `ϖ`, these `x_c` are the coset
representatives of `TauCeti.GL2K0.doubleCoset_diagGL_eq_iUnion_rightCoset_lowerTriRep` and
`TauCeti.GL2K1.doubleCoset_diagGL_eq_iUnion_rightCoset_lowerTriRep`. -/
theorem coe_lowerTriRep_mem_map_sigma1Submonoid {I : Ideal R} (hπ : algebraMap R K ϖ = π) {c : R}
    (hc : c ∈ I) :
    (lowerTriRep π c : Matrix (Fin 2) (Fin 2) K) ∈
      (sigma1Submonoid I).map (algebraMap R K).mapMatrix :=
  ⟨!![ϖ, 0; c, 1], by simp [hc], (coe_lowerTriRep_eq_map hπ c).symm⟩

end TauCeti
