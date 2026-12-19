/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Invertibility of the matrix of conjugates of a basis

Let `M` be a `K`-algebra with a finite basis `b` indexed by `ι`, and let `g j` for
`j : ι` be pairwise distinct `K`-algebra maps `M → L` into a field. Dedekind's lemma on the
independence of characters says that the maps `g j` are linearly independent over `L`.
This file turns it into the statement that the square matrix with entries `c j * g j (b i)` is
invertible, for every family `c` of units of `L`.

The second statement applies this to the powers `φ ^ j`, `j < k`, of an automorphism `φ` of `L`
that fixes `K`, and then applies a ring homomorphism `ψ` from `L` to a field to every entry.

## Main results

* `Module.Basis.isUnit_det_units_mul_apply`: the matrix `(c j * g j (b i))` has a unit
  determinant when the algebra maps `g j` are pairwise distinct.
* `IntermediateField.isUnit_det_map_mul_pow_apply`: the matrix `(ψ (c j * (φ ^ j) (b i)))`
  has a unit determinant when the restrictions of `φ ^ j`, `j < k`, to `M` are pairwise distinct.

## References

* L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge p-adique*,
  Astérisque 406 (2018), Section 8.2.
-/

public section

namespace Module.Basis

variable {ι K M L : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring K] [Semiring M] [Field L]
  [Algebra K M] [Algebra K L]

/-- **The matrix of conjugates of a basis is invertible.** Let `b` be a basis of a `K`-algebra `M`
indexed by `ι`, let `g j` be pairwise distinct `K`-algebra maps `M → L`, and let `c j` be units
of `L`. Then the matrix with entries `c j * g j (b i)` has a unit determinant. -/
theorem isUnit_det_units_mul_apply (b : Basis ι K M) {g : ι → M →ₐ[K] L}
    (hg : Function.Injective g) (c : ι → Lˣ) :
    IsUnit (Matrix.of fun j i => (c j : L) * g j (b i)).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_row_iff_isUnit]
  -- Dedekind's lemma: the maps `g j` are linearly independent over `L`.
  have hli := (linearIndependent_algHom_toLinearMap K M L).comp g hg
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro v hv j
  -- A relation between the rows is a relation between the maps `g j`, rescaled by the units.
  have hv' : ∑ j, (v j * (c j : L)) • (g j).toLinearMap = 0 := by
    refine b.ext fun i => ?_
    simpa [Finset.sum_apply, mul_assoc] using congr_fun hv i
  have h : v j * (c j : L) = 0 := hli (fun j => v j * (c j : L)) hv' j
  exact (mul_eq_zero.mp h).resolve_right (c j).ne_zero

end Module.Basis

namespace IntermediateField

variable {K L L' : Type*} [Field K] [Field L] [Field L'] [Algebra K L]

/-- Let `M` be an intermediate field of `L / K`, let `b` be a `K`-basis of `M` with `k` elements,
and let `φ` be a `K`-automorphism of `L` whose powers `φ ^ j`, `j < k`, have pairwise distinct
restrictions to `M`. For units `c j` of `L` and a ring homomorphism `ψ` from `L` to a field, the
matrix with entries `ψ (c j * (φ ^ j) (b i))` has a unit determinant. -/
theorem isUnit_det_map_mul_pow_apply (M : IntermediateField K L) (φ : L ≃ₐ[K] L) {k : ℕ}
    (hφ : Function.Injective fun j : Fin k => (φ ^ (j : ℕ)).toAlgHom.comp M.val)
    (b : Module.Basis (Fin k) K M) (c : Fin k → Lˣ) (ψ : L →+* L') :
    IsUnit (Matrix.of fun (j i : Fin k) => ψ ((c j : L) * (φ ^ (j : ℕ)) (b i : L))).det := by
  have h := (b.isUnit_det_units_mul_apply hφ c).map ψ
  rw [RingHom.map_det] at h
  -- Applying `ψ` entrywise to the matrix of `h` gives the matrix of the statement.
  have e : ψ.mapMatrix (Matrix.of fun (j i : Fin k) =>
      (c j : L) * ((φ ^ (j : ℕ)).toAlgHom.comp M.val) (b i)) =
      Matrix.of fun (j i : Fin k) => ψ ((c j : L) * (φ ^ (j : ℕ)) (b i : L)) := by
    ext j i
    simp
  rw [← e]
  exact h

end IntermediateField
