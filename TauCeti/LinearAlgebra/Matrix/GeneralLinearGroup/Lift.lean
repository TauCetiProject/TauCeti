/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.LocalRing.RingHom.Basic
import TauCeti.LinearAlgebra.Matrix.Defs
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.EntriesAndInv
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse

/-!
# Lifting invertible matrices

An invertible matrix lifts along a surjective ring homomorphism that reflects units, such as the
quotient map by an ideal contained in the Jacobson radical: lift its entries arbitrarily, and the
determinant of the lift is a unit because its image is one.

This is the general-linear counterpart of `Matrix.SpecialLinearGroup.map_surjective`. It makes
reduction `GL_n(O) → GL_n(O ⧸ I)` surjective over a local ring `O`, so that indices of
congruence subgroups of `GL_n(O)` can be computed over `O ⧸ I`.

## Main declarations

* `Matrix.GeneralLinearGroup.map_surjective`: a surjective ring homomorphism that reflects units
  is surjective on general linear groups.
* `Matrix.GeneralLinearGroup.map_surjective_of_units_map`: a ring homomorphism that is surjective
  on units and on special linear groups is surjective on general linear groups. This applies to
  `ℤ/Nℤ → ℤ/Mℤ`, which does not reflect units.
* `Matrix.GeneralLinearGroup.exists_toCols₁_eq_and_map_eq`,
  `Matrix.GeneralLinearGroup.exists_toRows₂_eq_and_map_eq`: the lift can be chosen with prescribed
  first columns, or with prescribed last rows (the statement for columns is adapted from
  `New.exists_map_coe_eq_firstCols` in `src/Lib/General/LinearAlgebra/PartnerAlgebra.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, Apache 2.0,
  descended from https://github.com/lsernau/grh-lean).
* `Matrix.GeneralLinearGroup.exists_isUnit_inv_apply_and_apply`: in `GL_n(R)` over a commutative
  local ring `R`, every column `i` has a row `r` where both `g⁻¹ i r` and `g r i` are units
  (adapted from `New.exists_v_entry_eq_one_of_mem_intGL` in
  `src/Lib/LocalGL/Iwahori/SphericalExponents.lean` of grh-lean,
  https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC).
-/

public section

namespace Matrix.GeneralLinearGroup

variable {n : Type*} [DecidableEq n] [Fintype n] {R S : Type*} [CommRing R] [CommRing S]

/-- A surjective ring homomorphism that reflects units induces a surjection on general linear
groups, including for an empty index type. -/
theorem map_surjective (φ : R →+* S) [IsLocalHom φ] (hφ : Function.Surjective φ) :
    Function.Surjective (map (n := n) φ) :=
  IsLocalRing.surjective_units_map_of_local_ringHom (φ.mapMatrix (m := n))
    (Matrix.map_surjective hφ) inferInstance

/-- **Lifting through the determinant.** A ring homomorphism that is surjective on units and on
special linear groups is surjective on general linear groups: a lift of the determinant is the
determinant of an invertible matrix, and what remains has determinant one. -/
theorem map_surjective_of_units_map (φ : R →+* S)
    (hu : Function.Surjective (Units.map (φ : R →* S)))
    (hs : Function.Surjective (SpecialLinearGroup.map (n := n) φ)) :
    Function.Surjective (map (n := n) φ) := by
  intro g
  cases isEmpty_or_nonempty n
  · exact ⟨1, Subsingleton.elim _ _⟩
  obtain ⟨u, hu⟩ := hu (det g)
  obtain ⟨D, rfl⟩ := det_surjective (n := n) u
  have hdet : det (g * (map φ D)⁻¹) = 1 := by
    rw [map_mul, map_inv, GeneralLinearGroup.map_det, ← hu]
    exact mul_inv_cancel _
  obtain ⟨γ, hγ⟩ := hs (SpecialLinearGroup.toGLKerEquiv.symm ⟨_, hdet⟩)
  refine ⟨SpecialLinearGroup.toGL γ * D, ?_⟩
  rw [map_mul, ← eq_mul_inv_iff_mul_eq]
  ext i j
  simpa using congrArg (fun A : SpecialLinearGroup n S ↦ A i j) hγ

section Blocks

variable {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b] (φ : R →+* S)
  [IsLocalHom φ]

/-- **Lifting with prescribed first columns.** Let `φ : R → S` be a surjective ring homomorphism
that reflects units. If the first columns of `g ∈ GL(S)` are the image of a matrix `M` over `R`,
then `g` lifts to an invertible matrix over `R` with first columns `M`. -/
theorem exists_toCols₁_eq_and_map_eq (hφ : Function.Surjective φ) {g : GL (b ⊕ a) S}
    {M : Matrix (b ⊕ a) b R} (hM : g.val.toCols₁ = M.map φ) :
    ∃ h : GL (b ⊕ a) R, h.val.toCols₁ = M ∧ map φ h = g := by
  obtain ⟨N, hN : N.map φ = g.val.toCols₂⟩ := Matrix.map_surjective hφ g.val.toCols₂
  have hmap : (fromCols M N).map φ = g.val := by
    rw [fromCols_map, hN, ← hM, fromCols_toCols]
  obtain ⟨h, hh⟩ := (Matrix.isUnit_map_iff φ _).1 (hmap ▸ g.isUnit)
  exact ⟨h, by rw [hh, toCols₁_fromCols], Units.ext (by rw [val_map_apply, hh, hmap])⟩

/-- **Lifting with prescribed last rows.** Let `φ : R → S` be a surjective ring homomorphism
that reflects units. If the last rows of `g ∈ GL(S)` are the image of a matrix `M` over `R`,
then `g` lifts to an invertible matrix over `R` with last rows `M`. -/
theorem exists_toRows₂_eq_and_map_eq (hφ : Function.Surjective φ) {g : GL (b ⊕ a) S}
    {M : Matrix a (b ⊕ a) R} (hM : g.val.toRows₂ = M.map φ) :
    ∃ h : GL (b ⊕ a) R, h.val.toRows₂ = M ∧ map φ h = g := by
  obtain ⟨N, hN : N.map φ = g.val.toRows₁⟩ := Matrix.map_surjective hφ g.val.toRows₁
  have hmap : (fromRows N M).map φ = g.val := by
    rw [fromRows_map, hN, ← hM, fromRows_toRows]
  obtain ⟨h, hh⟩ := (Matrix.isUnit_map_iff φ _).1 (hmap ▸ g.isUnit)
  exact ⟨h, by rw [hh, toRows₂_fromRows], Units.ext (by rw [val_map_apply, hh, hmap])⟩

end Blocks

/-- For an invertible matrix `g : GL n R` over a commutative local ring `R` and any index `i : n`,
there is an index `r : n` such that both `(g⁻¹) i r` and `g r i` are units. -/
theorem exists_isUnit_inv_apply_and_apply [IsLocalRing R] (g : GL n R) (i : n) :
    ∃ r : n, IsUnit (((g⁻¹ : GL n R) : Matrix n n R) i r) ∧ IsUnit ((g : Matrix n n R) r i) := by
  have h1 : ∑ r : n, ((g⁻¹ : GL n R) : Matrix n n R) i r * (g : Matrix n n R) r i = 1 := by
    simpa only [inv_inv] using g⁻¹.sum_mul_inv_apply_self i
  obtain ⟨r, -, hr⟩ := IsLocalRing.exists_of_isUnit_sum (s := Finset.univ) (h1 ▸ isUnit_one)
  exact ⟨r, isUnit_of_mul_isUnit_left hr, isUnit_of_mul_isUnit_right hr⟩

end Matrix.GeneralLinearGroup
