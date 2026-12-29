/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Similitude.Borel.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Similitude.Torus

/-!
# The diagonal torus and the Borel subgroup of the symplectic similitude group

The diagonal torus `T(R)` of `GSp(l ⊕ l, R)` (`TauCeti.GSp.torus`) is the Levi quotient of the Borel
subgroup: the diagonal of the elements of the Borel subgroup (`TauCeti.GSp.borelDiag`) takes values
in it, and the diagonal similitudes (`TauCeti.GSp.ofTorus`) split this map, so the diagonal maps the
Borel subgroup onto the torus (`TauCeti.GSp.range_borelDiag`). It is the target of the character
whose kernel is the subgroup of an Iwahori level subgroup with unipotent upper triangular reduction.

## Main definitions

* `TauCeti.GSp.ofTorus`: the diagonal similitude `diag(t)`, a homomorphism into the Borel subgroup.

## Main results

* `TauCeti.GSp.borelDiag_ofTorus`, `TauCeti.GSp.range_borelDiag`: the diagonal similitudes split
  the diagonal of the Borel subgroup, whose range is the torus.

## References

* J. S. Milne, *Algebraic Groups* (2017), §21.e and §24.6 (split tori, Borel subgroups and the
  symplectic group).
-/

public section

open Matrix

namespace TauCeti

namespace GSp

variable {l R : Type*} [Fintype l] [LinearOrder l] [CommRing R]

variable (l R) in
/-- The **diagonal similitude** `diag(t)` of an element `t` of the torus, as a homomorphism into
the Borel subgroup. It splits the diagonal `TauCeti.GSp.borelDiag`
(`TauCeti.GSp.borelDiag_ofTorus`). -/
noncomputable def ofTorus : torus l Rˣ →* borel l R :=
  (diagonalHom l R).codRestrict (borel l R) fun t ↦
    mem_borel_iff_blockTriangular.2 (coe_diagonalHom t ▸ blockTriangular_diagonal _)

/-- As a similitude, `TauCeti.GSp.ofTorus t` is `TauCeti.GSp.diagonalHom t`. -/
theorem coe_ofTorus_eq_diagonalHom (t : torus l Rˣ) :
    (ofTorus l R t : GSp l R) = diagonalHom l R t :=
  (rfl)

/-- The underlying matrix of `TauCeti.GSp.ofTorus t` is the diagonal matrix `diag(t)`. -/
@[simp]
theorem coe_ofTorus (t : torus l Rˣ) :
    (((ofTorus l R t : GSp l R) : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) =
      diagonal fun j ↦ ((t : l ⊕ l → Rˣ) j : R) := by
  rw [coe_ofTorus_eq_diagonalHom, coe_diagonalHom]

/-- The multiplier of the diagonal similitude `diag(t)` is `t_{inl i} t_{inr i}`, for any `i`. -/
theorem multiplier_ofTorus [Nonempty l] (t : torus l Rˣ) (i : l) :
    multiplier l R (ofTorus l R t) = (t : l ⊕ l → Rˣ) (Sum.inl i) * (t : l ⊕ l → Rˣ) (Sum.inr i) :=
  multiplier_diagonalHom t i

/-- **The diagonal similitudes split the diagonal of the Borel subgroup**: the diagonal of `diag(t)`
is `t`. -/
@[simp]
theorem borelDiag_ofTorus (t : torus l Rˣ) : borelDiag l R (ofTorus l R t) = t := by
  ext j
  simp

/-- The diagonal of an element of the Borel subgroup lies in the torus `T(R)`. -/
theorem borelDiag_mem_torus (b : borel l R) : borelDiag l R b ∈ torus l Rˣ := by
  obtain _ | _ := isEmpty_or_nonempty l
  · exact mem_torus_iff.2 fun i ↦ isEmptyElim i
  -- Write `γ = (A B; 0 D)`. Then `A Dᵀ` is the scalar matrix of the multiplier, and since `A` and
  -- `Dᵀ` are upper triangular, its diagonal entries are the products `A_{ii} D_{ii}`.
  have hb := mem_borel_iff_blockTriangular.1 b.property
  have hA := (mem_borel_iff.1 b.property).1
  have hD :
      (((b : GSp l R) : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R).toBlocks₂₂ᵀ.IsUpperTriangular :=
    fun i k hk ↦ hb (flagRank_inr_lt_inr_iff.2 hk)
  have hAD :=
    toBlocks₁₁_mul_transpose_toBlocks₂₂_of_toBlocks₂₁_eq_zero (mem_borel_iff.1 b.property).2
  have hdiag (i : l) : (((b : GSp l R) : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R)
      (Sum.inl i) (Sum.inl i) *
        (((b : GSp l R) : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) (Sum.inr i) (Sum.inr i) =
      multiplier l R b := by
    have h := congrFun (hA.diag_mul hD) i
    rw [hAD] at h
    simpa [toBlocks₁₁, toBlocks₂₂] using h.symm
  refine mem_torus_iff.2 fun i j ↦ ?_
  ext
  simp [hdiag]

/-- **The diagonal maps the Borel subgroup onto the torus.** -/
theorem range_borelDiag : (borelDiag l R).range = torus l Rˣ := by
  refine le_antisymm ?_ fun t ht ↦ ⟨ofTorus l R ⟨t, ht⟩, by simp⟩
  rintro _ ⟨b, rfl⟩
  exact borelDiag_mem_torus b

end GSp

end TauCeti
