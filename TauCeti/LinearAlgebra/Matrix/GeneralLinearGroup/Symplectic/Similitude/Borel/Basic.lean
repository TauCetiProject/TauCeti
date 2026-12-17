/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Sum.Order
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.IsotropicFlag.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Similitude.KlingenLevel
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Similitude.SiegelParabolic

/-!
# The Borel subgroup of the symplectic similitude group

Let `l` be a finite linear order and write `e_i`, `f_i` for the standard symplectic basis of
`R^(l ⊕ l)`, indexed by `inl i` and `inr i`. The **flag order** (`TauCeti.GSp.flagRank`) lists the
`e_i` in increasing order and then the `f_i` in decreasing order. For `l = Fin m` this is the order
of `TauCeti.GLSymplecticFin.IsotropicFlag.flagOrder m`. The **Borel subgroup**
`TauCeti.GSp.borel l R` consists of the similitudes that are upper triangular in the flag order.

Write a similitude in blocks as `γ = (A B; C D)`. Then `γ` lies in the Borel subgroup exactly when
`A` is upper triangular and `C = 0` (`TauCeti.GSp.mem_borel_iff`). There is no condition on `D`,
because `A Dᵀ` is then a scalar matrix and `D` is lower triangular.

## Main definitions

* `TauCeti.GSp.flagRank`: the ranking of `l ⊕ l` by the flag order.
* `TauCeti.GSp.borel`: the Borel subgroup of `GSp(l ⊕ l, R)`.

## Main results

* `TauCeti.GSp.mem_borel_iff`: the description in blocks.
* `TauCeti.GSp.borel_le_siegelParabolic`, `TauCeti.GSp.borel_le_klingenParabolic`: the Borel
  subgroup lies in the Siegel parabolic and, over a field, in the Klingen parabolic of the first
  basis vector.
* `TauCeti.GSp.map_mem_borel`, `TauCeti.GSp.comap_borel`: change of ring.
* `TauCeti.GSp.inclusion_mulEquivGLSymplectic_mem_borel_iff`: for `l = Fin m`, a symplectic matrix
  lies in the Borel subgroup exactly when it lies in
  `TauCeti.GLSymplecticFin.IsotropicFlag.matrixSubgroup m`.

## References

* J. S. Milne, *Algebraic Groups* (2017), §24.6 (symplectic groups and isotropic flags).
-/

public section

open Matrix

namespace TauCeti

namespace GSp

/-! ### The flag order -/

section FlagRank

variable (l : Type*)

/-- The **flag order** on the indices of the standard symplectic basis, as a ranking: the `e_i`
come first, in increasing order, and the `f_i` follow in decreasing order. -/
def flagRank (x : l ⊕ l) : l ⊕ₗ lᵒᵈ :=
  toLex (x.map id OrderDual.toDual)

/-- Different basis vectors have different ranks in flag order. -/
theorem flagRank_injective : Function.Injective (flagRank l) :=
  toLex.injective.comp (Sum.map_injective.2 ⟨Function.injective_id, OrderDual.toDual.injective⟩)

variable {l} [LT l]

/-- The flag order is the given order on the `e_i`. -/
@[simp]
theorem flagRank_inl_lt_inl_iff {i j : l} :
    flagRank l (Sum.inl i) < flagRank l (Sum.inl j) ↔ i < j := by
  simp [flagRank]

/-- The flag order is the reversed order on the `f_i`. -/
@[simp]
theorem flagRank_inr_lt_inr_iff {i j : l} :
    flagRank l (Sum.inr i) < flagRank l (Sum.inr j) ↔ j < i := by
  simp [flagRank]

/-- Every `e_i` comes before every `f_j` in flag order. -/
@[simp]
theorem flagRank_inl_lt_inr (i j : l) : flagRank l (Sum.inl i) < flagRank l (Sum.inr j) := by
  simp [flagRank]

/-- No `f_i` comes before an `e_j` in flag order. -/
@[simp]
theorem not_flagRank_inr_lt_inl (i j : l) : ¬flagRank l (Sum.inr i) < flagRank l (Sum.inl j) := by
  simp [flagRank]

end FlagRank

/-! ### The Borel subgroup -/

section Borel

variable (l R : Type*) [Fintype l] [LinearOrder l] [CommRing R]

/-- The **Borel subgroup** of `GSp(l ⊕ l, R)`: the similitudes that are upper triangular in flag
order. -/
def borel : Subgroup (GSp l R) :=
  (blockTriangularGroup R (flagRank l)).comap (GSp l R).subtype

variable {l R} {M : GSp l R}

/-- A similitude lies in the Borel subgroup exactly when its entries below the diagonal in flag
order vanish. -/
theorem mem_borel_iff_blockTriangular :
    M ∈ borel l R ↔
      ((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R).BlockTriangular (flagRank l) := by
  rw [borel, Subgroup.mem_comap, Subgroup.coe_subtype, mem_blockTriangularGroup_iff]

/-- **The Borel subgroup in blocks**: `(A B; C D)` lies in the Borel subgroup exactly when `A` is
upper triangular and `C = 0`. -/
@[simp]
theorem mem_borel_iff :
    M ∈ borel l R ↔
      ((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R).toBlocks₁₁.IsUpperTriangular ∧
        ((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R).toBlocks₂₁ = 0 := by
  rw [mem_borel_iff_blockTriangular]
  refine ⟨fun h ↦ ⟨fun i j hij ↦ ?_, ?_⟩, ?_⟩
  · rw [toBlocks₁₁, of_apply]
    exact h (flagRank_inl_lt_inl_iff.mpr hij)
  · ext i j
    rw [toBlocks₂₁, of_apply, Matrix.zero_apply]
    exact h (flagRank_inl_lt_inr j i)
  rintro ⟨hA, hC⟩
  obtain _ | _ := isEmpty_or_nonempty l
  · exact fun i ↦ isEmptyElim i
  -- `A Dᵀ` is a scalar matrix and `A⁻¹` is upper triangular, so `D` is lower triangular.
  set A : GL l R := upperLeftHom l R ⟨M, mem_siegelParabolic_iff.2 hC⟩
  set D := ((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R).toBlocks₂₂
  have hAD : (A : Matrix l l R) * Dᵀ = (multiplier l R M : R) • 1 := by
    simpa [A] using toBlocks₁₁_mul_transpose_toBlocks₂₂_of_toBlocks₂₁_eq_zero hC
  have hD : Dᵀ = (multiplier l R M : R) • ((A⁻¹ : GL l R) : Matrix l l R) := by
    rw [← Matrix.one_mul Dᵀ, ← Units.inv_mul A, Matrix.mul_assoc, hAD, Matrix.mul_smul,
      Matrix.mul_one]
  have hA' : A⁻¹ ∈ upperTriangularGroup l R :=
    inv_mem (UpperTriangularGroup.mem_iff.2 (by simpa [A] using hA))
  rintro (i | i) (j | j) hij
  · have h := hA (flagRank_inl_lt_inl_iff.mp hij)
    rwa [toBlocks₁₁, of_apply] at h
  · exact absurd hij (not_flagRank_inr_lt_inl j i)
  · have h := congrFun (congrFun hC i) j
    rwa [toBlocks₂₁, of_apply, Matrix.zero_apply] at h
  · have h : Dᵀ j i = 0 := by
      rw [hD, Matrix.smul_apply,
        UpperTriangularGroup.mem_iff.1 hA' (flagRank_inr_lt_inr_iff.mp hij), smul_zero]
    simpa [D, toBlocks₂₂] using h

variable (l R) in
/-- For nonempty `l`, the Borel subgroup lies in the Siegel parabolic subgroup. -/
theorem borel_le_siegelParabolic [Nonempty l] : borel l R ≤ siegelParabolic l R :=
  fun _ hM ↦ mem_siegelParabolic_iff.2 (mem_borel_iff.1 hM).2

/-- Over a field, the Borel subgroup lies in the Klingen parabolic subgroup of the first basis
vector: it stabilises the line of `e_i` when `i` is the least index. -/
theorem borel_le_klingenParabolic {K : Type*} [Field K] {i : l} (hi : IsBot i) :
    borel l K ≤ klingenParabolic l K i := by
  intro M hM
  rw [mem_borel_iff_blockTriangular] at hM
  refine mem_klingenParabolic_iff.2 fun k hk ↦ hM ?_
  rcases k with k | k
  · exact flagRank_inl_lt_inl_iff.2 ((hi k).lt_of_ne fun h ↦ hk (congrArg Sum.inl h.symm))
  · exact flagRank_inl_lt_inr i k

section Map

variable {S : Type*} [CommRing S]

/-- A ring morphism carries the Borel subgroup into the Borel subgroup. -/
theorem map_mem_borel (f : R →+* S) (hM : M ∈ borel l R) : map l f M ∈ borel l S := by
  rw [mem_borel_iff_blockTriangular] at hM ⊢
  intro i j hij
  simp [hM hij]

/-- Along an injective ring morphism, the Borel subgroup is the preimage of the Borel subgroup. -/
theorem comap_borel {f : R →+* S} (hf : Function.Injective f) :
    (borel l S).comap (map l f) = borel l R := by
  refine le_antisymm (fun M hM ↦ ?_) fun M hM ↦ map_mem_borel f hM
  rw [Subgroup.mem_comap, mem_borel_iff_blockTriangular] at hM
  exact mem_borel_iff_blockTriangular.2 fun i j hij ↦ hf (by simpa using hM hij)

end Map

end Borel

/-! ### Comparison with the isotropic flag subgroup of the symplectic group -/

/-- For `l = Fin m`, a symplectic matrix lies in the Borel subgroup of `GSp` exactly when it lies in
the isotropic flag subgroup `TauCeti.GLSymplecticFin.IsotropicFlag.matrixSubgroup m`. -/
theorem inclusion_mulEquivGLSymplectic_mem_borel_iff {R : Type*} [CommRing R] {m : ℕ}
    {M : GLSymplecticFin m R} :
    Subgroup.inclusion (GLSymplectic_le_GSp (Fin m) R)
        (GLSymplecticFin.mulEquivGLSymplectic m R M) ∈ borel (Fin m) R ↔
      M ∈ GLSymplecticFin.IsotropicFlag.matrixSubgroup m := by
  rw [mem_borel_iff, GLSymplecticFin.IsotropicFlag.mem_matrixSubgroup_iff_castAdd]
  simp [Matrix.BlockTriangular, toBlocks₁₁, toBlocks₂₁, ← Matrix.ext_iff]

end GSp

end TauCeti
