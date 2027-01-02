/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Ideal
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Diagonal
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Equivalence
public import TauCeti.RingTheory.Ideal.PrincipalUnitGroup
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map

/-!
# Congruence subgroups of `GL n R` over a noncommutative ring

Let `R` be a possibly noncommutative ring, `I` a two-sided ideal of `R` and `n` a finite index
type. The **congruence subgroup** `GLₙ(R, I)` consists of the invertible matrices congruent to the
identity modulo `I`. It is the kernel of reduction `GLₙ(R) → GLₙ(R ⧸ I)`, and also the principal
unit group of the two-sided ideal `Mₙ(I)` of the matrix ring `Mₙ(R)`.

Over a commutative ring, `Matrix.GeneralLinearGroup.map` applies a ring homomorphism to invertible
matrices, and `Matrix.GeneralLinearGroup.mem_ker_map_quotientMk_iff` describes the kernel of
reduction modulo an `Ideal`. That map is only defined for commutative rings, so reduction is
written here as `Units.map` of `RingHom.mapMatrix`. Over a commutative ring the two kernels agree
(`TauCeti.congruenceSubgroupGL_toTwoSided`).

## Main definitions

* `TauCeti.congruenceSubgroupGL`: the congruence subgroup `GLₙ(R, I)` of `GL n R`.

## Main results

* `TauCeti.mem_congruenceSubgroupGL_iff`: membership in `GLₙ(R, I)` is entrywise congruence to the
  identity.
* `TauCeti.congruenceSubgroupGL_eq_principalUnitGroup`: `GLₙ(R, I)` is the principal unit group of
  the matrix ideal `Mₙ(I)`.
* `TauCeti.congruenceSubgroupGL_toTwoSided`: over a commutative ring, `GLₙ(A, I)` is the kernel of
  `GLₙ(A) → GLₙ(A ⧸ I)`.
* `RingHom.ker_unitsMap_mapMatrix`: the kernel of `GLₙ(R) → GLₙ(S)` along any ring homomorphism
  `f` is `GLₙ(R, ker f)`.
* `RingHom.map_congruenceSubgroupGL_le`: a morphism of pairs `(R, I) → (S, J)` carries `GLₙ(R, I)`
  into `GLₙ(S, J)`.
* `RingHom.range_map_le_normalizer_map_ker_map_quotientMk`: for a homomorphism `A → B` of
  commutative rings, the image of `GLₙ(A)` in `GLₙ(B)` normalizes that of a congruence subgroup.
* `TauCeti.fromBlocksGL_mem_congruenceSubgroupGL_iff`,
  `Equiv.reindexGL_mem_congruenceSubgroupGL_iff`: behaviour under block sums and relabelling.
-/

public section

noncomputable section

open Matrix TwoSidedIdeal

/-- An invertible matrix is sent to the identity by entrywise application of a ring homomorphism
`f` exactly when every entry of its difference with the identity matrix lies in the kernel of
`f`. -/
theorem RingHom.mem_ker_unitsMap_mapMatrix_iff {n R S : Type*} [DecidableEq n] [Fintype n]
    [Ring R] [Semiring S] (f : R →+* S) {u : GL n R} :
    u ∈ (Units.map (f.mapMatrix (m := n)).toMonoidHom).ker ↔
      ∀ i j, (u : Matrix n n R) i j - (1 : Matrix n n R) i j ∈ TwoSidedIdeal.ker f := by
  rw [MonoidHom.mem_ker, Units.ext_iff, ← Matrix.ext_iff]
  simp [← TwoSidedIdeal.rel_iff, TwoSidedIdeal.ker_ringCon, Matrix.one_apply, apply_ite f]

namespace TauCeti

variable {n m : Type*} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m] {R : Type*}
  [Ring R] {I J : TwoSidedIdeal R}

variable (n I) in
/-- The **congruence subgroup** `GLₙ(R, I)` of `GL n R` for a two-sided ideal `I`: the kernel of
reduction modulo `I`, that is the invertible matrices congruent to the identity modulo `I`. -/
def congruenceSubgroupGL : Subgroup (GL n R) :=
  (Units.map (I.ringCon.mk'.mapMatrix (m := n)).toMonoidHom).ker

variable (n I) in
/-- The congruence subgroup is the kernel of reduction modulo `I`. -/
theorem congruenceSubgroupGL_def :
    congruenceSubgroupGL n I = (Units.map (I.ringCon.mk'.mapMatrix (m := n)).toMonoidHom).ker :=
  (rfl)

/-- The congruence subgroup is normal in `GL n R`. -/
instance congruenceSubgroupGL_normal : (congruenceSubgroupGL n I).Normal :=
  MonoidHom.normal_ker _

/-- An invertible matrix lies in the congruence subgroup of `I` exactly when its reduction
modulo `I` is the identity. -/
theorem mem_congruenceSubgroupGL_iff_map_eq_one {u : GL n R} :
    u ∈ congruenceSubgroupGL n I ↔
      Units.map (I.ringCon.mk'.mapMatrix (m := n)).toMonoidHom u = 1 := by
  rw [congruenceSubgroupGL_def, MonoidHom.mem_ker]

/-- An invertible matrix lies in the congruence subgroup of `I` exactly when every entry of its
difference with the identity matrix lies in `I`. -/
theorem mem_congruenceSubgroupGL_iff {u : GL n R} :
    u ∈ congruenceSubgroupGL n I ↔
      ∀ i j, (u : Matrix n n R) i j - (1 : Matrix n n R) i j ∈ I := by
  rw [congruenceSubgroupGL_def, RingHom.mem_ker_unitsMap_mapMatrix_iff, ker_ringCon_mk']

variable (n I) in
/-- The congruence subgroup of `I` is the principal unit group of the ideal of matrices with
entries in `I`. -/
theorem congruenceSubgroupGL_eq_principalUnitGroup :
    congruenceSubgroupGL n I = (I.matrix n).asIdeal.principalUnitGroup := by
  ext u
  simp [mem_congruenceSubgroupGL_iff, mem_asIdeal, mem_matrix]

variable (n) in
/-- For an ideal `I` of a commutative ring `A`, the congruence subgroup `GLₙ(A, I)` is the kernel of
`Matrix.GeneralLinearGroup.map` for the quotient map `A → A ⧸ I`. -/
theorem congruenceSubgroupGL_toTwoSided {A : Type*} [CommRing A] (I : Ideal A) :
    congruenceSubgroupGL n I.toTwoSided =
      (Matrix.GeneralLinearGroup.map (n := n) (Ideal.Quotient.mk I)).ker := by
  ext u
  simp only [mem_congruenceSubgroupGL_iff, Matrix.GeneralLinearGroup.mem_ker_map_quotientMk_iff,
    Ideal.mem_toTwoSided]

/-- The congruence subgroup grows with the ideal. -/
theorem congruenceSubgroupGL_mono (h : I ≤ J) :
    congruenceSubgroupGL n I ≤ congruenceSubgroupGL n J := by
  simp only [congruenceSubgroupGL_eq_principalUnitGroup]
  exact Ideal.principalUnitGroup_mono (asIdeal.monotone (matrix_monotone n h))

/-- Only the identity matrix is congruent to the identity modulo the zero ideal. -/
@[simp]
theorem congruenceSubgroupGL_bot : congruenceSubgroupGL n (⊥ : TwoSidedIdeal R) = ⊥ := by
  rw [congruenceSubgroupGL_eq_principalUnitGroup, matrix_bot, bot_asIdeal,
    Ideal.principalUnitGroup_bot]

/-- Every invertible matrix is congruent to the identity modulo the unit ideal. -/
@[simp]
theorem congruenceSubgroupGL_top : congruenceSubgroupGL n (⊤ : TwoSidedIdeal R) = ⊤ := by
  rw [congruenceSubgroupGL_eq_principalUnitGroup, matrix_top, top_asIdeal,
    Ideal.principalUnitGroup_top]

/-- A block diagonal matrix `u ⊕ v` is congruent to the identity modulo `I` exactly when both `u`
and `v` are. -/
@[simp]
theorem fromBlocksGL_mem_congruenceSubgroupGL_iff {u : GL n R} {v : GL m R} :
    fromBlocksGL (u, v) ∈ congruenceSubgroupGL (n ⊕ m) I ↔
      u ∈ congruenceSubgroupGL n I ∧ v ∈ congruenceSubgroupGL m I := by
  simp [mem_congruenceSubgroupGL_iff, Matrix.one_apply]

end TauCeti

namespace RingHom

open TauCeti

variable {n R S : Type*} [DecidableEq n] [Fintype n] [Ring R]

/-- The kernel of entrywise application of a ring homomorphism `f` to invertible matrices is the
congruence subgroup of the kernel of `f`. -/
theorem ker_unitsMap_mapMatrix [Semiring S] (f : R →+* S) :
    (Units.map (f.mapMatrix (m := n)).toMonoidHom).ker =
      congruenceSubgroupGL n (TwoSidedIdeal.ker f) :=
  Subgroup.ext fun _ ↦ f.mem_ker_unitsMap_mapMatrix_iff.trans mem_congruenceSubgroupGL_iff.symm

/-- A morphism of pairs `(R, I) → (S, J)` carries `GLₙ(R, I)` into `GLₙ(S, J)`. -/
theorem map_congruenceSubgroupGL_le [Ring S] {I : TwoSidedIdeal R} {J : TwoSidedIdeal S}
    (f : R →+* S) (h : I ≤ J.comap f) :
    (congruenceSubgroupGL n I).map (Units.map (f.mapMatrix (m := n)).toMonoidHom) ≤
      congruenceSubgroupGL n J := by
  refine Subgroup.map_le_iff_le_comap.2 fun u hu ↦ mem_congruenceSubgroupGL_iff.2 fun i j ↦ ?_
  simpa [Matrix.one_apply, apply_ite f] using
    (mem_comap f).1 (h (mem_congruenceSubgroupGL_iff.1 hu i j))

/-- For a homomorphism `f : A → B` of commutative rings and an ideal `I` of `A`, the image of
`GLₙ(A)` in `GLₙ(B)` normalizes the image of the congruence subgroup `ker (GLₙ(A) → GLₙ(A ⧸ I))`. -/
theorem range_map_le_normalizer_map_ker_map_quotientMk {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (I : Ideal A) :
    (GeneralLinearGroup.map (n := n) f).range ≤ Subgroup.normalizer
      ((GeneralLinearGroup.map (n := n) (Ideal.Quotient.mk I)).ker.map
        (GeneralLinearGroup.map f) : Set (GL n B)) := by
  rw [MonoidHom.range_eq_map, ← Subgroup.normalizer_eq_top
    (H := (GeneralLinearGroup.map (n := n) (Ideal.Quotient.mk I)).ker)]
  exact Subgroup.le_normalizer_map _

end RingHom

namespace Equiv

open TauCeti

variable {n m : Type*} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m] {R : Type*}
  [Ring R] {I : TwoSidedIdeal R}

/-- Relabelling the indices along an equivalence does not change whether an invertible matrix is
congruent to the identity modulo `I`. -/
@[simp]
theorem reindexGL_mem_congruenceSubgroupGL_iff (e : n ≃ m) {u : GL n R} :
    e.reindexGL R u ∈ congruenceSubgroupGL m I ↔ u ∈ congruenceSubgroupGL n I := by
  simp only [mem_congruenceSubgroupGL_iff]
  exact ⟨fun h i j ↦ by simpa [Matrix.one_apply] using h (e i) (e j),
    fun h i j ↦ by simpa [Matrix.one_apply] using h (e.symm i) (e.symm j)⟩

end Equiv
