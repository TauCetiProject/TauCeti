/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Action
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.LocalRing.RingHom.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Lift
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.NonzeroVectors

/-!
# Vectors over a product that are nonzero at every place

For finite types `m`, `P`, and `𝔽` with `0 : 𝔽`, `TauCeti.piNonzeroVectors m P 𝔽` is the finset
of the vectors `y` of `m → P → 𝔽` that are nonzero at every place: for every `w : P`, the vector
`fun i ↦ y i w` of `m → 𝔽` is nonzero. These are the placewise version of the nonzero vectors
`Units.nonZeroSubMul (Matrix m m 𝔽) (m → 𝔽)`. There are `(|𝔽| ^ |m| - 1) ^ |P|` of them.

Over an arbitrary product `∀ w : P, D w` of division rings, `GL m (∀ w, D w)` acts transitively on
the vectors that are nonzero at every place (`TauCeti.exists_smul_eq_of_forall_ne_zero`), by
applying transitivity at each place (`TauCeti.exists_smul_eq_of_ne_zero`) and assembling the
matrices entrywise. In particular, every such vector is any given column of an invertible matrix
over `∀ w, D w` (`TauCeti.exists_col_eq_of_forall_ne_zero`). Along a surjective reduction onto a
product of fields `∀ w, 𝔽 w` that reflects units, such as the reduction of a product of complete
local rings onto their residue fields, it is then a column of the reduction of an integral
invertible matrix (`TauCeti.exists_map_col_eq_of_forall_ne_zero`).

## Main definitions

* `TauCeti.piNonzeroVectors`: the finset of vectors of `m → P → 𝔽` that are nonzero at every
  place.

## Main results

* `TauCeti.card_piNonzeroVectors`: there are `(|𝔽| ^ |m| - 1) ^ |P|` vectors nonzero at every
  place.
* `TauCeti.exists_smul_eq_of_forall_ne_zero`: over a product of division rings, invertible
  matrices act transitively on the vectors that are nonzero at every place.
* `TauCeti.exists_col_eq_of_forall_ne_zero`: over a product of division rings, a vector nonzero
  at every place is any given column of an invertible matrix.
* `TauCeti.exists_map_col_eq_of_forall_ne_zero`: along a surjective reduction onto a product of
  fields that reflects units, a vector nonzero at every place is any given column of the reduction
  of an integral invertible matrix.
-/

public section

open Matrix Finset

namespace TauCeti

variable {m : Type*} [Fintype m] [DecidableEq m] {P : Type*}

section Finset

variable {𝔽 : Type*} [Fintype P] [DecidableEq P] [Fintype 𝔽] [DecidableEq 𝔽] [Zero 𝔽]

variable (m P 𝔽) in
/-- The vectors of `m → P → 𝔽` that are nonzero at every place `w : P`: the placewise version of
the nonzero vectors `Units.nonZeroSubMul (Matrix m m 𝔽) (m → 𝔽)`. -/
def piNonzeroVectors : Finset (m → P → 𝔽) :=
  univ.filter fun y ↦ ∀ w, (fun i ↦ y i w) ≠ 0

@[simp]
theorem mem_piNonzeroVectors {y : m → P → 𝔽} :
    y ∈ piNonzeroVectors m P 𝔽 ↔ ∀ w, (fun i ↦ y i w) ≠ 0 := by
  simp [piNonzeroVectors]

/-- There are `(|𝔽| ^ |m| - 1) ^ |P|` vectors of `m → P → 𝔽` nonzero at every place. -/
theorem card_piNonzeroVectors :
    #(piNonzeroVectors m P 𝔽) = (Fintype.card 𝔽 ^ Fintype.card m - 1) ^ Fintype.card P := by
  rw [card_equiv (Equiv.piComm fun (_ : m) (_ : P) ↦ 𝔽)
    (t := Fintype.piFinset fun _ : P ↦ univ.filter fun v : m → 𝔽 ↦ v ≠ 0)
    (fun y ↦ by simp [Equiv.piComm])]
  simp [filter_ne']

end Finset

section DivisionRing

variable {D : P → Type*} [∀ w, DivisionRing (D w)]

/-- Over a product of division rings, invertible matrices act transitively on the vectors that are
nonzero at every place. -/
theorem exists_smul_eq_of_forall_ne_zero {v y : m → ∀ w, D w}
    (hv : ∀ w, (fun i ↦ v i w) ≠ 0) (hy : ∀ w, (fun i ↦ y i w) ≠ 0) :
    ∃ g : GL m (∀ w, D w), g • v = y := by
  choose g hg using fun w ↦ exists_smul_eq_of_ne_zero (hv w) (hy w)
  let e : GL m (∀ w, D w) ≃* ∀ w, GL m (D w) :=
    (Units.mapEquiv Matrix.piRingEquiv.toMulEquiv).trans MulEquiv.piUnits
  refine ⟨e.symm g, funext₂ fun i w ↦ ?_⟩
  simpa [e, Units.smul_def, Matrix.mulVec, dotProduct, Finset.sum_apply] using congrFun (hg w) i

/-- Over a product of division rings, a vector nonzero at every place is the column `l` of an
invertible matrix. -/
theorem exists_col_eq_of_forall_ne_zero {y : m → ∀ w, D w}
    (hy : ∀ w, (fun i ↦ y i w) ≠ 0) (l : m) :
    ∃ g : GL m (∀ w, D w), (g : Matrix m m (∀ w, D w)).col l = y := by
  obtain ⟨g, hg⟩ := exists_smul_eq_of_forall_ne_zero
    (v := Pi.single l (1 : ∀ w, D w))
    (fun w h ↦ one_ne_zero (α := D w) (by simpa using congrFun h l)) hy
  exact ⟨g, by simpa [Units.smul_def, mulVec_single_one] using hg⟩

end DivisionRing

section Field

variable {𝔽 : P → Type*} [∀ w, Field (𝔽 w)]

/-- Over a surjective reduction onto a product of fields that reflects units, a vector nonzero at
every place is the column `l` of the reduction of an integral invertible matrix. -/
theorem exists_map_col_eq_of_forall_ne_zero {A : Type*} [CommRing A]
    {red : A →+* ∀ w, 𝔽 w} [IsLocalHom red] (hred : Function.Surjective red)
    {y : m → ∀ w, 𝔽 w} (hy : ∀ w, (fun i ↦ y i w) ≠ 0) (l : m) :
    ∃ a : GL m A, (GeneralLinearGroup.map red a : Matrix m m (∀ w, 𝔽 w)).col l = y := by
  obtain ⟨g, hg⟩ := exists_col_eq_of_forall_ne_zero hy l
  obtain ⟨a, rfl⟩ := GeneralLinearGroup.map_surjective red hred g
  exact ⟨a, hg⟩

end Field

end TauCeti
