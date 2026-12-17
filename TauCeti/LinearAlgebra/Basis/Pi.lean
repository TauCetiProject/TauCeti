/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Pi
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Basic.Finite.Sum
import Mathlib.LinearAlgebra.Prod

/-!
# Coordinates of tuples in a finite basis

A finite basis `b` of `M`, indexed by `ι`, identifies `M` with `ι → R` through
`Module.Basis.equivFun`. Applying this to each entry of a `J`-indexed tuple and uncurrying
identifies `J → M` with functions on `J × ι`; the index type `J` need not be finite.

For a basis indexed by `ι ⊕ κ`, the two blocks give coordinate maps into `M` with
independent images. The two index types may have different cardinalities.

Over a family of rings `A o`, the product ring `∀ o, A o` acts on a product `∀ o, M o` of
`A o`-modules componentwise (`Pi.module'`). If every `M o` has a basis indexed by the same finite
type `ι`, the vectors `fun o ↦ b o i` form a basis of the product over the product ring. The family
of rings need not be finite. This is how a module over a product of rings, such as the centre of
an algebra split by central idempotents, is shown to be free of a uniform rank.

## Main results

* `Module.Basis.sumInlCoord` and `Module.Basis.sumInrCoord` embed the two coordinate
  blocks of a sum-indexed basis. Their images intersect only at zero.
* `Module.Basis.piEquivFun`: the coordinates of `J`-indexed tuples in a finite basis.
* `Module.Basis.piEquivFun_apply`: each coordinate of a tuple is a basis coordinate of an entry.
* `Module.Basis.repr_piEquivFun_symm_apply`: the tuple with prescribed coordinates has those
  basis coordinates.
* `Module.Basis.piModule`: bases with a common finite index type of modules over a family of rings
  give a basis of the product module over the product ring.
-/

public section

namespace Module.Basis

variable {ι R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [Finite ι]

section Sum

variable {κ : Type*} [Finite κ] (b : Basis (ι ⊕ κ) R M)

/-- Insert a vector of coordinates into the left block of a sum-indexed basis. -/
noncomputable def sumInlCoord : (ι → R) →ₗ[R] M :=
  ((LinearEquiv.sumArrowLequivProdArrow ι κ R R).symm.trans b.equivFun.symm).toLinearMap.comp
    (LinearMap.inl R _ _)

/-- Insert a vector of coordinates into the right block of a sum-indexed basis. -/
noncomputable def sumInrCoord : (κ → R) →ₗ[R] M :=
  ((LinearEquiv.sumArrowLequivProdArrow ι κ R R).symm.trans b.equivFun.symm).toLinearMap.comp
    (LinearMap.inr R _ _)

/-- The left coordinates after insertion into the left block. -/
@[simp] theorem repr_sumInlCoord_inl (x : ι → R) (i : ι) :
    b.repr (b.sumInlCoord x) (.inl i) = x i := by
  rw [← Basis.equivFun_apply]
  simp [sumInlCoord]

/-- The right coordinates after insertion into the left block. -/
@[simp] theorem repr_sumInlCoord_inr (x : ι → R) (i : κ) :
    b.repr (b.sumInlCoord x) (.inr i) = 0 := by
  rw [← Basis.equivFun_apply]
  simp [sumInlCoord]

/-- The left coordinates after insertion into the right block. -/
@[simp] theorem repr_sumInrCoord_inl (x : κ → R) (i : ι) :
    b.repr (b.sumInrCoord x) (.inl i) = 0 := by
  rw [← Basis.equivFun_apply]
  simp [sumInrCoord]

/-- The right coordinates after insertion into the right block. -/
@[simp] theorem repr_sumInrCoord_inr (x : κ → R) (i : κ) :
    b.repr (b.sumInrCoord x) (.inr i) = x i := by
  rw [← Basis.equivFun_apply]
  simp [sumInrCoord]

/-- The left coordinate map sends a standard basis vector to its left block vector. -/
theorem sumInlCoord_basisFun (i : ι) :
    b.sumInlCoord (Pi.basisFun R ι i) = b (.inl i) := by
  classical
  apply b.repr.injective
  ext j
  cases j <;> simp [Pi.basisFun_apply, Pi.single_apply, Finsupp.single_apply, eq_comm]

/-- The right coordinate map sends a standard basis vector to its right block vector. -/
theorem sumInrCoord_basisFun (j : κ) :
    b.sumInrCoord (Pi.basisFun R κ j) = b (.inr j) := by
  classical
  apply b.repr.injective
  ext j
  cases j <;> simp [Pi.basisFun_apply, Pi.single_apply, Finsupp.single_apply, eq_comm]

/-- Inserting a single unit entry into the left block gives its basis vector. -/
@[simp] theorem sumInlCoord_single_one [DecidableEq ι] (i : ι) :
    b.sumInlCoord (Pi.single i 1) = b (.inl i) := by
  simpa only [Pi.basisFun_apply] using b.sumInlCoord_basisFun i

/-- Inserting a single unit entry into the right block gives its basis vector. -/
@[simp] theorem sumInrCoord_single_one [DecidableEq κ] (j : κ) :
    b.sumInrCoord (Pi.single j 1) = b (.inr j) := by
  simpa only [Pi.basisFun_apply] using b.sumInrCoord_basisFun j

/-- The two coordinate blocks have equal images only on the pair of zero vectors. -/
@[simp] theorem sumInlCoord_eq_sumInrCoord_iff (x : ι → R) (y : κ → R) :
    b.sumInlCoord x = b.sumInrCoord y ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    constructor
    · funext i
      simpa using congrArg (fun z ↦ b.repr z (.inl i)) h
    · funext j
      simpa using congrArg (fun z ↦ b.repr z (.inr j)) h.symm
  · rintro ⟨rfl, rfl⟩
    rw [map_zero, map_zero]

end Sum

variable (J : Type*) in
/-- Coordinates in a finite basis `b` identify `J`-indexed tuples of vectors with functions on
the pairs of an index in `J` and a basis index. -/
noncomputable def piEquivFun (b : Basis ι R M) : (J → M) ≃ₗ[R] (J × ι → R) :=
  (LinearEquiv.piCongrRight fun _ => b.equivFun).trans (LinearEquiv.curry R R J ι).symm

/-- A coordinate of a tuple is the corresponding basis coordinate of an entry. -/
@[simp] theorem piEquivFun_apply {J : Type*} (b : Basis ι R M) (v : J → M) (i : J × ι) :
    b.piEquivFun J v i = b.repr (v i.1) i.2 := by
  simp [piEquivFun, Function.uncurry]

/-- The tuple with prescribed coordinates has those basis coordinates. -/
@[simp] theorem repr_piEquivFun_symm_apply {J : Type*} (b : Basis ι R M) (a : J × ι → R)
    (j : J) (i : ι) : b.repr ((b.piEquivFun J).symm a j) i = a (j, i) := by
  have h := b.piEquivFun_apply ((b.piEquivFun J).symm a) (j, i)
  rwa [LinearEquiv.apply_symm_apply, eq_comm] at h

section PiModule

variable {η : Type*} {A N : η → Type*} [∀ o, Semiring (A o)] [∀ o, AddCommMonoid (N o)]
  [∀ o, Module (A o) (N o)]

/-- Bases `b o` of the `A o`-modules `N o`, all indexed by the same finite type `ι`, give the basis
`fun o ↦ b o i` of `∀ o, N o` over the product ring `∀ o, A o`, acting componentwise. -/
noncomputable def piModule (b : ∀ o, Basis ι (A o) (N o)) : Basis ι (∀ o, A o) (∀ o, N o) :=
  .ofEquivFun
    { toFun v i o := (b o).equivFun (v o) i
      invFun w o := (b o).equivFun.symm fun i ↦ w i o
      map_add' v w := by ext; simp
      map_smul' c v := by ext; simp
      left_inv v := by simp only [LinearEquiv.symm_apply_apply]
      right_inv w := by ext; simp only [LinearEquiv.apply_symm_apply] }

/-- The coordinates in `Module.Basis.piModule b` are the coordinates of the components. -/
@[simp]
theorem piModule_repr_apply (b : ∀ o, Basis ι (A o) (N o)) (v : ∀ o, N o) (i : ι) (o : η) :
    (piModule b).repr v i o = (b o).repr (v o) i := by
  simp [piModule]

/-- The vectors of `Module.Basis.piModule b` are the families of the basis vectors of the
components. -/
@[simp]
theorem piModule_apply (b : ∀ o, Basis ι (A o) (N o)) (i : ι) (o : η) :
    piModule b i o = b o i := by
  classical
  have := Fintype.ofFinite ι
  simp [piModule, Pi.single_apply, ite_apply]

end PiModule

end Module.Basis
