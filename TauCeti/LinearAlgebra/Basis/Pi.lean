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

* `Module.Basis.exists_coordinate_maps`: each coordinate map carries the standard basis of
  its block to the corresponding part of the sum-indexed basis.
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

/-- A basis indexed by a sum of two finite types gives two coordinate maps with
independent images. Each sends the corresponding standard basis to its part of the basis. -/
theorem exists_coordinate_maps {κ : Type*} [Finite κ] (b : Basis (ι ⊕ κ) R M) :
    ∃ (e : (ι → R) →ₗ[R] M) (f : (κ → R) →ₗ[R] M),
      (∀ x y, e x = f y → x = 0 ∧ y = 0) ∧
      (∀ i, e (Pi.basisFun R ι i) = b (.inl i)) ∧ (∀ j, f (Pi.basisFun R κ j) = b (.inr j)) := by
  classical
  let E := (LinearEquiv.sumArrowLequivProdArrow ι κ R R).symm.trans b.equivFun.symm
  refine ⟨E.toLinearMap.comp (LinearMap.inl R _ _), E.toLinearMap.comp (LinearMap.inr R _ _),
    ?_, ?_, ?_⟩
  · intro x y h
    have hh : (x, (0 : κ → R)) = (0, y) := E.injective h
    exact ⟨congrArg Prod.fst hh, (congrArg Prod.snd hh).symm⟩
  all_goals
    intro i
    apply b.equivFun.injective
    ext j
    cases j <;> simp [E, Pi.basisFun_apply, Pi.single_apply, eq_comm]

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
