/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Pi
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Pi
import TauCeti.Logic.Function.Basic

/-!
# Coordinates of tuples in a finite basis

A finite basis `b` of `M`, indexed by `ι`, identifies `M` with `ι → R` through
`Module.Basis.equivFun`. Applying this to each entry of a `J`-indexed tuple and uncurrying
identifies `J → M` with functions on `J × ι`; the index type `J` need not be finite.

Over a family of rings `A o`, the product ring `∀ o, A o` acts on a product `∀ o, M o` of
`A o`-modules componentwise (`Pi.module'`). If every `M o` has a basis indexed by the same finite
type `ι`, the vectors `fun o ↦ b o i` form a basis of the product over the product ring. The family
of rings need not be finite. This is how a module over a product of rings, such as the centre of
an algebra split by central idempotents, is shown to be free of a uniform rank.

## Main results

* `Module.Basis.piEquivFun`: the coordinates of `J`-indexed tuples in a finite basis.
* `Module.Basis.piEquivFun_apply`: each coordinate of a tuple is a basis coordinate of an entry.
* `Module.Basis.repr_piEquivFun_symm_apply`: the tuple with prescribed coordinates has those
  basis coordinates.
* `Module.Basis.piModule`: bases with a common finite index type of modules over a family of rings
  give a basis of the product module over the product ring.
* `Module.Basis.nonempty_iff_forall_nonempty_of_pi`: a module over a ring split as a finite product
  has a basis indexed by `ι` if and only if all its components do.
-/

public section

namespace Module.Basis

variable {ι R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [Finite ι]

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

/-- If `e : A ≃+* ∀ o, R o` splits a semiring `A` as a finite product, a finitely supported family
in `A` is a tuple of finitely supported families in the `R o`. -/
private noncomputable def finsuppPiAddEquiv (ι : Type*) {A : Type*} {R : η → Type*} [Finite η]
    [Semiring A] [∀ o, Semiring (R o)] (e : A ≃+* ∀ o, R o) : (ι →₀ A) ≃+ ∀ o, ι →₀ R o where
  toFun f o := f.mapRange (fun a ↦ e a o) (by simp)
  invFun g := .ofSupportFinite (fun i ↦ e.symm fun o ↦ g o i) <|
    (Set.finite_iUnion fun o ↦ (g o).support.finite_toSet).subset fun i hi ↦ by
      by_contra hg
      have hg : (fun o ↦ g o i) = 0 := by simpa [funext_iff] using hg
      simp [hg] at hi
  left_inv f := by ext i; simp [Finsupp.ofSupportFinite_coe]
  right_inv g := by ext o i; simp [Finsupp.ofSupportFinite_coe]
  map_add' f g := by ext o i; simp

@[simp]
private theorem finsuppPiAddEquiv_apply {ι A : Type*} {R : η → Type*} [Finite η] [Semiring A]
    [∀ o, Semiring (R o)] (e : A ≃+* ∀ o, R o) (f : ι →₀ A) (o : η) :
    finsuppPiAddEquiv ι e f o = f.mapRange (fun a ↦ e a o) (by simp) :=
  rfl

@[simp]
private theorem finsuppPiAddEquiv_symm_apply {ι A : Type*} {R : η → Type*} [Finite η] [Semiring A]
    [∀ o, Semiring (R o)] (e : A ≃+* ∀ o, R o) (g : ∀ o, ι →₀ R o) (i : ι) :
    (finsuppPiAddEquiv ι e).symm g i = e.symm fun o ↦ g o i :=
  rfl

/-- **Bases over a finite product of rings.** Let `e : A ≃+* ∀ o, R o` split a ring `A` as a finite
product, and let `q` split an `A`-module `M` compatibly as a product of `R o`-modules `N o`. Then
`M` has a basis over `A` indexed by `ι` if and only if every `N o` has one over `R o`. -/
theorem nonempty_iff_forall_nonempty_of_pi {ι A M : Type*} {R : η → Type*} [Finite η] [Semiring A]
    [∀ o, Semiring (R o)] [AddCommMonoid M] [Module A M] [∀ o, Module (R o) (N o)]
    (e : A ≃+* ∀ o, R o) (q : M ≃+ ∀ o, N o) (h : ∀ a m, q (a • m) = e a • q m) :
    Nonempty (Basis ι A M) ↔ ∀ o, Nonempty (Basis ι (R o) (N o)) := by
  let E := finsuppPiAddEquiv ι e
  constructor
  · rintro ⟨b⟩
    -- In the coordinates `E` and `q`, taking linear combinations of the `b i` is the product over
    -- `o` of taking linear combinations of the components of the `b i` at `o`.
    have hsq : q ∘ b.repr.symm =
        Pi.map (fun o ↦ ⇑(Finsupp.linearCombination (R o) fun i ↦ q (b i) o)) ∘ E := by
      ext a o
      rw [Function.comp_apply, Function.comp_apply, Pi.map_apply, finsuppPiAddEquiv_apply,
        Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by simp)]
      simp [repr_symm_apply, Finsupp.linearCombination_apply, Finsupp.sum, h]
    have hbij := (Function.Bijective.of_comp_iff _ E.bijective).1
      (hsq ▸ q.bijective.comp b.repr.symm.bijective)
    exact fun o ↦ ⟨.ofRepr (LinearEquiv.ofBijective _ (Pi.map_bijective.1 hbij o)).symm⟩
  · intro hb
    let T : M ≃+ (ι →₀ A) :=
      (q.trans (AddEquiv.piCongrRight fun o ↦ (hb o).some.repr.toAddEquiv)).trans E.symm
    refine ⟨.ofRepr { T with map_smul' := fun a m ↦ E.injective ?_ }⟩
    ext o i
    simp [T, E, h]

end PiModule

end Module.Basis
