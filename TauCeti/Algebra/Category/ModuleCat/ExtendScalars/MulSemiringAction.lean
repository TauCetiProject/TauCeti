/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.FieldTheory.Galois.IsGaloisGroup
public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.RepresentationTheory.Intertwining.Transport
import TauCeti.Algebra.TensorProduct.Galois
import TauCeti.LinearAlgebra.TensorProduct.SMulDistribClass

/-!
# Monoid actions on scalar extensions

A monoid acting on an algebra by algebra endomorphisms acts on scalar extensions
by transforming the coefficient in each pure tensor. The action is semilinear over
the extension. For a group `G` acting on `L` with `Algebra.IsInvariant K L G` and a free
`K`-module, `extendScalarsRep_fixed_iff` identifies the fixed vectors with the tensors `1 ⊗ₜ m`.
`ExtendScalars.galoisFixed` consists of vectors fixed by all automorphisms over a ring map.
For a Galois extension these vectors descend uniquely by
`ExtendScalars.mem_galoisFixed_iff_existsUnique_oneTmul_eq`.
-/

public section

universe u

open CategoryTheory

namespace ModuleCat

open scoped ChangeOfRings TensorProduct

variable {K L : Type u} [CommRing K] [CommRing L] [Algebra K L]
  (G : Type*) [Monoid G] [MulSemiringAction G L] [SMulCommClass G K L]
  (N : ModuleCat.{u} K)

/-- The tensor action transported to the scalar extension. -/
noncomputable def extendScalarsRep :
    Representation K G ((ModuleCat.restrictScalars (algebraMap K L)).obj
      ((ModuleCat.extendScalars (algebraMap K L)).obj N)) := by
  letI : SMulCommClass K G L := SMulCommClass.symm _ _ _
  let e := ModuleCat.extendScalarsAlgebraMapIso (R := K) (S := L) N
  letI : Module K ((ModuleCat.extendScalars (algebraMap K L)).obj N) :=
    Module.compHom _ (algebraMap K L)
  letI := IsScalarTower.of_compHom K L ((ModuleCat.extendScalars (algebraMap K L)).obj N)
  exact (Representation.ofDistribMulAction K G (L ⊗[K] N)).transport
    (e.symm.toLinearEquiv.restrictScalars K)

local instance : SMulCommClass K G L := SMulCommClass.symm _ _ _

/-- Under the scalar extension isomorphism, the representation acts by the tensor product
action on the coefficients. -/
theorem extendScalarsRep_apply (g : G)
    (v : (ModuleCat.extendScalars (algebraMap K L)).obj N) :
    extendScalarsRep (L := L) G N g v =
      (ModuleCat.extendScalarsAlgebraMapIso (R := K) (S := L) N).inv
        (g • (ModuleCat.extendScalarsAlgebraMapIso (R := K) (S := L) N).hom v) := by
  -- The restricted carrier uses Module.compHom. Restricting the linear equivalence
  -- keeps both underlying functions of the scalar extension isomorphism.
  unfold extendScalarsRep
  erw [Representation.transport_apply, Representation.ofDistribMulAction_apply_apply]
  rfl

/-- The coefficient action is semilinear over `L`, so `g • (a • v) = (g • a) • (g • v)`. -/
theorem extendScalarsRep_map_smul (g : G) (a : L)
    (v : (ModuleCat.extendScalars (algebraMap K L)).obj N) :
    extendScalarsRep (L := L) G N g (a • v) =
      (g • a) • extendScalarsRep (L := L) G N g v := by
  let e := ModuleCat.extendScalarsAlgebraMapIso (R := K) (S := L) N
  rw [extendScalarsRep_apply, extendScalarsRep_apply, e.hom.hom.map_smul a v,
    smul_distrib_smul, e.inv.hom.map_smul (g • a)]
  -- The restricted module and its underlying L-module have the same elements.
  rfl

@[simp] theorem extendScalarsRep_tmul (g : G) (a : L) (m : N) :
    extendScalarsRep (L := L) G N g (a ⊗ₜ[K,algebraMap K L] m) =
      (g • a) ⊗ₜ[K,algebraMap K L] m := by
  -- The extension carrier is the tensor product with its algebra-map scalar action.
  erw [extendScalarsRep_apply, ModuleCat.extendScalarsAlgebraMapIso_hom_tmul,
    TensorProduct.smul_tmul', ModuleCat.extendScalarsAlgebraMapIso_inv_tmul]

/-- The fixed vectors of the coefficient action on a free module with invariant scalars are the
original vectors tensored with one. -/
theorem extendScalarsRep_fixed_iff {K L : Type u} [CommRing K] [CommRing L] [Algebra K L]
    (G : Type*) [Group G] [MulSemiringAction G L] [SMulCommClass G K L]
    [Algebra.IsInvariant K L G]
    (N : ModuleCat.{u} K) [Module.Free K N] (x : (extendScalars (algebraMap K L)).obj N) :
    (∀ g : G, extendScalarsRep (L := L) G N g x = x) ↔
      ∃ m : N, (1 : L) ⊗ₜ[K,algebraMap K L] m = x := by
  let e := ModuleCat.extendScalarsAlgebraMapIso (R := K) (S := L) N
  rw [← show (∃ m : N, 1 ⊗ₜ[K] m = e.hom x) ↔
      ∃ m : N, (1 : L) ⊗ₜ[K,algebraMap K L] m = x from by
    apply exists_congr
    intro m
    rw [← ModuleCat.extendScalarsAlgebraMapIso_hom_tmul]
    exact e.toLinearEquiv.injective.eq_iff]
  rw [← TauCeti.GaloisDescent.tensorProduct_forall_smul_eq_self_iff_exists_one_tmul_eq G]
  apply forall_congr'
  intro g
  rw [extendScalarsRep_apply]
  constructor
  · intro hx
    exact (ModuleCat.hom_inv_apply e _).symm.trans (congrArg e.hom hx)
  · intro hx
    exact (congrArg e.inv hx).trans (ModuleCat.inv_hom_apply e x)

namespace ExtendScalars

section
variable {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) (X : ModuleCat R)

/-- The submodule of vectors fixed by all coefficient automorphisms over the base. -/
noncomputable def galoisFixed :
    Submodule R ((ModuleCat.restrictScalars f).obj ((ModuleCat.extendScalars f).obj X)) := by
  -- With this algebra structure the algebra map is f, also for self-extensions.
  letI : Algebra R S := f.toAlgebra
  exact (ModuleCat.extendScalarsRep (L := S) (S ≃ₐ[R] S) X).invariants

/-- Fixed vectors are unchanged by every coefficient automorphism over the base. -/
@[simp]
theorem mem_galoisFixed_iff (y : (ModuleCat.extendScalars f).obj X) :
    y ∈ galoisFixed f X ↔
      letI : Algebra R S := f.toAlgebra
      ∀ g : S ≃ₐ[R] S, ModuleCat.extendScalarsRep (L := S) (S ≃ₐ[R] S) X g y = y := by
  let : Algebra R S := f.toAlgebra
  exact Representation.mem_invariants (ModuleCat.extendScalarsRep (L := S) (S ≃ₐ[R] S) X) y

/-- Extending an original vector gives an invariant vector. -/
-- Prefer this rule to unfolding membership into fixed-vector equations.
@[simp high] theorem oneTmul_mem_galoisFixed (x : X) : oneTmul f X x ∈ galoisFixed f X := by
  let : Algebra R S := f.toAlgebra
  apply (mem_galoisFixed_iff f X _).mpr
  intro g
  -- The carrier of the extension along f is the tensor product for f.toAlgebra.
  erw [oneTmul_apply, extendScalarsRep_tmul]
  exact congrArg (fun z : S ↦ z ⊗ₜ[R] x) (map_one g)

end

variable {R S : Type u} {L : Type*} [CommRing R] [CommRing S] [CommRing L] [Algebra R L]
    (f : R →+* S) (X : ModuleCat R)

/-- For a free module over a faithful extension with invariant scalars, fixed vectors
are precisely the tensors `1 ⊗ x`, with unique `x`. -/
theorem mem_galoisFixed_iff_existsUnique_oneTmul_eq
    [Module.Free R X] [FaithfulSMul R L] [Algebra.IsInvariant R L (L ≃ₐ[R] L)]
    (e : L ≃+* S) (h : ∀ t, e (algebraMap R L t) = f t)
    (y : (ModuleCat.extendScalars f).obj X) :
    y ∈ galoisFixed f X ↔ ∃! x : X, oneTmul f X x = y := by
  let : Algebra R S := f.toAlgebra
  let a : L ≃ₐ[R] S := AlgEquiv.ofCommutes e h
  have : FaithfulSMul R S := by
    refine (faithfulSMul_iff_algebraMap_injective R S).mpr fun x y hxy ↦ ?_
    apply FaithfulSMul.algebraMap_injective R L
    exact a.injective (by rw [a.commutes, a.commutes, hxy])
  have : Algebra.IsInvariant R S (S ≃ₐ[R] S) := by
    constructor
    intro s hs
    have hfix (g : L ≃ₐ[R] L) : g • a.symm s = a.symm s := by
      apply a.injective
      rw [a.apply_symm_apply]
      exact hs ((a.symm.trans g).trans a)
    obtain ⟨r, hr⟩ := Algebra.IsInvariant.isInvariant (A := R) _ hfix
    exact ⟨r, by rw [← a.commutes, hr, a.apply_symm_apply]⟩
  have hi : Function.Injective (oneTmul f X) := oneTmul_injective (S := S) X
  have he : y ∈ galoisFixed f X ↔ ∃ x : X, oneTmul f X x = y := by
    refine (mem_galoisFixed_iff f X y).trans ?_
    -- For f.toAlgebra, extending along algebraMap R S extends along f.
    refine (ModuleCat.extendScalarsRep_fixed_iff (S ≃ₐ[R] S) X (L := S) y).trans ?_
    exact exists_congr fun x ↦ iff_of_eq (congrArg (· = y) (oneTmul_apply f X x).symm)
  exact he.trans hi.existsUnique_iff_exists.symm

/-- Descent for free modules restricts to any condition whose pullback along `oneTmul` is known. -/
theorem mem_galoisFixed_and_iff_existsUnique_oneTmul_eq
    [Module.Free R X] [FaithfulSMul R L] [Algebra.IsInvariant R L (L ≃ₐ[R] L)]
    (e : L ≃+* S) (h : ∀ t, e (algebraMap R L t) = f t)
    (U : X → Prop) (Q : (ModuleCat.extendScalars f).obj X → Prop)
    (hQ : ∀ x, Q (oneTmul f X x) ↔ U x) (y : (ModuleCat.extendScalars f).obj X) :
    (y ∈ galoisFixed f X ∧ Q y) ↔ ∃! x : X, U x ∧ oneTmul f X x = y := by
  constructor
  · rintro ⟨hy, hx⟩
    obtain ⟨x, rfl, hu⟩ := (mem_galoisFixed_iff_existsUnique_oneTmul_eq f X e h y).mp hy
    exact ⟨x, ⟨(hQ x).mp hx, rfl⟩, fun z hz ↦ hu z hz.2⟩
  · rintro ⟨x, ⟨hx, rfl⟩, _⟩
    exact ⟨oneTmul_mem_galoisFixed f X x, (hQ x).mpr hx⟩

end ExtendScalars

end ModuleCat
