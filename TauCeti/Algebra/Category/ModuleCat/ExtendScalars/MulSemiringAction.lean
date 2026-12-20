/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.IsGaloisGroup
public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.RepresentationTheory.Intertwining.Transport
import TauCeti.LinearAlgebra.TensorProduct.Basis
import TauCeti.LinearAlgebra.TensorProduct.SMulDistribClass

/-!
# Monoid actions on scalar extensions

A monoid acting on an algebra by algebra endomorphisms acts on scalar extensions
by transforming the coefficient in each pure tensor. The action is semilinear over
the extension and acts coordinatewise on a base-changed basis.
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
  exact (Representation.ofDistribMulAction K G (L ⊗[K] N)).transport
    (((ModuleCat.restrictScalars (algebraMap K L)).mapIso e ≪≫
      restrictScalarsAlgebraMapIso (R := K) (S := L) (L ⊗[K] N)).symm.toLinearEquiv)

local instance : SMulCommClass K G L := SMulCommClass.symm _ _ _

theorem extendScalarsRep_apply (g : G)
    (v : (ModuleCat.extendScalars (algebraMap K L)).obj N) :
    extendScalarsRep (L := L) G N g v =
      (ModuleCat.extendScalarsAlgebraMapIso (R := K) (S := L) N).inv
        (g • (ModuleCat.extendScalarsAlgebraMapIso (R := K) (S := L) N).hom v) := by
  let e := ModuleCat.extendScalarsAlgebraMapIso (R := K) (S := L) N
  let u := (ModuleCat.restrictScalars (algebraMap K L)).mapIso e ≪≫
    restrictScalarsAlgebraMapIso (R := K) (S := L) (L ⊗[K] N)
  let w : ((ModuleCat.restrictScalars (algebraMap K L)).obj
    ((ModuleCat.extendScalars (algebraMap K L)).obj N)) := v
  refine (Representation.transport_apply (Representation.ofDistribMulAction K G (L ⊗[K] N))
    u.symm.toLinearEquiv g w).trans ?_
  rw [Representation.ofDistribMulAction_apply_apply, Iso.toLinearEquiv_symm,
    Iso.toLinearEquiv_apply, Iso.toLinearEquiv_apply]
  simp only [u, Iso.symm_hom, Iso.symm_inv, Iso.trans_hom, Iso.trans_inv]
  -- Restriction changes the scalar action and leaves the underlying functions unchanged.
  erw [ModuleCat.comp_apply, ModuleCat.comp_apply, restrictScalarsAlgebraMapIso_inv_apply,
    restrictScalarsAlgebraMapIso_hom_apply]
  rfl

theorem extendScalarsRep_map_smul (g : G) (a : L)
    (v : (ModuleCat.extendScalars (algebraMap K L)).obj N) :
    extendScalarsRep (L := L) G N g (a • v) =
      (g • a) • extendScalarsRep (L := L) G N g v := by
  let e := ModuleCat.extendScalarsAlgebraMapIso (R := K) (S := L) N
  rw [extendScalarsRep_apply, extendScalarsRep_apply, e.hom.hom.map_smul a v,
    smul_distrib_smul, e.inv.hom.map_smul (g • a)]
  rfl

@[simp] theorem extendScalarsRep_tmul (g : G) (a : L) (m : N) :
    extendScalarsRep (L := L) G N g (a ⊗ₜ[K,algebraMap K L] m) =
      (g • a) ⊗ₜ[K,algebraMap K L] m := by
  -- The extension carrier is the tensor product with its algebra-map scalar action.
  erw [extendScalarsRep_apply, ModuleCat.extendScalarsAlgebraMapIso_hom_tmul,
    TensorProduct.smul_tmul', ModuleCat.extendScalarsAlgebraMapIso_inv_tmul]

/-- Scalar extension acts on each coordinate of the base-changed basis. -/
theorem extendScalarsRep_baseChange_repr {ι : Type*} (b : Module.Basis ι K N)
    (g : G) (x : L ⊗[K] N) (i : ι) :
    (b.baseChange L).repr
        ((ModuleCat.extendScalarsAlgebraMapIso (R := K) (S := L) N).hom
          (extendScalarsRep (L := L) G N g
            ((ModuleCat.extendScalarsAlgebraMapIso (R := K) (S := L) N).inv x))) i =
      g • ((b.baseChange L).repr x i) := by
  rw [extendScalarsRep_apply, ModuleCat.hom_inv_apply, ModuleCat.hom_inv_apply]
  exact (b.map_baseChange_repr (Representation.ofDistribMulAction K G L g) x i).symm

/-- The fixed vectors of the coefficient action in a Galois extension are the original
vectors tensored with one. -/
theorem extendScalarsRep_fixed_iff {K L : Type u} [Field K] [Field L] [Algebra K L]
    (G : Type*) [Group G] [MulSemiringAction G L] [IsGaloisGroup G K L]
    (N : ModuleCat.{u} K) (x : (extendScalars (algebraMap K L)).obj N) :
    (∀ g : G, extendScalarsRep (L := L) G N g x = x) ↔
      ∃ m : N, (1 : L) ⊗ₜ[K,algebraMap K L] m = x := by
  constructor
  · intro hx
    classical
    let b := Module.Basis.ofVectorSpace K N
    let e := ModuleCat.extendScalarsAlgebraMapIso (R := K) (S := L) N
    let y : L ⊗[K] N := e.hom x
    have hinv (i : _) (g : G) : g • ((b.baseChange L).repr y i) = (b.baseChange L).repr y i := by
      have h1 := ModuleCat.extendScalarsRep_baseChange_repr G N b g y i
      have h2 : e.inv y = x := ModuleCat.inv_hom_apply e x
      have h3 : ModuleCat.extendScalarsRep (L := L) G N g x = x := hx g
      rw [h2, h3] at h1
      exact h1.symm
    have hmem (i : _) : (b.baseChange L).repr y i ∈ (⊥ : IntermediateField K L) := by
      rw [← IsGaloisGroup.fixedPoints_eq_bot G K L]; exact hinv i
    obtain ⟨m, hm⟩ := b.exists_one_tmul_eq_of_baseChange_repr_mem_range y
      (fun i ↦ IntermediateField.mem_bot.mp (hmem i))
    refine ⟨m, ?_⟩
    rw [← ModuleCat.extendScalarsAlgebraMapIso_inv_tmul, hm]
    exact ModuleCat.inv_hom_apply e x
  · rintro ⟨m, rfl⟩ g
    -- The substitution exposes the tensor product beneath the restricted carrier.
    erw [extendScalarsRep_tmul G N g (1 : L) m, smul_one]

end ModuleCat
