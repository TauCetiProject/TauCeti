/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.RepresentationTheory.Intertwining.Transport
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
noncomputable def extendScalarsRepEnd :
    Representation K G ((ModuleCat.restrictScalars (algebraMap K L)).obj
      ((ModuleCat.extendScalars (algebraMap K L)).obj N)) := by
  letI : SMulCommClass K G L := SMulCommClass.symm _ _ _
  let e := ModuleCat.extendScalarsAlgebraMapIso (R := K) (S := L) N
  exact (Representation.ofDistribMulAction K G (L ⊗[K] N)).transport
    (((ModuleCat.restrictScalars (algebraMap K L)).mapIso e ≪≫
      restrictScalarsAlgebraMapIso (R := K) (S := L) (L ⊗[K] N)).symm.toLinearEquiv)

local instance : SMulCommClass K G L := SMulCommClass.symm _ _ _

theorem extendScalarsRepEnd_apply (g : G)
    (v : (ModuleCat.extendScalars (algebraMap K L)).obj N) :
    extendScalarsRepEnd (L := L) G N g v =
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
  erw [ModuleCat.comp_apply, ModuleCat.comp_apply, restrictScalarsAlgebraMapIso_inv_apply,
    restrictScalarsAlgebraMapIso_hom_apply]
  rfl

@[simp] theorem extendScalarsRepEnd_inv_tmul (g : G) (a : L) (m : N) :
    extendScalarsRepEnd (L := L) G N g
        ((ModuleCat.extendScalarsAlgebraMapIso (R := K) (S := L) N).inv (a ⊗ₜ[K] m)) =
      (ModuleCat.extendScalarsAlgebraMapIso (R := K) (S := L) N).inv ((g • a) ⊗ₜ[K] m) := by
  rw [extendScalarsRepEnd_apply, ModuleCat.hom_inv_apply, TensorProduct.smul_tmul']

theorem extendScalarsRepEnd_map_smul (g : G) (a : L)
    (v : (ModuleCat.extendScalars (algebraMap K L)).obj N) :
    extendScalarsRepEnd (L := L) G N g (a • v) =
      (g • a) • extendScalarsRepEnd (L := L) G N g v := by
  let e := ModuleCat.extendScalarsAlgebraMapIso (R := K) (S := L) N
  rw [extendScalarsRepEnd_apply, extendScalarsRepEnd_apply, e.hom.hom.map_smul a v,
    smul_distrib_smul, e.inv.hom.map_smul (g • a)]
  rfl

@[simp] theorem extendScalarsRepEnd_tmul (g : G) (a : L) (m : N) :
    extendScalarsRepEnd (L := L) G N g (a ⊗ₜ[K,algebraMap K L] m) =
      (g • a) ⊗ₜ[K,algebraMap K L] m := by
  have h1 : (a ⊗ₜ[K,algebraMap K L] m :
      ((ModuleCat.extendScalars (algebraMap K L)).obj N)) =
      (ModuleCat.extendScalarsAlgebraMapIso (R := K) (S := L) N).inv (a ⊗ₜ[K] m) :=
    (ModuleCat.extendScalarsAlgebraMapIso_inv_tmul N a m).symm
  have h2 : ((g • a) ⊗ₜ[K,algebraMap K L] m :
      ((ModuleCat.extendScalars (algebraMap K L)).obj N)) =
      (ModuleCat.extendScalarsAlgebraMapIso (R := K) (S := L) N).inv
        ((g • a) ⊗ₜ[K] m) :=
    (ModuleCat.extendScalarsAlgebraMapIso_inv_tmul N (g • a) m).symm
  exact (congrArg (extendScalarsRepEnd (L := L) G N g) h1).trans <|
    (extendScalarsRepEnd_inv_tmul G N g a m).trans h2.symm

/-- Scalar extension acts on each coordinate of the base-changed basis. -/
theorem extendScalarsRepEnd_baseChange_repr {ι : Type*} (b : Module.Basis ι K N)
    (g : G) (x : L ⊗[K] N) (i : ι) :
    (b.baseChange L).repr
        ((ModuleCat.extendScalarsAlgebraMapIso (R := K) (S := L) N).hom
          (extendScalarsRepEnd (L := L) G N g
            ((ModuleCat.extendScalarsAlgebraMapIso (R := K) (S := L) N).inv x))) i =
      g • ((b.baseChange L).repr x i) := by
  let e := ModuleCat.extendScalarsAlgebraMapIso (R := K) (S := L) N
  induction x using TensorProduct.inductionOn with
  | tmul a m =>
    have hstep : extendScalarsRepEnd (L := L) G N g (e.inv (a ⊗ₜ[K] m)) =
        e.inv ((g • a) ⊗ₜ[K] m) :=
      extendScalarsRepEnd_inv_tmul G N g a m
    rw [hstep, ModuleCat.hom_inv_apply,
      Module.Basis.baseChange_repr_tmul, Module.Basis.baseChange_repr_tmul]
    exact (smul_comm g (b.repr m i) a).symm
  | add x y hx hy =>
    -- The action is K-linear on the restriction of the L-module used by the two isomorphisms.
    erw [map_add, map_add, map_add, map_add, add_apply, map_add, add_apply, smul_add, hx, hy]

end ModuleCat
