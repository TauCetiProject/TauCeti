/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.Defs
public import TauCeti.Algebra.Category.FGModuleCat.Basic
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import TauCeti.CategoryTheory.Functor.RingEquivEnd

/-!
# Endomorphism rings in `FGModuleCat`

The endomorphism ring of an object of `FGModuleCat A` is the ring of linear endomorphisms of its
underlying module (`FGModuleCat.endRingEquiv`), so one is local exactly when the other is
(`FGModuleCat.isLocalRing_end_iff`). In particular a local ring, as a finitely generated module
over itself, has a local endomorphism ring without any finiteness assumption, that ring being the
opposite of the ring. The action by evaluation makes any object a left module over its
endomorphism ring (`FGModuleCat.overEnd`).
-/

public section

namespace FGModuleCat

open CategoryTheory

universe v w

variable {A : Type v} [Ring A]

/-- The endomorphism ring of an object of `FGModuleCat A` is isomorphic to the ring of linear
endomorphisms of its underlying module. -/
noncomputable def endRingEquiv (X : FGModuleCat.{w} A) : End X ≃+* Module.End A X :=
  ((ObjectProperty.fullyFaithfulι _).ringEquivEnd X).trans (ModuleCat.endRingEquiv X.obj)

@[simp]
theorem endRingEquiv_apply (X : FGModuleCat.{w} A) (f : End X) :
    endRingEquiv X f = f.asHom.hom.hom := by
  rw [endRingEquiv, RingEquiv.trans_apply, ModuleCat.endRingEquiv_apply,
    Functor.FullyFaithful.ringEquivEnd_apply_asHom, ObjectProperty.ι_map]

@[simp]
theorem endRingEquiv_symm_apply (X : FGModuleCat.{w} A) (f : Module.End A X) :
    (endRingEquiv X).symm f = End.of (FGModuleCat.ofHom f) := by
  rw [RingEquiv.symm_apply_eq, endRingEquiv_apply]
  simp

/-- The underlying module of `T` with its left action by evaluation of endomorphisms. -/
noncomputable abbrev overEnd (T : FGModuleCat.{w} A) : ModuleCat (End T) :=
  letI := Module.compHom T (endRingEquiv T).toRingHom
  ModuleCat.of (End T) T

-- Simplify the action before carrier normalization changes its implicit arguments.
/-- The endomorphism action on the underlying module is evaluation. -/
@[simp↓]
theorem overEnd_smul (T : FGModuleCat.{w} A) (g : End T) (x : T.overEnd) :
    g • x = g.asHom.hom.hom x :=
  congrArg (fun f : Module.End A T ↦ f x) (endRingEquiv_apply T g)

/-- An object of `FGModuleCat A` has a local endomorphism ring exactly when its underlying module
does. -/
theorem isLocalRing_end_iff {X : FGModuleCat.{w} A} :
    IsLocalRing (End X) ↔ IsLocalRing (Module.End A X) :=
  ⟨fun _ ↦ (endRingEquiv X).isLocalRing, fun _ ↦ (endRingEquiv X).symm.isLocalRing⟩

/-- A local ring, as a finitely generated module over itself, has a local endomorphism ring: that
ring is the opposite of the ring. -/
instance [IsLocalRing A] : IsLocalRing (End (FGModuleCat.of A A)) :=
  -- The carrier of `FGModuleCat.of A A` is `A` by definition.
  isLocalRing_end_iff.mpr (RingEquiv.moduleEndSelf A).isLocalRing

open MulOpposite

/-- Right multiplication on the regular left module. -/
noncomputable def regularEnd (D : Type v) [Ring D] : Dᵐᵒᵖ ≃+* End (of D D) :=
  (RingEquiv.moduleEndSelf D).trans (FGModuleCat.endRingEquiv (of D D)).symm

-- Evaluate before simp normalizes the carrier of the regular module.
@[simp↓]
theorem regularEnd_apply {D : Type v} [Ring D] (b : Dᵐᵒᵖ) (x : D) :
    (regularEnd D b).asHom.hom.hom x = x * b.unop := by
  rw [regularEnd, RingEquiv.trans_apply, FGModuleCat.endRingEquiv_symm_apply]
  simp [RingEquiv.moduleEndSelf_apply]

@[simp]
theorem regularEnd_symm_apply {D : Type v} [Ring D] (f : End (of D D)) :
    (regularEnd D).symm f = op (f.asHom.hom.hom 1) := by
  rw [regularEnd, RingEquiv.symm_trans_apply, RingEquiv.moduleEndSelf_symm_apply,
    RingEquiv.symm_symm, endRingEquiv_apply]

end FGModuleCat
