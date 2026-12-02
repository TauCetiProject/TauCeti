/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FGModuleCat.Ext.Comparison
public import TauCeti.Algebra.Category.FGModuleCat.MatlisDuality.Basic
public import TauCeti.Algebra.Homology.Ext.Equivalence
public import TauCeti.Algebra.Homology.Ext.Opposite
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.RingTheory.HopkinsLevitzki
import TauCeti.Algebra.Category.FGModuleCat.Projective

/-!
# Matlis duality on `Ext`

Let `A` be an Artin algebra over a commutative Artinian ring `R`, and let `D = Hom_R(-, E)` be
Matlis duality into an injective hull `E` of `R ⧸ J(R)`. For finitely generated `A`-modules `X`
and `Y`, duality gives an isomorphism
`Extⁿ_A(X, Y) ≅ Extⁿ_{Aᵐᵒᵖ}(D Y, D X)` (`TauCeti.IsInjectiveEnvelope.matlisDualExtAddEquiv`).
In particular one side vanishes exactly when the other does
(`TauCeti.IsInjectiveEnvelope.subsingleton_ext_matlisDualObj_iff`).

The isomorphism is the composite of four identifications.

1. `Ext` between finitely generated modules may be computed in `mod A = FGModuleCat A`
   (`FGModuleCat.extLinearEquiv`).
2. Reversing arrows identifies `Extⁿ_{mod A}(X, Y)` with `Extⁿ_{(mod A)ᵒᵖ}(Y, X)`
   (`CategoryTheory.Abelian.Ext.opAddEquiv`).
3. Matlis duality is an equivalence `(mod A)ᵒᵖ ≌ mod Aᵐᵒᵖ`
   (`TauCeti.IsInjectiveEnvelope.fgModuleCatMatlisDuality`), hence bijective on `Ext`
   (`CategoryTheory.Equivalence.extAddEquiv`).
4. As in step 1, `Ext` in `mod Aᵐᵒᵖ` agrees with `Ext` in `Mod Aᵐᵒᵖ`.

## Main definitions

* `TauCeti.IsInjectiveEnvelope.matlisDualExtAddEquiv`: the isomorphism
  `Extⁿ_A(X, Y) ≃+ Extⁿ_{Aᵐᵒᵖ}(D Y, D X)`.

## Main results

* `TauCeti.IsInjectiveEnvelope.matlisDualExtAddEquiv_mapExactFunctor`: on a class from `mod A`,
  the isomorphism reverses arrows and applies `D`.
* `TauCeti.IsInjectiveEnvelope.subsingleton_ext_matlisDualObj_iff`: `Extⁿ_{Aᵐᵒᵖ}(D Y, D X)`
  vanishes exactly when `Extⁿ_A(X, Y)` does.

## References

* M. Auslander, I. Reiten, S. O. Smalø, *Representation Theory of Artin Algebras*, Cambridge
  University Press (1995), Section II.3.
-/

public section

open CategoryTheory CategoryTheory.Abelian Opposite
open scoped ModuleCat.Algebra

universe u v t

namespace TauCeti

attribute [local instance] ModuleCat.moduleOfAlgebra ModuleCat.isScalarTower_moduleOfAlgebra

variable {R : Type u} [CommRing R] [IsArtinianRing R] {E : Type v} [AddCommGroup E] [Module R E]
  [Small.{v} R] {f : R ⧸ Ring.jacobson R →ₗ[R] E} {A : Type t} [Ring A] [Algebra R A]
  [Module.Finite R A] [Small.{v} A]

-- `Ext` in `ModuleCat.{v} Aᵐᵒᵖ` needs `Aᵐᵒᵖ` to be `v`-small.
local instance : Small.{v} Aᵐᵒᵖ := small_of_injective MulOpposite.unop_injective

/-- The composite of the four identifications, landing in `Ext` between the underlying modules of
the dual objects `D Y` and `D X` of `mod Aᵐᵒᵖ`. -/
private noncomputable def matlisDualExtAddEquivAux (hf : IsInjectiveEnvelope f)
    (X Y : FGModuleCat.{v} A) (n : ℕ) :
    Ext X.obj Y.obj n ≃+ Ext (hf.fgModuleCatMatlisDuality.functor.obj (op Y)).obj
      (hf.fgModuleCatMatlisDuality.functor.obj (op X)).obj n :=
  have : IsArtinianRing A := IsArtinianRing.of_finite R A
  have : IsArtinianRing Aᵐᵒᵖ := IsArtinianRing.of_finite R Aᵐᵒᵖ
  letI : HasExt.{v} (FGModuleCat.{v} A) := hasExt_of_enoughProjectives _
  letI : HasExt.{v} (FGModuleCat.{v} A)ᵒᵖ := hasExt_of_enoughInjectives _
  letI : HasExt.{v} (FGModuleCat.{v} Aᵐᵒᵖ) := hasExt_of_enoughProjectives _
  (FGModuleCat.extLinearEquiv R X Y n).symm.toAddEquiv.trans <|
    (Ext.opAddEquiv X Y n).trans <| (hf.fgModuleCatMatlisDuality.extAddEquiv (op Y) (op X) n).trans
      (FGModuleCat.extLinearEquiv R _ _ n).toAddEquiv

/-- **Matlis duality on `Ext`.** For an Artin `R`-algebra `A` and an injective hull `E` of
`R ⧸ J(R)`, the dual `D = Hom_R(-, E)` induces an isomorphism
`Extⁿ_A(X, Y) ≅ Extⁿ_{Aᵐᵒᵖ}(D Y, D X)` for finitely generated `A`-modules `X` and `Y`.

It is the composite of the identifications of `Ext` in `Mod A` with `Ext` in `mod A`, of `Ext` in
`mod A` with `Ext` in `(mod A)ᵒᵖ` with the arguments exchanged, of the latter with `Ext` in
`mod Aᵐᵒᵖ` through the equivalence `D : (mod A)ᵒᵖ ≌ mod Aᵐᵒᵖ`, and of `Ext` in `mod Aᵐᵒᵖ` with
`Ext` in `Mod Aᵐᵒᵖ`. -/
noncomputable def IsInjectiveEnvelope.matlisDualExtAddEquiv (hf : IsInjectiveEnvelope f)
    (X Y : FGModuleCat.{v} A) (n : ℕ) :
    Ext X.obj Y.obj n ≃+
      Ext (ModuleCat.matlisDualObj R E Y.obj) (ModuleCat.matlisDualObj R E X.obj) n :=
  -- The underlying module of `D Y` in `mod Aᵐᵒᵖ` is `D Y.obj` by the `rfl` lemma
  -- `IsInjectiveEnvelope.fgModuleCatMatlisDuality_functor_obj_obj`.
  matlisDualExtAddEquivAux hf X Y n

/-- `TauCeti.IsInjectiveEnvelope.matlisDualExtAddEquiv` is the composite
`matlisDualExtAddEquivAux`; the two targets agree by the `rfl` lemma
`IsInjectiveEnvelope.fgModuleCatMatlisDuality_functor_obj_obj`. -/
private theorem matlisDualExtAddEquiv_apply_eq_aux (hf : IsInjectiveEnvelope f)
    (X Y : FGModuleCat.{v} A) (n : ℕ) (x : Ext X.obj Y.obj n) :
    hf.matlisDualExtAddEquiv X Y n x = matlisDualExtAddEquivAux hf X Y n x :=
  rfl

/-- **Matlis duality preserves the vanishing of `Ext`**: for finitely generated modules `X` and
`Y` over an Artin `R`-algebra `A`, `Extⁿ_{Aᵐᵒᵖ}(D Y, D X) = 0` exactly when `Extⁿ_A(X, Y) = 0`.
This follows from the isomorphism `TauCeti.IsInjectiveEnvelope.matlisDualExtAddEquiv`. -/
theorem IsInjectiveEnvelope.subsingleton_ext_matlisDualObj_iff (hf : IsInjectiveEnvelope f)
    (X Y : FGModuleCat.{v} A) (n : ℕ) :
    Subsingleton (Ext (ModuleCat.matlisDualObj R E Y.obj) (ModuleCat.matlisDualObj R E X.obj) n) ↔
      Subsingleton (Ext X.obj Y.obj n) :=
  (hf.matlisDualExtAddEquiv X Y n).toEquiv.subsingleton_congr.symm

section Apply

/-! ### The isomorphism on classes from `mod A`

To state what `TauCeti.IsInjectiveEnvelope.matlisDualExtAddEquiv` does to a class, `Ext` in
`mod A` and in `mod Aᵐᵒᵖ` has to make sense, which needs these categories to be abelian. Mathlib
provides this for left Noetherian rings, so the Noetherian hypotheses below are assumed as
instances; for an Artin algebra they hold by the Hopkins-Levitzki theorem. -/

variable [IsNoetherianRing A] [IsNoetherianRing Aᵐᵒᵖ]

local instance : HasExt.{v} (FGModuleCat.{v} A) := hasExt_of_enoughProjectives _
local instance : HasExt.{v} (FGModuleCat.{v} A)ᵒᵖ := hasExt_of_enoughInjectives _
local instance : HasExt.{v} (FGModuleCat.{v} Aᵐᵒᵖ) := hasExt_of_enoughProjectives _

/-- On the image of a class `α ∈ Extⁿ_{mod A}(X, Y)`, the isomorphism
`TauCeti.IsInjectiveEnvelope.matlisDualExtAddEquiv` reverses the arrows of `α`, applies the
duality `D : (mod A)ᵒᵖ ≌ mod Aᵐᵒᵖ`, and includes the result into `Mod Aᵐᵒᵖ`. -/
@[simp]
theorem IsInjectiveEnvelope.matlisDualExtAddEquiv_mapExactFunctor (hf : IsInjectiveEnvelope f)
    {X Y : FGModuleCat.{v} A} {n : ℕ} (α : Ext X Y n) :
    hf.matlisDualExtAddEquiv X Y n (α.mapExactFunctor (forget₂ _ (ModuleCat.{v} A))) =
      ((Ext.opAddEquiv X Y n α).mapExactFunctor hf.fgModuleCatMatlisDuality.functor).mapExactFunctor
        (forget₂ _ (ModuleCat.{v} Aᵐᵒᵖ)) := by
  -- The first step of the composite cancels the inclusion of `α` into `Mod A`.
  have h : (FGModuleCat.extLinearEquiv R X Y n).symm.toAddEquiv
      (α.mapExactFunctor (forget₂ _ (ModuleCat.{v} A))) = α :=
    (LinearEquiv.symm_apply_eq _).2 (FGModuleCat.extLinearEquiv_apply R α).symm
  rw [matlisDualExtAddEquiv_apply_eq_aux]
  simp only [matlisDualExtAddEquivAux, AddEquiv.trans_apply]
  rw [h, Equivalence.extAddEquiv_apply, FGModuleCat.extLinearEquiv_toAddEquiv_apply]

end Apply

end TauCeti
