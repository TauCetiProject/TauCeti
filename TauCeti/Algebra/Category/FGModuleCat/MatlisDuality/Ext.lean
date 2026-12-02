/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import TauCeti.Algebra.Category.FGModuleCat.MatlisDuality.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapBijective
import Mathlib.RingTheory.HopkinsLevitzki
import TauCeti.Algebra.Category.FGModuleCat.Projective
import TauCeti.Algebra.Homology.Ext.Opposite

/-!
# Matlis duality on `Ext`

Let `A` be an Artin algebra over a commutative Artinian ring `R`, and let `D = Hom_R(-, E)` be
Matlis duality into an injective hull `E` of `R ⧸ J(R)`. For finitely generated `A`-modules `X`
and `Y`, duality gives an isomorphism
`Extⁿ_A(X, Y) ≅ Extⁿ_{Aᵐᵒᵖ}(D Y, D X)` (`TauCeti.IsInjectiveEnvelope.matlisDualExtAddEquiv`).
In particular one side vanishes exactly when the other does
(`TauCeti.IsInjectiveEnvelope.subsingleton_ext_matlisDualObj_iff`).

The isomorphism is the composite of four identifications.

1. `Ext` between finitely generated modules may be computed in `mod A = FGModuleCat A`: the
   inclusion `mod A → Mod A` is exact, fully faithful and preserves projective objects, so it is
   bijective on `Ext` (`CategoryTheory.Functor.mapExt_bijective_of_preservesProjectiveObjects`).
2. Reversing arrows identifies `Extⁿ_{mod A}(X, Y)` with `Extⁿ_{(mod A)ᵒᵖ}(Y, X)`
   (`CategoryTheory.Abelian.Ext.opAddEquiv`).
3. Matlis duality is an equivalence `(mod A)ᵒᵖ ≌ mod Aᵐᵒᵖ`
   (`TauCeti.IsInjectiveEnvelope.fgModuleCatMatlisDuality`), hence bijective on `Ext`
   (`CategoryTheory.Functor.mapExt_bijective_of_preservesInjectiveObjects`).
4. As in step 1, `Ext` in `mod Aᵐᵒᵖ` agrees with `Ext` in `Mod Aᵐᵒᵖ`.

## Main definitions

* `TauCeti.IsInjectiveEnvelope.matlisDualExtAddEquiv`: the isomorphism
  `Extⁿ_A(X, Y) ≃+ Extⁿ_{Aᵐᵒᵖ}(D Y, D X)`.

## Main results

* `TauCeti.IsInjectiveEnvelope.subsingleton_ext_matlisDualObj_iff`: `Extⁿ_{Aᵐᵒᵖ}(D Y, D X)`
  vanishes exactly when `Extⁿ_A(X, Y)` does.

## References

* M. Auslander, I. Reiten, S. O. Smalø, *Representation Theory of Artin Algebras*, Cambridge
  University Press (1995), Section II.3.
-/

public section

open CategoryTheory CategoryTheory.Abelian Opposite

universe u

namespace TauCeti

attribute [local instance] ModuleCat.moduleOfAlgebra ModuleCat.isScalarTower_moduleOfAlgebra

/-- Over a left Noetherian ring `B`, the inclusion `mod B → Mod B` is bijective on `Ext`. -/
private noncomputable def fgModuleCatExtAddEquiv (B : Type u) [Ring B] [IsNoetherianRing B]
    [HasExt.{u} (FGModuleCat.{u} B)] (X Y : FGModuleCat.{u} B) (n : ℕ) :
    Ext X Y n ≃+ Ext X.obj Y.obj n :=
  -- `forget₂` is the full-subcategory inclusion, whose additivity is an instance.
  letI : (forget₂ (FGModuleCat.{u} B) (ModuleCat.{u} B)).Additive :=
    inferInstanceAs ((ModuleCat.isFG.{u} B).ι.Additive)
  letI : (forget₂ (FGModuleCat.{u} B) (ModuleCat.{u} B)).PreservesProjectiveObjects :=
    ⟨fun {X} hX ↦ (FGModuleCat.projective_obj_iff X).2 hX⟩
  AddEquiv.ofBijective ((forget₂ (FGModuleCat.{u} B) (ModuleCat.{u} B)).mapExtAddHom X Y n)
    (Functor.mapExt_bijective_of_preservesProjectiveObjects _ X Y n)

variable {R : Type u} [CommRing R] [IsArtinianRing R] {E : Type u} [AddCommGroup E] [Module R E]
  {f : R ⧸ Ring.jacobson R →ₗ[R] E} {A : Type u} [Ring A] [Algebra R A] [Module.Finite R A]

/-- **Matlis duality on `Ext`.** For an Artin `R`-algebra `A` and an injective hull `E` of
`R ⧸ J(R)`, the dual `D = Hom_R(-, E)` induces an isomorphism
`Extⁿ_A(X, Y) ≅ Extⁿ_{Aᵐᵒᵖ}(D Y, D X)` for finitely generated `A`-modules `X` and `Y`.

It is the composite of the identifications of `Ext` in `Mod A` with `Ext` in `mod A`, of `Ext` in
`mod A` with `Ext` in `(mod A)ᵒᵖ` with the arguments exchanged, of the latter with `Ext` in
`mod Aᵐᵒᵖ` through the equivalence `D : (mod A)ᵒᵖ ≌ mod Aᵐᵒᵖ`, and of `Ext` in `mod Aᵐᵒᵖ` with
`Ext` in `Mod Aᵐᵒᵖ`. -/
noncomputable def IsInjectiveEnvelope.matlisDualExtAddEquiv (hf : IsInjectiveEnvelope f)
    (X Y : FGModuleCat.{u} A) (n : ℕ) :
    Ext X.obj Y.obj n ≃+
      Ext (ModuleCat.matlisDualObj R E Y.obj) (ModuleCat.matlisDualObj R E X.obj) n :=
  have : IsArtinianRing A := IsArtinianRing.of_finite R A
  have : IsArtinianRing Aᵐᵒᵖ := IsArtinianRing.of_finite R Aᵐᵒᵖ
  letI : HasExt.{u} (FGModuleCat.{u} A) := hasExt_of_enoughProjectives _
  letI : HasExt.{u} (FGModuleCat.{u} A)ᵒᵖ := hasExt_of_enoughInjectives _
  letI : HasExt.{u} (FGModuleCat.{u} Aᵐᵒᵖ) := hasExt_of_enoughProjectives _
  let F := hf.fgModuleCatMatlisDuality.functor
  letI := F.additive_of_preserves_binary_products
  (fgModuleCatExtAddEquiv A X Y n).symm.trans <| (Ext.opAddEquiv X Y n).trans <|
    (AddEquiv.ofBijective (F.mapExtAddHom (op Y) (op X) n)
      (F.mapExt_bijective_of_preservesInjectiveObjects _ _ n)).trans
      (fgModuleCatExtAddEquiv Aᵐᵒᵖ _ _ n)

/-- **Matlis duality preserves the vanishing of `Ext`**: for finitely generated modules `X` and
`Y` over an Artin `R`-algebra `A`, `Extⁿ_{Aᵐᵒᵖ}(D Y, D X) = 0` exactly when `Extⁿ_A(X, Y) = 0`.
This follows from the isomorphism `TauCeti.IsInjectiveEnvelope.matlisDualExtAddEquiv`. -/
theorem IsInjectiveEnvelope.subsingleton_ext_matlisDualObj_iff (hf : IsInjectiveEnvelope f)
    (X Y : FGModuleCat.{u} A) (n : ℕ) :
    Subsingleton (Ext (ModuleCat.matlisDualObj R E Y.obj) (ModuleCat.matlisDualObj R E X.obj) n) ↔
      Subsingleton (Ext X.obj Y.obj n) :=
  (hf.matlisDualExtAddEquiv X Y n).toEquiv.subsingleton_congr.symm

end TauCeti
