/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FGModuleCat.Tilting.Basic
import TauCeti.Algebra.Homology.Ext.Equivalence
import TauCeti.Algebra.Homology.Ext.Opposite
import TauCeti.CategoryTheory.Abelian.Injective.Dimension.Basic
import TauCeti.CategoryTheory.ObjectProperty.HasFiniteResolution.Equivalence
import TauCeti.CategoryTheory.Preadditive.AdditiveClosure.Duality

/-!
# Classical tilting and cotilting under Artin duality

Over an Artin algebra `A`, a finitely generated left module `C` is classical cotilting
exactly when its Matlis dual `D C` is classical tilting over `Aᵐᵒᵖ`. The duality
`TauCeti.IsInjectiveEnvelope.fgModuleCatMatlisDuality` interchanges injective and
projective dimensions and reverses the arguments of Ext.

For every `C`, duality exchanges resolutions of the injective cogenerator `D A` by
`add C` with coresolutions of the regular right module by `add (D C)` of the same length.
The terms correspond by `CategoryTheory.Equivalence.additiveClosure_functor_obj_op_iff`.

## References

* M. Auslander, I. Reiten, S. O. Smalø, *Representation Theory of Artin Algebras*, §II.3.
* M. Auslander and I. Reiten, *Applications of contravariantly finite subcategories*,
  Advances in Mathematics 86 (1991), 111–152, §5.
-/

public section

namespace TauCeti.IsInjectiveEnvelope

open CategoryTheory CategoryTheory.Abelian CategoryTheory.ObjectProperty FGModuleCat Opposite

universe u v

variable {R : Type v} [CommRing R] [IsArtinianRing R] [Small.{u} R]
  {A : Type u} [Ring A] [Algebra R A] [Module.Finite R A]
  {E : Type u} [AddCommGroup E] [Module R E] {f : R ⧸ Ring.jacobson R →ₗ[R] E}
  (hf : IsInjectiveEnvelope f) (C : FGModuleCat.{u} A)

/-- The dual of the regular right module has an `add C`-resolution of length `n` if and
only if the regular right module has an `add (D C)`-coresolution of length `n`. -/
theorem hasFiniteResolutionOfLength_matlisDualRegular_iff (n : ℕ) :
    (additiveClosure C).hasFiniteResolutionOfLength n hf.fgModuleCatMatlisDualRegular ↔
      (additiveClosure (hf.fgModuleCatMatlisDuality.functor.obj
        (op C))).op.hasFiniteResolutionOfLength n (op (of Aᵐᵒᵖ Aᵐᵒᵖ)) := by
  let e := hf.fgModuleCatMatlisDuality (A := A)
  let P := (additiveClosure (e.functor.obj (op C))).op
  have h : additiveClosure C = P.inverseImage e.rightOp.functor := by
    ext X
    exact (e.additiveClosure_functor_obj_op_iff (M := C) (X := X)).symm
  rw [h, hasFiniteResolutionOfLength_inverseImage_equivalence]
  exact (P.hasFiniteResolutionOfLength n).prop_iff_of_iso
    (hf.fgModuleCatMatlisDualObjFgModuleCatMatlisDualRegularIso (A := A)).symm.op

/-- A finitely generated left module over an Artin algebra is classical cotilting
if and only if its Matlis dual is classical tilting over the opposite algebra. -/
theorem isClassicalCotilting_iff_isClassicalTilting_matlisDual :
    letI := IsArtinianRing.of_finite R Aᵐᵒᵖ
    C.IsClassicalCotilting hf ↔
      (hf.fgModuleCatMatlisDuality.functor.obj (op C)).IsClassicalTilting := by
  have := IsArtinianRing.of_finite R A
  have := IsArtinianRing.of_finite R Aᵐᵒᵖ
  let : HasExt.{u} (FGModuleCat.{u} A) := hasExt_of_enoughProjectives _
  let : HasExt.{u} (FGModuleCat.{u} A)ᵒᵖ := hasExt_of_enoughInjectives _
  let : HasExt.{u} (FGModuleCat.{u} Aᵐᵒᵖ) := hasExt_of_enoughProjectives _
  let e := hf.fgModuleCatMatlisDuality (A := A)
  have hdim : injectiveDimension C = projectiveDimension (e.functor.obj (op C)) := by simp
  have hext (n : ℕ) : Subsingleton (Ext.{u} C C n) ↔
      Subsingleton (Ext.{u} (e.functor.obj (op C)) (e.functor.obj (op C)) n) :=
    ((Ext.opAddEquiv C C n).trans (e.extAddEquiv (op C) (op C) n)).toEquiv.subsingleton_congr
  have hres : (additiveClosure C).hasFiniteResolution hf.fgModuleCatMatlisDualRegular ↔
      (additiveClosure (e.functor.obj (op C))).op.hasFiniteResolution (op (of Aᵐᵒᵖ Aᵐᵒᵖ)) := by
    rw [hasFiniteResolution_iff, hasFiniteResolution_iff]
    exact exists_congr (hf.hasFiniteResolutionOfLength_matlisDualRegular_iff C)
  constructor
  · intro h
    exact ⟨hdim ▸ h.injectiveDimension_lt_top, fun i ↦ (hext _).mp (h.selfExt i),
      hres.mp h.resolution⟩
  · intro h
    exact ⟨hdim.symm ▸ h.projectiveDimension_lt_top, fun i ↦ (hext _).mpr (h.selfExt i),
      hres.mpr h.coresolution⟩

end TauCeti.IsInjectiveEnvelope
