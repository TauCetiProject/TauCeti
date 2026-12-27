/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Core
public import Mathlib.CategoryTheory.Subobject.MonoOver
public import TauCeti.AlgebraicGeometry.LineBundle.Germ
public import TauCeti.AlgebraicGeometry.LineBundle.Stalk

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Rationally framed line bundles

A rationally framed line bundle on an irreducible scheme `X` is an invertible module with a
monomorphism into the rational-function sheaf `𝒦_X`. Morphisms are isomorphisms compatible with
the frames. They form a thin groupoid: there is at most one morphism between two objects.
On an integral scheme a frame is equivalently a `K(X)`-linear trivialization of the generic
stalk.

## Main declarations

* `TauCeti.AlgebraicGeometry.RationallyFramedLineBundle`: the groupoid of rationally framed
  line bundles, constructed from a mono frame by `RationallyFramedLineBundle.mk'`.
* `RationallyFramedLineBundle.genericFrame` and `RationallyFramedLineBundle.ofGenericFrame`:
  mutually inverse conversions between mono frames and generic-stalk trivializations.
* `RationallyFramedLineBundle.comp_frame_eq_frame_iff`: frame compatibility of a module
  morphism can be checked on generic stalks.

The Weil-divisor classification is in
`TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.RationallyFramed`.

## References

* R. Hartshorne, *Algebraic Geometry*, Proposition II.6.13(a), the correspondence between
  Cartier divisors and invertible subsheaves of `𝒦_X`.
-/

public section

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

/-- A **rationally framed line bundle** on an irreducible scheme `X`: a line bundle together with a
*frame*, a monomorphism from it into the sheaf `𝒦_X` of rational functions. When `X` is integral,
`𝒦_X` is the constant sheaf `K(X)`, and a frame amounts to a `K(X)`-linear isomorphism of the
generic stalk of the line bundle with `K(X)`. -/
abbrev RationallyFramedLineBundle (X : Scheme.{u}) [IrreducibleSpace X] :=
  Core (ObjectProperty.FullSubcategory fun L : MonoOver (Scheme.rationalFunctions X) ↦
    SheafOfModules.isInvertible X L.obj.left)

namespace RationallyFramedLineBundle

variable {X : Scheme.{u}} [IrreducibleSpace X]

/-- The underlying module sheaf of a rationally framed line bundle. -/
abbrev obj (L : RationallyFramedLineBundle X) : X.Modules := L.of.obj.obj.left

instance isInvertible (L : RationallyFramedLineBundle X) :
    SheafOfModules.isInvertible X L.obj := L.of.property

/-- The embedding of a rationally framed line bundle into the rational functions. -/
abbrev frame (L : RationallyFramedLineBundle X) : L.obj ⟶ Scheme.rationalFunctions X :=
  L.of.obj.arrow

instance mono_frame (L : RationallyFramedLineBundle X) : Mono L.frame := inferInstance

/-- Construct a rationally framed line bundle from an invertible module and a monomorphism
into the rational-function sheaf. The body is exposed to identify its underlying module
with the supplied module. -/
@[expose]
def mk' (M : X.Modules) [SheafOfModules.isInvertible X M]
    (ι : M ⟶ Scheme.rationalFunctions X) [Mono ι] : RationallyFramedLineBundle X :=
  ⟨⟨MonoOver.mk ι, ‹_›⟩⟩

@[simp]
lemma mk'_obj (M : X.Modules) [SheafOfModules.isInvertible X M]
    (ι : M ⟶ Scheme.rationalFunctions X) [Mono ι] : (mk' M ι).obj = M :=
  (rfl)

@[simp]
lemma mk'_frame (M : X.Modules) [SheafOfModules.isInvertible X M]
    (ι : M ⟶ Scheme.rationalFunctions X) [Mono ι] : (mk' M ι).frame = ι :=
  (rfl)

instance (L L' : RationallyFramedLineBundle X) : Subsingleton (L ⟶ L') :=
  ⟨fun _ _ ↦ Core.hom_ext ((ObjectProperty.ι _).map_injective (Subsingleton.elim _ _))⟩

/-- A morphism of rationally framed line bundles from an isomorphism compatible with the
frames. -/
def homMk {L L' : RationallyFramedLineBundle X} (e : L.obj ≅ L'.obj)
    (he : e.hom ≫ L'.frame = L.frame) : L ⟶ L' :=
  ⟨ObjectProperty.isoMk _ (MonoOver.isoMk e he)⟩

/-- The isomorphism of modules underlying a morphism of rationally framed line bundles. -/
def isoOfHom {L L' : RationallyFramedLineBundle X} (φ : L ⟶ L') : L.obj ≅ L'.obj :=
  (MonoOver.forget _ ⋙ Over.forget _).mapIso ((ObjectProperty.ι _).mapIso φ.iso)

/-- The isomorphism underlying a morphism built from an isomorphism is that isomorphism. -/
@[simp]
lemma isoOfHom_homMk {L L' : RationallyFramedLineBundle X} (e : L.obj ≅ L'.obj)
    (he : e.hom ≫ L'.frame = L.frame) : isoOfHom (homMk e he) = e :=
  Iso.ext (rfl)

/-- The isomorphism underlying the identity morphism is the identity. -/
@[simp]
lemma isoOfHom_id (L : RationallyFramedLineBundle X) : isoOfHom (𝟙 L) = Iso.refl L.obj :=
  Iso.ext (rfl)

/-- The isomorphism underlying a composite is the composite of the isomorphisms. -/
@[simp]
lemma isoOfHom_comp {L L' L'' : RationallyFramedLineBundle X} (φ : L ⟶ L') (ψ : L' ⟶ L'') :
    isoOfHom (φ ≫ ψ) = isoOfHom φ ≪≫ isoOfHom ψ :=
  Iso.ext (rfl)

/-- The isomorphism underlying an inverse morphism is the inverse isomorphism. -/
@[simp]
lemma isoOfHom_inv {L L' : RationallyFramedLineBundle X} (φ : L ⟶ L') :
    isoOfHom (inv φ) = (isoOfHom φ).symm := by
  rw [← Groupoid.inv_eq_inv]
  exact Iso.ext (rfl)

/-- A morphism of rationally framed line bundles is compatible with the frames. -/
@[reassoc (attr := simp)]
lemma isoOfHom_hom_frame {L L' : RationallyFramedLineBundle X} (φ : L ⟶ L') :
    (isoOfHom φ).hom ≫ L'.frame = L.frame :=
  MonoOver.w φ.iso.hom.hom

/-- The line bundle underlying a rationally framed line bundle. -/
def toInvertibleSheaf (L : RationallyFramedLineBundle X) : InvertibleSheaf X :=
  ⟨L.obj, L.isInvertible⟩

@[simp]
lemma toInvertibleSheaf_obj (L : RationallyFramedLineBundle X) : L.toInvertibleSheaf.obj = L.obj :=
  (rfl)

end RationallyFramedLineBundle

namespace RationallyFramedLineBundle

variable {X : Scheme.{u}} [IsIntegral X]

/-- The generic-stalk trivialization determined by a rational frame. -/
def genericFrame (L : RationallyFramedLineBundle X) :
    L.obj.presheaf.stalk (genericPoint X) ≃ₗ[X.functionField] X.functionField :=
  let e := (Scheme.Modules.nonempty_linearEquiv_stalk_of_isInvertible L.obj (genericPoint X)).some
  haveI := Module.Finite.equiv e
  L.frame.genericStalkToFunctionField.linearEquivOfInjective
    (Scheme.Modules.Hom.genericStalkToFunctionField_injective_of_mono L.frame) e.finrank_eq.symm

/-- The generic frame is the generic-stalk map of the frame. -/
@[simp]
theorem toLinearMap_genericFrame (L : RationallyFramedLineBundle X) :
    L.genericFrame.toLinearMap = L.frame.genericStalkToFunctionField :=
  (rfl)

/-- The generic frame sends a section's germ to its image in the rational-function sheaf. -/
@[simp]
theorem genericFrame_germ (L : RationallyFramedLineBundle X) (U : X.Opens) [Nonempty U]
    (s : Γ(L.obj, U)) :
    L.genericFrame (L.obj.presheaf.germ U (genericPoint X) (Scheme.genericPoint_mem U) s) =
      Scheme.rationalFunctionsEquiv U (L.frame.app U s) :=
  L.frame.genericStalkToFunctionField_germ U s

/-- **Frame compatibility on the generic stalk.** A morphism `f : L ⟶ L'` of the underlying
modules is compatible with the frames exactly when the generic frames satisfy
`τ' ∘ f_η = τ`. -/
theorem comp_frame_eq_frame_iff {L L' : RationallyFramedLineBundle X} (f : L.obj ⟶ L'.obj) :
    f ≫ L'.frame = L.frame ↔
      L'.genericFrame.toLinearMap ∘ₗ f.stalkₗ (genericPoint X) = L.genericFrame.toLinearMap := by
  rw [toLinearMap_genericFrame, toLinearMap_genericFrame,
    ← Scheme.Modules.Hom.genericStalkToFunctionField_comp]
  exact (Scheme.Modules.Hom.genericStalkToFunctionField_injective L.obj).eq_iff.symm

/-- A morphism of rationally framed line bundles is compatible with the generic frames. -/
@[simp]
theorem genericFrame_stalkₗ_isoOfHom {L L' : RationallyFramedLineBundle X} (φ : L ⟶ L')
    (m : L.obj.presheaf.stalk (genericPoint X)) :
    L'.genericFrame ((isoOfHom φ).hom.stalkₗ (genericPoint X) m) = L.genericFrame m :=
  LinearMap.congr_fun ((comp_frame_eq_frame_iff (isoOfHom φ).hom).mp (isoOfHom_hom_frame φ)) m

/-- Construct a rationally framed line bundle from a trivialization of its generic stalk.
The body is exposed to identify its underlying module with the supplied module. -/
@[expose]
def ofGenericFrame (M : X.Modules) [SheafOfModules.isInvertible X M]
    (τ : M.presheaf.stalk (genericPoint X) ≃ₗ[X.functionField] X.functionField) :
    RationallyFramedLineBundle X :=
  mk' M (Scheme.Modules.rationalFunctionsHomOfGenericStalkMap M τ.toLinearMap)

@[simp]
lemma ofGenericFrame_obj (M : X.Modules) [SheafOfModules.isInvertible X M]
    (τ : M.presheaf.stalk (genericPoint X) ≃ₗ[X.functionField] X.functionField) :
    (ofGenericFrame M τ).obj = M :=
  (rfl)

@[simp]
lemma ofGenericFrame_frame (M : X.Modules) [SheafOfModules.isInvertible X M]
    (τ : M.presheaf.stalk (genericPoint X) ≃ₗ[X.functionField] X.functionField) :
    (ofGenericFrame M τ).frame =
      Scheme.Modules.rationalFunctionsHomOfGenericStalkMap M τ.toLinearMap :=
  (rfl)

/-- Passing from a generic-stalk trivialization to a mono frame and back recovers it. -/
@[simp]
theorem genericFrame_ofGenericFrame (M : X.Modules) [SheafOfModules.isInvertible X M]
    (τ : M.presheaf.stalk (genericPoint X) ≃ₗ[X.functionField] X.functionField) :
    (ofGenericFrame M τ).genericFrame = τ :=
  LinearEquiv.toLinearMap_injective
    ((toLinearMap_genericFrame _).trans
      (Scheme.Modules.genericStalkToFunctionField_rationalFunctionsHomOfGenericStalkMap M _))

/-- The frame induced by the generic frame of a rationally framed line bundle is its frame. The
general form, for any morphism to `𝒦_X`, is the simp lemma
`Scheme.Modules.rationalFunctionsHomOfGenericStalkMap_genericStalkToFunctionField`. -/
theorem rationalFunctionsHomOfGenericStalkMap_genericFrame (L : RationallyFramedLineBundle X) :
    Scheme.Modules.rationalFunctionsHomOfGenericStalkMap L.obj L.genericFrame.toLinearMap =
      L.frame := by
  rw [toLinearMap_genericFrame,
    Scheme.Modules.rationalFunctionsHomOfGenericStalkMap_genericStalkToFunctionField]

/-- Passing from a mono frame to its generic-stalk trivialization and back recovers the framed
bundle. -/
@[simp]
theorem ofGenericFrame_genericFrame (L : RationallyFramedLineBundle X) :
    ofGenericFrame L.obj L.genericFrame = L := by
  apply congrArg Core.mk
  apply ObjectProperty.FullSubcategory.ext
  apply ObjectProperty.FullSubcategory.ext
  refine CostructuredArrow.obj_ext
    (Over.mk (Scheme.Modules.rationalFunctionsHomOfGenericStalkMap L.obj
      L.genericFrame.toLinearMap)) L.of.obj.obj rfl ?_
  -- The exposed constructor has the same module, so the remaining equation is of frames.
  change 𝟙 L.obj ≫ L.frame =
    Scheme.Modules.rationalFunctionsHomOfGenericStalkMap L.obj L.genericFrame.toLinearMap
  rw [Category.id_comp, rationalFunctionsHomOfGenericStalkMap_genericFrame]

end RationallyFramedLineBundle

end

end TauCeti.AlgebraicGeometry
