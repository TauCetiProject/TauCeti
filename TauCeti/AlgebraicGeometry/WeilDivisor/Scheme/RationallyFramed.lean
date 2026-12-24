/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Core
public import Mathlib.CategoryTheory.Discrete.Basic
public import Mathlib.CategoryTheory.Subobject.MonoOver
public import TauCeti.AlgebraicGeometry.LineBundle.Stalk
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.EulerCharacteristic
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.FunctionField
public import TauCeti.FieldTheory.FunctionField.Idele.Basic

import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.ValuativeCriterion

/-!
# Rationally framed line bundles are Weil divisors

Let `X` be an integral scheme with function field `K(X)` and sheaf of rational functions
`𝒦_X`. A *rationally framed line bundle* on `X` is a line bundle `L` together with an embedding
`ι : L ⟶ 𝒦_X`. Since `𝒦_X` is the constant sheaf `K(X)`, such an embedding amounts to a
`K(X)`-linear isomorphism of the generic stalk of `L` with `K(X)`, which is how the frame is often
stated. A morphism of rationally framed line bundles is an isomorphism of the underlying
modules compatible with the frames. Because frames are monomorphisms, there is at most one
morphism between two rationally framed line bundles, so they form a thin groupoid.

The sheaf `𝒪_X(D)` of a Weil divisor, framed by its inclusion `ι_D : 𝒪_X(D) ⟶ 𝒦_X`, is the basic
example. On a Noetherian integral scheme of dimension at most one whose codimension-one local
rings are discrete valuation rings, every rationally framed line bundle is isomorphic to exactly
one of these, so `D ↦ (𝒪_X(D), ι_D)` is an equivalence from the discrete groupoid of Weil divisors
onto the groupoid of rationally framed line bundles. Forgetting the frame recovers the surjection
from divisors onto isomorphism classes of line bundles, whose fibres are the linear equivalence
classes; the frame is what makes the correspondence bijective. The existence of the divisor is
`SchemeWeilDivisor.exists_iso_sheaf_hom_sheafι`: every embedding of a line bundle into `𝒦_X` is
the inclusion of some `𝒪_X(D)`, up to isomorphism.

On such a scheme which is moreover proper over a field `k`, an idele `a` of `K(X)` with divisor
`E(a) = Σ_P ord_P(a_P) P` gives the rationally framed line bundle `(𝒪_X(-E(a)), ι_{-E(a)})`.
When `H¹(X, 𝒪_X)` is finite-dimensional, its Euler-characteristic degree is `-deg E(a)`.

## Main declarations

* `TauCeti.AlgebraicGeometry.RationallyFramedLineBundle`: rationally framed line bundles, with
  their groupoid structure; morphisms are unique when they exist.
* `RationallyFramedLineBundle.genericFrame` and `RationallyFramedLineBundle.ofGenericFrame`:
  mutually inverse conversions between mono frames and generic-stalk trivializations.
* `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.toRationallyFramedLineBundle`: the framed sheaf
  `(𝒪_X(D), ι_D)` of a Weil divisor.
* `RationallyFramedLineBundle.exists_nonempty_iso_toRationallyFramedLineBundle` and
  `SchemeWeilDivisor.nonempty_iso_toRationallyFramedLineBundle_iff`: every rationally framed line
  bundle is the framed sheaf of a divisor, and of only one.
* `TauCeti.AlgebraicGeometry.RationallyFramedLineBundle.divisor`: that divisor, characterized by
  `RationallyFramedLineBundle.divisor_eq_iff`; it determines the bundle up to isomorphism
  (`RationallyFramedLineBundle.nonempty_iso_iff_divisor_eq`).
* `TauCeti.AlgebraicGeometry.RationallyFramedLineBundle.equivDiscrete`: the equivalence with the
  discrete groupoid of Weil divisors.
* `TauCeti.AlgebraicGeometry.RationallyFramedLineBundle.ofIdele` and
  `RationallyFramedLineBundle.eulerDegree_toInvertibleSheaf_ofIdele`: the rationally framed line
  bundle of an idele and its degree. Every framed bundle comes from an idele
  (`RationallyFramedLineBundle.exists_nonempty_iso_ofIdele`); two ideles give isomorphic bundles
  exactly when their quotient is a unit idele
  (`RationallyFramedLineBundle.nonempty_iso_ofIdele_iff`).

## References

* R. Hartshorne, *Algebraic Geometry*, Proposition II.6.13(a), the correspondence between
  Cartier divisors and invertible subsheaves of `𝒦_X`, and Corollary II.6.16.
-/

public section

open CategoryTheory AlgebraicGeometry Order TopologicalSpace Opposite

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

private def genericFrameAddHom (L : RationallyFramedLineBundle X) :
    L.obj.presheaf.stalk (genericPoint X) ⟶ AddCommGrpCat.of X.functionField :=
  Limits.colimit.desc ((OpenNhds.inclusion (genericPoint X)).op ⋙ L.obj.presheaf) {
    pt := AddCommGrpCat.of X.functionField
    ι := {
      app := fun U ↦
        have : Nonempty U.unop.val := ⟨⟨_, U.unop.property⟩⟩
        AddCommGrpCat.ofHom ((Scheme.rationalFunctionsEquiv U.unop.val).toAddMonoidHom.comp
          (L.frame.app U.unop.val).hom)
      naturality := by
        intro U V i
        have : Nonempty U.unop.val := ⟨⟨_, U.unop.property⟩⟩
        have : Nonempty V.unop.val := ⟨⟨_, V.unop.property⟩⟩
        ext s
        -- Evaluate the cocone's composite functor on sections to use section naturality.
        change Scheme.rationalFunctionsEquiv V.unop.val
          (L.frame.app V.unop.val (L.obj.presheaf.map
            ((OpenNhds.inclusion (genericPoint X)).map i.unop).op s)) = _
        have : Nonempty ((OpenNhds.inclusion (genericPoint X)).obj U.unop) :=
          ⟨⟨_, U.unop.property⟩⟩
        have : Nonempty ((OpenNhds.inclusion (genericPoint X)).obj V.unop) :=
          ⟨⟨_, V.unop.property⟩⟩
        exact (congrArg (Scheme.rationalFunctionsEquiv V.unop.val)
          (L.frame.naturality_apply ((OpenNhds.inclusion (genericPoint X)).map i.unop) s)).trans
            (Scheme.rationalFunctionsEquiv_map
              ((OpenNhds.inclusion (genericPoint X)).map i.unop) _) } }

private lemma genericFrameAddHom_germ (L : RationallyFramedLineBundle X) (U : X.Opens)
    (hU : genericPoint X ∈ U) (s : Γ(L.obj, U)) :
    genericFrameAddHom L (L.obj.presheaf.germ U (genericPoint X) hU s) =
      have : Nonempty U := ⟨⟨_, hU⟩⟩
      Scheme.rationalFunctionsEquiv U (L.frame.app U s) := by
  dsimp only [genericFrameAddHom, TopCat.Presheaf.germ]
  exact DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom
    (Limits.colimit.ι_desc
      (F := (OpenNhds.inclusion (genericPoint X)).op ⋙ L.obj.presheaf)
      _ (op (⟨U, hU⟩ : OpenNhds (genericPoint X))))) s

private def genericFrameLinearMap (L : RationallyFramedLineBundle X) :
    L.obj.presheaf.stalk (genericPoint X) →ₗ[X.functionField] X.functionField where
  toAddHom := (genericFrameAddHom L).hom
  map_smul' r m := by
    -- Expose the additive-map projection so that the germ computation applies.
    change genericFrameAddHom L (r • m) = r • genericFrameAddHom L m
    obtain ⟨U, hU, r, rfl⟩ := X.presheaf.exists_germ_eq r
    obtain ⟨V, hV, s, rfl⟩ := L.obj.presheaf.exists_germ_eq m
    have hUV : genericPoint X ∈ U ⊓ V := ⟨hU, hV⟩
    have : Nonempty (U ⊓ V : X.Opens) := ⟨⟨_, hUV⟩⟩
    rw [← X.presheaf.germ_res_apply (homOfLE inf_le_left) _ hUV r,
      ← L.obj.presheaf.germ_res_apply (homOfLE inf_le_right) _ hUV s,
      ← L.obj.germ_smul, genericFrameAddHom_germ, genericFrameAddHom_germ,
      L.frame.app_smul, LinearEquiv.map_smul]
    -- The function field is the generic local ring, and its self-action is multiplication.
    change _ = X.presheaf.germ (U ⊓ V) (genericPoint X) hUV _ * _
    rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra]

private lemma genericFrameLinearMap_injective (L : RationallyFramedLineBundle X) :
    Function.Injective (genericFrameLinearMap L) := by
  intro s t h
  obtain ⟨U, hU, s, rfl⟩ := L.obj.presheaf.exists_germ_eq s
  obtain ⟨V, hV, t, rfl⟩ := L.obj.presheaf.exists_germ_eq t
  have hUV : genericPoint X ∈ U ⊓ V := ⟨hU, hV⟩
  have : Nonempty (U ⊓ V : X.Opens) := ⟨⟨_, hUV⟩⟩
  rw [← L.obj.presheaf.germ_res_apply (homOfLE inf_le_left) _ hUV s,
    ← L.obj.presheaf.germ_res_apply (homOfLE inf_le_right) _ hUV t] at h ⊢
  -- The linear map has the additive stalk map as its underlying function.
  change genericFrameAddHom L _ = genericFrameAddHom L _ at h
  rw [genericFrameAddHom_germ, genericFrameAddHom_germ] at h
  have hmono : Mono L.frame := L.of.obj.property
  have : Mono L.frame.val := @Functor.map_mono _ _ _ _ (SheafOfModules.forget _) _ _ _ L.frame hmono
  have hst := PresheafOfModules.injective_of_mono L.frame.val (op (U ⊓ V))
    ((Scheme.rationalFunctionsEquiv (U ⊓ V)).injective h)
  exact congrArg (L.obj.presheaf.germ (U ⊓ V) (genericPoint X) hUV) hst

/-- The generic-stalk trivialization determined by a rational frame. -/
def genericFrame (L : RationallyFramedLineBundle X) :
    L.obj.presheaf.stalk (genericPoint X) ≃ₗ[X.functionField] X.functionField := by
  let f := genericFrameLinearMap L
  have hf := genericFrameLinearMap_injective L
  have e := (Scheme.Modules.nonempty_linearEquiv_stalk_of_isInvertible L.obj
    (genericPoint X)).some
  have hne : f ≠ 0 := by
    intro h
    have : e 1 = e 0 := hf (by simp [f, h])
    exact one_ne_zero (e.injective this)
  exact LinearEquiv.ofBijective f ⟨hf,
    surjective_of_ne_zero_of_finrank_eq_one (Module.finrank_self _) hne⟩

/-- The generic frame sends a section's germ to its image in the rational-function sheaf. -/
@[simp]
theorem genericFrame_germ (L : RationallyFramedLineBundle X) (U : X.Opens) [Nonempty U]
    (s : Γ(L.obj, U)) :
    L.genericFrame (L.obj.presheaf.germ U (genericPoint X) (Scheme.genericPoint_mem U) s) =
      Scheme.rationalFunctionsEquiv U (L.frame.app U s) :=
  genericFrameAddHom_germ L U _ s

/-- Construct a rationally framed line bundle from a trivialization of its generic stalk.
The body is exposed to identify its underlying module with the supplied module. -/
@[expose]
def ofGenericFrame (M : X.Modules) [SheafOfModules.isInvertible X M]
    (τ : M.presheaf.stalk (genericPoint X) ≃ₗ[X.functionField] X.functionField) :
    RationallyFramedLineBundle X :=
  ⟨⟨MonoOver.mk (Scheme.Modules.rationalFunctionsHomOfGenericFrame M τ), ‹_›⟩⟩

/-- Passing from a generic-stalk trivialization to a mono frame and back recovers it. -/
@[simp]
theorem genericFrame_ofGenericFrame (M : X.Modules) [SheafOfModules.isInvertible X M]
    (τ : M.presheaf.stalk (genericPoint X) ≃ₗ[X.functionField] X.functionField) :
    (ofGenericFrame M τ).genericFrame = τ := by
  ext m
  obtain ⟨U, hU, s, rfl⟩ := M.presheaf.exists_germ_eq m
  have : Nonempty U := ⟨⟨_, hU⟩⟩
  exact (genericFrame_germ (ofGenericFrame M τ) U s).trans
    (Scheme.Modules.rationalFunctionsEquiv_rationalFunctionsHomOfGenericFrame_app M τ U s)

/-- Passing from a mono frame to its generic-stalk trivialization and back recovers the framed
bundle. -/
@[simp]
theorem ofGenericFrame_genericFrame (L : RationallyFramedLineBundle X) :
    ofGenericFrame L.obj L.genericFrame = L := by
  apply congrArg Core.mk
  apply ObjectProperty.FullSubcategory.ext
  apply ObjectProperty.FullSubcategory.ext
  refine CostructuredArrow.obj_ext
    (Over.mk (Scheme.Modules.rationalFunctionsHomOfGenericFrame L.obj L.genericFrame))
    L.of.obj.obj rfl ?_
  -- The exposed constructor has the same module, so the remaining equation is of frames.
  change 𝟙 L.obj ≫ L.frame = Scheme.Modules.rationalFunctionsHomOfGenericFrame L.obj L.genericFrame
  rw [Category.id_comp]
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  let V := U.unop
  by_cases hV : Nonempty V
  · have := hV
    ext s
    apply (Scheme.rationalFunctionsEquiv V).injective
    exact (genericFrame_germ L V s).symm.trans
      (Scheme.Modules.rationalFunctionsEquiv_rationalFunctionsHomOfGenericFrame_app
        L.obj L.genericFrame V s).symm
  · ext s
    exact TopCat.Presheaf.section_ext
      ⟨(Scheme.rationalFunctions X).presheaf, (Scheme.rationalFunctions X).isSheaf⟩
      V _ _ fun x hx ↦ (hV ⟨⟨x, hx⟩⟩).elim

end RationallyFramedLineBundle

variable {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X]
  [∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X))]
  (hX : ∀ y : X, coheight y ≤ 1)

namespace SchemeWeilDivisor

/-- The sheaf `𝒪_X(D)` of a Weil divisor, framed by its inclusion `𝒪_X(D) ⟶ 𝒦_X`, on a Noetherian
integral scheme of dimension at most one whose codimension-one local rings are discrete valuation
rings.

The body is exposed so that the frame can be stated as `sheafι D`, whose source is `𝒪_X(D)`. -/
@[expose]
def toRationallyFramedLineBundle (D : SchemeWeilDivisor X) : RationallyFramedLineBundle X :=
  ⟨⟨MonoOver.mk (sheafι D),
    (isLocallyPrincipal_of_forall_coheight_le_one hX D).isInvertible_sheaf hX⟩⟩

@[simp]
lemma toRationallyFramedLineBundle_obj (D : SchemeWeilDivisor X) :
    (D.toRationallyFramedLineBundle hX).obj = sheaf D :=
  (rfl)

@[simp]
lemma toRationallyFramedLineBundle_frame (D : SchemeWeilDivisor X) :
    (D.toRationallyFramedLineBundle hX).frame = sheafι D :=
  (rfl)

/-- Forgetting the rational frame of a divisor sheaf gives its usual invertible sheaf. -/
@[simp]
lemma toRationallyFramedLineBundle_toInvertibleSheaf (D : SchemeWeilDivisor X) :
    (D.toRationallyFramedLineBundle hX).toInvertibleSheaf = toInvertibleSheaf hX D := by
  apply ObjectProperty.FullSubcategory.ext
  rw [RationallyFramedLineBundle.toInvertibleSheaf_obj, toRationallyFramedLineBundle_obj,
    toInvertibleSheaf_obj]

include hX in
/-- **The framed sheaf determines the divisor.** A morphism between the framed sheaves of two Weil
divisors exists only when the divisors are equal. -/
theorem eq_of_hom_toRationallyFramedLineBundle {D E : SchemeWeilDivisor X}
    (φ : D.toRationallyFramedLineBundle hX ⟶ E.toRationallyFramedLineBundle hX) : D = E :=
  le_antisymm
    (le_of_comp_sheafι_eq (isLocallyPrincipal_of_forall_coheight_le_one hX D)
      (RationallyFramedLineBundle.isoOfHom φ).hom
      (RationallyFramedLineBundle.isoOfHom_hom_frame φ))
    (le_of_comp_sheafι_eq (isLocallyPrincipal_of_forall_coheight_le_one hX E)
      (RationallyFramedLineBundle.isoOfHom (Groupoid.inv φ)).hom
      (RationallyFramedLineBundle.isoOfHom_hom_frame (Groupoid.inv φ)))

include hX in
/-- The framed sheaves of two Weil divisors are isomorphic exactly when the divisors are
equal. -/
theorem nonempty_iso_toRationallyFramedLineBundle_iff {D E : SchemeWeilDivisor X} :
    Nonempty (D.toRationallyFramedLineBundle hX ≅ E.toRationallyFramedLineBundle hX) ↔ D = E :=
  ⟨fun ⟨φ⟩ ↦ eq_of_hom_toRationallyFramedLineBundle hX φ.hom, fun h ↦ h ▸ ⟨Iso.refl _⟩⟩

end SchemeWeilDivisor

namespace RationallyFramedLineBundle

open SchemeWeilDivisor Scheme.Modules

include hX in
/-- **Every rationally framed line bundle is the framed sheaf of a divisor.** On a Noetherian
integral scheme of dimension at most one whose codimension-one local rings are discrete valuation
rings, a line bundle `L` with a frame `ι : L ⟶ 𝒦_X` is isomorphic, compatibly with the frames,
to `𝒪_X(D)` with its inclusion into `𝒦_X`, for some Weil divisor `D`. -/
theorem exists_nonempty_iso_toRationallyFramedLineBundle (L : RationallyFramedLineBundle X) :
    ∃ D : SchemeWeilDivisor X, Nonempty (L ≅ D.toRationallyFramedLineBundle hX) := by
  obtain ⟨D, φ, hφ⟩ := exists_iso_sheaf_hom_sheafι hX L.obj L.frame
  exact ⟨D, ⟨(Groupoid.isoEquivHom _ _).symm
    (homMk (L' := D.toRationallyFramedLineBundle hX) φ hφ)⟩⟩

/-- The divisor of a rationally framed line bundle: the Weil divisor `D` whose framed sheaf
`(𝒪_X(D), ι_D)` is isomorphic to it. -/
def divisor (L : RationallyFramedLineBundle X) : SchemeWeilDivisor X :=
  (exists_nonempty_iso_toRationallyFramedLineBundle hX L).choose

/-- A rationally framed line bundle is isomorphic to the framed sheaf of its divisor. -/
def isoToRationallyFramedLineBundleDivisor (L : RationallyFramedLineBundle X) :
    L ≅ (L.divisor hX).toRationallyFramedLineBundle hX :=
  (exists_nonempty_iso_toRationallyFramedLineBundle hX L).choose_spec.some

/-- Forgetting the rational frame identifies the line-bundle class with the class of the
associated divisor. -/
theorem mk_toInvertibleSheaf (L : RationallyFramedLineBundle X) :
    LineBundleClass.mk L.toInvertibleSheaf = toLineBundleClass hX (L.divisor hX) := by
  apply ((toLineBundleClass_eq_mk_iff hX).mpr _).symm
  rw [SchemeWeilDivisor.toInvertibleSheaf_obj, toInvertibleSheaf_obj]
  exact ⟨(isoOfHom (L.isoToRationallyFramedLineBundleDivisor hX).hom).symm⟩

/-- The divisor of a rationally framed line bundle is the unique divisor whose framed sheaf is
isomorphic to it. -/
theorem divisor_eq_iff {L : RationallyFramedLineBundle X} {D : SchemeWeilDivisor X} :
    L.divisor hX = D ↔ Nonempty (L ≅ D.toRationallyFramedLineBundle hX) :=
  ⟨fun h ↦ h ▸ ⟨L.isoToRationallyFramedLineBundleDivisor hX⟩, fun ⟨φ⟩ ↦
    (nonempty_iso_toRationallyFramedLineBundle_iff hX).mp
      ⟨(L.isoToRationallyFramedLineBundleDivisor hX).symm ≪≫ φ⟩⟩

/-- The divisor of the framed sheaf of `D` is `D`. -/
@[simp]
theorem divisor_toRationallyFramedLineBundle (D : SchemeWeilDivisor X) :
    (D.toRationallyFramedLineBundle hX).divisor hX = D :=
  (divisor_eq_iff hX).mpr ⟨Iso.refl _⟩

/-- **Rationally framed line bundles are classified by their divisors.** Two rationally framed
line bundles are isomorphic exactly when they have the same divisor. -/
theorem nonempty_iso_iff_divisor_eq {L L' : RationallyFramedLineBundle X} :
    Nonempty (L ≅ L') ↔ L.divisor hX = L'.divisor hX := by
  refine ⟨fun ⟨φ⟩ ↦ (divisor_eq_iff hX).mpr
    ⟨φ ≪≫ L'.isoToRationallyFramedLineBundleDivisor hX⟩, fun h ↦ ?_⟩
  exact ⟨L.isoToRationallyFramedLineBundleDivisor hX ≪≫ eqToIso (by rw [h]) ≪≫
    (L'.isoToRationallyFramedLineBundleDivisor hX).symm⟩

/-- The framed sheaves of Weil divisors, as a functor from the discrete groupoid of divisors. -/
def ofDiscrete : Discrete (SchemeWeilDivisor X) ⥤ RationallyFramedLineBundle X :=
  Discrete.functor (toRationallyFramedLineBundle hX)

@[simp]
lemma ofDiscrete_obj (D : Discrete (SchemeWeilDivisor X)) :
    (ofDiscrete hX).obj D = D.as.toRationallyFramedLineBundle hX :=
  (rfl)

/-- The functor `D ↦ (𝒪_X(D), ι_D)` from the discrete groupoid of Weil divisors to rationally
framed line bundles is an equivalence of categories. -/
instance isEquivalence_ofDiscrete : (ofDiscrete hX).IsEquivalence where
  faithful := ⟨fun _ ↦ Subsingleton.elim _ _⟩
  full := ⟨fun {_ _} φ ↦ ⟨Discrete.eqToHom (eq_of_hom_toRationallyFramedLineBundle hX φ),
    Subsingleton.elim _ _⟩⟩
  essSurj := ⟨fun L ↦ ⟨⟨L.divisor hX⟩, ⟨(L.isoToRationallyFramedLineBundleDivisor hX).symm⟩⟩⟩

/-- **The groupoid of rationally framed line bundles is the discrete groupoid of Weil divisors.**
On a Noetherian integral scheme of dimension at most one whose codimension-one local rings are
discrete valuation rings, `D ↦ (𝒪_X(D), ι_D)` is an equivalence of categories; its inverse sends
a rationally framed line bundle to its divisor. -/
def equivDiscrete : RationallyFramedLineBundle X ≌ Discrete (SchemeWeilDivisor X) :=
  (ofDiscrete hX).asEquivalence.symm

@[simp]
lemma equivDiscrete_inverse : (equivDiscrete hX).inverse = ofDiscrete hX :=
  (rfl)

@[simp]
lemma equivDiscrete_functor_obj_as (L : RationallyFramedLineBundle X) :
    ((equivDiscrete hX).functor.obj L).as = L.divisor hX :=
  ((divisor_eq_iff hX).mpr ⟨(equivDiscrete hX).unitIso.app L ≪≫ eqToIso (ofDiscrete_obj hX _)⟩).symm

section Idele

variable (k : Type u) [Field k] [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]

/-- The rationally framed line bundle of an idele `a` of the function field of a proper curve: the
sheaf `𝒪_X(-E(a))`, framed by its inclusion into `𝒦_X`, where `E(a) = Σ_P ord_P(a_P) P` is the
divisor of `a` (`TauCeti.IdeleGroup.divisor`) transported to `X` along the identification of
places of `K(X)` with closed points (`SchemeWeilDivisor.equivFunctionFieldDivisor`). Thus the
idele that is a uniformizer at `P` and `1` elsewhere gives `𝒪_X(-P)`. -/
def ofIdele (a : IdeleGroup k X.functionField) : RationallyFramedLineBundle X :=
  haveI : X.IsSeparated := Scheme.IsSeparated.of_isSeparated (X ↘ Spec (.of k))
  ((equivFunctionFieldDivisor (UniversallyClosed.valuativeCriterion_existence _) hX).symm
    (-IdeleGroup.divisor a)).toRationallyFramedLineBundle hX

/-- The rationally framed line bundle of an idele is the framed sheaf of minus its divisor:
`ofIdele` has divisor `-E(a)`, transported to `X`. -/
theorem equivFunctionFieldDivisor_divisor_ofIdele [X.IsSeparated]
    (hex : ValuativeCriterion.Existence (X ↘ Spec (.of k)))
    (a : IdeleGroup k X.functionField) :
    equivFunctionFieldDivisor hex hX ((ofIdele hX k a).divisor hX) = -IdeleGroup.divisor a := by
  rw [ofIdele, divisor_toRationallyFramedLineBundle, AddEquiv.apply_symm_apply]

/-- Every rationally framed line bundle on a proper curve is represented by an idele. -/
theorem exists_nonempty_iso_ofIdele (L : RationallyFramedLineBundle X) :
    ∃ a : IdeleGroup k X.functionField, Nonempty (L ≅ ofIdele hX k a) := by
  have : X.IsSeparated := Scheme.IsSeparated.of_isSeparated (X ↘ Spec (.of k))
  let hex := UniversallyClosed.valuativeCriterion_existence (X ↘ Spec (.of k))
  obtain ⟨a, ha⟩ := IdeleGroup.divisor_surjective
    (-equivFunctionFieldDivisor hex hX (L.divisor hX))
  refine ⟨a, (nonempty_iso_iff_divisor_eq hX).mpr ?_⟩
  apply (equivFunctionFieldDivisor hex hX).injective
  rw [equivFunctionFieldDivisor_divisor_ofIdele hX k hex, ha, neg_neg]

/-- Two ideles represent isomorphic rationally framed line bundles exactly when their quotient
is a unit idele. -/
theorem nonempty_iso_ofIdele_iff (a b : IdeleGroup k X.functionField) :
    Nonempty (ofIdele hX k a ≅ ofIdele hX k b) ↔
      a / b ∈ IdeleGroup.unitIdeles k X.functionField := by
  have : X.IsSeparated := Scheme.IsSeparated.of_isSeparated (X ↘ Spec (.of k))
  let hex := UniversallyClosed.valuativeCriterion_existence (X ↘ Spec (.of k))
  rw [nonempty_iso_iff_divisor_eq hX,
    ← (equivFunctionFieldDivisor hex hX).injective.eq_iff,
    equivFunctionFieldDivisor_divisor_ofIdele hX k hex,
    equivFunctionFieldDivisor_divisor_ofIdele hX k hex, neg_inj,
    ← sub_eq_zero, ← IdeleGroup.divisor_div, IdeleGroup.divisor_eq_zero_iff]

/-- **The degree of the line bundle of an idele.** On a proper curve over `k` whose
codimension-one local rings are discrete valuation rings and whose `H¹(X, 𝒪_X)` is
finite-dimensional, the rationally framed line bundle of an idele `a` has Euler-characteristic
degree `-Σ_P ord_P(a_P) [κ(P) : k]`, minus the degree of the divisor of `a`. -/
theorem eulerDegree_toInvertibleSheaf_ofIdele
    [FiniteDimensional k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1)]
    (a : IdeleGroup k X.functionField) :
    (ofIdele hX k a).toInvertibleSheaf.eulerDegree k = -Divisor.degree (IdeleGroup.divisor a) := by
  have : X.IsSeparated := Scheme.IsSeparated.of_isSeparated (X ↘ Spec (.of k))
  have hex := UniversallyClosed.valuativeCriterion_existence (X ↘ Spec (.of k))
  rw [InvertibleSheaf.eulerDegree_eq_relativeDegree k hX
      (isoOfHom (isoToRationallyFramedLineBundleDivisor hX (ofIdele hX k a)).hom),
    ← degree_equivFunctionFieldDivisor hex hX, equivFunctionFieldDivisor_divisor_ofIdele hX k hex a,
    map_neg]

end Idele

end RationallyFramedLineBundle

end

end TauCeti.AlgebraicGeometry
