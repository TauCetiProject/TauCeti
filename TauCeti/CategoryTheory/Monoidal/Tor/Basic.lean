/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.CategoryTheory.Monoidal.Tor
public import TauCeti.Algebra.Homology.Monoidal.Tensor.Coefficients
public import TauCeti.CategoryTheory.Abelian.LeftDerived
public import TauCeti.CategoryTheory.Abelian.Projective.Dimension.Basic
import Mathlib.CategoryTheory.Abelian.Exact
import TauCeti.Algebra.Homology.HomologicalComplex.Colimits
import TauCeti.CategoryTheory.Abelian.LeftDerived.Additive
import TauCeti.CategoryTheory.Monoidal.Preadditive
import TauCeti.CategoryTheory.ObjectProperty.KilledBy

/-!
# `Tor` from a projective presentation of length one

Mathlib's `CategoryTheory.Tor C n` derives the tensor product in its second variable:
`((Tor C n).obj X).obj M` is `Lₙ(X ⊗ -)(M)`. Let `S : 0 ⟶ P₁ ⟶ P₀ ⟶ M ⟶ 0` be a short exact
sequence with `P₁` and `P₀` projective. Then

* `Tor₁(X, M)` is the kernel of `X ◁ S.f : X ⊗ P₁ ⟶ X ⊗ P₀`
  (`CategoryTheory.ShortComplex.ShortExact.torOneIsoKernel`), naturally in `X` and in maps of
  such presentations, sending the homology class of a cycle of `X ⊗ -` applied to the resolution
  to that cycle;
* `Torₙ(X, M)` vanishes for `n ≥ 2`
  (`CategoryTheory.ShortComplex.ShortExact.isZero_Tor_add_two`);
  in particular `Torₙ(X, Y)` vanishes for `n ≥ 2` whenever `Y` has projective dimension at most
  one (`CategoryTheory.isZero_Tor_add_two_of_hasProjectiveDimensionLE_one`), as computed on the
  presentation `0 ⟶ ker π ⟶ P ⟶ Y ⟶ 0`, whose kernel is then projective.

Symmetrically, `Tor'₁(M, X)`, for Mathlib's `CategoryTheory.Tor'` deriving the first variable, is
the kernel of `S.f ▷ X : P₁ ⊗ X ⟶ P₀ ⊗ X`
(`CategoryTheory.ShortComplex.ShortExact.tor'OneIsoKernel`), with the same naturality.

Over a principal ideal domain the boundaries and cycles of a complex of free modules are free, so
the homology `Hⱼ` has the presentation `0 ⟶ Bⱼ ⟶ Zⱼ ⟶ Hⱼ ⟶ 0`. This identifies the `Tor₁` terms
of the Künneth short exact sequence `0 ⟶ ⨁ Hᵢ ⊗ Hⱼ ⟶ Hₙ(K ⊗ L) ⟶ ⨁ Tor₁(Hᵢ, Hⱼ) ⟶ 0` with the
kernels of `Hᵢ(K) ⊗ Bⱼ(L) ⟶ Hᵢ(K) ⊗ Zⱼ(L)`.

These are the specializations to `X ⊗ -` of the computation of left derived functors in
`TauCeti.CategoryTheory.Abelian.LeftDerived`.

If `e • 𝟙 X = 0` for a natural number `e`, then `e` kills every `Torₙ(X, Y)`
(`CategoryTheory.nsmul_id_Tor_eq_zero`): the objects killed by `e`
(`CategoryTheory.ObjectProperty.isKilledBy`) are closed under subobjects and quotients and contain
every `X ⊗ P`. In particular every `Torₙ(X, Y)` vanishes when `X` does
(`CategoryTheory.isZero_Tor_of_isZero_left`).

Through a projective resolution `P` of `Y`, the map `Torₙ(f, Y)` is the map induced on the
homology of `X ⊗ P` by `f ▷ P`
(`CategoryTheory.ProjectiveResolution.Tor_map_app_comp_isoLeftDerivedObj_hom`). So `Torₙ(-, Y)` is
the homology of `P` with coefficients (`HomologicalComplex.homologyCoefficients`), as a functor
(`CategoryTheory.ProjectiveResolution.torFlipIsoHomologyCoefficients`).

`Torₙ(X, -)` is additive, and `R`-linear when the tensor product is `R`-linear, as a left derived
functor of `X ⊗ -`.

When colimits of shape `J` are exact and preserved by tensoring on the right, `Torₙ(-, Y)`
preserves colimits of shape `J` (`CategoryTheory.preservesColimitsOfShape_Tor_flip_obj`), and in
particular vanishes on a colimit when it vanishes on the terms of the diagram
(`CategoryTheory.isZero_Tor_of_isColimit`).

For Mathlib's `CategoryTheory.Tor' C n`, which derives the first variable instead,
`((Tor' C n).obj X).obj Y` is `Lₙ(- ⊗ Y)(X)`. The file records two facts about it in the
underived variable `Y`: it is an additive functor of `Y`, and `Tor'ₙ₊₁(X, 𝟙_ C)` vanishes
(`CategoryTheory.isZero_Tor'_succ_tensorUnit`), since `- ⊗ 𝟙_ C` is isomorphic to the identity
functor and hence exact.

## References

* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge Studies in Advanced
  Mathematics 38, Cambridge University Press (1994), Sections 2.4 and 3.1, and Theorem 3.6.3 for
  the Künneth formula.
-/

public section

noncomputable section

namespace CategoryTheory

open Limits MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Abelian C] [MonoidalPreadditive C]
  [HasProjectiveResolutions C] {S S' : ShortComplex C}

namespace ShortComplex.ShortExact

variable (hS : S.ShortExact) [Projective S.X₁] [Projective S.X₂]

/-- For a projective presentation `0 ⟶ P₁ ⟶ P₀ ⟶ M ⟶ 0`, `Tor₁(X, M)` is the kernel of
`X ◁ S.f : X ⊗ P₁ ⟶ X ⊗ P₀`. -/
def torOneIsoKernel (X : C) : ((Tor C 1).obj X).obj S.X₃ ≅ kernel (X ◁ S.f) :=
  hS.leftDerivedOneIsoKernel ((tensoringLeft C).obj X)

/-- The identification of `Tor₁(X, M)` with the kernel of `X ◁ S.f` sends the homology class of a
cycle of `X ⊗ -` applied to the resolution to that cycle. -/
@[reassoc (attr := simp)]
lemma homologyπ_comp_isoLeftDerivedObj_inv_comp_torOneIsoKernel_hom_comp_ι (X : C) :
    ((((tensoringLeft C).obj X).mapHomologicalComplex _).obj S.resolutionComplex).homologyπ 1 ≫
      (hS.projectiveResolution.isoLeftDerivedObj ((tensoringLeft C).obj X) 1).inv ≫
        (hS.torOneIsoKernel X).hom ≫ kernel.ι (X ◁ S.f) =
      ((((tensoringLeft C).obj X).mapHomologicalComplex _).obj S.resolutionComplex).iCycles 1 :=
  hS.homologyπ_comp_isoLeftDerivedObj_inv_comp_leftDerivedOneIsoKernel_hom_comp_ι _

/-- For a projective presentation `0 ⟶ P₁ ⟶ P₀ ⟶ M ⟶ 0`, `Tor'₁(M, X)`, which derives the first
variable, is the kernel of `S.f ▷ X : P₁ ⊗ X ⟶ P₀ ⊗ X`. -/
def tor'OneIsoKernel (X : C) : ((Tor' C 1).obj S.X₃).obj X ≅ kernel (S.f ▷ X) :=
  hS.leftDerivedOneIsoKernel ((tensoringRight C).obj X)

/-- The identification of `Tor'₁(M, X)` with the kernel of `S.f ▷ X` sends the homology class of a
cycle of `- ⊗ X` applied to the resolution to that cycle. -/
@[reassoc (attr := simp)]
lemma homologyπ_comp_isoLeftDerivedObj_inv_comp_tor'OneIsoKernel_hom_comp_ι (X : C) :
    ((((tensoringRight C).obj X).mapHomologicalComplex _).obj S.resolutionComplex).homologyπ 1 ≫
      (hS.projectiveResolution.isoLeftDerivedObj ((tensoringRight C).obj X) 1).inv ≫
        (hS.tor'OneIsoKernel X).hom ≫ kernel.ι (S.f ▷ X) =
      ((((tensoringRight C).obj X).mapHomologicalComplex _).obj S.resolutionComplex).iCycles 1 :=
  hS.homologyπ_comp_isoLeftDerivedObj_inv_comp_leftDerivedOneIsoKernel_hom_comp_ι _

include hS in
/-- `Torₙ(X, M)` vanishes for `n ≥ 2` when `M` has a projective presentation of length one. -/
lemma isZero_Tor_add_two (X : C) (n : ℕ) : IsZero (((Tor C (n + 2)).obj X).obj S.X₃) :=
  hS.isZero_leftDerived_add_two _ n

/-- The identification of `Tor₁(X, M)` with the kernel of `X ◁ S.f` is natural in `X`. -/
@[reassoc]
lemma Tor_map_app_comp_torOneIsoKernel_hom {X Y : C} (f : X ⟶ Y) :
    ((Tor C 1).map f).app S.X₃ ≫ (hS.torOneIsoKernel Y).hom =
      (hS.torOneIsoKernel X).hom ≫
        kernel.map (X ◁ S.f) (Y ◁ S.f) (f ▷ S.X₁) (f ▷ S.X₂) (whisker_exchange f S.f) :=
  hS.leftDerived_app_comp_leftDerivedOneIsoKernel_hom _ ((tensoringLeft C).map f)

/-- The identification of `Tor'₁(M, X)` with the kernel of `S.f ▷ X` is natural in `X`. -/
@[reassoc]
lemma Tor'_obj_map_comp_tor'OneIsoKernel_hom {X Y : C} (f : X ⟶ Y) :
    ((Tor' C 1).obj S.X₃).map f ≫ (hS.tor'OneIsoKernel Y).hom =
      (hS.tor'OneIsoKernel X).hom ≫
        kernel.map (S.f ▷ X) (S.f ▷ Y) (S.X₁ ◁ f) (S.X₂ ◁ f) (whisker_exchange S.f f).symm :=
  hS.leftDerived_app_comp_leftDerivedOneIsoKernel_hom _ ((tensoringRight C).map f)

variable {hS} (hS' : S'.ShortExact) [Projective S'.X₁] [Projective S'.X₂]

/-- The identification of `Tor₁(X, M)` with the kernel of `X ◁ S.f` is natural in maps of
projective presentations. -/
@[reassoc]
lemma Tor_obj_map_comp_torOneIsoKernel_hom (X : C) (φ : S ⟶ S') :
    ((Tor C 1).obj X).map φ.τ₃ ≫ (hS'.torOneIsoKernel X).hom =
      (hS.torOneIsoKernel X).hom ≫
        kernel.map (X ◁ S.f) (X ◁ S'.f) (X ◁ φ.τ₁) (X ◁ φ.τ₂)
          (by simp only [← whiskerLeft_comp, φ.comm₁₂]) :=
  leftDerived_map_comp_leftDerivedOneIsoKernel_hom _ hS' φ

/-- The identification of `Tor'₁(M, X)` with the kernel of `S.f ▷ X` is natural in maps of
projective presentations. -/
@[reassoc]
lemma Tor'_map_app_comp_tor'OneIsoKernel_hom (X : C) (φ : S ⟶ S') :
    ((Tor' C 1).map φ.τ₃).app X ≫ (hS'.tor'OneIsoKernel X).hom =
      (hS.tor'OneIsoKernel X).hom ≫
        kernel.map (S.f ▷ X) (S'.f ▷ X) (φ.τ₁ ▷ X) (φ.τ₂ ▷ X)
          (by simp only [← comp_whiskerRight, φ.comm₁₂]) :=
  leftDerived_map_comp_leftDerivedOneIsoKernel_hom _ hS' φ

end ShortComplex.ShortExact

/-- **`Tor` against an object of projective dimension at most one** vanishes in degrees `≥ 2`. -/
lemma isZero_Tor_add_two_of_hasProjectiveDimensionLE_one (X Y : C) [EnoughProjectives C]
    [HasProjectiveDimensionLE Y 1] (n : ℕ) : IsZero (((Tor C (n + 2)).obj X).obj Y) :=
  (Projective.kernelShortComplex_shortExact Y).isZero_Tor_add_two X n

/-- If a natural number `e` kills `X`, in the sense that `e • 𝟙 X = 0`, then it kills every
`Torₙ(X, Y)`. -/
lemma nsmul_id_Tor_eq_zero {X : C} {e : ℕ} (hX : e • 𝟙 X = 0) (Y : C) (n : ℕ) :
    e • 𝟙 (((Tor C n).obj X).obj Y) = 0 :=
  (ObjectProperty.prop_isKilledBy_iff e _).1 <|
    (ObjectProperty.isKilledBy C e).prop_leftDerived_obj ((tensoringLeft C).obj X)
      (fun Z _ ↦ (ObjectProperty.prop_isKilledBy_iff e _).2 (nsmul_id_tensor_eq_zero_of_left hX Z))
      Y n

/-- `Torₙ(X, Y)` vanishes when `X` does. -/
lemma isZero_Tor_of_isZero_left {X : C} (hX : IsZero X) (Y : C) (n : ℕ) :
    IsZero (((Tor C n).obj X).obj Y) :=
  (IsZero.iff_id_eq_zero _).2 <| by
    simpa using nsmul_id_Tor_eq_zero (e := 1) (by simpa using hX.eq_of_src (𝟙 X) 0) Y n

/-- `Tor` is additive in its second variable, the one that is derived. -/
instance (X : C) (n : ℕ) : ((Tor C n).obj X).Additive :=
  inferInstanceAs (((tensoringLeft C).obj X).leftDerived n).Additive

/-- `Tor` is `R`-linear in its second variable, the one that is derived, when the tensor product is
`R`-linear (for instance in `ModuleCat R` over a commutative ring `R`): `Torₙ(X, -)` is a left
derived functor of the `R`-linear functor `X ⊗ -`. -/
instance (R : Type*) [Semiring R] [Linear R C] [MonoidalLinear R C] (X : C) (n : ℕ) :
    ((Tor C n).obj X).Linear R :=
  inferInstanceAs ((((tensoringLeft C).obj X).leftDerived n).Linear R)

/-- `Tor'` is additive in its second variable, the one that is not derived. -/
instance (X : C) (n : ℕ) : ((Tor' C n).obj X).Additive where
  map_add := by
    simp only [Tor'_obj_map, Functor.map_add, NatTrans.leftDerived_add, NatTrans.app_add]
    -- The two sums are formed in the hom-groups of `((Tor' C n).obj X).obj Y` and of
    -- `(((tensoringRight C).obj Y).leftDerived n).obj X`, which agree by definition
    -- (`CategoryTheory.Tor'_obj_obj`).
    exact fun {_ _ _ _} ↦ rfl

/-- The higher `Tor'` groups with the tensor unit as second variable vanish: `- ⊗ 𝟙_ C` is
isomorphic to the identity functor, so it is exact. -/
lemma isZero_Tor'_succ_tensorUnit (X : C) (n : ℕ) :
    IsZero (((Tor' C (n + 1)).obj X).obj (𝟙_ C)) := by
  have : ((tensoringRight C).obj (𝟙_ C)).PreservesHomology :=
    Functor.preservesHomology_of_map_exact _ fun S hS ↦
      ShortComplex.exact_of_iso (S.mapNatIso (rightUnitorNatIso C)).symm hS
  exact Functor.isZero_leftDerived_succ _ X n

/-- **`Tor` computed by a projective resolution, naturally in the first variable.** For a
projective resolution `P` of `Y` and a morphism `f : X₁ ⟶ X₂`, through the identifications
`ProjectiveResolution.isoLeftDerivedObj` of `Torₙ(Xᵢ, Y)` with the homology of `Xᵢ ⊗ P`, the map
`Torₙ(f, Y)` is the map induced on homology by `f ▷ P`. -/
@[reassoc]
lemma ProjectiveResolution.Tor_map_app_comp_isoLeftDerivedObj_hom {X₁ X₂ Y : C} (f : X₁ ⟶ X₂)
    (P : ProjectiveResolution Y) (n : ℕ) :
    ((Tor C n).map f).app Y ≫ (P.isoLeftDerivedObj ((tensoringLeft C).obj X₂) n).hom =
      (P.isoLeftDerivedObj ((tensoringLeft C).obj X₁) n).hom ≫
        HomologicalComplex.homologyMap
          ((NatTrans.mapHomologicalComplex ((tensoringLeft C).map f) _).app P.complex) n :=
  -- `(Tor C n).map f` is by definition `NatTrans.leftDerived ((tensoringLeft C).map f) n`.
  P.leftDerived_app_comp_isoLeftDerivedObj_hom ((tensoringLeft C).map f) n

/-- **`Tor` is homology with coefficients.** For a projective resolution `P` of `Y`, the functor
`Torₙ(-, Y)` is `X ↦ Hₙ(X ⊗ P)`. -/
noncomputable def ProjectiveResolution.torFlipIsoHomologyCoefficients {Y : C}
    (P : ProjectiveResolution Y) (n : ℕ) :
    (Tor C n).flip.obj Y ≅ P.complex.homologyCoefficients n :=
  NatIso.ofComponents (fun X ↦ P.isoLeftDerivedObj ((tensoringLeft C).obj X) n) fun f ↦
    -- `((Tor C n).flip.obj Y).map f` is `((Tor C n).map f).app Y`, and the image of `f` under
    -- `P.complex.homologyCoefficients n` is the map induced on homology by `f ▷ P`, both by
    -- definition
    P.Tor_map_app_comp_isoLeftDerivedObj_hom f n

/-- At `X`, `torFlipIsoHomologyCoefficients` is the computation of `Torₙ(X, Y) = Lₙ(X ⊗ -)(Y)` by
the resolution `P`. -/
@[simp]
lemma ProjectiveResolution.torFlipIsoHomologyCoefficients_hom_app {Y : C}
    (P : ProjectiveResolution Y) (n : ℕ) (X : C) :
    (P.torFlipIsoHomologyCoefficients n).hom.app X =
      (P.isoLeftDerivedObj ((tensoringLeft C).obj X) n).hom :=
  (rfl)

/-- At `X`, the inverse of `torFlipIsoHomologyCoefficients` is the inverse of the computation of
`Torₙ(X, Y) = Lₙ(X ⊗ -)(Y)` by the resolution `P`. -/
@[simp]
lemma ProjectiveResolution.torFlipIsoHomologyCoefficients_inv_app {Y : C}
    (P : ProjectiveResolution Y) (n : ℕ) (X : C) :
    (P.torFlipIsoHomologyCoefficients n).inv.app X =
      (P.isoLeftDerivedObj ((tensoringLeft C).obj X) n).inv :=
  (rfl)

/-- `Torₙ(X, Y)` vanishes exactly when the homology in degree `n` of a projective resolution of `Y`
with coefficients in `X` does. -/
lemma ProjectiveResolution.isZero_Tor_iff {Y : C} (P : ProjectiveResolution Y) (X : C) (n : ℕ) :
    IsZero (((Tor C n).obj X).obj Y) ↔ IsZero ((P.complex.homologyCoefficients n).obj X) :=
  -- `((Tor C n).flip.obj Y).obj X` is `((Tor C n).obj X).obj Y` by definition
  ((P.torFlipIsoHomologyCoefficients n).app X).isZero_iff

/-- When colimits of shape `J` are exact and preserved by tensoring on the right, `Torₙ(-, Y)`
preserves colimits of shape `J`: it is the homology of `X ⊗ P` for a projective resolution `P` of
`Y`, and both `X ↦ X ⊗ P` and homology preserve colimits of shape `J`. -/
instance preservesColimitsOfShape_Tor_flip_obj {J : Type*} [Category* J] [HasColimitsOfShape J C]
    [HasExactColimitsOfShape J C] [∀ Z : C, PreservesColimitsOfShape J (tensorRight Z)] (Y : C)
    (n : ℕ) : PreservesColimitsOfShape J ((Tor C n).flip.obj Y) := by
  let P := projectiveResolution Y
  have : PreservesColimitsOfShape J P.complex.tensorCoefficients :=
    HomologicalComplex.preservesColimitsOfShape_of_eval _ fun k ↦
      -- evaluating the functor `X ↦ X ⊗ P` in degree `k` gives `tensorRight (P.complex.X k)`, by
      -- definition
      inferInstanceAs (PreservesColimitsOfShape J (tensorRight (P.complex.X k)))
  exact preservesColimitsOfShape_of_natIso (P.torFlipIsoHomologyCoefficients n).symm

/-- If colimits of shape `J` are exact and preserved by tensoring on the right, and `Torₙ(-, Y)`
vanishes on every term of a diagram `F : J ⥤ C`, then it vanishes on the colimit of `F`. -/
lemma isZero_Tor_of_isColimit {J : Type*} [Category* J] [HasColimitsOfShape J C]
    [HasExactColimitsOfShape J C] [∀ Z : C, PreservesColimitsOfShape J (tensorRight Z)]
    {F : J ⥤ C} {c : Cocone F} (hc : IsColimit c) (Y : C) {n : ℕ}
    (h : ∀ j, IsZero (((Tor C n).obj (F.obj j)).obj Y)) :
    IsZero (((Tor C n).obj c.pt).obj Y) :=
  (IsZero.iff_id_eq_zero _).2 <|
    (isColimitOfPreserves ((Tor C n).flip.obj Y) hc).hom_ext fun j ↦ by
      simpa using (h j).eq_of_src _ _

end CategoryTheory
