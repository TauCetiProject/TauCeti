/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Differentials.Relative.Basic
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Spec
public import TauCeti.AlgebraicGeometry.VectorBundle.OpenCover
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import TauCeti.AlgebraicGeometry.Modules.Sheaf
import TauCeti.AlgebraicGeometry.Scheme.SpecOver

/-!
# Relative differentials over affine targets

The sheaf of differentials relative to a morphism to `Spec R` is canonically isomorphic
to the sheaf of differentials over the constant base ring `R`. This comparison permits
the existing affine calculations to be applied to restrictions of arbitrary scheme morphisms.
On compatible affine charts the sheaf is associated to the module of Kähler differentials
of the corresponding ring map. For a smooth morphism the sheaf is finite locally free.
-/

public section

open AlgebraicGeometry CategoryTheory Opposite PresheafOfModulesOfCommRing

namespace AlgebraicGeometry.Scheme

universe u

noncomputable section

variable (R : Type u) [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]

local notation "π" => X ↘ Spec (CommRingCat.of R)

private lemma derivation_d_app_spec {M : X.Modules} (D : M.Derivation R)
    (V : (Spec (.of R)).Opens) (a : Γ(Spec (.of R), V)) : D.d ((π).app V a) = 0 := by
  let N := (Modules.pushforward π).obj M
  let E : N.Derivation R := (π).pushforwardDerivationOfPresheaf
    ((Spec (.of R)).baseRingToStructurePresheaf R) D fun U r ↦ by
      rw [Modules.app_baseRingToStructurePresheaf]
      exact D.d_app r
  let Z : N.Derivation R := {
    d := 0
    d_mul := by simp
    d_map {U V} i a := by
      -- Evaluate the zero additive homomorphism before applying restriction of sections.
      change (0 : N.val.obj V) = N.val.map i 0
      exact (map_zero _).symm
    d_app := by simp }
  have h : E = Z := by
    apply TauCeti.AlgebraicGeometry.Scheme.Modules.Derivation.Spec_ext
    intro r
    dsimp only [E, Z]
    rw [Hom.pushforwardDerivationOfPresheaf_d]
    have he := D.d_app (X := op (⊤ : X.Opens)) r
    rw [Scheme.baseRingToStructurePresheaf_app_top] at he
    -- Interpret the bundled constant-presheaf morphism as the global base-ring homomorphism.
    change D.d (Modules.baseRingToGlobalSections R X r) = 0 at he
    rw [Modules.baseRingToGlobalSections_apply] at he
    exact he
  have he := Derivation.congr_d h a
  -- The zero derivation evaluates to the zero section of the pushforward module.
  change E.d (X := op V) a = 0 at he
  exact (Hom.pushforwardDerivationOfPresheaf_d (π) _ D _ V a).symm.trans he

/-- The derivations relative to a morphism to `Spec R` are the `R`-derivations. -/
def relativeDerivationEquiv (M : X.Modules) :
    Derivation' (R := X.presheaf) M.val (π).inverseImageStructurePresheafHom ≃ M.Derivation R where
  toFun D := {
    d := D.d
    d_mul := D.d_mul
    d_map := D.d_map
    d_app {U} r := by
      -- Remove the identity functor from the constant-presheaf derivation condition.
      change D.d ((X.baseRingToStructurePresheaf R).app U r) = 0
      rw [← op_unop U, Scheme.baseRingToStructurePresheaf_app_eq_appLE,
        ConcreteCategory.comp_apply]
      -- The map on sections of an arbitrary open is restriction of the pullback from the top.
      change D.d (X.presheaf.map (homOfLE (show U.unop ≤ (π) ⁻¹ᵁ ⊤ from le_top)).op
        ((π).app ⊤ ((Scheme.ΓSpecIso (.of R)).inv r))) = 0
      rw [D.d_map]
      -- The top inverse image identifies definitionally with the top source open.
      erw [D.d_hom_app]
      exact map_zero _ }
  invFun D := (π).derivationMk D.d D.d_mul D.d_map (derivation_d_app_spec R D)
  left_inv D := by ext; exact Hom.derivationMk_d _ _ _ _ _ _
  right_inv D := by ext; exact Hom.derivationMk_d _ _ _ _ _ _

/-- The affine-base comparison preserves derivatives on sections. -/
@[simp]
lemma relativeDerivationEquiv_apply_d {M : X.Modules}
    (D : Derivation' (R := X.presheaf) M.val (π).inverseImageStructurePresheafHom)
    {U : X.Opensᵒᵖ} (a : X.presheaf.obj U) :
    (relativeDerivationEquiv R M D).d a = D.d a := by
  unfold relativeDerivationEquiv
  rfl

/-- The inverse comparison preserves derivatives on sections. -/
@[simp]
lemma relativeDerivationEquiv_symm_apply_d {M : X.Modules} (D : M.Derivation R)
    {U : X.Opensᵒᵖ} (a : X.presheaf.obj U) :
    ((relativeDerivationEquiv R M).symm D).d a = D.d a := by
  unfold relativeDerivationEquiv
  exact Hom.derivationMk_d _ D.d D.d_mul D.d_map (derivation_d_app_spec R D) a

/-- The relative differentials of the structure morphism to `Spec R` agree with the
sheaf of differentials over the base ring `R`. -/
def relativeDifferentialsOverSpecIso : (π).relativeDifferentials ≅ X.relativeDifferentials R :=
  X.relativeDifferentialsOfPresheafIso
    ((relativeDerivationEquiv R _).symm (X.universalDerivation R))
    (relativeDerivationEquiv R _ (π).relativeDifferentialsDerivation)
    (fun _ a ↦ relativeDerivationEquiv_symm_apply_d R _ a)
    (fun _ a ↦ relativeDerivationEquiv_apply_d R _ a)

/-- The affine-base comparison sends the differential of each section to the corresponding
differential over the base ring. -/
lemma relativeDifferentialsOverSpecIso_hom_app_d {U : X.Opensᵒᵖ} (a : X.presheaf.obj U) :
    (relativeDifferentialsOverSpecIso R).hom.val.app U
      ((π).relativeDifferentialsDerivation.d a) = (X.universalDerivation R).d a := by
  unfold relativeDifferentialsOverSpecIso
  exact X.relativeDifferentialsOfPresheafIso_hom_app_d _ _ _ _ a

/-- The inverse affine-base comparison sends each universal differential back to the
corresponding differential relative to the structure morphism. -/
lemma relativeDifferentialsOverSpecIso_inv_app_d {U : X.Opensᵒᵖ} (a : X.presheaf.obj U) :
    (relativeDifferentialsOverSpecIso R).inv.val.app U
      ((X.universalDerivation R).d a) = (π).relativeDifferentialsDerivation.d a := by
  unfold relativeDifferentialsOverSpecIso
  exact X.relativeDifferentialsOfPresheafIso_inv_app_d _ _ _ _ a

end

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry

universe u

noncomputable section

/-- For an affine base chart, the differential sheaf is the sheaf associated to the
module of relative Kähler differentials of the ring map. -/
def relativeDifferentialsSpecMapIso {A B : CommRingCat.{u}} (φ : A ⟶ B) :
    (Spec.map φ).relativeDifferentials ≅ tilde (CommRingCat.KaehlerDifferential φ) := by
  letI : Algebra A B := φ.hom.toAlgebra
  letI : (Spec B).Over (Spec A) := ⟨Spec.map φ⟩
  exact Scheme.relativeDifferentialsOverSpecIso A ≪≫
    TauCeti.AlgebraicGeometry.relativeDifferentialsSpecIso A B

/-- On an affine chart, the differential of a restricted global function maps to the
section associated to its Kähler differential. -/
lemma relativeDifferentialsSpecMapIso_hom_app_d {A B : CommRingCat.{u}} (φ : A ⟶ B)
    (U : (Spec B).Opens) (a : B) :
    letI : Algebra A B := φ.hom.toAlgebra
    (relativeDifferentialsSpecMapIso φ).hom.val.app (op U)
      ((Spec.map φ).relativeDifferentialsDerivation.d
        (((Spec B).presheaf.map (homOfLE le_top).op).hom ((Scheme.ΓSpecIso B).inv.hom a))) =
      tilde.toOpen (ModuleCat.of B Ω[B⁄A]) U (KaehlerDifferential.D A B a) := by
  let : Algebra A B := φ.hom.toAlgebra
  let : (Spec B).Over (Spec A) := ⟨Spec.map φ⟩
  unfold relativeDifferentialsSpecMapIso
  -- The composite isomorphism acts by composition of the two underlying sheaf maps.
  change ((Scheme.relativeDifferentialsOverSpecIso A).hom ≫
    (TauCeti.AlgebraicGeometry.relativeDifferentialsSpecIso A B).hom).val.app (op U) _ = _
  refine (Scheme.Modules.Hom.comp_val_app_apply _ _ U _).trans ?_
  refine (congrArg _ (Scheme.relativeDifferentialsOverSpecIso_hom_app_d A _)).trans ?_
  exact TauCeti.AlgebraicGeometry.relativeDifferentialsSpecIso_hom_app_d A B U a

/-- The inverse affine chart comparison sends the section associated to a Kähler
differential to the differential of the corresponding restricted global function. -/
lemma relativeDifferentialsSpecMapIso_inv_app_toOpen {A B : CommRingCat.{u}} (φ : A ⟶ B)
    (U : (Spec B).Opens) (a : B) :
    letI : Algebra A B := φ.hom.toAlgebra
    (relativeDifferentialsSpecMapIso φ).inv.val.app (op U)
      (tilde.toOpen (ModuleCat.of B Ω[B⁄A]) U (KaehlerDifferential.D A B a)) =
      (Spec.map φ).relativeDifferentialsDerivation.d
        (((Spec B).presheaf.map (homOfLE le_top).op).hom ((Scheme.ΓSpecIso B).inv.hom a)) := by
  let : Algebra A B := φ.hom.toAlgebra
  rw [← relativeDifferentialsSpecMapIso_hom_app_d φ U a]
  exact congr($((relativeDifferentialsSpecMapIso φ).hom_inv_id).val.app (op U) _)

namespace Scheme.Hom

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- Relative differentials on compatible affine charts are the sheaf associated to the
Kähler differentials of the induced ring map. -/
def relativeDifferentialsRestrictFromSpecIso {U : S.Opens} (hU : IsAffineOpen U)
    {V : X.Opens} (hV : IsAffineOpen V) (e : V ≤ f ⁻¹ᵁ U) :
    f.relativeDifferentials.restrict hV.fromSpec ≅
      tilde (CommRingCat.KaehlerDifferential (f.appLE U V e)) :=
  f.relativeDifferentialsRestrictIso hV.fromSpec ≪≫
    eqToIso (congrArg (fun g : Spec Γ(X, V) ⟶ S => g.relativeDifferentials)
      (hU.SpecMap_appLE_fromSpec f hV e).symm) ≪≫
    relativeDifferentialsCompIso _ _ ≪≫ relativeDifferentialsSpecMapIso _

/-- On compatible affine charts, the comparison sends the differential of a function on
the image open to the section associated to the Kähler differential of the corresponding
restricted global function of the chart. -/
lemma relativeDifferentialsRestrictFromSpecIso_hom_app_d {U : S.Opens} (hU : IsAffineOpen U)
    {V : X.Opens} (hV : IsAffineOpen V) (e : V ≤ f ⁻¹ᵁ U)
    (W : (Spec Γ(X, V)).Opens) (a : Γ(X, V)) :
    letI : Algebra Γ(S, U) Γ(X, V) := (f.appLE U V e).hom.toAlgebra
    (f.relativeDifferentialsRestrictFromSpecIso hU hV e).hom.val.app (op W)
      (f.relativeDifferentialsDerivation.d ((hV.fromSpec.appIso W).inv
        (((Spec Γ(X, V)).presheaf.map (homOfLE le_top).op).hom
          ((Scheme.ΓSpecIso Γ(X, V)).inv.hom a)))) =
      tilde.toOpen (ModuleCat.of Γ(X, V) Ω[Γ(X, V)⁄Γ(S, U)]) W
        (KaehlerDifferential.D Γ(S, U) Γ(X, V) a) := by
  let : Algebra Γ(S, U) Γ(X, V) := (f.appLE U V e).hom.toAlgebra
  let b : Γ(Spec Γ(X, V), W) := (((Spec Γ(X, V)).presheaf.map (homOfLE le_top).op).hom
    ((Scheme.ΓSpecIso Γ(X, V)).inv.hom a))
  unfold relativeDifferentialsRestrictFromSpecIso
  rw [Iso.trans_hom, Iso.trans_hom, Iso.trans_hom]
  refine (Scheme.Modules.Hom.comp_val_app_apply _ _ W _).trans ?_
  refine (congrArg _ (f.relativeDifferentialsRestrictIso_hom_app_d hV.fromSpec W
    ((hV.fromSpec.appIso W).inv b))).trans ?_
  rw [Iso.inv_hom_id_apply]
  refine (Scheme.Modules.Hom.comp_val_app_apply _ _ W _).trans ?_
  refine (congrArg _ (relativeDifferentials_congr_hom_app_d _
    (hU.SpecMap_appLE_fromSpec f hV e).symm b)).trans ?_
  refine (Scheme.Modules.Hom.comp_val_app_apply _ _ W _).trans ?_
  refine (congrArg _ (relativeDifferentialsCompIso_hom_app_d _ _ b)).trans ?_
  exact relativeDifferentialsSpecMapIso_hom_app_d (f.appLE U V e) W a

/-- The inverse chart comparison sends a Kähler differential section to the differential
of the function corresponding to its restricted global function. -/
lemma relativeDifferentialsRestrictFromSpecIso_inv_app_toOpen
    {U : S.Opens} (hU : IsAffineOpen U) {V : X.Opens} (hV : IsAffineOpen V)
    (e : V ≤ f ⁻¹ᵁ U) (W : (Spec Γ(X, V)).Opens) (a : Γ(X, V)) :
    letI : Algebra Γ(S, U) Γ(X, V) := (f.appLE U V e).hom.toAlgebra
    (f.relativeDifferentialsRestrictFromSpecIso hU hV e).inv.val.app (op W)
      (tilde.toOpen (ModuleCat.of Γ(X, V) Ω[Γ(X, V)⁄Γ(S, U)]) W
        (KaehlerDifferential.D Γ(S, U) Γ(X, V) a)) =
      f.relativeDifferentialsDerivation.d ((hV.fromSpec.appIso W).inv
        (((Spec Γ(X, V)).presheaf.map (homOfLE le_top).op).hom
          ((Scheme.ΓSpecIso Γ(X, V)).inv.hom a))) := by
  let : Algebra Γ(S, U) Γ(X, V) := (f.appLE U V e).hom.toAlgebra
  rw [← f.relativeDifferentialsRestrictFromSpecIso_hom_app_d hU hV e W a]
  exact congr($((f.relativeDifferentialsRestrictFromSpecIso hU hV e).hom_inv_id).val.app (op W) _)

/-- Relative differentials of a smooth morphism of schemes are finite locally free. -/
theorem isFiniteLocallyFree_relativeDifferentials [Smooth f] :
    Scheme.Modules.isFiniteLocallyFree X f.relativeDifferentials := by
  choose U hU V hV hx e hsm using Smooth.exists_isStandardSmooth f
  let 𝒰 : X.OpenCover := Scheme.Cover.mkOfCovers X (fun x ↦ Spec Γ(X, V x))
    (fun x ↦ (hV x).fromSpec)
    (fun x ↦ by
      have he := hx x
      rw [← (hV x).opensRange_fromSpec] at he
      obtain ⟨p, hp⟩ := he
      exact ⟨x, p, hp⟩)
    (fun x ↦ IsAffineOpen.isOpenImmersion_fromSpec (hV x))
  refine (Scheme.Modules.isFiniteLocallyFree_iff_forall_pullback 𝒰
    f.relativeDifferentials).mpr fun (x : X) ↦ ?_
  let φ := f.appLE (U x) (V x) (e x)
  let : Algebra Γ(S, U x) Γ(X, V x) := φ.hom.toAlgebra
  have : Algebra.IsStandardSmooth Γ(S, U x) Γ(X, V x) := hsm x
  let T := ((Scheme.Modules.restrictFunctorIsoPullback (hV x).fromSpec).app
    f.relativeDifferentials).symm ≪≫ f.relativeDifferentialsRestrictFromSpecIso (hU x) (hV x) (e x)
  exact (Scheme.Modules.isFiniteLocallyFree (Spec Γ(X, V x))).prop_of_iso T.symm
    (TauCeti.AlgebraicGeometry.isFiniteLocallyFree_tilde (R := Γ(X, V x))
      (ModuleCat.of Γ(X, V x) Ω[Γ(X, V x)⁄Γ(S, U x)]))

end Scheme.Hom

end

end AlgebraicGeometry
