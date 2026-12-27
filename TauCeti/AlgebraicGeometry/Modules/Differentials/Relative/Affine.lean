/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Differentials.Relative.Basic
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Spec
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.Modules.Restriction.Basic
import TauCeti.AlgebraicGeometry.Modules.Sheaf
import TauCeti.AlgebraicGeometry.Scheme.SpecOver

/-!
# Relative differentials over affine targets

The sheaf of differentials relative to a morphism to `Spec R` is canonically isomorphic
to the sheaf of differentials over the constant base ring `R`. This comparison permits
the existing affine calculations to be applied to restrictions of arbitrary scheme morphisms.
On compatible affine charts the sheaf is associated to the module of Kähler differentials
of the corresponding ring map. In particular, the sheaf vanishes for a formally unramified
morphism. For a morphism `f : X ⟶ S` and an affine open `V` of `S`, the restriction of `Ω_{X/S}`
to `f⁻¹(V)` is the sheaf of differentials of `f⁻¹(V) ⟶ Spec Γ(S, V)`
(`AlgebraicGeometry.IsAffineOpen.relativeDifferentialsRestrictPreimageIso`).
-/

public section

open AlgebraicGeometry CategoryTheory Opposite PresheafOfModulesOfCommRing

namespace AlgebraicGeometry.Scheme

universe u

noncomputable section

variable (X : Scheme.{u}) (R : Type u) [CommRing R] [X.Over (Spec (.of R))]

local notation "π" => X ↘ Spec (CommRingCat.of R)

/-- An `R`-derivation vanishes on functions pulled back from `Spec R`. -/
@[simp↓]
lemma derivation_d_app_Spec_eq_zero {M : X.Modules} (D : M.Derivation R)
    (V : (Spec (.of R)).Opens) (a : Γ(Spec (.of R), V)) : D.d ((π).app V a) = 0 := by
  let N := (Modules.pushforward π).obj M
  let E := TauCeti.AlgebraicGeometry.pushforwardDerivation R π D
  let Z := E.postcomp (0 : N.val ⟶ N.val)
  have hz (W : (Spec (.of R)).Opens) (b : Γ(Spec (.of R), W)) :
      Z.d (X := op W) b = 0 := by
    dsimp only [Z]
    rw [Derivation.postcomp_d_apply]
    simp
  have h : E = Z := by
    apply TauCeti.AlgebraicGeometry.Scheme.Modules.Derivation.Spec_ext
    intro r
    have he := E.d_app (X := op ⊤) r
    rw [TauCeti.AlgebraicGeometry.Scheme.baseRingToStructurePresheaf_Spec_app_apply,
      Algebra.algebraMap_self_apply] at he
    exact he.trans (hz ⊤ _).symm
  exact (TauCeti.AlgebraicGeometry.pushforwardDerivation_d R π D V a).symm.trans
    ((Derivation.congr_d h a).trans (hz V a))

/-- The derivations relative to a morphism to `Spec R` are the `R`-derivations. -/
def derivationOverSpecEquiv (M : X.Modules) :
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
      exact D.d_hom_appLE _ _ _ _ }
  invFun D := (π).derivationMk D.d D.d_mul D.d_map (derivation_d_app_Spec_eq_zero X R D)
  left_inv D := by ext; exact Hom.derivationMk_d _ _ _ _ _ _
  right_inv D := by ext; exact Hom.derivationMk_d _ _ _ _ _ _

/-- The affine-base comparison preserves derivatives on sections. -/
@[simp]
lemma derivationOverSpecEquiv_apply_d {M : X.Modules}
    (D : Derivation' (R := X.presheaf) M.val (π).inverseImageStructurePresheafHom)
    {U : X.Opensᵒᵖ} (a : X.presheaf.obj U) :
    (derivationOverSpecEquiv X R M D).d a = D.d a := by
  unfold derivationOverSpecEquiv
  rfl

/-- The inverse comparison preserves derivatives on sections. -/
@[simp]
lemma derivationOverSpecEquiv_symm_apply_d {M : X.Modules} (D : M.Derivation R)
    {U : X.Opensᵒᵖ} (a : X.presheaf.obj U) :
    ((derivationOverSpecEquiv X R M).symm D).d a = D.d a := by
  unfold derivationOverSpecEquiv
  exact Hom.derivationMk_d _ D.d D.d_mul D.d_map (derivation_d_app_Spec_eq_zero X R D) a

/-- The relative differentials of the structure morphism to `Spec R` agree with the
sheaf of differentials over the base ring `R`. -/
def relativeDifferentialsOverSpecIso : (π).relativeDifferentials ≅ X.relativeDifferentials R :=
  Scheme.Modules.Hom.isoOfPreservesDifferentials
    (f := ((π).relativeDifferentialsHomEquiv _).symm
      ((derivationOverSpecEquiv X R _).symm (X.universalDerivation R)))
    (g := (X.relativeDifferentialsHomEquiv R _).symm
      (derivationOverSpecEquiv X R _ (π).universalDerivation))
    (π).relativeDifferentials_hom_ext (X.relativeDifferentials_hom_ext R)
    (fun _ a ↦ ((π).relativeDifferentialsHomEquiv_symm_app_d _ a).trans
      (derivationOverSpecEquiv_symm_apply_d X R _ a))
    (fun _ a ↦ (X.relativeDifferentialsHomEquiv_symm_app_d R _ a).trans
      (derivationOverSpecEquiv_apply_d X R _ a))

/-- The affine-base comparison sends the differential of each section to the corresponding
differential over the base ring. -/
@[simp↓]
lemma relativeDifferentialsOverSpecIso_hom_app_d {U : X.Opensᵒᵖ} (a : X.presheaf.obj U) :
    (relativeDifferentialsOverSpecIso X R).hom.val.app U
      ((π).universalDerivation.d a) = (X.universalDerivation R).d a := by
  unfold relativeDifferentialsOverSpecIso
  exact Scheme.Modules.Hom.isoOfPreservesDifferentials_hom_app_d
    (π).relativeDifferentials_hom_ext (X.relativeDifferentials_hom_ext R) _ _ a

/-- The inverse affine-base comparison sends each universal differential back to the
corresponding differential relative to the structure morphism. -/
@[simp↓]
lemma relativeDifferentialsOverSpecIso_inv_app_d {U : X.Opensᵒᵖ} (a : X.presheaf.obj U) :
    (relativeDifferentialsOverSpecIso X R).inv.val.app U
      ((X.universalDerivation R).d a) = (π).universalDerivation.d a := by
  unfold relativeDifferentialsOverSpecIso
  exact Scheme.Modules.Hom.isoOfPreservesDifferentials_inv_app_d
    (π).relativeDifferentials_hom_ext (X.relativeDifferentials_hom_ext R) _ _ a

end

end AlgebraicGeometry.Scheme

namespace CommRingCat.Hom

open TauCeti.AlgebraicGeometry

universe u

noncomputable section

/-- For an affine base chart, the differential sheaf is the sheaf associated to the
module of relative Kähler differentials of the ring map. -/
def relativeDifferentialsSpecMapIso {A B : CommRingCat.{u}} (φ : A ⟶ B) :
    (Spec.map φ).relativeDifferentials ≅ tilde (CommRingCat.KaehlerDifferential φ) :=
  letI : Algebra A B := φ.hom.toAlgebra
  letI : (Spec B).Over (Spec A) := ⟨Spec.map φ⟩
  (Spec B).relativeDifferentialsOverSpecIso A ≪≫
    TauCeti.AlgebraicGeometry.relativeDifferentialsSpecIso A B

/-- On an affine chart, the differential of a restricted global function maps to the
section associated to its Kähler differential. -/
@[simp↓]
lemma relativeDifferentialsSpecMapIso_hom_app_d {A B : CommRingCat.{u}} (φ : A ⟶ B)
    (U : (Spec B).Opens) (a : B) :
    (relativeDifferentialsSpecMapIso φ).hom.val.app (op U)
      ((Spec.map φ).universalDerivation.d
        (((Spec B).presheaf.map (homOfLE le_top).op).hom ((Scheme.ΓSpecIso B).inv.hom a))) =
      tilde.toOpen (CommRingCat.KaehlerDifferential φ) U
        (CommRingCat.KaehlerDifferential.d (f := φ) a) := by
  let : Algebra A B := φ.hom.toAlgebra
  let : (Spec B).Over (Spec A) := ⟨Spec.map φ⟩
  have h : (relativeDifferentialsSpecMapIso φ).hom =
      ((Spec B).relativeDifferentialsOverSpecIso A).hom ≫
        (TauCeti.AlgebraicGeometry.relativeDifferentialsSpecIso A B).hom := by
    unfold relativeDifferentialsSpecMapIso
    exact Iso.trans_hom _ _
  rw [h]
  exact Scheme.Modules.Hom.comp_val_app_apply_of_eq U
    ((Spec B).relativeDifferentialsOverSpecIso_hom_app_d A _)
    (TauCeti.AlgebraicGeometry.relativeDifferentialsSpecIso_hom_app_d A B U a)

/-- The inverse affine chart comparison sends the section associated to a Kähler
differential to the differential of the corresponding restricted global function. -/
@[simp↓]
lemma relativeDifferentialsSpecMapIso_inv_app_toOpen {A B : CommRingCat.{u}} (φ : A ⟶ B)
    (U : (Spec B).Opens) (a : B) :
    (relativeDifferentialsSpecMapIso φ).inv.val.app (op U)
      (tilde.toOpen (CommRingCat.KaehlerDifferential φ) U
        (CommRingCat.KaehlerDifferential.d (f := φ) a)) =
      (Spec.map φ).universalDerivation.d
        (((Spec B).presheaf.map (homOfLE le_top).op).hom ((Scheme.ΓSpecIso B).inv.hom a)) := by
  rw [← relativeDifferentialsSpecMapIso_hom_app_d φ U a]
  exact (relativeDifferentialsSpecMapIso φ).modules_hom_inv_id_app_apply U _

end

end CommRingCat.Hom

namespace AlgebraicGeometry.Scheme.Hom

open CategoryTheory.Limits TauCeti.AlgebraicGeometry TopologicalSpace

noncomputable section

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
    relativeDifferentialsCompIso _ _ hU.fromSpec.isZero_relativeDifferentials_of_isOpenImmersion ≪≫
    (f.appLE U V e).relativeDifferentialsSpecMapIso

/-- On compatible affine charts, the comparison sends the differential of a function on
the image open to the section associated to the Kähler differential of the corresponding
restricted global function of the chart. -/
@[simp↓]
lemma relativeDifferentialsRestrictFromSpecIso_hom_app_d {U : S.Opens} (hU : IsAffineOpen U)
    {V : X.Opens} (hV : IsAffineOpen V) (e : V ≤ f ⁻¹ᵁ U)
    (W : (Spec Γ(X, V)).Opens) (a : Γ(X, V)) :
    (f.relativeDifferentialsRestrictFromSpecIso hU hV e).hom.val.app (op W)
      (f.universalDerivation.d ((hV.fromSpec.appIso W).inv
        (((Spec Γ(X, V)).presheaf.map (homOfLE le_top).op).hom
          ((Scheme.ΓSpecIso Γ(X, V)).inv.hom a)))) =
      tilde.toOpen (CommRingCat.KaehlerDifferential (f.appLE U V e)) W
        (CommRingCat.KaehlerDifferential.d (f := f.appLE U V e) a) := by
  let b : Γ(Spec Γ(X, V), W) := (((Spec Γ(X, V)).presheaf.map (homOfLE le_top).op).hom
    ((Scheme.ΓSpecIso Γ(X, V)).inv.hom a))
  unfold relativeDifferentialsRestrictFromSpecIso
  rw [Iso.trans_hom, Iso.trans_hom, Iso.trans_hom]
  refine Scheme.Modules.Hom.comp_val_app_apply_of_eq W
    (f.relativeDifferentialsRestrictIso_hom_app_d hV.fromSpec W
      ((hV.fromSpec.appIso W).inv b)) ?_
  rw [Iso.inv_hom_id_apply]
  exact Scheme.Modules.Hom.comp_val_app_apply_of_eq W
    (relativeDifferentials_congr_hom_app_d _ (hU.SpecMap_appLE_fromSpec f hV e).symm b)
    (Scheme.Modules.Hom.comp_val_app_apply_of_eq W
      (relativeDifferentialsCompIso_hom_app_d _ _ _ b)
      ((f.appLE U V e).relativeDifferentialsSpecMapIso_hom_app_d W a))

/-- The inverse chart comparison sends a Kähler differential section to the differential
of the function corresponding to its restricted global function. -/
@[simp↓]
lemma relativeDifferentialsRestrictFromSpecIso_inv_app_toOpen
    {U : S.Opens} (hU : IsAffineOpen U) {V : X.Opens} (hV : IsAffineOpen V)
    (e : V ≤ f ⁻¹ᵁ U) (W : (Spec Γ(X, V)).Opens) (a : Γ(X, V)) :
    (f.relativeDifferentialsRestrictFromSpecIso hU hV e).inv.val.app (op W)
      (tilde.toOpen (CommRingCat.KaehlerDifferential (f.appLE U V e)) W
        (CommRingCat.KaehlerDifferential.d (f := f.appLE U V e) a)) =
      f.universalDerivation.d ((hV.fromSpec.appIso W).inv
        (((Spec Γ(X, V)).presheaf.map (homOfLE le_top).op).hom
          ((Scheme.ΓSpecIso Γ(X, V)).inv.hom a))) := by
  rw [← f.relativeDifferentialsRestrictFromSpecIso_hom_app_d hU hV e W a]
  exact (f.relativeDifferentialsRestrictFromSpecIso hU hV e).modules_hom_inv_id_app_apply W _

/-- The sheaf of relative differentials of a formally unramified morphism vanishes. -/
theorem isZero_relativeDifferentials [FormallyUnramified f] : IsZero f.relativeDifferentials := by
  have charts (x : X) : ∃ (U : S.Opens) (_ : IsAffineOpen U) (V : X.Opens)
      (_ : IsAffineOpen V), x ∈ V ∧ V ≤ f ⁻¹ᵁ U := by
    obtain ⟨U, hU, hxU, _⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := f x) trivial
    obtain ⟨V, hV, hxV, e⟩ := exists_isAffineOpen_mem_and_subset (U := f ⁻¹ᵁ U) hxU
    exact ⟨U, hU, V, hV, hxV, e⟩
  choose U hU V hV hx e using charts
  let j (x : X) := (hV x).fromSpec
  have cover : ⨆ x, (j x).opensRange = ⊤ := by
    simpa only [j, IsAffineOpen.opensRange_fromSpec] using
      (top_le_iff.mp fun x _ ↦ Opens.mem_iSup.mpr ⟨x, hx x⟩ : ⨆ x, V x = ⊤)
  refine (Modules.isZero_iff_of_iSup_eq_top _ cover f.relativeDifferentials).mpr fun x ↦ ?_
  let E := Modules.restrictEquivalence (j x).isoOpensRange
  refine IsZero.of_full_of_faithful_of_isZero E.functor _ ?_
  simp only [E, Modules.restrictEquivalence_functor]
  refine ((Modules.restrictFunctorOpensRangeIso (j x)).app
    f.relativeDifferentials).isZero_iff.mpr ?_
  refine (f.relativeDifferentialsRestrictFromSpecIso (hU x) (hV x) (e x)).isZero_iff.mpr ?_
  let φ := f.appLE (U x) (V x) (e x)
  let : Algebra Γ(S, U x) Γ(X, V x) := φ.hom.toAlgebra
  have : Algebra.FormallyUnramified Γ(S, U x) Γ(X, V x) :=
    RingHom.formallyUnramified_algebraMap.mp (f.formallyUnramified_appLE (hU x) (hV x) (e x))
  -- The chart comparison uses the Kähler module formed with `φ.hom.toAlgebra`.
  unfold CommRingCat.KaehlerDifferential
  exact (tilde.functor Γ(X, V x)).map_isZero
    (ModuleCat.isZero_of_subsingleton (ModuleCat.of Γ(X, V x) Ω[Γ(X, V x)⁄Γ(S, U x)]))

end

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.IsAffineOpen

universe u

noncomputable section

variable {X S : Scheme.{u}} {V : S.Opens} (hV : IsAffineOpen V) (f : X ⟶ S)

/-- **Relative differentials over an affine open of the base.** For a morphism `f : X ⟶ S` and an
affine open `V` of `S`, the restriction of `Ω_{X/S}` to `f⁻¹(V)` is the sheaf of relative
differentials of the structure morphism `f⁻¹(V) ⟶ Spec Γ(S, V)`. -/
def relativeDifferentialsRestrictPreimageIso :
    letI := f.preimageOverAffineOpen hV
    f.relativeDifferentials.restrict (f ⁻¹ᵁ V).ι ≅
      ((f ⁻¹ᵁ V).toScheme ↘ Spec (.of Γ(S, V))).relativeDifferentials :=
  letI := f.preimageOverAffineOpen hV
  f.relativeDifferentialsRestrictIso (f ⁻¹ᵁ V).ι ≪≫
    eqToIso (congrArg Scheme.Hom.relativeDifferentials (by
      rw [f.preimageOverAffineOpen_over hV, f.morphismRestrict_isoSpec_hom_fromSpec hV])) ≪≫
    Scheme.Hom.relativeDifferentialsCompIso _ _
      hV.fromSpec.isZero_relativeDifferentials_of_isOpenImmersion

/-- The comparison over an affine open of the base sends the differential of a function on the
image open to the differential of the corresponding function on `f⁻¹(V)`. -/
@[simp↓]
lemma relativeDifferentialsRestrictPreimageIso_hom_app_d (W : (f ⁻¹ᵁ V).toScheme.Opens)
    (s : Γ(X, (f ⁻¹ᵁ V).ι ''ᵁ W)) :
    letI := f.preimageOverAffineOpen hV
    (hV.relativeDifferentialsRestrictPreimageIso f).hom.val.app (op W)
      (f.universalDerivation.d s) =
        ((f ⁻¹ᵁ V).toScheme ↘ Spec (.of Γ(S, V))).universalDerivation.d
          (((f ⁻¹ᵁ V).ι.appIso W).hom s) := by
  unfold relativeDifferentialsRestrictPreimageIso
  rw [Iso.trans_hom, Iso.trans_hom]
  exact Scheme.Modules.Hom.comp_val_app_apply_of_eq W
    (f.relativeDifferentialsRestrictIso_hom_app_d (f ⁻¹ᵁ V).ι W s)
    (Scheme.Modules.Hom.comp_val_app_apply_of_eq W
      (Scheme.Hom.relativeDifferentials_congr_hom_app_d _ (by
        rw [f.preimageOverAffineOpen_over hV, f.morphismRestrict_isoSpec_hom_fromSpec hV]) _)
      (Scheme.Hom.relativeDifferentialsCompIso_hom_app_d _ _ _ _))

/-- The inverse comparison over an affine open of the base sends the differential of a function on
`f⁻¹(V)` to the differential of the corresponding function on the image open. -/
@[simp↓]
lemma relativeDifferentialsRestrictPreimageIso_inv_app_d (W : (f ⁻¹ᵁ V).toScheme.Opens)
    (t : Γ((f ⁻¹ᵁ V).toScheme, W)) :
    letI := f.preimageOverAffineOpen hV
    (hV.relativeDifferentialsRestrictPreimageIso f).inv.val.app (op W)
      (((f ⁻¹ᵁ V).toScheme ↘ Spec (.of Γ(S, V))).universalDerivation.d t) =
        f.universalDerivation.d (((f ⁻¹ᵁ V).ι.appIso W).inv t) := by
  have h := hV.relativeDifferentialsRestrictPreimageIso_hom_app_d f W
    (((f ⁻¹ᵁ V).ι.appIso W).inv t)
  rw [Iso.inv_hom_id_apply] at h
  rw [← h]
  exact (hV.relativeDifferentialsRestrictPreimageIso f).modules_hom_inv_id_app_apply W _

end

end AlgebraicGeometry.IsAffineOpen
