/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Sheaf
public import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic
import TauCeti.AlgebraicGeometry.Modules.Pushforward.Basic

/-!
# Affine pushforward and restriction of scalars

For a ring map `φ : R → S`, the sheaf associated with an `S`-module considered as an
`R`-module is canonically the pushforward of its associated sheaf along `Spec φ`.
This identifies module sequences obtained by restriction of scalars with sequences
of direct-image sheaves, for example the normalization sequence of an affine curve.

The comparison uses Mathlib's `Scheme.Modules.fromTildeΓ` and the global-sections
comparison `pushforwardCompModuleSpecΓFunctorIso`. It is natural in the module
(`TauCeti.AlgebraicGeometry.tildeRestrictScalarsNatIsoPushforward`), which identifies total direct
image along `Spec φ` with derived restriction of scalars.

An `R`-linear map `g : M → N` from an `R`-module to an `S`-module therefore induces a morphism
`M~ ⟶ (Spec φ)_* N~` (`TauCeti.AlgebraicGeometry.tildeToPushforward`), sending the section of `m`
to the section of `g m`. When `g` is the localization of `M` away from `f ∈ R`, the map `M~ ⟶ N~`
of sheaves of `R`-modules is bijective on sections over every open inside the basic open `D(f)`,
because at each prime `p ∌ f` the localization of `g` is bijective. In particular, when `S` is the
localization of `R` away from `f`, so that `Spec φ` is the open immersion onto `D(f)`, the morphism
`M~ ⟶ (Spec φ)_* N~` identifies `N~` with the restriction of `M~` to `D(f)`. Such morphisms are the
transition maps along which associated sheaves on the affine charts of a glued scheme are glued.

The morphisms `M~ ⟶ (Spec φ)_* N~` compose, and are compatible with commutative squares of rings
and linear maps (`TauCeti.AlgebraicGeometry.tildeToPushforward_comp_map_of_comm`), in the form used
to compare sheaves glued on two schemes along a morphism.

Let `j : Spec Γ(X, U) ⟶ X` be the chart of an affine open `U` of a scheme `X`. If a morphism
`E ⟶ j_* M~` is bijective on sections over `U`, then it identifies the sections of `E` over `U` with
`M` (`AlgebraicGeometry.IsAffineOpen.sectionsEquivOfTilde`).

## References

* R. Hartshorne, *Algebraic Geometry*, Proposition II.5.2(d).
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

variable {R S : CommRingCat.{u}} (φ : R ⟶ S) (M : ModuleCat.{u} S)

/-- Associated sheaves turn restriction of scalars into direct image along a
morphism of affine schemes. -/
def tildeRestrictScalarsIsoPushforward :
    tilde ((ModuleCat.restrictScalars φ.hom).obj M) ≅
      (Scheme.Modules.pushforward (Spec.map φ)).obj (tilde M) := by
  have h : IsIso (Scheme.Modules.fromTildeΓ (R := R)
      ((Scheme.Modules.pushforward (Spec.map φ)).obj (tilde M))) :=
    isIso_fromTildeΓ_pushforward φ (tilde M)
  exact (tilde.functor R).mapIso
      ((ModuleCat.restrictScalars φ.hom).mapIso ((tilde.toTildeΓNatIso (R := S)).app M)) ≪≫
    (tilde.functor R).mapIso
      (((pushforwardCompModuleSpecΓFunctorIso φ).app (tilde M)).symm) ≪≫
    @asIso _ _ _ _ (Scheme.Modules.fromTildeΓ (R := R)
      ((Scheme.Modules.pushforward (Spec.map φ)).obj (tilde M))) h

/-- The affine pushforward comparison preserves the global section associated
with an element of the module. -/
theorem tildeRestrictScalarsIsoPushforward_hom_toOpen (m : M) :
    dsimp% only [sheafCompose_obj_obj, Functor.comp_obj, CommRingCat.forgetToRingCat_obj]
    (((tildeRestrictScalarsIsoPushforward φ M).hom.val.app (.op ⊤))
        (tilde.toOpen ((ModuleCat.restrictScalars φ.hom).obj M) ⊤ m) =
      tilde.toOpen M ⊤ m) := by
  dsimp only [tildeRestrictScalarsIsoPushforward, Iso.trans_hom, Functor.mapIso_hom,
    Iso.symm_hom, asIso_hom]
  -- Full transparency identifies scheme modules with their underlying sheaf category.
  erw [Scheme.Modules.Hom.comp_val_app_apply, Scheme.Modules.Hom.comp_val_app_apply,
    tilde_map_val_app_toOpen (R := R)
      ((ModuleCat.restrictScalars φ.hom).map ((tilde.toTildeΓNatIso (R := S)).hom.app M)) ⊤ m,
    tilde_map_val_app_toOpen (R := R)
      ((pushforwardCompModuleSpecΓFunctorIso φ).app (tilde M)).inv ⊤,
    Scheme.Modules.fromTildeΓ_val_app_toOpen_top (R := R)]
  exact pushforwardCompModuleSpecΓFunctorIso_inv_app_apply φ (tilde M)
    (((ModuleCat.restrictScalars φ.hom).map ((tilde.toTildeΓNatIso (R := S)).hom.app M)) m)

/-- Associated sheaves turn restriction of scalars into direct image along a morphism of affine
schemes, naturally in the module: `(M_R)~ ≅ (Spec φ)_* M~`, with components
`TauCeti.AlgebraicGeometry.tildeRestrictScalarsIsoPushforward`. -/
def tildeRestrictScalarsNatIsoPushforward :
    ModuleCat.restrictScalars φ.hom ⋙ tilde.functor R ≅
      tilde.functor S ⋙ Scheme.Modules.pushforward (Spec.map φ) :=
  haveI : IsIso (Functor.whiskerLeft (tilde.functor S ⋙ Scheme.Modules.pushforward (Spec.map φ))
      (Scheme.Modules.fromTildeΓNatTrans (R := R))) :=
    @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun M ↦ isIso_fromTildeΓ_pushforward φ (tilde M)
  (Functor.isoWhiskerRight (Functor.isoWhiskerRight (tilde.toTildeΓNatIso (R := S))
      (ModuleCat.restrictScalars φ.hom)) (tilde.functor R) :
      ModuleCat.restrictScalars φ.hom ⋙ tilde.functor R ≅ _) ≪≫
    Functor.isoWhiskerRight (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (tilde.functor S) (pushforwardCompModuleSpecΓFunctorIso φ).symm ≪≫
      (Functor.associator _ _ _).symm) (tilde.functor R) ≪≫
    Functor.associator _ _ _ ≪≫
    asIso (Functor.whiskerLeft (tilde.functor S ⋙ Scheme.Modules.pushforward (Spec.map φ))
      (Scheme.Modules.fromTildeΓNatTrans (R := R)))

/-- The components of `TauCeti.AlgebraicGeometry.tildeRestrictScalarsNatIsoPushforward` are
`TauCeti.AlgebraicGeometry.tildeRestrictScalarsIsoPushforward`. -/
@[simp]
theorem tildeRestrictScalarsNatIsoPushforward_app :
    (tildeRestrictScalarsNatIsoPushforward φ).app M = tildeRestrictScalarsIsoPushforward φ M := by
  ext1
  simp [tildeRestrictScalarsNatIsoPushforward]
  -- The two sides agree up to the identity components of the associators, and up to writing
  -- `tilde` for `(tilde.functor R).obj`, which blocks `simp` from unfolding the right-hand side.
  rfl

section ToPushforward

variable {R S : CommRingCat.{u}} (φ : R ⟶ S) {M : ModuleCat.{u} R} {N : ModuleCat.{u} S}

/-- The morphism `M~ ⟶ (Spec φ)_* N~` induced by an `R`-linear map `g` from an `R`-module `M` to
an `S`-module `N`: the associated-sheaf map of `g`, followed by the identification of the sheaf
associated with `N` as an `R`-module with the pushforward of `N~`. -/
def tildeToPushforward (g : M ⟶ (ModuleCat.restrictScalars φ.hom).obj N) :
    tilde M ⟶ (Scheme.Modules.pushforward (Spec.map φ)).obj (tilde N) :=
  tilde.map g ≫ (tildeRestrictScalarsIsoPushforward φ N).hom

/-- The morphism `M~ ⟶ (Spec φ)_* N~` sends the global section of `m` to the global section of
`g m`. -/
theorem tildeToPushforward_toOpen (g : M ⟶ (ModuleCat.restrictScalars φ.hom).obj N) (m : M) :
    (tildeToPushforward φ g).app ⊤ (tilde.toOpen M ⊤ m) = tilde.toOpen N ⊤ (g m) := by
  let s : Γ(tilde M, ⊤) := tilde.toOpen M ⊤ m
  have hg : (tilde.map g).app ⊤ s = tilde.toOpen _ ⊤ (g m) :=
    (Scheme.Modules.Hom.app_apply _ _ s).trans (tilde_map_val_app_toOpen g ⊤ m)
  have hcomp : (tildeToPushforward φ g).app ⊤ s =
      (tildeRestrictScalarsIsoPushforward φ N).hom.app ⊤ ((tilde.map g).app ⊤ s) := by
    rw [tildeToPushforward, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  exact hcomp.trans ((congrArg ((tildeRestrictScalarsIsoPushforward φ N).hom.app ⊤) hg).trans
    (tildeRestrictScalarsIsoPushforward_hom_toOpen φ N (g m)))

/-- If `g : M → N` is the localization of `M` away from `f`, then `M~ ⟶ (Spec φ)_* N~` is
bijective on sections over every open contained in the basic open `D(f)`. When `φ` is the
localization away from `f`, these are the opens inside the image of `Spec φ`. -/
theorem bijective_tildeToPushforward_app (g : M ⟶ (ModuleCat.restrictScalars φ.hom).obj N)
    (f : R) [IsLocalizedModule (.powers f) g.hom] {U : (Spec R).Opens}
    (hU : U ≤ PrimeSpectrum.basicOpen f) :
    Function.Bijective ((tildeToPushforward φ g).app U) := by
  rw [tildeToPushforward, Scheme.Modules.Hom.comp_app, ConcreteCategory.coe_comp]
  exact (ConcreteCategory.bijective_of_isIso _).comp
    (bijective_tilde_map_app_of_le_basicOpen g f hU)

end ToPushforward

section Composition

/-! ### Identity and composition

The morphisms `M~ ⟶ (Spec φ)_* N~` are functorial in the linear maps inducing them. The laws below
are stated for morphisms of schemes `a` equal to `Spec.map φ` rather than for `Spec.map φ` itself,
so that they apply to transition maps of a diagram of affine schemes that are only propositionally
spectra of ring maps; this is the form in which gluing data of modules (`TauCeti.ModulesGlueData`)
need them. The section-level forms give the identity and composition axioms of such a gluing
datum. -/

variable {R S T : CommRingCat.{u}} {M : ModuleCat.{u} R} {N : ModuleCat.{u} S}
  {P : ModuleCat.{u} T}

/-- Along a morphism `a` equal to `Spec.map φ`, the morphism `M~ ⟶ a_* N~` induced by `g` sends
the section of `m` over an open `U` to the section of `g m` over `a⁻¹ U`. -/
theorem tildeToPushforward_comp_pushforwardCongr_toOpen {φ : R ⟶ S} {a : Spec S ⟶ Spec R}
    (ha : Spec.map φ = a) (g : M ⟶ (ModuleCat.restrictScalars φ.hom).obj N) (U : (Spec R).Opens)
    (m : M) :
    dsimp% only [sheafCompose_obj_obj, Functor.comp_obj, CommRingCat.forgetToRingCat_obj]
    ((tildeToPushforward φ g ≫ (Scheme.Modules.pushforwardCongr ha).hom.app _).val.app (.op U)
      (tilde.toOpen M U m) = tilde.toOpen N (a ⁻¹ᵁ U) (g m)) := by
  -- On global sections this is `tildeToPushforward_toOpen`; the identification of the
  -- pushforwards along `Spec.map φ = a` acts on global sections by the identity restriction.
  let s : Γ(tilde M, ⊤) := tilde.toOpen M ⊤ m
  have h1 : (tildeToPushforward φ g ≫ (Scheme.Modules.pushforwardCongr ha).hom.app _).app
      ⊤ s = tilde.toOpen N ⊤ (g m) := by
    rw [Scheme.Modules.Hom.comp_app, pushforwardCongr_hom_app_top]
    exact (ConcreteCategory.congr_hom (Category.comp_id _) s).trans
      (tildeToPushforward_toOpen φ g m)
  -- The sections over `U` are restrictions of global sections, and morphisms commute with
  -- restriction.
  have h2 := ConcreteCategory.congr_hom (tilde.toOpen_res M ⊤ U (homOfLE le_top)) m
  have h3 := ConcreteCategory.congr_hom (tilde.toOpen_res N ⊤ (a ⁻¹ᵁ U) (homOfLE le_top)) (g m)
  refine (congrArg _ h2.symm).trans (Eq.trans ?_ h3)
  refine (PresheafOfModules.naturality_apply _ (homOfLE (le_top : U ≤ ⊤)).op _).trans ?_
  exact congrArg _ ((Scheme.Modules.Hom.app_apply _ _ s).symm.trans h1)

/-- The restriction–pushforward transpose of the map induced by `g` sends the section of `x`
over an image open to the section of `g x` on the original open. -/
theorem restrictAdjunction_homEquiv_symm_tildeToPushforward_app_toOpen {φ : R ⟶ S}
    [IsOpenImmersion (Spec.map φ)] (g : M ⟶ (ModuleCat.restrictScalars φ.hom).obj N)
    (U : (Spec S).Opens) (x : M) :
    (((Scheme.Modules.restrictAdjunction (Spec.map φ)).homEquiv _ _).symm
      (tildeToPushforward φ g)).app U (tilde.toOpen M (Spec.map φ ''ᵁ U) x) =
      tilde.toOpen N U (g x) := by
  have h := tildeToPushforward_comp_pushforwardCongr_toOpen
    (rfl : Spec.map φ = Spec.map φ) g (Spec.map φ ''ᵁ U) x
  rw [Adjunction.homEquiv_counit, Scheme.Modules.Hom.comp_app,
    Scheme.Modules.restrictAdjunction_counit_app_app]
  -- The source of the counit unfolds to sections on the preimage of the image open.
  erw [ConcreteCategory.comp_apply]
  simp only [Scheme.Modules.pushforwardCongr_refl, Iso.refl_hom, NatTrans.id_app,
    Category.comp_id] at h
  -- The restricted morphism acts over the image open. Then the counit restricts to `U`.
  exact (congrArg ((tilde N).presheaf.map
    (eqToHom ((Spec.map φ).preimage_image_eq U).symm).op) h).trans
    (ConcreteCategory.congr_hom (tilde.toOpen_res N _ _ _) _)

/-- The morphism `M~ ⟶ (Spec φ)_* M~` induced by a linear map acting as the identity, along an
endomorphism `φ` whose spectrum is the identity, is the identity. -/
theorem tildeToPushforward_comp_pushforwardCongr_id {φ : R ⟶ R} {a : Spec R ⟶ Spec R}
    (ha : Spec.map φ = a) (haid : a = 𝟙 _) (g : M ⟶ (ModuleCat.restrictScalars φ.hom).obj M)
    (hg : ∀ m, g m = m) :
    tildeToPushforward φ g ≫ (Scheme.Modules.pushforwardCongr ha).hom.app _ ≫
      (Scheme.Modules.pushforwardCongr haid).hom.app _ ≫
      (Scheme.Modules.pushforwardId _).hom.app _ = 𝟙 _ := by
  subst ha
  obtain rfl : φ = 𝟙 R := Spec.map_injective (haid.trans (Spec.map_id R).symm)
  apply tilde_hom_ext
  intro m
  let s : Γ(tilde M, ⊤) := tilde.toOpen M ⊤ m
  refine ((Scheme.Modules.Hom.app_apply _ _ s).symm.trans ?_).trans
    (Scheme.Modules.Hom.app_apply _ _ s)
  simp only [Scheme.Modules.Hom.comp_app, pushforwardCongr_hom_app_top,
    Scheme.Modules.pushforwardId_hom_app_app, Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]
  exact (tildeToPushforward_toOpen (𝟙 R) g m).trans (congrArg (tilde.toOpen M ⊤) (hg m))

/-- On sections, a map induced by the identity on the module along a morphism `a` equal to the
identity is the identity after restriction along `V = a⁻¹ V`. -/
theorem tildeToPushforward_comp_pushforwardCongr_app_apply_of_eq_id {φ : R ⟶ R}
    {a : Spec R ⟶ Spec R} (ha : Spec.map φ = a) (haid : a = 𝟙 _)
    (g : M ⟶ (ModuleCat.restrictScalars φ.hom).obj M) (hg : ∀ m, g m = m) (V : (Spec R).Opens)
    (s : Γ(tilde M, V)) :
    (tilde M).presheaf.map (eqToHom (show V = a ⁻¹ᵁ V by rw [haid]; rfl)).op
      ((tildeToPushforward φ g ≫ (Scheme.Modules.pushforwardCongr ha).hom.app _).app V s) = s := by
  have key := congr((Scheme.Modules.Hom.app
    $(tildeToPushforward_comp_pushforwardCongr_id ha haid g hg) V).hom s)
  simp only [Scheme.Modules.Hom.comp_app, Scheme.Modules.pushforwardCongr_hom_app_app,
    Scheme.Modules.pushforwardId_hom_app_app, Scheme.Modules.Hom.id_app,
    ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at key ⊢
  -- Sections of a pushforward are definitionally sections over the preimage.
  exact key

/-- The morphisms `M~ ⟶ (Spec φ)_* N~` compose: if `k = h ∘ g` and `Spec χ = Spec ψ ≫ Spec φ`, the
morphism induced by `k` is the composite of those induced by `g` and `h`, up to the identification
of iterated pushforwards with pushforwards along composites. -/
theorem tildeToPushforward_comp_pushforwardCongr_comp {φ : R ⟶ S} {ψ : S ⟶ T} {χ : R ⟶ T}
    {a : Spec S ⟶ Spec R} {b : Spec T ⟶ Spec S} {c : Spec T ⟶ Spec R}
    (ha : Spec.map φ = a) (hb : Spec.map ψ = b) (hc : Spec.map χ = c) (hcomp : c = b ≫ a)
    (g : M ⟶ (ModuleCat.restrictScalars φ.hom).obj N)
    (h : N ⟶ (ModuleCat.restrictScalars ψ.hom).obj P)
    (k : M ⟶ (ModuleCat.restrictScalars χ.hom).obj P) (hk : ∀ m, k m = h (g m)) :
    tildeToPushforward χ k ≫ (Scheme.Modules.pushforwardCongr hc).hom.app _ ≫
        (Scheme.Modules.pushforwardCongr hcomp).hom.app _ ≫
        (Scheme.Modules.pushforwardComp b a).inv.app _ =
      tildeToPushforward φ g ≫ (Scheme.Modules.pushforwardCongr ha).hom.app _ ≫
        (Scheme.Modules.pushforward a).map
          (tildeToPushforward ψ h ≫ (Scheme.Modules.pushforwardCongr hb).hom.app _) := by
  subst ha hb hc
  obtain rfl : χ = φ ≫ ψ := Spec.map_injective (hcomp.trans (Spec.map_comp φ ψ).symm)
  apply tilde_hom_ext
  intro m
  let s : Γ(tilde M, ⊤) := tilde.toOpen M ⊤ m
  refine ((Scheme.Modules.Hom.app_apply _ _ s).symm.trans ?_).trans
    (Scheme.Modules.Hom.app_apply _ _ s)
  simp only [Scheme.Modules.Hom.comp_app, Scheme.Modules.pushforward_map_app,
    Scheme.Hom.preimage_top, pushforwardCongr_hom_app_top,
    Scheme.Modules.pushforwardComp_inv_app_app]
  refine (tildeToPushforward_toOpen (φ ≫ ψ) k m).trans ?_
  refine (congrArg (tilde.toOpen P ⊤) (hk m)).trans (Eq.symm ?_)
  exact (congrArg ((tildeToPushforward ψ h).app ⊤) (tildeToPushforward_toOpen φ g m)).trans
    (tildeToPushforward_toOpen ψ h (g m))

/-- On sections, the map induced by `k = h ∘ g` over `c = b ≫ a` is the composite of the maps
induced by `g` and `h`, after restriction along `b⁻¹ (a⁻¹ V) = c⁻¹ V`. -/
theorem tildeToPushforward_comp_pushforwardCongr_app_apply_of_eq_comp {φ : R ⟶ S} {ψ : S ⟶ T}
    {χ : R ⟶ T} {a : Spec S ⟶ Spec R} {b : Spec T ⟶ Spec S} {c : Spec T ⟶ Spec R}
    (ha : Spec.map φ = a) (hb : Spec.map ψ = b) (hc : Spec.map χ = c) (hcomp : c = b ≫ a)
    (g : M ⟶ (ModuleCat.restrictScalars φ.hom).obj N)
    (h : N ⟶ (ModuleCat.restrictScalars ψ.hom).obj P)
    (k : M ⟶ (ModuleCat.restrictScalars χ.hom).obj P) (hk : ∀ m, k m = h (g m))
    (V : (Spec R).Opens) (s : Γ(tilde M, V)) :
    (tilde P).presheaf.map (eqToHom (show b ⁻¹ᵁ a ⁻¹ᵁ V = c ⁻¹ᵁ V by rw [hcomp]; rfl)).op
        ((tildeToPushforward χ k ≫ (Scheme.Modules.pushforwardCongr hc).hom.app _).app V s) =
      (tildeToPushforward ψ h ≫ (Scheme.Modules.pushforwardCongr hb).hom.app _).app (a ⁻¹ᵁ V)
        ((tildeToPushforward φ g ≫ (Scheme.Modules.pushforwardCongr ha).hom.app _).app V s) := by
  have key := congr((Scheme.Modules.Hom.app
    $(tildeToPushforward_comp_pushforwardCongr_comp ha hb hc hcomp g h k hk) V).hom s)
  simp only [Scheme.Modules.Hom.comp_app, Scheme.Modules.pushforwardCongr_hom_app_app,
    Scheme.Modules.pushforwardComp_inv_app_app, Scheme.Modules.pushforward_map_app,
    ConcreteCategory.comp_apply] at key ⊢
  -- Sections of iterated pushforwards are definitionally sections over the iterated preimage.
  exact key

section Square

/-! ### Commutative squares

The two morphisms from `M~` to the pushforward of `P~` to `Spec R` along the two sides of a
commutative square of ring maps and linear maps agree. This compares them without naming the
composite linear map `M → P` over the composite ring map. -/

variable {S₁ S₂ : CommRingCat.{u}} {φ₁ : R ⟶ S₁} {ψ₁ : S₁ ⟶ T} {φ₂ : R ⟶ S₂} {ψ₂ : S₂ ⟶ T}
  (hsq : Spec.map ψ₁ ≫ Spec.map φ₁ = Spec.map ψ₂ ≫ Spec.map φ₂)
  {N₁ : ModuleCat.{u} S₁} {N₂ : ModuleCat.{u} S₂}
  (g₁ : M ⟶ (ModuleCat.restrictScalars φ₁.hom).obj N₁)
  (h₁ : N₁ ⟶ (ModuleCat.restrictScalars ψ₁.hom).obj P)
  (g₂ : M ⟶ (ModuleCat.restrictScalars φ₂.hom).obj N₂)
  (h₂ : N₂ ⟶ (ModuleCat.restrictScalars ψ₂.hom).obj P)

/-- The morphisms `M~ ⟶ (Spec φ)_* N~` are compatible with commutative squares: for ring maps
`φ₁ : R → S₁`, `ψ₁ : S₁ → T`, `φ₂ : R → S₂`, `ψ₂ : S₂ → T` whose two composites have the same map
of spectra, and linear maps `g₁ : M → N₁`, `h₁ : N₁ → P`, `g₂ : M → N₂`, `h₂ : N₂ → P` with
`h₁ ∘ g₁ = h₂ ∘ g₂`, the two induced morphisms from `M~` to the pushforward of `P~` to `Spec R`
agree. -/
theorem tildeToPushforward_comp_map_of_comm (hk : ∀ m, h₁ (g₁ m) = h₂ (g₂ m)) :
    tildeToPushforward φ₁ g₁ ≫
        (Scheme.Modules.pushforward (Spec.map φ₁)).map (tildeToPushforward ψ₁ h₁) ≫
        (Scheme.Modules.pushforwardComp (Spec.map ψ₁) (Spec.map φ₁)).hom.app (tilde P) ≫
          (Scheme.Modules.pushforwardCongr hsq).hom.app (tilde P) =
      tildeToPushforward φ₂ g₂ ≫
        (Scheme.Modules.pushforward (Spec.map φ₂)).map (tildeToPushforward ψ₂ h₂) ≫
        (Scheme.Modules.pushforwardComp (Spec.map ψ₂) (Spec.map φ₂)).hom.app (tilde P) := by
  -- The common composite `M → P`, as a linear map over the composite ring map `φ₁ ≫ ψ₁`.
  let k : M ⟶ (ModuleCat.restrictScalars (φ₁ ≫ ψ₁).hom).obj P :=
    g₁ ≫ (ModuleCat.restrictScalars φ₁.hom).map h₁ ≫
      (ModuleCat.restrictScalarsComp'App φ₁.hom ψ₁.hom (φ₁ ≫ ψ₁).hom
        (CommRingCat.hom_comp φ₁ ψ₁) P).inv
  have hk₁ (m : M) : k m = h₁ (g₁ m) := by
    simp only [k, ConcreteCategory.comp_apply, ModuleCat.restrictScalars.map_apply]
    exact ModuleCat.restrictScalarsComp'App_inv_apply _ _ _ _ P _
  have e₁ := tildeToPushforward_comp_pushforwardCongr_comp rfl rfl (Spec.map_comp φ₁ ψ₁) rfl
    g₁ h₁ k hk₁
  have e₂ := tildeToPushforward_comp_pushforwardCongr_comp rfl rfl (Spec.map_comp φ₁ ψ₁) hsq
    g₂ h₂ k fun m ↦ (hk₁ m).trans (hk m)
  simp only [Scheme.Modules.pushforwardCongr_refl, Iso.refl_hom, NatTrans.id_app,
    Category.comp_id, Category.id_comp] at e₁ e₂
  rw [← reassoc_of% e₁, ← reassoc_of% e₂]
  simp only [Iso.inv_hom_id_app, Iso.inv_hom_id_app_assoc, Category.comp_id]

/-- On sections over an open `V` of `Spec R`, the two composites of the morphisms
`M~ ⟶ (Spec φ)_* N~` around a commutative square of rings and linear maps agree, after
restriction along the equality of the two inverse images of `V` in `Spec T`. -/
theorem tildeToPushforward_app_apply_of_comm (hk : ∀ m, h₁ (g₁ m) = h₂ (g₂ m))
    (V : (Spec R).Opens) (s : Γ(tilde M, V)) :
    (tilde P).presheaf.map (eqToHom ((Scheme.Hom.comp_preimage _ _ V).symm.trans
        ((congrArg (· ⁻¹ᵁ V) hsq.symm).trans (Scheme.Hom.comp_preimage _ _ V)))).op
      ((tildeToPushforward ψ₁ h₁).app (Spec.map φ₁ ⁻¹ᵁ V) ((tildeToPushforward φ₁ g₁).app V s)) =
      (tildeToPushforward ψ₂ h₂).app (Spec.map φ₂ ⁻¹ᵁ V) ((tildeToPushforward φ₂ g₂).app V s) := by
  -- This proof is adapted from that of
  -- `tildeToPushforward_comp_pushforwardCongr_app_apply_of_eq_comp`.
  have key := congr((Scheme.Modules.Hom.app
    $(tildeToPushforward_comp_map_of_comm hsq g₁ h₁ g₂ h₂ hk) V).hom s)
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at key
  simp only [Scheme.Modules.pushforwardCongr_hom_app_app,
    Scheme.Modules.pushforwardComp_hom_app_app, Scheme.Modules.pushforward_map_app] at key
  -- Each side of `key` contains the identity of the sections of an iterated pushforward. These are
  -- definitionally sections over the iterated preimage, which `simp` does not see.
  exact (congrArg _ (ConcreteCategory.id_apply _)).symm.trans
    (key.trans (ConcreteCategory.id_apply _))

end Square

end Composition

end TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.IsAffineOpen

universe u

variable {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U) {M : ModuleCat.{u} Γ(X, U)}

/-- Let `j : Spec Γ(X, U) ⟶ X` be the chart of an affine open `U`. The elements of a
`Γ(X, U)`-module `M` are the sections of `M~` over `j⁻¹ U`, which is all of `Spec Γ(X, U)`. -/
theorem bijective_toOpen_fromSpec_preimage_self :
    Function.Bijective (tilde.toOpen M (hU.fromSpec ⁻¹ᵁ U)) := by
  rw [hU.fromSpec_preimage_self]
  exact ConcreteCategory.bijective_of_isIso (tilde.toOpen M ⊤)

variable {E : X.Modules} (π : E ⟶ (Scheme.Modules.pushforward hU.fromSpec).obj (tilde M))
  (hπ : Function.Bijective (π.app U))

/-- Let `j : Spec Γ(X, U) ⟶ X` be the chart of an affine open `U`. If a morphism `π : E ⟶ j_* M~` is
bijective on sections over `U`, then the sections of `E` over `U` are `M`. -/
def sectionsEquivOfTilde : Γ(E, U) ≃ₗ[Γ(X, U)] M :=
  letI e := AddEquiv.ofBijective (tilde.toOpen M (hU.fromSpec ⁻¹ᵁ U)).hom.toAddMonoidHom
    hU.bijective_toOpen_fromSpec_preimage_self
  { (AddEquiv.ofBijective (π.app U).hom hπ).trans e.symm with
    map_smul' r s := by
      refine e.symm_apply_eq.2 ?_
      refine Eq.trans ?_ ((tilde.toOpen M (hU.fromSpec ⁻¹ᵁ U)).hom.map_smul r _).symm
      refine Eq.trans ?_ (congrArg (r • ·) (e.apply_symm_apply (π.app U s))).symm
      refine (π.app_smul r s).trans ?_
      rw [TauCeti.AlgebraicGeometry.pushforward_obj_smul, hU.fromSpec_app_self]
      -- By definition (`Scheme.Modules.smul_Spec_def`), `r` acts on sections of `M~` over an open
      -- of `Spec Γ(X, U)` through the function on this open which `r` defines.
      rfl }

/-- The element of `M` attached to a section `s` of `E` over `U` by `sectionsEquivOfTilde` defines
the section `π s` of `M~`. -/
@[simp]
theorem toOpen_sectionsEquivOfTilde (s : Γ(E, U)) :
    tilde.toOpen M (hU.fromSpec ⁻¹ᵁ U) (hU.sectionsEquivOfTilde π hπ s) = π.app U s :=
  (AddEquiv.ofBijective (tilde.toOpen M (hU.fromSpec ⁻¹ᵁ U)).hom.toAddMonoidHom
    hU.bijective_toOpen_fromSpec_preimage_self).apply_symm_apply _

/-- `sectionsEquivOfTilde` sends a section `s` of `E` over `U` to the element `m` of `M` if and only
if `π s` is the section of `M~` defined by `m`. -/
theorem sectionsEquivOfTilde_eq_iff {s : Γ(E, U)} {m : M} :
    hU.sectionsEquivOfTilde π hπ s = m ↔ π.app U s = tilde.toOpen M (hU.fromSpec ⁻¹ᵁ U) m :=
  hU.bijective_toOpen_fromSpec_preimage_self.injective.eq_iff.symm.trans
    (Eq.congr_left (hU.toOpen_sectionsEquivOfTilde π hπ s))

end AlgebraicGeometry.IsAffineOpen
