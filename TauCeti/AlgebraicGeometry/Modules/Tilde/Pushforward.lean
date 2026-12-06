/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Sheaf
public import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic

/-!
# Affine pushforward and restriction of scalars

For a ring map `φ : R → S`, the sheaf associated with an `S`-module considered as an
`R`-module is canonically the pushforward of its associated sheaf along `Spec φ`.
This identifies module sequences obtained by restriction of scalars with sequences
of direct-image sheaves, for example the normalization sequence of an affine curve.

The comparison uses Mathlib's `Scheme.Modules.fromTildeΓ` and the global-sections
comparison `pushforwardCompModuleSpecΓFunctorIso`.

An `R`-linear map `g : M → N` from an `R`-module to an `S`-module therefore induces a morphism
`M~ ⟶ (Spec φ)_* N~` (`TauCeti.AlgebraicGeometry.tildeToPushforward`), sending the section of `m`
to the section of `g m`. When `g` is the localization of `M` away from `f ∈ R`, the map `M~ ⟶ N~`
of sheaves of `R`-modules is bijective on sections over every open inside the basic open `D(f)`,
because at each prime `p ∌ f` the localization of `g` is bijective. In particular, when `S` is the
localization of `R` away from `f`, so that `Spec φ` is the open immersion onto `D(f)`, the morphism
`M~ ⟶ (Spec φ)_* N~` identifies `N~` with the restriction of `M~` to `D(f)`. Such morphisms are the
transition maps along which associated sheaves on the affine charts of a glued scheme are glued.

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

section Localization

variable {R : CommRingCat.{u}}

/-- If `g : M → N` is the localization of `M` away from `f`, then at every prime `p` not
containing `f` the localized map `M_p → N_p` is bijective. -/
theorem bijective_comapFun_of_isLocalizedModule {M N : ModuleCat.{u} R} (g : M ⟶ N) (f : R)
    [IsLocalizedModule (.powers f) g.hom] (p : PrimeSpectrum R) (hp : f ∉ p.asIdeal) :
    Function.Bijective (StructureSheaf.Localizations.comapFun g.hom p) := by
  have hpow (n : ℕ) : f ^ n ∈ p.asIdeal.primeCompl := fun h ↦ hp (p.isPrime.mem_of_pow_mem n h)
  refine ⟨fun a b hab ↦ ?_, fun b ↦ ?_⟩
  · induction a using LocalizedModule.induction_on with | h a s => ?_
    induction b using LocalizedModule.induction_on with | h b t => ?_
    simp only [StructureSheaf.Localizations.comapFun_mk, LocalizedModule.mk_eq,
      Submonoid.smul_def] at hab ⊢
    obtain ⟨c, hc⟩ := hab
    rw [← map_smul, ← map_smul, ← map_smul, ← map_smul] at hc
    -- `g` identifies elements that agree after multiplication by a power of `f`, and `f ∉ p`
    obtain ⟨⟨_, n, rfl⟩, hn⟩ := IsLocalizedModule.exists_of_eq (S := .powers f) hc
    refine ⟨⟨f ^ n * c, p.asIdeal.primeCompl.mul_mem (hpow n) c.property⟩, ?_⟩
    simpa only [Submonoid.smul_def, mul_smul, RingHom.id_apply] using hn
  · induction b using LocalizedModule.induction_on with | h b s => ?_
    -- every element of `N` is `g a / f ^ n`
    obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, ha⟩ := IsLocalizedModule.surj (.powers f) g.hom b
    refine ⟨LocalizedModule.mk a ⟨f ^ n * s, p.asIdeal.primeCompl.mul_mem (hpow n) s.property⟩,
      ?_⟩
    rw [StructureSheaf.Localizations.comapFun_mk]
    simp only [Submonoid.smul_def] at ha
    rw [← ha, LocalizedModule.mk_eq]
    exact ⟨1, by simp [Submonoid.smul_def, mul_smul, smul_comm (f ^ n) (s : R)]⟩

/-- **The associated sheaf of a localization away from `f` agrees over `D(f)`**: if `g : M → N`
is the localization of `M` away from `f`, then `M~ ⟶ N~` is bijective on sections over every
open contained in the basic open `D(f)`. -/
theorem bijective_tilde_map_app_of_le_basicOpen {M N : ModuleCat.{u} R} (g : M ⟶ N) (f : R)
    [IsLocalizedModule (.powers f) g.hom] {U : (Spec R).Opens}
    (hU : U ≤ PrimeSpectrum.basicOpen f) :
    Function.Bijective ((tilde.map g).val.app (.op U)) := by
  -- A section over `U` is a family of elements of the `M_q`, `q ∈ U`, which is locally a
  -- fraction, and `tilde.map g` acts on it pointwise through the bijections `M_q → N_q`.
  have he (q : U) := bijective_comapFun_of_isLocalizedModule g f q.val (hU q.property)
  refine ⟨fun s t hst ↦ Subtype.ext (funext fun q ↦ (he q).1 (congr_arg (fun x ↦ x.val q) hst)),
    fun t ↦ ?_⟩
  let s : Π q : U, StructureSheaf.Localizations M q.val :=
    fun q ↦ Function.surjInv (he q).2 (t.val q)
  have hs (q : U) : StructureSheaf.Localizations.comapFun g.hom q.val (s q) = t.val q :=
    Function.surjInv_eq (he q).2 _
  refine ⟨⟨s, fun q ↦ ?_⟩, Subtype.ext (funext hs)⟩
  -- Near `q`, the section `t` is a fraction `n / h`; writing `f ^ k • n = g a`, the pointwise
  -- preimage `s` is the fraction `a / (f ^ k * h)` there.
  obtain ⟨V, hqV, i, n, h, w⟩ := t.property q
  obtain ⟨⟨a, _, k, rfl⟩, ha⟩ := IsLocalizedModule.surj (.powers f) g.hom n
  refine ⟨V, hqV, i, a, f ^ k * h, fun x ↦ ?_⟩
  obtain ⟨hh, hx⟩ := w x
  have hfx : f ^ k * h ∉ x.val.asIdeal := x.val.asIdeal.primeCompl.mul_mem
    (fun hk ↦ hU (i.le x.property) (x.val.isPrime.mem_of_pow_mem k hk)) hh
  refine ⟨hfx, (he _).1 ?_⟩
  dsimp only at hx ⊢
  refine ((hs (i x)).trans hx).trans
    (Eq.trans ?_ (StructureSheaf.Localizations.comapFun_mk g.hom _ a ⟨f ^ k * h, hfx⟩).symm)
  simp only [Submonoid.smul_def] at ha
  rw [← ha, LocalizedModule.mk_eq]
  exact ⟨1, by simp [Submonoid.smul_def, mul_smul, smul_comm (f ^ k) h]⟩

end Localization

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
    dsimp% only [sheafCompose_obj_obj, Functor.comp_obj, CommRingCat.forgetToRingCat_obj]
    ((tildeToPushforward φ g).val.app (.op ⊤) (tilde.toOpen M ⊤ m) = tilde.toOpen N ⊤ (g m)) := by
  rw [tildeToPushforward]
  -- The composite is the associated-sheaf map followed by the comparison isomorphism.
  erw [Scheme.Modules.Hom.comp_val_app_apply, tilde_map_val_app_toOpen]
  exact tildeRestrictScalarsIsoPushforward_hom_toOpen φ N (g m)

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
need them. -/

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
  have h1 : (tildeToPushforward φ g ≫ (Scheme.Modules.pushforwardCongr ha).hom.app _).val.app
      (.op ⊤) (tilde.toOpen M ⊤ m) = tilde.toOpen N ⊤ (g m) := by
    subst ha
    have h := tildeToPushforward_toOpen φ g m
    erw [Scheme.Modules.Hom.comp_val_app_apply, h]
  -- The sections over `U` are restrictions of global sections, and morphisms commute with
  -- restriction.
  have h2 := ConcreteCategory.congr_hom (tilde.toOpen_res M ⊤ U (homOfLE le_top)) m
  have h3 := ConcreteCategory.congr_hom (tilde.toOpen_res N ⊤ (a ⁻¹ᵁ U) (homOfLE le_top)) (g m)
  refine (congrArg _ h2.symm).trans (Eq.trans ?_ h3)
  refine (PresheafOfModules.naturality_apply _ (homOfLE (le_top : U ≤ ⊤)).op _).trans ?_
  exact congrArg _ h1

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
  have h1 := tildeToPushforward_toOpen (𝟙 R) g m
  -- `erw` unfolds the scheme-module section wrappers; the isomorphisms identifying pushforwards
  -- along equal morphisms act on global sections by restriction along `⊤ = ⊤`.
  erw [Scheme.Modules.Hom.comp_val_app_apply, Scheme.Modules.Hom.comp_val_app_apply,
    Scheme.Modules.Hom.comp_val_app_apply, h1, hg]
  rfl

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
  have h1 := tildeToPushforward_toOpen φ g m
  have h2 := tildeToPushforward_toOpen ψ h (g m)
  have h3 := tildeToPushforward_toOpen (φ ≫ ψ) k m
  -- Both sides send the global section of `m` to that of `k m = h (g m)`; `erw` unfolds the
  -- section wrappers, and the identifications of pushforwards act on global sections trivially.
  erw [Scheme.Modules.Hom.comp_val_app_apply, Scheme.Modules.Hom.comp_val_app_apply,
    Scheme.Modules.Hom.comp_val_app_apply, h3, Scheme.Modules.Hom.comp_val_app_apply,
    Scheme.Modules.Hom.comp_val_app_apply, h1]
  erw [Scheme.Modules.Hom.comp_val_app_apply, h2, hk]

end Composition

end TauCeti.AlgebraicGeometry
