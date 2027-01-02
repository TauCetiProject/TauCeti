/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.DerivationExtension.Basic
public import TauCeti.Algebra.Category.ModuleCat.RestrictScalars

/-!
# Restriction of scalars of derivation self-extensions

Let `f : B → A` be a ring homomorphism and let `δ` and `η` be derivations of `A` and `B` with
`δ ∘ f = f ∘ η`. For an `A`-module `M`, the self-extension `E_δ(M)` restricted along `f` is the
self-extension `E_η` of the restriction of `M`: on pairs `(u, v)` the element `r` of `B` acts by
`(f r • u + δ (f r) • v, f r • v)` in both cases. The identification keeps the coordinates, is
natural in `M`, and is the identity on the submodule and on the quotient `M`.

## Main definitions

* `TauCeti.DerivationExtension.mapAddEquiv`: an additive isomorphism `M ≃ N` applied to both
  coordinates, for arbitrary derivations acting on the two sides.
* `TauCeti.DerivationExtension.restrictScalarsIso`: the comparison of `E_δ(M)` restricted along `f`
  with `E_η` of the restricted module.
* `TauCeti.DerivationExtension.functorRestrictScalarsIso`: the comparison of the short complexes
  `0 → M → E_δ(M) → M → 0`, as a natural isomorphism.
-/

public section

open CategoryTheory

namespace TauCeti.DerivationExtension

universe v u u'

variable {R : Type*} [CommRing R] {A : Type u} [Ring A] [Algebra R A] {S : Type*} [CommRing S]
  {B : Type u'} [Ring B] [Algebra S B] (δ : derivationLieAlgebra R A)
  (η : derivationLieAlgebra S B)

section MapAddEquiv

variable {M N : Type*} [AddCommGroup M] [AddCommGroup N] (e : M ≃+ N)

/-- An additive isomorphism `M ≃ N` applied to both coordinates. The additive group of a
self-extension does not depend on the derivation, so the two derivations are unrelated. -/
def mapAddEquiv : DerivationExtension δ M ≃+ DerivationExtension η N where
  toFun x := ⟨e x.fst, e x.snd⟩
  invFun x := ⟨e.symm x.fst, e.symm x.snd⟩
  left_inv x := by simp
  right_inv x := by simp
  map_add' x y := by ext <;> simp

@[simp]
theorem fst_mapAddEquiv (x : DerivationExtension δ M) : (mapAddEquiv δ η e x).fst = e x.fst :=
  (rfl)

@[simp]
theorem snd_mapAddEquiv (x : DerivationExtension δ M) : (mapAddEquiv δ η e x).snd = e x.snd :=
  (rfl)

@[simp]
theorem mapAddEquiv_symm : (mapAddEquiv δ η e).symm = mapAddEquiv η δ e.symm :=
  (rfl)

variable {δ η} {e} [Module A M] [Module B N]

@[simp]
theorem mapAddEquiv_inlHom (m : M) : mapAddEquiv δ η e (inlHom δ M m) = inlHom η N (e m) := by
  ext <;> simp

/-- Applying additive isomorphisms to both coordinates is natural in the modules. -/
theorem mapAddEquiv_map {M' N' : Type*} [AddCommGroup M'] [AddCommGroup N'] [Module A M']
    [Module B N'] {e' : M' ≃+ N'} {g : M →ₗ[A] M'} {k : N →ₗ[B] N'} (hg : ∀ m, e' (g m) = k (e m))
    (x : DerivationExtension δ M) :
    mapAddEquiv δ η e' (map g x) = map k (mapAddEquiv δ η e x) := by
  ext <;> simp [hg]

/-- Let `f : B → A` satisfy `δ ∘ f = f ∘ η`. If `e : M ≃ N` turns the action of `f r` into that of
`r`, then so does the induced isomorphism of self-extensions. -/
theorem mapAddEquiv_smul {f : B →+* A}
    (h : ∀ r, (δ : Module.End R A) (f r) = f ((η : Module.End S B) r))
    (he : ∀ (r : B) (m : M), e (f r • m) = r • e m) (r : B) (x : DerivationExtension δ M) :
    mapAddEquiv δ η e (f r • x) = r • mapAddEquiv δ η e x := by
  ext <;> simp [h, he]

end MapAddEquiv

variable {δ η} (f : B →+* A)

/-- When `δ ∘ f = f ∘ η`, the self-extension `E_δ(M)` with scalars restricted along `f` is the
self-extension `E_η` of the restriction of `M`, with the same coordinates. -/
noncomputable def restrictScalarsIso
    (h : ∀ r, (δ : Module.End R A) (f r) = f ((η : Module.End S B) r)) (M : ModuleCat.{v} A) :
    (ModuleCat.restrictScalars f).obj (ModuleCat.of A (DerivationExtension δ M)) ≅
      ModuleCat.of B (DerivationExtension η ((ModuleCat.restrictScalars f).obj M)) :=
  f.restrictScalarsIsoOfAddEquiv
    -- The restricted module has the underlying additive group of `M`.
    (mapAddEquiv δ η (AddEquiv.refl M : M ≃+ (ModuleCat.restrictScalars f).obj M))
    (mapAddEquiv_smul h fun r m ↦ (ModuleCat.restrictScalars.smul_def f r m).symm)

variable (h : ∀ r, (δ : Module.End R A) (f r) = f ((η : Module.End S B) r))

/-- The comparison `restrictScalarsIso` is the identity on both coordinates. -/
@[simp]
theorem restrictScalarsIso_hom_apply (M : ModuleCat.{v} A)
    (x : (ModuleCat.restrictScalars f).obj (ModuleCat.of A (DerivationExtension δ M))) :
    (restrictScalarsIso f h M).hom x =
      mapAddEquiv δ η (AddEquiv.refl M : M ≃+ (ModuleCat.restrictScalars f).obj M) x :=
  RingHom.restrictScalarsIsoOfAddEquiv_hom_apply _ _ _ _

/-- The inverse of the comparison `restrictScalarsIso` is the identity on both coordinates. -/
@[simp]
theorem restrictScalarsIso_inv_apply (M : ModuleCat.{v} A)
    (x : DerivationExtension η ((ModuleCat.restrictScalars f).obj M)) :
    (restrictScalarsIso f h M).inv x =
      mapAddEquiv η δ (AddEquiv.refl M : (ModuleCat.restrictScalars f).obj M ≃+ M) x :=
  RingHom.restrictScalarsIsoOfAddEquiv_inv_apply _ _ _ _

/- The next three proofs name the lemma for each step: `simp` cannot use them, because the objects
of the composites are restrictions of scalars of `ModuleCat.of` of a self-extension, and its lemmas
on composition do not match these up to reducible unfolding. -/

/-- The comparison `restrictScalarsIso` is the identity on the submodule `M`. -/
@[reassoc]
theorem map_f_comp_restrictScalarsIso_hom (M : ModuleCat.{v} A) :
    (ModuleCat.restrictScalars f).map (shortComplex δ M).f ≫ (restrictScalarsIso f h M).hom =
      (shortComplex η ((ModuleCat.restrictScalars f).obj M)).f :=
  ModuleCat.hom_ext <| LinearMap.ext fun x ↦
    (congrArg (restrictScalarsIso f h M).hom
      (ModuleCat.restrictScalars.map_apply f (shortComplex δ M).f x)).trans <|
      (restrictScalarsIso_hom_apply f h M _).trans <|
        (mapAddEquiv_inlHom (N := (ModuleCat.restrictScalars f).obj M) x)

/-- The comparison `restrictScalarsIso` induces the identity on the quotient `M`. -/
@[reassoc]
theorem restrictScalarsIso_hom_comp_g (M : ModuleCat.{v} A) :
    (restrictScalarsIso f h M).hom ≫ (shortComplex η ((ModuleCat.restrictScalars f).obj M)).g =
      (ModuleCat.restrictScalars f).map (shortComplex δ M).g :=
  ModuleCat.hom_ext <| LinearMap.ext fun x ↦
    (sndHom_apply _ _ _).trans <| (congrArg snd (restrictScalarsIso_hom_apply f h M x)).trans <|
      (snd_mapAddEquiv _ _ _ _).trans <| (sndHom_apply δ M x).symm.trans
        (ModuleCat.restrictScalars.map_apply f (shortComplex δ M).g x).symm

/-- The comparison `restrictScalarsIso` is natural in `M`. -/
@[reassoc]
theorem restrictScalarsIso_hom_naturality {M N : ModuleCat.{v} A} (g : M ⟶ N) :
    (ModuleCat.restrictScalars f).map ((functor δ).map g).τ₂ ≫ (restrictScalarsIso f h N).hom =
      (restrictScalarsIso f h M).hom ≫
        ((functor η).map ((ModuleCat.restrictScalars f).map g)).τ₂ :=
  ModuleCat.hom_ext <| LinearMap.ext fun x ↦
    (congrArg (restrictScalarsIso f h N).hom
      (ModuleCat.restrictScalars.map_apply f ((functor δ).map g).τ₂ x)).trans <|
      (restrictScalarsIso_hom_apply f h N _).trans <|
      (mapAddEquiv_map (k := ((ModuleCat.restrictScalars f).map g).hom)
        (fun m ↦ (ModuleCat.restrictScalars.map_apply f g m).symm) x).trans
        (congrArg _ (restrictScalarsIso_hom_apply f h M x).symm)

/-- When `δ ∘ f = f ∘ η`, restriction of scalars along `f` carries the short complex
`0 → M → E_δ(M) → M → 0` to that of `η` and the restriction of `M`, naturally in `M`. The
comparison is `restrictScalarsIso` in the middle and the identity on both ends. -/
noncomputable def functorRestrictScalarsIso
    (h : ∀ r, (δ : Module.End R A) (f r) = f ((η : Module.End S B) r)) :
    (functor δ : ModuleCat.{v} A ⥤ _) ⋙ (ModuleCat.restrictScalars f).mapShortComplex ≅
      ModuleCat.restrictScalars f ⋙ functor η :=
  NatIso.ofComponents (fun M ↦ ShortComplex.isoMk (Iso.refl _) (restrictScalarsIso f h M)
    (Iso.refl _) ((Category.id_comp _).trans (map_f_comp_restrictScalarsIso_hom f h M).symm)
    ((restrictScalarsIso_hom_comp_g f h M).trans (Category.comp_id _).symm)) fun g ↦ by
      ext : 1
      · exact (Category.comp_id _).trans (Category.id_comp _).symm
      · exact restrictScalarsIso_hom_naturality f h g
      · exact (Category.comp_id _).trans (Category.id_comp _).symm

@[simp]
theorem functorRestrictScalarsIso_hom_app_τ₁ (M : ModuleCat.{v} A) :
    ((functorRestrictScalarsIso f h).hom.app M).τ₁ = 𝟙 _ :=
  (rfl)

@[simp]
theorem functorRestrictScalarsIso_hom_app_τ₂ (M : ModuleCat.{v} A) :
    ((functorRestrictScalarsIso f h).hom.app M).τ₂ = (restrictScalarsIso f h M).hom :=
  (rfl)

@[simp]
theorem functorRestrictScalarsIso_hom_app_τ₃ (M : ModuleCat.{v} A) :
    ((functorRestrictScalarsIso f h).hom.app M).τ₃ = 𝟙 _ :=
  (rfl)

@[simp]
theorem functorRestrictScalarsIso_inv_app_τ₁ (M : ModuleCat.{v} A) :
    ((functorRestrictScalarsIso f h).inv.app M).τ₁ = 𝟙 _ :=
  (rfl)

@[simp]
theorem functorRestrictScalarsIso_inv_app_τ₂ (M : ModuleCat.{v} A) :
    ((functorRestrictScalarsIso f h).inv.app M).τ₂ = (restrictScalarsIso f h M).inv :=
  (rfl)

@[simp]
theorem functorRestrictScalarsIso_inv_app_τ₃ (M : ModuleCat.{v} A) :
    ((functorRestrictScalarsIso f h).inv.app M).τ₃ = 𝟙 _ :=
  (rfl)

end TauCeti.DerivationExtension
