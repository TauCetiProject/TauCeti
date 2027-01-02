/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic

/-!
# Pullback of modules along equal morphisms and commutative squares

Morphisms of schemes along which modules are pulled back are often equal only propositionally,
for instance when they are composites written in two ways, and the comparison
`Scheme.Modules.pullbackCongr` between the pullbacks along equal morphisms then appears in
equations between composites of pullback comparisons. This file records coherences between
`Scheme.Modules.pullbackCongr`, the composition isomorphisms `Scheme.Modules.pullbackComp` and
the comparisons `Scheme.Modules.pullbackCompIsoOfCommSq` of commutative squares, in the forms
used to transport a compatibility of morphisms of modules from one presentation of the morphisms
of schemes to another. They are used to glue modules level by level along the levels of an open
cover of an adic thickening system. It also records the right unitality of the pullback
pseudofunctor solved for `Scheme.Modules.pullbackComp`, in the form used to compare it levelwise.

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.pullbackCompIsoOfEq`: the comparison `f^* g^* ≅ h^*` along a
  commutative triangle `f ≫ g = h`.
* `Scheme.Modules.pullback_map_pullbackCompIsoOfEq_hom_app_comp_pullbackCompIsoOfEq_hom_app`:
  the two ways of identifying `f^* g^* h^*` with the pullback along `f ≫ g ≫ h` agree.
* `AlgebraicGeometry.Scheme.Modules.pullbackComp_id_left_hom_app`: the composition isomorphism for
  `𝟙 X ≫ f` is the identity comparison `Scheme.Modules.pullbackId`, transported along
  `𝟙 X ≫ f = f`.
* `AlgebraicGeometry.Scheme.Modules.pullbackComp_id_inv`: the inverse form of
  `Scheme.Modules.pullbackComp_id_hom`, solving the left unitality comparison `a ≫ 𝟙 B = a` for the
  composition isomorphism.
* `AlgebraicGeometry.Scheme.Modules.pullbackCongr_hom_app_comp_pullbackComp_inv_app_comp_map_comp`:
  the two ways of pulling a morphism back around a commutative square agree.
* `AlgebraicGeometry.Scheme.Modules.pullback_map_pullbackCongr_hom_app_comp_comp_of_commSq` and
  `AlgebraicGeometry.Scheme.Modules.pullback_map_pullbackCongr_hom_app_comp_comp_of_comp_eq`:
  transport of a compatibility of morphisms of modules along equalities of morphisms of schemes.
* `AlgebraicGeometry.Scheme.Modules.pullback_map_comp_pullbackObjUnitIso`: pulling a morphism to
  the structure sheaf back in two steps is pulling it back along the composite, and
  `AlgebraicGeometry.Scheme.Modules.mono_pullback_map_comp_pullbackObjUnitIso`: injectivity of the
  pullback along the composite gives injectivity of the iterated pullback.
* `AlgebraicGeometry.Scheme.Modules.pullbackCongr_inv_app_comp_pullbackComp_inv_app_id` and
  `AlgebraicGeometry.Scheme.Modules.pullbackCongr_inv_app_comp_pullbackComp_inv_app_comp`: the
  unit and cocycle conditions for the identifications `f₁^* M ⟶ g^* f₂^* M` of factorizations
  `g ≫ f₂ = f₁`. For a morphism `f : Y ⟶ X` they make every pullback `f^* M` equivariant for the
  automorphisms of `Y` over `X`. The unit condition is natural in the target module
  (`pullbackCongr_inv_app_comp_pullbackComp_inv_app_map`).
* `AlgebraicGeometry.Scheme.Modules.pullbackCongr_hom_app_pullbackComp_inv_app_map_of_eq`: the
  composites of pullback comparisons along `A ≫ m ≫ p` do not depend on the bracketing.
* `AlgebraicGeometry.Scheme.Modules.pullbackCongr_inv_app_comp_eqToHom`: the inverse of
  `Scheme.Modules.pullbackCongr` cancels against the `eqToHom` between the same pullbacks.
-/

public section

open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry.Scheme.Modules

universe u

/-- The composition comparison `f^* g^* ≅ h^*` of pullback of modules along a commutative triangle
`f ≫ g = h`. -/
noncomputable def pullbackCompIsoOfEq {X Y Z : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z}
    (w : f ≫ g = h) : pullback g ⋙ pullback f ≅ pullback h :=
  pullbackComp f g ≪≫ pullbackCongr w

/-- The comparison `pullbackCompIsoOfEq` is `pullbackComp`, followed by `pullbackCongr`. -/
lemma pullbackCompIsoOfEq_def {X Y Z : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z}
    (w : f ≫ g = h) : pullbackCompIsoOfEq w = pullbackComp f g ≪≫ pullbackCongr w :=
  (rfl)

/-- The components of `pullbackCompIsoOfEq` are those of `pullbackComp`, followed by those of
`pullbackCongr`. -/
@[simp]
lemma pullbackCompIsoOfEq_hom_app {X Y Z : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z}
    (w : f ≫ g = h) (M : Z.Modules) :
    (pullbackCompIsoOfEq w).hom.app M =
      (pullbackComp f g).hom.app M ≫ (pullbackCongr w).hom.app M := (rfl)

/-- The inverse components of `pullbackCompIsoOfEq` are those of `pullbackCongr`, followed by those
of `pullbackComp`. -/
@[simp]
lemma pullbackCompIsoOfEq_inv_app {X Y Z : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z}
    (w : f ≫ g = h) (M : Z.Modules) :
    (pullbackCompIsoOfEq w).inv.app M =
      (pullbackCongr w).inv.app M ≫ (pullbackComp f g).inv.app M := (rfl)

/-- For the triangle `f ≫ g = f ≫ g`, the comparison `pullbackCompIsoOfEq` is `pullbackComp`. -/
@[simp]
lemma pullbackCompIsoOfEq_rfl {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    pullbackCompIsoOfEq (rfl : f ≫ g = f ≫ g) = pullbackComp f g := by
  simp [pullbackCompIsoOfEq_def, pullbackCongr]

/-- The two ways of identifying `f^* g^* h^* M` with the pullback of `M` along `f ≫ g ≫ h` agree. -/
@[reassoc]
lemma pullback_map_pullbackCompIsoOfEq_hom_app_comp_pullbackCompIsoOfEq_hom_app
    {X Y Z W : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ W} {fg : X ⟶ Z} {gh : Y ⟶ W} {l : X ⟶ W}
    (hfg : f ≫ g = fg) (hgh : g ≫ h = gh) (hl : f ≫ gh = l) (hl' : fg ≫ h = l) (M : W.Modules) :
    (pullback f).map ((pullbackCompIsoOfEq hgh).hom.app M) ≫ (pullbackCompIsoOfEq hl).hom.app M =
      (pullbackCompIsoOfEq hfg).hom.app ((pullback h).obj M) ≫
        (pullbackCompIsoOfEq hl').hom.app M := by
  subst hfg hgh hl
  rw [pullbackCompIsoOfEq_rfl, pullbackCompIsoOfEq_rfl, pullbackCompIsoOfEq_rfl,
    pullback_map_pullbackComp_hom_app_comp_pullbackComp_hom_app, pullbackCompIsoOfEq_hom_app]
  simp only [pullbackCongr, eqToIso.hom, eqToHom_app]

/-- Transposing a morphism after transport along `f = g` agrees with transporting its
adjunction transpose. -/
@[reassoc]
lemma unit_comp_pushforward_map_pullbackCongr_hom_app
    {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g) {M : Y.Modules} {N : X.Modules}
    (a : (pullback g).obj M ⟶ N) :
    (pullbackPushforwardAdjunction f).unit.app M ≫
        (pushforward f).map ((pullbackCongr h).hom.app M ≫ a) =
      (pullbackPushforwardAdjunction g).unit.app M ≫ (pushforward g).map a ≫
        (pushforwardCongr h).inv.app N := by
  have ht := pullbackPushforwardAdjunction_homEquiv_symm_comp_pushforwardCongr_hom_app h
    ((pullbackPushforwardAdjunction f).homEquiv M N ((pullbackCongr h).hom.app M ≫ a))
  rw [Equiv.symm_apply_apply, Iso.inv_hom_id_app_assoc] at ht
  have he := congrArg ((pullbackPushforwardAdjunction g).homEquiv M N) ht
  rw [Equiv.apply_symm_apply] at he
  simpa only [Adjunction.homEquiv_unit, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
    using congrArg (· ≫ (pushforwardCongr h).inv.app N) he

/-- The composition isomorphism of pullback for `𝟙 X ≫ f` is the identity comparison
`pullbackId X` on the pullback along `f`, transported along `𝟙 X ≫ f = f`: the right unitality of
the pullback pseudofunctor, solved for `pullbackComp`. -/
@[reassoc]
lemma pullbackComp_id_left_hom_app {X Y : Scheme.{u}} (f : X ⟶ Y) (M : Y.Modules) :
    (pullbackComp (𝟙 X) f).hom.app M =
      (pullbackId X).hom.app ((pullback f).obj M) ≫ eqToHom (by simp) := by
  rw [← cancel_epi ((pullbackComp (𝟙 X) f).inv.app M), pseudofunctor_right_unitality_app_assoc]
  simp

/-- A coherence of the composition isomorphisms of pullback around a commutative square
`lᵢ ≫ a' = a ≫ lⱼ` whose composites with morphisms `Lᵢ` and `Lⱼ` to `Y` are written as `Gᵢ` and
`Gⱼ`: pulling a morphism `r : Lⱼ^* M ⟶ N` back to `Aᵢ` along either side of the square gives the
same morphism. -/
lemma pullbackCongr_hom_app_comp_pullbackComp_inv_app_comp_map_comp
    {Aᵢ Aⱼ Bᵢ Bⱼ Y : Scheme.{u}} {a : Aᵢ ⟶ Aⱼ} {a' : Bᵢ ⟶ Bⱼ} {lᵢ : Aᵢ ⟶ Bᵢ} {lⱼ : Aⱼ ⟶ Bⱼ}
    {Lᵢ : Bᵢ ⟶ Y} {Lⱼ : Bⱼ ⟶ Y} {Gᵢ : Aᵢ ⟶ Y} {Gⱼ : Aⱼ ⟶ Y} (nat : lᵢ ≫ a' = a ≫ lⱼ)
    (v : a' ≫ Lⱼ = Lᵢ) (eᵢ : Gᵢ = lᵢ ≫ Lᵢ) (eⱼ : Gⱼ = lⱼ ≫ Lⱼ)
    {M : Y.Modules} {N : Bⱼ.Modules} (r : (pullback Lⱼ).obj M ⟶ N) :
    (pullbackCongr eᵢ).hom.app M ≫ (pullbackComp lᵢ Lᵢ).inv.app M ≫
        (pullback lᵢ).map ((pullbackCongr v).inv.app M ≫
          (pullbackComp a' Lⱼ).inv.app M ≫ (pullback a').map r) ≫
        (pullbackCompIsoOfCommSq ⟨nat⟩).hom.app N =
      (pullbackCongr (by rw [eᵢ, eⱼ, ← Category.assoc, ← nat, Category.assoc, v] :
          a ≫ Gⱼ = Gᵢ)).inv.app M ≫ (pullbackComp a Gⱼ).inv.app M ≫
        (pullback a).map ((pullbackCongr eⱼ).hom.app M ≫
          (pullbackComp lⱼ Lⱼ).inv.app M ≫ (pullback lⱼ).map r) := by
  -- Pullback along equal morphisms commutes with the composition isomorphisms.
  have key {A : Scheme.{u}} {p q : A ⟶ Bⱼ} (h : p = q) :
      (pullbackComp p Lⱼ).inv.app M ≫ (pullback p).map r ≫ (pullbackCongr h).hom.app N =
        eqToHom (by rw [h]) ≫ (pullbackComp q Lⱼ).inv.app M ≫ (pullback q).map r := by
    subst h
    simp [pullbackCongr]
  subst eᵢ eⱼ v
  simp only [pullbackCongr, eqToIso_refl, Iso.refl_hom, Iso.refl_inv, NatTrans.id_app,
    Category.id_comp, pullbackCompIsoOfCommSq_hom_app, Functor.map_comp, Category.assoc]
  rw [pullbackComp_inv_app_comp_pullback_map_pullbackComp_inv_app_assoc,
    pullbackComp_inv_app_comp_pullback_map_pullbackComp_inv_app_assoc,
    ← Functor.comp_map, ← Functor.comp_map,
    ← (pullbackComp lᵢ a').inv.naturality_assoc,
    ← (pullbackComp a lⱼ).inv.naturality, Iso.inv_hom_id_app_assoc]
  have := key nat
  simp only [pullbackCongr] at this
  rw [reassoc_of% this]
  simp

/-- Transport of a compatibility of morphisms of modules around a commutative square
`l ≫ b = a ≫ r` along equalities `a = a'` and `b = b'`: if pulling `τ` back along `a'` and
following it by `ρ₀` agrees with pulling `ρ₁` back along `l` and following it by `t`, then the same
holds after replacing `a'` and `b'` by `a` and `b`. -/
lemma pullback_map_pullbackCongr_hom_app_comp_comp_of_commSq {P₀ P₁ Q₀ Q₁ : Scheme.{u}}
    {l : P₀ ⟶ P₁} {r : Q₀ ⟶ Q₁} {a a' : P₀ ⟶ Q₀} {b b' : P₁ ⟶ Q₁} (ha : a = a') (hb : b = b')
    (w : l ≫ b = a ≫ r) {M₁ : Q₁.Modules} {M₀ : Q₀.Modules}
    {N₁ : P₁.Modules} {N₀ : P₀.Modules} (τ : (pullback r).obj M₁ ⟶ M₀)
    (ρ₁ : (pullback b').obj M₁ ⟶ N₁) (ρ₀ : (pullback a').obj M₀ ⟶ N₀)
    (t : (pullback l).obj N₁ ⟶ N₀)
    (h : (pullback a').map τ ≫ ρ₀ =
      (pullbackComp a' r).hom.app M₁ ≫
        (pullbackCongr (by rw [← ha, ← hb, w] : a' ≫ r = l ≫ b')).hom.app M₁ ≫
        (pullbackComp l b').inv.app M₁ ≫ (pullback l).map ρ₁ ≫ t) :
    (pullback l).map ((pullbackCongr hb).hom.app M₁ ≫ ρ₁) ≫ t =
      ((pullbackCompIsoOfCommSq ⟨w⟩).hom.app M₁ ≫ (pullback a).map τ) ≫
        (pullbackCongr ha).hom.app M₀ ≫ ρ₀ := by
  subst ha hb
  simp only [pullbackCompIsoOfCommSq_hom_app, Category.assoc, h, pullbackCongr, eqToIso_refl,
    Iso.refl_hom, NatTrans.id_app, Category.id_comp, Iso.inv_hom_id_app_assoc]
  simp

/-- Transport of a factorization `ρᵢ = (a^* ρⱼ) ≫ ψ` of morphisms out of pullbacks of `M` along
`ℓᵢ = a ≫ ℓⱼ` to morphisms `fⱼ = ℓⱼ` and `fᵢ = ℓᵢ` equal to them. -/
lemma pullback_map_pullbackCongr_hom_app_comp_comp_of_comp_eq {A B Y : Scheme.{u}} {a : A ⟶ B}
    {fⱼ ℓⱼ : B ⟶ Y} {fᵢ ℓᵢ : A ⟶ Y} (hⱼ : fⱼ = ℓⱼ) (hᵢ : fᵢ = ℓᵢ) (v : a ≫ ℓⱼ = ℓᵢ)
    {M : Y.Modules} {Nⱼ : B.Modules} {Nᵢ : A.Modules}
    (ρⱼ : (pullback ℓⱼ).obj M ⟶ Nⱼ) (ρᵢ : (pullback ℓᵢ).obj M ⟶ Nᵢ)
    (ψ : (pullback a).obj Nⱼ ⟶ Nᵢ)
    (h : ρᵢ = (pullbackCongr v).inv.app M ≫ (pullbackComp a ℓⱼ).inv.app M ≫
      (pullback a).map ρⱼ ≫ ψ) :
    (pullback a).map ((pullbackCongr hⱼ).hom.app M ≫ ρⱼ) ≫ ψ =
      (pullbackComp a fⱼ).hom.app M ≫
        (pullbackCongr (by rw [hⱼ, hᵢ, v] : a ≫ fⱼ = fᵢ)).hom.app M ≫
        (pullbackCongr hᵢ).hom.app M ≫ ρᵢ := by
  subst hⱼ hᵢ h
  simp [pullbackCongr]

/-- The inverse of `pullbackCongr` followed by the `eqToHom` between the same pullbacks is the
identity. -/
@[reassoc]
lemma pullbackCongr_inv_app_comp_eqToHom {X Y : Scheme.{u}} {f f' : X ⟶ Y} (p : f = f')
    (M : Y.Modules) (h : (pullback f).obj M = (pullback f').obj M) :
    (pullbackCongr p).inv.app M ≫ eqToHom h = 𝟙 _ := by
  subst p
  simp [pullbackCongr]

/-- The pullback along `f` of the pullback along `g` of a morphism `φ : M ⟶ 𝒪_Z`, each read as a
morphism to the structure sheaf, is the pullback of `φ` along `h = f ≫ g`, through the comparison of
iterated pullback along `f`, `g` with pullback along `h`. -/
@[reassoc]
theorem pullback_map_comp_pullbackObjUnitIso {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    {h : X ⟶ Z} (w : f ≫ g = h) {M : Z.Modules} (φ : M ⟶ 𝟙_ Z.Modules) :
    (pullback f).map ((pullback g).map φ ≫ (pullbackObjUnitIso g).hom) ≫
        (pullbackObjUnitIso f).hom =
      (pullbackComp f g ≪≫ pullbackCongr w).hom.app M ≫ (pullback h).map φ ≫
        (pullbackObjUnitIso h).hom := by
  subst w
  rw [Functor.map_comp, Category.assoc, ← pullbackObjUnitIso_comp, pullbackCongr_refl,
    Iso.trans_refl, ← NatTrans.naturality_assoc, Functor.comp_map, Iso.hom_inv_id_app_assoc]

/-- If the pullback of a morphism `φ : M ⟶ 𝒪_Z` along `h = f ≫ g` is a monomorphism, then so is the
pullback along `f` of the pullback of `φ` along `g`, each read as a morphism to the structure
sheaf. -/
theorem mono_pullback_map_comp_pullbackObjUnitIso {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    {h : X ⟶ Z} (w : f ≫ g = h) {M : Z.Modules} (φ : M ⟶ 𝟙_ Z.Modules)
    [Mono ((pullback h).map φ ≫ (pullbackObjUnitIso h).hom)] :
    Mono ((pullback f).map ((pullback g).map φ ≫ (pullbackObjUnitIso g).hom)) := by
  have : Mono ((pullback f).map ((pullback g).map φ ≫ (pullbackObjUnitIso g).hom) ≫
      (pullbackObjUnitIso f).hom) := by
    rw [pullback_map_comp_pullbackObjUnitIso f g w]
    infer_instance
  exact mono_of_mono _ (pullbackObjUnitIso f).hom

section CompEq

variable {X Y₁ Y₂ Y₃ : Scheme.{u}} {f₁ : Y₁ ⟶ X} {f₂ : Y₂ ⟶ X} {f₃ : Y₃ ⟶ X}

/-- **The unit condition** for the identifications `f₁^* M ⟶ g^* f₂^* M` of a factorization
`g ≫ f₂ = f₁` through `(g ≫ f₂)^* M`: along the identity it is the inverse of the identity
comparison `pullbackId`. -/
@[reassoc]
lemma pullbackCongr_inv_app_comp_pullbackComp_inv_app_id (M : X.Modules) :
    (pullbackCongr (Category.id_comp f₁)).inv.app M ≫ (pullbackComp (𝟙 Y₁) f₁).inv.app M =
      (pullbackId Y₁).inv.app ((pullback f₁).obj M) := by
  rw [← cancel_mono ((pullbackId Y₁).hom.app ((pullback f₁).obj M)), Category.assoc,
    pseudofunctor_right_unitality_app]
  simp [pullbackCongr]

/-- The inverse composition comparison for `a ≫ 𝟙 B`, transported along `a ≫ 𝟙 B = a`, is the
pullback along `a` of the inverse identity comparison `(pullbackId B).inv`. -/
@[reassoc]
lemma pullbackComp_id_inv {A B : Scheme.{u}} (a : A ⟶ B) (M : B.Modules) :
    (pullbackCongr (Category.comp_id a)).inv.app M ≫
        (pullbackComp a (𝟙 B)).inv.app M =
      (pullback a).map ((pullbackId B).inv.app M) := by
  simpa only [IsIso.inv_comp, ← Functor.map_inv, NatIso.inv_hom_app] using
    IsIso.inv_eq_inv.mpr (pullbackComp_id_hom a M)

/-- Naturality of the unit condition for the pullback identity comparison in the target
module, for a pullback along any morphism `g : Y ⟶ X`. -/
@[reassoc]
lemma pullbackCongr_inv_app_comp_pullbackComp_inv_app_map {X Y : Scheme.{u}} {g : Y ⟶ X}
    {M : X.Modules} {N : Y.Modules} (f : (pullback g).obj M ⟶ N) :
    (pullbackCongr (Category.id_comp g)).inv.app M ≫
        (pullbackComp (𝟙 Y) g).inv.app M ≫ (pullback (𝟙 Y)).map f =
      f ≫ (pullbackId Y).inv.app N := by
  rw [← Category.assoc,
    Scheme.Modules.pullbackCongr_inv_app_comp_pullbackComp_inv_app_id (f₁ := g) M]
  simpa only [CategoryTheory.Functor.id_map] using
    ((Scheme.Modules.pullbackId Y).inv.naturality f).symm

/-- **The cocycle condition** for the identifications `f₁^* M ⟶ g^* f₂^* M` of a factorization
`g ≫ f₂ = f₁` through `(g ≫ f₂)^* M`: for factorizations `g ≫ f₂ = f₁` and `h ≫ f₃ = f₂`, the
identification of the composite factorization `(g ≫ h) ≫ f₃ = f₁` is the identification for `g`
followed by the pullback along `g` of the identification for `h`, read through
`g^* h^* ≅ (g ≫ h)^*`. For an endomorphism `g` of a scheme `Y` over `X` these make every pullback
`f^* M` equivariant for the automorphisms of `Y` over `X`. -/
@[reassoc]
lemma pullbackCongr_inv_app_comp_pullbackComp_inv_app_comp {g : Y₁ ⟶ Y₂} {h : Y₂ ⟶ Y₃}
    (hg : g ≫ f₂ = f₁) (hh : h ≫ f₃ = f₂) (M : X.Modules) :
    (pullbackCongr (by rw [Category.assoc, hh, hg] : (g ≫ h) ≫ f₃ = f₁)).inv.app M ≫
        (pullbackComp (g ≫ h) f₃).inv.app M =
      (pullbackCongr hg).inv.app M ≫ (pullbackComp g f₂).inv.app M ≫
        (pullback g).map ((pullbackCongr hh).inv.app M ≫ (pullbackComp h f₃).inv.app M) ≫
          (pullbackComp g h).hom.app ((pullback f₃).obj M) := by
  subst hg hh
  simp only [pullbackCongr, eqToIso_refl, Iso.refl_inv, NatTrans.id_app, Category.id_comp]
  rw [pullbackComp_inv_app_comp_pullback_map_pullbackComp_inv_app_assoc, Iso.inv_hom_id_app]
  simp

variable {T P₁ P₂ P₃ : Scheme.{u}}

/-- Composing comparisons of pullbacks along `A ≫ m ≫ p`, bracketed as `(A ≫ m) ≫ p` or as
`A ≫ b` for `b = m ≫ p`, gives the same result. This is the associativity of the composites
underlying `Scheme.Modules.pullbackObjIsoOfEqComp`, for morphisms `u` and `v` that need not be
isomorphisms. -/
@[reassoc]
theorem pullbackCongr_hom_app_pullbackComp_inv_app_map_of_eq {A : T ⟶ P₁} {m : P₁ ⟶ P₂}
    {p : P₂ ⟶ P₃} {b : P₁ ⟶ P₃} (hb : b = m ≫ p) {c : T ⟶ P₃}
    (H : c = A ≫ b) (H' : c = (A ≫ m) ≫ p) (O : P₃.Modules) {O₂ : P₂.Modules} {O₁ : P₁.Modules}
    (u : (pullback p).obj O ⟶ O₂) (v : (pullback m).obj O₂ ⟶ O₁) :
    (pullbackCongr H').hom.app O ≫ (pullbackComp (A ≫ m) p).inv.app O ≫
        (pullback (A ≫ m)).map u ≫ (pullbackComp A m).inv.app O₂ ≫ (pullback A).map v =
      (pullbackCongr H).hom.app O ≫ (pullbackComp A b).inv.app O ≫
        (pullback A).map ((pullbackCongr hb).hom.app O ≫ (pullbackComp m p).inv.app O ≫
          (pullback m).map u ≫ v) := by
  subst hb H
  rw [pullbackCongr_refl, pullbackCongr_refl, Iso.refl_hom, NatTrans.id_app, Category.id_comp,
    Iso.refl_hom, NatTrans.id_app, Category.id_comp, Functor.map_comp, Functor.map_comp,
    pullbackComp_inv_app_comp_pullback_map_pullbackComp_inv_app_assoc]
  simp only [pullbackCongr, eqToIso.hom, eqToHom_app]
  rw [← Functor.comp_map, ← NatTrans.naturality_assoc]

end CompEq

end AlgebraicGeometry.Scheme.Modules
