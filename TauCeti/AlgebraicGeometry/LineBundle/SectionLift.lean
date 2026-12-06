/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections

/-!
# Lifts of a morphism of schemes to global sections

Let `f : X' ⟶ X` be a morphism of schemes, `M` a sheaf of modules on `X` and `M'` one on `X'`. A map
`Φ : Γ(X, M) → Γ(X', M')` is a *lift of `f`* if it is pull-back of sections along `f` followed by an
isomorphism `f^* M ≅ M'`. For line bundles `L` and `L'` this is how a morphism acts on sections
when `L'` is only known to be isomorphic to `f^* L`: lifts of a translation of a group scheme to
the sections of a line bundle are the action of its theta group.

A lift is additive and semilinear over pull-back of global functions, so it is linear over a
common base ring. Lifts compose. For line bundles, a lift from `L` to `L'` exists exactly when the
class of `L'` is the pull-back of the class of `L`, and a lift along a quasi-compact
scheme-theoretically dominant morphism is injective, because pull-back of sections of a line
bundle along such a morphism is
(`AlgebraicGeometry.Scheme.Hom.pullbackSections_injective_of_isSchemeTheoreticallyDominant`).

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.IsSectionLift`: `f.IsSectionLift M M' Φ` says that `Φ` is pull-back
  of global sections along `f` followed by an isomorphism `f^* M ≅ M'`.
* `AlgebraicGeometry.Scheme.Hom.IsSectionLift.linearMap`: a lift of a morphism over `Spec R` as an
  `R`-linear map.

## Main results

* `AlgebraicGeometry.Scheme.Hom.isSectionLift_id`,
  `AlgebraicGeometry.Scheme.Hom.IsSectionLift.comp`: the identity map is a lift of the identity
  morphism, and lifts compose.
* `AlgebraicGeometry.Scheme.Hom.IsSectionLift.map_smul`,
  `AlgebraicGeometry.Scheme.Hom.IsSectionLift.map_base_smul`: a lift of `f` is semilinear over
  `f.appTop`, and linear over `R` when `f` is a morphism over `Spec R`.
* `AlgebraicGeometry.Scheme.Hom.IsSectionLift.injective`: a lift along a quasi-compact
  scheme-theoretically dominant morphism, from an invertible sheaf, is injective.
* `TauCeti.AlgebraicGeometry.exists_isSectionLift_iff`: a lift of `f` from a line bundle `L` to a
  line bundle `L'` exists exactly when `[L'] = f^* [L]`.
* `TauCeti.AlgebraicGeometry.exists_linearMap_isSectionLift_iff`: for `f` over `Spec R`, an
  `R`-linear lift exists under the same condition.

## References

* D. Mumford, *On the equations defining abelian varieties I*, Invent. Math. 1 (1966), §1, for
  lifts of translations to the sections of a line bundle.
* Compare `New.Variety.IsSectionLift`, `New.Variety.exists_isSectionLift`,
  `New.Variety.IsSectionLift.picClass_eq`, `New.Variety.IsSectionLift.injective` and
  `New.Variety.IsSectionLift.comp` (`Lib/Shimura/ThetaGroup`, in the folder `grh` of
  https://github.com/lsernau/grh-lean, commit 72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0,
  Copyright 2026 Anthropic, PBC), cited for lifts of a morphism to sections of line bundles.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-! ### Lifts of a morphism to global sections -/

variable {X X' X'' : Scheme.{u}}

/-- **A lift of a morphism to global sections.** For a morphism `f : X' ⟶ X` of schemes and
sheaves of modules `M` on `X` and `M'` on `X'`, a map `Φ : Γ(X, M) → Γ(X', M')` is a lift of `f` if
it is pull-back of sections along `f` followed by an isomorphism `f^* M ≅ M'`. -/
def IsSectionLift (f : X' ⟶ X) (M : X.Modules) (M' : X'.Modules) (Φ : Γ(M, ⊤) → Γ(M', ⊤)) :
    Prop :=
  ∃ e : (Scheme.Modules.pullback f).obj M ≅ M',
    ∀ s, Φ s = e.hom.app ⊤ (f.pullbackSectionsLE M ⊤ ⊤ f.preimage_top.ge s)

/-- A map is a lift of `f` exactly when it is pull-back of sections along `f` followed by an
isomorphism `f^* M ≅ M'`. -/
theorem isSectionLift_iff {f : X' ⟶ X} {M : X.Modules} {M' : X'.Modules}
    {Φ : Γ(M, ⊤) → Γ(M', ⊤)} :
    f.IsSectionLift M M' Φ ↔ ∃ e : (Scheme.Modules.pullback f).obj M ≅ M',
      ∀ s, Φ s = e.hom.app ⊤ (f.pullbackSectionsLE M ⊤ ⊤ f.preimage_top.ge s) :=
  Iff.rfl

/-- Pull-back of sections along `f` followed by an isomorphism `f^* M ≅ M'` is a lift of `f`. -/
theorem isSectionLift_of_iso (f : X' ⟶ X) {M : X.Modules} {M' : X'.Modules}
    (e : (Scheme.Modules.pullback f).obj M ≅ M') :
    f.IsSectionLift M M'
      fun s ↦ e.hom.app ⊤ (f.pullbackSectionsLE M ⊤ ⊤ f.preimage_top.ge s) :=
  ⟨e, fun _ ↦ rfl⟩

/-- The identity map of the global sections of `M` is a lift of the identity morphism. -/
theorem isSectionLift_id (M : X.Modules) : IsSectionLift (𝟙 X) M M id :=
  ⟨(Scheme.Modules.pullbackId X).app M, fun s ↦ by
    rw [pullbackSectionsLE_top]
    exact (pullbackSections_id M ⊤ s).symm⟩

namespace IsSectionLift

variable {f : X' ⟶ X} {M : X.Modules} {M' : X'.Modules} {Φ : Γ(M, ⊤) → Γ(M', ⊤)}

/-- **Lifts compose.** A lift of `f` followed by a lift of `g` is a lift of `g ≫ f`. -/
theorem comp {g : X'' ⟶ X'} {M'' : X''.Modules} {Ψ : Γ(M', ⊤) → Γ(M'', ⊤)}
    (hΦ : f.IsSectionLift M M' Φ) (hΨ : g.IsSectionLift M' M'' Ψ) :
    (g ≫ f).IsSectionLift M M'' (Ψ ∘ Φ) := by
  obtain ⟨e, he⟩ := hΦ
  obtain ⟨e', he'⟩ := hΨ
  obtain ⟨d, hd⟩ := exists_pullbackIso_comp_of_pullback f M ⊤ g ⊤ f.preimage_top.ge e id Φ
    (fun s ↦ (he s).symm) g.preimage_top.ge
  refine ⟨d ≪≫ e', fun s ↦ ?_⟩
  rw [Function.comp_apply, he', ← hd, Iso.trans_hom, Scheme.Modules.Hom.comp_app,
    ConcreteCategory.comp_apply, id_eq]

/-- A lift of a morphism is additive. -/
theorem map_add (hΦ : f.IsSectionLift M M' Φ) (s t : Γ(M, ⊤)) : Φ (s + t) = Φ s + Φ t := by
  obtain ⟨e, he⟩ := hΦ
  rw [he, he, he, _root_.map_add, _root_.map_add]

/-- A lift of a morphism maps the zero section to the zero section. -/
theorem map_zero (hΦ : f.IsSectionLift M M' Φ) : Φ 0 = 0 := by
  obtain ⟨e, he⟩ := hΦ
  rw [he, _root_.map_zero, _root_.map_zero]

/-- A lift of `f` is semilinear over pull-back of global functions along `f`. -/
theorem map_smul (hΦ : f.IsSectionLift M M' Φ) (r : Γ(X, ⊤)) (s : Γ(M, ⊤)) :
    Φ (r • s) = f.appTop r • Φ s := by
  obtain ⟨e, he⟩ := hΦ
  rw [he, he, map_smulₛₗ, Scheme.Modules.Hom.app_smul]
  exact congrArg (fun ψ : Γ(X, ⊤) ⟶ Γ(X', ⊤) ↦ ψ r • _) f.appLE_eq_app

/-- **A lift along a quasi-compact scheme-theoretically dominant morphism is injective.** A lift
of a quasi-compact scheme-theoretically dominant morphism `f`, from an invertible sheaf, is
injective. -/
theorem injective [QuasiCompact f] [IsSchemeTheoreticallyDominant f]
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M]
    (hΦ : f.IsSectionLift M M' Φ) : Function.Injective Φ := by
  obtain ⟨e, he⟩ := hΦ
  intro s t hst
  rw [he, he] at hst
  have h := (ConcreteCategory.bijective_of_isIso (e.hom.app ⊤)).1 hst
  rw [pullbackSectionsLE_top, pullbackSectionsLE_top] at h
  exact f.pullbackSections_injective_of_isSchemeTheoreticallyDominant M ⊤ h

section Base

open Scheme.Modules

variable {R : Type u} [CommRing R] [X.Over (Spec (.of R))] [X'.Over (Spec (.of R))]
  [f.IsOver (Spec (.of R))]

/-- A lift of a morphism over `Spec R` is linear over `R`. -/
theorem map_base_smul (hΦ : f.IsSectionLift M M' Φ) (r : R) (s : Γ(M, ⊤)) :
    Φ (r • s) = r • Φ s := by
  have hr : f.appTop (baseRingToGlobalSections R X r) = baseRingToGlobalSections R X' r := by
    rw [baseRingToGlobalSections_apply, baseRingToGlobalSections_apply,
      ← CommRingCat.comp_apply, ← comp_appTop, HomIsOver.comp_over]
  rw [base_smul_globalSections, hΦ.map_smul, hr, base_smul_globalSections]

variable (R) in
/-- A lift of a morphism over `Spec R`, as an `R`-linear map of global sections. -/
def linearMap (hΦ : f.IsSectionLift M M' Φ) : Γ(M, ⊤) →ₗ[R] Γ(M', ⊤) where
  toFun := Φ
  map_add' := hΦ.map_add
  map_smul' := hΦ.map_base_smul

/-- The linear map of a lift is the lift. -/
@[simp]
theorem coe_linearMap (hΦ : f.IsSectionLift M M' Φ) : ⇑(hΦ.linearMap R) = Φ :=
  (rfl)

end Base

end IsSectionLift

end AlgebraicGeometry.Scheme.Hom

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

variable {X X' : Scheme.{u}} {f : X' ⟶ X} {L : InvertibleSheaf X} {L' : InvertibleSheaf X'}

/-- If a lift of `f` from a line bundle `L` to a line bundle `L'` exists, the class of `L'` is the
pull-back along `f` of the class of `L`. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.IsSectionLift.mk_eq_pullback_mk
    {Φ : Γ(L.obj, ⊤) → Γ(L'.obj, ⊤)} (hΦ : f.IsSectionLift L.obj L'.obj Φ) :
    LineBundleClass.mk L' = LineBundleClass.pullback f (LineBundleClass.mk L) := by
  obtain ⟨e, -⟩ := hΦ
  rw [LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff]
  exact ⟨e.symm⟩

/-- **Existence of lifts.** A lift of `f` from a line bundle `L` to a line bundle `L'` exists
exactly when the class of `L'` is the pull-back along `f` of the class of `L`. -/
theorem exists_isSectionLift_iff :
    (∃ Φ : Γ(L.obj, ⊤) → Γ(L'.obj, ⊤), f.IsSectionLift L.obj L'.obj Φ) ↔
      LineBundleClass.mk L' = LineBundleClass.pullback f (LineBundleClass.mk L) := by
  refine ⟨fun ⟨_, hΦ⟩ ↦ hΦ.mk_eq_pullback_mk, fun h ↦ ?_⟩
  rw [LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff] at h
  obtain ⟨e⟩ := h
  exact ⟨_, f.isSectionLift_of_iso e.symm⟩

/-- **Existence of linear lifts.** For a morphism `f` over `Spec R`, an `R`-linear lift of `f` from
a line bundle `L` to a line bundle `L'` exists exactly when the class of `L'` is the pull-back
along `f` of the class of `L`. -/
theorem exists_linearMap_isSectionLift_iff {R : Type u} [CommRing R] [X.Over (Spec (.of R))]
    [X'.Over (Spec (.of R))] [f.IsOver (Spec (.of R))] :
    (∃ Φ : Γ(L.obj, ⊤) →ₗ[R] Γ(L'.obj, ⊤), f.IsSectionLift L.obj L'.obj Φ) ↔
      LineBundleClass.mk L' = LineBundleClass.pullback f (LineBundleClass.mk L) :=
  ⟨fun ⟨_, hΦ⟩ ↦ hΦ.mk_eq_pullback_mk,
    fun h ↦ (exists_isSectionLift_iff.mpr h).elim fun _ hΦ ↦ ⟨hΦ.linearMap R, hΦ⟩⟩

end TauCeti.AlgebraicGeometry
