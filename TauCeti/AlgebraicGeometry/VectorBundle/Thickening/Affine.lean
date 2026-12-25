/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
public import TauCeti.AlgebraicGeometry.VectorBundle.Quasicoherent
import TauCeti.Algebra.Module.Projective.Lift
import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat
import TauCeti.AlgebraicGeometry.Modules.Pullback.GlobalSections
import TauCeti.AlgebraicGeometry.Modules.Stalk.Iso
import TauCeti.AlgebraicGeometry.Morphisms.Thickening
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.Stalk
import TauCeti.RingTheory.AdicCompletion.Nilpotent

/-!
# Lifting vector bundles and their morphisms along nilpotent thickenings

Let `i : X ⟶ S` be a closed immersion. When `S` is affine, a finite locally free sheaf `E` on `S`
corresponds to a finite projective module, so every morphism `i^* E ⟶ i^* M` to the restriction of
a quasi-coherent sheaf `M` lifts to a morphism `E ⟶ M`. If moreover the ideal sheaf of `i` is
nilpotent, every finite locally free sheaf on `X` lifts to `S`.

Isomorphisms need no affineness. If the ideal sheaf of `i` is nilpotent, a morphism `M ⟶ N` of
`𝒪_S`-modules with `N` finite locally free is an isomorphism as soon as its restriction to `X` is.
On the stalks this is Nakayama's lemma for a nilpotent ideal, so `M` can be arbitrary. Hence, for
`S` affine, isomorphisms between the restrictions of two bundles lift to isomorphisms.

## Main results

* `AlgebraicGeometry.Scheme.Modules.pullback_map_surjective_of_isClosedImmersion`: morphisms out of
  a finite locally free sheaf lift along a closed immersion into an affine scheme.
* `AlgebraicGeometry.Scheme.Modules.isIso_pullback_map_iff_of_isNilpotent_ker`: isomorphisms onto a
  finite locally free sheaf are detected on a nilpotent closed subscheme.
* `AlgebraicGeometry.Scheme.Modules.pullback_mapIso_surjective_of_isNilpotent_ker`: isomorphisms
  between finite locally free sheaves lift along affine nilpotent thickenings.
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.exists_lift_of_isNilpotent_ker`: finite locally
  free sheaves lift along affine nilpotent thickenings.

## References

* [Stacks Project, Lemma 15.13.1](https://stacks.math.columbia.edu/tag/0D4A), lifting finite
  projective modules.
-/

public section

open CategoryTheory AlgebraicGeometry
open TauCeti TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X S : Scheme.{u}}

/-- A closed immersion `i` into an affine scheme `S` is `Spec (Γ(S) ⧸ I) ⟶ Spec Γ(S)` up to
isomorphism, where the ideal `I` is nilpotent if the ideal sheaf of `i` is. -/
private theorem exists_eq_hom_comp_specMap_comp_inv (i : X ⟶ S) [IsAffine S]
    [IsClosedImmersion i] :
    ∃ (I : Ideal Γ(S, ⊤)) (e : X ≅ Spec (.of (Γ(S, ⊤) ⧸ I))),
      e.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ S.isoSpec.inv = i ∧
        (IsNilpotent i.ker → IsNilpotent I) := by
  have : IsClosedImmersion (i ≫ S.isoSpec.hom) := inferInstance
  obtain ⟨I, e, he⟩ := IsClosedImmersion.Spec_iff.mp this
  refine ⟨I, e, by rw [← Category.assoc, ← he, Category.assoc, Iso.hom_inv_id, Category.comp_id],
    fun hnil ↦ ?_⟩
  obtain ⟨n, hn⟩ := IdealSheafData.isNilpotent_ideal
    (IdealSheafData.isNilpotent_ker_of_isPullback
      (i' := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) (g := e.inv)
      (f := S.isoSpec.inv) i (IsPullback.of_vert_isIso
        ⟨by rw [Iso.comp_inv_eq, Category.assoc, he, Iso.inv_hom_id_assoc]⟩) hnil)
    ⟨⊤, isAffineOpen_top _⟩
  rw [Hom.ker_Spec_map_ideal_top, CommRingCat.hom_ofHom, Ideal.mk_ker, ← Ideal.map_pow] at hn
  exact ⟨n, (Ideal.map_eq_bot_iff_of_injective
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso _).inv).1).mp hn⟩

/-- `pullback_map_surjective_of_isClosedImmersion` for the closed immersion `Spec B ⟶ Spec A` of a
surjective ring map. The module `Γ(E)` is projective, and `Γ(M) → Γ(i^* M)` is surjective. -/
private theorem pullback_specMap_map_surjective {A B : CommRingCat.{u}} {φ : A ⟶ B}
    (hφ : Function.Surjective φ.hom) {E M : (Spec A).Modules}
    (hE : isFiniteLocallyFree (Spec A) E) [M.IsQuasicoherent] :
    Function.Surjective ((pullback (Spec.map φ)).map : (E ⟶ M) → _) := by
  intro e
  have := E.isQuasicoherent_of_isFiniteLocallyFree hE
  have : Projective (moduleSpecΓFunctor.obj E) :=
    have h := (FiniteLocallyFreeSheaf.finite_projective_moduleSpecΓ ⟨E, hE⟩).2
    (IsProjective.iff_projective (moduleSpecΓFunctor.obj E)).mp h
  let u (N : (Spec A).Modules) := φ.moduleSpecΓPullbackAdjoint (𝟙 ((pullback (Spec.map φ)).obj N))
  have : Epi (u M) := (ModuleCat.epi_iff_surjective _).mpr fun y ↦ by
    obtain ⟨x, hx⟩ := CommRingCat.Hom.moduleSpecΓFunctor_map_unit_surjective hφ M y
    exact ⟨x, (φ.moduleSpecΓPullbackAdjoint_apply _ x).trans
      (congr($(moduleSpecΓFunctor.map_id _) _).trans hx)⟩
  obtain ⟨f, hf⟩ := (moduleSpecΓFunctor_map_bijective E M).2 (Projective.factorThru
    (u E ≫ (ModuleCat.restrictScalars φ.hom).map (moduleSpecΓFunctor.map e)) (u M))
  refine ⟨f, ?_⟩
  simpa using (φ.moduleSpecΓPullbackAdjoint_naturality_iff (𝟙 _) (𝟙 _) f e).mp
    (by rw [hf, Projective.factorThru_comp])

/-- **Morphisms out of a vector bundle lift along closed immersions of affine schemes.** Let
`i : X ⟶ S` be a closed immersion with `S` affine, `E` a finite locally free sheaf and `M` a
quasi-coherent sheaf on `S`. Every morphism `i^* E ⟶ i^* M` is the restriction of a morphism
`E ⟶ M`. -/
theorem pullback_map_surjective_of_isClosedImmersion (i : X ⟶ S) [IsAffine S]
    [IsClosedImmersion i] {E M : S.Modules} (hE : isFiniteLocallyFree S E) [M.IsQuasicoherent] :
    Function.Surjective ((pullback i).map : (E ⟶ M) → _) := by
  obtain ⟨I, e, rfl, -⟩ := exists_eq_hom_comp_specMap_comp_inv i
  let α := Functor.isoWhiskerRight (pullbackComp
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) S.isoSpec.inv) (pullback e.hom) ≪≫
    pullbackComp _ _
  intro f
  obtain ⟨f₁, h₁⟩ := (pullback e.hom).map_surjective (α.hom.app E ≫ f ≫ α.inv.app M)
  obtain ⟨f₂, rfl⟩ := pullback_specMap_map_surjective (φ := CommRingCat.ofHom (Ideal.Quotient.mk I))
    Ideal.Quotient.mk_surjective (isFiniteLocallyFree_pullback S.isoSpec.inv hE) f₁
  obtain ⟨g, rfl⟩ := (pullback S.isoSpec.inv).map_surjective f₂
  refine ⟨g, ?_⟩
  rw [← NatIso.naturality_1 α, Functor.comp_map, Functor.comp_map, h₁]
  simp

/-- **Isomorphisms onto a vector bundle are detected on a nilpotent closed subscheme.** Let
`i : X ⟶ S` be a closed immersion with nilpotent ideal sheaf, `N` a finite locally free sheaf on
`S` and `M` any `𝒪_S`-module. A morphism `φ : M ⟶ N` is an isomorphism exactly when its restriction
to `X` is. -/
theorem isIso_pullback_map_iff_of_isNilpotent_ker (i : X ⟶ S) [IsClosedImmersion i]
    (hnil : IsNilpotent i.ker) {M N : S.Modules} (hN : isFiniteLocallyFree S N) (φ : M ⟶ N) :
    IsIso ((pullback i).map φ) ↔ IsIso φ := by
  refine ⟨fun h ↦ (Hom.isIso_iff_forall_bijective_stalkₗ φ).mpr fun s ↦ ?_, fun _ ↦ inferInstance⟩
  have := isThickening_of_isNilpotent_ker i hnil
  obtain ⟨x, rfl⟩ := i.surjective s
  let : Algebra (S.presheaf.stalk (i x)) (X.presheaf.stalk x) :=
    TauCeti.SheafOfModules.stalkAlgebra i.toRingCatSheafHom x
  have halg : algebraMap (S.presheaf.stalk (i x)) (X.presheaf.stalk x) = (i.stalkMap x).hom :=
    congrArg CommRingCat.Hom.hom (i.ringStalkMap_toRingCatSheafHom x)
  have : Module.Projective (S.presheaf.stalk (i x)) (N.presheaf.stalk (i x)) :=
    FiniteLocallyFreeSheaf.projective_stalk ⟨N, hN⟩ (i x)
  refine LinearMap.bijective_of_baseChange_bijective (S := X.presheaf.stalk x)
    (halg ▸ i.stalkMap_surjective x) ?_ (φ.stalkₗ (i x)) ?_
  · obtain ⟨n, hn⟩ := hnil
    refine ⟨n, ?_⟩
    rw [halg, Hom.ker_stalkMap_of_isClosedImmersion, ← IdealSheafData.stalkIdeal_pow, hn]
    simp
  · -- The base change of the stalk map of `φ` at `i x` is the stalk map of `i^* φ` at `x`.
    have hx := (Hom.isIso_iff_forall_bijective_stalkₗ _).mp h x
    have hnat := congr(⇑$(TauCeti.SheafOfModules.pullbackStalkEquiv_naturality
      i.toRingCatSheafHom M x φ))
    rw [Hom.stalkₗ_eq_stalkMapCommRing] at hx ⊢
    rw [LinearMap.coe_comp, LinearMap.coe_comp] at hnat
    exact (Function.Bijective.of_comp_iff'
      (TauCeti.SheafOfModules.pullbackStalkEquiv i.toRingCatSheafHom N x).bijective _).mp
        ((congrArg Function.Bijective hnat).mpr (Function.Bijective.comp hx
          (TauCeti.SheafOfModules.pullbackStalkEquiv i.toRingCatSheafHom M x).bijective))

/-- **Isomorphisms of vector bundles lift along affine nilpotent thickenings.** For a closed
immersion `i : X ⟶ S` with nilpotent ideal sheaf and `S` affine, every isomorphism between the
restrictions to `X` of two finite locally free sheaves on `S` is the restriction of an
isomorphism. -/
theorem pullback_mapIso_surjective_of_isNilpotent_ker (i : X ⟶ S) [IsAffine S]
    [IsClosedImmersion i] (hnil : IsNilpotent i.ker) {M N : S.Modules}
    (hM : isFiniteLocallyFree S M) (hN : isFiniteLocallyFree S N) :
    Function.Surjective ((pullback i).mapIso : (M ≅ N) → _) := by
  intro e
  have := N.isQuasicoherent_of_isFiniteLocallyFree hN
  obtain ⟨φ, hφ⟩ := pullback_map_surjective_of_isClosedImmersion i hM e.hom
  have := (isIso_pullback_map_iff_of_isNilpotent_ker i hnil hN φ).mp (hφ ▸ inferInstance)
  exact ⟨asIso φ, Iso.ext hφ⟩

end AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

open Scheme.Modules (isFiniteLocallyFree_pullback isIso_fromTildeΓ_of_isQuasicoherent
  exists_eq_hom_comp_specMap_comp_inv)

/-- `exists_lift_of_isNilpotent_ker` for the closed immersion `Spec (A ⧸ I) ⟶ Spec A` of a
nilpotent ideal, by lifting the finite projective module of global sections. -/
private theorem exists_lift_specMap_quotientMk {A : CommRingCat.{u}} {I : Ideal A}
    (hI : IsNilpotent I) (E : FiniteLocallyFreeSheaf (Spec (.of (A ⧸ I)))) :
    ∃ F : FiniteLocallyFreeSheaf (Spec A), Nonempty ((Scheme.Modules.pullback
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))).obj F.obj ≅ E.obj) := by
  obtain ⟨n, hn⟩ := hI
  have : IsAdicComplete I A := isAdicComplete_of_pow_smul_eq_bot (k := n) (by simp [hn])
  obtain ⟨_, _⟩ := E.finite_projective_moduleSpecΓ
  let Y := moduleSpecΓFunctor.obj E.obj
  let : Module A Y := Module.compHom Y (Ideal.Quotient.mk I)
  have : IsScalarTower A (A ⧸ I) Y := .of_algebraMap_smul fun _ _ ↦ rfl
  obtain ⟨P, _, _, _, _, f, hf⟩ := exists_finite_projective_lift I Y
  have hb := (IsBaseChange.quotient_iff I f).mpr hf
  have := E.obj.isQuasicoherent_of_isFiniteLocallyFree E.property
  exact ⟨⟨tilde (.of A P), (isFiniteLocallyFree_tilde_iff _).mpr ⟨‹_›, ‹_›⟩⟩,
    ⟨(tildeFunctorCompPullbackIso _).app (.of A P) ≪≫
      (tilde.functor _).mapIso hb.equiv.toModuleIso ≪≫
        @asIso _ _ _ _ _ (isIso_fromTildeΓ_of_isQuasicoherent E.obj)⟩⟩

/-- **Vector bundles lift along affine nilpotent thickenings.** For a closed immersion
`i : X ⟶ S` with nilpotent ideal sheaf and `S` affine, every finite locally free sheaf on `X` is
the restriction of one on `S`. -/
theorem exists_lift_of_isNilpotent_ker {X S : Scheme.{u}} (i : X ⟶ S) [IsAffine S]
    [IsClosedImmersion i] (hnil : IsNilpotent i.ker) (E : FiniteLocallyFreeSheaf X) :
    ∃ F : FiniteLocallyFreeSheaf S,
      Nonempty ((Scheme.Modules.pullback i).obj F.obj ≅ E.obj) := by
  obtain ⟨I, e, rfl, hI⟩ := exists_eq_hom_comp_specMap_comp_inv i
  obtain ⟨F, ⟨a⟩⟩ := exists_lift_specMap_quotientMk (hI hnil)
    ⟨_, isFiniteLocallyFree_pullback e.inv E.property⟩
  refine ⟨⟨_, isFiniteLocallyFree_pullback S.isoSpec.hom F.property⟩, ⟨?_⟩⟩
  exact (Scheme.Modules.pullbackComp _ S.isoSpec.hom ≪≫
      Scheme.Modules.pullbackCongr (by simp) ≪≫
        (Scheme.Modules.pullbackComp e.hom _).symm).app F.obj ≪≫
    (Scheme.Modules.pullback e.hom).mapIso a ≪≫
    (Scheme.Modules.pullbackComp e.hom e.inv ≪≫
      Scheme.Modules.pullbackCongr e.hom_inv_id ≪≫ Scheme.Modules.pullbackId X).app E.obj

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
