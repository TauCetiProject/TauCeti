/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicThickeningSystem.CoherentFormalModule.Abelian
public import TauCeti.AlgebraicGeometry.AdicThickeningSystem.CoherentFormalModule.CompletionSections
import Mathlib.RingTheory.AdicCompletion.Exactness
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections

/-!
# Exactness of the completion functor on a locally noetherian scheme

The completion functor `M ↦ (M ⧸ I ^ (n + 1) M)ₙ` sends finitely presented `𝒪_X`-modules to
coherent formal modules on the formal completion `X/V(I)`. It is not exact level by level:
multiplication by `t` on `k[t]` is injective, but its reduction modulo `t` is zero. It is
nevertheless exact into the abelian category of coherent formal modules when `X` is noetherian
(Stacks, Lemma 30.23.4). This file proves that the completion functor preserves monomorphisms on
every locally noetherian scheme, and that it is exact on every affine locally noetherian scheme,
where coherent formal modules are known to form an abelian category.

Right exactness holds on every scheme, since pullback along the closed immersions
`V(I ^ (n + 1)) ⟶ X` preserves cokernels and cokernels of coherent formal modules are computed
level by level (`formalCompletion.isColimitCokernelCoforkCompletionFunctorMap`). Injectivity is the
Artin–Rees lemma. On `spf J` a morphism of coherent formal modules is a monomorphism as soon as
the inverse limit of its towers of global sections is injective
(`CoherentFormalModule.mono_of_injective_limMap`), and for the completion of `φ : M ⟶ N` on
`Spec R` this limit is the `J`-adic completion of the map of global sections of `φ`
(`formalCompletion.completionFunctorSectionsLimEquiv_limMap`), which is injective for an injective
map of finite modules over a noetherian ring (`AdicCompletion.map_injective`).

Completion commutes with base change (`formalCompletion.completionFunctorCompPullbackIso`), so the
case of `Spec R` transports to every affine locally noetherian scheme along `X ≅ Spec Γ(X, ⊤)`.
On a locally noetherian scheme `X`, the restriction of the completion of a monomorphism `φ` to the
formal completion of an affine open `U` is the completion of the restriction of `φ` to `U`, which
is again a monomorphism since restriction to `U` is exact. Monomorphisms of coherent formal
modules on `X/V(I)` can be checked on an open cover of `X`
(`formalCompletion.jointlyFaithful_pullback_map_of_isOpenCover`), so the completion of `φ` is a
monomorphism. Once coherent formal modules on the formal completion of a noetherian scheme are
known to form an abelian category, this and the right exactness give the exactness of the
completion functor there.

## Main results

* `AlgebraicGeometry.Scheme.formalCompletion.mono_completionFunctor_map`: on a locally noetherian
  scheme, the completion functor preserves monomorphisms.
* `AlgebraicGeometry.Scheme.formalCompletion.shortExact_completionFunctor`: on an affine locally
  noetherian scheme, the completion functor sends short exact sequences to short exact sequences.

## References

* [Stacks Project, Lemma 30.23.4](https://stacks.math.columbia.edu/tag/0881).
-/

public section

open CategoryTheory Limits AlgebraicGeometry
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.AdicThickeningSystem

universe u

namespace AlgebraicGeometry.Scheme.formalCompletion

open IdealSheafData

/-! ### Monomorphisms -/

section Mono

/-- The completion functor preserves monomorphisms on the spectrum of a noetherian ring `R`: on
`spf J`, the inverse limit of the sections of the completion of `φ` is the `J`-adic completion of
the map of global sections of `φ`, which is injective by the Artin–Rees lemma. -/
private lemma mono_completionFunctor_map_Spec {R : Type u} [CommRing R] [IsNoetherianRing R]
    (I : (Spec (CommRingCat.of R)).IdealSheafData)
    {M N : FinitelyPresentedSheaf (Spec (CommRingCat.of R))} (φ : M ⟶ N) [Mono φ.hom] :
    Mono ((completionFunctor _ I).map φ) := by
  obtain ⟨J, rfl⟩ := exists_ofIdealTop_eq I
  -- Transport to `spf J`, where monomorphisms are detected on the limits of global sections.
  refine (CoherentFormalModule.pullback (specIso J).inv).mono_of_mono_map
    (CoherentFormalModule.mono_of_injective_limMap J _ ?_)
  have := Scheme.Modules.finitePresentation_moduleSpecΓ N.obj
  -- The binder's instance is in `SheafOfModules`; restate it in `Scheme.Modules`, whose
  -- definitional unfolding instance search does not perform for `moduleSpecΓFunctor.map_mono`.
  have : Mono (C := (Spec (CommRingCat.of R)).Modules) φ.hom := ‹_›
  have hφ : Function.Injective (moduleSpecΓFunctor.map φ.hom).hom :=
    (ModuleCat.mono_iff_injective _).1 (moduleSpecΓFunctor.map_mono _)
  intro y y' h
  apply (completionFunctorSectionsLimEquiv J M).injective
  apply AdicCompletion.map_injective J hφ
  rw [← completionFunctorSectionsLimEquiv_limMap, ← completionFunctorSectionsLimEquiv_limMap, h]

/-- If the completion of the pullback `f^* φ` is a monomorphism, so is the pullback of the
completion of `φ` along the induced morphism of formal completions, these being isomorphic arrows
(`completionFunctorCompPullbackIso`). -/
private lemma mono_pullback_map_completionFunctor_map {X Y : Scheme.{u}} {I : X.IdealSheafData}
    {J : Y.IdealSheafData} (f : X ⟶ Y) (hf : J.comap f ≤ I) {M N : FinitelyPresentedSheaf Y}
    (φ : M ⟶ N) [Mono ((completionFunctor X I).map ((FinitelyPresentedSheaf.pullback f).map φ))] :
    Mono ((CoherentFormalModule.pullback (map f hf)).map ((completionFunctor Y J).map φ)) := by
  have h := (completionFunctorCompPullbackIso f hf).inv.naturality φ
  simp only [Functor.comp_map] at h
  rw [← mono_comp_iff_of_isIso ((completionFunctorCompPullbackIso f hf).inv.app M), ← h]
  infer_instance

/-- The completion functor preserves monomorphisms on an affine locally noetherian scheme, by
transport along `X ≅ Spec Γ(X, ⊤)` from `mono_completionFunctor_map_Spec`. -/
private lemma mono_completionFunctor_map_of_isAffine {X : Scheme.{u}} [IsAffine X]
    [IsLocallyNoetherian X] (I : X.IdealSheafData) {M N : FinitelyPresentedSheaf X} (φ : M ⟶ N)
    [Mono φ.hom] : Mono ((completionFunctor X I).map φ) := by
  have : IsNoetherianRing Γ(X, ⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top X⟩
  -- The binder's instance is in `SheafOfModules`; restate it in `Scheme.Modules`, where pullback
  -- along a flat morphism preserves monomorphisms.
  have : Mono (C := X.Modules) φ.hom := ‹_›
  -- Pullback along the isomorphism `Spec Γ(X, ⊤)/V(I) ≅ X/V(I)` of formal completions is an
  -- equivalence, so it reflects monomorphisms, and the pullback of the completion of `φ` is the
  -- completion on `Spec Γ(X, ⊤)` of the pullback of `φ`, a monomorphism.
  have : IsIso (map (I := I.comap X.isoSpec.inv) X.isoSpec.inv le_rfl) := by
    have := (mapIso (I := I.comap X.isoSpec.inv) X.isoSpec.symm rfl).isIso_hom
    rw [mapIso_hom] at this
    exact this
  refine (CoherentFormalModule.pullback (map X.isoSpec.inv le_rfl)).mono_of_mono_map ?_
  have : Mono ((FinitelyPresentedSheaf.pullback X.isoSpec.inv).map φ).hom := by
    rw [FinitelyPresentedSheaf.pullback_map_hom]
    have := Modules.preservesMonomorphisms_pullback_of_flat X.isoSpec.inv
    exact Functor.map_mono (Modules.pullback X.isoSpec.inv) (C := X.Modules) φ.hom
  have := mono_completionFunctor_map_Spec (R := Γ(X, ⊤)) (I.comap X.isoSpec.inv)
    ((FinitelyPresentedSheaf.pullback X.isoSpec.inv).map φ)
  exact mono_pullback_map_completionFunctor_map X.isoSpec.inv le_rfl φ

/-- **The completion functor preserves monomorphisms on a locally noetherian scheme** (the
Artin–Rees lemma, Stacks, Lemma 30.23.4): for a locally noetherian scheme `X`, an ideal sheaf `I`
on `X` and a monomorphism `φ` of finitely presented `𝒪_X`-modules, the completion of `φ` is a
monomorphism of coherent formal modules on `X/V(I)`, although its levels
`M ⧸ I ^ (n + 1) M ⟶ N ⧸ I ^ (n + 1) N` need not be injective. Monomorphisms of coherent formal
modules can be checked on the formal completions of the affine opens of `X`, where the restriction
of the completion of `φ` is the completion of the restriction of `φ`. -/
@[stacks 0881]
theorem mono_completionFunctor_map {X : Scheme.{u}} [IsLocallyNoetherian X]
    (I : X.IdealSheafData) {M N : FinitelyPresentedSheaf X} (φ : M ⟶ N) [Mono φ.hom] :
    Mono ((completionFunctor X I).map φ) := by
  have hU : TopologicalSpace.IsOpenCover fun U : X.affineOpens ↦ (U : X.Opens) :=
    iSup_affineOpens_eq_top X
  -- Restate the binder's instance in `Scheme.Modules`, as in the affine case.
  have : Mono (C := X.Modules) φ.hom := ‹_›
  have (U : X.affineOpens) : Mono ((CoherentFormalModule.pullback
      (map (I := I.comap (U : X.Opens).ι) (U : X.Opens).ι le_rfl)).map
        ((completionFunctor X I).map φ)) := by
    have : IsAffine U := U.property
    have : Mono ((FinitelyPresentedSheaf.pullback (U : X.Opens).ι).map φ).hom := by
      rw [FinitelyPresentedSheaf.pullback_map_hom]
      have := Modules.preservesMonomorphisms_pullback_of_flat (U : X.Opens).ι
      exact Functor.map_mono (Modules.pullback (U : X.Opens).ι) (C := X.Modules) φ.hom
    have := mono_completionFunctor_map_of_isAffine (I.comap (U : X.Opens).ι)
      ((FinitelyPresentedSheaf.pullback (U : X.Opens).ι).map φ)
    exact mono_pullback_map_completionFunctor_map _ le_rfl φ
  exact (jointlyFaithful_pullback_map_of_isOpenCover X I hU).jointlyReflectMonomorphisms.mono _

end Mono

/-! ### Exactness on an affine locally noetherian scheme -/

section Affine

/-- **The completion functor is exact on an affine locally noetherian scheme** (Stacks,
Lemma 30.23.4): for an affine locally noetherian scheme `X` and an ideal sheaf `I` on `X`, the
completion of a short exact sequence of finitely presented `𝒪_X`-modules is a short exact
sequence in the abelian category of coherent formal modules on `X/V(I)`. -/
@[stacks 0881]
theorem shortExact_completionFunctor {X : Scheme.{u}} [IsAffine X] [IsLocallyNoetherian X]
    (I : X.IdealSheafData) {S : ShortComplex (FinitelyPresentedSheaf X)}
    (hS : (S.map (ObjectProperty.ι _)).ShortExact) :
    (S.map (completionFunctor _ I)).ShortExact := by
  -- Unfolding `ShortComplex.map` and `ObjectProperty.ι` identifies the mapped arrows with
  -- `S.f.hom` and `S.g.hom`, so these instances apply to the underlying module morphisms.
  have : Mono S.f.hom := hS.mono_f
  have : Epi S.g.hom := hS.epi_g
  exact ShortComplex.ShortExact.mk' (ShortComplex.exact_of_g_is_cokernel _
    (isColimitCokernelCoforkCompletionFunctorMap I _ hS.gIsCokernel))
    (mono_completionFunctor_map I S.f) (epi_completionFunctor_map I S.g)

end Affine

end AlgebraicGeometry.Scheme.formalCompletion
