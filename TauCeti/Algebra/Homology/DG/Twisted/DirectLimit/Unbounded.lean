/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.DirectLimit.Coefficients
public import TauCeti.Algebra.Homology.DG.Twisted.DirectLimit.Comparison

/-!
# The comparison theorem for direct limits with arbitrary coefficients

A morphism `φ : S ⟶ S'` of continuation systems (`TauCeti.ContinuationSystem.Hom`) induces, for
each DG right module `M`, a map of the direct limits of the cohomology of the twisted complexes,
`colim_i H^n(M ⊗ ⟨P i⟩) ⟶ colim_i H^n(M ⊗ ⟨P' i⟩)`
(`colimMap (TauCeti.ContinuationSystem.Hom.homologyMap φ hM n)`). This file shows that these maps
are natural in the coefficients: a morphism `f : M ⟶ N` of DG right modules commutes with the
continuation maps of `φ`, since applying `f` to the coefficients of a twisted complex commutes with
every continuation map (`TauCeti.ContinuationCocycle.continuationHom_twistedCochainComplexMap`).
So `φ` induces natural transformations

* `TauCeti.ContinuationSystem.Hom.coefficientHomologyNatTrans` of the cohomology functors
  `M ↦ (i ↦ H^n(M ⊗ ⟨P i⟩))`, and
* `TauCeti.ContinuationSystem.Hom.directLimitNatTrans` of the direct-limit functors
  `M ↦ colim_i H^n(M ⊗ ⟨P i⟩)` (`TauCeti.ContinuationSystem.directLimitFunctor`),

functorially in `φ`.

The comparison theorem for direct limits
(`TauCeti.ContinuationSystem.Hom.isIso_colimMap_homologyMap_of_isIso_colimMap_secondPage`) needs
coefficients with cohomology bounded above, that is homology bounded below, for the index
spectral sequences to converge. Over a DG algebra concentrated in nonpositive cohomological
degrees, such as the chains on Moore loops, a natural transformation of direct-limit functors which
is an isomorphism on such coefficients is an isomorphism on all of them, by passing to the
canonical truncations (`TauCeti.ContinuationSystem.isIso_app_of_forall_cohomologyGrading_eq_bot`).
Applied to `directLimitNatTrans`, this removes the bound:

* if the direct limits of the maps of second pages induced by `φ` are isomorphisms for every DG
  right module with cohomology bounded above, then `φ` induces isomorphisms of the direct limits of
  cohomology for every DG right module
  (`TauCeti.ContinuationSystem.Hom.isIso_colimMap_homologyMap_of_forall_isIso_colimMap_secondPage`);
* the same holds with the second pages replaced by the classical homologies with coefficients in
  the cohomology of the module
  (`Hom.isIso_colimMap_homologyMap_of_forall_isIso_colimMap_indexClassicalHomologyNatTrans`).

This is the shape of the passage from coefficients with homology bounded below to arbitrary DG
local systems in the Viterbo isomorphism with DG coefficients of Barraud, Damian, Humilière and
Oancea (Theorem K and Corollary 4.17): there the morphism of continuation systems goes from the DG
Floer complexes of a cotangent bundle to the DG Morse complexes of the free loop space, and the map
on classical homologies is the classical Viterbo isomorphism with local coefficients.

## Main definitions

* `TauCeti.ContinuationSystem.Hom.coefficientHomologyNatTrans`: the maps of cohomology functors of
  a morphism of continuation systems, natural in the coefficients.
* `TauCeti.ContinuationSystem.Hom.directLimitNatTrans`: the maps of direct limits of a morphism of
  continuation systems, natural in the coefficients.

## Main results

* `TauCeti.ContinuationSystem.Hom.homologyMap_comp_homologyFunctorMap`: the maps of cohomology
  functors of a morphism of continuation systems commute with morphisms of coefficients.
* `TauCeti.ContinuationSystem.Hom.isIso_colimMap_homologyMap_of_forall_isIso_colimMap_secondPage`,
  `Hom.isIso_colimMap_homologyMap_of_forall_isIso_colimMap_indexClassicalHomologyNatTrans`: the
  comparison theorem for direct limits with arbitrary coefficients.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Theorem K and Corollary 4.17.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti

universe w uR uA uM uP

variable {R : Type uR} {A : Type uA} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {h : IsDGAlgebra 𝒜 d}

namespace ContinuationSystem.Hom

variable {ι : Type w} [Preorder ι] {S S' S'' : ContinuationSystem.{w, uR, uA, uP} 𝒜 d h ι}
  (φ : S ⟶ S')

/-! ### Naturality in the coefficients -/

/-- **The maps induced by a morphism of continuation systems are natural in the coefficients**: for
a morphism `f : M ⟶ N` of DG right modules, the maps of cohomology functors induced by `φ` with
coefficients in `M` and in `N` commute with the maps induced by `f`. -/
@[reassoc]
theorem homologyMap_comp_homologyFunctorMap {M N : DGRightModuleCat.{uR, uA, uM} h} (f : M ⟶ N)
    (n : ℤ) :
    homologyMap φ M.isDGRightModule n ≫ S'.homologyFunctorMap f n =
      S.homologyFunctorMap f n ≫ homologyMap φ N.isDGRightModule n := by
  ext i : 2
  rw [NatTrans.comp_app, NatTrans.comp_app, homologyMap_app, homologyMap_app,
    homologyFunctorMap_app, homologyFunctorMap_app]
  -- The objects of the cohomology functors are the cohomology of the twisted complexes only up to
  -- unfolding, so `rw` cannot rewrite with `homologyMap_comp` here; the composites are matched by
  -- unification instead.
  exact ((HomologicalComplex.homologyMap_comp _ _ n).symm.trans (congrArg
    (HomologicalComplex.homologyMap · n)
    (ContinuationCocycle.continuationHom_twistedCochainComplexMap M.isDGRightModule
      N.isDGRightModule (φ.σ i) f))).trans (HomologicalComplex.homologyMap_comp _ _ n)

/-- **The maps of cohomology functors of a morphism of continuation systems, as a natural
transformation of functors of the coefficients**: at a DG right module `M`, the natural
transformation `homologyMap φ` from `i ↦ H^n(M ⊗ ⟨P i⟩)` to `i ↦ H^n(M ⊗ ⟨P' i⟩)`. -/
noncomputable def coefficientHomologyNatTrans (n : ℤ) :
    S.coefficientHomologyFunctor.{w, uR, uA, uM} n ⟶ S'.coefficientHomologyFunctor n where
  app M := homologyMap φ M.isDGRightModule n
  naturality _ _ f := (φ.homologyMap_comp_homologyFunctorMap f n).symm

@[simp]
theorem coefficientHomologyNatTrans_app (n : ℤ) (M : DGRightModuleCat.{uR, uA, uM} h) :
    (φ.coefficientHomologyNatTrans n).app M = homologyMap φ M.isDGRightModule n :=
  (rfl)

/-- The identity morphism of a continuation system induces the identity natural transformation. -/
@[simp]
theorem coefficientHomologyNatTrans_id (n : ℤ) :
    coefficientHomologyNatTrans.{w, uR, uA, uM} (𝟙 S) n = 𝟙 _ := by
  ext M : 2
  -- `S.coefficientHomologyFunctor n` sends `M` to `S.homologyFunctor M.isDGRightModule n` by
  -- definition (`coefficientHomologyFunctor_obj`), so `homologyMap_id` is the component at `M`.
  exact homologyMap_id M.isDGRightModule n

/-- A composite of morphisms of continuation systems induces the composite natural
transformation. -/
@[simp, reassoc]
theorem coefficientHomologyNatTrans_comp (ψ : S' ⟶ S'') (n : ℤ) :
    coefficientHomologyNatTrans.{w, uR, uA, uM} (φ ≫ ψ) n =
      φ.coefficientHomologyNatTrans n ≫ ψ.coefficientHomologyNatTrans n := by
  ext M : 2
  -- As in `coefficientHomologyNatTrans_id`, `homologyMap_comp` is the component at `M`.
  exact homologyMap_comp φ ψ M.isDGRightModule n

section Colimit

variable [HasColimitsOfShape ι (ModuleCat.{max uP uM} R)]

-- Mathlib's instance `ModuleCat.HasColimit.instHasColimit` is otherwise tried first on the functors
-- into `ModuleCat` here, and its universe constraints get stuck instead of failing.
attribute [local instance high] HasColimitsOfShape.has_colimit

/-- **The maps of direct limits of a morphism of continuation systems, as a natural transformation
of functors of the coefficients**: at a DG right module `M`, the map
`colim_i H^n(M ⊗ ⟨P i⟩) ⟶ colim_i H^n(M ⊗ ⟨P' i⟩)` induced by `φ`. -/
noncomputable def directLimitNatTrans (n : ℤ) :
    S.directLimitFunctor.{w, uR, uA, uM} n ⟶ S'.directLimitFunctor n :=
  Functor.whiskerRight (φ.coefficientHomologyNatTrans n) colim

@[simp]
theorem directLimitNatTrans_app (n : ℤ) (M : DGRightModuleCat.{uR, uA, uM} h) :
    (φ.directLimitNatTrans n).app M = colimMap (homologyMap φ M.isDGRightModule n) :=
  (rfl)

/-- The identity morphism of a continuation system induces the identity of direct-limit
functors. -/
@[simp]
theorem directLimitNatTrans_id (n : ℤ) :
    directLimitNatTrans.{w, uR, uA, uM} (𝟙 S) n = 𝟙 _ := by
  rw [directLimitNatTrans, coefficientHomologyNatTrans_id, Functor.whiskerRight_id']
  -- `S.directLimitFunctor n` is `S.coefficientHomologyFunctor n ⋙ colim` by definition.
  rfl

/-- A composite of morphisms of continuation systems induces the composite of the natural
transformations of direct-limit functors. -/
@[simp, reassoc]
theorem directLimitNatTrans_comp (ψ : S' ⟶ S'') (n : ℤ) :
    directLimitNatTrans.{w, uR, uA, uM} (φ ≫ ψ) n =
      φ.directLimitNatTrans n ≫ ψ.directLimitNatTrans n := by
  rw [directLimitNatTrans, coefficientHomologyNatTrans_comp, Functor.whiskerRight_comp]
  rfl

/-! ### The comparison theorem with arbitrary coefficients -/

variable [IsFiltered ι] [HasExactColimitsOfShape ι (ModuleCat.{max uP uM} R)]
  [PreservesColimitsOfShape ι (forget (ModuleCat.{max uP uM} R))]
  (h𝒜 : ∀ n, 0 < n → 𝒜 n = ⊥) {a : ℤ} (ha : ∀ i x, a < S.ind i x) (ha' : ∀ i x, a < S'.ind i x)

include ha ha' in
/-- **The comparison theorem for direct limits of continuation systems, with arbitrary
coefficients.** Let `φ : S ⟶ S'` be a morphism of continuation systems over a filtered preorder and
a DG algebra concentrated in cohomological degrees `≤ 0`, and suppose that the generators of all
the twisted complexes of both systems have index greater than a common bound `a`. If, for every DG
right module with cohomology bounded above (in homological grading, homology bounded below), the
direct limit of the morphism of index spectral sequences of `φ` is an isomorphism on every term of
`E₂`, then `φ` induces an isomorphism of the direct limits of the cohomology of the twisted
complexes in every degree, for every DG right module. -/
theorem isIso_colimMap_homologyMap_of_forall_isIso_colimMap_secondPage
    (h₃ : ∀ N : DGRightModuleCat.{uR, uA, uM} h,
      (∃ k, ∀ p, k < p → N.isDGRightModule.cohomologyGrading p = ⊥) → ∀ pq,
        IsIso (colimMap (Functor.whiskerRight
          (φ.indexSpectralSequenceNatTrans N.isDGRightModule h𝒜)
          (SpectralSequence.pageFunctor (ModuleCat.{max uP uM} R) _ 3 3 le_rfl ⋙
            HomologicalComplex.eval (ModuleCat.{max uP uM} R) _ pq))))
    (M : DGRightModuleCat.{uR, uA, uM} h) (n : ℤ) :
    IsIso (colimMap (homologyMap φ M.isDGRightModule n)) :=
  S.isIso_app_of_forall_cohomologyGrading_eq_bot h𝒜 S' (φ.directLimitNatTrans n)
    (fun N ⟨_, hk⟩ ↦ φ.isIso_colimMap_homologyMap_of_isIso_colimMap_secondPage N.isDGRightModule
      h𝒜 hk ha ha' (h₃ N ⟨_, hk⟩) n) M

include ha ha' in
/-- **The comparison theorem for direct limits with arbitrary coefficients, from the classical
homology.** For a morphism `φ : S ⟶ S'` of continuation systems as in
`isIso_colimMap_homologyMap_of_forall_isIso_colimMap_secondPage`, if, for every DG right module
with cohomology bounded above, the maps induced by the classical continuation maps of `φ` on the
direct limits of the classical homology are isomorphisms in every coefficient degree and every
degree, then `φ` induces an isomorphism of the direct limits of the cohomology of the twisted
complexes in every degree, for every DG right module. -/
theorem isIso_colimMap_homologyMap_of_forall_isIso_colimMap_indexClassicalHomologyNatTrans
    (hcl : ∀ N : DGRightModuleCat.{uR, uA, uM} h,
      (∃ k, ∀ p, k < p → N.isDGRightModule.cohomologyGrading p = ⊥) →
        ∀ k q, IsIso (colimMap (φ.indexClassicalHomologyNatTrans N.isDGRightModule h𝒜 k q)))
    (M : DGRightModuleCat.{uR, uA, uM} h) (n : ℤ) :
    IsIso (colimMap (homologyMap φ M.isDGRightModule n)) :=
  S.isIso_app_of_forall_cohomologyGrading_eq_bot h𝒜 S' (φ.directLimitNatTrans n)
    (fun N ⟨_, hk⟩ ↦
      φ.isIso_colimMap_homologyMap_of_isIso_colimMap_indexClassicalHomologyNatTrans
        N.isDGRightModule h𝒜 hk ha ha' (hcl N ⟨_, hk⟩) n) M

end Colimit

end ContinuationSystem.Hom

end TauCeti
