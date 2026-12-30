/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.RowFinite.DerivedTensor
public import Mathlib.CategoryTheory.Retract
import Mathlib.Algebra.Homology.Localization

/-!
# Derived tensor products with direct summands of semi-free modules

Let `A` be a differential graded algebra and `N` a DG left module which is a direct summand, as a DG
module, of a semi-free module `K_m = P →₀ A`: there are chain maps `ε : K_m → N` and `s : N → K_m`
of degree zero, linear over `A`, with `ε ∘ s = 1`. Such a module need not be free over `A`, but it
can be tensored with DG right modules `M` without a resolution: the functor `M ↦ M ⊗_A N` is a
direct summand of `M ↦ M ⊗_A K_m`. An example is the module `A e` of an idempotent cycle `e` of
degree zero, and more generally the modules that type `D` structures over a ring of idempotents
induce.

This file proves that this functor computes the derived tensor product `- ⊗^L_A N`. A functor `F`
from DG right modules to cochain complexes plays the role of `M ↦ M ⊗_A N` when it is a retract of
`M ↦ M ⊗_A K_m` whose idempotent is the continuation map of the matrix with rows `s (ε x)`.

* `F` sends quasi-isomorphisms to quasi-isomorphisms, being a retract of a functor which does
  (`TauCeti.quasiIso_map_of_retract_coefficientFunctor`).
* For a second semi-free resolution `ε' : K_{m'} → N`, the chain map `s ∘ ε' : K_{m'} → K_m` and a
  lift `K_m → K_{m'}` of `ε` through `ε'` are inverse to each other up to homotopy and up to the
  idempotent `s ∘ ε` (`TauCeti.exists_rowFiniteContinuationCocycle_of_retract`).
* Applied to the canonical semi-free resolution, this identifies the functors which `F` and the
  derived tensor product induce on the localizations at the quasi-isomorphisms
  (`TauCeti.nonempty_localizedFunctor_iso_derivedTensor_of_retract`).

## Main results

* `TauCeti.exists_rowFiniteContinuationCocycle_of_retract`: a direct summand of a semi-free module
  is homotopy equivalent to its semi-free resolutions, in terms of continuation cocycles.
* `TauCeti.quasiIso_map_of_retract_coefficientFunctor`: a retract of the functor `M ↦ M ⊗_A K_m` of
  a semi-free module preserves quasi-isomorphisms.
* `TauCeti.nonempty_localizedFunctor_iso_derivedTensor_of_retract`: tensoring with a direct summand
  of a semi-free module computes the derived tensor product with it.

## References

* B. Keller, *Deriving DG categories*, Ann. Sci. École Norm. Sup. (4) 27 (1994), Sections 3 and 6
  (semi-free modules, their direct summands and derived tensor products).
-/

public section

open CategoryTheory

namespace TauCeti

universe uR uA uM uN uP uQ

variable {R : Type uR} {A : Type uA} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {hA : IsDGAlgebra 𝒜 d}
  {N : Type uN} [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]
  {𝒩 : ℤ → Submodule R N} [SetLike.GradedSMul 𝒜 𝒩] [DirectSum.Decomposition 𝒩] {dN : N →ₗ[R] N}

/-- **A direct summand of a semi-free module is homotopy equivalent to its semi-free resolutions.**
Let `ε : K_{mP} → N` be a chain map of degree zero from a semi-free module to a DG left module, with
an `A`-linear section `s` of degree zero which is a chain map, and let `ε' : K_{mQ} → N` be a
semi-free resolution. Then there are continuation cocycles `ν` from `mQ` to `mP`, with rows
`s (ε' y)`, and `μ` from `mP` to `mQ`, such that `ν` followed by `μ` is homotopic to the identity,
and `μ` followed by `ν` is homotopic to the idempotent `s ∘ ε`. -/
theorem exists_rowFiniteContinuationCocycle_of_retract (hN : IsDGLeftModule hA 𝒩 dN)
    {P : Type uP} {indP : P → ℤ} {mP : RowFiniteTwistingCocycle 𝒜 d P indP}
    {Q : Type uQ} {indQ : Q → ℤ} {mQ : RowFiniteTwistingCocycle 𝒜 d Q indQ}
    (hmP : WellFounded fun y x ↦ y ∈ (mP.m x).support)
    (hmQ : WellFounded fun y x ↦ y ∈ (mQ.m x).support) {ε : P → N} {ε' : Q → N}
    (hε : ∀ x, ε x ∈ 𝒩 (-indP x)) (hε' : ∀ y, ε' y ∈ 𝒩 (-indQ y))
    (hεd : ∀ x, Finsupp.linearCombination A ε (mP.m x) = dN (ε x))
    (hε'd : ∀ y, Finsupp.linearCombination A ε' (mQ.m y) = dN (ε' y))
    (hε'rel : ∀ c w, rowFiniteTwistedDifferential (𝒜 := 𝒜) (d := d) mQ.m c = 0 →
      Finsupp.linearCombination A ε' c = dN w →
        ∃ u v, rowFiniteTwistedDifferential (𝒜 := 𝒜) (d := d) mQ.m u = c ∧
          Finsupp.linearCombination A ε' u + dN v = w)
    {s : N →ₗ[A] P →₀ A} (hs : LinearMap.IsHomogeneous s 𝒩 (rowFiniteTotalGrading 𝒜 indP) 0)
    (hsd : ∀ y, rowFiniteTwistedDifferential (𝒜 := 𝒜) (d := d) mP.m (s y) = s (dN y))
    (hεs : ∀ y, Finsupp.linearCombination A ε (s y) = y) :
    ∃ (ν : RowFiniteContinuationCocycle mQ mP) (μ : RowFiniteContinuationCocycle mP mQ),
      (∀ y, ν.ν y = s (ε' y)) ∧
      Nonempty (RowFiniteParametrizedCocycle (ν.comp μ hA) (.refl mQ hA)) ∧
      ∀ π : RowFiniteContinuationCocycle mP mP, (∀ x, π.ν x = s (ε x)) →
        Nonempty (RowFiniteParametrizedCocycle (μ.comp ν hA) π) := by
  have hs' {n : ℤ} {y : N} (hy : y ∈ 𝒩 n) : s y ∈ rowFiniteTotalGrading 𝒜 indP n := by
    simpa only [add_zero] using hs.map_mem hy
  -- `μ` lifts `ε` through the resolution `ε'`, up to the homotopy `k`.
  obtain ⟨μ, k, hk, hkd⟩ :=
    exists_rowFiniteContinuationCocycle_homotopy hmP hN hε hε' hεd hε'rel
  let ν : RowFiniteContinuationCocycle mQ mP := .ofTotalGrading (s ∘ ε')
    (fun y ↦ hs' (hε' y)) fun y ↦ by
      rw [Function.comp_apply, hsd, ← hε'd, Finsupp.apply_linearCombination]
  have hν : ν.ν = s ∘ ε' := RowFiniteContinuationCocycle.ofTotalGrading_ν _ _ _
  refine ⟨ν, μ, congrFun hν, ?_, fun π hπ ↦ ⟨.ofTotalGrading (s ∘ k) (fun x ↦ hs' (hk x))
    fun x ↦ ?_⟩⟩
  · -- `ε' ∘ (μ ∘ ν)` and `ε'` are homotopic, so `μ ∘ ν` is homotopic to the identity.
    refine RowFiniteContinuationCocycle.nonempty_rowFiniteParametrizedCocycle_of_homotopy hmQ hN
      hε' hε'rel (ν.comp μ hA) (.refl mQ hA)
      (k := fun y ↦ rowFiniteSignedMap (𝒜 := 𝒜) k (ν.ν y)) (fun y ↦ ?_) fun y ↦ ?_
    · rw [sub_eq_add_neg]
      exact rowFiniteSignedMap_mem_of_mem_rowFiniteTotalGrading
        (fun x ↦ by simpa only [sub_eq_add_neg, add_comm] using hk x)
        (ν.ν_mem_rowFiniteTotalGrading y)
    · have h := ν.differential_add_rowFiniteSignedMap_comp hN μ (k := 0) (εP := ε')
        (fun y ↦ by simp [hν, hεs, rowFiniteSignedMap_apply]) hkd y
      simpa [Finsupp.linearCombination_single] using h
  · -- Applying `s` to `k` gives the homotopy from `ν ∘ μ` to `s ∘ ε`.
    rw [Function.comp_apply, hsd, ← LinearMap.map_rowFiniteSignedMap, ← map_add, hkd, map_sub, hπ,
      RowFiniteContinuationCocycle.comp_ν, Finsupp.apply_linearCombination, hν]

/-! ### Retracts of the functor of a semi-free module -/

section Retract

variable {P : Type uP} {indP : P → ℤ} {mP : RowFiniteTwistingCocycle 𝒜 d P indP}

/-- **A retract of the functor of a semi-free module preserves quasi-isomorphisms.** If a functor
`F` from DG right modules to cochain complexes is a retract of `M ↦ M ⊗_A K_{mP}` with `mP`
semi-free, then `F` sends quasi-isomorphisms to quasi-isomorphisms. -/
theorem quasiIso_map_of_retract_coefficientFunctor
    (hmP : WellFounded fun y x ↦ y ∈ (mP.m x).support)
    {F : DGRightModuleCat.{uR, uA, uM} hA ⥤ CochainComplex (ModuleCat.{max uP uM} R) ℤ}
    (r : Retract F (mP.coefficientFunctor hA)) {M M' : DGRightModuleCat.{uR, uA, uM} hA}
    {f : M ⟶ M'} (hf : DGRightModuleCat.IsQuasiIso f) : QuasiIso (F.map f) :=
  haveI : QuasiIso (((evaluation _ _).map f).app (mP.coefficientFunctor hA)) := by
    rw [evaluation_map_app]
    exact mP.quasiIso_coefficientFunctor_map hA hmP hf
  quasiIso_of_retractArrow (NatTrans.retractArrowApp ((evaluation _ _).map f) r)

end Retract

section DerivedTensor

/-- Let `F` be a retract of `G`, and `μ : G ⟶ G'` and `ν : G' ⟶ G` natural transformations which
after applying `L` are inverse to each other up to the idempotent of the retract. Then `F` and `G'`
are isomorphic after applying `L`, through `μ` restricted to `F` and `ν` followed by the
retraction. -/
private def compIsoOfRetract {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {F G G' : C ⥤ D} (r : Retract F G) (μ : G ⟶ G') (ν : G' ⟶ G) (L : D ⥤ E)
    (hμν : ∀ X, L.map (μ.app X) ≫ L.map (ν.app X) = L.map (r.r.app X) ≫ L.map (r.i.app X))
    (hνμ : ∀ X, L.map (ν.app X) ≫ L.map (μ.app X) = 𝟙 _) : F ⋙ L ≅ G' ⋙ L :=
  have hir (X) : L.map (r.i.app X) ≫ L.map (r.r.app X) = 𝟙 _ := by
    rw [← L.map_comp, Retract.retract_app, L.map_id]
  { hom := Functor.whiskerRight (r.i ≫ μ) L
    inv := Functor.whiskerRight (ν ≫ r.r) L
    hom_inv_id := by
      ext X
      simp [reassoc_of% hμν X, hir X]
    inv_hom_id := by
      ext X
      simp [← reassoc_of% hμν X, hνμ X] }

variable {P : Type (max uA uN)} {indP : P → ℤ} {mP : RowFiniteTwistingCocycle 𝒜 d P indP}
  {D₁ D₂ : Type*} [Category* D₁] [Category* D₂]
  (L₁ : DGRightModuleCat.{uR, uA, uM} hA ⥤ D₁) [L₁.IsLocalization (DGRightModuleCat.quasiIsos hA)]
  (L₂ : CochainComplex (ModuleCat.{max (max uA uN) uM} R) ℤ ⥤ D₂)
  [L₂.IsLocalization (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))]

/-- **Tensoring with a direct summand of a semi-free module computes the derived tensor product.**
Let `N` be a DG left module which is a direct summand of a semi-free module `K_{mP}`, through chain
maps `ε : K_{mP} → N` and `s : N → K_{mP}` of degree zero with `ε ∘ s = 1`. Let the functor of the
morphism of localizers `Φ` be a retract of `M ↦ M ⊗_A K_{mP}` whose idempotent is the continuation
map of `s ∘ ε`, so that it is `M ↦ M ⊗_A N`. Then the functor induced by `Φ` on the localizations at
the quasi-isomorphisms, such as the derived categories, is isomorphic to `- ⊗^L_A N`. -/
theorem nonempty_localizedFunctor_iso_derivedTensor_of_retract (hN : IsDGLeftModule hA 𝒩 dN)
    (hmP : WellFounded fun y x ↦ y ∈ (mP.m x).support) {ε : P → N}
    (hε : ∀ x, ε x ∈ 𝒩 (-indP x))
    (hεd : ∀ x, Finsupp.linearCombination A ε (mP.m x) = dN (ε x))
    {s : N →ₗ[A] P →₀ A} (hs : LinearMap.IsHomogeneous s 𝒩 (rowFiniteTotalGrading 𝒜 indP) 0)
    (hsd : ∀ y, rowFiniteTwistedDifferential (𝒜 := 𝒜) (d := d) mP.m (s y) = s (dN y))
    (hεs : ∀ y, Finsupp.linearCombination A ε (s y) = y)
    (Φ : LocalizerMorphism (DGRightModuleCat.quasiIsos.{uR, uA, uM} hA)
      (HomologicalComplex.quasiIso (ModuleCat.{max (max uA uN) uM} R) (ComplexShape.up ℤ)))
    (r : Retract Φ.functor (mP.coefficientFunctor hA)) {π : RowFiniteContinuationCocycle mP mP}
    (hπ : ∀ x, π.ν x = s (ε x)) (hr : r.r ≫ r.i = π.continuationNatTrans hA) :
    Nonempty (Φ.localizedFunctor L₁ L₂ ≅
      (derivedTensorLocalizerMorphism hA 𝒩 dN).localizedFunctor L₁ L₂) := by
  obtain ⟨ν, μ, -, ⟨η⟩, hθ⟩ := exists_rowFiniteContinuationCocycle_of_retract hN hmP
    wellFounded_mem_support_semifreeResolution hε semifreeResolutionAugmentation_mem hεd
    linearCombination_semifreeResolutionAugmentation_m
    (exists_rowFiniteTwistedDifferential_semifreeResolution_eq hN) hs hsd hεs
  obtain ⟨θ⟩ := hθ π hπ
  -- Homotopic cochain maps have the same image under `L₂`.
  have hL₂ {K K' : CochainComplex (ModuleCat.{max (max uA uN) uM} R) ℤ} {f g : K ⟶ K'}
      (h : Homotopy f g) : L₂.map f = L₂.map g :=
    (ComplexShape.QFactorsThroughHomotopy.areEqualizedByLocalization h).map_eq L₂
  have hμν (M) : L₂.map ((μ.continuationNatTrans hA).app M) ≫
      L₂.map ((ν.continuationNatTrans hA).app M) = L₂.map (r.r.app M) ≫ L₂.map (r.i.app M) := by
    have h := hL₂ (θ.homotopy M.isDGRightModule)
    rw [RowFiniteContinuationCocycle.continuationHom_comp, L₂.map_comp] at h
    rw [← L₂.map_comp (r.r.app M), ← NatTrans.comp_app r.r, hr]
    simp only [RowFiniteContinuationCocycle.continuationNatTrans_app]
    exact h.symm
  have hνμ (M : DGRightModuleCat.{uR, uA, uM} hA) :
      L₂.map ((ν.continuationNatTrans hA).app M) ≫ L₂.map ((μ.continuationNatTrans hA).app M) =
        𝟙 _ := by
    have h := hL₂ (η.homotopy M.isDGRightModule)
    rw [RowFiniteContinuationCocycle.continuationHom_comp, L₂.map_comp,
      RowFiniteContinuationCocycle.continuationHom_refl, L₂.map_id] at h
    simp only [RowFiniteContinuationCocycle.continuationNatTrans_app]
    exact h.symm
  rw [derivedTensorLocalizerMorphism_def]
  exact ⟨Localization.liftNatIso L₁ (DGRightModuleCat.quasiIsos hA) (Φ.functor ⋙ L₂)
    (((semifreeResolution 𝒜 d 𝒩 dN).coefficientLocalizerMorphism hA
      wellFounded_mem_support_semifreeResolution).functor ⋙ L₂) _ _
    (compIsoOfRetract r (μ.continuationNatTrans hA) (ν.continuationNatTrans hA) L₂ hμν hνμ)⟩

end DerivedTensor

end TauCeti
