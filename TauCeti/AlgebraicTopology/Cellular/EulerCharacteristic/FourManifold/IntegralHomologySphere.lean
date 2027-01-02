/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

import Mathlib.LinearAlgebra.FreeModule.PID
import TauCeti.Algebra.Algebra.ULift
import TauCeti.Algebra.Category.ModuleCat.Ext.Basic
import TauCeti.Algebra.Category.ModuleCat.Projective.Dimension
import TauCeti.Algebra.Homology.Ext.Equivalence
import TauCeti.Algebra.Homology.HomologicalComplex.MapHomologyFunctorIso
import TauCeti.Algebra.Module.Projective.Regular
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType
public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality.Manifold
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.Basic
public import TauCeti.AlgebraicTopology.Singular.Coefficients.FlatBaseChange
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Homological
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.TopHomology
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Section
import TauCeti.RingTheory.Flat.NonZeroDivisors
import TauCeti.RingTheory.PrincipalIdealDomain.Basic

/-!
# The integral homology of an Euler characteristic two four-manifold

Poincaré duality and universal coefficients control the integral torsion. The
Euler characteristic then determines the rank of the middle homology.

## References

* A. Hatcher, *Algebraic Topology*, Theorems 2A.1, 3.2, 3.26 and 3.30.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Abelian Limits Module Set TensorProduct

namespace TauCeti

universe u v

private abbrev integralHomology (M : Type u) [TopologicalSpace M] (k : ℕ) : ModuleCat.{u} ℤ :=
  ((singularHomologyFunctor (ModuleCat.{u} ℤ) k).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)

private abbrev liftedHomology (R M : Type u) [Ring R] [TopologicalSpace M] (k : ℕ) :
    ModuleCat.{u} R :=
  ((singularHomologyFunctor (ModuleCat.{u} R) k).obj (ModuleCat.of R R)).obj (TopCat.of M)

variable (M : Type u) [TopologicalSpace M]

private theorem integralHomologyOne_isZero [SimplyConnectedSpace M] :
    IsZero (integralHomology M 1) := by
  obtain ⟨x⟩ : Nonempty M := inferInstance
  let e := HurewiczOne.hurewiczHomologyAddEquiv (X := TopCat.of M) x
    (ULift.ringEquiv : ULift.{u} ℤ ≃+* ℤ)
  let e' := (TopCat.of M).singularHomologyUliftAddEquiv ℤ 1
  have : Subsingleton (FundamentalGroup (TopCat.of M) x) := inferInstance
  have : Subsingleton (Additive (Group.Abelianization (FundamentalGroup (TopCat.of M) x))) := by
    constructor
    intro a b
    obtain ⟨g, rfl⟩ := Group.Abelianization.exists_eq_ofMul_of a
    obtain ⟨g', rfl⟩ := Group.Abelianization.exists_eq_ofMul_of b
    rw [Subsingleton.elim g g']
  exact ModuleCat.isZero_iff_subsingleton.mpr ((e'.trans e.symm).injective.subsingleton)

private theorem rationalBetti_zero [PathConnectedSpace M] :
    finrank (ULift.{u} ℚ) (liftedHomology (ULift.{u} ℚ) M 0) = 1 := by
  let X := TopCat.of M
  let C := ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ)
  have : IsIso (X.singularHomology₀ε C) := inferInstance
  exact (asIso (X.singularHomology₀ε C)).toLinearEquiv.finrank_eq.trans
    (finrank_self (ULift.{u} ℚ))

private theorem eulerChar_eq_two_add_middle [FiniteCWType M] (b : ℕ)
    (h₀ : finrank (ULift.{u} ℚ) (liftedHomology (ULift.{u} ℚ) M 0) = 1)
    (h₁ : finrank (ULift.{u} ℚ) (liftedHomology (ULift.{u} ℚ) M 1) = 0)
    (h₂ : finrank (ULift.{u} ℚ) (liftedHomology (ULift.{u} ℚ) M 2) = b)
    (h₃ : finrank (ULift.{u} ℚ) (liftedHomology (ULift.{u} ℚ) M 3) = 0)
    (h₄ : finrank (ULift.{u} ℚ) (liftedHomology (ULift.{u} ℚ) M 4) = 1)
    (hhigh : ∀ k, 4 < k → finrank (ULift.{u} ℚ) (liftedHomology (ULift.{u} ℚ) M k) = 0) :
    eulerChar M = 2 + (b : ℤ) := by
  rw [eulerChar_eq_finsum_finrank_singularHomology M (ULift.{u} ℚ)]
  change ∑ᶠ k : ℕ, (-1 : ℤ) ^ k *
    finrank (ULift.{u} ℚ) (liftedHomology (ULift.{u} ℚ) M k) = _
  rw [finsum_eq_sum_of_support_subset (s := Finset.range 5)]
  · simp [Finset.sum_range_succ, h₀, h₁, h₂, h₃, h₄]
    omega
  · intro k hk
    by_contra h
    change k ∉ Finset.range 5 at h
    rw [Finset.mem_range] at h
    have hk' : 4 < k := by omega
    exact hk (by simp [hhigh k hk'])

/-- A finite module over a PID is projective if its first Ext into the coefficient ring
vanishes. The kernel of a finite free presentation is finite and free, so the presentation
splits when the first Ext into the ring vanishes. -/
private theorem projective_of_subsingleton_ext {R : Type v} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [Small.{u} R] (A G : ModuleCat.{u} R) [Module.Finite R A]
    [Module.IsGenerator R G] (h : Subsingleton (Ext A G 1)) : Projective A := by
  obtain ⟨d, f, hf⟩ := Module.Finite.exists_fin' R A
  let e := Shrink.linearEquiv.{u} R (Fin d → R)
  let g := f.comp e.toLinearMap
  let S := g.shortComplexKer
  have hS : S.ShortExact := g.shortExact_shortComplexKer (hf.comp e.surjective)
  have : Module.Finite R S.X₁ := inferInstanceAs (Module.Finite R g.ker)
  have : Module.Free R (Shrink.{u} (Fin d → R)) := Module.Free.of_equiv e.symm
  have : IsTorsionFree R (Shrink.{u} (Fin d → R)) := by
    let : Module.Projective R (Shrink.{u} (Fin d → R)) := inferInstance
    exact ⟨fun _ ha ↦ ha.left.isSMulRegular_of_projective⟩
  have : IsTorsionFree R S.X₁ := inferInstanceAs (IsTorsionFree R g.ker)
  have : Module.Free R S.X₁ := Module.free_of_finite_type_torsion_free'
  have : Projective S.X₁ := ModuleCat.projective_of_categoryTheory_projective _
  have : Subsingleton (Ext A S.X₁ 1) := subsingleton_ext_of_subsingleton_ext_generator h
  obtain ⟨s, hs⟩ := (hS.mk₀_comp_extClass_eq_zero_iff (𝟙 A)).1 (Subsingleton.eq_zero _)
  exact (Retract.mk s S.g hs).projective

private abbrev Z : Type u := ULift.{u} ℤ

private abbrev restrictIntegral :=
  ModuleCat.restrictScalars.{u}
    ((ULift.ringEquiv : Z.{u} ≃+* ℤ).symm : ℤ →+* Z.{u})

private abbrev integralCoefficient := ModuleCat.of ℤ (ULift.{u} ℤ)

private abbrev liftedCoefficient := ModuleCat.of Z.{u} Z.{u}

private abbrev integralCoefficientIso :
    restrictIntegral.{u}.obj liftedCoefficient.{u} ≅ integralCoefficient.{u} :=
  ModuleCat.restrictScalarsUliftIso.{u} (R := ℤ) (ULift.{u} ℤ)

private theorem liftedIntegral_third_isZero {E : Type u} [T2Space M] [CompactSpace M]
    [PathConnectedSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E M] (hd : finrank ℝ E = 4) {μ : liftedHomology Z.{u} M 4}
    (hμ : IsFundamentalClass μ) (h₁ : IsZero (liftedHomology Z.{u} M 1)) :
    IsZero (liftedHomology Z.{u} M 3) := by
  let : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  let X := TopCat.of M
  let C := ModuleCat.of Z.{u} Z.{u}
  let e := asIso (X.singularHomology₀ε C)
  have : Projective (liftedHomology Z.{u} M 0) := Projective.of_iso e.symm inferInstance
  have hc := X.isZero_singularCohomology_succ_of_projective_homology C C 0 h₁
  have := ModuleCat.subsingleton_of_isZero hc
  exact ModuleCat.isZero_iff_subsingleton.mpr
    (hμ.bijective_singularCapLinearMap hd (p := 1) (q := 3) rfl).2.subsingleton

private theorem liftedIntegral_ext_two_subsingleton {E : Type u} [T2Space M] [CompactSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E M] (hd : finrank ℝ E = 4) {μ : liftedHomology Z.{u} M 4}
    (hμ : IsFundamentalClass μ) (h₁ : IsZero (liftedHomology Z.{u} M 1)) :
    Subsingleton (Ext (liftedHomology Z.{u} M 2) (ModuleCat.of Z.{u} Z.{u}) 1) := by
  let : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  let X := TopCat.of M
  let C := ModuleCat.of Z.{u} Z.{u}
  have := ModuleCat.subsingleton_of_isZero h₁
  have hc := (hμ.bijective_singularCapLinearMap hd (p := 3) (q := 1) rfl).1.subsingleton
  have : Subsingleton (X.singularCohomology C Z.{u} C 3) := hc
  exact (X.singularExtToCohomology_injective C C 2).subsingleton

private theorem liftedIntegral_two_free {E : Type u} [T2Space M] [CompactSpace M]
    [FiniteCWType M] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E M] (hd : finrank ℝ E = 4) {μ : liftedHomology Z.{u} M 4}
    (hμ : IsFundamentalClass μ) (h₁ : IsZero (liftedHomology Z.{u} M 1)) :
    Module.Free Z.{u} (liftedHomology Z.{u} M 2) := by
  let X := TopCat.of M
  let A := liftedHomology Z.{u} M 2
  let I := integralHomology M 2
  let : restrictIntegral.{u}.IsEquivalence :=
    ModuleCat.restrictScalars_isEquivalence_of_ringEquiv (ULift.ringEquiv : Z.{u} ≃+* ℤ).symm
  let e := restrictIntegral.{u}.asEquivalence
  have : e.functor.Additive := inferInstanceAs restrictIntegral.{u}.Additive
  let eH := X.singularHomologyUliftIso ℤ 2
  have h := liftedIntegral_ext_two_subsingleton M hd hμ h₁
  let eExt := (e.extAddEquiv A liftedCoefficient.{u} 1).trans
    (extAddEquivOfIso eH.symm integralCoefficientIso.{u} 1)
  let : Subsingleton (Ext A liftedCoefficient.{u} 1) := h
  have hInt : Subsingleton (Ext I integralCoefficient.{u} 1) := eExt.surjective.subsingleton
  let : Module.Finite ℤ I := finite_singularHomology_int_of_finiteCWType M 2
  let : Module.IsGenerator ℤ integralCoefficient.{u} :=
    Module.IsGenerator.of_linearEquiv (ULift.moduleEquiv : ULift.{u} ℤ ≃ₗ[ℤ] ℤ)
  have hP := projective_of_subsingleton_ext I integralCoefficient.{u} hInt
  have hA : Projective A := (e.map_projective_iff A).mp (Projective.of_iso eH hP)
  let : Module.Projective Z.{u} A := (IsProjective.iff_projective A).mpr hA
  let : IsTorsionFree Z.{u} A := ⟨fun _ ha ↦ ha.left.isSMulRegular_of_projective⟩
  let : Module.Finite Z.{u} A := finite_singularHomology_of_finiteCWType M liftedCoefficient.{u} 2
  exact Module.free_of_finite_type_torsion_free'

attribute [local instance] ULift.algebra'

private abbrev Q : Type u := ULift.{u} ℚ

private theorem liftedRational_flat : Module.Flat Z.{u} Q.{u} := by
  apply Module.Flat.of_algebraMap_injective_of_isBezout
  rw [ULift.algebraMap_ulift]
  intro a b h
  exact ULift.ext (Int.cast_injective (α := ℚ) (congrArg ULift.down h))

private theorem rationalBetti_eq_integralRank (k : ℕ)
    [Module.Free Z.{u} (liftedHomology Z.{u} M k)] :
    finrank Q.{u} (liftedHomology Q.{u} M k) = finrank Z.{u} (liftedHomology Z.{u} M k) := by
  let := liftedRational_flat
  exact (singularHomologyTensorIso Z.{u} Q.{u} (TopCat.of M) k).toLinearEquiv.finrank_eq.symm.trans
    (by
      let : Module.Free Z.{u} (((singularChains Z.{u}).obj (TopCat.of M)).homology k) :=
        inferInstanceAs (Module.Free Z.{u} (liftedHomology Z.{u} M k))
      exact Module.finrank_baseChange)

private theorem integralHomologySphere_of_fundamentalClass {E : Type u} [T2Space M]
    [CompactSpace M] [ConnectedSpace M] [FiniteCWType M] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ChartedSpace E M] (hd : finrank ℝ E = 4)
    {μ : liftedHomology Z.{u} M 4} (hμ : IsFundamentalClass μ)
    (h₁ : IsZero (integralHomology M 1)) (hchi : eulerChar M = 2) :
    (∀ k : ℕ, k ≠ 0 → k ≠ 4 → IsZero (integralHomology M k)) ∧
      Nonempty (integralHomology M 4 ≅ ModuleCat.of ℤ (ULift.{u} ℤ)) := by
  let : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  let := ChartedSpace.locallyPathConnectedSpace E M
  let := PathConnectedSpace.of_locallyPathConnectedSpace (X := M)
  let X := TopCat.of M
  have h1 : IsZero (liftedHomology Z.{u} M 1) :=
    (X.isZero_singularHomology_ulift_iff ℤ 1).mp h₁
  have h3 := liftedIntegral_third_isZero M hd hμ h1
  obtain ⟨e₄, _⟩ := hμ.exists_linearEquiv_isUnit hd (LinearEquiv.refl Z.{u} Z.{u})
  have high (k : ℕ) (hk : 4 < k) : IsZero (liftedHomology Z.{u} M k) :=
    isZero_singularHomology_of_lt (M := M) (E := E) (ModuleCat.of Z.{u} Z.{u}) hd hk
  have rankZero (k : ℕ) (h : IsZero (liftedHomology Z.{u} M k)) :
      finrank Q.{u} (liftedHomology Q.{u} M k) = 0 := by
    let := ModuleCat.subsingleton_of_isZero h
    let : Module.Free Z.{u} (liftedHomology Z.{u} M k) := Module.Free.of_subsingleton _ _
    rw [rationalBetti_eq_integralRank]
    exact Module.finrank_zero_of_subsingleton
  have rank4 : finrank Q.{u} (liftedHomology Q.{u} M 4) = 1 := by
    let : Module.Free Z.{u} (liftedHomology Z.{u} M 4) := Module.Free.of_equiv e₄.symm
    rw [rationalBetti_eq_integralRank]
    exact e₄.finrank_eq.trans (finrank_self Z.{u})
  have := liftedIntegral_two_free M hd hμ h1
  have hRank := eulerChar_eq_two_add_middle M (finrank Z.{u} (liftedHomology Z.{u} M 2))
    (rationalBetti_zero M) (rankZero 1 h1) (rationalBetti_eq_integralRank M 2)
    (rankZero 3 h3) rank4 (fun k hk ↦ rankZero k (high k hk))
  have hb : finrank Z.{u} (liftedHomology Z.{u} M 2) = 0 := by omega
  have : Module.Finite Z.{u} (liftedHomology Z.{u} M 2) :=
    finite_singularHomology_of_finiteCWType M (ModuleCat.of Z.{u} Z.{u}) 2
  have h2 : IsZero (liftedHomology Z.{u} M 2) :=
    ModuleCat.isZero_iff_subsingleton.mpr (Module.finrank_zero_iff.mp hb)
  refine ⟨fun k hk₀ hk₄ ↦ (X.isZero_singularHomology_ulift_iff ℤ k).mpr ?_, ?_⟩
  · by_cases hk : 4 < k
    · exact high k hk
    interval_cases k <;> first | contradiction | exact h1 | exact h2 | exact h3
  · let e := (X.singularHomologyUliftAddEquiv ℤ 4).trans e₄.toAddEquiv
    exact ⟨e.toIntLinearEquiv.toModuleIso⟩

/-! The relative comparison extends the absolute singular-chain comparison through
the cokernel of the subspace inclusion. -/

private abbrev integralChainsComparison :
    ((singularChainComplexFunctor (ModuleCat.{u} Z.{u})).obj liftedCoefficient.{u} :
      TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} Z.{u}) ℕ) ⋙
        restrictIntegral.{u}.mapHomologicalComplex (.down ℕ) ≅
      (singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (restrictIntegral.{u}.obj liftedCoefficient.{u}) :=
  restrictIntegral.{u}.singularChainComplexFunctorObjCompMapIso liftedCoefficient.{u}

private def relativeIntegralChainsComparison (P : TopPair.{u}) :
    (restrictIntegral.{u}.mapHomologicalComplex (.down ℕ)).obj
        (P.singularChainComplex liftedCoefficient.{u}) ≅
      P.singularChainComplex (restrictIntegral.{u}.obj liftedCoefficient.{u}) := by
  let F := restrictIntegral.{u}.mapHomologicalComplex (.down ℕ)
  let a := (singularChainComplexFunctor (ModuleCat.{u} Z.{u})).obj liftedCoefficient.{u}
  let b := (singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
    (restrictIntegral.{u}.obj liftedCoefficient.{u})
  let e := integralChainsComparison.{u}
  exact F.mapIso (P.cokernelSingularChainComplexIso liftedCoefficient.{u}).symm ≪≫
    (PreservesCokernel.iso F (a.map P.map)) ≪≫
    cokernel.mapIso (F.map (a.map P.map)) (b.map P.map) (e.app P.snd) (e.app P.fst)
      (e.hom.naturality P.map) ≪≫
    P.cokernelSingularChainComplexIso (restrictIntegral.{u}.obj liftedCoefficient.{u})

@[reassoc]
private theorem relativeIntegralChainsComparison_π (P : TopPair.{u}) :
    (restrictIntegral.{u}.mapHomologicalComplex (.down ℕ)).map
        (P.singularChainComplexπ liftedCoefficient.{u}) ≫
      (relativeIntegralChainsComparison P).hom =
    integralChainsComparison.{u}.hom.app P.fst ≫
      P.singularChainComplexπ (restrictIntegral.{u}.obj liftedCoefficient.{u}) := by
  let F := restrictIntegral.{u}.mapHomologicalComplex (.down ℕ)
  let f := ((singularChainComplexFunctor (ModuleCat.{u} Z.{u})).obj liftedCoefficient.{u}).map P.map
  let ci := P.cokernelSingularChainComplexIso liftedCoefficient.{u}
  let p := P.singularChainComplexπ liftedCoefficient.{u}
  have hπ : F.map p ≫ (F.mapIso ci.symm).hom = F.map (cokernel.π f) := by
    change F.map p ≫ F.map ci.inv = _
    exact (F.map_comp p ci.inv).symm.trans (congrArg (fun g ↦ F.map g)
      (P.singularChainComplexπ_comp_cokernelSingularChainComplexIso_inv liftedCoefficient.{u}))
  have hf : F.map (cokernel.π f) ≫ (PreservesCokernel.iso F f).hom =
      cokernel.π (F.map f) := PreservesCokernel.π_iso_hom F f
  let b := ((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
    (restrictIntegral.{u}.obj liftedCoefficient.{u})).map P.map
  let e := integralChainsComparison.{u}
  let q := P.cokernelSingularChainComplexIso (restrictIntegral.{u}.obj liftedCoefficient.{u})
  let τ := (cokernel.mapIso (F.map f) b (e.app P.snd) (e.app P.fst)
    (e.hom.naturality P.map)).hom
  let C := restrictIntegral.{u}.obj liftedCoefficient.{u}
  let qs : ((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj C).obj P.fst ⟶
      P.singularChainComplex C := P.singularChainComplexπ C
  change F.map p ≫ (F.mapIso ci.symm).hom ≫ (PreservesCokernel.iso F f).hom ≫ τ ≫ q.hom =
    (e.app P.fst).hom ≫ qs
  have hq : cokernel.π (F.map f) ≫ τ ≫ q.hom = (e.app P.fst).hom ≫ qs := by
    simp only [τ, cokernel.mapIso_hom, cokernel.map, cokernel.π_desc_assoc, Category.assoc]
    exact congrArg (fun g ↦ (e.app P.fst).hom ≫ g)
      (P.π_cokernelSingularChainComplexIso_hom C)
  exact ((reassoc_of% hπ) ((PreservesCokernel.iso F f).hom ≫ τ ≫ q.hom)).trans
    (((reassoc_of% hf) (τ ≫ q.hom)).trans hq)

@[reassoc]
private theorem relativeIntegralChainsComparison_naturality {P P' : TopPair.{u}} (f : P ⟶ P') :
    (restrictIntegral.{u}.mapHomologicalComplex (.down ℕ)).map
        (TopPair.singularChainComplexMap f liftedCoefficient.{u}) ≫
      (relativeIntegralChainsComparison P').hom =
    (relativeIntegralChainsComparison P).hom ≫
      TopPair.singularChainComplexMap f (restrictIntegral.{u}.obj liftedCoefficient.{u}) := by
  let F := restrictIntegral.{u}.mapHomologicalComplex (.down ℕ)
  let a := (singularChainComplexFunctor (ModuleCat.{u} Z.{u})).obj liftedCoefficient.{u}
  let π : a.obj P.fst ⟶ P.singularChainComplex liftedCoefficient.{u} :=
    P.singularChainComplexπ liftedCoefficient.{u}
  let π' : a.obj P'.fst ⟶ P'.singularChainComplex liftedCoefficient.{u} :=
    P'.singularChainComplexπ liftedCoefficient.{u}
  let inc := TopPair.singularChainComplexMap f liftedCoefficient.{u}
  let inc' := TopPair.singularChainComplexMap f (restrictIntegral.{u}.obj liftedCoefficient.{u})
  let lhs := a.map (TopPair.Hom.fst f)
  let C := restrictIntegral.{u}.obj liftedCoefficient.{u}
  let b := (singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj C
  let q : b.obj P.fst ⟶ P.singularChainComplex C := P.singularChainComplexπ C
  let q' : b.obj P'.fst ⟶ P'.singularChainComplex C := P'.singularChainComplexπ C
  let rhs := b.map (TopPair.Hom.fst f)
  let e := integralChainsComparison.{u}
  have h₁ : lhs ≫ π' = π ≫ inc :=
    TopPair.singularChainComplexπ_pair_naturality f liftedCoefficient.{u}
  have h₂ : rhs ≫ q' = q ≫ inc' :=
    TopPair.singularChainComplexπ_pair_naturality f C
  have h₃ : F.map lhs ≫ e.hom.app P'.fst = e.hom.app P.fst ≫ rhs :=
    e.hom.naturality (TopPair.Hom.fst f)
  have h₄ : F.map π' ≫ (relativeIntegralChainsComparison P').hom = e.hom.app P'.fst ≫ q' :=
    relativeIntegralChainsComparison_π P'
  have h₅ : F.map π ≫ (relativeIntegralChainsComparison P).hom = e.hom.app P.fst ≫ q :=
    relativeIntegralChainsComparison_π P
  apply (cancel_epi (F.map (P.singularChainComplexπ liftedCoefficient.{u}))).1
  change F.map π ≫ F.map inc ≫ (relativeIntegralChainsComparison P').hom =
    F.map π ≫ (relativeIntegralChainsComparison P).hom ≫ inc'
  calc
    _ = F.map (π ≫ inc) ≫ (relativeIntegralChainsComparison P').hom :=
      (F.map_comp_assoc π inc _).symm
    _ = F.map (lhs ≫ π') ≫ (relativeIntegralChainsComparison P').hom :=
      congrArg (fun (g : a.obj P.fst ⟶ P'.singularChainComplex liftedCoefficient.{u}) ↦
        F.map g ≫ (relativeIntegralChainsComparison P').hom) h₁.symm
    _ = F.map lhs ≫ e.hom.app P'.fst ≫ q' :=
      (F.map_comp_assoc lhs π' _).trans (congrArg (fun g ↦ F.map lhs ≫ g) h₄)
    _ = e.hom.app P.fst ≫ rhs ≫ q' := (reassoc_of% h₃) q'
    _ = e.hom.app P.fst ≫ q ≫ inc' := congrArg (fun g ↦ e.hom.app P.fst ≫ g) h₂
    _ = F.map π ≫ (relativeIntegralChainsComparison P).hom ≫ inc' := (reassoc_of% h₅.symm) inc'

private def relativeIntegralHomologyComparison (P : TopPair.{u}) (n : ℕ) :
    restrictIntegral.{u}.obj (P.singularHomology liftedCoefficient.{u} n) ≅
      P.singularHomology (restrictIntegral.{u}.obj liftedCoefficient.{u}) n :=
  ((restrictIntegral.{u}.mapHomologicalComplexCompHomologyFunctorIso (.down ℕ) n).app
    (P.singularChainComplex liftedCoefficient.{u})).symm ≪≫
    HomologicalComplex.homologyMapIso (relativeIntegralChainsComparison P) n

private lemma relativeIntegralHomologyComparison_naturality {P P' : TopPair.{u}}
    (f : P ⟶ P') (n : ℕ) :
    restrictIntegral.{u}.map (TopPair.singularHomologyMap f liftedCoefficient.{u} n) ≫
        (relativeIntegralHomologyComparison P' n).hom =
      (relativeIntegralHomologyComparison P n).hom ≫
        TopPair.singularHomologyMap f (restrictIntegral.{u}.obj liftedCoefficient.{u}) n :=
  restrictIntegral.{u}.map_homologyMap_comp_mapHomologicalComplexCompHomologyFunctorIso_inv
    _ _ _ _ (relativeIntegralChainsComparison_naturality f) n

private def integralLocalComparison (S : Set M) (n : ℕ) :
    restrictIntegral.{u}.obj (localHomology liftedCoefficient.{u} S n) ≅
      localHomology integralCoefficient.{u} S n := by
  let P := TopPair.ofSubset (Sᶜ : Set (TopCat.of M))
  let e : P.singularHomology (restrictIntegral.{u}.obj liftedCoefficient.{u}) n ≅
      P.singularHomology integralCoefficient.{u} n :=
    { hom := P.singularHomologyCoefficientMap integralCoefficientIso.{u}.hom n
      inv := P.singularHomologyCoefficientMap integralCoefficientIso.{u}.inv n
      hom_inv_id := P.singularHomologyCoefficientMap_hom_inv_id integralCoefficientIso.{u} n
      inv_hom_id := P.singularHomologyCoefficientMap_inv_hom_id integralCoefficientIso.{u} n }
  exact relativeIntegralHomologyComparison P n ≪≫ e

private lemma integralLocalComparison_restriction {S T : Set M} (h : S ⊆ T) (n : ℕ) :
    restrictIntegral.{u}.map (localHomologyRestriction liftedCoefficient.{u} h n) ≫
        (integralLocalComparison M S n).hom =
      (integralLocalComparison M T n).hom ≫
        localHomologyRestriction integralCoefficient.{u} h n := by
  rw [localHomologyRestriction_def, localHomologyRestriction_def, integralLocalComparison,
    integralLocalComparison, Iso.trans_hom, Iso.trans_hom,
    ← Category.assoc, relativeIntegralHomologyComparison_naturality, Category.assoc,
    TopPair.singularHomologyMap_singularHomologyCoefficientMap]
  exact (Category.assoc _ _ _).symm

private theorem exists_liftedFundamentalClass {E : Type u} [T2Space M] [CompactSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
    {n : ℕ} (hd : finrank ℝ E = n) (o : HomologicalOrientation M E n) :
    ∃ μ : liftedHomology Z.{u} M n, IsFundamentalClass μ := by
  let α : ∀ x : M, (localHomology liftedCoefficient.{u} {x} n : ModuleCat.{u} Z.{u}) :=
    fun x ↦ (integralLocalComparison M {x} n).inv (o x).val
  obtain ⟨β, hβ⟩ := exists_localHomologyRestriction_eq_of_isCompact liftedCoefficient.{u} hd
    isCompact_univ α fun x _ ↦ by
      obtain ⟨U, hU, γ, hγ⟩ := exists_mem_nhds_localHomologyRestriction_eq_of_invariant
        integralCoefficient.{u} n (fun x ↦ (o x).val)
        (fun f ↦ by rw [← coe_localOrientationTransport, o.localOrientationTransport_apply]) x
      refine ⟨U, mem_nhdsWithin_of_mem_nhds hU, (integralLocalComparison M U n).inv γ,
        fun y hy _ ↦ ?_⟩
      apply (ModuleCat.mono_iff_injective (integralLocalComparison M {y} n).hom).1 inferInstance
      have eq := congrArg (fun f ↦ ModuleCat.Hom.hom f
        ((integralLocalComparison M U n).inv γ))
        (integralLocalComparison_restriction M (singleton_subset_iff.2 hy) n)
      let b := (integralLocalComparison M U n).inv γ
      change (integralLocalComparison M {y} n).hom
          (restrictIntegral.{u}.map
            (localHomologyRestriction liftedCoefficient.{u} (singleton_subset_iff.2 hy) n) b) =
        (integralLocalComparison M {y} n).hom (α y)
      simpa only [ModuleCat.comp_apply, Iso.inv_hom_id_apply, α, hγ y hy, b] using eq
  obtain ⟨μ, hμ⟩ := (singularHomologyπ_compl_univ_bijective M liftedCoefficient.{u} n).2 β
  refine ⟨μ, (isFundamentalClass_iff _).2 fun x ↦ ?_⟩
  have hloc : singularHomologyToLocalHomology liftedCoefficient.{u} x n μ = α x :=
    (singularHomologyToLocalHomology_apply liftedCoefficient.{u} x μ).trans <|
      (congrArg (fun z ↦ localHomologyRestriction liftedCoefficient.{u} (subset_univ {x}) n z)
        hμ).trans (hβ x (mem_univ x))
  change Submodule.span Z.{u} ({singularHomologyToLocalHomology liftedCoefficient.{u} x n μ} :
    Set (localHomology liftedCoefficient.{u} {x} n : ModuleCat.{u} Z.{u})) = ⊤
  rw [hloc]
  rw [Submodule.span_singleton_eq_top_iff]
  intro z
  let ex := (integralLocalComparison M {x} n).toLinearEquiv
  have hs := (isLocalOrientation_iff_span_eq_top x n (o x).val).1 (o x).property
  rw [Submodule.span_singleton_eq_top_iff] at hs
  obtain ⟨a, ha⟩ := hs (ex z)
  refine ⟨ULift.up a, ex.injective ?_⟩
  let L : ModuleCat.{u} Z.{u} := localHomology liftedCoefficient.{u} {x} n
  let f : ℤ →+* Z.{u} := (ULift.ringEquiv : Z.{u} ≃+* ℤ).symm
  have hrestrict := ModuleCat.restrictScalars.smul_def' f (M := L) a (α x)
  have hx : ex (α x) = (o x).val :=
    (integralLocalComparison M {x} n).inv_hom_id_apply (o x).val
  refine (congrArg (fun t : (ModuleCat.restrictScalars f).obj L ↦ ex t) hrestrict.symm).trans
    ((ex.map_smul a (α x)).trans ?_)
  rw [hx]
  exact ha

variable {M} in
/-- A compact connected oriented four-manifold of finite CW type with vanishing first integral
homology and Euler characteristic two has the integral homology of a four-sphere. -/
theorem homologySphere_of_homologicalOrientation_of_isZero_one_of_eulerChar_eq_two
    [T2Space M] [CompactSpace M] [ConnectedSpace M] [FiniteCWType M]
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E M] (hd : finrank ℝ E = 4) (o : HomologicalOrientation M E 4)
    (h₁ : IsZero (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))) (hchi : eulerChar M = 2) :
    (∀ k : ℕ, k ≠ 0 → k ≠ 4 →
      IsZero (((singularHomologyFunctor (ModuleCat.{u} ℤ) k).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))) ∧
    Nonempty (((singularHomologyFunctor (ModuleCat.{u} ℤ) 4).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M) ≅ ModuleCat.of ℤ (ULift.{u} ℤ)) := by
  obtain ⟨μ, hμ⟩ := exists_liftedFundamentalClass M hd o
  exact integralHomologySphere_of_fundamentalClass M hd hμ h₁ hchi

/-- A compact simply connected topological four-manifold of finite CW type and Euler
characteristic two has the integral homology of a four-sphere. -/
theorem homologySphere_of_simplyConnected_of_eulerChar_eq_two
    [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    [SimplyConnectedSpace M] [FiniteCWType M] (hchi : eulerChar M = 2) :
    (∀ k : ℕ, k ≠ 0 → k ≠ 4 →
      IsZero (((singularHomologyFunctor (ModuleCat.{u} ℤ) k).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))) ∧
    Nonempty (((singularHomologyFunctor (ModuleCat.{u} ℤ) 4).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M) ≅ ModuleCat.of ℤ (ULift.{u} ℤ)) := by
  let E := ULift.{u} (EuclideanSpace ℝ (Fin 4))
  let : ChartedSpace E M := ChartedSpace.ofFinrankEq (𝕜 := ℝ)
    (E := EuclideanSpace ℝ (Fin 4)) M (by simp [E])
  have hd : finrank ℝ E = 4 := by simp [E]
  obtain ⟨x⟩ : Nonempty M := inferInstance
  let o := HomologicalOrientation.ofSimplyConnectedSpace (E := E) x
    (LocalOrientation.nonempty hd x).some
  exact homologySphere_of_homologicalOrientation_of_isZero_one_of_eulerChar_eq_two hd o
    (integralHomologyOne_isZero M) hchi

end TauCeti
