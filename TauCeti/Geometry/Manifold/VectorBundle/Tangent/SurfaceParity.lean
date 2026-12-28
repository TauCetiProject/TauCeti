/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.IntegralCup.ULift
public import TauCeti.AlgebraicTopology.Cohomology.BaseChange
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.StiefelWhitney
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.OrientedSurface
import TauCeti.AlgebraicTopology.Cohomology.BaseChange.ZMod
import TauCeti.AlgebraicTopology.Singular.Additivity.HomExt
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.TopHomology
import TauCeti.Geometry.Manifold.Orientation.Homological
import TauCeti.Geometry.Manifold.Riemannian.Orientation.AlmostComplex
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Chern.StiefelWhitney
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.EulerClass
import TauCeti.Topology.VectorBundle.Riemannian.Existence

/-!
# Integral lifts of the second Stiefel–Whitney class of a closed surface

Let `S` be a closed surface, not necessarily connected or orientable, and let `c ∈ H²(S; ℤ)` be a
class whose reduction modulo two is `w₂(TS)`. Then `⟨c, z⟩` is even for every `z ∈ H₂(S; ℤ)`
(`TauCeti.even_singularKronecker_of_eq_tangentStiefelWhitneyClass_two`).

It suffices to treat a connected surface. If `H₂(S; ℤ)` is nonzero then `S` is orientable, hence has
an almost complex structure `J`, and `c₁(TS, J)` is another integral lift of `w₂(TS)`. The two lifts
differ by twice an integral class, and `⟨c₁(TS, J), [S]⟩ = χ(S) = 2 - 2 g` is even.

## References

* J. W. Milnor and J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton University Press, 1974, Corollary 11.12 and Problem 14-B.
-/

public section

noncomputable section

open Bundle Module CategoryTheory AlgebraicTopology
open scoped Manifold ContDiff EuclideanSpace

namespace TauCeti

variable {S E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace S] [T2Space S] [CompactSpace S] [ChartedSpace E S] [IsManifold 𝓘(ℝ, E) ∞ S]

/-- The parity of an integral lift of `w₂(TS)` on a connected closed surface `S`. -/
private theorem even_singularKronecker_of_connectedSpace [ConnectedSpace S] (hE : finrank ℝ E = 2)
    (g : ContinuousRiemannianMetric E (TangentSpace 𝓘(ℝ, E) : S → Type))
    {c : (TopCat.of S).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2}
    (hc : (TopCat.of S).singularCohomologyRingCoefficientMap (Int.castRingHom (ZMod 2)) 2
        ((TopCat.of S).uliftIntegralCohomologyEquiv 2 c) = tangentStiefelWhitneyClass g 2)
    (z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of S)) :
    Even (((TopCat.of S).singularKronecker ℤ 2 c).hom z).down := by
  by_cases hz : z = 0
  · simp [hz]
  have : IsManifold 𝓘(ℝ, E) 1 S := .of_le (n := ∞) (by simp)
  -- A nonzero top class orients `S`, and an oriented Riemannian surface is almost complex.
  obtain ⟨⟨o'⟩⟩ := (orientable_iff_nonempty_homologicalOrientation hE).2
    (nonempty_homologicalOrientation_of_ne_zero hE hz)
  obtain ⟨g'⟩ := nonempty_contMDiffRiemannianMetric (IB := 𝓘(ℝ, E)) (n := ⊤) (F := E)
    (E := fun x : S ↦ TangentSpace 𝓘(ℝ, E) x)
  let : RiemannianBundle (fun x : S ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g'.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : S ↦ TangentSpace 𝓘(ℝ, E) x) :=
    Bundle.instIsContMDiffRiemannianBundle g'
  have := FiniteCWType.of_isManifold (I := 𝓘(ℝ, E)) S
  let J := (o'.reindex (finCongr hE)).rightAngleAlmostComplexStructure
  have : Fact (finrank ℝ E = 2 * finrank ℂ ℂ) := ⟨by simp [hE]⟩
  let o := (J.orientation hE).toHomologicalOrientation (n := 1) hE
  have hw := (J.toContMDiff ⊤)
    |>.tangentStiefelWhitneyClass_two_eq_singularCohomologyRingCoefficientMap_firstChernClass ℂ g
  rw [← hc] at hw
  obtain ⟨d, rfl⟩ := TopCat.singularCohomologyRingCoefficientMap_intCast_eq_iff.1 hw
  have hχ := J.evalFundamentalClass_firstChernClass_eq_eulerChar ⊤ ℂ hE
  have hχ' := (J.orientation hE).eulerChar_eq_two_sub_two_mul_genus hE
  -- `z` is a multiple of the fundamental class of the orientation of `J`.
  obtain ⟨k, hk⟩ := (o.fundamentalClassEquiv hE).surjective z
  rw [HomologicalOrientation.fundamentalClassEquiv_apply] at hk
  rw [HomologicalOrientation.evalFundamentalClass_apply,
    HomologicalOrientation.mapFundamentalClass_id, hχ'] at hχ
  -- The fundamental class, read in the source of the Kronecker pairing: the homology of the
  -- simplicial set of `S`, where `o.fundamentalClass hE` lives, is by definition the value of
  -- `singularHomologyFunctor` at `S`, so `hk` and `hχ` restate as `hu` and `hχu`.
  let u : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
    (TopCat.of S) := o.fundamentalClass hE
  have hu : z = k • u := hk.symm
  have hχu : (((TopCat.of S).singularKronecker ℤ 2 (firstChernClass ℂ
      (J.toContMDiff ⊤).toContinuousComplexStructure.Fiber)).hom u).down =
      2 - 2 * RiemannSurface.genus S := hχ
  rw [hu]
  simp only [map_add, map_zsmul, ModuleCat.hom_add, LinearMap.add_apply, ULift.add_down,
    ULift.smul_down, two_nsmul, hχu, smul_eq_mul]
  exact (Even.add (by simp [Int.even_sub]) ⟨_, rfl⟩).mul_left k

/-- **Integral lifts of `w₂` take even values on a closed surface**: if the reduction modulo two of
`c ∈ H²(S; ℤ)` is `w₂(TS)`, then `⟨c, z⟩` is even for every `z ∈ H₂(S; ℤ)`. The surface need not be
connected or orientable. -/
theorem even_singularKronecker_of_eq_tangentStiefelWhitneyClass_two (hE : finrank ℝ E = 2)
    (g : ContinuousRiemannianMetric E (TangentSpace 𝓘(ℝ, E) : S → Type))
    {c : (TopCat.of S).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2}
    (hc : (TopCat.of S).singularCohomologyRingCoefficientMap (Int.castRingHom (ZMod 2)) 2
        ((TopCat.of S).uliftIntegralCohomologyEquiv 2 c) = tangentStiefelWhitneyClass g 2)
    (z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of S)) :
    Even (((TopCat.of S).singularKronecker ℤ 2 c).hom z).down := by
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace E S
  -- The parity of the pairing with `c`, a morphism out of `H₂(S; ℤ)`.
  let p : ModuleCat.of ℤ (ULift.{0} ℤ) ⟶ ModuleCat.of ℤ (ULift.{0} (ZMod 2)) := ModuleCat.ofHom
    ((ULift.moduleEquiv.symm.toLinearMap ∘ₗ (Int.castAddHom (ZMod 2)).toIntLinearMap) ∘ₗ
      ULift.moduleEquiv.toLinearMap)
  have hp {m : ULift.{0} ℤ} : p.hom m = 0 ↔ Even m.down := by
    simp [p, ULift.ext_iff, ZMod.intCast_eq_zero_iff_even]
  have key : (TopCat.of S).singularKronecker ℤ 2 c ≫ p = 0 := by
    refine singularHomologyFunctor_obj_hom_ext_of_iSup_eq_top
      ConnectedComponents.pairwise_disjoint_opens ConnectedComponents.iSup_opens fun C ↦ ?_
    have : CompactSpace C.opens :=
      isCompact_iff_compactSpace.1 (ConnectedComponents.isClopen_opens C).isClosed.isCompact
    obtain ⟨h⟩ := nonempty_continuousRiemannianMetric (F := E)
      (E := (TangentSpace 𝓘(ℝ, E) : C.opens → Type))
    have : IsManifold 𝓘(ℝ, E) 1 C.opens := .of_le (n := ∞) (by simp)
    -- The restriction of `c` to the component `C` reduces to `w₂(TC)`.
    have hC := singularCohomologyMap_tangentStiefelWhitneyClass_of_isLocalDiffeomorph g h
      (f := ContinuousMap.subtypeVal (C.opens : Set S)) isLocalDiffeomorph_subtype_val 2
    rw [← hc, ← TopCat.singularCohomologyRingCoefficientMap_naturality,
      ← TopCat.uliftIntegralCohomologyEquiv_naturality] at hC
    rw [Limits.comp_zero, ← Category.assoc, ← TopCat.singularKronecker_naturality]
    refine ModuleCat.hom_ext <| LinearMap.ext fun y ↦ ?_
    rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply]
    exact hp.2 (even_singularKronecker_of_connectedSpace hE h hC y)
  have hz := congrArg (fun φ ↦ φ.hom z) key
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply] at hz
  exact hp.1 hz

end TauCeti
