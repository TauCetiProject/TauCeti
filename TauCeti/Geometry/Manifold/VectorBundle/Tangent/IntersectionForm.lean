/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality.IntersectionForm
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.SurfaceParity
import TauCeti.Algebra.CharP.Two
import TauCeti.Geometry.Manifold.Instances.Sphere.Basic
import TauCeti.Geometry.Manifold.ModelTransport.Boundaryless
import TauCeti.Geometry.Manifold.SmoothGoodCover.CircleBundle.TransitionSign
import TauCeti.Geometry.Manifold.TubularNeighborhood.PoincareDual
import TauCeti.Geometry.Manifold.VectorBundle.Associated.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Section.SmoothZero.Embedding
import TauCeti.Geometry.Manifold.VectorBundle.Section.SmoothZero.StiefelWhitney
import TauCeti.Topology.VectorBundle.Riemannian.Existence

/-!
# Integral lifts of the second Stiefel–Whitney class are characteristic

Let `X` be a closed oriented smooth four-manifold and let `c ∈ H²(X; ℤ)` be a class whose reduction
modulo two is the second Stiefel–Whitney class of `X`. Then `c` is characteristic for the
intersection form: `x · x ≡ ⟨c, x⟩ mod 2` for every `x ∈ H₂(X; ℤ)`
(`TauCeti.even_intersectionForm_self_add_singularKronecker`). Torsion in the homology of `X` is
allowed, `X` need not be connected, and its model may be any boundaryless model with corners on its
model space.

The proof is geometric. The class Poincaré dual to `x` is the first Chern class of a line bundle
`L`, and `x` is carried by the zero surface `f : Z → X` of a section transverse to zero:
`x = f_* z`. Hence `x · x + ⟨c, x⟩ = ⟨f^* c₁(L) + f^* c, z⟩`. By the exact sequence
`0 → TZ → f^* TX → f^* L → 0` the class `f^* c₁(L) + f^* c` is an integral lift of `w₂(TZ)`, and an
integral lift of `w₂` takes even values on a closed surface. This is carried out for the model
`𝓘(ℝ, E)`; a general boundaryless model `I` is replaced by it through the identity diffeomorphism
from `X` to its copy `TauCeti.BoundarylessModel I X`.

## References

* R. E. Gompf and A. I. Stipsicz, *4-Manifolds and Kirby Calculus*, Graduate Studies in
  Mathematics 20, AMS, 1999, Propositions 1.2.3 and 1.4.18.
* J. W. Milnor and J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton University Press, 1974, Section 11 (the formula of Wu).
-/

public section

noncomputable section

open Bundle Module CategoryTheory AlgebraicTopology Function Set
open scoped Manifold ContDiff EuclideanSpace

namespace TauCeti

variable {X E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

omit [T2Space X] [CompactSpace X] in
/-- If `f : Z → X` is a map from a closed surface with `f^* w₂(TX) = w₂(TZ) + f^* b mod 2`, and `c`
is an integral lift of `w₂(TX)`, then `⟨b, f_* z⟩ + ⟨c, f_* z⟩` is even: `f^* b + f^* c` is an
integral lift of `w₂(TZ)`. -/
private theorem even_singularKronecker_map_add_singularKronecker_map {Z Y : Type}
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [TopologicalSpace Z] [T2Space Z] [CompactSpace Z] [ChartedSpace Y Z] [IsManifold 𝓘(ℝ, Y) ∞ Z]
    (g : ContinuousRiemannianMetric E (TangentSpace 𝓘(ℝ, E) : X → Type))
    (h : ContinuousRiemannianMetric Y (TangentSpace 𝓘(ℝ, Y) : Z → Type)) (hY : finrank ℝ Y = 2)
    {b c : (TopCat.of X).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2}
    (hc : (TopCat.of X).singularCohomologyRingCoefficientMap (Int.castRingHom (ZMod 2)) 2
        ((TopCat.of X).uliftIntegralCohomologyEquiv 2 c) = tangentStiefelWhitneyClass g 2)
    {f : C(Z, X)}
    (hf : TopCat.singularCohomologyMap (TopCat.ofHom f) 2 (tangentStiefelWhitneyClass g 2) =
      tangentStiefelWhitneyClass h 2 +
        (TopCat.of Z).singularCohomologyRingCoefficientMap (Int.castRingHom (ZMod 2)) 2
          ((TopCat.of Z).uliftIntegralCohomologyEquiv 2
            (TopCat.singularCohomologyMap (TopCat.ofHom f) 2 b)))
    (z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of Z)) :
    Even ((((TopCat.of X).singularKronecker ℤ 2 b).hom
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
          (TopCat.ofHom f)).hom z)).down +
      (((TopCat.of X).singularKronecker ℤ 2 c).hom
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
          (TopCat.ofHom f)).hom z)).down) := by
  have key := even_singularKronecker_of_eq_tangentStiefelWhitneyClass_two hY h
    (c := TopCat.singularCohomologyMap (TopCat.ofHom f) 2 (b + c)) (by
      rw [map_add, map_add, map_add, TopCat.uliftIntegralCohomologyEquiv_naturality _ _ _ c,
        TopCat.singularCohomologyRingCoefficientMap_naturality, hc, hf, add_left_comm]
      exact (congrArg _ (add_self_eq_zero_of_charTwo (ZMod 2) _)).trans (add_zero _)) z
  rwa [TopCat.singularKronecker_naturality, map_add, ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.hom_add, LinearMap.add_apply, ULift.add_down] at key

section Line

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [FiniteDimensional ℂ F] [FiniteDimensional ℝ F]
  {L : X → Type} [TopologicalSpace (TotalSpace F L)] [∀ x, AddCommGroup (L x)]
  [∀ x, Module ℝ (L x)] [∀ x, Module ℂ (L x)] [∀ x, IsScalarTower ℝ ℂ (L x)]
  [∀ x, TopologicalSpace (L x)] [FiberBundle F L] [VectorBundle ℂ F L] [VectorBundle ℝ F L]
  [ContMDiffVectorBundle ∞ F L 𝓘(ℝ, E)]

variable (L) in
/-- The parity statement for a class `x` Poincaré dual to the first Chern class of a given smooth
complex line bundle `L`, by a generic section of `L`. -/
private theorem even_intersectionForm_self_add_singularKronecker_of_line
    (o : HomologicalOrientation X E 4) (hE : finrank ℝ E = 4)
    (hF : finrank ℂ F = 1)
    (g : ContinuousRiemannianMetric E (TangentSpace 𝓘(ℝ, E) : X → Type))
    {c : (TopCat.of X).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2}
    (hc : (TopCat.of X).singularCohomologyRingCoefficientMap (Int.castRingHom (ZMod 2)) 2
        ((TopCat.of X).uliftIntegralCohomologyEquiv 2 c) = tangentStiefelWhitneyClass g 2)
    {x : secondHomology X}
    (hx : o.secondPoincareDualEquiv hE rfl
      ((TopCat.of X).uliftIntegralCohomologyEquiv 2 (firstChernClass F L)) = x) :
    Even (o.intersectionForm hE rfl x x +
      (((TopCat.of X).singularKronecker ℤ 2 c).hom x).down) := by
  have : IsManifold 𝓘(ℝ, E) 1 X := .of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle 1 F L 𝓘(ℝ, E) := .of_le (n := ∞) (by simp)
  have hF' : finrank ℝ F = 2 := by rw [finrank_real_eq_two_mul_finrank_complex, hF]
  obtain ⟨s, _, _, f, hf, hreg, hrange⟩ := exists_contMDiffSection_smoothEmbedding_zero (E := E)
    (F := F) (EuclideanSpace ℝ (Fin 2)) L (by simp [hE, hF'])
  have hs : Continuous fun x ↦ TotalSpace.mk' F x (s x) := s.contMDiff.continuous
  have hcl : IsClosed {x | s x = 0} := hs.isClosed_setOf_snd_eq_zero (𝕜 := ℝ)
  have : CompactSpace {x | s x = 0} := isCompact_iff_compactSpace.1 hcl.isCompact
  have hfr : range f = {x | s x = 0} := by rw [hf, Subtype.range_coe]
  have hfc : IsClosed (range f) := by rw [hfr]; exact hcl
  have hc₁ : firstChernClass F L ∈ range ((TopPair.ofSubset
      ((range f)ᶜ : Set (TopCat.of X))).singularCohomologyπ
        (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2) := by
    rw [firstChernClass_eq_lineFirstChernClass hF, lineFirstChernClass_def]
    exact complexEulerClass_mem_range_singularCohomologyπ F L hF hs fun b hb h ↦
      hb (hfr.symm.subset h)
  -- The Poincaré dual of `c₁(L)` is carried by the zero surface of the section.
  obtain ⟨z, hz⟩ := f.exists_secondPoincareDualEquiv_eq_map hfc o hE hc₁
  obtain ⟨h⟩ := nonempty_continuousRiemannianMetric (F := EuclideanSpace ℝ (Fin 2))
    (E := (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) : {x | s x = 0} → Type))
  -- The self-intersection number is the evaluation of `c₁(L)` on its Poincaré dual.
  have hself := (o.intersectionForm_secondPoincareDualEquiv_left hE rfl
    ((TopCat.of X).uliftIntegralCohomologyEquiv 2 (firstChernClass F L)) x).trans
    ((TopCat.of X).singularKronecker_uliftIntegralCohomologyEquiv 2 (firstChernClass F L) x)
  rw [hx] at hself hz
  rw [hself, hz]
  have hfs (z) : s (f z) = 0 := hfr.subset (mem_range_self z)
  exact even_singularKronecker_map_add_singularKronecker_map g h finrank_euclideanSpace_fin hc
    (singularCohomologyMap_tangentStiefelWhitneyClass_two_eq_add_of_zeros (F := F) (L := L) g h
      (s := s) (s.contMDiff.of_le (by simp)) (f.contMDiff.of_le (by simp)) hfs
      (fun z ↦ hreg _ (hfs z))
      (f.isSmoothEmbedding.isImmersion.mfderiv_injective (by simp)) hrange) z

end Line

/-- The case of the model `𝓘(ℝ, E)` of `even_intersectionForm_self_add_singularKronecker`. -/
private theorem even_intersectionForm_self_add_singularKronecker_of_modelWithCornersSelf
    (o : HomologicalOrientation X E 4) (hE : finrank ℝ E = 4)
    (g : ContinuousRiemannianMetric E (TangentSpace 𝓘(ℝ, E) : X → Type))
    {c : (TopCat.of X).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2}
    (hc : (TopCat.of X).singularCohomologyRingCoefficientMap (Int.castRingHom (ZMod 2)) 2
        ((TopCat.of X).uliftIntegralCohomologyEquiv 2 c) = tangentStiefelWhitneyClass g 2)
    (x : secondHomology X) :
    Even (o.intersectionForm hE rfl x x +
      (((TopCat.of X).singularKronecker ℤ 2 c).hom x).down) := by
  have : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact E X
  -- The class Poincaré dual to `x` is the first Chern class of a smooth line.
  obtain ⟨Q, _, _, _, _, _, _, hu⟩ := exists_lineFirstChernClass_eq 𝓘(ℝ, E)
    (((TopCat.of X).uliftIntegralCohomologyEquiv 2).symm
      ((o.secondPoincareDualEquiv hE rfl).symm x))
  have : ContMDiffVectorBundle ∞ ℂ (AssociatedBundle Circle Q ℂ) 𝓘(ℝ, E) :=
    AssociatedBundle.contMDiffVectorBundle (𝕜 := ℝ) (𝓡 1)
  refine even_intersectionForm_self_add_singularKronecker_of_line (F := ℂ)
    (AssociatedBundle Circle Q ℂ) o hE (finrank_self ℂ) g hc ?_
  rw [firstChernClass_eq_lineFirstChernClass (finrank_self ℂ), hu, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]

/-- **Integral lifts of `w₂` are characteristic**: on a closed oriented smooth four-manifold `X`,
with any boundaryless model `I` on `E`, if the reduction modulo two of `c ∈ H²(X; ℤ)` is `w₂(TX)`,
then `x · x + ⟨c, x⟩` is even for every `x ∈ H₂(X; ℤ)`. -/
theorem even_intersectionForm_self_add_singularKronecker {X : Type} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [ChartedSpace E X] {I : ModelWithCorners ℝ E E} [I.Boundaryless]
    [IsManifold I ∞ X] (o : HomologicalOrientation X E 4) (hE : finrank ℝ E = 4)
    (g : ContinuousRiemannianMetric E (TangentSpace I : X → Type))
    {c : (TopCat.of X).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2}
    (hc : (TopCat.of X).singularCohomologyRingCoefficientMap (Int.castRingHom (ZMod 2)) 2
        ((TopCat.of X).uliftIntegralCohomologyEquiv 2 c) = tangentStiefelWhitneyClass g 2)
    (x : secondHomology X) :
    Even (o.intersectionForm hE rfl x x +
      (((TopCat.of X).singularKronecker ℤ 2 c).hom x).down) := by
  have : IsManifold I 1 X := .of_le (n := ∞) (by simp)
  -- Transport to the copy of `X` modelled on `𝓘(ℝ, E)`, along the identity `e`.
  let e : BoundarylessModel I X ≃ₜ X := (BoundarylessModel.homeomorph I X).symm
  let f : TopCat.of (BoundarylessModel I X) ⟶ TopCat.of X := TopCat.ofHom e.toContinuousMap
  obtain ⟨h⟩ := nonempty_continuousRiemannianMetric (F := E)
    (E := (TangentSpace 𝓘(ℝ, E) : BoundarylessModel I X → Type))
  have he : IsLocalDiffeomorph 𝓘(ℝ, E) I 1 e.toContinuousMap := by
    have := (BoundarylessModel.diffeomorph I (M := X) 1).symm.isLocalDiffeomorph
    rwa [BoundarylessModel.coe_diffeomorph_symm] at this
  have hw := singularCohomologyMap_tangentStiefelWhitneyClass_of_isLocalDiffeomorph g h he 2
  rw [← hc, ← TopCat.singularCohomologyRingCoefficientMap_naturality,
    ← TopCat.uliftIntegralCohomologyEquiv_naturality] at hw
  obtain ⟨y, rfl⟩ : ∃ y : secondHomology (BoundarylessModel I X),
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        f).hom y = x :=
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).mapIso
      (TopCat.isoOfHomeo (X := .of (BoundarylessModel I X)) (Y := .of X) e))
      |>.toLinearEquiv.surjective x
  have key := even_intersectionForm_self_add_singularKronecker_of_modelWithCornersSelf
    (o.comap e.isOpenEmbedding) hE h hw y
  rwa [← (o.comap e.isOpenEmbedding).intersectionForm_map_of_homeomorph hE rfl o hE e
    (o.mapFundamentalClass_comap hE e), TopCat.singularKronecker_naturality, ModuleCat.hom_comp,
    LinearMap.comp_apply] at key

end TauCeti
