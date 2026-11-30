/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.LieSmoothVector.Topology.Action
import TauCeti.Geometry.Lie.Adjoint.Representation.Basic

/-!
# Smoothness of translated derived words

Every derived word evaluated on a translated smooth vector gives a smooth orbit
coordinate with values in the original normed space
(`ContRepresentation.contMDiff_wordAction_lieSmoothVectorsAction_apply`). The theorem allows
an arbitrary family of derivations, with no finiteness or spanning hypothesis. For a finite
family, finitely many of these coordinates assemble into a smooth orbit of a finite word jet,
which is how `TauCeti.RepresentationTheory.Continuous.LieSmoothVector.Topology.SmoothOrbit`
tests the lifted orbit against continuous real functionals. The proof rewrites the translated
word by `wordAction_mul_lieSmoothVectorsAction` in its pointwise form.
-/

open scoped ContDiff Manifold

namespace ContRepresentation

open TauCeti TauCeti.Lie

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {R : Type*} [CommRing R] [Algebra ℝ R] [Module R V] [IsScalarTower ℝ R V]
  [ContinuousConstSMul R V]
  {π : ContRepresentation R G V} {ι : Type*}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

private theorem contMDiff_translate_varyingWord [T2Space G]
    {Y : G → ι → LeftInvariantDerivation I G}
    (hY : ∀ j, ContMDiff I 𝓘(ℝ, LeftInvariantDerivation I G) ∞ fun g ↦ Y g j)
    (v : lieSmoothVectors I π) (w : List ι)
    (L : Module.End R (lieSmoothVectors I π)) :
    ContMDiff I 𝓘(ℝ, V) ∞ fun g ↦ π g (L (wordAction I π (Y g) w v) : V) := by
  classical
  induction w generalizing L with
  | nil =>
    simp only [wordAction_nil, one_apply_eq_self]
    exact (isLieSmoothVector_iff I π).1 ((mem_lieSmoothVectors I π).1 (L v).property)
  | cons j w ih =>
    let : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
      finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
    let b := Module.finBasis ℝ (LeftInvariantDerivation I G)
    have h (i : _) : ContMDiff I 𝓘(ℝ, V) ∞ fun g ↦
        (b.repr (Y g j) i) • π g
          (L (lieSmoothVectorsDerivative I π (b i) (wordAction I π (Y g) w v)) : V) := by
      simpa only [Pi.smul_def', Function.comp_apply, LinearMap.coe_toContinuousLinearMap',
        Module.Basis.coord_apply, LinearMap.comp_apply] using
        ((b.coord i).toContinuousLinearMap.contDiff.contMDiff.comp (hY j)).smul
          (ih (L ∘ₗ lieSmoothVectorsDerivative I π (b i)))
    refine (ContMDiff.sum (t := Finset.univ) fun i _ ↦ h i).congr fun g ↦ ?_
    rw [wordAction_cons, mul_apply_eq_comp]
    conv_lhs => rw [← b.sum_repr (Y g j), lieSmoothVectorsDerivative_sum_smul]
    simp

/-- Applying a fixed derived word to a translated smooth vector is smooth in the
ambient normed space. -/
public theorem contMDiff_wordAction_lieSmoothVectorsAction_apply
    (X : ι → LeftInvariantDerivation I G) (v : lieSmoothVectors I π) (w : List ι) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    ContMDiff I 𝓘(ℝ, V) ∞ fun g ↦ (wordAction I π X w (lieSmoothVectorsAction I π g v) : V) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  have hAd (j : ι) : ContMDiff I 𝓘(ℝ, LeftInvariantDerivation I G) ∞ fun g ↦
      Ad (I := I) g⁻¹ (X j) :=
    (contMDiff_Ad_apply (I := I) (G := G)).comp
      ((contMDiff_inv (I := I) (n := ∞)).prodMk contMDiff_const)
  refine (contMDiff_translate_varyingWord hAd v w 1).congr fun g ↦ ?_
  have h := DFunLike.congr_fun (wordAction_mul_lieSmoothVectorsAction (π := π) g X w) v
  simpa only [mul_apply_eq_comp, coe_lieSmoothVectorsAction_apply, one_apply_eq_self] using
    (congrArg Subtype.val h)

end ContRepresentation
