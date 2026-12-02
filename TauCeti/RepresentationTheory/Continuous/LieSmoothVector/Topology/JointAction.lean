/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.LieSmoothVector.Topology.Action
import TauCeti.Geometry.Lie.Adjoint.Representation.Basic

/-!
# Joint continuity of the action on smooth vectors

The group action on the space of smooth vectors is jointly continuous for the word
seminorm topology whenever the original action is jointly continuous. Adjoint
covariance reduces each word derivative of a translate to a translate of a word
with continuously varying Lie algebra entries.

## References

* J. Bernstein, B. Krötz, *Smooth Fréchet globalizations of Harish-Chandra modules*,
  Israel J. Math. 199 (2014), §2.1.
-/

open scoped ContDiff Manifold

namespace ContRepresentation.LieSmoothSpace

open Filter Topology TauCeti TauCeti.Lie

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] [T2Space G] [BoundarylessManifold I G]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 V] [SMulCommClass ℝ 𝕜 V]
  [NormedAlgebra ℝ 𝕜] [IsScalarTower ℝ 𝕜 V]
  {π : ContRepresentation 𝕜 G V} {ι : Type*} [Fintype ι]
  {X : ι → LeftInvariantDerivation I G}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

private theorem continuous_derivative_of_continuous
    (hX : Submodule.span ℝ (Set.range X) = ⊤) {A : Type*} [TopologicalSpace A]
    {Y : A → LeftInvariantDerivation I G} {u : A → LieSmoothSpace I π X}
    (hY : Continuous Y) (hu : Continuous u) :
    Continuous fun z ↦
      (ofSmooth (lieSmoothVectorsDerivative I π (Y z) (u z).toSmooth) : LieSmoothSpace I π X) := by
  classical
  let : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let b := Module.finBasis ℝ (LeftInvariantDerivation I G)
  have hmem (i : _) : b i ∈ Submodule.span ℝ (Set.range X) := by simp [hX]
  let D i := derivative I π X (b i) (hmem i)
  have hcont : Continuous fun z ↦
      ∑ i, algebraMap ℝ 𝕜 (b.repr (Y z) i) • D i (u z) := by
    apply continuous_finsetSum _ fun i _ ↦ ?_
    exact ((continuous_algebraMap ℝ 𝕜).comp
      ((b.coord i).continuous_of_finiteDimensional.comp hY)).smul ((D i).continuous.comp hu)
  refine hcont.congr fun z ↦ LieSmoothSpace.ext ?_
  rw [← linearEquiv_apply, map_sum]
  simp only [map_smul, linearEquiv_apply, D, toSmooth_derivative]
  conv_rhs => rw [← b.sum_repr (Y z), lieSmoothVectorsDerivative_sum_smul]
  simp

private theorem continuous_wordAction_of_continuous
    (hX : Submodule.span ℝ (Set.range X) = ⊤) {A : Type*} [TopologicalSpace A]
    {Y : A → ι → LeftInvariantDerivation I G} {u : A → LieSmoothSpace I π X}
    (hY : ∀ i, Continuous fun z ↦ Y z i) (hu : Continuous u) (w : List ι) :
    Continuous fun z ↦
      (ofSmooth (wordAction I π (Y z) w (u z).toSmooth) : LieSmoothSpace I π X) := by
  induction w with
  | nil =>
    simpa only [wordAction_nil, one_apply_eq_self] using hu
  | cons i w ih =>
    simpa only [wordAction_cons, mul_apply_eq_comp] using
      continuous_derivative_of_continuous hX (hY i) ih

/-- Joint continuity of the action on the original representation gives joint continuity
of the action on its smooth vectors in the word-seminorm topology. -/
public theorem continuous_contRepresentation_apply_prod
    (hX : Submodule.span ℝ (Set.range X) = ⊤)
    (hπ : Continuous fun p : G × V ↦ π p.1 p.2) :
    Continuous fun p : G × LieSmoothSpace I π X ↦ contRepresentation I π X hX p.1 p.2 := by
  let f (p : G × LieSmoothSpace I π X) := contRepresentation I π X hX p.1 p.2
  have hw (w : List ι) : Continuous fun p ↦ (wordAction I π X w (f p).toSmooth : V) := by
    have hAd (i : ι) : Continuous fun p : G × LieSmoothSpace I π X ↦
        Ad (I := I) p.1⁻¹ (X i) :=
      (contMDiff_Ad_apply (I := I) (G := G)).continuous.comp
        (((contMDiff_inv (I := I) (n := ∞)).continuous.comp continuous_fst).prodMk
          continuous_const)
    have hword := continuous_wordAction_of_continuous hX hAd continuous_snd w
    have hc := hπ.comp (continuous_fst.prodMk ((inclusion I π X).continuous.comp hword))
    refine hc.congr fun p ↦ ?_
    simp only [f, Function.comp_apply, inclusion_apply, toSmooth_contRepresentation_apply,
      coe_wordAction_lieSmoothVectorsAction_apply]
  refine continuous_iff_continuousAt.2 fun p ↦ tendsto_nhds.2 fun k ↦ ?_
  simp only [seminormFamily_apply, wordSeminorm_apply, toSmooth_sub, map_sub, Submodule.coe_sub]
  simpa only [Finset.sum_const_zero] using
    tendsto_finsetSum (Finset.univ : Finset (BoundedWord ι k)) fun w _ ↦
      tendsto_iff_norm_sub_tendsto_zero.1 (hw (List.ofFn w.2)).continuousAt

end ContRepresentation.LieSmoothSpace
