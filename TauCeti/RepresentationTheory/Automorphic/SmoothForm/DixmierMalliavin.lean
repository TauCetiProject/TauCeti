/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import TauCeti.Geometry.Lie.TestFunction.Adelic.Basic
public import TauCeti.Geometry.Lie.TestFunction.Basic
public import TauCeti.RepresentationTheory.Automorphic.SmoothForm.Stage
import TauCeti.Geometry.Lie.TestFunction.Adelic.Idempotent
import TauCeti.RepresentationTheory.Automorphic.SmoothForm.GroupAction
import TauCeti.RepresentationTheory.Automorphic.UniformGrowth.Frechet
import TauCeti.RepresentationTheory.Continuous.Integrated.DixmierMalliavin

/-!
# Smooth automorphic forms are sums of smoothed smooth automorphic forms

Let `G` be a σ-compact real Lie group, `D` a locally profinite group, `H` a height on `G × D` and
`Γ` a subgroup of `G × D`. For an open level `J`, an exponent `N` and an ideal `𝔞` of the centre of
the enveloping algebra stable under the adjoint action of `G`, the space
`UniformGrowthStage.smoothAutomorphicStage I H Γ J N 𝔞` is a smooth Fréchet representation of `G`.
The Dixmier–Malliavin theorem (`ContRepresentation.exists_forall_apply_eq_sum_integral_smul`)
therefore writes each of its elements as a finite sum

`f(x) = ∑ i, ∫ aᵢ(y) Fᵢ(x (y, 1)) dμ(y)`

with test functions `aᵢ` on `G` and `Fᵢ` in the same space: the level, the exponent and the ideal do
not change.

If `G` has finitely many components, every smooth automorphic form lies in such a space for a
compact open `J`. Tensoring the `aᵢ` with the normalized indicator `e_J` of `J` gives adelic test
functions `Φᵢ` with `f = ∑ i, R(Φᵢ) Fᵢ`. So a statement about the functions `R(Φ) F`, for an adelic
test function `Φ` and a smooth automorphic form `F`, which is stable under sums holds for all smooth
automorphic forms.

## Main results

* `TauCeti.UniformGrowthStage.exists_toSmooth_eq_sum_integral_of_mem_smoothAutomorphicStage`: the
  factorization for fixed level, exponent and ideal.
* `TauCeti.adelicSmoothFunctions.exists_eq_sum_integral_toFunction_mul`: if `G` has finitely
  many components, every smooth automorphic form is a finite sum of smooth automorphic forms
  smoothed by adelic test functions.

## References

* J. Dixmier and P. Malliavin, *Factorisations de fonctions et de vecteurs indéfiniment
  différentiables*, Bull. Sci. Math. (2) 102 (1978), 307–330, Theorem 3.3.
* J. Bernstein, B. Krötz, *Smooth Fréchet globalizations of Harish-Chandra modules*,
  Israel J. Math. 199 (2014), 45–111, §2.5.
-/

public section

open Filter MeasureTheory Topology
open scoped ContDiff Manifold TensorProduct

namespace TauCeti

open adelicSmoothFunctions _root_.TauCeti.UniversalEnvelopingAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]
  [SigmaCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {D : Type*} [Group D] [TopologicalSpace D] [ContinuousConstSMul (ConjAct D) D]
  {H : GroupHeight (G × D)} {Γ : Subgroup (G × D)} {J : Subgroup D} {N : ℝ}
  (μ : Measure G) [μ.IsHaarMeasure] {U : Set G}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance 100] LieRing.ofAssociativeRing

/-- **Dixmier–Malliavin for automorphic forms of fixed level, exponent and ideal.** Let `G` be a
σ-compact real Lie group, `J` open and `𝔞` stable under the adjoint action. Every `f` in
`smoothAutomorphicStage I H Γ J N 𝔞` is a finite sum `f(x) = ∑ i, ∫ aᵢ(y) Fᵢ(x (y, 1)) dμ(y)` with
test functions `aᵢ` on `G` supported in a given neighbourhood `U` of `1` and `Fᵢ` in the same
space. -/
theorem UniformGrowthStage.exists_toSmooth_eq_sum_integral_of_mem_smoothAutomorphicStage
    {𝔞 : Ideal (Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)))}
    (h𝔞 : ∀ g, 𝔞.map (Lie.centerAd I G g) ≤ 𝔞) (hJ : IsOpen (J : Set D)) (hU : U ∈ 𝓝 1)
    {f : UniformGrowthStage I H Γ J N} (hf : f ∈ smoothAutomorphicStage I H Γ J N 𝔞) :
    ∃ (n : ℕ) (a : Fin n → LieTestFunction I G) (F : Fin n → UniformGrowthStage I H Γ J N),
      (∀ i, tsupport (a i) ⊆ U) ∧ (∀ i, F i ∈ smoothAutomorphicStage I H Γ J N 𝔞) ∧
        ∀ x, (toSmooth I H Γ J N f).val x =
          ∑ i, ∫ y, a i y * (toSmooth I H Γ J N (F i)).val (x * (y, 1)) ∂μ := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have := completeSpace_smoothAutomorphicStage (I := I) (H := H) (Γ := Γ) (N := N) (𝔞 := 𝔞) hJ
  have : IsUniformAddGroup (smoothAutomorphicStage I H Γ J N 𝔞) :=
    (smoothAutomorphicStage I H Γ J N 𝔞).toAddSubgroup.isUniformAddGroup
  have : LocallyConvexSpace ℝ (smoothAutomorphicStage I H Γ J N 𝔞) :=
    IsInducing.locallyConvexSpace
      (f := (smoothAutomorphicStage I H Γ J N 𝔞).subtype.restrictScalars ℝ) .subtypeVal
  have := instFirstCountableTopology (I := I) (H := H) (Γ := Γ) (J := J) (N := N)
  have : FirstCountableTopology (smoothAutomorphicStage I H Γ J N 𝔞) :=
    IsInducing.subtypeVal.firstCountableTopology
  let π := smoothAutomorphicStageContRepresentation H Γ J N h𝔞
  obtain ⟨n, a, F, ha, h⟩ := ContRepresentation.exists_forall_apply_eq_sum_integral_smul
    (I := I) (π := π) μ
    (fun f X ↦ ⟨_, tendsto_slope_smoothAutomorphicStageContRepresentation h𝔞 f X⟩) hU ⟨f, hf⟩
  refine ⟨n, a, fun i ↦ F i, ha, fun i ↦ (F i).property, fun x ↦ ?_⟩
  -- Evaluation at `x` is a continuous functional on the stage.
  let T : smoothAutomorphicStage I H Γ J N 𝔞 →L[ℂ] ℂ :=
    { toFun f := (toSmooth I H Γ J N f).val x
      map_add' f f' := by simp
      map_smul' c f := by simp
      cont := (continuous_toSmooth_apply x).comp continuous_subtypeVal }
  simpa [T, π, Prod.mul_def] using h T

omit [ContinuousConstSMul (ConjAct D) D] in
/-- **Every smooth automorphic form is a finite sum of smoothed smooth automorphic forms.** Let `G`
be a σ-compact real Lie group with finitely many components and `D` a locally profinite group. Every
smooth automorphic form is `∑ i, R(Φᵢ) Fᵢ` with adelic test functions `Φᵢ` and smooth automorphic
forms `Fᵢ` for the same height and the same group `Γ`, where
`(R(Φ) F)(x) = ∫ Φ(p) F(x p) d(μ × m)(p)`. -/
theorem adelicSmoothFunctions.exists_eq_sum_integral_toFunction_mul
    [IsTopologicalGroup G] [Finite (G ⧸ Subgroup.connectedComponentOfOne G)] [NonarchimedeanGroup D]
    [WeaklyLocallyCompactSpace D] [T2Space D] [MeasurableSpace D] [BorelSpace D] (m : Measure D)
    [m.IsHaarMeasure] [SFinite m] {f : adelicSmoothFunctions I G D}
    (hf : f ∈ smoothAutomorphicForms I H Γ) :
    ∃ (n : ℕ) (Φ : Fin n → AdelicTestFunction I G D) (F : Fin n → smoothAutomorphicForms I H Γ),
      ∀ x, f.val x =
        ∑ i, ∫ p, AdelicTestFunction.toFunction I G D (Φ i) p * (F i).val.val (x * p)
          ∂μ.prod m := by
  obtain ⟨J', N, 𝔞, h𝔞, hstab, f₀, hf₀, rfl⟩ :=
    mem_smoothAutomorphicForms_iff_exists_stable_stage.1 hf
  -- Shrink the level to a compact open subgroup `J`.
  obtain ⟨J, hJ, hJJ'⟩ := NonarchimedeanGroup.isCoinitial_isCompact_openSubgroup J'
  obtain ⟨n, a, F, -, hF, h⟩ :=
    UniformGrowthStage.exists_toSmooth_eq_sum_integral_of_mem_smoothAutomorphicStage μ hstab
      J.isOpen Filter.univ_mem (UniformGrowthStage.inclusion_mem_smoothAutomorphicStage
        (J' := J.toSubgroup) (le_refl Γ) hJJ' (Asymptotics.isBigO_refl _ _) le_rfl hf₀)
  have hm : IsUnit (HaarMeasureWithValues.ofMeasureRCLike ℂ m (J.toCompactOpens hJ)) :=
    HaarMeasureWithValues.isUnit_ofMeasureRCLike_apply ℂ m J hJ
  refine ⟨n, fun i ↦ AdelicTestFunction.levelTestFunction hm (a i), fun i ↦
    ⟨_, UniformGrowthStage.toSmooth_mem_smoothAutomorphicForms (hF i)⟩, fun x ↦ ?_⟩
  rw [UniformGrowthStage.toSmooth_inclusion] at h
  rw [h x]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine ((AdelicTestFunction.integral_levelTestFunction_smul μ hm (a i)
    (Φ := fun p ↦ (UniformGrowthStage.toSmooth I H Γ J.toSubgroup N (F i)).val (x * p))
      fun g u hu ↦ ?_)).symm
  have := congrArg (fun φ ↦ φ.val (x * (g, 1)))
    (UniformGrowthStage.finiteRightTranslate_toSmooth_eq_self (F i) hu)
  simpa [finiteRightTranslate_apply, Prod.mul_def] using this

end TauCeti
