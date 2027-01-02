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
import TauCeti.Geometry.Lie.Subgroup.IdentityComponent
import TauCeti.Geometry.Lie.Subgroup.Open
import TauCeti.Geometry.Lie.TestFunction.Adelic.Integral
import TauCeti.Geometry.Lie.TestFunction.ExtendByZero
import TauCeti.MeasureTheory.Group.OpenSubgroup.Basic
import TauCeti.MeasureTheory.Group.OpenSubgroup.Compact
import TauCeti.RepresentationTheory.Automorphic.SmoothForm.GroupAction
import TauCeti.RepresentationTheory.Automorphic.UniformGrowth.Frechet
import TauCeti.RepresentationTheory.Continuous.Integrated.DixmierMalliavin
import TauCeti.Topology.Algebra.IsUniformGroup.Submodule

/-!
# Smooth automorphic forms are sums of smoothed smooth automorphic forms

Let `G` be a real Lie group, `D` a locally profinite group, `H` a height on `G × D` and `Γ` a
subgroup of `G × D`. For an open level `J`, an exponent `N` and an ideal `𝔞` of the centre of the
enveloping algebra, the space `UniformGrowthStage.smoothAutomorphicStage I H Γ J N 𝔞` is a Fréchet
space. The identity component of `G` acts trivially on the centre, so it acts on this space by right
translation, and the orbit maps are smooth. The Dixmier–Malliavin theorem
(`ContRepresentation.exists_forall_apply_eq_sum_integral_smul`) for the identity component
therefore writes each of its elements as a finite sum

`f(x) = ∑ i, ∫ aᵢ(y) Fᵢ(x (y, 1)) dμ(y)`

with test functions `aᵢ` on `G` and `Fᵢ` in the same space: the level, the exponent and the ideal do
not change.

Every smooth automorphic form lies in such a space for a compact open `J`. Let `D` have an s-finite
left Haar measure, for instance let `D` be second countable. Tensoring the `aᵢ` with the indicator
`e_J` of `J`, divided by the measure of `J`, gives adelic test functions `Φᵢ` with
`f = ∑ i, R(Φᵢ) Fᵢ`. So a statement about the functions `R(Φ) F`, for an adelic test function `Φ`
and a smooth automorphic form `F`, which is stable under sums holds for all smooth automorphic
forms.

## Main results

* `TauCeti.UniformGrowthStage.exists_toSmooth_eq_sum_integral_of_mem_smoothAutomorphicStage`: the
  factorization for fixed level, exponent and ideal.
* `TauCeti.adelicSmoothFunctions.exists_eq_sum_integral_toFunction_mul`: if the Haar measure of `D`
  is s-finite, every smooth automorphic form is a finite sum of smooth automorphic forms smoothed by
  adelic test functions.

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
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]
  {D : Type*} [Group D] [TopologicalSpace D] [ContinuousConstSMul (ConjAct D) D]
  {H : GroupHeight (G × D)} {Γ : Subgroup (G × D)} {J : Subgroup D} {N : ℝ}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance 100] LieRing.ofAssociativeRing

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
  {U : Set G}

/-- **Dixmier–Malliavin for automorphic forms of fixed level, exponent and ideal.** Let `G` be a
real Lie group, `J` open and `𝔞` an ideal of the centre of the enveloping algebra. Every `f` in
`smoothAutomorphicStage I H Γ J N 𝔞` is a finite sum `f(x) = ∑ i, ∫ aᵢ(y) Fᵢ(x (y, 1)) dμ(y)` with
test functions `aᵢ` on `G` supported in a given neighbourhood `U` of `1` and `Fᵢ` in the same
space. -/
theorem UniformGrowthStage.exists_toSmooth_eq_sum_integral_of_mem_smoothAutomorphicStage
    {𝔞 : Ideal (Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)))}
    (hJ : IsOpen (J : Set D)) (hU : U ∈ 𝓝 1)
    {f : UniformGrowthStage I H Γ J N} (hf : f ∈ smoothAutomorphicStage I H Γ J N 𝔞) :
    ∃ (n : ℕ) (a : Fin n → LieTestFunction I G) (F : Fin n → UniformGrowthStage I H Γ J N),
      (∀ i, tsupport (a i) ⊆ U) ∧ (∀ i, F i ∈ smoothAutomorphicStage I H Γ J N 𝔞) ∧
        ∀ x, (toSmooth I H Γ J N f).val x =
          ∑ i, ∫ y, a i y * (toSmooth I H Γ J N (F i)).val (x * (y, 1)) ∂μ := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have := completeSpace_smoothAutomorphicStage (I := I) (H := H) (Γ := Γ) (N := N) (𝔞 := 𝔞) hJ
  have : FirstCountableTopology (smoothAutomorphicStage I H Γ J N 𝔞) :=
    IsInducing.subtypeVal.firstCountableTopology
  -- Apply the theorem to the action of the identity component `K` of `G`.
  let K : OpenSubgroup G :=
    ⟨Subgroup.connectedComponentOfOne G, Subgroup.isOpen_connectedComponentOfOne I⟩
  let θ : K →* G := (K : Subgroup G).subtype
  have hθ (g : K) : θ g = g := rfl
  have hstable (g : K) : 𝔞.map (Lie.centerAd I G (θ g)) ≤ 𝔞 :=
    (Lie.map_centerAd_eq_of_mem_connectedComponent_one g.property 𝔞).le
  let π := smoothAutomorphicStageContRepresentationOfHom H Γ J N θ hstable
  have hUK : ((↑) : K → G) ⁻¹' U ∈ 𝓝 1 := continuous_subtypeVal.continuousAt.preimage_mem_nhds hU
  obtain ⟨n, a, F, ha, h⟩ := ContRepresentation.exists_forall_apply_eq_sum_integral_smul
    (I := I) (μ.comap ((↑) : K → G)) Submodule.span_univ (π := π)
    (fun f X _ ↦ ⟨_, tendsto_slope_smoothAutomorphicStageContRepresentationOfHom
      (K.contMDiff_subtypeVal.congr hθ) hstable f X⟩) hUK ⟨f, hf⟩
  -- The points and charts of `K` are by definition those of the open subset `K.toOpens`.
  let b i : LieTestFunction I G := LieTestFunction.extendByZero K.toOpens (a i)
  have hab i (φ : G → ℂ) : ∫ y, b i y • φ y ∂μ = ∫ y : K, a i y • φ y ∂μ.comap (↑) :=
    LieTestFunction.integral_extendByZero_smul K.toOpens K.isOpen.measurableSet μ (a i) φ
  refine ⟨n, b, fun i ↦ F i, fun i ↦ ?_, fun i ↦ (F i).property, fun x ↦ ?_⟩
  · exact (LieTestFunction.tsupport_extendByZero K.toOpens (a i)).subset.trans
      (Set.image_subset_iff.2 (ha i))
  -- Evaluation at `x` is a continuous functional on the stage.
  let T : smoothAutomorphicStage I H Γ J N 𝔞 →L[ℂ] ℂ :=
    { toFun f := (toSmooth I H Γ J N f).val x
      map_add' f f' := by simp
      map_smul' c f := by simp
      cont := (continuous_toSmooth_apply x).comp continuous_subtypeVal }
  simp only [← smul_eq_mul, hab]
  simpa [T, π, hθ, Prod.mul_def] using h T

omit [ContinuousConstSMul (ConjAct D) D] in
/-- **Every smooth automorphic form is a finite sum of smoothed smooth automorphic forms.** Let `G`
be a real Lie group with left Haar measure `μ` and `D` a locally profinite group with an s-finite
left Haar measure `m`, for instance with `D` second countable. Every smooth automorphic form is
`∑ i, R(Φᵢ) Fᵢ` with adelic test functions `Φᵢ` and smooth automorphic forms `Fᵢ` for the same
height and the same group `Γ`, where `(R(Φ) F)(x) = ∫ Φ(p) F(x p) d(μ × m)(p)`. -/
theorem adelicSmoothFunctions.exists_eq_sum_integral_toFunction_mul [NonarchimedeanGroup D]
    [WeaklyLocallyCompactSpace D] [MeasurableSpace D] [OpensMeasurableSpace D] (m : Measure D)
    [m.IsHaarMeasure] [SFinite m] {f : adelicSmoothFunctions I G D}
    (hf : f ∈ smoothAutomorphicForms I H Γ) :
    ∃ (n : ℕ) (Φ : Fin n → AdelicTestFunction I G D) (F : Fin n → smoothAutomorphicForms I H Γ),
      ∀ x, f.val x =
        ∑ i, ∫ p, AdelicTestFunction.toFunction I G D (Φ i) p * (F i).val.val (x * p)
          ∂μ.prod m := by
  obtain ⟨J', N, 𝔞, h𝔞, f₀, hf₀, rfl⟩ := mem_smoothAutomorphicForms_iff_exists_stage.1 hf
  -- Shrink the level to a compact open subgroup `J`.
  obtain ⟨J, hJ, hJJ'⟩ := NonarchimedeanGroup.isCoinitial_isCompact_openSubgroup J'
  obtain ⟨n, a, F, -, hF, h⟩ :=
    UniformGrowthStage.exists_toSmooth_eq_sum_integral_of_mem_smoothAutomorphicStage μ
      J.isOpen Filter.univ_mem (UniformGrowthStage.inclusion_mem_smoothAutomorphicStage
        (J' := J.toSubgroup) (le_refl Γ) hJJ' (Asymptotics.isBigO_refl _ _) le_rfl hf₀)
  -- Tensor the test functions with the multiple `e` of the indicator of `J` of integral `1`.
  let e : LocallyConstant.compactlySupported ℂ D ℂ :=
    ⟨(LocallyConstant.const D ((m.real (J : Set D))⁻¹ : ℂ)).indicator J.isClopen,
      LocallyConstant.indicator_mem_compactlySupported _ _ hJ⟩
  have he (u : D) : e.val u = (J : Set D).indicator (fun _ ↦ ((m.real (J : Set D))⁻¹ : ℂ)) u :=
    LocallyConstant.indicator_apply _ J.isClopen u
  have hint : ∫ u, e.val u ∂m = 1 := by
    simp_rw [he]
    rw [integral_indicator_const _ J.isOpen.measurableSet]
    simp [J.measureReal_ne_zero hJ m]
  refine ⟨n, fun i ↦ a i ⊗ₜ e, fun i ↦
    ⟨_, UniformGrowthStage.toSmooth_mem_smoothAutomorphicForms (hF i)⟩, fun x ↦ ?_⟩
  rw [UniformGrowthStage.toSmooth_inclusion] at h
  rw [h x]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have := AdelicTestFunction.integral_toFunction_tmul_smul_of_measure_ne_top (μ := μ) (m := m)
    (a i).hasCompactSupport.isCompact.measure_ne_top e
    (Φ := fun p ↦ (UniformGrowthStage.toSmooth I H Γ J.toSubgroup N (F i)).val (x * p))
    (φ := fun g ↦ (UniformGrowthStage.toSmooth I H Γ J.toSubgroup N (F i)).val (x * (g, 1)))
      fun g u hu ↦ ?_
  · simpa only [hint, smul_eq_mul, one_mul] using this.symm
  · have huJ : u ∈ J := by
      by_contra hJu
      exact hu (by rw [he, Set.indicator_of_notMem hJu])
    have := congrArg (fun φ ↦ φ.val (x * (g, 1)))
      (UniformGrowthStage.finiteRightTranslate_toSmooth_eq_self (F i) huJ)
    simpa [finiteRightTranslate_apply, Prod.mul_def] using this

end TauCeti
