/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import TauCeti.Geometry.Lie.TestFunction.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Geometry.Lie.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.Riemannian.LieGroup.Haar
import TauCeti.Geometry.Manifold.Riemannian.LieGroup.LeftInvariant
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.TestFunction

/-!
# Test functions on a Lie group from test functions in coordinates

Let `G` be a σ-compact real Lie group with a left Haar measure `μ`, and `Θ : F → G` a map from a
finite-dimensional vector space that is a local diffeomorphism at `x₀`, for instance the
exponential map or a product of one-parameter subgroups at `0`. For a smooth function `φ` on `F`
with compact support near `x₀` there is a test function `a` on `G` with

`∫ a(g) f(g) dμ(g) = ∫ φ(t) f(Θ t) dt` for every function `f` on `G`

(`TauCeti.LieTestFunction.exists_forall_integral_smul_eq_of_isLocalDiffeomorphAt`). This is
`PartialDiffeomorph.exists_lieTestFunction_integral_eq` for the volume of a left-invariant
Riemannian metric, which is a multiple of `μ`.
-/

public section

open Bundle MeasureTheory Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [SigmaCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasureSpace F] [BorelSpace F] [(volume : Measure F).IsAddHaarMeasure]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- **Test functions from coordinates.** Let `Θ : F → G` be a local diffeomorphism at `x₀` from a
finite-dimensional vector space to a σ-compact Lie group with left Haar measure `μ`. There is a
neighbourhood `W` of `x₀` such that for every smooth `φ` with compact support in `W` the image of
`φ(t) dt` under `Θ` is `a μ` for a test function `a` on `G` supported in the image of the support of
`φ`. -/
theorem LieTestFunction.exists_forall_integral_smul_eq_of_isLocalDiffeomorphAt
    (μ : Measure G) [μ.IsHaarMeasure] {Θ : F → G} {x₀ : F}
    (hΘ : IsLocalDiffeomorphAt 𝓘(ℝ, F) I ∞ Θ x₀) :
    ∃ W ∈ 𝓝 x₀, ∀ φ : F → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ W →
      ∃ a : LieTestFunction I G, tsupport a ⊆ Θ '' tsupport φ ∧
        ∀ f : G → V, ∫ g, a g • f g ∂μ = ∫ t, φ t • f (Θ t) := by
  have : FiniteDimensional ℝ E :=
    (hΘ.mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv.finiteDimensional
  have : IsManifold I 1 G := .of_le (n := ∞) (by simp)
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace H G
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SecondCountableTopology G := ChartedSpace.secondCountable_of_sigmaCompact H G
  -- The volume of a left-invariant metric is a Haar measure.
  obtain ⟨g, hg⟩ := exists_leftInvariantMetric (I := I) (G := G) (m := ∞) (n := ∞) le_rfl
  let : RiemannianBundle (fun x : G ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle I ∞ E (fun x : G ↦ TangentSpace I x) :=
    Bundle.instIsContMDiffRiemannianBundle g
  have : IsContinuousRiemannianBundle E (fun x : G ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  have : (riemannianVolume I G).IsHaarMeasure :=
    isHaarMeasure_riemannianVolume_of_inner_mfderiv_mul_left hg
  let b := Module.finBasis ℝ F
  set c := μ.haarScalarFactor (riemannianVolume I G) with hc
  set c' := (volume : Measure F).addHaarScalarFactor b.addHaar with hc'
  have hc0 : c ≠ 0 := (Measure.haarScalarFactor_pos_of_isHaarMeasure _ _).ne'
  obtain ⟨Φ, hx₀, -, hΘΦ⟩ := hΘ.exists_partialDiffeomorph_eqOn Filter.univ_mem
  refine ⟨Φ.source, Φ.open_source.mem_nhds hx₀, fun φ hφ hφc hφs ↦ ?_⟩
  obtain ⟨a, ha, hint⟩ :=
    Φ.exists_lieTestFunction_integral_eq (V := V) b hφ.contDiffOn hφc hφs
  let k : ℂ := ((c' / c : ℝ) : ℂ)
  refine ⟨k • a, ?_, fun f ↦ ?_⟩
  · rw [(hΘΦ.mono hφs).image_eq]
    exact (tsupport_smul_subset_right (fun _ ↦ k) a).trans ha
  · have hφΘ : (fun t ↦ φ t • f (Θ t)) = fun t ↦ φ t • f (Φ t) := funext fun t ↦ by
      by_cases ht : t ∈ tsupport φ
      · rw [hΘΦ (hφs ht)]
      · simp [image_eq_zero_of_notMem_tsupport ht]
    rw [hφΘ, Measure.isMulLeftInvariant_eq_smul μ (riemannianVolume I G),
      Measure.isAddLeftInvariant_eq_smul (volume : Measure F) b.addHaar, ← hc, ← hc',
      integral_smul_nnreal_measure, integral_smul_nnreal_measure, ← hint]
    have hk (g : G) : (k • a) g • f g = (c' / c : ℝ) • a g • f g := by
      rw [← Complex.coe_smul, ← smul_assoc]
      simp [k]
    have hcc' : (c * (c' / c) : ℝ) = c' := mul_div_cancel₀ _ (NNReal.coe_ne_zero.2 hc0)
    simp only [hk, integral_smul, NNReal.smul_def, smul_smul, hcc']

end TauCeti
