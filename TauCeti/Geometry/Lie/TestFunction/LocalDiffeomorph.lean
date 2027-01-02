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
import TauCeti.Geometry.Lie.Subgroup.Open
import TauCeti.Geometry.Lie.TestFunction.ExtendByZero
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.Riemannian.LieGroup.Haar
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.TestFunction
import TauCeti.MeasureTheory.Group.OpenSubgroup.Basic
import TauCeti.Topology.Algebra.Group.OpenSubgroup.SigmaCompact

/-!
# Test functions on a Lie group from test functions in coordinates

Let `G` be a real Lie group with a left Haar measure `μ`, and `Θ : F → G` a map from a
finite-dimensional vector space with an additive Haar measure `ν` that is a local diffeomorphism at
`x₀`, for instance the exponential map or a product of one-parameter subgroups at `0`. For a smooth
function `φ` on `F` with support near `x₀` there is a test function `a` on `G` with

`∫ a(g) f(g) dμ(g) = ∫ φ(t) f(Θ t) dν(t)` for every function `f` on `G`

(`TauCeti.LieTestFunction.exists_forall_integral_smul_eq_of_isLocalDiffeomorphAt`). For a
σ-compact group this is `PartialDiffeomorph.exists_lieTestFunction_integral_eq` for a Riemannian
metric whose volume is a Haar measure, hence a multiple of `μ`. In general one replaces `G` by a
σ-compact open subgroup containing `Θ x₀`.
-/

public section

open Bundle MeasureTheory Set Topology
open scoped ContDiff Manifold

universe v

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [MeasurableSpace G] [BorelSpace G]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- The case of a σ-compact group in
`LieTestFunction.exists_forall_integral_smul_eq_of_isLocalDiffeomorphAt`. -/
private theorem exists_forall_integral_smul_eq_of_sigmaCompactSpace [FiniteDimensional ℝ E]
    [SigmaCompactSpace G] (μ : Measure G) [μ.IsHaarMeasure] (ν : Measure F) [ν.IsAddHaarMeasure]
    (Φ : PartialDiffeomorph 𝓘(ℝ, F) I F G ∞) {φ : F → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Φ.source) :
    ∃ a : LieTestFunction I G, tsupport a ⊆ Φ '' tsupport φ ∧
      ∀ {V : Type v} [NormedAddCommGroup V] [NormedSpace ℂ V] (f : G → V),
        ∫ g, a g • f g ∂μ = ∫ t, φ t • f (Φ t) ∂ν := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : LocallyCompactSpace G := Manifold.locallyCompact_of_finiteDimensional I
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SecondCountableTopology G := ChartedSpace.secondCountable_of_sigmaCompact H G
  obtain ⟨_, _, _, _, _⟩ := exists_riemannianBundle_isHaarMeasure_riemannianVolume
    (I := I) (G := G) (m := ∞) (n := ∞) le_rfl
  let b := Module.finBasis ℝ F
  let c := μ.haarScalarFactor (riemannianVolume I G)
  let c' := ν.addHaarScalarFactor b.addHaar
  have hc0 : (c : ℂ) ≠ 0 := by
    exact_mod_cast (Measure.haarScalarFactor_pos_of_isHaarMeasure _ _).ne'
  have hμ : μ = c • riemannianVolume I G := Measure.isMulLeftInvariant_eq_smul _ _
  have hν : ν = c' • b.addHaar := Measure.isAddLeftInvariant_eq_smul _ _
  obtain ⟨a, ha, hint⟩ := Φ.exists_lieTestFunction_integral_eq b hφ.contDiffOn hφc hφs
  refine ⟨((c' : ℂ) / c) • a, (tsupport_smul_subset_right (fun _ ↦ (c' : ℂ) / c) a).trans ha,
    fun {V} _ _ f ↦ ?_⟩
  -- Both sides are multiples of the two sides of `hint`.
  have hl : ∫ g, (((c' : ℂ) / c) • a) g • f g ∂μ =
      (c' : ℂ) • ∫ g, a g • f g ∂riemannianVolume I G := by
    have h (g : G) : ((c' / c : ℂ) • a) g • f g = (c' / c : ℂ) • a g • f g := by simp [mul_smul]
    rw [hμ, integral_smul_nnreal_measure, NNReal.smul_def, ← Complex.coe_smul]
    simp only [h, integral_smul]
    rw [smul_smul, mul_div_cancel₀ _ hc0]
  have hr : ∫ t, φ t • f (Φ t) ∂ν = (c' : ℂ) • ∫ t, φ t • f (Φ t) ∂b.addHaar := by
    rw [hν, integral_smul_nnreal_measure, NNReal.smul_def, Complex.coe_smul]
  rw [hl, hr, hint f]

/-- **Test functions from coordinates.** Let `Θ : F → G` be a local diffeomorphism at `x₀` from a
finite-dimensional vector space with additive Haar measure `ν` to a Lie group with left Haar measure
`μ`. There is a neighbourhood `W` of `x₀` such that for every smooth `φ` with support in `W` the
image of `φ(t) dν(t)` under `Θ` is `a μ` for a test function `a` on `G` supported in the image of
the support of `φ`. The same `a` serves for functions `f` with values in any normed space. -/
theorem LieTestFunction.exists_forall_integral_smul_eq_of_isLocalDiffeomorphAt
    (μ : Measure G) [μ.IsHaarMeasure] (ν : Measure F) [ν.IsAddHaarMeasure] {Θ : F → G} {x₀ : F}
    (hΘ : IsLocalDiffeomorphAt 𝓘(ℝ, F) I ∞ Θ x₀) :
    ∃ W ∈ 𝓝 x₀, ∀ φ : F → ℂ, ContDiff ℝ ∞ φ → tsupport φ ⊆ W →
      ∃ a : LieTestFunction I G, tsupport a ⊆ Θ '' tsupport φ ∧
        ∀ {V : Type v} [NormedAddCommGroup V] [NormedSpace ℂ V] (f : G → V),
          ∫ g, a g • f g ∂μ = ∫ t, φ t • f (Θ t) ∂ν := by
  have : FiniteDimensional ℝ (TangentSpace I (Θ x₀)) :=
    (hΘ.mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv.finiteDimensional
  have : FiniteDimensional ℝ E := (tangentSpaceCastModel I (Θ x₀)).toLinearEquiv.finiteDimensional
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : LocallyCompactSpace G := Manifold.locallyCompact_of_finiteDimensional I
  -- Let `U` be a σ-compact open subgroup containing `Θ x₀`, and restrict `Θ` to a map into `U`.
  obtain ⟨U, hxU, hU⟩ := (isCompact_singleton (x := Θ x₀)).isSigmaCompact.exists_openSubgroup
  have : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.1 hU
  obtain ⟨Φ, hx₀, -, hΘΦ⟩ := hΘ.exists_partialDiffeomorph_eqOn Filter.univ_mem
  -- The points and charts of `U` are by definition those of the open subset `U.toOpens`.
  let ι : PartialDiffeomorph I I U G ∞ := .subtypeVal I ∞ U.toOpens ⟨(1 : U)⟩
  have hιs : ι.symm.source = U := PartialDiffeomorph.subtypeVal_target U.toOpens _
  have hι {g : G} (hg : g ∈ U) : ι.symm g = ⟨g, hg⟩ :=
    PartialDiffeomorph.subtypeVal_symm_apply U.toOpens _ hg
  let Ψ : PartialDiffeomorph 𝓘(ℝ, F) I F U ∞ := Φ.trans ι.symm
  have hΨs : Ψ.source = Φ.source ∩ Φ ⁻¹' U := by rw [PartialDiffeomorph.trans_source, hιs]
  have hxΨ : x₀ ∈ Ψ.source := hΨs ▸ ⟨hx₀, by simpa [← hΘΦ hx₀] using hxU⟩
  have hΨ {t : F} (ht : t ∈ Ψ.source) : (Ψ t : G) = Θ t := by
    rw [hΨs] at ht
    rw [hΘΦ ht.1, PartialDiffeomorph.coe_trans, Function.comp_apply, hι ht.2]
  -- For a bounded neighbourhood the supports are compact.
  refine ⟨Ψ.source ∩ Metric.closedBall x₀ 1, Filter.inter_mem (Ψ.open_source.mem_nhds hxΨ)
    (Metric.closedBall_mem_nhds x₀ one_pos), fun φ hφ hφW ↦ ?_⟩
  have hφc : HasCompactSupport φ := (isCompact_closedBall x₀ 1).of_isClosed_subset
    (isClosed_tsupport φ) (hφW.trans inter_subset_right)
  have hφs : tsupport φ ⊆ Ψ.source := hφW.trans inter_subset_left
  obtain ⟨a, ha, hint⟩ :=
    exists_forall_integral_smul_eq_of_sigmaCompactSpace (μ.comap (↑)) ν Ψ hφ hφc hφs
  refine ⟨extendByZero U.toOpens a, ?_, fun {V} _ _ f ↦ ?_⟩
  · refine (tsupport_extendByZero U.toOpens a).subset.trans ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨t, ht, rfl⟩ := ha hx
    exact ⟨t, ht, (hΨ (hφs ht)).symm⟩
  · refine (integral_extendByZero_smul U.toOpens U.isOpen.measurableSet μ a f).trans
      ((hint fun x ↦ f x).trans ?_)
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    by_cases ht : t ∈ tsupport φ
    · simp only [hΨ (hφs ht)]
    · simp [image_eq_zero_of_notMem_tsupport ht]

end TauCeti
