/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Sobolev.TransformationGroup
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CovariantDerivative.Exterior
public import TauCeti.Geometry.Symplectic.AtiyahBott.Sobolev
import TauCeti.Geometry.Manifold.DifferentialForm.MapCoeff.Section
import TauCeti.Geometry.Manifold.VectorBundle.Associated.AdPairing
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.AdjointSection
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Exterior
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.SectionTopology
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Integral.TopForm
import TauCeti.Geometry.Manifold.VectorBundle.Trivial
import TauCeti.Geometry.Symplectic.AtiyahBott.DeformationCohomology

/-!
# The Atiyah–Bott form on Sobolev spaces and gauge transformations

Let `P → Σ` be a principal `G`-bundle over a closed oriented surface, `κ` an `Ad`-invariant bilinear
form on the Lie algebra of `G`, and `Θ` a connection form on `P`. For `s > 1` the Atiyah–Bott form
`Ω(a, b) = ∫_Σ κ(a ∧ b)` is a continuous bilinear form on `H^s(T^*Σ ⊗ ad P)`
(`TauCeti.AssociatedBundle.sobolevAtiyahBottForm`). This file proves the two properties of `Ω` by
which it descends to gauge equivalence classes of flat connections of class `H^s`.

* The infinitesimal gauge transformations `d_Θ ξ`, for `ξ ∈ H^(s + 1)(ad P)`, are orthogonal to the
  one-forms `b` of class `H^s` with `d_Θ b = 0`. For smooth forms this is Stokes' theorem,
  `∫_Σ κ(d_Θ ξ ∧ b) = -∫_Σ κ(d_Θ b, ξ)`, and both sides are continuous in `ξ` and `b`.
* The gauge transformations of class `H^(s + 1)`, the elements of
  `TauCeti.AssociatedBundle.sobolevGaugeTransformationGroup`, act on the connections `Θ + a` by
  affine maps whose linear parts preserve `Ω`. For a smooth gauge transformation `u` the linear part
  is the action of `Ad(u)`, and the exponentials of sections of class `H^(s + 1)` are limits of
  smooth gauge transformations.

## Main results

* `TauCeti.AssociatedBundle.sobolevAtiyahBottForm_sobolevCovariantDerivativeCLM_eq_zero`: exact
  one-forms are orthogonal to closed ones.
* `TauCeti.AssociatedBundle.exists_forall_apply_eq_add_and_sobolevAtiyahBottForm_eq`: gauge
  transformations of class `H^(s + 1)` are affine symplectic.

## References

* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, §9 and §14.
* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, arXiv:dg-ga/9411006, §2.
-/

public section

noncomputable section

open Bundle Function MeasureTheory Module TauCeti
open scoped Manifold ContDiff
open TauCeti.Lie (AdjointModule)

namespace TauCeti.AssociatedBundle

open PrincipalBundle SmoothBundleForm

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  normedAddCommGroupFormToForm normedSpaceFormToForm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [CompactSpace M]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  {P : M → Type*} [TopologicalSpace (TotalSpace G P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle G P] [∀ x, MulAction Gᵐᵒᵖ (P x)] [PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P 𝓘(ℝ, E) IG]
  [ContMDiffVectorBundle ∞ (AdjointModule IG G) (AdjointBundle IG G P) 𝓘(ℝ, E)]
  {κ : EG →L[ℝ] EG →L[ℝ] ℝ}
  (hκ : ∀ (g : G) (u v : EG), κ (Lie.adjointContinuousLinearMap (I := IG) g u)
    (Lie.adjointContinuousLinearMap (I := IG) g v) = κ u v)
  (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin 2))
  {Θ : SmoothForm (𝓘(ℝ, E).prod IG) (ManifoldTotalSpace G P) EG 1} (hΘ : IsConnectionForm Θ)

local notation "I₀" => 𝓘(ℝ, E)

variable [MeasurableSpace E] [BorelSpace E] {ι μ ν : Type*} [Fintype ι] [Fintype μ] [Fintype ν]
  (A : SquareChartPartition ι 𝓘(ℝ, E) (AdjointModule IG G →L[ℝ] ℝ)
    (fun x ↦ AdjointBundle IG G P x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
  (B : SquareChartPartition μ 𝓘(ℝ, E) ((E →L[ℝ] AdjointModule IG G) →L[ℝ] ℝ)
    (fun x : M ↦ (TangentSpace 𝓘(ℝ, E) x →L[ℝ] AdjointBundle IG G P x) →L[ℝ]
      DensityBundle 𝓘(ℝ, E) M x))
  (C : SquareChartPartition ν 𝓘(ℝ, E) ((E [⋀^Fin 2]→L[ℝ] AdjointModule IG G) →L[ℝ] ℝ)
    (fun x : M ↦ (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] AdjointBundle IG G P x) →L[ℝ]
      DensityBundle 𝓘(ℝ, E) M x))
  {s t : ℝ} (hs : finrank ℝ E < 2 * s)

/-! ### Infinitesimal gauge directions -/

omit [CompactSpace M] [MeasurableSpace E] [BorelSpace E] in
/-- The pairing `κ(c, ξ)` of a two-form and a section of `ad P`, computed in the fibres of
`ad P`. -/
private theorem mapCoeffSection_adPairingSection_apply (hκs : ∀ u v, κ u v = κ v u)
    (c : adTensorialForms G P I₀ IG 2) (ξ : adTensorialForms G P I₀ IG 0) (x : M) :
    mapCoeffSection 2 (adPairingSection P I₀ κ hκ) x (adTensorialZeroFormsEquivSection ξ x)
        ((adTensorialFormsEquivAdjointBundleForms G P I₀ IG 2 c).toContMDiffSection x) =
      (adPairing κ hκ c ξ).val x := by
  refine ContinuousAlternatingMap.ext fun w ↦ ?_
  obtain ⟨p⟩ := nonempty_fiber_of_nonempty G P x
  obtain ⟨v, hv⟩ : ∃ v : Fin 2 → TangentSpace (𝓘(ℝ, E).prod IG)
      (ManifoldTotalSpace.homeomorph G P ⟨x, p⟩),
      (fun i ↦ mfderiv (𝓘(ℝ, E).prod IG) I₀ (ManifoldTotalSpace.proj G P) _ (v i)) = w := by
    choose v hv using fun i ↦ (ManifoldTotalSpace.isSubmersion_proj ∞ G P I₀ IG).surjective_mfderiv
      (by simp) (ManifoldTotalSpace.homeomorph G P ⟨x, p⟩) (w i)
    exact ⟨v, funext hv⟩
  rw [mapCoeffSection_apply_apply,
    toContMDiffSection_apply, coe_adTensorialFormsEquivAdjointBundleForms, ← hv]
  refine (congrArg₂ (fun u v ↦ adPairingSection P I₀ κ hκ x u v)
    (adTensorialZeroFormsEquivSection_apply_eq_mk ξ p)
    (adjointBundleForm_apply_mfderiv (mem_adTensorialForms.1 c.property) p v)).trans ?_
  have h := adPairing_apply_mfderiv (hκ := hκ) (η := c) (η' := ξ)
    (ManifoldTotalSpace.homeomorph G P ⟨x, p⟩) v
  rw [ManifoldTotalSpace.proj_homeomorph] at h
  refine .trans ?_ h.symm
  rw [SmoothForm.wedgeWith_apply_zero_right, hκs]
  exact adPairingSection_mk_mk _ _ _ _

/-- For a smooth section `ξ` of `ad P`, the functional `c ↦ ∫_Σ κ(c, ξ)` on smooth two-forms with
values in `ad P` extends continuously to the two-forms of every Sobolev order. -/
private theorem exists_clm_integralTopFormₗ_adPairing (hκs : ∀ u v, κ u v = κ v u) (t : ℝ)
    (ξ : adTensorialForms G P I₀ IG 0) :
    ∃ L : C.sobolevSpace t →L[ℝ] ℝ, ∀ c : adTensorialForms G P I₀ IG 2,
      L (C.ofContMDiffSection t
          (adTensorialFormsEquivAdjointBundleForms G P I₀ IG 2 c).toContMDiffSection) =
        SmoothForm.integralTopFormₗ o (adPairing κ hκ c ξ) := by
  obtain ⟨n, ⟨D⟩⟩ := exists_squareChartPartition (I := 𝓘(ℝ, E))
    (F := (E [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] ℝ)
    (V := fun x : M ↦ (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] Trivial M ℝ x) →L[ℝ]
      DensityBundle 𝓘(ℝ, E) M x)
  have hT := (mapCoeffSection 2 (adPairingSection P I₀ κ hκ)).contMDiff.clm_bundle_apply
    (adTensorialZeroFormsEquivSection ξ).contMDiff
  refine ⟨D.sobolevIntegralTopFormL t o ∘L C.sobolevMapCLM D hT t, fun c ↦ ?_⟩
  rw [ContinuousLinearMap.comp_apply, SquareChartPartition.sobolevMapCLM_ofContMDiffSection,
    SquareChartPartition.sobolevIntegralTopFormL_ofContMDiffSection,
    SmoothForm.integralTopFormₗ_apply]
  refine congrArg (integralTopForm o) (funext fun x ↦ ?_)
  rw [ContMDiffSection.clmApply_apply]
  exact mapCoeffSection_adPairingSection_apply hκ hκs c ξ x

/-- **Exact one-forms are orthogonal to closed ones for the Atiyah–Bott form**: `Ω(d_Θ ξ, b) = 0`
for `ξ ∈ H^(s + 1)(ad P)` and `b ∈ H^s(T^*Σ ⊗ ad P)` with `d_Θ b = 0`, for a symmetric `κ`. -/
theorem sobolevAtiyahBottForm_sobolevCovariantDerivativeCLM_eq_zero
    (hκs : ∀ u v, κ u v = κ v u) (ht : t + 1 ≤ s) (ξ : A.sobolevSpace (s + 1))
    {b : B.sobolevSpace s}
    (hb : haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
      (covariantDerivative (F := AdjointModule IG G) Θ).sobolevExteriorCovDerivCLM B C ht b = 0) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    sobolevAtiyahBottForm hκ o B hs ((covariantDerivative (F := AdjointModule IG G)
      Θ).sobolevCovariantDerivativeCLM A B (le_refl (s + 1)) ξ) b = 0 := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  let β : EG →L[ℝ] EG →L[ℝ] EG := GroupLieAlgebra.bracketCLM IG G
  have hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆ := GroupLieAlgebra.bracketCLM_apply IG G
  refine (A.denseRange_ofContMDiffSection (s + 1)).induction_on
    (p := fun ξ ↦ sobolevAtiyahBottForm hκ o B hs ((covariantDerivative (F := AdjointModule IG G)
      Θ).sobolevCovariantDerivativeCLM A B (le_refl (s + 1)) ξ) b = 0) ξ
    (isClosed_eq (by fun_prop) continuous_const) fun σ ↦ ?_
  obtain ⟨ξ, rfl⟩ := adTensorialZeroFormsEquivSection.surjective σ
  obtain ⟨L, hL⟩ := exists_clm_integralTopFormₗ_adPairing hκ o C hκs t ξ
  -- `∫ κ(d_Θ b, ξ) = -Ω(d_Θ ξ, b)` holds for smooth `b`, hence for all `b` by density.
  have key : ∀ b : B.sobolevSpace s, L ((covariantDerivative (F := AdjointModule IG G)
      Θ).sobolevExteriorCovDerivCLM B C ht b) = -sobolevAtiyahBottForm hκ o B hs
        ((covariantDerivative (F := AdjointModule IG G) Θ).sobolevCovariantDerivativeCLM A B
          (le_refl (s + 1)) (A.ofContMDiffSection (s + 1) (adTensorialZeroFormsEquivSection ξ)))
        b := by
    refine congrFun ((denseRange_ofContMDiffSection_adTensorialOneFormsEquivSection B s).equalizer
      (by fun_prop) (by fun_prop) (funext fun η ↦ ?_))
    rw [comp_apply, comp_apply, CovariantDerivative.sobolevExteriorCovDerivCLM_ofContMDiffSection,
      smoothExteriorCovDeriv_adTensorialOneFormsEquivSection hβ hΘ, hL,
      integralTopFormₗ_adPairing_adCovariantExtDeriv hκ o hβ hκs hΘ,
      CovariantDerivative.sobolevCovariantDerivativeCLM_ofContMDiffSection,
      smoothCovariantDerivative_adTensorialZeroFormsEquivSection hβ hΘ,
      sobolevAtiyahBottForm_ofContMDiffSection]
  have h := key b
  rw [hb, map_zero] at h
  exact neg_eq_zero.1 h.symm

/-! ### Gauge transformations -/

/-- The linear part of a smooth gauge transformation preserves the Atiyah–Bott form. -/
private theorem sobolevAtiyahBottForm_sobolevMapCLM_gaugeActionOneForm (u : gaugeGroup G P I₀ IG)
    (a b : B.sobolevSpace s) :
    sobolevAtiyahBottForm hκ o B hs
        (B.sobolevMapCLM B (gaugeActionOneForm (AdjointModule IG G) u).contMDiff s a)
        (B.sobolevMapCLM B (gaugeActionOneForm (AdjointModule IG G) u).contMDiff s b) =
      sobolevAtiyahBottForm hκ o B hs a b := by
  refine B.eq_of_forall_ofContMDiffSection B (f := fun a b ↦ sobolevAtiyahBottForm hκ o B hs
      (B.sobolevMapCLM B (gaugeActionOneForm (AdjointModule IG G) u).contMDiff s a)
      (B.sobolevMapCLM B (gaugeActionOneForm (AdjointModule IG G) u).contMDiff s b))
    (f' := fun a b ↦ sobolevAtiyahBottForm hκ o B hs a b) (by fun_prop) (by fun_prop)
    (fun σ τ ↦ ?_) a b
  obtain ⟨η, rfl⟩ := adTensorialOneFormsEquivSection.surjective σ
  obtain ⟨η', rfl⟩ := adTensorialOneFormsEquivSection.surjective τ
  rw [SquareChartPartition.sobolevMapCLM_contMDiff_ofContMDiffSection,
    SquareChartPartition.sobolevMapCLM_contMDiff_ofContMDiffSection,
    clmApply_gaugeActionOneForm_adTensorialOneFormsEquivSection,
    clmApply_gaugeActionOneForm_adTensorialOneFormsEquivSection,
    sobolevAtiyahBottForm_ofContMDiffSection, sobolevAtiyahBottForm_ofContMDiffSection,
    atiyahBottForm_gaugePullback]

/-- The exponential of a section of class `H^(s + 1)` is an affine map whose linear part preserves
the Atiyah–Bott form. -/
private theorem exists_forall_sobolevGaugeExp_eq_add_and_sobolevAtiyahBottForm_eq
    (ξ : A.sobolevSpace (s + 1)) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    letI e := (covariantDerivative (F := AdjointModule IG G) Θ).sobolevGaugeExp A B
      (oneFormAction I₀ IG P (AdjointModule IG G)) hs
    ∃ L : B.sobolevSpace s →L[ℝ] B.sobolevSpace s, (∀ a, e ξ a = L a + e ξ 0) ∧
      ∀ a b, sobolevAtiyahBottForm hκ o B hs (L a) (L b) = sobolevAtiyahBottForm hκ o B hs a b := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  have : T2Space G := IG.t2Space_of_lieGroup ∞
  let e := (covariantDerivative (F := AdjointModule IG G) Θ).sobolevGaugeExp A B
    (oneFormAction I₀ IG P (AdjointModule IG G)) hs
  change ∃ L : B.sobolevSpace s →L[ℝ] B.sobolevSpace s, (∀ a, e ξ a = L a + e ξ 0) ∧ _
  obtain ⟨L, hL⟩ : ∃ L : B.sobolevSpace s →L[ℝ] B.sobolevSpace s, ∀ a, e ξ a = L a + e ξ 0 :=
    ⟨_, fun a ↦ by
      simp only [e, CovariantDerivative.sobolevGaugeExp_def, ContinuousLinearMap.affineExp_def,
        map_zero, zero_add]; rfl⟩
  refine ⟨L, hL, fun a b ↦ ?_⟩
  have he (a : B.sobolevSpace s) : Continuous fun ξ ↦ e ξ a - e ξ 0 := by
    have h := (CovariantDerivative.contDiff_sobolevGaugeExp (n := 0)
      (covariantDerivative (F := AdjointModule IG G) Θ) A B
      (oneFormAction I₀ IG P (AdjointModule IG G)) hs).continuous
    exact (h.comp (Continuous.prodMk_left a)).sub (h.comp (Continuous.prodMk_left 0))
  rw [eq_sub_iff_add_eq.2 (hL a).symm, eq_sub_iff_add_eq.2 (hL b).symm]
  refine (A.denseRange_ofContMDiffSection (s + 1)).induction_on
    (p := fun ξ ↦ sobolevAtiyahBottForm hκ o B hs (e ξ a - e ξ 0) (e ξ b - e ξ 0) =
      sobolevAtiyahBottForm hκ o B hs a b) ξ
    (isClosed_eq ((sobolevAtiyahBottForm hκ o B hs).continuous₂.comp ((he a).prodMk (he b)))
      continuous_const) fun σ ↦ ?_
  obtain ⟨ξ, rfl⟩ := adTensorialZeroFormsEquivSection.surjective σ
  simp only [e, sobolevGaugeExp_ofContMDiffSection_eq_sobolevGaugeTransform hΘ B A hs,
    sobolevGaugeTransform_def, map_zero, zero_add, add_sub_cancel_right]
  exact sobolevAtiyahBottForm_sobolevMapCLM_gaugeActionOneForm hκ o B hs _ a b

/-- **Gauge transformations of class `H^(s + 1)` are affine symplectic**: an element of
`sobolevGaugeTransformationGroup` is an affine map of `H^s(T^*Σ ⊗ ad P)` whose linear part preserves
the Atiyah–Bott form. -/
theorem exists_forall_apply_eq_add_and_sobolevAtiyahBottForm_eq
    {g : B.sobolevSpace s ≃ₜ B.sobolevSpace s}
    (hg : g ∈ sobolevGaugeTransformationGroup hΘ A B hs) :
    ∃ L : B.sobolevSpace s →L[ℝ] B.sobolevSpace s, (∀ a, g a = L a + g 0) ∧
      ∀ a b, sobolevAtiyahBottForm hκ o B hs (L a) (L b) = sobolevAtiyahBottForm hκ o B hs a b := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  refine sobolevGaugeTransformationGroup_induction hΘ A B hs (p := fun g ↦
    ∃ L : B.sobolevSpace s →L[ℝ] B.sobolevSpace s, (∀ a, g a = L a + g 0) ∧ ∀ a b,
      sobolevAtiyahBottForm hκ o B hs (L a) (L b) = sobolevAtiyahBottForm hκ o B hs a b)
    (fun ξ ↦ ?_) (fun u ↦ ?_) (fun g h hg hh ↦ ?_) hg
  · simp only [CovariantDerivative.sobolevGaugeExpHomeomorph_apply]
    exact exists_forall_sobolevGaugeExp_eq_add_and_sobolevAtiyahBottForm_eq hκ o hΘ A B hs ξ
  · refine ⟨B.sobolevMapCLM B (gaugeActionOneForm (AdjointModule IG G) u).contMDiff s,
      fun a ↦ ?_, sobolevAtiyahBottForm_sobolevMapCLM_gaugeActionOneForm hκ o B hs u⟩
    rw [sobolevGaugeHomeomorph_apply, sobolevGaugeHomeomorph_apply, sobolevGaugeTransform_def,
      sobolevGaugeTransform_def, map_zero, zero_add]
  · obtain ⟨L, hL, hLΩ⟩ := hg
    obtain ⟨L', hL', hLΩ'⟩ := hh
    refine ⟨L.comp L', ?_, ?_⟩
    swap
    · intro a b
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hLΩ, hLΩ']
    intro a
    rw [ContinuousLinearMap.comp_apply]
    have h₁ : g (h a) = L (L' a) + (L (h 0) + g 0) := by
      rw [hL (h a), hL' a, ContinuousLinearMap.map_add, add_assoc]
    exact h₁.trans (congrArg (L (L' a) + ·) (hL (h 0)).symm)

end TauCeti.AssociatedBundle
