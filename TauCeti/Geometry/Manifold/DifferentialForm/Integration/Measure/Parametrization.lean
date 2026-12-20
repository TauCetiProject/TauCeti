/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Measure
import TauCeti.Geometry.Manifold.DifferentialForm.Opens

/-!
# The measure of a top form in a parametrization

Let `ψ` be a top form on a `k`-dimensional manifold `N`, with measure `|ψ|`
(`TauCeti.RoughForm.measure`), and let `q : P → N` be a map from a `k`-dimensional real vector
space, differentiable and injective on an open set `V ⊆ P`: for instance the inverse of a chart, or
a slice of a section of a moment map read in a reduced space. Then `|ψ|` on the image `q(V)` is the
Haar measure of a basis `b` of `P` on `V`, carried by `q` and weighted by the absolute value of the
coefficient

`ψ_(q x)(dq_x b₁, …, dq_x bₖ)`

of `ψ` on the images of the basis vectors
(`TauCeti.RoughForm.map_withDensity_restrict_eq_restrict_image`). In particular the mass
`|ψ|(q(V))` is the integral of this coefficient over `V`
(`TauCeti.RoughForm.lintegral_ofReal_abs_apply_mfderiv_eq_measure_image`), and for a measurable
`Q ⊆ N` the mass `|ψ|(q(V) ∩ Q)` is its integral over `V ∩ q⁻¹(Q)`
(`TauCeti.RoughForm.lintegral_ofReal_abs_apply_mfderiv_eq_measure_image_inter`).
For `P = ℝᵏ` and its standard basis, the Haar measure is Lebesgue measure.

No invertibility of the differential of `q` is assumed: where it is not invertible the coefficient
vanishes. This is the change of variables `MeasurableEmbedding.map_measure_mpullback` for `|ψ|`,
read in the linear coordinates of `P`, in which the measure of the pulled-back form `q^* ψ` is the
Haar measure of `b` with the coefficient above as density
(`TauCeti.RoughForm.measure_smul_continuousDet`).
-/

public section

noncomputable section

open Module MeasureTheory Set
open scoped Manifold

namespace TauCeti

namespace RoughForm

variable {k : ℕ} {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Fact (finrank ℝ E = k)] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold I 1 N] [T2Space N] [MeasurableSpace N] [BorelSpace N]
  [LindelofSpace N] {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [MeasurableSpace P] [BorelSpace P]

/-- **The measure of a top form in a parametrization.** If `q : P → N` is differentiable and
injective on an open set `V`, then it carries the Haar measure of a basis `b` of `P` on `V`,
weighted by the absolute value of the coefficient `ψ_(q x)(dq_x b₁, …, dq_x bₖ)` of the top form
`ψ`, to the restriction of the measure `|ψ|` to `q(V)`. -/
theorem map_withDensity_restrict_eq_restrict_image (ψ : RoughForm I N ℝ k) (b : Basis (Fin k) ℝ P)
    {q : P → N} {V : Set P} (hV : IsOpen V) (hq : MDifferentiableOn 𝓘(ℝ, P) I q V)
    (hinj : InjOn q V) :
    ((b.addHaar.restrict V).withDensity fun x ↦
        ENNReal.ofReal |ψ (q x) fun l ↦ mfderiv 𝓘(ℝ, P) I q x (b l)|).map q =
      ψ.measure.restrict (q '' V) := by
  have : Fact (finrank ℝ P = k) := ⟨(finrank_eq_card_basis b).trans (Fintype.card_fin k)⟩
  set VO : TopologicalSpace.Opens P := ⟨V, hV⟩
  have : PolishSpace VO := hV.polishSpace
  set D : P → ℝ := fun x ↦ ψ (q x) fun l ↦ mfderiv 𝓘(ℝ, P) I q x (b l)
  set f : VO → N := fun x ↦ q x
  have hfd : MDifferentiable 𝓘(ℝ, P) I f := fun x ↦
    (hq.mdifferentiableAt (hV.mem_nhds x.property)).comp x
      ((contMDiff_subtypeVal (n := 1)).mdifferentiableAt one_ne_zero)
  have hf : MeasurableEmbedding f :=
    hfd.continuous.measurableEmbedding fun x y hxy ↦ Subtype.ext (hinj x.property y.property hxy)
  have hval : MeasurableEmbedding (Subtype.val : VO → P) :=
    MeasurableEmbedding.subtypeVal hV.measurableSet
  have hrange : range f = q '' V := by
    ext y
    simp [f, VO]
  set ρ : Measure P := b.addHaar.withDensity fun x ↦ ENNReal.ofReal |D x|
  have hrest : ρ.restrict V = (ρ.comap (Subtype.val : VO → P)).map Subtype.val := by
    rw [hval.map_comap, Subtype.range_coe_subtype, SetLike.setOfPred_mem_eq,
      TopologicalSpace.Opens.coe_mk]
  -- On `V`, the pullback of `ψ` along `q` is the top form `D • det_b` of the parameter space.
  set Φ : RoughForm 𝓘(ℝ, P) P ℝ k := fun x ↦ D x • b.continuousDet
  have hpb : mpullback 𝓘(ℝ, P) I f ψ = mpullback 𝓘(ℝ, P) 𝓘(ℝ, P) (Subtype.val : VO → P) Φ := by
    funext w
    refine b.ext_topForm ?_
    rw [mpullback_comp_subtype_val_apply, mpullback_subtype_val_apply]
    exact (mpullback_apply q ψ w b).trans (smul_continuousDet_apply_self b D w).symm
  have hcomap : ρ.comap (Subtype.val : VO → P) = (mpullback 𝓘(ℝ, P) I f ψ).measure := by
    rw [hpb, hval.measure_mpullback ((contMDiff_subtypeVal (n := 1)).mdifferentiable one_ne_zero)]
    exact congrArg _ (measure_smul_continuousDet b D).symm
  have hΦ : AEMeasurable q (ρ.restrict V) :=
    ((hq.continuousOn).aemeasurable hV.measurableSet).mono_ac
      ((restrict_withDensity hV.measurableSet _).symm ▸ withDensity_absolutelyContinuous _ _)
  rw [← restrict_withDensity hV.measurableSet, hrest,
    AEMeasurable.map_map_of_aemeasurable (by rwa [← hrest]) hval.measurable.aemeasurable, hcomap,
    ← hrange]
  exact hf.map_measure_mpullback hfd _

/-- **The mass of a measurable part of a parametrized set.** If `q : P → N` is differentiable and
injective on an open set `V`, then for every measurable set `Q ⊆ N` the measure `|ψ|` of the part
`q(V) ∩ Q` of the image is the integral over the parameters `x ∈ V` with `q x ∈ Q`, for the Haar
measure of a basis `b` of `P`, of the absolute value of the coefficient
`ψ_(q x)(dq_x b₁, …, dq_x bₖ)`. -/
theorem lintegral_ofReal_abs_apply_mfderiv_eq_measure_image_inter (ψ : RoughForm I N ℝ k)
    (b : Basis (Fin k) ℝ P) {q : P → N} {V : Set P} (hV : IsOpen V)
    (hq : MDifferentiableOn 𝓘(ℝ, P) I q V) (hinj : InjOn q V) {Q : Set N} (hQ : MeasurableSet Q) :
    ∫⁻ x in V ∩ q ⁻¹' Q, ENNReal.ofReal |ψ (q x) fun l ↦ mfderiv 𝓘(ℝ, P) I q x (b l)| ∂b.addHaar =
      ψ.measure (q '' V ∩ Q) := by
  have hΦ : AEMeasurable q ((b.addHaar.restrict V).withDensity fun x ↦
      ENNReal.ofReal |ψ (q x) fun l ↦ mfderiv 𝓘(ℝ, P) I q x (b l)|) :=
    ((hq.continuousOn).aemeasurable hV.measurableSet).mono_ac
      (withDensity_absolutelyContinuous _ _)
  have h := congrArg (fun ν : Measure N ↦ ν Q)
    (map_withDensity_restrict_eq_restrict_image ψ b hV hq hinj)
  rw [Measure.map_apply_of_aemeasurable hΦ hQ, withDensity_apply' _ _,
    Measure.restrict_restrict' hV.measurableSet, Measure.restrict_apply hQ] at h
  simpa only [inter_comm] using h

/-- **The mass of a parametrized set.** If `q : P → N` is differentiable and injective on an open
set `V`, then the measure `|ψ|` of the image `q(V)` is the integral over `V`, for the Haar measure
of a basis `b` of `P`, of the absolute value of the coefficient `ψ_(q x)(dq_x b₁, …, dq_x bₖ)`. -/
theorem lintegral_ofReal_abs_apply_mfderiv_eq_measure_image (ψ : RoughForm I N ℝ k)
    (b : Basis (Fin k) ℝ P) {q : P → N} {V : Set P} (hV : IsOpen V)
    (hq : MDifferentiableOn 𝓘(ℝ, P) I q V) (hinj : InjOn q V) :
    ∫⁻ x in V, ENNReal.ofReal |ψ (q x) fun l ↦ mfderiv 𝓘(ℝ, P) I q x (b l)| ∂b.addHaar =
      ψ.measure (q '' V) := by
  simpa using lintegral_ofReal_abs_apply_mfderiv_eq_measure_image_inter ψ b hV hq hinj
    MeasurableSet.univ

end RoughForm

end TauCeti
