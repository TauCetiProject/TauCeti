/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.WaveFrontSet.NormalTopology.SmoothMap
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.NormalTopology
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart

/-!
# Continuity of the pullback of scalar distributions in the normal topology

Let `f : X → Y` be a smooth map of manifolds without boundary modelled on finite-dimensional real
inner product spaces, and let `Γ` be a cone of nonzero covectors of `Y`, closed in the complement
of the zero section, which does not meet the normal set of `f`: no `η ∈ Γ` at a point `f x` has
`η ∘ D f(x) = 0`. Every scalar distribution `T` with wave front set in `Γ` then has a pullback
`f^* T` (`TauCeti.BundleDistribution.pullback`), whose wave front set lies in the fixed cone

`f^* Γ = {(x, η ∘ D f(x)) | (f x, η) ∈ Γ}` (`ContMDiffMap.covectorPullback`).

This file proves that the pullback is continuous for the normal topologies of Hörmander's spaces
on the manifolds (`TauCeti.BundleDistribution.ScalarWaveFrontSpace.pullbackCLM`):

`f^* : 𝓓'_Γ(Y) →L[ℝ] 𝓓'_{f^* Γ}(X)`.

This is the manifold version of the continuity of the pullback in the normal topology (Brouder,
Dang and Hélein, Theorem 6.3; `TauCeti.WaveFrontSpace.pullbackCLM` on open subsets of Euclidean
spaces), and the continuous form of Hörmander's Theorem 8.2.4 on a manifold.

## The argument

Continuity into `𝓓'_{f^* Γ}(X)` is checked near each point `z` of each preferred chart target
`c_α(dom c_α)`
(`TauCeti.BundleDistribution.ScalarWaveFrontSpace.continuous_of_forall_exists_restrictCLM`).
Let `x = c_α⁻¹ z` and `β = f x`. On a neighbourhood `B` of `z`, the reading of `f^* T` at `α` is
the Euclidean pullback `g^* T_β` of the reading of `T` at `β` along the coordinate expression
`g = c_β ∘ f ∘ c_α⁻¹`, up to the constant ratio of the Haar measures in which the preferred
frames of the density lines read densities
(`TauCeti.BundleDistribution.exists_restrictCLM_chartReading_pullback`). Indeed, near `z` the
reading at `α` is the pullback along the chart transition `σ = c_x ∘ c_α⁻¹` of the reading at
`x`, which near `c_x x` is the pullback `κ_x^* T_β` along `κ_x = c_β ∘ f ∘ c_x⁻¹`, and
`σ^* κ_x^* = (κ_x ∘ σ)^* = g^*` on `B`. The map `T ↦ g^* T_β` is the composite of the reading at
`β`, continuous by definition of the normal topology, and the Euclidean pullback along `g`,
continuous from `𝓓'_{Γ_β}` (`TauCeti.WaveFrontSpace.pullbackCLM`). The Euclidean pullback needs
the reading `Γ_β` of `Γ` to be a closed cone of nonzero vectors
(`TauCeti.BundleDistribution.isOpen_diff_chartCone`) avoiding the normal set of `g`, which is the
hypothesis on `f` read in charts, and it lands in the reading of `f^* Γ` by the chain rule
(`OpenPartialHomeomorph.adjoint_fderiv_toDual_symm_comp_mfderiv_symm`).

## Main declarations

* `ContMDiffMap.covectorPullback`: the cone `f^* Γ`.
* `TauCeti.BundleDistribution.adjoint_fderiv_apply_ne_zero_of_mem_chartCone`,
  `TauCeti.BundleDistribution.covectorPullback_subset_chartCone_covectorPullback`: the normal-set
  condition and the cone `f^* Γ`, read in charts.
* `TauCeti.BundleDistribution.exists_restrictCLM_chartReading_pullback`: near each point of each
  chart, the reading of `f^* T` is a Euclidean pullback of a reading of `T`.
* `TauCeti.BundleDistribution.ScalarWaveFrontSpace.pullbackCLM`: the pullback
  `𝓓'_Γ(Y) →L[ℝ] 𝓓'_{f^* Γ}(X)`, with
  `TauCeti.BundleDistribution.ScalarWaveFrontSpace.toBundleDistribution_pullbackCLM`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, Theorem 8.2.4 (the pullback, its wave front set and its sequential continuity
  on `𝓓'_Γ`) and §8.2 after it (the pullback on a manifold).
* C. Brouder, N. V. Dang, F. Hélein, *Continuity of the fundamental operations on distributions
  having a specified wave front set (with a counterexample by Semyon Alesker)*, Studia Math. 232
  (2016), arXiv:1409.7662v2, Theorem 6.3 (continuity of the pullback in the normal topology).
-/

public section

noncomputable section

open Bundle Function Set TopologicalSpace Distribution InnerProductSpace MeasureTheory
open scoped Manifold ContDiff Distributions Topology

variable {E H X E' H' Y : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace X] [ChartedSpace H X] [T2Space X] [IsManifold I ∞ X]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  [TopologicalSpace Y] [ChartedSpace H' Y] [T2Space Y] [IsManifold J ∞ Y]

namespace ContMDiffMap

open TauCeti (CotangentBundle)

variable (f : C^∞⟮I, X; J, Y⟯)

/-- The **pullback of a set `Γ` of covectors** along `f`: the covectors `η ∘ D f(x)` at the points
`x` of `X`, for the covectors `η ∈ Γ` at `f x`. The wave front set of the pullback of a scalar
distribution lies in the pullback of its wave front set
(`TauCeti.BundleDistribution.waveFrontSet_pullback_subset`). -/
def covectorPullback (Γ : Set (CotangentBundle J Y)) : Set (CotangentBundle I X) :=
  {p | ∃ η : TangentSpace J (f p.proj) →L[ℝ] ℝ,
    TotalSpace.mk (f p.proj) η ∈ Γ ∧ η ∘L mfderiv I J f p.proj = p.snd}

variable {f}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space X] [IsManifold I ∞ X]
  [FiniteDimensional ℝ E'] [J.Boundaryless] [T2Space Y] [IsManifold J ∞ Y] in
@[simp]
theorem mem_covectorPullback_iff {Γ : Set (CotangentBundle J Y)} {p : CotangentBundle I X} :
    p ∈ f.covectorPullback Γ ↔ ∃ η : TangentSpace J (f p.proj) →L[ℝ] ℝ,
      TotalSpace.mk (f p.proj) η ∈ Γ ∧ η ∘L mfderiv I J f p.proj = p.snd :=
  Iff.rfl

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space X] [IsManifold I ∞ X]
  [FiniteDimensional ℝ E'] [J.Boundaryless] [T2Space Y] [IsManifold J ∞ Y] in
/-- Pulling covectors back is monotone. -/
theorem covectorPullback_mono {Γ Γ' : Set (CotangentBundle J Y)} (h : Γ ⊆ Γ') :
    f.covectorPullback Γ ⊆ f.covectorPullback Γ' :=
  fun _ ⟨η, hη, hηp⟩ ↦ ⟨η, h hη, hηp⟩

end ContMDiffMap

namespace TauCeti.BundleDistribution

variable {f : C^∞⟮I, X; J, Y⟯}

omit [T2Space X] [T2Space Y] in
/-- A vector of the reading of `Γ` in the preferred chart at `β`, at the image of `c_α x` under
the coordinate expression `c_β ∘ f ∘ c_α⁻¹`, is the reading of a covector of `Γ` at `f x`. -/
private theorem exists_of_mem_chartCone {Γ : Set (CotangentBundle J Y)} {α : X} {β : Y} {x : X}
    (hx : x ∈ (scalarDensityChart I α).source) (hfx : f x ∈ (scalarDensityChart J β).source)
    {η : E'} (hη : ((scalarDensityChart J β ∘ f ∘ (scalarDensityChart I α).symm)
      (scalarDensityChart I α x), η) ∈ chartCone J Γ β) :
    ∃ ξ : TangentSpace J (f x) →L[ℝ] ℝ, TotalSpace.mk (f x) ξ ∈ Γ ∧
      (toDual ℝ E').symm (ξ ∘L mfderiv 𝓘(ℝ, E') J (scalarDensityChart J β).symm
        (scalarDensityChart J β (f x))) = η := by
  obtain ⟨⟨y, ξ⟩, hp, hys, hpq⟩ := mem_chartCone_iff.1 hη
  have hy : y = f x := (scalarDensityChart J β).injOn hys hfx (by
    simpa [(scalarDensityChart I α).left_inv hx] using congrArg Prod.fst hpq)
  subst hy
  exact ⟨ξ, hp, congrArg Prod.snd hpq⟩

omit [T2Space X] [T2Space Y] in
/-- **The normal-set condition in charts.** If no covector of `Γ` lies in the normal set of `f`,
then no vector of the reading of `Γ` in the preferred chart at `β` lies in the normal set of the
coordinate expression `c_β ∘ f ∘ c_α⁻¹` of `f`. -/
theorem adjoint_fderiv_apply_ne_zero_of_mem_chartCone {Γ : Set (CotangentBundle J Y)}
    (hN : ∀ p ∈ Γ, ∀ x, f x = p.proj → p.snd ∘L mfderiv I J f x ≠ 0) (α : X) (β : Y) :
    ∀ z ∈ f.chartPreimage (scalarDensityChart I α) (scalarDensityChart J β), ∀ η,
      ((scalarDensityChart J β ∘ f ∘ (scalarDensityChart I α).symm) z, η) ∈ chartCone J Γ β →
        (fderiv ℝ (scalarDensityChart J β ∘ f ∘ (scalarDensityChart I α).symm) z).adjoint η ≠
          0 := by
  intro z hz η hη
  obtain ⟨hzc, hfz⟩ := f.mem_chartPreimage.1 hz
  -- Write `z = c_α x`.
  obtain ⟨x, hx, rfl⟩ : ∃ x ∈ (scalarDensityChart I α).source, scalarDensityChart I α x = z :=
    ⟨_, (scalarDensityChart I α).map_target hzc, (scalarDensityChart I α).right_inv hzc⟩
  rw [(scalarDensityChart I α).left_inv hx] at hfz
  obtain ⟨ξ, hξ, rfl⟩ := exists_of_mem_chartCone hx hfz hη
  rw [adjoint_fderiv_toDual_symm_comp_mfderiv_symm_chart hx hfz]
  exact mt ((scalarDensityChart I α).toDual_symm_comp_mfderiv_symm_eq_zero_iff
    (contMDiffOn_baseSetChart _ α) (contMDiffOn_baseSetChart_symm _ α) hx).1 (hN _ hξ x rfl)

omit [T2Space X] [T2Space Y] in
/-- **The pulled-back cone in charts.** On the domain `B` of the coordinate expression
`g = c_β ∘ f ∘ c_α⁻¹`, the Euclidean pullback along `g` of the reading of `Γ` in `c_β` lies in the
reading of `f^* Γ` in `c_α`. -/
theorem covectorPullback_subset_chartCone_covectorPullback {Γ : Set (CotangentBundle J Y)} (α : X)
    (β : Y) {B : Set E}
    (hB : B ⊆ f.chartPreimage (scalarDensityChart I α) (scalarDensityChart J β)) :
    covectorPullback (scalarDensityChart J β ∘ f ∘ (scalarDensityChart I α).symm) B
        (chartCone J Γ β) ⊆ chartCone I (f.covectorPullback Γ) α ∩ B ×ˢ univ := by
  intro q hq
  obtain ⟨hzB, η, hη, hq2⟩ := mem_covectorPullback.1 hq
  refine ⟨?_, hzB, trivial⟩
  obtain ⟨hzc, hfz⟩ := f.mem_chartPreimage.1 (hB hzB)
  obtain ⟨x, hx, hxq⟩ : ∃ x ∈ (scalarDensityChart I α).source, scalarDensityChart I α x = q.1 :=
    ⟨_, (scalarDensityChart I α).map_target hzc, (scalarDensityChart I α).right_inv hzc⟩
  rw [← hxq] at hη hq2 hfz
  rw [(scalarDensityChart I α).left_inv hx] at hfz
  obtain ⟨ξ, hξ, rfl⟩ := exists_of_mem_chartCone hx hfz hη
  exact mem_chartCone_iff.2 ⟨⟨x, ξ ∘L mfderiv I J f x⟩, ⟨ξ, hξ, rfl⟩, hx,
    Prod.ext hxq ((adjoint_fderiv_toDual_symm_comp_mfderiv_symm_chart hx hfz ξ).symm.trans hq2)⟩

section Pullback

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace E'] [BorelSpace E']

/-- **The pullback near a point, read in any chart.** Let `z` be a point of the target of the
preferred chart `c_α`, and `β = f (c_α⁻¹ z)`. On a neighbourhood `B` of `z`, inside the domain of
the coordinate expression `g = c_β ∘ f ∘ c_α⁻¹` of `f`, the reading of `f^* T` at `α` is the
Euclidean pullback `g^* T_β` of the reading of `T` at `β`, scaled by the ratio of the constants
`c_E` with `μ_E = c_E • volume` as in
`TauCeti.BundleDistribution.restrictCLM_chartReading_pullback`, for every scalar distribution `T`
on `Y` whose wave front set does not meet the normal set of `f`. -/
theorem exists_restrictCLM_chartReading_pullback (α : X) {z : E}
    (hz : z ∈ (scalarDensityChart I α).target) :
    ∃ (B : Opens E) (_ : z ∈ B) (hB : B ≤ f.chartPreimage (scalarDensityChart I α)
      (scalarDensityChart J (f ((scalarDensityChart I α).symm z)))),
      ∀ (T : BundleDistribution J Y ℝ (Trivial Y ℝ)) (h : ∀ p ∈ BundleTest.waveFrontSet J T,
        ∀ x, f x = p.proj → p.snd ∘L mfderiv I J f x ≠ 0),
        (Distribution.restrictCLM ((T.pullback f h).chartReading α) : 𝓓'(B, ℂ)) =
          ((Measure.addHaarScalarFactor (Module.finBasis ℝ E).addHaar volume : ℝ) /
              Measure.addHaarScalarFactor (Module.finBasis ℝ E').addHaar volume) •
            (T.chartReading (f ((scalarDensityChart I α).symm z))).pullback
              (scalarDensityChart J (f ((scalarDensityChart I α).symm z)) ∘ f ∘
                (scalarDensityChart I α).symm)
              ((f.contDiffOn_chartPreimage (contMDiffOn_baseSetChart_symm _ α)
                (contMDiffOn_baseSetChart _ _)).mono hB)
              (f.mapsTo_chartPreimage.mono_left hB)
              (fun w hw ↦ adjoint_fderiv_apply_ne_zero_chartReading h α _ w (hB hw)) := by
  -- The point `x = c_α⁻¹ z`, the chart transition `σ = c_x ∘ c_α⁻¹` and the domain `W` of the
  -- coordinate expression `κ = c_(f x) ∘ f ∘ c_x⁻¹`.
  set x := (scalarDensityChart I α).symm z
  set σ := (scalarDensityChart I α).symm.trans (scalarDensityChart I x)
  have hσ := contDiffOn_scalarDensityChart_symm_trans_and_symm (I := I) x α
  set W := f.chartPreimage (scalarDensityChart I x) (scalarDensityChart J (f x))
  let B : Opens E := ⟨σ.source ∩ σ ⁻¹' W, σ.isOpen_inter_preimage W.isOpen⟩
  have hBσ : (B : Set E) ⊆ σ.source := inter_subset_left
  have hBW : MapsTo σ B W := fun _ hw ↦ hw.2
  -- On `B`, `c_α⁻¹` lands in the domain of `c_x`, where `c_x⁻¹ ∘ σ = c_α⁻¹`.
  have hsymm (w : E) (hw : w ∈ B) :
      (scalarDensityChart I x).symm (σ w) = (scalarDensityChart I α).symm w :=
    (scalarDensityChart I x).left_inv ((OpenPartialHomeomorph.trans_source _ _).subset hw.1).2
  have hxs : x ∈ (scalarDensityChart I x).source := mem_baseSetChart_source _ x
  have hfxs : f x ∈ (scalarDensityChart J (f x)).source := mem_baseSetChart_source _ (f x)
  have hzB : z ∈ B := by
    refine ⟨?_, ?_⟩
    · rw [OpenPartialHomeomorph.trans_source]
      exact ⟨by simpa using hz, hxs⟩
    · exact f.map_mem_chartPreimage hxs hfxs
  have hB : B ≤ f.chartPreimage (scalarDensityChart I α) (scalarDensityChart J (f x)) :=
    fun w hw ↦ f.mem_chartPreimage.2
      ⟨by simpa using ((OpenPartialHomeomorph.trans_source _ _).subset hw.1).1,
        by simpa [hsymm w hw] using (f.mem_chartPreimage.1 (hBW hw)).2⟩
  refine ⟨B, hzB, hB, fun T h ↦ ?_⟩
  have hκ : ContDiffOn ℝ ∞ (scalarDensityChart J (f x) ∘ f ∘ (scalarDensityChart I x).symm) W :=
    f.contDiffOn_chartPreimage (contMDiffOn_baseSetChart_symm _ x)
      (contMDiffOn_baseSetChart _ (f x))
  have hσsurj : ∀ w ∈ B, Surjective (fderiv ℝ σ w) := fun w hw ↦
    (σ.isInvertible_fderiv_of_contDiffOn hσ.1 hσ.2 (by simp) (hBσ hw)).surjective
  have hgκ : EqOn (scalarDensityChart J (f x) ∘ f ∘ (scalarDensityChart I α).symm)
      ((scalarDensityChart J (f x) ∘ f ∘ (scalarDensityChart I x).symm) ∘ σ) B :=
    fun w hw ↦ by simp only [comp_apply, hsymm w hw]
  calc (Distribution.restrictCLM ((T.pullback f h).chartReading α) : 𝓓'(B, ℂ))
      = compCLMOfOpenPartialHomeomorph σ hσ.1 hσ.2 hBσ
          ((mapsTo_scalarDensityChart_symm_trans x α).mono_left hBσ)
          ((T.pullback f h).chartReading x) :=
        restrictCLM_chartReading_eq_compCLMOfOpenPartialHomeomorph _ x α hBσ
    _ = compCLMOfOpenPartialHomeomorph σ hσ.1 hσ.2 hBσ hBW
          (Distribution.restrictCLM ((T.pullback f h).chartReading x)) := by
        rw [← restrictCLM_compCLMOfOpenPartialHomeomorph le_rfl f.chartPreimage_le,
          Distribution.restrictCLM_self]
    _ = _ := by
        rw [restrictCLM_chartReading_pullback, map_smul,
          ← compCLMOfSubmersion_eq_compCLMOfOpenPartialHomeomorph volume hσ.1 hσ.2 hBσ hBW
            (hsurj := hσsurj),
          ← Distribution.pullback_eq_compCLMOfSubmersion_pullback hκ f.mapsTo_chartPreimage
            (hσ.1.mono hBσ) hBW hσsurj _ _ hgκ]

namespace ScalarWaveFrontSpace

variable {Γ : Set (CotangentBundle J Y)}
  (hΓ : IsOpen (zeroSectionCompl (E' →L[ℝ] ℝ) (fun y : Y ↦ TangentSpace J y →L[ℝ] ℝ) \ Γ))
  (hcone : ∀ p ∈ Γ, ∀ t : ℝ, 0 < t → TotalSpace.mk p.proj (t • p.snd) ∈ Γ)
  (hΓ0 : ∀ p ∈ Γ, p.snd ≠ 0)
  (hN : ∀ p ∈ Γ, ∀ x, f x = p.proj → p.snd ∘L mfderiv I J f x ≠ 0)

include hN in
/-- The pullback of the elements of `𝓓'_Γ(Y)`, as a linear map into `𝓓'_{f^* Γ}(X)`. -/
private def pullbackₗ :
    ScalarWaveFrontSpace Γ →ₗ[ℝ] ScalarWaveFrontSpace (f.covectorPullback Γ) where
  toFun u := mk (u.toBundleDistribution.pullback f fun p hp ↦
      hN p (u.waveFrontSet_toBundleDistribution_subset hp))
    ((waveFrontSet_pullback_subset _).trans
      (ContMDiffMap.covectorPullback_mono u.waveFrontSet_toBundleDistribution_subset))
  map_add' u v := ext (by simp only [toBundleDistribution_mk, map_add]; exact pullback_add _ _)
  map_smul' a u := ext (by
    simp only [toBundleDistribution_mk, map_smul, RingHom.id_apply]
    exact pullback_smul a _)

include hΓ hcone hΓ0 hN in
/-- **Continuity of the pullback in the normal topology.** Let `Γ` be a cone of nonzero covectors
of `Y`, closed in the complement of the zero section, which does not meet the normal set of `f`.
Then the pullback `f^* T` (`TauCeti.BundleDistribution.pullback`) is a continuous linear map from
`𝓓'_Γ(Y)` to `𝓓'_{f^* Γ}(X)`, for the normal topologies. -/
def pullbackCLM : ScalarWaveFrontSpace Γ →L[ℝ] ScalarWaveFrontSpace (f.covectorPullback Γ) :=
  ⟨pullbackₗ hN, continuous_of_forall_exists_restrictCLM fun α z hz ↦ by
    obtain ⟨B, hzB, hB, hformula⟩ := exists_restrictCLM_chartReading_pullback (f := f) α hz
    -- The Euclidean pullback along `g = c_β ∘ f ∘ c_α⁻¹` on `B`, for `β = f (c_α⁻¹ z)`.
    let P := TauCeti.WaveFrontSpace.pullbackCLM (Ω := B)
      (scalarDensityChart J (f ((scalarDensityChart I α).symm z)) ∘ f ∘
        (scalarDensityChart I α).symm)
      ((f.contDiffOn_chartPreimage (contMDiffOn_baseSetChart_symm _ α)
        (contMDiffOn_baseSetChart _ _)).mono hB)
      (f.mapsTo_chartPreimage.mono_left hB) (isOpen_diff_chartCone hΓ _)
      (fun _ hp _ ht ↦ smul_mem_chartCone hcone hp ht) (fun _ hp ↦ ne_zero_of_mem_chartCone hΓ0 hp)
      fun w hw ↦ adjoint_fderiv_apply_ne_zero_of_mem_chartCone hN α _ w (hB hw)
    refine ⟨B, hzB, fun w hw ↦ (f.mem_chartPreimage.1 (hB hw)).1, ?_⟩
    -- The reading of `f^* u` near `z` is the scaled Euclidean pullback of the reading at `β`.
    refine ((TauCeti.WaveFrontSpace.smulLeftCLM (g := fun _ ↦
        (Measure.addHaarScalarFactor (Module.finBasis ℝ E).addHaar volume : ℝ) /
          Measure.addHaarScalarFactor (Module.finBasis ℝ E').addHaar volume) contDiff_const ∘L
        TauCeti.WaveFrontSpace.inclusionCLM
          (covectorPullback_subset_chartCone_covectorPullback α _ hB) ∘L P).restrictScalars ℝ ∘L
      chartReadingCLM _).continuous.congr fun u ↦ TauCeti.WaveFrontSpace.ext ?_
    simp [P, pullbackₗ, hformula, Distribution.smulLeftCLM_const]⟩

include hΓ hcone hΓ0 hN in
@[simp]
theorem toBundleDistribution_pullbackCLM (u : ScalarWaveFrontSpace Γ) :
    (pullbackCLM hΓ hcone hΓ0 hN u).toBundleDistribution =
      u.toBundleDistribution.pullback f fun p hp ↦
        hN p (u.waveFrontSet_toBundleDistribution_subset hp) :=
  toBundleDistribution_mk _ _

end ScalarWaveFrontSpace

end Pullback

end TauCeti.BundleDistribution
