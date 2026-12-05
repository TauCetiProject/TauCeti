/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.WaveFrontSet.NormalTopology
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.ModelSpace

/-!
# Scalar distributions on a manifold with wave front set in a cone, and their normal topology

Let `M` be a manifold without boundary modelled on a finite-dimensional real inner product space
`E`, and let `Γ` be a set of covectors of `M`, typically a closed cone of nonzero covectors. This
file defines Hörmander's space `𝓓'_Γ(M)` of the scalar distributions on `M` whose wave front set
lies in `Γ` (`TauCeti.BundleDistribution.ScalarWaveFrontSpace Γ`), with its *normal topology*. As
for distributions on `M`, the topology is read in charts: a scalar distribution `T` is read in the
preferred chart `c_α` at each point `α` as a complex distribution `T_α` on the chart target
(`TauCeti.BundleDistribution.chartReading`), and `Γ` is read there as the set `Γ_α` of the pairs
`(c_α y, ξ ∘ D(c_α⁻¹)(c_α y))` for the covectors `ξ ∈ Γ` at points `y` of the chart domain
(`TauCeti.BundleDistribution.chartCone`), a covector of `E` being identified with a vector through
the inner product. When `Γ` is a closed cone of nonzero covectors, `Γ_α` is a closed cone of
nonzero vectors over the chart target (`TauCeti.BundleDistribution.isOpen_diff_chartCone`). The
wave front set of `T_α` lies in `Γ_α` when that of `T` lies in `Γ`
(`TauCeti.BundleDistribution.waveFrontSet_chartReading_subset_chartCone`), so `T_α` lies in the
Euclidean space `𝓓'_{Γ_α}(c_α(dom c_α))` with its normal topology (`TauCeti.WaveFrontSpace`). The
normal topology of `𝓓'_Γ(M)` is the coarsest topology making all these readings continuous
(`TauCeti.BundleDistribution.ScalarWaveFrontSpace.chartReadingCLM`): a net converges in `𝓓'_Γ(M)`
exactly when its readings converge in the normal topologies of the charts
(`TauCeti.BundleDistribution.ScalarWaveFrontSpace.tendsto_nhds_iff`). This is how Hörmander
transfers `𝓓'_Γ` to manifolds. It makes `𝓓'_Γ(M)` a Hausdorff topological group, since a scalar
distribution is determined by its readings.

Continuity into `𝓓'_Γ(M)` is local: a map into `𝓓'_Γ(M)` is continuous as soon as, near each
point of each chart target, the restrictions of its readings are continuous
(`TauCeti.BundleDistribution.ScalarWaveFrontSpace.continuous_of_forall_exists_restrictCLM`). This
rests on the corresponding Euclidean statement, that a map into `𝓓'_Γ(Ω)` is continuous when its
restrictions to the members of an open cover of `Ω` are
(`TauCeti.WaveFrontSpace.continuous_of_forall_restrictCLM`). It is the form in which the
operations of microlocal analysis on a manifold, defined chart by chart from their Euclidean
versions and continuous in the Euclidean normal topologies, such as the pullback along smooth
maps, are shown to be continuous on `𝓓'_Γ(M)`: near a point of a chart target, the reading of the
result is a Euclidean operation applied to readings of the arguments.

## Main declarations

* `TauCeti.BundleDistribution.isOpen_diff_chartCone`,
  `TauCeti.BundleDistribution.smul_mem_chartCone`,
  `TauCeti.BundleDistribution.ne_zero_of_mem_chartCone`: the reading of a closed cone of nonzero
  covectors is a closed cone of nonzero vectors.
* `TauCeti.BundleDistribution.continuousOn_chartReadingCovector`: reading the covectors over the
  domain of a chart in that chart is continuous.
* `TauCeti.BundleDistribution.isOpen_diff_of_isOpen_diff_chartCone`: a set of covectors whose
  readings in the charts are closed is closed.
* `TauCeti.BundleDistribution.ScalarWaveFrontSpace`: the space `𝓓'_Γ(M)` with its normal topology.
* `TauCeti.BundleDistribution.ScalarWaveFrontSpace.chartReadingCLM`: the reading in the preferred
  chart at `α`, a continuous linear map `𝓓'_Γ(M) → 𝓓'_{Γ_α}(c_α(dom c_α))`.
* `TauCeti.BundleDistribution.ScalarWaveFrontSpace.continuous_iff`,
  `TauCeti.BundleDistribution.ScalarWaveFrontSpace.tendsto_nhds_iff`: continuity and convergence
  are read in the charts.
* `TauCeti.BundleDistribution.ScalarWaveFrontSpace.continuous_of_forall_exists_restrictCLM`:
  continuity into `𝓓'_Γ(M)` is local in the charts.
* `TauCeti.BundleDistribution.ScalarWaveFrontSpace.inclusionCLM`: the inclusion
  `𝓓'_Γ(M) → 𝓓'_Γ'(M)` for `Γ ⊆ Γ'`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §8.2 (the space `𝓓'_Γ`, Definition 8.2.2, and its definition on a manifold
  through local coordinates).
* C. Brouder, N. V. Dang, F. Hélein, *Continuity of the fundamental operations on distributions
  having a specified wave front set (with a counterexample by Semyon Alesker)*, Studia Math. 232
  (2016), arXiv:1409.7662v2, §3 (the normal topology).
-/

public section

noncomputable section

open Bundle Filter Set Function TopologicalSpace InnerProductSpace
open scoped Manifold ContDiff Distributions Topology

namespace TauCeti.BundleDistribution

/-- Being `0` or a covector of a cone `Γ` at `x` is preserved by positive scaling. -/
theorem smul_eq_zero_or_mem {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {Γ : Set (CotangentBundle I M)}
    (hcone : ∀ p ∈ Γ, ∀ t : ℝ, 0 < t → TotalSpace.mk p.proj (t • p.snd) ∈ Γ) {x : M}
    {a : TangentSpace I x →L[ℝ] ℝ} (h : a = 0 ∨ TotalSpace.mk x a ∈ Γ) {t : ℝ} (ht : 0 < t) :
    t • a = 0 ∨ TotalSpace.mk x (t • a) ∈ Γ :=
  h.imp (fun h ↦ by rw [h, smul_zero]) fun h ↦ hcone _ h t ht

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-! ### Covectors read in a chart -/

section ChartCone

omit [T2Space M] in
/-- The reading of a cone of covectors is a cone. -/
theorem smul_mem_chartCone {Γ : Set (CotangentBundle I M)}
    (hcone : ∀ p ∈ Γ, ∀ t : ℝ, 0 < t → TotalSpace.mk p.proj (t • p.snd) ∈ Γ) {α : M} {q : E × E}
    (hq : q ∈ chartCone I Γ α) {t : ℝ} (ht : 0 < t) : (q.1, t • q.2) ∈ chartCone I Γ α := by
  obtain ⟨p, hp, hps, rfl⟩ := mem_chartCone_iff.1 hq
  exact mem_chartCone_iff.2 ⟨_, hcone p hp t ht, hps, Prod.ext rfl (readCovector_smul _ _ _ _)⟩

omit [T2Space M] in
/-- The reading of a set of nonzero covectors consists of nonzero vectors. -/
theorem ne_zero_of_mem_chartCone {Γ : Set (CotangentBundle I M)} (hΓ0 : ∀ p ∈ Γ, p.snd ≠ 0)
    {α : M} {q : E × E} (hq : q ∈ chartCone I Γ α) : q.2 ≠ 0 := by
  obtain ⟨p, hp, hps, rfl⟩ := mem_chartCone_iff.1 hq
  exact fun h0 ↦ hΓ0 p hp ((readCovector_eq_zero_iff hps).1 h0)

omit [T2Space M] in
/-- **The reading of a closed set of covectors is closed.** If `Γ` is closed in the complement of
the zero section of the cotangent bundle, then its reading in the preferred chart at `α` is closed
in `c_α(dom c_α) × (E \ {0})`. -/
theorem isOpen_diff_chartCone {Γ : Set (CotangentBundle I M)}
    (hΓ : IsOpen (zeroSectionCompl (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) \ Γ))
    (α : M) : IsOpen (((scalarDensityChart I α).target ×ˢ {0}ᶜ) \ chartCone I Γ α) := by
  have hc := mdifferentiable_scalarDensityChart (I := I) α
  refine isOpen_iff_mem_nhds.2 fun q ⟨⟨hz₀, hζ₀⟩, hnot⟩ ↦ ?_
  -- Write `q = (c y₀, ζ₀)`.
  obtain ⟨y₀, hy₀, hqy⟩ : ∃ y ∈ (scalarDensityChart I α).source, scalarDensityChart I α y = q.1 :=
    ⟨_, (scalarDensityChart I α).map_target hz₀, (scalarDensityChart I α).right_inv hz₀⟩
  -- The covector `ξ` at `y₀` read as `q.2` lies in the open set `O = T*M \ (0 ∪ Γ)`.
  obtain ⟨ξ, hξ⟩ := readCovector_surjective hy₀ q.2
  have hξ' : ξ ∘L mfderiv 𝓘(ℝ, E) I (scalarDensityChart I α).symm (scalarDensityChart I α y₀) =
      toDual ℝ E q.2 :=
    (toDual ℝ E).symm_apply_eq.1 ((readCovector_def _ _ _).symm.trans hξ)
  have hread : (scalarDensityChart I α y₀, readCovector I α y₀ ξ) = q :=
    Prod.ext hqy hξ
  have hmem : (TotalSpace.mk' (E →L[ℝ] ℝ) y₀ ξ : CotangentBundle I M) ∈
      zeroSectionCompl (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) \ Γ := by
    refine ⟨mem_zeroSectionCompl.2 fun h0 ↦ hζ₀ ?_, fun hΓξ ↦ hnot (mem_chartCone_iff.2
      ⟨_, hΓξ, hy₀, hread⟩)⟩
    have h0' : ξ = 0 := h0
    refine (toDual ℝ E).map_eq_zero_iff.1 (hξ'.symm.trans ?_)
    rw [h0']
    exact ContinuousLinearMap.zero_comp _
  have hcx : ContMDiffAt I 𝓘(ℝ, E) 1 (scalarDensityChart I α) y₀ :=
    ((contMDiffOn_baseSetChart (n := ∞) _ α).contMDiffAt
      ((scalarDensityChart I α).open_source.mem_nhds hy₀)).of_le (by simp)
  have h := CotangentBundle.eventually_mk_symm_comp_mfderiv_of_eventually hc hy₀ hcx
    (hΓ.mem_nhds hmem)
  -- Pass from covectors of `E` to vectors through the inner product.
  have hφ : Tendsto (fun w : E × E ↦ (w.1, toDual ℝ E w.2)) (𝓝 q)
      (𝓝 (scalarDensityChart I α y₀, ξ ∘L mfderiv 𝓘(ℝ, E) I (scalarDensityChart I α).symm
        (scalarDensityChart I α y₀))) :=
    (continuous_fst.prodMk ((toDual ℝ E).continuous.comp continuous_snd)).tendsto' _ _
      (Prod.ext hqy.symm hξ'.symm)
  filter_upwards [hφ.eventually h, (isOpen_compl_singleton.preimage continuous_snd).mem_nhds
    hζ₀] with ⟨z, ζ⟩ ⟨hzt, hO⟩ hζ
  refine ⟨⟨hzt, hζ⟩, fun hmem' ↦ hO.2 ?_⟩
  -- A covector of `Γ` read as `(z, ζ)` is the covector `ζ ∘ D c(c⁻¹ z)` at `c⁻¹ z`.
  obtain ⟨⟨y, η⟩, hp, hys, hpq⟩ := mem_chartCone_iff.1 hmem'
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hpq
  have hpull : (TotalSpace.mk' (E →L[ℝ] ℝ) ((scalarDensityChart I α).symm
      (scalarDensityChart I α y)) (toDual ℝ E (readCovector I α y η) ∘L
          mfderiv I 𝓘(ℝ, E) (scalarDensityChart I α) ((scalarDensityChart I α).symm
            (scalarDensityChart I α y))) : CotangentBundle I M) = ⟨y, η⟩ := by
    rw [readCovector_def, LinearIsometryEquiv.apply_symm_apply,
      (scalarDensityChart I α).left_inv hys]
    congr 1
    ext v
    exact congr_arg η congr($(hc.symm_comp_deriv hys) v)
  simpa only [hpull] using hp

omit [T2Space M] in
/-- **The reading of covectors in a chart is continuous** on the covectors over the chart
domain. -/
theorem continuousOn_chartReadingCovector (α : M) :
    ContinuousOn (chartReadingCovector I α) {p | p.proj ∈ (scalarDensityChart I α).source} := by
  set c := scalarDensityChart I α
  refine continuousOn_iff_continuous_domRestrict.2 (continuous_iff_continuousAt.2 fun z ↦ ?_)
  have hg : ContinuousAt (fun z : {p : CotangentBundle I M // p.proj ∈ c.source} ↦
      c z.val.proj) z :=
    ContinuousAt.comp (g := c) (f := fun z : {p : CotangentBundle I M // p.proj ∈ c.source} ↦
      z.val.proj) (c.continuousAt z.property)
      ((FiberBundle.continuous_proj _ _).comp continuous_subtypeVal).continuousAt
  have hf : ContMDiffAt 𝓘(ℝ, E) I 1 c.symm (c z.val.proj) :=
    ((contMDiffOn_baseSetChart_symm (I := I) (n := ∞) _ α).contMDiffAt
      (c.open_target.mem_nhds (c.map_source z.property))).of_le (by simp)
  -- On the chart domain a covector `p` lies over `c⁻¹ (c p.proj)`, so its pullback along `c⁻¹`
  -- depends continuously on `p`.
  have hcov := CotangentBundle.continuousAt_mk_comp_mfderiv (Ψ := Subtype.val)
    (g := fun z : {p : CotangentBundle I M // p.proj ∈ c.source} ↦ c z.val.proj) (f := c.symm)
    (fun z ↦ (c.left_inv z.property).symm) continuous_subtypeVal.continuousAt hg hf
  -- Read the pulled-back covector of `E` through `T*E ≃ E × E*`.
  have hsnd : ContinuousAt (fun z : {p : CotangentBundle I M // p.proj ∈ c.source} ↦
      readCovector I α z.val.proj z.val.snd) z := by
    have h := (toDual ℝ E).symm.continuous.continuousAt.comp
      ((continuous_snd.comp (CotangentBundle.modelSpaceDiffeomorph E).continuous).continuousAt.comp
        hcov)
    simp only [Function.comp_def, CotangentBundle.modelSpaceDiffeomorph_apply] at h
    simp only [readCovector_def]
    exact h
  exact (hg.prodMk hsnd).congr (.of_forall fun _ ↦ (chartReadingCovector_apply _ _).symm)

omit [T2Space M] in
/-- **Closedness of a set of covectors is read in the charts.** If the reading of `Γ` in the
preferred chart at every point `α` is closed in `c_α(dom c_α) × (E \ {0})`, then `Γ` is closed in
the complement of the zero section of the cotangent bundle. This is the converse of
`TauCeti.BundleDistribution.isOpen_diff_chartCone`. -/
theorem isOpen_diff_of_isOpen_diff_chartCone {Γ : Set (CotangentBundle I M)}
    (hΓ : ∀ α, IsOpen (((scalarDensityChart I α).target ×ˢ {0}ᶜ) \ chartCone I Γ α)) :
    IsOpen (zeroSectionCompl (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) \ Γ) := by
  refine isOpen_iff_mem_nhds.2 fun p₀ ⟨hp₀, hp₀C⟩ ↦ ?_
  -- Read the covectors near `p₀` in the preferred chart at `p₀.proj`.
  set c := scalarDensityChart I p₀.proj
  have hs : IsOpen {p : CotangentBundle I M | p.proj ∈ c.source} :=
    c.open_source.preimage (FiberBundle.continuous_proj _ _)
  have hp₀s : p₀.proj ∈ c.source := mem_baseSetChart_source _ p₀.proj
  have hmem (p : CotangentBundle I M) (hps : p.proj ∈ c.source) (hp : p.snd ≠ 0) (hpC : p ∉ Γ) :
      chartReadingCovector I p₀.proj p ∈ (c.target ×ˢ {0}ᶜ) \ chartCone I Γ p₀.proj := by
    rw [chartReadingCovector_apply]
    exact ⟨⟨c.map_source hps, mt (readCovector_eq_zero_iff hps).1 hp⟩, fun h ↦ hpC (by
      obtain ⟨ξ, hξ, hread⟩ := exists_of_mem_chartCone_of_mem_source hps h
      rwa [readCovector_injective hps hread] at hξ)⟩
  filter_upwards [hs.mem_nhds hp₀s, ((continuousOn_chartReadingCovector p₀.proj).continuousAt
    (hs.mem_nhds hp₀s)).preimage_mem_nhds
      ((hΓ p₀.proj).mem_nhds (hmem p₀ hp₀s (mem_zeroSectionCompl.1 hp₀) hp₀C))]
    with p hps hp
  rw [Set.mem_preimage, chartReadingCovector_apply] at hp
  exact ⟨mem_zeroSectionCompl.2 fun h0 ↦ hp.1.2 ((readCovector_eq_zero_iff hps).2 h0),
    fun hpC ↦ hp.2 (mem_chartCone_iff.2 ⟨p, hpC, hps, rfl⟩)⟩

end ChartCone

/-! ### The space `𝓓'_Γ(M)` -/

/-- The scalar distributions on `M` whose wave front set lies in `Γ`, as a submodule of the scalar
distributions. -/
def scalarWaveFrontSubmodule (Γ : Set (CotangentBundle I M)) :
    Submodule ℝ (BundleDistribution I M ℝ (Trivial M ℝ)) where
  carrier := {T | BundleTest.waveFrontSet I T ⊆ Γ}
  add_mem' {S T} hS hT := (BundleTest.waveFrontSet_add_subset S T).trans (union_subset hS hT)
  zero_mem' := by simp
  smul_mem' a T hT := (BundleTest.waveFrontSet_smul_subset a T).trans hT

@[simp]
theorem mem_scalarWaveFrontSubmodule {Γ : Set (CotangentBundle I M)}
    {T : BundleDistribution I M ℝ (Trivial M ℝ)} :
    T ∈ scalarWaveFrontSubmodule Γ ↔ BundleTest.waveFrontSet I T ⊆ Γ :=
  Iff.rfl

/-- **Hörmander's space `𝓓'_Γ(M)`** of the scalar distributions on `M` whose wave front set lies
in `Γ`, with the *normal topology*: the coarsest topology for which the readings in the preferred
charts are continuous into the Euclidean spaces `𝓓'_{Γ_α}` of the chart targets
(`TauCeti.BundleDistribution.ScalarWaveFrontSpace.chartReadingCLM`). -/
def ScalarWaveFrontSpace (Γ : Set (CotangentBundle I M)) : Type _ :=
  scalarWaveFrontSubmodule Γ

namespace ScalarWaveFrontSpace

variable {Γ Γ' : Set (CotangentBundle I M)}

instance : AddCommGroup (ScalarWaveFrontSpace Γ) :=
  inferInstanceAs (AddCommGroup (scalarWaveFrontSubmodule Γ))

instance : Module ℝ (ScalarWaveFrontSpace Γ) :=
  inferInstanceAs (Module ℝ (scalarWaveFrontSubmodule Γ))

/-- The underlying scalar distribution of an element of `𝓓'_Γ(M)`. -/
def toBundleDistribution : ScalarWaveFrontSpace Γ →ₗ[ℝ] BundleDistribution I M ℝ (Trivial M ℝ) :=
  (scalarWaveFrontSubmodule Γ).subtype

theorem toBundleDistribution_injective :
    Injective (toBundleDistribution : ScalarWaveFrontSpace Γ → _) :=
  Subtype.val_injective

@[ext]
theorem ext {u v : ScalarWaveFrontSpace Γ} (h : u.toBundleDistribution = v.toBundleDistribution) :
    u = v :=
  toBundleDistribution_injective h

/-- The wave front set of an element of `𝓓'_Γ(M)` lies in `Γ`. -/
theorem waveFrontSet_toBundleDistribution_subset (u : ScalarWaveFrontSpace Γ) :
    BundleTest.waveFrontSet I u.toBundleDistribution ⊆ Γ :=
  u.property

/-- A scalar distribution with wave front set in `Γ` as an element of `𝓓'_Γ(M)`. -/
def mk (T : BundleDistribution I M ℝ (Trivial M ℝ)) (hT : BundleTest.waveFrontSet I T ⊆ Γ) :
    ScalarWaveFrontSpace Γ :=
  ⟨T, hT⟩

@[simp]
theorem toBundleDistribution_mk (T : BundleDistribution I M ℝ (Trivial M ℝ))
    (hT : BundleTest.waveFrontSet I T ⊆ Γ) : (mk T hT).toBundleDistribution = T :=
  (rfl)

@[simp]
theorem mk_toBundleDistribution (u : ScalarWaveFrontSpace Γ) :
    mk u.toBundleDistribution u.waveFrontSet_toBundleDistribution_subset = u :=
  (rfl)

/-- The scalar distributions in `𝓓'_Γ(M)` are those with wave front set in `Γ`. -/
theorem range_toBundleDistribution :
    LinearMap.range (toBundleDistribution : ScalarWaveFrontSpace Γ →ₗ[ℝ] _) =
      scalarWaveFrontSubmodule Γ :=
  Submodule.range_subtype _

/-! ### Readings in charts and the normal topology -/

/-- The reading in the preferred chart at `α`, as a linear map into the Euclidean space
`𝓓'_{Γ_α}` of the chart target. Its continuous version for the normal topology is
`TauCeti.BundleDistribution.ScalarWaveFrontSpace.chartReadingCLM`. -/
def chartReadingₗ (α : M) :
    ScalarWaveFrontSpace Γ →ₗ[ℝ] TauCeti.WaveFrontSpace
      ⟨(scalarDensityChart I α).target, (scalarDensityChart I α).open_target⟩
      (chartCone I Γ α) where
  toFun u := TauCeti.WaveFrontSpace.mk (u.toBundleDistribution.chartReading α)
    ((waveFrontSet_chartReading_subset_chartCone _ α).trans
      (chartCone_mono u.waveFrontSet_toBundleDistribution_subset α))
  map_add' u v := TauCeti.WaveFrontSpace.ext (by simp)
  map_smul' a u := TauCeti.WaveFrontSpace.ext (by
    ext φ
    simp [Complex.real_smul])

/-- The **normal topology** on `𝓓'_Γ(M)`: the coarsest topology for which the readings in the
preferred charts are continuous for the normal topologies of the chart targets. -/
instance instTopologicalSpace : TopologicalSpace (ScalarWaveFrontSpace Γ) :=
  .induced (LinearMap.pi fun α : M ↦ chartReadingₗ (Γ := Γ) α) inferInstance

/-- The **reading in the preferred chart** `c_α` at `α`, a continuous linear map from `𝓓'_Γ(M)`
to the Euclidean space `𝓓'_{Γ_α}` of the chart target with its normal topology. -/
def chartReadingCLM (α : M) :
    ScalarWaveFrontSpace Γ →L[ℝ] TauCeti.WaveFrontSpace
      ⟨(scalarDensityChart I α).target, (scalarDensityChart I α).open_target⟩
      (chartCone I Γ α) :=
  ⟨chartReadingₗ α, (continuous_apply α).comp
    (continuous_induced_dom (f := ⇑(LinearMap.pi fun α : M ↦ chartReadingₗ (Γ := Γ) α)))⟩

@[simp]
theorem toDistribution_chartReadingCLM (α : M) (u : ScalarWaveFrontSpace Γ) :
    (chartReadingCLM α u).toDistribution = u.toBundleDistribution.chartReading α :=
  TauCeti.WaveFrontSpace.toDistribution_mk _ _

/-- **Continuity into `𝓓'_Γ(M)`** is continuity of the readings in all the preferred charts. -/
theorem continuous_iff {X : Type*} [TopologicalSpace X] {f : X → ScalarWaveFrontSpace Γ} :
    Continuous f ↔ ∀ α, Continuous fun x ↦ chartReadingCLM α (f x) :=
  continuous_induced_rng.trans continuous_pi_iff

/-- **Convergence in `𝓓'_Γ(M)`** is convergence of the readings in all the preferred charts, for
the normal topologies of the chart targets. -/
theorem tendsto_nhds_iff {ι : Type*} {l : Filter ι} {f : ι → ScalarWaveFrontSpace Γ}
    {u : ScalarWaveFrontSpace Γ} :
    Tendsto f l (𝓝 u) ↔ ∀ α, Tendsto (fun i ↦ chartReadingCLM α (f i)) l
      (𝓝 (chartReadingCLM α u)) := by
  rw [nhds_induced, tendsto_comap_iff, tendsto_pi_nhds]
  rfl

instance : IsTopologicalAddGroup (ScalarWaveFrontSpace Γ) :=
  isTopologicalAddGroup_induced (LinearMap.pi fun α : M ↦ chartReadingₗ (Γ := Γ) α)

/-- A scalar distribution is determined by its readings in the preferred charts, so `𝓓'_Γ(M)` is
Hausdorff. -/
instance : T2Space (ScalarWaveFrontSpace Γ) := by
  refine .of_injective_continuous (f := fun u α ↦ chartReadingCLM α u) (fun u v h ↦ ext ?_)
    (continuous_pi fun α ↦ (chartReadingCLM α).continuous)
  refine ext_restrictCLM_chartReading (W := fun α ↦
    ⟨(scalarDensityChart I α).target, (scalarDensityChart I α).open_target⟩) (fun _ ↦ le_rfl)
    (fun α ↦ ?_) fun α ↦ ?_
  · have h := (scalarDensityChart I α).map_source (mem_baseSetChart_source _ α)
    rwa [coe_baseSetChart] at h
  · have hα := congrArg TauCeti.WaveFrontSpace.toDistribution (congrFun h α)
    simp only [toDistribution_chartReadingCLM] at hα
    rw [hα]

/-- **Continuity into `𝓓'_Γ(M)` is local in the charts.** A map into `𝓓'_Γ(M)` is continuous when
every point `z` of every preferred chart target has an open neighbourhood `B` in the chart target
on which the restrictions of the readings are continuous, for the normal topology of `𝓓'` on `B`
with wave front sets in the part of `Γ_α` over `B`. -/
theorem continuous_of_forall_exists_restrictCLM {X : Type*} [TopologicalSpace X]
    {f : X → ScalarWaveFrontSpace Γ}
    (h : ∀ α, ∀ z ∈ (scalarDensityChart I α).target, ∃ B : Opens E, z ∈ B ∧
      (B : Set E) ⊆ (scalarDensityChart I α).target ∧ Continuous fun x ↦
        TauCeti.WaveFrontSpace.restrictCLM (Ω' := B) (Γ' := chartCone I Γ α ∩ (B : Set E) ×ˢ univ)
          subset_rfl (chartReadingCLM α (f x))) :
    Continuous f := by
  refine continuous_iff.2 fun α ↦ ?_
  choose B hzB hB hcont using h α
  exact TauCeti.WaveFrontSpace.continuous_of_forall_restrictCLM
    (U := fun z : (scalarDensityChart I α).target ↦ B z z.property)
    (le_antisymm (iSup_le fun z ↦ hB z z.property) fun z hz ↦
      Opens.mem_iSup.2 ⟨⟨z, hz⟩, hzB z hz⟩)
    fun z ↦ hcont z z.property

/-- The inclusion `𝓓'_Γ(M) → 𝓓'_Γ'(M)` for `Γ ⊆ Γ'`, a continuous linear map. -/
def inclusionCLM (h : Γ ⊆ Γ') : ScalarWaveFrontSpace Γ →L[ℝ] ScalarWaveFrontSpace Γ' where
  toFun u := mk u.toBundleDistribution (u.waveFrontSet_toBundleDistribution_subset.trans h)
  map_add' _ _ := (rfl)
  map_smul' _ _ := (rfl)
  cont := continuous_iff.2 fun α ↦
    ((TauCeti.WaveFrontSpace.inclusionCLM (chartCone_mono h α)).restrictScalars ℝ ∘L
      chartReadingCLM α).continuous.congr fun u ↦ TauCeti.WaveFrontSpace.ext (by simp)

@[simp]
theorem toBundleDistribution_inclusionCLM (h : Γ ⊆ Γ') (u : ScalarWaveFrontSpace Γ) :
    (inclusionCLM h u).toBundleDistribution = u.toBundleDistribution :=
  (rfl)

end ScalarWaveFrontSpace

end TauCeti.BundleDistribution
