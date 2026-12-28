/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.BundlePullback
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.Restriction.Scalar
public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Opens
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Restriction
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
public import TauCeti.Geometry.Manifold.VectorBundle.Section.ExtendByZero.WaveFrontSet
import TauCeti.MeasureTheory.Measure.Haar.Unique

/-!
# Restriction of distributional sections to open subsets as a pullback

Let `U` be an open subset of a manifold `M` without boundary, modelled on a finite-dimensional real
inner product space, and `V` a smooth real vector bundle of finite rank over `M`. The restriction
`T|_U` of a distributional section `T` of `V` (`TauCeti.BundleDistribution.restrictCLM`) is defined
by extending the tests on `U` by zero. This file shows that it is the pullback of `T` along the
inclusion `ι : U → M` (`ContMDiffMap.subtypeVal`), which is defined for every `T` because `ι` is a
submersion (`TauCeti.BundleDistribution.restrictCLM_eq_bundlePullback`), and that

`WF(T|_U) = WF(T) ∩ T*U`

(`TauCeti.BundleDistribution.waveFrontSet_restrictCLM`), where covectors of `U` are read as
covectors of `M` through `TauCeti.CotangentBundle.openInclusion`.

For a scalar distribution `T`, the restriction is the pullback `ι^* T`, a functional on the tests of
the trivial line bundle over `U`. It pairs a test with `T` after extension by zero
(`TauCeti.BundleDistribution.scalarTestExtensionCLM`,
`TauCeti.BundleDistribution.pullback_subtypeVal_apply`), and it is read in charts by restriction.

## The argument

The preferred chart `c_α` of `U` at a point `α` is the restriction to `U` of the preferred chart of
`M` at `α` (`TauCeti.BundleDistribution.scalarDensityChart_opens`), and the preferred frames of the
two density lines agree. Hence the test density `φ |dc_α|` of a test function `φ` on the target of
the chart of `U` extends by zero to the test density of `φ` on `M`
(`TauCeti.BundleDistribution.scalarTestExtensionCLM_chartDensityCLM`), and the reading of `ι^* T` at
`α` is the restriction of the reading of `T` at `α`
(`TauCeti.BundleDistribution.chartReading_pullback_subtypeVal`). The covectors of a set `Γ` lying
over `U` are read in the two charts as the same vectors
(`TauCeti.BundleDistribution.chartCone_preimage_openInclusion`). Distributional sections of a bundle
are compared through their contractions with the smooth sections of `V*`.

## Main declarations

* `TauCeti.BundleDistribution.readCovector_opens`,
  `TauCeti.BundleDistribution.chartCone_preimage_openInclusion`: covectors of an open subset read in
  its preferred charts.
* `TauCeti.BundleDistribution.pullback_subtypeVal_apply`: the pullback of a scalar distribution
  along the inclusion is the transpose of extension by zero.
* `TauCeti.BundleDistribution.chartReading_pullback_subtypeVal`: its readings are the restrictions
  of the readings of the distribution.
* `TauCeti.BundleDistribution.restrictCLM_eq_bundlePullback`: the restriction of a distributional
  section is its pullback along the inclusion.
* `TauCeti.BundleDistribution.waveFrontSet_pullback_subtypeVal`,
  `TauCeti.BundleDistribution.waveFrontSet_restrictCLM`: the wave front set of a restriction.
* `TauCeti.BundleDistribution.isOpen_diff_preimage_openInclusion`,
  `TauCeti.BundleDistribution.smul_mem_preimage_openInclusion`,
  `TauCeti.BundleDistribution.snd_ne_zero_of_mem_preimage_openInclusion`: the part over `U` of a
  closed cone of nonzero covectors is a closed cone of nonzero covectors.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §6.3 (distributions on manifolds and their restrictions), Theorem 8.2.4 (the
  pullback of distributions) and §8.2 after it (wave front sets on manifolds).
-/

public section

noncomputable section

open Bundle Set Function TopologicalSpace Distribution ContinuousLinearMap MeasureTheory
open scoped Manifold ContDiff Distributions Topology CompactConvergenceCLM

namespace TauCeti.BundleDistribution

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {U : Opens M}

/-! ### Restriction as a pullback -/

section Pullback

variable [I.Boundaryless] [T2Space M] [MeasurableSpace E] [BorelSpace E]

section Scalar

variable {𝕜 : Type} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedAlgebra 𝕜 ℂ]
  [IsScalarTower ℝ 𝕜 ℂ] {T : BundleDistribution I M ℝ (Trivial M ℝ) 𝕜}
  (h : ∀ p ∈ BundleTest.waveFrontSet I T, ∀ x : U,
    ContMDiffMap.subtypeVal (n := ∞) (I := I) U x = p.proj →
      p.snd ∘L mfderiv I I (ContMDiffMap.subtypeVal (n := ∞) (I := I) U) x ≠ 0)

/-- **Scalar restriction.** The pullback of a scalar distribution `T` along the inclusion of an open
subset pairs a test with `T` after extension by zero. -/
@[simp]
theorem pullback_subtypeVal_apply (φ : DualDensityTest I U ℝ (Trivial U ℝ)) :
    T.pullback (ContMDiffMap.subtypeVal (n := ∞) (I := I) U) h φ =
      T (scalarTestExtensionCLM I U φ) := by
  set ι : C^∞⟮I, U; I, M⟯ := ContMDiffMap.subtypeVal U
  suffices hS : (scalarTestExtensionCLM I U).precompCompactConvergenceCLM 𝕜 T = T.pullback ι h by
    rw [← hS, ContinuousLinearMap.precompCompactConvergenceCLM_apply_apply]
  -- On the domain `D` of the coordinate expression `c' ∘ ι ∘ c⁻¹` of the inclusion, which is the
  -- identity of `D`, the pullback of the reading of `T` is its restriction.
  refine (eq_pullback_iff h).2 fun x ↦ ?_
  -- The Haar constants of the source and of the target cancel.
  rw [div_self (Measure.coe_addHaarScalarFactor_ne_zero (Module.finBasis ℝ E).addHaar volume),
    one_smul]
  set c := scalarDensityChart I x
  set c' := scalarDensityChart I (ι x)
  set D := ι.chartPreimage c c'
  have hid : ContDiffOn ℝ ∞ (id : E → E) D := contDiffOn_id
  have hD : D ≤ ⟨c.target, c.open_target⟩ := ι.chartPreimage_le
  have hD' : D ≤ ⟨c'.target, c'.open_target⟩ :=
    hD.trans (scalarDensityChart_opens_target_le x)
  have hidΩ : MapsTo (id : E → E) D (⟨c'.target, c'.open_target⟩ : Opens E) := fun _ hz ↦ hD' hz
  have hidsurj : ∀ z ∈ D, Surjective (fderiv ℝ (id : E → E) z) := fun _ _ ↦ by
    simpa using surjective_id
  have heq : ∀ z ∈ D, id z = (c' ∘ ι ∘ c.symm) z := fun z hz ↦
    ((congrArg c' (scalarDensityChart_opens_symm_apply (hD hz))).trans
      (c'.right_inv (hD' hz))).symm
  refine Eq.trans ?_ (Distribution.pullback_congr (f₂ := c' ∘ ι ∘ c.symm) hid hidΩ heq
    (adjoint_fderiv_apply_ne_zero_of_surjective hidsurj _)
    (T := T.chartReading (ι x))).symm
  rw [pullback_eq_compCLMOfSubmersion hid hidΩ hidsurj, compCLMOfSubmersion_id]
  ext φ
  rw [restrictCLM_chartReading_apply, restrictCLM_chartReading_apply,
    ContinuousLinearMap.precompCompactConvergenceCLM_apply_apply,
    scalarTestExtensionCLM_chartDensityCLM x hD]
  -- The base point `ι x` is `x` by definition.
  rfl

/-- The reading at `α` of the pullback of `T` along the inclusion of an open subset is the
restriction of the reading of `T` at `α`. -/
@[simp]
theorem chartReading_pullback_subtypeVal (α : U) :
    (T.pullback (ContMDiffMap.subtypeVal U) h).chartReading α =
      Distribution.restrictCLM (T.chartReading (α : M)) := by
  ext φ
  rw [← Distribution.restrictCLM_self ((T.pullback (ContMDiffMap.subtypeVal U) h).chartReading α),
    restrictCLM_chartReading_apply, restrictCLM_chartReading_apply, pullback_subtypeVal_apply,
    scalarTestExtensionCLM_chartDensityCLM α le_rfl]

/-- On an open set `B` which the transition `κ = c_β ∘ c_α⁻¹` between preferred charts of `M` maps
into the target of the chart of `U` at `β`, the reading of `T` at `α` is the pullback along `κ` of
the reading at `β` of the pullback of `T` to `U`. -/
theorem restrictCLM_chartReading_eq_compCLMOfOpenPartialHomeomorph_pullback_subtypeVal (α : M)
    (β : U) {B : Opens E}
    (hB : (B : Set E) ⊆ ((scalarDensityChart I α).symm.trans (scalarDensityChart I (β : M))).source)
    (hBβ : MapsTo ((scalarDensityChart I α).symm.trans (scalarDensityChart I (β : M))) B
      (⟨(scalarDensityChart I β).target, (scalarDensityChart I β).open_target⟩ : Opens E)) :
    (Distribution.restrictCLM (T.chartReading α) : 𝓓'(B, ℂ)) =
      compCLMOfOpenPartialHomeomorph
        ((scalarDensityChart I α).symm.trans (scalarDensityChart I (β : M)))
        (contDiffOn_scalarDensityChart_symm_trans_and_symm (β : M) α).1
        (contDiffOn_scalarDensityChart_symm_trans_and_symm (β : M) α).2 hB hBβ
        ((T.pullback (ContMDiffMap.subtypeVal U) h).chartReading β) := by
  rw [chartReading_pullback_subtypeVal, restrictCLM_chartReading_eq_compCLMOfOpenPartialHomeomorph
    T (β : M) α hB, ← restrictCLM_compCLMOfOpenPartialHomeomorph (U := B) (hU := hB)
      (hUΩ := (mapsTo_scalarDensityChart_symm_trans (β : M) α).mono_left hB) le_rfl
      (scalarDensityChart_opens_target_le β), Distribution.restrictCLM_self]

end Scalar

end Pullback

/-! ### Covectors of an open subset -/

section Cone

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The pullback of a set of covectors along the inclusion of an open subset `U` consists of the
covectors of `U` which, viewed on `M`, belong to the set. -/
@[simp]
theorem covectorPullback_subtypeVal (Γ : Set (CotangentBundle I M)) :
    (ContMDiffMap.subtypeVal U : C^∞⟮I, U; I, M⟯).covectorPullback Γ =
      CotangentBundle.openInclusion U ⁻¹' Γ := by
  ext p
  rw [ContMDiffMap.mem_covectorPullback, mem_preimage, CotangentBundle.openInclusion_def]
  refine ⟨fun ⟨η, hη, he⟩ ↦ ?_, fun hp ↦ ⟨_, hp, ?_⟩⟩
  · have hη' : p.snd ∘L
        (Manifold.tangentSpaceOpenEquiv (I := I) p.proj).symm.toContinuousLinearMap = η := by
      ext v
      rw [← he, ContinuousLinearMap.comp_assoc]
      exact congrArg η ((Manifold.mfderiv_subtype_val_apply p.proj _).trans
        (Manifold.tangentSpaceOpenEquiv_symm_apply p.proj v))
    rw [hη']
    exact hη
  · ext v
    exact congrArg p.snd ((Manifold.tangentSpaceOpenEquiv_symm_apply p.proj _).trans
      (Manifold.mfderiv_subtype_val_apply p.proj v))

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The part over `U` of a set of nonzero covectors consists of nonzero covectors. -/
theorem snd_ne_zero_of_mem_preimage_openInclusion {Γ : Set (CotangentBundle I M)}
    (hΓ0 : ∀ p ∈ Γ, p.snd ≠ 0) :
    ∀ p ∈ CotangentBundle.openInclusion U ⁻¹' Γ, p.snd ≠ 0 := by
  intro p hp h0
  refine hΓ0 _ hp (ContinuousLinearMap.ext fun v ↦ ?_)
  exact (CotangentBundle.openInclusion_snd_apply U p v).trans
    (congrArg (· ((Manifold.tangentSpaceOpenEquiv (I := I) p.proj).symm v)) h0)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The part over `U` of a cone of covectors is a cone. -/
theorem smul_mem_preimage_openInclusion {Γ : Set (CotangentBundle I M)}
    (hcone : ∀ p ∈ Γ, ∀ t : ℝ, 0 < t → TotalSpace.mk p.proj (t • p.snd) ∈ Γ) :
    ∀ p ∈ CotangentBundle.openInclusion U ⁻¹' Γ, ∀ t : ℝ, 0 < t →
      TotalSpace.mk p.proj (t • p.snd) ∈ CotangentBundle.openInclusion U ⁻¹' Γ := by
  intro p hp t ht
  rw [mem_preimage, CotangentBundle.openInclusion_def] at hp ⊢
  exact hcone _ hp t ht

omit [FiniteDimensional ℝ E] in
/-- The part over `U` of a set of covectors closed in the complement of the zero section is closed
in the complement of the zero section. -/
theorem isOpen_diff_preimage_openInclusion {Γ : Set (CotangentBundle I M)}
    (hΓ : IsOpen (zeroSectionCompl (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) \ Γ)) :
    IsOpen (zeroSectionCompl (E →L[ℝ] ℝ) (fun x : U ↦ TangentSpace I x →L[ℝ] ℝ) \
      CotangentBundle.openInclusion U ⁻¹' Γ) := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  convert hΓ.preimage (CotangentBundle.isOpenEmbedding_openInclusion (I := I) U).continuous
    using 1
  ext p
  refine and_congr_left fun _ ↦ ⟨fun h ↦ mem_zeroSectionCompl.2 fun h0 ↦ ?_,
    fun h ↦ mem_zeroSectionCompl.2 fun h0 ↦ ?_⟩
  · refine mem_zeroSectionCompl.1 h (ContinuousLinearMap.ext fun v ↦ ?_)
    exact (CotangentBundle.openInclusion_snd_apply_mfderiv U p v).symm.trans
      (congrArg (· (mfderiv I I (Subtype.val : U → M) p.proj v)) h0)
  · exact snd_ne_zero_of_mem_preimage_openInclusion (U := U)
      (Γ := zeroSectionCompl (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ))
      (fun _ hp ↦ mem_zeroSectionCompl.1 hp) p h h0

variable [I.Boundaryless]

/-- A covector of `U` and the same covector viewed on `M` are read as the same vector in the
preferred charts at `α`, whose inverses have the same differential. -/
theorem readCovector_opens {α x : U} (hx : x ∈ (scalarDensityChart I α).source)
    (ξ : TangentSpace I x →L[ℝ] ℝ) :
    readCovector I α x ξ = readCovector I (α : M) (x : M)
      (ξ ∘L (Manifold.tangentSpaceOpenEquiv (I := I) x).symm.toContinuousLinearMap) := by
  have key : ∀ c : OpenPartialHomeomorph U E, x ∈ c.source →
      c = (scalarDensityChart I (α : M)).subtypeRestr ⟨α⟩ →
      (ξ ∘L mfderiv 𝓘(ℝ, E) I c.symm (c x) : E →L[ℝ] ℝ) =
        (ξ ∘L (Manifold.tangentSpaceOpenEquiv (I := I) x).symm.toContinuousLinearMap) ∘L
          mfderiv 𝓘(ℝ, E) I (scalarDensityChart I (α : M)).symm
            (scalarDensityChart I (α : M) (x : M)) := by
    rintro _ hx rfl
    ext v
    exact congrArg ξ (((scalarDensityChart I (α : M)).mfderiv_subtypeRestr_symm_apply ⟨α⟩
      (((scalarDensityChart I (α : M)).subtypeRestr ⟨α⟩).map_source hx) v).trans
        (Manifold.tangentSpaceOpenEquiv_symm_apply x _).symm)
  exact (readCovector_def α x ξ).trans ((congrArg _ (key _ hx (scalarDensityChart_opens α))).trans
    (readCovector_def (α : M) (x : M) _).symm)

/-- **Cones of an open subset in charts.** In the preferred chart at `α`, the part over `U` of a set
`Γ` of covectors of `M` is read as the part of the reading of `Γ` over the target of the chart of
`U`. -/
theorem chartCone_preimage_openInclusion (Γ : Set (CotangentBundle I M)) (α : U) :
    chartCone I (CotangentBundle.openInclusion U ⁻¹' Γ) α =
      chartCone I Γ (α : M) ∩ (scalarDensityChart I α).target ×ˢ univ := by
  ext q
  simp only [mem_chartCone_iff, mem_inter_iff, mem_prod, mem_univ, and_true]
  constructor
  · rintro ⟨p, hp, hps, rfl⟩
    rw [mem_preimage, CotangentBundle.openInclusion_def] at hp
    exact ⟨⟨_, hp, mem_scalarDensityChart_opens_source.1 hps,
      Prod.ext (scalarDensityChart_opens_apply _ _).symm (readCovector_opens hps _).symm⟩,
      (scalarDensityChart I α).map_source hps⟩
  · rintro ⟨⟨p, hp, hps, rfl⟩, hq⟩
    -- The base point of `p` lies in `U`, since it is read in the target of the chart of `U`.
    have hpU : p.proj ∈ U := mem_of_scalarDensityChart_mem_opens_target hps hq
    obtain ⟨p, rfl⟩ := (CotangentBundle.range_openInclusion U).superset
      ((CotangentBundle.mem_overOpen U p).2 hpU)
    have hps' := mem_scalarDensityChart_opens_source.2
      (CotangentBundle.proj_openInclusion U p ▸ hps)
    refine ⟨p, hp, hps', ?_⟩
    rw [CotangentBundle.openInclusion_def]
    exact Prod.ext (scalarDensityChart_opens_apply _ _) (readCovector_opens hps' _)

end Cone

/-! ### The wave front set of a restriction -/

section WaveFrontSet

variable [I.Boundaryless] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

/-- **The wave front set of a restriction.** A covector of `U` lies in `WF(T|_U)` exactly when,
viewed on `M`, it lies in `WF(T)`. -/
@[simp]
theorem waveFrontSet_restrictCLM [LindelofSpace U] (T : BundleDistribution I M F V) :
    BundleTest.waveFrontSet I (restrictCLM (I := I) (F := F) (V := V) (U := U) T) =
      CotangentBundle.openInclusion U ⁻¹' BundleTest.waveFrontSet I T := by
  refine Eq.trans ?_ (BundleTest.waveFrontSet_restrictDualCLM (U := U)
    (V := DensityBundle.ambientHomBundle (I := I) (V := V)) T)
  -- The comparison of the dual densities of `U` and of `M` is a smooth bundle isomorphism, so its
  -- transpose does not change the wave front set.
  refine Eq.trans ?_ (BundleTest.waveFrontSet_localOperatorDualCLM_mapLinearMap
    (I := I) (F₁ := F →L[ℝ] ℝ) (F₂ := F →L[ℝ] ℝ)
    (V₁ := DensityBundle.openHomBundle (I := I) (V := V) (U := U))
    (V₂ := DensityBundle.pullbackAmbientHomBundle (I := I) (V := V) (U := U))
    (ϕ := fun x ↦ (DensityBundle.openHomEquiv (I := I) (V := V) x).toLinearEquiv.toLinearMap)
    DensityBundle.contMDiff_openHomEquiv
    (ψ := fun x ↦ (DensityBundle.openHomEquiv (I := I) (V := V) x).symm.toLinearEquiv.toLinearMap)
    DensityBundle.contMDiff_openHomEquiv_symm
    (fun x v ↦ (DensityBundle.openHomEquiv x).apply_symm_apply v) _)
  refine congrArg _ (DFunLike.ext _ _ fun s ↦ ?_)
  rw [restrictCLM_apply_eq_restrictDualCLM, BundleTest.localOperatorDualCLM_apply]
  refine congrArg _ (BundleTest.ext fun x ↦ ?_)
  rw [BundleTest.openDensityHomCLE_apply, BundleTest.localOperatorCLM_apply]
  exact (ContMDiffSection.mapLinearMap_apply (𝕜 := ℝ) (I := I)
    (F := F →L[ℝ] ℝ) (G := F →L[ℝ] ℝ)
    (V := DensityBundle.openHomBundle (I := I) (V := V) (U := U))
    (W := DensityBundle.pullbackAmbientHomBundle (I := I) (V := V) (U := U))
    (fun x ↦ (DensityBundle.openHomEquiv (I := I) (V := V) x).toLinearEquiv.toLinearMap)
    DensityBundle.contMDiff_openHomEquiv _ x).symm

/-- The wave front set of a distributional section lies in `Γ` as soon as, for every member `U i` of
an open cover, that of its restriction to `U i` lies in the part of `Γ` over `U i`. -/
theorem waveFrontSet_subset_of_forall_waveFrontSet_restrictCLM_subset {ι : Type*}
    {U : ι → Opens M} [∀ i, LindelofSpace (U i)] (hU : ⨆ i, U i = ⊤)
    {T : BundleDistribution I M F V} {Γ : Set (CotangentBundle I M)}
    (h : ∀ i, BundleTest.waveFrontSet I (restrictCLM (I := I) (F := F) (V := V) (U := U i) T) ⊆
      CotangentBundle.openInclusion (U i) ⁻¹' Γ) :
    BundleTest.waveFrontSet I T ⊆ Γ := by
  intro p hp
  obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hU ▸ Opens.mem_top p.proj)
  obtain ⟨q, rfl⟩ := (CotangentBundle.range_openInclusion (U i)).superset
    ((CotangentBundle.mem_overOpen (U i) p).2 hi)
  exact h i ((waveFrontSet_restrictCLM (U := U i) T).superset hp)

/-- **The wave front set of a scalar restriction.** A covector of `U` lies in the wave front set of
the pullback of `T` along the inclusion exactly when, viewed on `M`, it lies in `WF(T)`. -/
@[simp]
theorem waveFrontSet_pullback_subtypeVal [MeasurableSpace E] [BorelSpace E]
    {𝕜 : Type} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedAlgebra 𝕜 ℂ]
    [IsScalarTower ℝ 𝕜 ℂ] {T : BundleDistribution I M ℝ (Trivial M ℝ) 𝕜}
    (h : ∀ p ∈ BundleTest.waveFrontSet I T, ∀ x : U,
      ContMDiffMap.subtypeVal (n := ∞) (I := I) U x = p.proj →
        p.snd ∘L mfderiv I I (ContMDiffMap.subtypeVal (n := ∞) (I := I) U) x ≠ 0) :
    BundleTest.waveFrontSet I (T.pullback (ContMDiffMap.subtypeVal U) h) =
      CotangentBundle.openInclusion U ⁻¹' BundleTest.waveFrontSet I T := by
  refine ((waveFrontSet_pullback_subset h).trans (covectorPullback_subtypeVal _).subset).antisymm
    fun p hp ↦ ?_
  rw [mem_preimage, CotangentBundle.openInclusion_def, BundleTest.mem_waveFrontSet_iff] at hp
  have hs := mem_baseSetChart_source (F := ℝ →L[ℝ] ℝ) (I := I)
    (fun x : U ↦ Trivial U ℝ x →L[ℝ] DensityBundle I U x) p.proj
  refine BundleTest.mem_waveFrontSet_iff.2 ⟨fun h0 ↦ hp.1 (by rw [h0]; rfl), fun hsm ↦ hp.2 ?_⟩
  -- Both readings at the base point of `p` are microlocally smooth at the same vector.
  have hz := (scalarDensityChart I p.proj).map_source hs
  rw [isMicrolocallySmoothAt_iff_chartReading _ _ hs, ← readCovector_def,
    chartReading_pullback_subtypeVal, Distribution.isMicrolocallySmoothAt_restrictCLM_iff
      (scalarDensityChart_opens_target_le _) hz, readCovector_opens hs,
    scalarDensityChart_opens_apply] at hsm
  rw [isMicrolocallySmoothAt_iff_chartReading _ _ (mem_scalarDensityChart_opens_source.1 hs),
    ← readCovector_def]
  exact hsm

end WaveFrontSet

/-! ### Restriction of distributional sections as a pullback -/

section BundlePullback

variable [I.Boundaryless] [T2Space M] [LindelofSpace M] [LindelofSpace U]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

/-- Contracting `T|_U` with the restriction to `U` of a smooth section `ε` of `V*` gives the
restriction of the contraction `⟨T, ε⟩`, as the transpose of extension by zero. -/
theorem mapCLM_restrictCLM_apply {ε : ∀ x, V x →L[ℝ] Trivial M ℝ x}
    (hε : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun x ↦ V x →L[ℝ] Trivial M ℝ x) x (ε x)))
    (T : BundleDistribution I M F V) (φ : DualDensityTest I U ℝ (Trivial U ℝ)) :
    mapCLM (V := (ContinuousMap.ofClass (ContMDiffMap.subtypeVal (n := ∞) (I := I) U)) *ᵖ V)
        (W := Trivial U ℝ) (Pullback.contMDiff_dual_comp (ContMDiffMap.subtypeVal U) hε)
        (restrictCLM (I := I) (F := F) (V := V) T) φ =
      mapCLM hε T (scalarTestExtensionCLM I U φ) := by
  refine (mapCLM_apply _ _ φ).trans (Eq.trans ?_ (mapCLM_apply hε T _).symm)
  refine (restrictCLM_apply T _).trans (congrArg T (BundleTest.ext fun x ↦ ?_))
  by_cases hx : x ∈ U
  · lift x to U using hx
    refine (testExtensionCLM_apply_of_mem _ x).trans ((DensityBundle.openHomEquiv_apply x _).trans
      ((BundleTest.precompCLM_apply _ φ x).trans ?_))
    rw [BundleTest.precompCLM_apply, scalarTestExtensionCLM_apply_of_mem]
    -- Both sides are `φ x ∘ ε x`, on the fibre `V x` and on that of the pullback of `V`.
    rfl
  · refine (testExtensionCLM_apply_of_notMem _ hx).trans ?_
    rw [BundleTest.precompCLM_apply, scalarTestExtensionCLM_apply_of_notMem _ hx,
      ContinuousLinearMap.zero_comp]

/-- Contracting `T|_U` with the restriction to `U` of a smooth section `ε` of `V*` gives the
pullback of the contraction `⟨T, ε⟩` along the inclusion. -/
theorem mapCLM_restrictCLM [MeasurableSpace E] [BorelSpace E] {ε : ∀ x, V x →L[ℝ] Trivial M ℝ x}
    (hε : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun x ↦ V x →L[ℝ] Trivial M ℝ x) x (ε x)))
    (T : BundleDistribution I M F V) :
    mapCLM (V := (ContinuousMap.ofClass (ContMDiffMap.subtypeVal (n := ∞) (I := I) U)) *ᵖ V)
        (W := Trivial U ℝ) (Pullback.contMDiff_dual_comp (ContMDiffMap.subtypeVal U) hε)
        (restrictCLM (I := I) (F := F) (V := V) T) =
      (mapCLM hε T).pullback (ContMDiffMap.subtypeVal U)
        (BundleTest.comp_mfderiv_ne_zero_of_surjective
          (ContMDiffMap.surjective_mfderiv_subtypeVal (I := I) (U := U))) :=
  DFunLike.ext _ _ fun φ ↦ by rw [mapCLM_restrictCLM_apply hε T φ, pullback_subtypeVal_apply]

/-- **Restriction is a pullback.** The restriction of a distributional section to an open subset is
its pullback along the inclusion, which is a submersion. -/
theorem restrictCLM_eq_bundlePullback [∀ x, IsTopologicalAddGroup (V x)]
    [∀ x, ContinuousSMul ℝ (V x)] [MeasurableSpace E] [BorelSpace E]
    (T : BundleDistribution I M F V) :
    restrictCLM (I := I) (F := F) (V := V) (U := U) T =
      T.bundlePullback (ContMDiffMap.subtypeVal U) (BundleTest.comp_mfderiv_ne_zero_of_surjective
        (ContMDiffMap.surjective_mfderiv_subtypeVal (I := I) (U := U))) :=
  (eq_bundlePullback_iff (E := E) (E' := E) (T := T) (ContMDiffMap.subtypeVal U) _).2
    fun _ hε ↦ mapCLM_restrictCLM hε T

end BundlePullback

end TauCeti.BundleDistribution
