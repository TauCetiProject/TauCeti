/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Besov
public import TauCeti.Geometry.Manifold.VectorBundle.Holder.Little.Extension
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Schwartz
import TauCeti.Analysis.Holder.OpenSet.Comp.Left
import TauCeti.Analysis.Holder.OpenSet.Cutoff
import TauCeti.Analysis.Holder.Zygmund.Schwartz
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import TauCeti.Geometry.Manifold.VectorBundle.Section.TestFunction

/-!
# Hölder estimates for pseudodifferential operators between bundles

Let `M` be a compact manifold modelled on `ℝⁿ`, let `E`, `F` be smooth complex vector bundles over
`M` with finite-dimensional model fibres, and let `P : Γ(E) → Γ(F)` be a classical
pseudodifferential operator of order `m` (`TauCeti.sectionClassicalPseudodifferentialOperators`).
Measure the regularity of sections in the Hölder spaces `C^{k,α}(E)` of finite bundle atlases
(`TauCeti.HolderSection`), whose norm is the maximum over the charts of the `C^{k,α}` norms of the
readings of a section. For integers `a`, `b` with `b + m ≤ a` and `0 < α < 1` this file proves
the **Hölder estimate**

`‖P u‖_{C^{b,α}(F)} ≤ C ‖u‖_{C^{a,α}(E)}`

for smooth sections `u` of `E`
(`TauCeti.exists_norm_ofContMDiffSection_apply_le`).
The little Hölder space `h^{a,α}(E)` (`TauCeti.HolderSection.littleHolder`) is the closure of the
smooth sections in `C^{a,α}(E)`, so `P` extends to a bounded operator
`h^{a,α}(E) → h^{b,α}(F)` (`TauCeti.littleHolderSectionPseudodifferentialCLM`), the unique
continuous operator agreeing with `P` on smooth sections
(`TauCeti.littleHolderSectionPseudodifferentialCLM_ofContMDiffSection`,
`TauCeti.littleHolderSectionPseudodifferentialCLM_eq`). Only the action of `P` on smooth sections
enters; `P` is not extended to the full Hölder space `C^{a,α}(E)` here.

## The argument

The estimate is the Hölder–Zygmund estimate of `P` between chart readings
(`TauCeti.exists_sum_norm_toBesovSpaceCLM_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_sum`), for
`p = ∞` and the order `s = a + α`: it bounds the `𝒞^{s - m}` norms of arbitrary chart readings
`φ · (χ ℓ(t' (P u)) ∘ e⁻¹)` of `P u` by the `𝒞^s` norms of the readings
`ψᵢ · (ρᵢ b_k*(tᵢ u) ∘ eᵢ⁻¹)` of `u` for cutoffs `ψᵢ` adding up to `1`. For `0 < α < 1` and
Schwartz functions, the `𝒞^{k+α}` norm is equivalent to the `C_b^{k,α}` norm
(`TauCeti.BesovSpace.ckHolderSpaceEquiv`, read on Schwartz functions through
`TauCeti.BesovSpace.coe_toCkHolderSpace_toBesovSpaceCLM` and
`TauCeti.BesovSpace.norm_toBesovSpaceCLM_le_norm`), so it remains to compare both families of
readings with the Hölder norms of the atlases.

* For `u`, read in the charts of the atlas `A` of `E` with cutoffs `ψᵢ` coming from a partition of
  unity subordinate to `A`: each reading is the cutoff `ψᵢ` times a coordinate of the reading of
  `u` in chart `i`, a bounded operation from `C^{a,α}` of the chart image to `C^{a,α}(ℝⁿ)`
  (`TauCeti.CkHolderSpaceOn.cutoffSMulL`).
* For `P u`, read in the charts of the atlas `B` of `F` with cutoffs `φⱼ` equal to `1` on the
  chart images and the coordinate functionals `ℓₗ` of a basis `(cₗ)` of the model fibre: on the
  image of chart `j` the reading of `P u` is `∑ₗ (φⱼ · ℓₗ(t'ⱼ (P u)) ∘ eⱼ⁻¹) cₗ`, so its
  `C^{b,α}` norm there is controlled by the `C_b^{b,α}` norms of the readings.

## Main results

* `TauCeti.exists_norm_ofContMDiffSection_apply_le`: the Hölder estimate
  `‖P u‖_{C^{b,α}} ≤ C ‖u‖_{C^{a,α}}` on smooth sections, for `b + m ≤ a`.
* `TauCeti.littleHolderSectionPseudodifferentialCLM`: the bounded operator
  `h^{a,α}(E) → h^{b,α}(F)` extending `P`, with
  `TauCeti.littleHolderSectionPseudodifferentialCLM_ofContMDiffSection` and
  `TauCeti.littleHolderSectionPseudodifferentialCLM_eq`.

## References

* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I,
  (3.32)–(3.34) (pseudodifferential operators on the Zygmund spaces).
* A. Lunardi, *Analytic Semigroups and Optimal Regularity in Parabolic Problems*, Birkhäuser
  (1995), Chapter 0, for little Hölder spaces as closures of smooth functions.
-/

public section

noncomputable section

open Bundle Set Metric TauCeti
open scoped ContDiff Manifold Distributions SchwartzMap ENNReal NNReal

namespace TauCeti

open OpenPartialHomeomorph HolderSection

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {a b : ℕ} {α : ℝ≥0}

/-! ### Comparing chart readings with Hölder norms -/

omit [T2Space M] [FiniteDimensional ℂ V] in
/-- **A chart reading of a section is controlled by its Hölder norm.** Let `ψ` be a cutoff with
support in the image of chart `i` of a finite bundle atlas `A` of `E`, `ρ` a smooth function
supported in the base set of the trivialization of chart `i` and equal to `1` on the chart domain,
and `ℓ` a functional on the model fibre. For `0 < α < 1` the `𝒞^{a+α}` norm of the reading
`ψ · (ρ ℓ(tᵢ u) ∘ eᵢ⁻¹)` of a smooth section `u` is at most `C ‖u‖_{C^{a,α}}`. -/
private theorem exists_norm_toBesovSpaceCLM_cutoffPushforwardSchwartz_le
    (A : FiniteBundleAtlas (CoordinateSpace n) M V E) (hα0 : 0 < α) (hα1 : α < 1) (i : Fin A.n)
    (ψ : 𝓓(⟨(A.chart i).target, (A.chart i).open_target⟩, ℝ)) (hψ : tsupport ψ ⊆ A.image i)
    (ρ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : tsupport ρ ⊆ (A.triv i).baseSet)
    (hρ1 : ∀ x ∈ A.dom i, ρ x = 1) (ℓ : V →L[ℂ] ℂ) (β : ContDiffBump (0 : CoordinateSpace n)) :
    ∃ C, 0 ≤ C ∧ ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      ‖SchwartzMap.toBesovSpaceCLM ℂ β (a + α) ∞ ∞
          ((A.chart i).cutoffPushforwardSchwartz (IsManifold.chart_mem_maximalAtlas _) ψ
            ((A.triv i).cutoffFrameCoeff ρ hρ ℓ u))‖ ≤
        C * ‖ofContMDiffSection A (k := a) (by simp) hα1.le u‖ := by
  -- Multiplication by `ψ` is bounded from `C^{a,α}` of the chart image to `C^{a,α}(ℝⁿ)`.
  have hn : ((a : ℕ) : WithTop ℕ∞) + 1 ≤ (⊤ : ℕ∞) := by exact_mod_cast le_top
  have hψk : ContDiff ℝ (a + 1) ψ := ψ.contDiff.of_le hn
  obtain ⟨N, -, hN⟩ := ψ.hasCompactSupport.exists_bound_iteratedFDeriv_of_contDiff
    (n := a + 1) hψk
  have hψb : ∀ j ≤ a + 1, ∀ y, ‖iteratedFDeriv ℝ j ψ y‖ ≤ N.toNNReal :=
    fun j hj y ↦ (hN j hj y).trans (Real.le_coe_toNNReal N)
  obtain ⟨δ, hδ, hδK⟩ :=
    ψ.hasCompactSupport.isCompact.exists_thickening_subset_open (A.image i).isOpen hψ
  have hψΩ : thickening (δ.toNNReal : ℝ) (tsupport ψ) ⊆ A.image i := by
    rwa [Real.coe_toNNReal _ hδ.le]
  set χ := CkHolderSpaceOn.cutoffSMulL (F := ℂ) hψk (Real.toNNReal_pos.2 hδ) hψΩ hα1.le hψb
  set L := CkHolderSpaceOn.compLeftL (k := a) (α := α) (Ω := A.image i) (ℓ.restrictScalars ℝ)
  refine ⟨‖BesovSpace.ofCkHolderSpace ℂ β a α‖ * (‖χ‖ * ‖L‖), by positivity, fun u ↦ ?_⟩
  set w := ofContMDiffSection A (k := a) (by simp) hα1.le u
  -- The reading is `ψ` times the coordinate `ℓ` of the reading of `u` in chart `i`.
  have hf : ⇑(χ (L ((w : ∀ i : Fin A.n, CkHolderSpaceOn a α (A.image i) V) i))) =
      ⇑((A.chart i).cutoffPushforwardSchwartz (IsManifold.chart_mem_maximalAtlas _) ψ
        ((A.triv i).cutoffFrameCoeff ρ hρ ℓ u)) := by
    funext y
    rw [CkHolderSpaceOn.cutoffSMulL_apply, cutoffPushforwardSchwartz_apply,
      Trivialization.cutoffFrameCoeff_apply]
    by_cases hy : y ∈ A.image i
    · have hx := A.symm_mem_dom hy
      rw [CkHolderSpaceOn.extend_apply_of_mem _ hy, CkHolderSpaceOn.compLeftL_apply,
        ofContMDiffSection_apply, FiniteBundleAtlas.coord_def, hρ1 _ hx, one_smul,
        Trivialization.continuousLinearMapAt_apply_of_mem ℂ _ (A.dom_subset_baseSet i hx),
        ContinuousLinearMap.coe_restrictScalars']
    · rw [image_eq_zero_of_notMem_tsupport fun h ↦ hy (hψ h), zero_smul, zero_smul]
  calc _ ≤ ‖BesovSpace.ofCkHolderSpace ℂ β a α‖ * ‖χ (L _)‖ :=
        BesovSpace.norm_toBesovSpaceCLM_le_norm β hα0 hα1 hf
    _ ≤ ‖BesovSpace.ofCkHolderSpace ℂ β a α‖ * (‖χ‖ * (‖L‖ * ‖w‖)) := by
        gcongr
        exact (χ.le_opNorm _).trans (by
          gcongr
          exact (L.le_opNorm _).trans (by gcongr; exact norm_component_le w i))
    _ = _ := by ring

omit [T2Space M] in
/-- **The Hölder norm of a section is controlled by its chart readings.** Let `φ` be a cutoff in
the target of chart `j` of a finite bundle atlas `B` of `F`, equal to `1` on the chart image, `χ` a
smooth function supported in the base set of the trivialization of chart `j` and equal to `1` on
the chart domain, and `(cₗ)` a basis of the model fibre. For `0 < α < 1` the `C^{b,α}` norm of the
reading in chart `j` of a smooth section `v` is at most `C ∑ₗ ‖φ · (χ cₗ*(tⱼ v) ∘ eⱼ⁻¹)‖_{𝒞^{b+α}}`.
-/
private theorem exists_norm_component_le_sum_norm_toBesovSpaceCLM
    (B : FiniteBundleAtlas (CoordinateSpace n) M W F) (hα0 : 0 < α) (hα1 : α < 1) (j : Fin B.n)
    (φ : 𝓓(⟨(B.chart j).target, (B.chart j).open_target⟩, ℝ)) (hφ : ∀ y ∈ B.image j, φ y = 1)
    (χ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hχ : tsupport χ ⊆ (B.triv j).baseSet)
    (hχ1 : ∀ x ∈ B.dom j, χ x = 1) {ι : Type*} [Fintype ι] (c : Module.Basis ι ℂ W)
    (β : ContDiffBump (0 : CoordinateSpace n)) :
    ∃ C, 0 ≤ C ∧ ∀ v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯,
      ‖(ofContMDiffSection B (k := b) (by simp) hα1.le v :
          ∀ j : Fin B.n, CkHolderSpaceOn b α (B.image j) W) j‖ ≤
        C * ∑ l, ‖SchwartzMap.toBesovSpaceCLM ℂ β (b + α) ∞ ∞
          ((B.chart j).cutoffPushforwardSchwartz (IsManifold.chart_mem_maximalAtlas _) φ
            ((B.triv j).cutoffFrameCoeff χ hχ (c.coord l).toContinuousLinearMap v))‖ := by
  set T := BesovSpace.toCkHolderSpace ℂ β b hα0 hα1
  set R := CkHolderSpace.restrictOnL (k := b) (α := α) (F := ℂ) (B.image j)
  set L : ι → CkHolderSpaceOn b α (B.image j) ℂ →L[ℝ] CkHolderSpaceOn b α (B.image j) W :=
    fun l ↦ CkHolderSpaceOn.compLeftL
      ((ContinuousLinearMap.toSpanSingleton ℂ (c l)).restrictScalars ℝ)
  refine ⟨(∑ l, ‖L l‖) * ‖R‖ * ‖T‖, by positivity, fun v ↦ ?_⟩
  set g : ι → 𝓢(CoordinateSpace n, ℂ) := fun l ↦
    (B.chart j).cutoffPushforwardSchwartz (IsManifold.chart_mem_maximalAtlas _) φ
      ((B.triv j).cutoffFrameCoeff χ hχ (c.coord l).toContinuousLinearMap v)
  -- On the chart image the reading of `v` is `∑ₗ gₗ cₗ`.
  have hv : (ofContMDiffSection B (k := b) (by simp) hα1.le v :
      ∀ j : Fin B.n, CkHolderSpaceOn b α (B.image j) W) j =
        ∑ l, L l (R (T (SchwartzMap.toBesovSpaceCLM ℂ β (b + α) ∞ ∞ (g l)))) := by
    refine CkHolderSpaceOn.ext fun y ↦ ?_
    have hx := B.symm_mem_dom y.property
    simp only [CkHolderSpaceOn.sum_apply, L, R, CkHolderSpaceOn.compLeftL_apply,
      CkHolderSpace.restrictOnL_apply, T, BesovSpace.coe_toCkHolderSpace_toBesovSpaceCLM, g,
      cutoffPushforwardSchwartz_apply, Trivialization.cutoffFrameCoeff_apply,
      ofContMDiffSection_apply, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply, hφ _ y.property, hχ1 _ hx, one_smul,
      Trivialization.continuousLinearMapAt_apply_of_mem ℂ _ (B.dom_subset_baseSet j hx),
      LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply]
    rw [FiniteBundleAtlas.coord_def, c.sum_repr]
  rw [hv, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
  calc ‖L l (R (T _))‖ ≤ ‖L l‖ * (‖R‖ * (‖T‖ * ‖SchwartzMap.toBesovSpaceCLM ℂ β (b + α) ∞ ∞ (g l)‖))
        := ((L l).le_opNorm _).trans (by
          gcongr
          exact (R.le_opNorm _).trans (by gcongr; exact T.le_opNorm _))
    _ ≤ (∑ l, ‖L l‖) * ‖R‖ * ‖T‖ * ‖SchwartzMap.toBesovSpaceCLM ℂ β (b + α) ∞ ∞ (g l)‖ := by
        rw [← mul_assoc, ← mul_assoc]
        gcongr
        exact Finset.single_le_sum (f := fun l ↦ ‖L l‖) (fun _ _ ↦ norm_nonneg _)
          (Finset.mem_univ l)

/-! ### The Hölder estimate -/

variable {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} {m : ℝ}

/-- Cutoffs read in the charts of a finite bundle atlas `A`, from a partition of unity
subordinate to it: they are supported in the chart images and their readings on `M` add up to
`1`; and smooth functions supported in the base sets of the trivializations, equal to `1` on the
chart domains. These are the data through which the readings of sections in the charts of `A`
enter the estimates of pseudodifferential operators. -/
private theorem FiniteBundleAtlas.exists_cutoffs {G : Type*} [TopologicalSpace G] {X : M → Type*}
    [TopologicalSpace (TotalSpace G X)] [∀ x, TopologicalSpace (X x)] [FiberBundle G X]
    (A : FiniteBundleAtlas (CoordinateSpace n) M G X) :
    ∃ (ψ : ∀ i, 𝓓(⟨(A.chart i).target, (A.chart i).open_target⟩, ℝ))
      (ρ : Fin A.n → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯),
      (∀ i, tsupport (ψ i) ⊆ A.image i) ∧
      (∀ x, ∑ i, (A.chart i).cutoffPullback (IsManifold.chart_mem_maximalAtlas _) (ψ i) 1 x =
        1) ∧
      (∀ i, tsupport (ρ i) ⊆ (A.triv i).baseSet) ∧ ∀ i, ∀ x ∈ A.dom i, ρ i x = 1 := by
  have := A.compactSpace
  obtain ⟨σ, hσ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, CoordinateSpace n)
    isClosed_univ A.dom A.isOpen_dom fun x _ ↦ A.iUnion_dom.symm ▸ mem_univ x
  choose ψ hψ hψσ using fun i ↦ (A.chart i).exists_testFunction_apply_eq
    (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (A.center i)))
    ((A.isCompact_closure_dom i).of_isClosed_subset (isClosed_tsupport _)
      ((hσ i).trans subset_closure)) ((hσ i).trans (A.dom_subset_chart_source i))
  choose θ hθ hθ1 _ hθb _ using fun i ↦
    (A.isCompact_closure_dom i).exists_contMDiff_one_nhds_tsupport_subset
      𝓘(ℝ, CoordinateSpace n) (A.triv i).open_baseSet (A.closure_dom_subset_baseSet i)
  refine ⟨ψ, fun i ↦ ⟨θ i, hθ i⟩,
    fun i ↦ (hψ i).trans fun y hy ↦ A.mem_image.2 (image_mono (hσ i) hy), fun x ↦ ?_, hθb,
    fun i x hx ↦ (hθ1 i).self_of_nhdsSet x (subset_closure hx)⟩
  -- The readings of the cutoffs on `M` are the functions of the partition of unity.
  have h (i : Fin A.n) :
      (A.chart i).cutoffPullback (IsManifold.chart_mem_maximalAtlas _) (ψ i) 1 x = σ i x := by
    by_cases hx : x ∈ (A.chart i).source
    · rw [cutoffPullback_one_apply_of_mem _ _ hx, hψσ i x hx]
    · rw [cutoffPullback_apply_of_notMem _ _ _ hx,
        image_eq_zero_of_notMem_tsupport fun h ↦ hx (A.dom_subset_chart_source i (hσ i h))]
  simp only [h, ← finsum_eq_sum_of_fintype, σ.sum_eq_one (mem_univ x)]

/-- A cutoff in the target of chart `i` of a finite bundle atlas `A`, equal to `1` on the chart
image, and a smooth function supported in the base set of the trivialization of chart `i`, equal
to `1` on the chart domain. Through them the reading of a section in chart `i` of `A` is a chart
reading of the section. -/
private theorem FiniteBundleAtlas.exists_cutoff_eq_one {G : Type*} [TopologicalSpace G]
    {X : M → Type*} [TopologicalSpace (TotalSpace G X)] [∀ x, TopologicalSpace (X x)]
    [FiberBundle G X] (A : FiniteBundleAtlas (CoordinateSpace n) M G X) (i : Fin A.n) :
    ∃ (φ : 𝓓(⟨(A.chart i).target, (A.chart i).open_target⟩, ℝ))
      (χ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯),
      (∀ y ∈ A.image i, φ y = 1) ∧ tsupport χ ⊆ (A.triv i).baseSet ∧ ∀ x ∈ A.dom i, χ x = 1 := by
  obtain ⟨θ, hθ, hθ1, hθc, hθs, -⟩ :=
    (A.isCompact_closure_dom i).exists_contMDiff_one_nhds_tsupport_subset
      𝓘(ℝ, CoordinateSpace n) ((A.chart i).open_source.inter (A.triv i).open_baseSet)
      fun x hx ↦ ⟨A.closure_dom_subset_source i hx, A.closure_dom_subset_baseSet i hx⟩
  obtain ⟨φ, -, hφ⟩ := (A.chart i).exists_testFunction_apply_eq
    (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (A.center i)))
    (ψ := ⟨θ, hθ⟩) hθc (hθs.trans inter_subset_left)
  have h1 : ∀ x ∈ A.dom i, θ x = 1 := fun x hx ↦ hθ1.self_of_nhdsSet x (subset_closure hx)
  refine ⟨φ, ⟨θ, hθ⟩, fun y hy ↦ ?_, hθs.trans inter_subset_right, h1⟩
  obtain ⟨x, hx, rfl⟩ := A.mem_image.1 hy
  exact (hφ x (A.dom_subset_chart_source i hx)).trans (h1 x hx)

/-- **The Hölder estimate for pseudodifferential operators between bundles.** Let `P` be a
classical pseudodifferential operator of order `m` between bundles over a compact manifold, with
finite bundle atlases `A` of `E` and `B` of `F`. For `0 < α < 1` and integers `a`, `b` with
`b + m ≤ a` there is `C` such that `‖P u‖_{C^{b,α}(F)} ≤ C ‖u‖_{C^{a,α}(E)}` for every smooth
section `u` of `E`. -/
theorem exists_norm_ofContMDiffSection_apply_le
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (A : FiniteBundleAtlas (CoordinateSpace n) M V E)
    (B : FiniteBundleAtlas (CoordinateSpace n) M W F) (hα0 : 0 < α) (hα1 : α < 1)
    (hm : (b : ℝ) + m ≤ a) :
    ∃ C, ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      ‖ofContMDiffSection B (k := b) (by simp) hα1.le (P u)‖ ≤
        C * ‖ofContMDiffSection A (k := a) (by simp) hα1.le u‖ := by
  let β : ContDiffBump (0 : CoordinateSpace n) := default
  -- Readings of `u` in the charts of `A`, and of `P u` in the charts of `B`.
  obtain ⟨ψ, ρ, hψ, hψ1, hρ, hρ1⟩ := FiniteBundleAtlas.exists_cutoffs A
  choose φ χ hφ hχ hχ1 using B.exists_cutoff_eq_one
  let bV := Module.finBasis ℂ V
  let cW := Module.finBasis ℂ W
  -- The Hölder–Zygmund estimate of `P` between these readings, of order `a + α`.
  obtain ⟨C₀, hC₀⟩ :=
    exists_sum_norm_toBesovSpaceCLM_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_sum hP
      (fun j ↦ IsManifold.chart_mem_maximalAtlas (B.center j)) φ B.triv χ hχ
      (fun l ↦ (cW.coord l).toContinuousLinearMap)
      (fun i ↦ IsManifold.chart_mem_maximalAtlas (A.center i)) ψ hψ1 A.triv ρ hρ
      (fun i y hy ↦ hρ1 i _ (A.symm_mem_dom (hψ i hy))) bV β (a + α) ∞
  -- The Hölder norms control the readings of `u` and are controlled by those of `P u`.
  choose Cs hCs0 hCs using fun i k ↦ exists_norm_toBesovSpaceCLM_cutoffPushforwardSchwartz_le
    (a := a) A hα0 hα1 i (ψ i) (hψ i) (ρ i) (hρ i) (hρ1 i) (bV.coord k).toContinuousLinearMap β
  choose Ct hCt0 hCt using fun j ↦ exists_norm_component_le_sum_norm_toBesovSpaceCLM
    (b := b) B hα0 hα1 j (φ j) (hφ j) (χ j) (hχ j) (hχ1 j) cW β
  have hCs' : 0 ≤ ∑ i, ∑ k, Cs i k := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦
    hCs0 i k
  have hCt' : 0 ≤ ∑ j, Ct j := Finset.sum_nonneg fun j _ ↦ hCt0 j
  have hle : ((b : ℝ) + α) ≤ (a + α) - m := by linarith
  refine ⟨(∑ j, Ct j) * (max C₀ 0 * ((∑ i, ∑ k, Cs i k))), fun u ↦ ?_⟩
  set w := ofContMDiffSection A (k := a) (by simp) hα1.le u
  have hS := (hC₀ u).trans (mul_le_mul_of_nonneg_right (le_max_left C₀ 0)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)) |>.trans
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦
        hCs i k u) (le_max_right C₀ 0))
  simp_rw [← Finset.sum_mul] at hS
  set r : Fin B.n → Fin (Module.finrank ℂ W) → 𝓢(CoordinateSpace n, ℂ) := fun j l ↦
    (B.chart j).cutoffPushforwardSchwartz (IsManifold.chart_mem_maximalAtlas _) (φ j)
      ((B.triv j).cutoffFrameCoeff (χ j) (hχ j) (cW.coord l).toContinuousLinearMap (P u))
  -- The Hölder–Zygmund norms decrease with the order.
  have hmono (g : 𝓢(CoordinateSpace n, ℂ)) :
      ‖SchwartzMap.toBesovSpaceCLM ℂ β (b + α) ∞ ∞ g‖ ≤
        ‖SchwartzMap.toBesovSpaceCLM ℂ β (a + α - m) ∞ ∞ g‖ := by
    rw [← SchwartzMap.inclusion_toBesovSpaceCLM hle le_rfl g]
    exact BesovSpace.norm_inclusion_le _ _ _
  refine norm_le_of_forall_norm_component_le _
    (mul_nonneg (mul_nonneg hCt' (mul_nonneg (le_max_right _ _) hCs')) (norm_nonneg _)) fun j ↦ ?_
  calc _ ≤ Ct j * ∑ l, ‖SchwartzMap.toBesovSpaceCLM ℂ β (b + α) ∞ ∞ (r j l)‖ := hCt j (P u)
    _ ≤ Ct j * ∑ j', ∑ l, ‖SchwartzMap.toBesovSpaceCLM ℂ β (a + α - m) ∞ ∞ (r j' l)‖ := by
        refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun l _ ↦ hmono _).trans ?_) (hCt0 j)
        exact Finset.single_le_sum
          (f := fun j' ↦ ∑ l, ‖SchwartzMap.toBesovSpaceCLM ℂ β (a + α - m) ∞ ∞ (r j' l)‖)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)
    _ ≤ Ct j * (max C₀ 0 * ((∑ i, ∑ k, Cs i k) * ‖w‖)) := mul_le_mul_of_nonneg_left hS (hCt0 j)
    _ ≤ (∑ j, Ct j) * (max C₀ 0 * ((∑ i, ∑ k, Cs i k) * ‖w‖)) :=
        mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun j _ ↦ hCt0 j) (Finset.mem_univ j))
          (mul_nonneg (le_max_right _ _) (mul_nonneg hCs' (norm_nonneg _)))
    _ = _ := by ring


/-! ### Pseudodifferential operators on the little Hölder spaces -/

variable [∀ x, IsScalarTower ℝ ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (F x)]

/-- **Pseudodifferential operators on the little Hölder spaces.** A classical pseudodifferential
operator `P` of order `m` between bundles over a compact manifold, as a bounded operator
`h^{a,α}(E) → h^{b,α}(F)` between the little Hölder spaces of finite bundle atlases, for
`0 < α < 1` and integers `a`, `b` with `b + m ≤ a`: the extension by continuity of `P` from the
smooth sections, which are dense in `h^{a,α}(E)`, given by the Hölder estimate
`TauCeti.exists_norm_ofContMDiffSection_apply_le`. -/
def littleHolderSectionPseudodifferentialCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (A : FiniteBundleAtlas (CoordinateSpace n) M V E)
    (B : FiniteBundleAtlas (CoordinateSpace n) M W F) (a b : ℕ) (hα0 : 0 < α) (hα1 : α < 1)
    (hm : (b : ℝ) + m ≤ a) :
    littleHolder A a α →L[ℝ] littleHolder B b α :=
  littleHolderExtension A B a b hα1.le hα1.le (P.restrictScalars ℝ)
    (exists_norm_ofContMDiffSection_apply_le hP A B hα0 hα1 hm)

/-- On smooth sections, the operator `h^{a,α}(E) → h^{b,α}(F)` of `P` is `P`. -/
theorem littleHolderSectionPseudodifferentialCLM_ofContMDiffSection
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (A : FiniteBundleAtlas (CoordinateSpace n) M V E)
    (B : FiniteBundleAtlas (CoordinateSpace n) M W F) (hα0 : 0 < α) (hα1 : α < 1)
    (hm : (b : ℝ) + m ≤ a) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    (littleHolderSectionPseudodifferentialCLM hP A B a b hα0 hα1 hm
        ⟨_, ofContMDiffSection_mem_littleHolder hα1.le u⟩ : HolderSection B b α) =
      ofContMDiffSection B (by simp) hα1.le (P u) :=
  littleHolderExtension_ofContMDiffSection A B hα1.le hα1.le _ u

/-- **Uniqueness.** A continuous operator `h^{a,α}(E) → h^{b,α}(F)` agreeing with `P` on smooth
sections is the operator of `P`. -/
theorem littleHolderSectionPseudodifferentialCLM_eq
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (A : FiniteBundleAtlas (CoordinateSpace n) M V E)
    (B : FiniteBundleAtlas (CoordinateSpace n) M W F) (hα0 : 0 < α) (hα1 : α < 1)
    (hm : (b : ℝ) + m ≤ a) (L : littleHolder A a α →L[ℝ] littleHolder B b α)
    (hL : ∀ u, (L ⟨_, ofContMDiffSection_mem_littleHolder hα1.le u⟩ : HolderSection B b α) =
      ofContMDiffSection B (by simp) hα1.le (P u)) :
    littleHolderSectionPseudodifferentialCLM hP A B a b hα0 hα1 hm = L :=
  littleHolderExtension_eq A B hα1.le hα1.le _ L hL

end TauCeti
