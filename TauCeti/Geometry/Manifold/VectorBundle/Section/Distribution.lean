/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.CompactSupport.Topology
public import TauCeti.Geometry.Manifold.VectorBundle.Density
public import TauCeti.Analysis.Distribution.TestFunction.DualEquiv
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.Section.ChartLocalization
import TauCeti.Geometry.Manifold.VectorBundle.Section.CompactSupport.Barrelled
import TauCeti.Geometry.Manifold.VectorBundle.Section.CompactSupport.Bounded
import TauCeti.Geometry.Manifold.VectorBundle.Section.CompactSupport.ChartTopology
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact

/-!
# Bundle test sections and distributions on manifolds

Let `V → M` be a smooth real vector bundle over a smooth manifold. Its **bundle tests**
`TauCeti.BundleTest I F V` are the compactly supported smooth sections of `V`, with the final
locally convex topology of their fixed-compact support stages
(`ContMDiffSection.compactlySupportedTopology`), computed in the preferred trivializations
`trivializationAt F V x`. Every covering family of smooth frames gives the same topology
(`TauCeti.BundleTest.instTopologicalSpace_eq_compactlySupportedTopology`), so this choice is
only a normalization. The topology is Hausdorff and makes the bundle tests a locally convex
real topological vector space. Over a Hausdorff Lindelöf manifold, for instance a σ-compact one,
modelled on a locally compact space (e.g. a finite-dimensional one) and with Banach model fibre,
the bundle tests form a barrelled space
(`ContMDiffSection.barrelledSpace_compactlySupportedTopology`), so the Banach–Steinhaus theorem
applies to continuous linear maps out of them. Over a Hausdorff σ-compact locally compact manifold
bounded sets of tests have a common compact support
(`TauCeti.BundleTest.exists_compacts_forall_tsupport_subset_of_isVonNBounded`), and compact sets
and compact continuous families of tests lie in, and are compact or continuous in, a single
fixed-compact stage (`TauCeti.BundleTest.exists_compacts_subset_range_and_isCompact_preimage`,
`TauCeti.BundleTest.exists_compacts_continuous_comp_eq_of_continuous`).

A continuous linear functional `T : BundleTest I F V →L_c[ℝ] ℝ` is a distribution paired with
`V`-valued tests; the space of these functionals carries the topology of uniform convergence on
compact sets of tests, as Mathlib's `Distribution` does. In particular the distributional sections
of a bundle `V` are the functionals on the tests with values in `V* ⊗ |Λ|`, the bundle of
`V`-dual densities, realized as the bundle of continuous linear maps from `V` to the density line
`TauCeti.DensityBundle I M`: this is `TauCeti.BundleDistribution I M F V`. The density factor is
what lets a section `u` of `V` act on such a test `s` without a choice of measure on `M`: the
pairing of `u` with `s` is the density `x ↦ s x (u x)`, to be integrated over `M`.

In a coordinate chart `c` whose source lies over the base set of a trivialization `t` of `V`, a
functional `T` with values in a normed space `W` is read as a native distribution on the chart
target, with values in `F →L[ℝ] W` (`Bundle.Trivialization.chartDistributionCLM`); for real
functionals this is the dual of the model fibre. A real test function `φ` on the chart target
and a vector `v : F` are paired as `T (φ • v)`, where `φ • v` is extended to a bundle test through
the chart and the frame (`Bundle.Trivialization.chartTestCLM`). This is the local representative
through which regularity of distributions on manifolds, for instance local Sobolev regularity, is
defined chart by chart from the Euclidean theory. Since bundle tests are finite sums of such
extended tests (`ContMDiffSection.span_iUnion_range_chartTestSection_eq_top`), a functional is
determined by its local representatives (`TauCeti.BundleTest.ext_chartDistributionCLM`).

The point mass `δ_x ℓ : s ↦ ℓ (s x)` at `x : M`, for a covector `ℓ` on the fibre `V x` or more
generally a continuous linear map `ℓ : V x →L[ℝ] W` (`TauCeti.BundleTest.delta`), vanishes only
when `ℓ` does. Its local representative is the Euclidean point mass at `c x`, with value `ℓ` read
in the frame (`Bundle.Trivialization.chartDistributionCLM_delta_of_mem`), and it is invisible in
charts whose source does not contain `x`
(`Bundle.Trivialization.chartDistributionCLM_delta_of_notMem`).

## Main definitions

* `TauCeti.BundleTest I F V`: the compactly supported smooth sections of `V`, with their test
  topology.
* `TauCeti.BundleTest.ofCompactlySupportedCLE`: compactly supported smooth sections with the
  test topology of any covering family of smooth frames, continuously identified with bundle tests.
* `TauCeti.BundleTest.ofCompactSpace`: on a compact manifold, all smooth sections, linearly
  identified with bundle tests.
* `TauCeti.BundleTest.ofCompactSpaceCLE`: on a compact manifold, the smooth sections with the
  `C^∞` topology of a covering family of smooth frames, continuously identified with the bundle
  tests.
* `TauCeti.BundleTest.instModuleOfNormedAlgebra`: the bundle tests of a bundle which is also a
  vector bundle over a normed field extension `𝕜` of `ℝ`, for instance a complex bundle, form a
  `𝕜`-vector space.
* `Bundle.Trivialization.chartTestCLM`: extension of native test functions on a chart target to
  bundle tests, as a continuous linear map.
* `Bundle.Trivialization.chartTestCLE`: for a chart defined on all of `M`, the same extension as an
  isomorphism of topological vector spaces, whose inverse reads a bundle test in the chart and the
  frame (`Bundle.Trivialization.chartTestCLE_symm_apply`).
* `Bundle.Trivialization.chartLocalizationCLM`: the chart localization of bundle tests, as a
  continuous linear map into the test functions supported in a compact subset of the chart target.
  Bundle tests supported near a compact set in the chart are the chart extensions of their chart
  localizations along a cutoff
  (`Bundle.Trivialization.exists_chartTestCLM_chartLocalizationCLM_eq`).
* `Bundle.Trivialization.chartDistributionCLM`: the local representative of a functional on bundle
  tests, a distribution on the chart target with values in `F →L[ℝ] W`.
* `TauCeti.BundleTest.ext_chartDistributionCLM`: functionals on bundle tests are determined by
  their local representatives.
* `TauCeti.BundleTest.delta`: the point mass at a point with a covector on the fibre.
* `TauCeti.DualDensityTest I M F V`: the bundle tests with values in `V →L[ℝ] |Λ|`.
* `TauCeti.BundleDistribution I M F V`: the distributional sections of `V`, the continuous linear
  functionals on the tests with values in `V →L[ℝ] |Λ|`; `TauCeti.BundleDistribution I M F V A` are
  the functionals with values in `A`, for instance in `ℂ`.

## References

* L. Schwartz, *Théorie des distributions*, Hermann, 1966, Chapter III (distributions as
  continuous linear functionals on test functions, and their localization).
* J. J. Duistermaat, J. A. C. Kolk, *Distributions: Theory and Applications*, Birkhäuser, 2010,
  §§16, 19 (distributions on manifolds and densities).
-/

-- The carrier, its instances, `ofCompactlySupported` and the test topology are exposed: the
-- characterizing lemmas below are proved by unfolding them to compactly supported sections, and
-- without exposure their bodies could not be unfolded in those proofs.
@[expose] public noncomputable section

open Bundle Set TopologicalSpace ContMDiffSection
open scoped ContDiff Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V]

/-! ### Bundle tests -/

variable (I F V) in
/-- The **bundle tests** of a smooth vector bundle `V`: its compactly supported smooth sections.
This type synonym of `ContMDiffSection.compactlySupported I F ∞ V` carries the test topology, the
final locally convex topology of the fixed-compact support stages. -/
def BundleTest : Type _ :=
  ContMDiffSection.compactlySupported I F ∞ V

namespace BundleTest

instance : AddCommGroup (BundleTest I F V) :=
  inferInstanceAs (AddCommGroup (ContMDiffSection.compactlySupported I F ∞ V))

instance : Module ℝ (BundleTest I F V) :=
  inferInstanceAs (Module ℝ (ContMDiffSection.compactlySupported I F ∞ V))

variable (I F V) in
/-- A compactly supported smooth section as a bundle test. -/
def ofCompactlySupported :
    ContMDiffSection.compactlySupported I F ∞ V ≃ₗ[ℝ] BundleTest I F V :=
  LinearEquiv.refl ℝ _

instance : CoeFun (BundleTest I F V) fun _ ↦ (x : M) → V x :=
  ⟨fun s ↦ ((ofCompactlySupported I F V).symm s).val⟩

variable [ContMDiffVectorBundle ∞ F V I] [IsManifold I ∞ M]

/-- The test topology, computed in the preferred trivializations `trivializationAt F V x` over
their base sets. Every covering family of smooth frames gives the same topology
(`TauCeti.BundleTest.instTopologicalSpace_eq_compactlySupportedTopology`). -/
instance instTopologicalSpace : TopologicalSpace (BundleTest I F V) :=
  compactlySupportedTopology (I := I) (n := ∞) (fun x : M ↦ trivializationAt F V x)
    (fun x ↦ ⟨_, (trivializationAt F V x).open_baseSet⟩) fun _ ↦ subset_rfl

end BundleTest

end TauCeti

end

public noncomputable section

open Bundle Set TopologicalSpace ContMDiffSection ContinuousLinearMap
open scoped ContDiff Manifold Distributions CompactConvergenceCLM

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V]

namespace BundleTest

@[simp]
theorem coe_ofCompactlySupported (s : ContMDiffSection.compactlySupported I F ∞ V) :
    ⇑(ofCompactlySupported I F V s) = s.val :=
  rfl

/-- A bundle test is a smooth section. -/
theorem contMDiff (s : BundleTest I F V) :
    ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ fun x ↦ TotalSpace.mk' F x (s x) :=
  ((ofCompactlySupported I F V).symm s).val.contMDiff

/-- A bundle test has compact support. -/
theorem isCompact_tsupport (s : BundleTest I F V) : IsCompact (closure {x | s x ≠ 0}) :=
  (tsupport_def ((ofCompactlySupported I F V).symm s).val).symm ▸
    mem_compactlySupported.1 ((ofCompactlySupported I F V).symm s).property

/-- Bundle tests are determined by their values. -/
@[ext]
theorem ext {s t : BundleTest I F V} (h : ∀ x, s x = t x) : s = t :=
  (ofCompactlySupported I F V).symm.injective <| Subtype.ext <| ContMDiffSection.ext h

@[simp]
theorem add_apply (s t : BundleTest I F V) (x : M) : (s + t) x = s x + t x :=
  rfl

@[simp]
theorem smul_apply (a : ℝ) (s : BundleTest I F V) (x : M) : (a • s) x = a • s x :=
  rfl

@[simp]
theorem zero_apply (x : M) : (0 : BundleTest I F V) x = 0 :=
  rfl

@[simp]
theorem neg_apply (s : BundleTest I F V) (x : M) : (-s) x = -s x :=
  rfl

@[simp]
theorem sub_apply (s t : BundleTest I F V) (x : M) : (s - t) x = s x - t x :=
  rfl

theorem sum_apply {ι : Type*} (u : Finset ι) (s : ι → BundleTest I F V) (x : M) :
    (∑ i ∈ u, s i) x = ∑ i ∈ u, s i x :=
  map_sum (AddMonoidHom.mk' (fun t : BundleTest I F V ↦ t x) fun a b ↦ add_apply a b x) s u

/-- The closed support of a sum of bundle tests lies in the union of their closed supports. -/
theorem tsupport_add_subset (s t : BundleTest I F V) :
    closure {x | (s + t) x ≠ 0} ⊆ closure {x | s x ≠ 0} ∪ closure {x | t x ≠ 0} := by
  rw [← closure_union]
  refine closure_mono fun x (hx : (s + t) x ≠ 0) ↦ ?_
  by_contra h
  simp only [mem_union, mem_ofPred_eq, not_or, not_not] at h
  exact hx (by rw [add_apply, h.1, h.2, add_zero])

/-- The closed support of a scalar multiple of a bundle test lies in its closed support. -/
theorem tsupport_smul_subset (a : ℝ) (s : BundleTest I F V) :
    closure {x | (a • s) x ≠ 0} ⊆ closure {x | s x ≠ 0} :=
  closure_mono fun x (hx : (a • s) x ≠ 0) (h : s x = 0) ↦ hx (by rw [smul_apply, h, smul_zero])

/-- A bundle test coming from the sections supported in a compact set `K` is supported in `K`. -/
theorem tsupport_ofSupportedIn_subset (K : Compacts M) (σ : supportedIn I F ∞ V K) :
    closure {x | ofCompactlySupported I F V (ofSupportedIn K σ) x ≠ 0} ⊆ K := by
  rw [coe_ofCompactlySupported, ofSupportedIn_apply, ← tsupport_def]
  exact mem_supportedIn.1 σ.property

/-- Near a point mapped off the support of a test `s`, the composite `s ∘ f` vanishes. -/
theorem eventually_apply_comp_eq_zero {X : Type*} [TopologicalSpace X] {f : X → M}
    (hf : Continuous f) (s : BundleTest I F V) {x : X} (hfx : f x ∉ closure {y | s y ≠ 0}) :
    ∀ᶠ z in nhds x, s (f z) = 0 :=
  Filter.eventually_of_mem
    (hf.continuousAt.preimage_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds hfx))
    fun _ hz ↦ Bundle.apply_eq_zero_of_notMem_closure hz

/-! ### Scalar extensions acting on bundle tests -/

section NormedAlgebra

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedSpace 𝕜 F]
  [IsScalarTower ℝ 𝕜 F] [∀ x, Module 𝕜 (V x)] [VectorBundle 𝕜 F V]

/-- Low-priority `SMul 𝕜` instance on the bundle tests of a `𝕜`-linear bundle, for a normed field
extension `𝕜` of `ℝ`: the pointwise action, as for smooth sections
(`ContMDiffSection.instSMulOfNormedAlgebra`). -/
instance (priority := low) instSMulOfNormedAlgebra : SMul 𝕜 (BundleTest I F V) :=
  ⟨fun c s ↦ ofCompactlySupported I F V ⟨c • ((ofCompactlySupported I F V).symm s).val, by
    rw [ContMDiffSection.mem_compactlySupported, ContMDiffSection.tsupport_def]
    refine s.isCompact_tsupport.of_isClosed_subset isClosed_closure
      (closure_mono fun x hx h ↦ hx ?_)
    rw [ContMDiffSection.coe_smul_of_normedAlgebra, Pi.smul_apply, h, smul_zero]⟩⟩

@[simp]
theorem smul_apply_of_normedAlgebra (c : 𝕜) (s : BundleTest I F V) (x : M) :
    (c • s) x = c • s x :=
  (rfl)

/-- The closed support of the multiple `c s` of a bundle test lies in that of `s`. -/
theorem tsupport_smul_subset_of_normedAlgebra (c : 𝕜) (s : BundleTest I F V) :
    closure {x | (c • s) x ≠ 0} ⊆ closure {x | s x ≠ 0} :=
  closure_mono fun x hx h ↦ hx (by rw [smul_apply_of_normedAlgebra, h, smul_zero])

/-- Low-priority `Module 𝕜` instance on the bundle tests of a bundle carrying compatible `ℝ`- and
`𝕜`-vector-bundle structures, in particular for `𝕜 = ℂ`. -/
instance (priority := low) instModuleOfNormedAlgebra : Module 𝕜 (BundleTest I F V) where
  one_smul s := ext fun x ↦ by simp
  mul_smul a b s := ext fun x ↦ by simp [mul_smul]
  smul_zero a := ext fun x ↦ by simp
  smul_add a s t := ext fun x ↦ by simp
  add_smul a b s := ext fun x ↦ by simp [add_smul]
  zero_smul s := ext fun x ↦ by simp

instance [∀ x, IsScalarTower ℝ 𝕜 (V x)] : IsScalarTower ℝ 𝕜 (BundleTest I F V) where
  smul_assoc r c s := ext fun x ↦ by simp

end NormedAlgebra

section CompactSpace

variable [CompactSpace M]

variable (I F V) in
/-- On a compact manifold every smooth section is a bundle test: the smooth sections and the bundle
tests are linearly equivalent. -/
def ofCompactSpace : Cₛ^∞⟮I; F, V⟯ ≃ₗ[ℝ] BundleTest I F V :=
  (LinearEquiv.ofTop _ compactlySupported_eq_top).symm.trans (ofCompactlySupported I F V)

/-- The test of a smooth section on a compact manifold has the values of the section. `simp` proves
this through `TauCeti.BundleTest.coe_ofCompactlySupported_symm_ofCompactSpace`. -/
theorem ofCompactSpace_apply (s : Cₛ^∞⟮I; F, V⟯) (x : M) : ofCompactSpace I F V s x = s x := by
  simp [ofCompactSpace]

/-- The smooth section of a bundle test on a compact manifold has the values of the test. -/
@[simp]
theorem ofCompactSpace_symm_apply (φ : BundleTest I F V) (x : M) :
    (ofCompactSpace I F V).symm φ x = φ x := by
  simp [ofCompactSpace]

/-- The section underlying the test of a smooth section on a compact manifold is that section. -/
@[simp]
theorem coe_ofCompactlySupported_symm_ofCompactSpace (s : Cₛ^∞⟮I; F, V⟯) :
    ((ofCompactlySupported I F V).symm (ofCompactSpace I F V s) : Cₛ^∞⟮I; F, V⟯) = s := by
  simp [ofCompactSpace]

end CompactSpace

variable [ContMDiffVectorBundle ∞ F V I] [IsManifold I ∞ M]

/-- The topology on bundle tests is the test topology of any covering family of smooth frames
`e i` over open sets `U i` contained in their base sets: it does not depend on the frames. -/
theorem instTopologicalSpace_eq_compactlySupportedTopology [LocallyCompactSpace E] {ι : Type*}
    (e : ι → Trivialization F (π F V)) [∀ i, MemTrivializationAtlas (e i)]
    (U : ι → Opens M) (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet)
    (hcover : ∀ x : M, ∃ i, x ∈ U i) :
    instTopologicalSpace = compactlySupportedTopology (I := I) (n := ∞) e U hU :=
  compactlySupportedTopology_eq_of_covers _ _ _ (fun x ↦ ⟨x, mem_baseSet_trivializationAt F V x⟩)
    e U hU hcover

section CompactlySupportedCLE

variable [LocallyCompactSpace E] {ι : Type*} (e : ι → Trivialization F (π F V))
  [∀ i, MemTrivializationAtlas (e i)] (U : ι → Opens M) (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet)
  (hcover : ∀ x : M, ∃ i, x ∈ U i)

/-- The existing algebraic wrapper from compactly supported sections to native bundle tests is a
continuous linear equivalence for any covering smooth atlas's final locally convex topology. -/
def ofCompactlySupportedCLE :
    let _ := compactlySupportedTopology (I := I) (n := ∞) e U hU
    compactlySupported I F ∞ V ≃L[ℝ] BundleTest I F V := by
  let _ := compactlySupportedTopology (I := I) (n := ∞) e U hU
  have ht := instTopologicalSpace_eq_compactlySupportedTopology (I := I) e U hU hcover
  refine ContinuousLinearEquiv.mk (ofCompactlySupported I F V) ?_ ?_
  -- The native wrapper is the identity linear equivalence on the existing type synonym.
  -- Once the public topology comparison is rewritten, both continuity goals are continuity of id.
  · rw [ht]
    exact @continuous_id (compactlySupported I F ∞ V)
      (compactlySupportedTopology (I := I) (n := ∞) e U hU)
  · rw [ht]
    exact @continuous_id (compactlySupported I F ∞ V)
      (compactlySupportedTopology (I := I) (n := ∞) e U hU)

/-- The continuous native wrapper retains exactly the original algebraic wrapper. -/
@[simp]
theorem ofCompactlySupportedCLE_toLinearEquiv :
    let _ := compactlySupportedTopology (I := I) (n := ∞) e U hU
    (ofCompactlySupportedCLE e U hU hcover).toLinearEquiv = ofCompactlySupported I F V := by
  unfold ofCompactlySupportedCLE
  rfl

/-- Passing through the continuous native wrapper preserves every fibre value. -/
@[simp]
theorem ofCompactlySupportedCLE_apply (s : compactlySupported I F ∞ V) (x : M) :
    let _ := compactlySupportedTopology (I := I) (n := ∞) e U hU
    ofCompactlySupportedCLE e U hU hcover s x = s.val x := by
  simpa only [ofCompactlySupportedCLE, ContinuousLinearEquiv.coe_mk] using
    congrFun (coe_ofCompactlySupported s) x

/-- The inverse continuous native wrapper also preserves every fibre value. -/
@[simp]
theorem ofCompactlySupportedCLE_symm_apply (s : BundleTest I F V) (x : M) :
    let _ := compactlySupportedTopology (I := I) (n := ∞) e U hU
    ((ofCompactlySupportedCLE e U hU hcover).symm s).val x = s x := by
  let _ := compactlySupportedTopology (I := I) (n := ∞) e U hU
  -- Native test evaluation is evaluation after the inverse original algebraic wrapper.
  rw [← ContinuousLinearEquiv.coe_symm_toLinearEquiv, ofCompactlySupportedCLE_toLinearEquiv]

section CompactSpace

variable [CompactSpace M]

/-- **Smooth sections of a compact manifold are bundle tests.** On a compact manifold, the smooth
sections with the `C^∞` topology `ContMDiffSection.frameTopology` of any covering family of smooth
frames are continuously linearly equivalent to the bundle tests, through
`TauCeti.BundleTest.ofCompactSpace`. This follows from
`ContMDiffSection.compactlySupportedTopology_eq_induced`, by which on a compact base the test
topology is the one induced from the `C^∞` topology of all sections. -/
def ofCompactSpaceCLE :
    let _ := frameTopology (I := I) (n := ∞) e U hU
    Cₛ^∞⟮I; F, V⟯ ≃L[ℝ] BundleTest I F V := by
  let _ := frameTopology (I := I) (n := ∞) e U hU
  let _ := compactlySupportedTopology (I := I) (n := ∞) e U hU
  have hind := compactlySupportedTopology_eq_induced (I := I) (n := ∞) e U hU
  refine ContinuousLinearEquiv.mk (ofCompactSpace I F V) ?_ ?_
  · -- `ofCompactSpace` is the inclusion into compactly supported sections, which carry the
    -- topology induced from all sections, followed by `ofCompactlySupportedCLE`.
    refine ((ofCompactlySupportedCLE e U hU hcover).continuous.comp (f := fun s ↦
      (⟨s, compactlySupported_eq_top (I := I) (F := F) (n := ∞) (V := V) ▸ Submodule.mem_top⟩ :
        compactlySupported I F ∞ V)) ?_).congr fun s ↦ ext fun x ↦ by simp
    rw [hind]
    exact continuous_induced_rng.2 continuous_id
  · -- The inverse is `ofCompactlySupportedCLE⁻¹` followed by forgetting the compact support.
    refine (continuous_val_compactlySupportedTopology (I := I) (n := ∞) e U hU).comp
      (ofCompactlySupportedCLE e U hU hcover).symm.continuous |>.congr fun φ ↦ ?_
    exact ContMDiffSection.ext fun x ↦ by simp

/-- As a map, `TauCeti.BundleTest.ofCompactSpaceCLE` is `TauCeti.BundleTest.ofCompactSpace`. -/
@[simp]
theorem coe_ofCompactSpaceCLE :
    let _ := frameTopology (I := I) (n := ∞) e U hU
    ⇑(ofCompactSpaceCLE e U hU hcover) = ofCompactSpace I F V :=
  (rfl)

/-- As a map, the inverse of `TauCeti.BundleTest.ofCompactSpaceCLE` is the inverse of
`TauCeti.BundleTest.ofCompactSpace`. -/
@[simp]
theorem coe_ofCompactSpaceCLE_symm :
    let _ := frameTopology (I := I) (n := ∞) e U hU
    ⇑(ofCompactSpaceCLE e U hU hcover).symm = (ofCompactSpace I F V).symm :=
  (rfl)

end CompactSpace

end CompactlySupportedCLE

instance : T2Space (BundleTest I F V) :=
  t2Space_compactlySupportedTopology (I := I) (n := ∞) _ _ _
    fun x ↦ ⟨x, mem_baseSet_trivializationAt F V x⟩

instance : IsTopologicalAddGroup (BundleTest I F V) :=
  isTopologicalAddGroup_compactlySupportedTopology (I := I) (n := ∞) _ _ _

instance : ContinuousSMul ℝ (BundleTest I F V) :=
  continuousSMul_compactlySupportedTopology (I := I) (n := ∞) _ _ _

instance : LocallyConvexSpace ℝ (BundleTest I F V) :=
  locallyConvexSpace_compactlySupportedTopology (I := I) (n := ∞) _ _ _

/-- Evaluation of bundle tests at a point is continuous. -/
theorem continuous_eval_const (x : M) : Continuous fun s : BundleTest I F V ↦ s x := by
  let := frameTopology (I := I) (n := ∞) (fun x : M ↦ trivializationAt F V x)
    (fun x ↦ ⟨_, (trivializationAt F V x).open_baseSet⟩) fun _ ↦ subset_rfl
  exact (ContMDiffSection.continuous_eval_const _ _ _
    (fun x ↦ ⟨x, mem_baseSet_trivializationAt F V x⟩) x).comp
    (continuous_val_compactlySupportedTopology (I := I) (n := ∞) _ _ _)

/-- Every fixed-compact support stage includes continuously into the bundle tests. -/
theorem continuous_ofSupportedIn (K : Compacts M) :
    letI := frameTopology (I := I) (n := ∞) (fun x : M ↦ trivializationAt F V x)
      (fun x ↦ ⟨_, (trivializationAt F V x).open_baseSet⟩) fun _ ↦ subset_rfl
    Continuous (ofCompactlySupported I F V ∘ ofSupportedIn (I := I) (F := F) (V := V) K) :=
  ContMDiffSection.continuous_ofSupportedIn _ _ _ K

/-- **Bundle tests form a barrelled space**, over a Hausdorff Lindelöf manifold modelled on a
locally compact space (for instance a σ-compact manifold of finite dimension) and for a Banach
model fibre (`ContMDiffSection.barrelledSpace_compactlySupportedTopology`). So the Banach–Steinhaus
theorem (`PolynormableSpace.banach_steinhaus`) applies to maps out of the bundle tests, and
separately continuous bilinear maps on bundle tests are hypocontinuous
(`LinearMap.continuous_of_barrelledSpace`). -/
instance [LocallyCompactSpace E] [CompleteSpace F] [T2Space M] [LindelofSpace M] :
    BarrelledSpace ℝ (BundleTest I F V) :=
  barrelledSpace_compactlySupportedTopology (I := I) (n := ∞) _ _ _
    fun x ↦ ⟨x, mem_baseSet_trivializationAt F V x⟩

variable {G : Type*} [AddCommGroup G] [Module ℝ G] [TopologicalSpace G]
  [IsTopologicalAddGroup G] [ContinuousSMul ℝ G] [LocallyConvexSpace ℝ G]

/-- The universal property of the test topology: a linear map from bundle tests to a locally
convex real topological vector space is continuous exactly when it is continuous on every
fixed-compact support stage. -/
theorem continuous_iff_continuous_comp (g : BundleTest I F V →ₗ[ℝ] G) :
    letI := frameTopology (I := I) (n := ∞) (fun x : M ↦ trivializationAt F V x)
      (fun x ↦ ⟨_, (trivializationAt F V x).open_baseSet⟩) fun _ ↦ subset_rfl
    Continuous g ↔ ∀ K : Compacts M,
      Continuous (g ∘ ofCompactlySupported I F V ∘ ofSupportedIn (I := I) (F := F) (V := V) K) :=
  continuous_compactlySupportedTopology_iff _ _ _
    (g ∘ₗ (ofCompactlySupported I F V).toLinearMap)

section SingleStage

variable [T2Space M] [SigmaCompactSpace M] [WeaklyLocallyCompactSpace M]

/-! The three corollaries below are the `ContMDiffSection` results read through definitional
unfolding: `BundleTest I F V` is a `def` synonym of `compactlySupported I F ∞ V` whose topology is
by definition `compactlySupportedTopology` for the frames `trivializationAt F V x`, and
`ofCompactlySupported I F V` is `LinearEquiv.refl`. So boundedness, compactness and continuity for
the bundle-test topology are those for `compactlySupportedTopology`, and composing with
`ofCompactlySupported I F V` changes nothing. -/

/-- **Bounded sets of bundle tests have a common compact support.** Over a Hausdorff σ-compact
locally compact manifold, every von Neumann bounded set of bundle tests is supported in a single
compact set. -/
theorem exists_compacts_forall_tsupport_subset_of_isVonNBounded {B : Set (BundleTest I F V)}
    (hB : Bornology.IsVonNBounded ℝ B) :
    ∃ K : Compacts M, ∀ s ∈ B, closure {x | s x ≠ 0} ⊆ K := by
  -- `hB` is boundedness for `compactlySupportedTopology` by unfolding `instTopologicalSpace`, and
  -- `s x` unfolds to `s.val x` (`ofCompactlySupported` is the identity), so `tsupport_def`
  -- identifies `closure {x | s x ≠ 0}` with the section's `tsupport`.
  obtain ⟨K, hK⟩ := ContMDiffSection.exists_compacts_forall_tsupport_subset_of_isVonNBounded
    _ _ _ (fun x ↦ ⟨x, mem_baseSet_trivializationAt F V x⟩) hB
  exact ⟨K, fun s hs ↦ (tsupport_def _).symm.trans_subset (hK _ hs)⟩

/-- **Compact sets of bundle tests lie in a single support stage.** Over a Hausdorff σ-compact
locally compact manifold, a compact set of bundle tests is contained in the image of one
fixed-compact stage, and it is compact for the compact derivative topology of that stage. -/
theorem exists_compacts_subset_range_and_isCompact_preimage {B : Set (BundleTest I F V)}
    (hB : IsCompact B) :
    letI := frameTopology (I := I) (n := ∞) (fun x : M ↦ trivializationAt F V x)
      (fun x ↦ ⟨_, (trivializationAt F V x).open_baseSet⟩) fun _ ↦ subset_rfl
    ∃ K : Compacts M,
      B ⊆ range (ofCompactlySupported I F V ∘ ofSupportedIn (I := I) (F := F) (V := V) K) ∧
      IsCompact (ofCompactlySupported I F V ∘ ofSupportedIn (I := I) (F := F) (V := V) K ⁻¹' B) :=
  -- By definitional unfolding: `hB` is compactness for `compactlySupportedTopology`, and
  -- `ofCompactlySupported I F V ∘ ofSupportedIn K` is `ofSupportedIn K`.
  ContMDiffSection.exists_compacts_subset_range_ofSupportedIn_and_isCompact_preimage
    _ _ _ (fun x ↦ ⟨x, mem_baseSet_trivializationAt F V x⟩) hB

/-- **Compact families of bundle tests factor through a single support stage.** Over a Hausdorff
σ-compact locally compact manifold, a continuous family of bundle tests parametrized by a compact
space, such as a path or a homotopy, is the composite of a continuous family in one fixed-compact
stage, with its compact derivative topology, and the inclusion of that stage. -/
theorem exists_compacts_continuous_comp_eq_of_continuous {P : Type*} [TopologicalSpace P]
    [CompactSpace P] {f : P → BundleTest I F V} (hf : Continuous f) :
    letI := frameTopology (I := I) (n := ∞) (fun x : M ↦ trivializationAt F V x)
      (fun x ↦ ⟨_, (trivializationAt F V x).open_baseSet⟩) fun _ ↦ subset_rfl
    ∃ (K : Compacts M) (g : P → supportedIn I F ∞ V K), Continuous g ∧
      ofCompactlySupported I F V ∘ ofSupportedIn (I := I) (F := F) (V := V) K ∘ g = f :=
  -- By definitional unfolding: `hf` is continuity into `compactlySupportedTopology`, and
  -- `ofCompactlySupported I F V ∘ ofSupportedIn K ∘ g` is `ofSupportedIn K ∘ g`.
  ContMDiffSection.exists_compacts_continuous_ofSupportedIn_comp_eq_of_continuous
    _ _ _ (fun x ↦ ⟨x, mem_baseSet_trivializationAt F V x⟩) hf

end SingleStage

/-! ### Point masses -/

variable {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]

/-- The **point mass** `δ_x ℓ` at `x : M` with a continuous linear map `ℓ : V x →L[ℝ] W` on the
fibre `V x`, for instance a covector: the functional `s ↦ ℓ (s x)` on bundle tests. -/
def delta (x : M) (ℓ : V x →L[ℝ] W) : BundleTest I F V →L_c[ℝ] W where
  toFun s := ℓ (s x)
  map_add' s t := by simp
  map_smul' a s := by simp
  cont := ℓ.continuous.comp (continuous_eval_const x)

@[simp]
theorem delta_apply (x : M) (ℓ : V x →L[ℝ] W) (s : BundleTest I F V) :
    delta x ℓ s = ℓ (s x) :=
  (rfl)

@[simp]
theorem delta_zero [IsTopologicalAddGroup W] (x : M) :
    delta (I := I) (F := F) (V := V) x (0 : V x →L[ℝ] W) = 0 := by
  ext s
  simp

theorem delta_add [IsTopologicalAddGroup W] (x : M) (ℓ ℓ' : V x →L[ℝ] W) :
    delta (I := I) (F := F) x (ℓ + ℓ') = delta x ℓ + delta x ℓ' := by
  ext s
  simp

theorem delta_smul [ContinuousConstSMul ℝ W] (x : M) (a : ℝ) (ℓ : V x →L[ℝ] W) :
    delta (I := I) (F := F) x (a • ℓ) = a • delta x ℓ := by
  ext s
  simp

/-- Every vector of a fibre is the value of a bundle test. -/
theorem exists_apply_eq [FiniteDimensional ℝ E] [T2Space M] (x : M) (v : V x) :
    ∃ s : BundleTest I F V, s x = v := by
  obtain ⟨s, hsx, hs, -⟩ := ContMDiffSection.exists_apply_eq_isCompact_tsupport_subset
    (I := I) (F := F) (n := ∞) x v Filter.univ_mem
  exact ⟨ofCompactlySupported I F V ⟨s, ContMDiffSection.mem_compactlySupported.2 hs⟩, hsx⟩

/-- A point mass vanishes exactly when its map on the fibre does. -/
theorem delta_eq_zero_iff [FiniteDimensional ℝ E] [T2Space M] [IsTopologicalAddGroup W] {x : M}
    {ℓ : V x →L[ℝ] W} :
    delta (I := I) (F := F) x ℓ = 0 ↔ ℓ = 0 := by
  refine ⟨fun h ↦ ContinuousLinearMap.ext fun v ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨s, rfl⟩ := exists_apply_eq (I := I) (F := F) x v
    simpa using congr($h s)
  · ext s
    simp [h]

end BundleTest

end TauCeti

/-! ### Local representatives in charts -/

namespace Bundle.Trivialization

open TauCeti

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [LocallyCompactSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] [IsManifold I ∞ M]
  (t : Trivialization F (π F V)) [MemTrivializationAtlas t]
  (c : OpenPartialHomeomorph M E)
  (hc : ContMDiffOn I 𝓘(ℝ, E) ∞ c c.source) (hct : c.source ⊆ t.baseSet)
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Extending native test functions on the target of a smooth chart `c` to bundle tests through a
bundle frame `t`, by zero outside the chart source (`Bundle.Trivialization.chartTestSection`), as
a continuous linear map for the test topologies. -/
def chartTestCLM : 𝓓(⟨c.target, c.open_target⟩, F) →L[ℝ] BundleTest I F V where
  toLinearMap := (BundleTest.ofCompactlySupported I F V).toLinearMap ∘ₗ
    t.chartTestSection (n := ⊤) c hc hct
  cont := continuous_chartTestSection (n := ⊤) t c hc hct _ _ _

@[simp]
theorem coe_chartTestCLM (φ : 𝓓(⟨c.target, c.open_target⟩, F)) :
    ⇑(t.chartTestCLM c hc hct φ) = (t.chartTestSection (n := ⊤) c hc hct φ).val :=
  (rfl)

/-- The compactly supported section underlying an extended test is the extended section. -/
theorem val_symm_chartTestCLM (φ : 𝓓(⟨c.target, c.open_target⟩, F)) :
    ((BundleTest.ofCompactlySupported I F V).symm (t.chartTestCLM c hc hct φ)).val =
      (t.chartTestSection (n := ⊤) c hc hct φ).val :=
  ContMDiffSection.ext fun x ↦ congrFun (t.coe_chartTestCLM c hc hct φ) x

/-- On the chart source, the extended test is the inverse frame applied to the value of the test
function in coordinates. -/
theorem chartTestCLM_apply_of_mem (φ : 𝓓(⟨c.target, c.open_target⟩, F)) {x : M}
    (hx : x ∈ c.source) : t.chartTestCLM c hc hct φ x = t.symmL ℝ x (φ (c x)) :=
  t.chartTestSection_apply_of_mem (n := ⊤) c hc hct φ hx

/-- The extended test vanishes outside the chart source. -/
theorem chartTestCLM_apply_of_notMem (φ : 𝓓(⟨c.target, c.open_target⟩, F)) {x : M}
    (hx : x ∉ c.source) : t.chartTestCLM c hc hct φ x = 0 :=
  t.chartTestSection_apply_of_notMem (n := ⊤) c hc hct φ hx

/-- Native test functions on the chart target are determined by their extended bundle tests. -/
theorem chartTestCLM_injective : Function.Injective (t.chartTestCLM c hc hct) :=
  (BundleTest.ofCompactlySupported I F V).injective.comp
    (t.chartTestSection_injective (n := ⊤) c hc hct)

variable [FiniteDimensional ℝ F]

/-- The **local representative** of a functional `T` on bundle tests in a smooth chart `c` and a
bundle frame `t` over its source: the distribution on the chart target, with values in the maps
`F →L[ℝ] W` on the model fibre, that pairs a real test function `φ` with `v : F` as `T (φ • v)`,
the test function `φ • v` being extended to a bundle test through the chart and the frame. -/
def chartDistributionCLM :
    (BundleTest I F V →L_c[ℝ] W) →L[ℝ] 𝓓'(⟨c.target, c.open_target⟩, F →L[ℝ] W) :=
  (TestFunction.dualEquivDistribution : _ ≃L[ℝ] 𝓓'(⟨c.target, c.open_target⟩, F →L[ℝ] W)) ∘L
    (t.chartTestCLM c hc hct).precompCompactConvergenceCLM W

@[simp]
theorem chartDistributionCLM_apply_apply (T : BundleTest I F V →L_c[ℝ] W)
    (φ : 𝓓(⟨c.target, c.open_target⟩, ℝ)) (v : F) :
    t.chartDistributionCLM c hc hct T φ v =
      T (t.chartTestCLM c hc hct (TestFunction.postcompCLM (toSpanSingleton ℝ v) φ)) := by
  simp only [chartDistributionCLM, coe_comp, ContinuousLinearEquiv.coe_coe, Function.comp_apply,
    TestFunction.dualEquivDistribution_apply_apply]
  -- Precomposition is evaluated through the `→L_c` type synonym.
  rfl

/-- In a chart whose source contains `x`, the local representative of the point mass `δ_x ℓ` is
the point mass at `c x` with value the map `ℓ` read in the frame. -/
theorem chartDistributionCLM_delta_of_mem {x : M} (hx : x ∈ c.source) (ℓ : V x →L[ℝ] W) :
    t.chartDistributionCLM c hc hct (BundleTest.delta x ℓ) =
      Distribution.mapCLM (toSpanSingleton ℝ (ℓ ∘L t.symmL ℝ x)) (Distribution.delta (c x)) := by
  ext φ v
  simp [t.chartTestCLM_apply_of_mem c hc hct _ hx]

/-- In a chart whose source does not contain `x`, the local representative of a point mass at `x`
vanishes. -/
theorem chartDistributionCLM_delta_of_notMem {x : M} (hx : x ∉ c.source) (ℓ : V x →L[ℝ] W) :
    t.chartDistributionCLM c hc hct (BundleTest.delta x ℓ) = 0 := by
  ext φ v
  simp [t.chartTestCLM_apply_of_notMem c hc hct _ hx]

end Bundle.Trivialization

namespace TauCeti.BundleTest

/-- The chart extension of `φ • (a v)` through a `𝕜`-linear frame is `a` times that of `φ • v`. -/
theorem chartTestCLM_toSpanSingleton_smul {E H M F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [LocallyCompactSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
    {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module 𝕜 (V x)]
    [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
    [VectorBundle ℝ F V] [VectorBundle 𝕜 F V] [ContMDiffVectorBundle ∞ F V I]
    {t : Trivialization F (π F V)} [MemTrivializationAtlas t] {c : OpenPartialHomeomorph M E}
    (hc : ContMDiffOn I 𝓘(ℝ, E) ∞ c c.source) (hct : c.source ⊆ t.baseSet)
    (φ : 𝓓(⟨c.target, c.open_target⟩, ℝ)) (a : 𝕜) (v : F) :
    t.chartTestCLM c hc hct
        (TestFunction.postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ (a • v)) φ) =
      a • t.chartTestCLM c hc hct
        (TestFunction.postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ v) φ) := by
  refine BundleTest.ext fun x ↦ ?_
  rw [smul_apply_of_normedAlgebra]
  by_cases hx : x ∈ c.source
  · simp only [Trivialization.chartTestCLM_apply_of_mem _ _ _ _ _ hx,
      TestFunction.postcompCLM_apply, Function.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply]
    rw [smul_comm (φ (c x)) a v, t.symmL_apply_smul (hct hx)]
  · simp [Trivialization.chartTestCLM_apply_of_notMem _ _ _ _ _ hx]

end TauCeti.BundleTest

/-! ### Chart localizations of bundle tests -/

namespace Bundle.Trivialization

open TauCeti

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [LocallyCompactSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] [IsManifold I ∞ M]
  (t : Trivialization F (π F V)) [MemTrivializationAtlas t]
  (c : OpenPartialHomeomorph M E)
  (hc : ContMDiffOn 𝓘(ℝ, E) I ∞ c.symm c.target) (hct : c.source ⊆ t.baseSet)
  (ψ : C^∞⟮I, M; ℝ⟯) (L : Compacts E) (hL : (L : Set E) ⊆ c.target)
  (hψ : MapsTo c (tsupport ψ) L)

/-- The **chart localization** `Φ ↦ (ψ Φ) ∘ c⁻¹` of bundle tests, read in the frame `t`
(`Bundle.Trivialization.chartLocalization`), as a continuous linear map into the test functions
supported in the compact set `L`. -/
def chartLocalizationCLM : BundleTest I F V →L[ℝ] 𝓓_{L}(E, F) where
  toLinearMap := t.chartLocalization (n := ⊤) c hc hct ψ L hL hψ ∘ₗ
    (compactlySupported I F ∞ V).subtype ∘ₗ (BundleTest.ofCompactlySupported I F V).symm.toLinearMap
  cont := by
    let := frameTopology (I := I) (n := ∞) (fun x : M ↦ trivializationAt F V x)
      (fun x ↦ ⟨_, (trivializationAt F V x).open_baseSet⟩) fun _ ↦ subset_rfl
    exact (t.continuous_chartLocalization c hc hct ψ L hL hψ _ _ _
        fun x ↦ ⟨x, mem_baseSet_trivializationAt F V x⟩).comp
      (continuous_val_compactlySupportedTopology (I := I) (n := ∞) _ _ _)

/-- The chart localization of a bundle test `Φ` is the chart localization of its underlying
section. -/
theorem chartLocalizationCLM_apply (Φ : BundleTest I F V) :
    t.chartLocalizationCLM c hc hct ψ L hL hψ Φ =
      t.chartLocalization c hc hct ψ L hL hψ ((BundleTest.ofCompactlySupported I F V).symm Φ).val :=
  (rfl)

end Bundle.Trivialization

namespace Bundle.Trivialization

open TauCeti

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] [IsManifold I ∞ M]
  (t : Trivialization F (π F V)) [MemTrivializationAtlas t] {c : OpenPartialHomeomorph M E}

/-- **Bundle tests supported in a chart are chart extensions.** Let `K` be a compact subset of the
part `c.source ∩ c ⁻¹' B` of the source of a smooth chart `c` with smooth inverse read in an open
set `B`. There are an open neighbourhood `N` of `K`, a compact subset `L` of `c.target ∩ B` and a
continuous linear map `Ψ` from bundle tests to test functions supported in `L` such that every
bundle test `s` supported in `N` is the extension through the chart and the frame `t` of `Ψ s`.
The map `Ψ` is the chart localization (`Bundle.Trivialization.chartLocalizationCLM`) along a cutoff
equal to `1` on `N`. -/
theorem exists_chartTestCLM_chartLocalizationCLM_eq (hc : ContMDiffOn I 𝓘(ℝ, E) ∞ c c.source)
    (hcs : ContMDiffOn 𝓘(ℝ, E) I ∞ c.symm c.target) (hct : c.source ⊆ t.baseSet) {B : Set E}
    (hB : IsOpen B) {K : Set M} (hK : IsCompact K) (hKB : K ⊆ c.source ∩ c ⁻¹' B) :
    ∃ N : Set M, IsOpen N ∧ K ⊆ N ∧ ∃ (L : Compacts E) (hL : (L : Set E) ⊆ c.target),
      (L : Set E) ⊆ B ∧ ∃ Ψ : BundleTest I F V →L[ℝ] 𝓓_{L}(E, F),
        ∀ s : BundleTest I F V, closure {x | s x ≠ 0} ⊆ N →
          t.chartTestCLM c hc hct (TestFunction.ofSupportedIn hL (Ψ s)) = s := by
  -- A cutoff `ψ` equal to `1` on an open neighbourhood `N` of `K`, with compact support over `B`.
  obtain ⟨ψ, hψ, hψ1, hψK, hψU, -⟩ :=
    hK.exists_contMDiff_one_nhds_tsupport_subset I (c.isOpen_inter_preimage hB) hKB
  obtain ⟨N, hNo, hKN, hN1⟩ := mem_nhdsSet_iff_exists.1 hψ1
  set ψ' : C^∞⟮I, M; ℝ⟯ := ⟨ψ, hψ⟩ with hψ'
  have hψc : tsupport ψ' ⊆ c.source := hψU.trans inter_subset_left
  let L : Compacts E := ⟨c '' tsupport ψ', hψK.isCompact.image_of_continuousOn
    (c.continuousOn.mono hψc)⟩
  have hL : (L : Set E) ⊆ c.target := image_subset_iff.2 fun _ hz ↦ c.map_source (hψc hz)
  refine ⟨N, hNo, hKN, L, hL, image_subset_iff.2 fun _ hz ↦ (hψU hz).2,
    t.chartLocalizationCLM c hcs hct ψ' L hL (mapsTo_image _ _), fun s hs ↦ ?_⟩
  -- `s` is the chart extension of its chart localization along `ψ`, which is `1` near `supp s`.
  refine BundleTest.ext fun z ↦ ?_
  rw [coe_chartTestCLM, chartLocalizationCLM_apply,
    chartTestSection_chartLocalization _ _ _ _ _ _ _ _ hc hψc, ContMDiffSection.smul_apply]
  by_cases hz : z ∈ closure {x | s x ≠ 0}
  · rw [hψ', ContMDiffMap.coeFn_mk, hN1 (hs hz), one_smul]
  · rw [Bundle.apply_eq_zero_of_notMem_closure hz, smul_zero]

section GlobalChart

/-- **Bundle tests supported in a chart are chart extensions.** A bundle test whose closed support
lies in the source of a smooth chart `c` with smooth inverse is the extension, through `c` and the
frame `t`, of a test function on the chart target. -/
theorem exists_chartTestCLM_eq_of_tsupport_subset (hc : ContMDiffOn I 𝓘(ℝ, E) ∞ c c.source)
    (hcs : ContMDiffOn 𝓘(ℝ, E) I ∞ c.symm c.target) (hct : c.source ⊆ t.baseSet)
    {s : BundleTest I F V} (hs : closure {x | s x ≠ 0} ⊆ c.source) :
    ∃ φ : 𝓓(⟨c.target, c.open_target⟩, F), t.chartTestCLM c hc hct φ = s := by
  obtain ⟨N, -, hKN, L, hL, -, Ψ, hΨ⟩ := t.exists_chartTestCLM_chartLocalizationCLM_eq hc hcs hct
    isOpen_univ s.isCompact_tsupport (by simpa using hs)
  exact ⟨_, hΨ s hKN⟩

variable (hc : ContMDiffOn I 𝓘(ℝ, E) ∞ c c.source)
  (hcs : ContMDiffOn 𝓘(ℝ, E) I ∞ c.symm c.target) (hct : c.source ⊆ t.baseSet)
  (hsrc : c.source = univ)

include hcs hsrc in
/-- When the source of a smooth chart `c` with smooth inverse is all of `M`, every bundle test is
the extension of a test function on the chart target. -/
theorem chartTestCLM_surjective : Function.Surjective (t.chartTestCLM c hc hct) := fun s ↦
  t.exists_chartTestCLM_eq_of_tsupport_subset hc hcs hct (s := s) (hsrc ▸ subset_univ _)

/-- **Bundle tests over a global chart are test functions on its target.** When the source of a
smooth chart `c` with smooth inverse is all of `M`, and `t` is a bundle frame over it, extension of
test functions on the chart target through the chart and the frame
(`Bundle.Trivialization.chartTestCLM`) is an isomorphism of topological vector spaces onto the
bundle tests. Its inverse reads a bundle test `s` in the chart and the frame: the test function
`y ↦ t (s (c⁻¹ y))` (`Bundle.Trivialization.chartTestCLE_symm_apply`). -/
def chartTestCLE : 𝓓(⟨c.target, c.open_target⟩, F) ≃L[ℝ] BundleTest I F V :=
  let e := LinearEquiv.ofBijective (t.chartTestCLM c hc hct).toLinearMap
    ⟨t.chartTestCLM_injective c hc hct, t.chartTestCLM_surjective hc hcs hct hsrc⟩
  { toLinearEquiv := e
    continuous_toFun := (t.chartTestCLM c hc hct).continuous
    continuous_invFun := by
      let := frameTopology (I := I) (n := ∞) (fun x : M ↦ trivializationAt F V x)
        (fun x ↦ ⟨_, (trivializationAt F V x).open_baseSet⟩) fun _ ↦ subset_rfl
      refine (BundleTest.continuous_iff_continuous_comp e.symm.toLinearMap).2 fun K ↦ ?_
      -- On the tests supported in `K`, the inverse is the chart localization along a cutoff equal
      -- to `1` near `K`, which is continuous.
      obtain ⟨N, -, hKN, L, hL, -, Ψ, hΨ⟩ := t.exists_chartTestCLM_chartLocalizationCLM_eq hc hcs
        hct isOpen_univ K.isCompact (by simp [hsrc])
      have heq : e.symm.toLinearMap ∘ BundleTest.ofCompactlySupported I F V ∘ ofSupportedIn K =
          TestFunction.ofSupportedIn hL ∘ Ψ ∘ BundleTest.ofCompactlySupported I F V ∘
            ofSupportedIn K := by
        funext s
        refine e.symm.symm_apply_eq.1 ?_ |>.symm
        exact hΨ _ (by simpa [tsupport_def] using (mem_supportedIn.1 s.property).trans hKN)
      rw [heq]
      exact (TestFunction.continuous_ofSupportedIn hL).comp
        (Ψ.continuous.comp (BundleTest.continuous_ofSupportedIn K)) }

@[simp]
theorem coe_chartTestCLE :
    ⇑(t.chartTestCLE hc hcs hct hsrc) = t.chartTestCLM c hc hct :=
  (rfl)

/-- The inverse of `Bundle.Trivialization.chartTestCLE` reads a bundle test in the chart and the
frame. -/
theorem chartTestCLE_symm_apply (s : BundleTest I F V) {y : E} (hy : y ∈ c.target) :
    (t.chartTestCLE hc hcs hct hsrc).symm s y =
      t.continuousLinearMapAt ℝ (c.symm y) (s (c.symm y)) := by
  conv_rhs => rw [← (t.chartTestCLE hc hcs hct hsrc).apply_symm_apply s]
  have hy' : c.symm y ∈ c.source := c.map_target hy
  rw [coe_chartTestCLE, t.chartTestCLM_apply_of_mem c hc hct _ hy', c.right_inv hy,
    t.continuousLinearMapAt_symmL (hct hy')]

end GlobalChart

end Bundle.Trivialization

/-! ### Functionals are determined by their local representatives -/

namespace TauCeti.BundleTest

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **Functionals on bundle tests are determined by their local representatives.** On a
boundaryless Hausdorff manifold with finite-dimensional model, two functionals agree
once their local representatives agree in every smooth chart lying over the base set of a
trivialization of the bundle atlas: bundle tests are finite sums of chart extensions of native
test functions (`ContMDiffSection.span_iUnion_range_chartTestSection_eq_top`). -/
theorem ext_chartDistributionCLM {T T' : BundleTest I F V →L_c[ℝ] W}
    (h : ∀ (t : Trivialization F (π F V)) [MemTrivializationAtlas t]
      (c : OpenPartialHomeomorph M E) (hc : ContMDiffOn I 𝓘(ℝ, E) ∞ c c.source)
      (hct : c.source ⊆ t.baseSet),
      t.chartDistributionCLM c hc hct T = t.chartDistributionCLM c hc hct T') :
    T = T' := by
  -- The chart extensions span the bundle tests.
  have hspan := congrArg (Submodule.map (ofCompactlySupported I F V).toLinearMap)
    (span_iUnion_range_chartTestSection_eq_top (I := I) (F := F) (V := V) (n := ⊤))
  rw [Submodule.map_span, Submodule.map_top, LinearEquiv.range] at hspan
  refine ContinuousLinearMap.coe_injective (LinearMap.ext_on hspan ?_)
  rintro _ ⟨_, ⟨_, ⟨p, rfl⟩, φ, rfl⟩, rfl⟩
  let := p.memTrivializationAtlas
  have hp := TestFunction.dualEquivDistribution.injective
    (h p.trivialization p.chart p.contMDiffOn_chart p.source_subset)
  rw [ChartTestData.chartTestSection_def]
  -- Evaluation of the precomposition through the `→L_c` type synonym is evaluation of `T` and
  -- `T'` at the extended test.
  exact DFunLike.congr_fun hp φ

/-- Functionals on bundle tests agree exactly when all their local representatives agree. -/
theorem ext_chartDistributionCLM_iff {T T' : BundleTest I F V →L_c[ℝ] W} :
    T = T' ↔ ∀ (t : Trivialization F (π F V)) [MemTrivializationAtlas t]
      (c : OpenPartialHomeomorph M E) (hc : ContMDiffOn I 𝓘(ℝ, E) ∞ c c.source)
      (hct : c.source ⊆ t.baseSet),
      t.chartDistributionCLM c hc hct T = t.chartDistributionCLM c hc hct T' :=
  ⟨fun h _ _ _ _ _ ↦ h ▸ rfl, ext_chartDistributionCLM⟩

end TauCeti.BundleTest

/-! ### Distributional sections -/

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  (V : M → Type*) [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

/-- The bundle tests with values in the **`V`-dual densities**, the bundle of continuous linear
maps from `V` to the density line `TauCeti.DensityBundle I M`. These are the tests on which the
distributional sections of `V` act. -/
abbrev DualDensityTest :=
  BundleTest I (F →L[ℝ] ℝ) (fun x ↦ V x →L[ℝ] DensityBundle I M x)

/-- The **distributional sections** of a smooth vector bundle `V`: the continuous linear
functionals on the bundle tests with values in the `V`-dual densities, the bundle of continuous
linear maps from `V` to the density line `TauCeti.DensityBundle I M`. The density factor is what
lets a section `u` of `V` act on such a test `s` without a choice of measure on `M`, through the
integral of the density `x ↦ s x (u x)`. The functionals take values in a real topological vector
space `A`, by default in `ℝ`; `TauCeti.BundleDistribution I M F V ℂ` are the complex-valued ones.
The default value `ℝ` places `A` in the lowest universe. -/
abbrev BundleDistribution (A : Type := ℝ) [AddCommGroup A] [Module ℝ A] [TopologicalSpace A] :=
  DualDensityTest I M F V →L_c[ℝ] A

end TauCeti
