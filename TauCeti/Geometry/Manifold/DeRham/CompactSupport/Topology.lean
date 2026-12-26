/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.CompactSupport.PathIntegral
public import TauCeti.Geometry.Manifold.DifferentialOperator.BundleTest.Cotangent
public import TauCeti.Geometry.Manifold.VectorBundle.Section.ContMDiffMap
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Topology
import TauCeti.Geometry.Manifold.DifferentialForm.ParametricIntegral
import TauCeti.Geometry.Manifold.VectorBundle.Section.WeakWhitney
import TauCeti.Topology.Algebra.Group.OpenQuotient
import TauCeti.Topology.Algebra.Module.OpenQuotient

/-!
# The locally convex quotient topology on `H¹_c`

Let `M` be a smooth manifold. A compactly supported smooth one-form is the same as a compactly
supported smooth section of the cotangent bundle
(`TauCeti.compactlySupportedForms.cotangentTestEquiv`), that is, a bundle test of the cotangent
bundle (`TauCeti.BundleTest`). The bundle tests carry the final locally convex topology of their
fixed-compact support stages, each with its smooth compact derivative topology: the LF topology of
compactly supported sections. Through this identification:

* the compactly supported closed one-forms carry the subspace topology
  (`TauCeti.compactlySupportedClosedForms.testTopology`), a Hausdorff locally convex vector
  topology;
* the first compactly supported de Rham cohomology `H¹_c(M)`, the quotient of the closed forms by
  the differentials `d C_c^∞(M)`, carries the quotient topology
  (`TauCeti.compactlySupportedDeRhamCohomology.quotientTopology`).

The class map `φ ↦ [φ]` is a continuous open surjection
(`TauCeti.compactlySupportedDeRhamCohomology.isOpenQuotientMap_mk`), since the quotient is by a
subgroup, so the quotient topology makes `H¹_c(M)` a topological vector space
(`isTopologicalAddGroup_quotientTopology`, `continuousSMul_quotientTopology`) which is locally
convex (`locallyConvexSpace_quotientTopology`, all in the namespace
`TauCeti.compactlySupportedDeRhamCohomology`). Its Hausdorffness is the closedness of
`d C_c^∞(M)` in the closed forms; on an oriented boundaryless Hausdorff σ-compact manifold with
finite-dimensional model it follows from Poincaré duality
(`TauCeti.compactlySupportedDeRhamCohomology.t2Space_quotientTopology`).

Line integrals are continuous for this topology when the model space is locally compact. The
integral of a compactly supported one-form along a fixed `C¹` curve over a fixed interval is a
continuous linear functional on the bundle tests
(`TauCeti.compactlySupportedForms.continuous_pathIntegral_cotangentTestEquiv_symm`): by the
universal property of the final topology it suffices to check continuity on each fixed-compact
support stage, where the sections depend jointly continuously on the stage element and the base
point (`continuous_degreeOneEquiv_cotangentTestEquiv_symm_ofSupportedIn`, in the namespace
`TauCeti.compactlySupportedForms`). The integral along a `C¹` loop, which descends to a linear
functional on `H¹_c(M)` (`TauCeti.compactlySupportedDeRhamCohomology.loopIntegral`), is therefore
continuous for the quotient topology
(`TauCeti.compactlySupportedDeRhamCohomology.continuous_loopIntegral`).

This quotient topology on `H¹_c(M)` is the target topology for the compactly supported flux of
symplectic isotopies; it is distinct from the topology induced by the weak `C^∞` topology on the
union of the support stages, for which the endpoint flux fails to be continuous.

## Main definitions

* `TauCeti.compactlySupportedClosedForms.toCotangentTest`: compactly supported closed one-forms as
  bundle tests of the cotangent bundle.
* `TauCeti.compactlySupportedClosedForms.testTopology`: the subspace topology of the closed forms
  among the bundle tests.
* `TauCeti.compactlySupportedDeRhamCohomology.quotientTopology`: the quotient topology on
  `H¹_c(M)`.

## Main results

* `TauCeti.compactlySupportedForms.continuous_pathIntegral_cotangentTestEquiv_symm`: line integrals
  are continuous on the bundle tests of the cotangent bundle.
* `TauCeti.compactlySupportedClosedForms.continuous_testTopology_of_continuous_toContMDiffMap`:
  families of closed one-forms vanishing outside one compact set and continuous for the weak Whitney
  topology are continuous for the test topology.
* `TauCeti.compactlySupportedDeRhamCohomology.isOpenQuotientMap_mk`: the class map is continuous,
  open and surjective.
* `isTopologicalAddGroup_quotientTopology`, `continuousSMul_quotientTopology`,
  `locallyConvexSpace_quotientTopology` (in the namespace
  `TauCeti.compactlySupportedDeRhamCohomology`): the quotient topology is a locally convex vector
  topology.
* `TauCeti.compactlySupportedDeRhamCohomology.continuous_loopIntegral`: loop integrals are
  continuous on `H¹_c(M)`.

## References

* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford Graduate Texts
  in Mathematics 27, Oxford University Press, 2017, Section 10.2 (the flux homomorphism, and its
  compactly supported version on `H¹_c`).
* L. Schwartz, *Théorie des distributions*, Hermann, 1966, Chapter III (the inductive limit
  topology of compactly supported smooth functions and sections).
* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in Mathematics
  82, Springer, 1982, Section 1.1 (compactly supported de Rham cohomology).
-/

public section

noncomputable section

open Bundle Set Topology ContMDiffSection
open scoped Manifold ContDiff

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-! ### Line integrals on bundle tests of the cotangent bundle -/

namespace compactlySupportedForms

variable [LocallyCompactSpace E]

/-- **On a support stage, the one-forms depend jointly continuously on the stage element.** For a
compact set `K`, with the topology of the fixed-compact support stage of the cotangent bundle,
the cotangent section `x ↦ ψ_σ x` of the compactly supported one-form `ψ_σ` of a stage element `σ`
depends jointly continuously on `σ` and the point `x`. -/
theorem continuous_degreeOneEquiv_cotangentTestEquiv_symm_ofSupportedIn
    (K : TopologicalSpace.Compacts M) :
    letI := frameTopology (I := I) (n := ∞)
      (fun x : M ↦ trivializationAt (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) x)
      (fun x ↦ ⟨_, (trivializationAt (E →L[ℝ] ℝ)
        (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) x).open_baseSet⟩) fun _ ↦ subset_rfl
    Continuous fun q : supportedIn I (E →L[ℝ] ℝ) ∞ (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) K × M ↦
      TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) q.2
        (SmoothForm.degreeOneEquiv ((cotangentTestEquiv I M).symm
          (BundleTest.ofCompactlySupported I _ _ (ofSupportedIn K q.1)) : SmoothForm I M ℝ 1)
          q.2) := by
  let e := fun x : M ↦ trivializationAt (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) x
  let U : M → TopologicalSpace.Opens M := fun x ↦ ⟨_, (e x).open_baseSet⟩
  let := frameTopology (I := I) (n := ∞) e U fun _ ↦ subset_rfl
  have hev := continuous_totalSpace_eval (I := I) (n := ∞) e U (fun _ ↦ subset_rfl)
    fun x ↦ ⟨x, mem_baseSet_trivializationAt _ _ x⟩
  refine (hev.comp ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd)).congr
    fun q ↦ ?_
  simp only [Function.comp_apply, degreeOneEquiv_cotangentTestEquiv_symm_apply,
    BundleTest.coe_ofCompactlySupported, ofSupportedIn_apply]

/-- **Line integrals are continuous on compactly supported one-forms.** For a fixed `C¹` curve `γ`
and interval `[a, b]`, the line integral of the compactly supported one-form of a bundle test `s`
of the cotangent bundle depends continuously on `s` for the LF topology of bundle tests. -/
theorem continuous_pathIntegral_cotangentTestEquiv_symm {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ) (a b : ℝ) :
    Continuous fun s : BundleTest I (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) ↦
      pathIntegral (((cotangentTestEquiv I M).symm s : SmoothForm I M ℝ 1) : RoughForm I M ℝ 1)
        γ a b := by
  -- By the universal property of the LF topology, it suffices to check continuity of this linear
  -- functional on every fixed-compact support stage `K`.
  refine ((BundleTest.continuous_iff_continuous_comp
    (pathIntegralₗ hγ a b ∘ₗ (compactlySupportedForms I M 1).subtype ∘ₗ
      (cotangentTestEquiv I M).symm.toLinearMap)).2 fun K ↦ ?_).congr
    fun s ↦ pathIntegralₗ_apply hγ a b _
  simp only [LinearMap.coe_comp, Function.comp_def, LinearEquiv.coe_toLinearMap,
    Submodule.coe_subtype, pathIntegralₗ_apply]
  -- On a stage, the sections depend jointly continuously on the stage element and the base point,
  -- so the line integral depends continuously on the stage element.
  let := frameTopology (I := I) (n := ∞)
    (fun x : M ↦ trivializationAt (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) x)
    (fun x ↦ ⟨_, (trivializationAt (E →L[ℝ] ℝ)
      (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) x).open_baseSet⟩) fun _ ↦ subset_rfl
  exact continuous_pathIntegral_of_continuous_degreeOneEquiv
    (continuous_degreeOneEquiv_cotangentTestEquiv_symm_ofSupportedIn K) hγ a b

end compactlySupportedForms

/-! ### The topology on compactly supported closed one-forms -/

namespace compactlySupportedClosedForms

variable (I M) in
/-- A compactly supported closed one-form as a bundle test of the cotangent bundle: its section
`x ↦ φ_x` of the cotangent bundle. -/
def toCotangentTest :
    compactlySupportedClosedForms I M 1 →ₗ[ℝ]
      BundleTest I (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) :=
  (compactlySupportedForms.cotangentTestEquiv I M).toLinearMap ∘ₗ
    Submodule.inclusion (compactlySupportedClosedForms_le_compactlySupportedForms I 1)

/-- The bundle test of a compactly supported closed one-form `φ` is its section `x ↦ φ_x` of the
cotangent bundle. -/
@[simp]
theorem toCotangentTest_apply (φ : compactlySupportedClosedForms I M 1) (x : M) :
    toCotangentTest I M φ x = SmoothForm.degreeOneEquiv φ.val x :=
  compactlySupportedForms.cotangentTestEquiv_apply _ x

/-- The compactly supported one-form of the bundle test of a compactly supported closed one-form
`φ` is `φ`. -/
@[simp]
theorem coe_cotangentTestEquiv_symm_toCotangentTest (φ : compactlySupportedClosedForms I M 1) :
    ((compactlySupportedForms.cotangentTestEquiv I M).symm (toCotangentTest I M φ) :
      SmoothForm I M ℝ 1) = φ := by
  simp [toCotangentTest]

/-- A compactly supported closed one-form is determined by its bundle test. -/
theorem toCotangentTest_injective : Function.Injective (toCotangentTest I M) :=
  (compactlySupportedForms.cotangentTestEquiv I M).injective.comp
    (Submodule.inclusion_injective _)

variable (I M) in
/-- The **test topology** on compactly supported closed one-forms: the subspace topology of the
LF topology of bundle tests of the cotangent bundle, through
`TauCeti.compactlySupportedClosedForms.toCotangentTest`. -/
@[instance_reducible]
def testTopology : TopologicalSpace (compactlySupportedClosedForms I M 1) :=
  TopologicalSpace.induced (toCotangentTest I M) inferInstance

/-- The test topology on compactly supported closed one-forms is induced by their bundle tests. -/
theorem isInducing_toCotangentTest :
    letI := testTopology I M
    IsInducing (toCotangentTest I M) := by
  let := testTopology I M
  exact ⟨rfl⟩

/-- The test topology on compactly supported closed one-forms is a group topology. -/
theorem isTopologicalAddGroup_testTopology :
    letI := testTopology I M
    IsTopologicalAddGroup (compactlySupportedClosedForms I M 1) :=
  isTopologicalAddGroup_induced (toCotangentTest I M)

/-- Real scalar multiplication is continuous for the test topology on compactly supported closed
one-forms. -/
theorem continuousSMul_testTopology :
    letI := testTopology I M
    ContinuousSMul ℝ (compactlySupportedClosedForms I M 1) :=
  continuousSMul_induced (toCotangentTest I M)

/-- The test topology on compactly supported closed one-forms is locally convex. -/
theorem locallyConvexSpace_testTopology :
    letI := testTopology I M
    LocallyConvexSpace ℝ (compactlySupportedClosedForms I M 1) :=
  LocallyConvexSpace.induced (toCotangentTest I M)

/-- The test topology on compactly supported closed one-forms is Hausdorff. -/
theorem t2Space_testTopology :
    letI := testTopology I M
    T2Space (compactlySupportedClosedForms I M 1) := by
  let := testTopology I M
  exact (⟨isInducing_toCotangentTest, toCotangentTest_injective⟩ : IsEmbedding _).t2Space

open scoped TauCeti.ManifoldWeakWhitney in
/-- **Weak Whitney families with common compact support are continuous for the test topology.** Let
`φ_p` be compactly supported closed one-forms vanishing outside one compact set `K`. If their
sections `x ↦ φ_p x`, as smooth maps `M → T*M`, depend continuously on `p` for the weak Whitney
topology, then `φ_p` depends continuously on `p` for the test topology. -/
theorem continuous_testTopology_of_continuous_toContMDiffMap [LocallyCompactSpace E] [T2Space M]
    {K : Set M} (hK : IsCompact K) {P : Type*} [TopologicalSpace P]
    {φ : P → compactlySupportedClosedForms I M 1} (hφK : ∀ p, ∀ x ∉ K, (φ p).val.val x = 0)
    (hφ : Continuous fun p ↦ (SmoothForm.degreeOneEquiv (φ p).val).toContMDiffMap) :
    letI := testTopology I M
    Continuous φ := by
  let := testTopology I M
  let := frameTopology (I := I) (n := ∞)
    (fun x : M ↦ trivializationAt (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) x)
    (fun x ↦ ⟨_, (trivializationAt (E →L[ℝ] ℝ)
      (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) x).open_baseSet⟩) fun _ ↦ subset_rfl
  -- The family factors through the support stage at `K`.
  let s : P → supportedIn I (E →L[ℝ] ℝ) ∞ (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) K := fun p ↦
    ⟨SmoothForm.degreeOneEquiv (φ p).val, by
      rw [mem_supportedIn, SmoothForm.tsupport_degreeOneEquiv]
      exact closure_minimal (fun x hx ↦ by_contra fun hxK ↦ hx (hφK p x hxK)) hK.isClosed⟩
  have hs : Continuous s :=
    (continuous_frameTopology_of_continuous_toContMDiffMap _ _ _ hφ).subtype_mk _
  refine isInducing_toCotangentTest.continuous_iff.2
    (((BundleTest.continuous_ofSupportedIn ⟨K, hK⟩).comp hs).congr fun p ↦
      BundleTest.ext fun x ↦ ?_)
  simp only [Function.comp_apply, BundleTest.coe_ofCompactlySupported, ofSupportedIn_apply,
    toCotangentTest_apply, s]

end compactlySupportedClosedForms

/-! ### The quotient topology on `H¹_c` -/

namespace compactlySupportedDeRhamCohomology

open compactlySupportedClosedForms

variable (I M) in
/-- The **quotient topology** on the first compactly supported de Rham cohomology `H¹_c(M)`: the
quotient by `d C_c^∞(M)` of the test topology of the compactly supported closed one-forms, the
finest topology making the class map `φ ↦ [φ]` continuous. -/
@[instance_reducible]
def quotientTopology : TopologicalSpace (compactlySupportedDeRhamCohomology I M 1) :=
  letI := testTopology I M
  TopologicalSpace.coinduced (mk I 1) inferInstance

/-- The quotient topology on `H¹_c(M)` is coinduced by the class map. -/
theorem quotientTopology_def :
    quotientTopology I M = letI := testTopology I M
      TopologicalSpace.coinduced (mk I 1) inferInstance :=
  (rfl)

/-- **The class map is an open quotient map**: `φ ↦ [φ]` from compactly supported closed one-forms
to `H¹_c(M)` is continuous, open and surjective for the test and quotient topologies. -/
theorem isOpenQuotientMap_mk :
    letI := testTopology I M
    letI := quotientTopology I M
    IsOpenQuotientMap (mk I (M := M) 1) := by
  let := testTopology I M
  let := quotientTopology I M
  have := (isTopologicalAddGroup_testTopology (I := I) (M := M)).toContinuousAdd
  exact AddMonoidHom.isOpenQuotientMap_of_isQuotientMap (φ := mk I (M := M) 1)
    ⟨⟨rfl⟩, mk_surjective I 1⟩

/-- The class map is continuous for the test and quotient topologies. -/
theorem continuous_mk :
    letI := testTopology I M
    letI := quotientTopology I M
    Continuous (mk I (M := M) 1) := by
  let := testTopology I M
  let := quotientTopology I M
  exact isOpenQuotientMap_mk.continuous

/-- The class map is open for the test and quotient topologies. -/
theorem isOpenMap_mk :
    letI := testTopology I M
    letI := quotientTopology I M
    IsOpenMap (mk I (M := M) 1) := by
  let := testTopology I M
  let := quotientTopology I M
  exact isOpenQuotientMap_mk.isOpenMap

/-- The quotient topology on `H¹_c(M)` is a group topology. -/
theorem isTopologicalAddGroup_quotientTopology :
    letI := quotientTopology I M
    IsTopologicalAddGroup (compactlySupportedDeRhamCohomology I M 1) := by
  let := testTopology I M
  let := quotientTopology I M
  have := isTopologicalAddGroup_testTopology (I := I) (M := M)
  exact IsOpenQuotientMap.isTopologicalAddGroup (f := mk I (M := M) 1) isOpenQuotientMap_mk

/-- Real scalar multiplication on `H¹_c(M)` is continuous for the quotient topology. -/
theorem continuousSMul_quotientTopology :
    letI := quotientTopology I M
    ContinuousSMul ℝ (compactlySupportedDeRhamCohomology I M 1) := by
  let := testTopology I M
  let := quotientTopology I M
  have := continuousSMul_testTopology (I := I) (M := M)
  exact IsOpenQuotientMap.continuousSMul (f := mk I (M := M) 1) isOpenQuotientMap_mk

/-- **The quotient topology on `H¹_c(M)` is locally convex**, as a quotient of the locally convex
test topology of compactly supported closed one-forms. -/
theorem locallyConvexSpace_quotientTopology :
    letI := quotientTopology I M
    LocallyConvexSpace ℝ (compactlySupportedDeRhamCohomology I M 1) := by
  let := testTopology I M
  let := quotientTopology I M
  have := locallyConvexSpace_testTopology (I := I) (M := M)
  exact IsOpenQuotientMap.locallyConvexSpace (f := mk I (M := M) 1) isOpenQuotientMap_mk

/-- **A map out of `H¹_c(M)` is continuous for the quotient topology exactly when its composite
with the class map is continuous for the test topology** of compactly supported closed
one-forms. -/
theorem continuous_iff_continuous_comp_mk {X : Type*} [TopologicalSpace X]
    {f : compactlySupportedDeRhamCohomology I M 1 → X} :
    letI := testTopology I M
    letI := quotientTopology I M
    Continuous f ↔ Continuous (f ∘ mk I (M := M) 1) := by
  let := testTopology I M
  let := quotientTopology I M
  exact isOpenQuotientMap_mk.continuous_comp_iff.symm

/-! ### Loop integrals -/

/-- **Loop integrals are continuous on `H¹_c(M)`**: for a `C¹` loop `γ`, the functional
`[φ] ↦ ∫_γ φ` is continuous for the quotient topology. -/
theorem continuous_loopIntegral [LocallyCompactSpace E] {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ) (hloop : γ 0 = γ 1) :
    letI := quotientTopology I M
    Continuous (loopIntegral hγ hloop) := by
  let := testTopology I M
  let := quotientTopology I M
  rw [continuous_iff_continuous_comp_mk]
  refine ((compactlySupportedForms.continuous_pathIntegral_cotangentTestEquiv_symm hγ 0 1).comp
    isInducing_toCotangentTest.continuous).congr fun φ ↦ ?_
  simp only [Function.comp_apply, loopIntegral_mk, coe_cotangentTestEquiv_symm_toCotangentTest]

end compactlySupportedDeRhamCohomology

end TauCeti
