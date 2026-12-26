/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import TauCeti.Analysis.InnerProductSpace.Frame.Basic
public import TauCeti.Topology.VectorBundle.RestrictScalars
public import TauCeti.Topology.VectorBundle.Subbundle
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Notation
import TauCeti.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Normed.Operator.IdempotentRange
import TauCeti.Analysis.Normed.Operator.QuotientRange
import TauCeti.Geometry.Manifold.ContMDiff.FiniteDimension
import TauCeti.Geometry.Manifold.ContMDiff.LeftInverse
import TauCeti.Geometry.Manifold.ContMDiff.NormedSpace
import TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph
import TauCeti.Geometry.Manifold.LocalDiffeomorph.FiberwiseLinear
import TauCeti.Geometry.Manifold.SmoothEmbedding.Extension.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization
import TauCeti.Topology.VectorBundle.Trivialization

/-!
# Subbundles spanned by smooth local frames, and subbundle inclusions

Let `𝕜 → 𝕜'` be a normed field extension, and let `E` be a `C^n` bundle over a `𝕜`-manifold
`B`, with compatible `𝕜`- and `𝕜'`-vector bundle structures on the same atlas and model fibre
`F`. Let `V` assign to every point `x` a `𝕜'`-subspace `V x` of the fibre `E x`. A continuous
local frame `X` of `V` on an open
set `U` gives the local trivialization `TauCeti.IsSubbundleFrameOn.trivialization` of `V`, which
sends a vector of `V y` to its coordinates in the basis `X · y`; with the subspace topology, these
trivializations make `V` a topological vector bundle. This file shows that when the sections
`X i` are `C^n`, the coordinate changes between such trivializations are `C^n`. This is the
compatibility condition for the trivializations of `C^n` local frames to form a `C^n` vector
bundle structure on `V`, a `C^n` subbundle of `E`. When `V` has `C^n` local frames of a fixed
finite size near every point (`TauCeti.HasLocalContMDiffSubbundleFrames`), the atlas of all their
trivializations is such a structure
(`TauCeti.HasLocalContMDiffSubbundleFrames.contMDiffVectorBundle`). The distributions of a
manifold (`TauCeti.IsContMDiffDistribution.contMDiffVectorBundle`) and conormal bundles
(`TauCeti.CotangentBundle.conormalContMDiffVectorBundle`) are instances.

Read in a trivialization of `E` near a point `y₀`, a `C^n` frame `X` becomes a `C^n` family of
injective operators `A_X y : (𝕜')ᵏ →L[𝕜'] F`, namely `c ↦ ∑ i, c i • X i y`
(`TauCeti.IsSubbundleFrameOn.contMDiffAt_trivOperator`). Such a family has `C^n` left inverses
near `y₀` (`ContMDiffAt.exists_contMDiffAt_leftInverse`), and the coordinate change from the frame
`X` to a second frame `Y` is `L_Y y ∘ A_X y` for a `𝕜'`-linear left inverse `L_Y y` of
`A_Y y`. All smoothness is over the ground field `𝕜`. The finite-frame coordinate argument uses
`IsRCLikeNormedField 𝕜'` for Hahn–Banach splitting; it requires no finite rank of the ambient
fibre. In particular it applies to complex subbundles of real-smooth complex vector bundles
without assuming an ambient global trivialization. The native subspace topology, frame
trivializations and coordinate changes are unchanged.

Conversely, whenever a family of subspaces `V x ⊆ E (f x)` along `f : B' → B` carries a `C^n`
vector bundle structure with finite-dimensional model fibre `F'` inside a finite-dimensional model
fibre `F` and its canonical inclusion into `TotalSpace F E` is `C^n`, that inclusion has the
immersion normal form: over the same base `B` with no boundarylessness hypothesis
(`TauCeti.isImmersion_totalSpace_subbundle`, `TauCeti.isSmoothEmbedding_totalSpace_subbundle`), and
along an embedding `f : B' → B` of a boundaryless manifold `B'` into an arbitrary manifold `B`
(`TauCeti.isImmersion_lift_totalSpace_subbundle`,
`TauCeti.isSmoothEmbedding_lift_totalSpace_subbundle`). In bundle trivializations the fibrewise
inclusion is a `C^n` family of split injections `A x : F' →L[𝕜] F`; adjoining a fixed complement
`Q` produces a local `C^n` trivialization diffeomorphism straightening `V` to `F' × {0}`.

## Main results

* `TauCeti.IsSubbundleFrameOn.contMDiffAt_trivOperator`: `C^n` sections of `E`, read in a
  trivialization of `E`, form a `C^n` family of operators.
* `TauCeti.IsSubbundleFrameOn.contMDiffOn_extend`: constant `𝕜'`-frame coordinates give a `C^n`
  section over `𝕜` when each member of the frame is `C^n` over `𝕜`.
* `TauCeti.IsSubbundleFrameOn.contMDiffOn_coordChangeL`: the coordinate changes between the
  trivializations of two `C^n` local frames of `V` are `C^n` on the intersection of their domains.
* `TauCeti.HasLocalContMDiffSubbundleFrames.contMDiffVectorBundle`: **smooth local frame
  criterion**: a family of subspaces with `C^n` local frames of a fixed finite size near every
  point is a `C^n` subbundle of `E`.
* `TauCeti.exists_isSubbundleFrameOn_map_synthesisMap`: a `C^n` family of orthogonal projections
  of a coefficient space, synthesized against `C^n` linearly independent sections, gives `C^n`
  local frames of the image subspaces.
* `Bundle.Trivialization.exists_isSubbundleFrameOn_map_symmₗ`: the ranges of a `C^n` family of
  operators of constant rank on the model fibre, read through a trivialization, have `C^n` local
  frames.
* `TauCeti.hasLocalContMDiffSubbundleFrames_of_contMDiff_totalSpace_range`: the ranges of a `C^n`
  fibrewise linear map of constant rank from a `C^n` vector bundle to a vector bundle of finite
  rank have `C^n` local frames.
* `TauCeti.IsSubbundleFrameOn.contMDiffAt_totalSpace_subbundle`: the canonical inclusion of a
  frame-trivialized `C^n` subbundle into `TotalSpace F E` is `C^n`.
* `TauCeti.isImmersion_totalSpace_subbundle`, `TauCeti.isSmoothEmbedding_totalSpace_subbundle`:
  a `C^n` vector subbundle over `B` whose canonical inclusion into `TotalSpace F E` is `C^n` is
  immersed (and, with the subspace topology, `C^n`-embedded) in `TotalSpace F E`.
* `TauCeti.isImmersion_lift_totalSpace_subbundle`,
  `TauCeti.isSmoothEmbedding_lift_totalSpace_subbundle`: the same for a `C^n` subbundle of `f *ᵖ E`
  lifted into `TotalSpace F E` along an embedding `f : B' → B` of a boundaryless manifold `B'`.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2013), Lemma 10.32
  and Proposition 10.34.
* For smooth local kernel sections in Ricci flow, see the
  [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions) and the
  [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture).
-/

public section

noncomputable section

open Set Filter Function Bundle Topology Module Manifold
open scoped Manifold ContDiff

namespace TauCeti.IsSubbundleFrameOn

section Extension

variable {𝕜 𝕜' : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜']
  [NormedAlgebra 𝕜 𝕜']
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace 𝕜' F]
  [IsScalarTower 𝕜 𝕜' F] {E : B → Type*}
  [∀ x, AddCommMonoid (E x)] [∀ x, Module 𝕜' (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle F E] [VectorBundle 𝕜' F E] {n : ℕ∞ω}
  {ι : Type*} {V : Π x, Submodule 𝕜' (E x)} {X : ι → Π x, E x} {U : Set B}

/-- The extension with constant `𝕜'`-frame coordinates is `C^n` over `𝕜` if the frame is
`C^n` over `𝕜` on `U`. -/
theorem contMDiffOn_extend (hX : IsSubbundleFrameOn F V X U)
    (hXd : ∀ i, CMDiff[U] n (T% (X i))) {x : B} (hx : x ∈ U) (u : V x) :
    CMDiff[U] n (T% (hX.extend hx u)) := by
  intro y hy
  rw [Bundle.contMDiffWithinAt_section_iff]
  let e := trivializationAt F E y
  let c := (hX.basis hx).repr u
  have hs : ContMDiffWithinAt IB 𝓘(𝕜, F) n
      (fun z ↦ ∑ i ∈ c.support, c i • (e ⟨z, X i z⟩).2) U y := by
    refine contMDiffWithinAt_finsetSum fun i _ ↦ ?_
    exact (ContinuousLinearMap.lsmul 𝕜 𝕜' (E := F) (c i)).contDiff.contDiffAt.comp_contMDiffWithinAt
      (Bundle.contMDiffWithinAt_section_iff.mp (hXd i y hy))
  refine hs.congr_of_eventuallyEq_of_mem ?_ hy
  filter_upwards [mem_nhdsWithin_of_mem_nhds
    (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt F E y))] with z hz
  change (e ⟨z, hX.extend hx u z⟩).2 = _
  rw [hX.extend_apply_eq_sum_repr hx u]
  simpa only [e.coe_linearMapAt_of_mem (R := 𝕜') hz] using
    (map_sum (e.linearMapAt 𝕜' z) (fun i ↦ c i • X i z) c.support).trans
      (Finset.sum_congr rfl fun i _ ↦ (e.linearMapAt 𝕜' z).map_smul (c i) (X i z))

end Extension

variable {𝕜 𝕜' : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜']
  [NormedAlgebra 𝕜 𝕜']
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace 𝕜' F]
  [IsScalarTower 𝕜 𝕜' F] {E : B → Type*}
  [∀ x, AddCommMonoid (E x)] [∀ x, Module 𝕜 (E x)]
  [TopologicalSpace (TotalSpace F E)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle 𝕜 F E]
  {n : ℕ∞ω} [ContMDiffVectorBundle n F E IB]
  {ι : Type*} [Fintype ι]

/-- A family of sections `X i` of `E` that are `C^n` at `y`, read in the trivialization of `E` at
any point `y₀` whose base set contains `y`, is an operator `c ↦ ∑ i, c i • X i` depending `C^n`
over `𝕜` on the base point at `y`, retaining its `𝕜'`-linear coefficients. -/
theorem contMDiffAt_trivOperator {X : ι → Π x, E x} {y₀ y : B}
    (hX : ∀ i, CMDiffAt n (T% (X i)) y) (hy : y ∈ (trivializationAt F E y₀).baseSet) :
    ContMDiffAt IB 𝓘(𝕜, (ι → 𝕜') →L[𝕜'] F) n (trivOperator 𝕜' F X y₀) y := by
  have h (i : ι) := ((trivializationAt F E y₀).contMDiffAt_section_iff hy).mp (hX i)
  rw [funext (trivOperator_eq_sum (𝕜 := 𝕜') (F := F) (X := X) y₀)]
  exact contMDiffAt_finsetSum fun i _ ↦ ((ContinuousLinearMap.smulRightL 𝕜' 𝕜' 𝕜' (ι → 𝕜') F
    (ContinuousLinearMap.proj i)).restrictScalars 𝕜 |>.contDiff.contDiffAt).comp_contMDiffAt (h i)

variable [∀ x, Module 𝕜' (E x)] [VectorBundle 𝕜' F E]
  {V : Π x, Submodule 𝕜' (E x)} [IsRCLikeNormedField 𝕜']

/-- **Coordinate changes between `C^n` local frames are `C^n`.** If `X` and `Y` are local frames
of `V` on open sets `U` and `U'` whose sections are `C^n`, then the coordinate change from the
trivialization of `X` to that of `Y` is a `C^n` family of `𝕜'`-linear operators over the ground
field `𝕜` on `U ∩ U'`. The finite frame may span a subspace of an infinite-dimensional ambient
fibre. -/
theorem contMDiffOn_coordChangeL {X Y : ι → Π x, E x} {U U' : Set B}
    (hX : IsSubbundleFrameOn F V X U) (hU : IsOpen U) (hXn : ∀ i, CMDiff[U] n (T% (X i)))
    (hY : IsSubbundleFrameOn F V Y U') (hU' : IsOpen U') (hYn : ∀ i, CMDiff[U'] n (T% (Y i))) :
    letI := subbundleTopology F (F' := ι → 𝕜') V
    ContMDiffOn IB 𝓘(𝕜, (ι → 𝕜') →L[𝕜'] ι → 𝕜') n
      (fun y ↦ ((hX.trivialization hU).coordChangeL 𝕜' (hY.trivialization hU') y :
        (ι → 𝕜') →L[𝕜'] ι → 𝕜')) (U ∩ U') := by
  let := subbundleTopology F (F' := ι → 𝕜') V
  have : CompleteSpace 𝕜' := by
    let := IsRCLikeNormedField.rclike 𝕜'
    infer_instance
  intro y₀ hy₀
  refine ContMDiffAt.contMDiffWithinAt ?_
  have hy₀e := FiberBundle.mem_baseSet_trivializationAt' (F := F) (E := E) y₀
  have hAX := contMDiffAt_trivOperator (𝕜 := 𝕜) (𝕜' := 𝕜') (y₀ := y₀)
    (fun i ↦ (hXn i).contMDiffAt (hU.mem_nhds hy₀.1)) hy₀e
  have hAY := contMDiffAt_trivOperator (𝕜 := 𝕜) (𝕜' := 𝕜') (y₀ := y₀)
    (fun i ↦ (hYn i).contMDiffAt (hU'.mem_nhds hy₀.2)) hy₀e
  -- Coordinates in `Y` are recovered from the vector read in the trivialization of `E` by a
  -- `C^n` left inverse of the frame operator of `Y`.
  obtain ⟨L, hL, hLinv⟩ := hAY.exists_contMDiffAt_leftInverse
    (.of_injective_of_finiteDimensional_domain (hY.injective_trivOperator hy₀.2))
  have hcomp : ContMDiffAt IB 𝓘(𝕜, (ι → 𝕜') →L[𝕜'] ι → 𝕜') n
      (fun y ↦ (L y).comp (trivOperator 𝕜' F X y₀ y)) y₀ :=
    ((ContinuousLinearMap.compL 𝕜' (ι → 𝕜') F (ι → 𝕜')).bilinearRestrictScalars 𝕜 𝕜)
      |>.isBoundedBilinearMap.contDiff.comp_contMDiffAt (hL.prodMk_space hAX)
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [hLinv, (hU.inter hU').mem_nhds hy₀,
    (trivializationAt F E y₀).open_baseSet.mem_nhds hy₀e] with y hyL hy hye
  ext1 c
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    (hX.trivialization hU).coordChangeL_apply' (R := 𝕜') (hY.trivialization hU')
      (by simpa only [trivialization_baseSet] using hy),
    trivialization_symm_apply hX hU (q := (y, c)) hy.1]
  rw [trivialization_apply hY hU' (p := TotalSpace.mk' (ι → 𝕜') (E := fun x ↦ V x) y _) hy.2]
  -- The coordinates `d` of the vector in `Y` and its coordinates `c` in `X` describe the same
  -- vector of `E y`, so the frame operators of `Y` and of `X` send them to the same point.
  set d := (hY.basis hy.2).equivFun ((hX.basis hy.1).equivFun.symm c)
  have hd : ∑ i, d i • Y i y = ∑ i, c i • X i y := by
    rw [← coe_basis_equivFun_symm hY hy.2, ← coe_basis_equivFun_symm hX hy.1,
      LinearEquiv.symm_apply_apply]
  rw [← hyL d, trivOperator_apply hye, trivOperator_apply hye, hd]

variable [∀ x, IsScalarTower 𝕜 𝕜' (E x)]

/-- **The canonical inclusion of a frame-trivialized subbundle is `C^n`.** At any point `p` in the
domain `U` of a `C^n` local frame `X` whose trivialization belongs to the bundle atlas of `V`, the
canonical inclusion `(x, v) ↦ (x, ↑v)` from `TotalSpace (ι → 𝕜') (fun x ↦ V x)` into
`TotalSpace F E` is `C^n` over the ground field `𝕜`, with its original scalar structures. -/
theorem contMDiffAt_totalSpace_subbundle {X : ι → Π x, E x} {U : Set B}
    (hX : IsSubbundleFrameOn F V X U) (hU : IsOpen U) (hXn : ∀ i, CMDiff[U] n (T% (X i)))
    [letI := subbundleTopology F (F' := ι → 𝕜') V; FiberBundle (ι → 𝕜') (fun x ↦ V x)]
    [letI := subbundleTopology F (F' := ι → 𝕜') V; VectorBundle 𝕜 (ι → 𝕜') (fun x ↦ V x)]
    [letI := subbundleTopology F (F' := ι → 𝕜') V;
      ContMDiffVectorBundle n (ι → 𝕜') (fun x ↦ V x) IB]
    [letI := subbundleTopology F (F' := ι → 𝕜') V; MemTrivializationAtlas (hX.trivialization hU)]
    {p : TotalSpace (ι → 𝕜') (fun x ↦ V x)} (hp : p.proj ∈ U) :
    letI := subbundleTopology F (F' := ι → 𝕜') V
    ContMDiffAt (IB.prod 𝓘(𝕜, ι → 𝕜')) (IB.prod 𝓘(𝕜, F)) n
      (fun q : TotalSpace (ι → 𝕜') (fun x ↦ V x) ↦ (⟨q.proj, q.snd⟩ : TotalSpace F E)) p := by
  let := subbundleTopology F (F' := ι → 𝕜') V
  have hproj : ContMDiffAt (IB.prod 𝓘(𝕜, ι → 𝕜')) IB n
      (fun q : TotalSpace (ι → 𝕜') (fun x ↦ V x) ↦ q.proj) p :=
    (Bundle.contMDiff_proj (fun x ↦ V x)).contMDiffAt
  rw [Bundle.contMDiffAt_totalSpace_iff]
  refine ⟨hproj, ?_⟩
  have hpE := FiberBundle.mem_baseSet_trivializationAt' (F := F) (E := E) p.proj
  have hA := (contMDiffAt_trivOperator (𝕜 := 𝕜) (𝕜' := 𝕜') (y₀ := p.proj)
    (fun i ↦ (hXn i).contMDiffAt (hU.mem_nhds hp)) hpE).comp p hproj
  let eV := hX.trivialization hU
  have hpV : p ∈ eV.source := eV.mem_source.mpr (by simpa [eV] using hp)
  have hcoord : ContMDiffAt (IB.prod 𝓘(𝕜, ι → 𝕜')) 𝓘(𝕜, ι → 𝕜') n (fun q ↦ (eV q).2) p :=
    ((eV.contMDiffOn (IB := IB) (n := n)).contMDiffAt (eV.open_source.mem_nhds hpV)).snd
  have hA' : ContMDiffAt (IB.prod 𝓘(𝕜, ι → 𝕜')) 𝓘(𝕜, (ι → 𝕜') →L[𝕜] F) n
      (fun q ↦ (trivOperator 𝕜' F X p.proj q.proj).restrictScalars 𝕜) p :=
    (ContinuousLinearMap.restrictScalarsIsometry 𝕜' (ι → 𝕜') F 𝕜 𝕜).toContinuousLinearMap
      |>.contDiff.comp_contMDiffAt hA
  refine (hA'.clm_apply hcoord).congr_of_eventuallyEq ?_
  filter_upwards [eV.open_source.mem_nhds hpV,
    hproj.continuousAt.preimage_mem_nhds
      ((trivializationAt F E p.proj).open_baseSet.mem_nhds hpE)] with q hqV hqE
  have hqU : q.proj ∈ U := by simpa [eV] using eV.mem_source.mp hqV
  dsimp only [Function.comp_apply, eV]
  rw [trivialization_apply hX hU hqU, ContinuousLinearMap.coe_restrictScalars',
    trivOperator_apply hqE, ← coe_basis_equivFun_symm hX hqU,
    LinearEquiv.symm_apply_apply]

end TauCeti.IsSubbundleFrameOn

namespace TauCeti

section ContMDiffFrames

variable {𝕜 𝕜' : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜']
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] {n : ℕ∞ω}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {E : B → Type*}
  [∀ x, AddCommMonoid (E x)] [∀ x, Module 𝕜' (E x)] [TopologicalSpace (TotalSpace F E)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle F E] {ι : Type*}

variable (IB n F ι) in
/-- Every point of the base has an open neighbourhood carrying a local frame of the family of
`𝕜'`-subspaces `V`, indexed by `ι`, whose members are `C^n` sections of `E` over the ground field
`𝕜`. Over `ℝ` or `ℂ`, when `ι` is finite and `E` is a `C^n` vector bundle, such a family, with the
subspace topology, is a `C^n` vector bundle with model fibre `ι → 𝕜'`, a `C^n` subbundle of `E`
(`TauCeti.HasLocalContMDiffSubbundleFrames.contMDiffVectorBundle`). With `𝕜' = ℂ` and `𝕜 = ℝ`
this covers complex subbundles of real-smooth complex vector bundles. -/
def HasLocalContMDiffSubbundleFrames (V : Π x, Submodule 𝕜' (E x)) : Prop :=
  ∀ x, ∃ U : Set B, IsOpen U ∧ x ∈ U ∧
    ∃ X : ι → Π x, E x, IsSubbundleFrameOn F V X U ∧ ∀ i, CMDiff[U] n (T% (X i))

variable {V : Π x, Submodule 𝕜' (E x)}

/-- Unfolding `TauCeti.HasLocalContMDiffSubbundleFrames`. -/
theorem hasLocalContMDiffSubbundleFrames_iff :
    HasLocalContMDiffSubbundleFrames IB n F ι V ↔
      ∀ x, ∃ U : Set B, IsOpen U ∧ x ∈ U ∧
        ∃ X : ι → Π x, E x, IsSubbundleFrameOn F V X U ∧ ∀ i, CMDiff[U] n (T% (X i)) :=
  Iff.rfl

namespace HasLocalContMDiffSubbundleFrames

/-- `C^n` local frames are in particular continuous local frames. -/
theorem hasLocalSubbundleFrames (hV : HasLocalContMDiffSubbundleFrames IB n F ι V) :
    HasLocalSubbundleFrames F ι V :=
  hasLocalSubbundleFrames_iff.mpr fun x ↦ by
    obtain ⟨U, hU, hx, X, hX, -⟩ := hV x
    exact ⟨U, hU, hx, X, hX⟩

/-- `C^n` local frames are `C^m` local frames for every `m ≤ n`. -/
theorem of_le {m : ℕ∞ω} (hV : HasLocalContMDiffSubbundleFrames IB n F ι V) (hmn : m ≤ n) :
    HasLocalContMDiffSubbundleFrames IB m F ι V := fun x ↦ by
  obtain ⟨U, hU, hx, X, hX, hXn⟩ := hV x
  exact ⟨U, hU, hx, X, hX, fun i ↦ (hXn i).of_le hmn⟩

variable [NormedSpace 𝕜' F] [VectorBundle 𝕜' F E] [IsRCLikeNormedField 𝕜']

/-- A family of subspaces with `C^n` local frames indexed by a finite type `ι` near every point is
a fibre bundle with fibre `ι → 𝕜'`, the topology of its total space being that of a subspace of
the total space of `E`. Its trivializations are those of all `C^n` local frames of `V` on open sets
(`TauCeti.IsSubbundleFrameOn.trivialization`). Use this definition as a local instance; it chooses
a local frame near every point. -/
@[instance_reducible]
def fiberBundle [Finite ι] (hV : HasLocalContMDiffSubbundleFrames IB n F ι V) :
    letI := subbundleTopology F (F' := ι → 𝕜') V
    FiberBundle (ι → 𝕜') fun x ↦ V x :=
  letI := subbundleTopology F (F' := ι → 𝕜') V
  let U := fun x ↦ (hV x).choose
  have hU := fun x ↦ (hV x).choose_spec
  let X := fun x ↦ (hU x).2.2.choose
  have hX := fun x ↦ (hU x).2.2.choose_spec
  { totalSpaceMk_isInducing' := isInducing_totalSpaceMk_subbundle F (ι → 𝕜') V
    trivializationAtlas' :=
      {e | ∃ (U : Set B) (hU : IsOpen U) (Y : ι → Π x, E x) (hY : IsSubbundleFrameOn F V Y U),
        (∀ i, CMDiff[U] n (T% (Y i))) ∧ hY.trivialization hU = e}
    trivializationAt' := fun x ↦ (hX x).1.trivialization (hU x).1
    mem_baseSet_trivializationAt' := fun x ↦ by
      rw [IsSubbundleFrameOn.trivialization_baseSet]
      exact (hU x).2.1
    trivialization_mem_atlas' := fun x ↦ ⟨U x, (hU x).1, X x, (hX x).1, (hX x).2, rfl⟩ }

/-- The trivializations of `hV.fiberBundle` are the trivializations of the `C^n` local frames of
`V` on open sets. -/
theorem mem_trivializationAtlas_fiberBundle_iff [Finite ι]
    (hV : HasLocalContMDiffSubbundleFrames IB n F ι V)
    (e : letI := subbundleTopology F (F' := ι → 𝕜') V
      Trivialization (ι → 𝕜') (π (ι → 𝕜') fun x ↦ V x)) :
    letI := subbundleTopology F (F' := ι → 𝕜') V
    letI := hV.fiberBundle
    e ∈ trivializationAtlas (ι → 𝕜') (fun x ↦ V x) ↔
      ∃ (U : Set B) (hU : IsOpen U) (Y : ι → Π x, E x) (hY : IsSubbundleFrameOn F V Y U),
        (∀ i, CMDiff[U] n (T% (Y i))) ∧ hY.trivialization hU = e :=
  Iff.rfl

/-- A family of subspaces with `C^n` local frames indexed by a finite type `ι` near every point,
with the subspace topology of the total space of `E` and the atlas of `hV.fiberBundle`, is a
topological vector bundle over `𝕜'` with model fibre `ι → 𝕜'`. -/
theorem vectorBundle [Fintype ι] (hV : HasLocalContMDiffSubbundleFrames IB n F ι V) :
    letI := subbundleTopology F (F' := ι → 𝕜') V
    letI := hV.fiberBundle
    VectorBundle 𝕜' (ι → 𝕜') fun x ↦ V x :=
  vectorBundle_of_forall_mem_trivializationAtlas hV.fiberBundle fun e he ↦ by
    obtain ⟨U, hU, Y, hY, -, rfl⟩ := (mem_trivializationAtlas_fiberBundle_iff hV e).mp he
    exact ⟨U, hU, Y, hY, rfl⟩

variable [NormedAlgebra 𝕜 𝕜'] [∀ x, Module 𝕜 (E x)] [∀ x, IsScalarTower 𝕜 𝕜' (E x)]
  [IsScalarTower 𝕜 𝕜' F] [VectorBundle 𝕜 F E]

/-- **Smooth local frame criterion for subbundles.** If `E` is a `C^n` vector bundle over the
ground field `𝕜` and the family of `𝕜'`-subspaces `V` has `C^n` local frames indexed by a finite
type `ι` near every point, then `V`, with the subspace topology of the total space of `E` and the
atlas of `hV.fiberBundle`, is a `C^n` vector bundle with model fibre `ι → 𝕜'`: a `C^n` subbundle
of `E`. Its `𝕜`-vector bundle structure is the restriction of scalars of `hV.vectorBundle`. -/
theorem contMDiffVectorBundle [Fintype ι] [ContMDiffVectorBundle n F E IB]
    (hV : HasLocalContMDiffSubbundleFrames IB n F ι V) :
    letI := subbundleTopology F (F' := ι → 𝕜') V
    letI := hV.fiberBundle
    letI := hV.vectorBundle
    letI := VectorBundle.restrictScalars 𝕜 𝕜' (ι → 𝕜') fun x ↦ V x
    ContMDiffVectorBundle n (ι → 𝕜') (fun x ↦ V x) IB := by
  let := subbundleTopology F (F' := ι → 𝕜') V
  let := hV.fiberBundle
  let := hV.vectorBundle
  let := VectorBundle.restrictScalars 𝕜 𝕜' (ι → 𝕜') fun x ↦ V x
  refine ⟨fun e e' he he' ↦ ?_⟩
  obtain ⟨U, hU, Y, hY, hYn, rfl⟩ := (mem_trivializationAtlas_fiberBundle_iff hV e).mp he.out
  obtain ⟨U', hU', Y', hY', hYn', rfl⟩ := (mem_trivializationAtlas_fiberBundle_iff hV e').mp he'.out
  have h := hY.contMDiffOn_coordChangeL hU hYn hY' hU' hYn'
  have hr : ContMDiffOn IB 𝓘(𝕜, (ι → 𝕜') →L[𝕜] ι → 𝕜') n
      (fun y ↦ ((hY.trivialization hU).coordChangeL 𝕜' (hY'.trivialization hU') y :
        (ι → 𝕜') →L[𝕜'] ι → 𝕜').restrictScalars 𝕜) (U ∩ U') :=
    fun y hy ↦ (ContinuousLinearMap.restrictScalarsIsometry 𝕜' (ι → 𝕜') (ι → 𝕜') 𝕜 𝕜
      ).toContinuousLinearMap.contDiff.comp_contMDiffWithinAt (h y hy)
  simpa only [IsSubbundleFrameOn.trivialization_baseSet] using
    hr.congr fun y _ ↦ (Bundle.Trivialization.restrictScalars_coordChangeL 𝕜 𝕜' _ _).symm

/-- The canonical inclusion `(x, v) ↦ (x, ↑v)` of a subbundle given by `C^n` local frames into
the total space of `E` is `C^n` over the ground field. -/
theorem contMDiff_totalSpace_inclusion [Fintype ι] [ContMDiffVectorBundle n F E IB]
    (hV : HasLocalContMDiffSubbundleFrames IB n F ι V) :
    letI := subbundleTopology F (F' := ι → 𝕜') V
    letI := hV.fiberBundle
    letI := hV.vectorBundle
    letI := VectorBundle.restrictScalars 𝕜 𝕜' (ι → 𝕜') fun x ↦ V x
    ContMDiff (IB.prod 𝓘(𝕜, ι → 𝕜')) (IB.prod 𝓘(𝕜, F)) n
      (fun v : TotalSpace (ι → 𝕜') (fun x ↦ V x) ↦ (⟨v.proj, v.snd⟩ : TotalSpace F E)) := by
  let := subbundleTopology F (F' := ι → 𝕜') V
  let := hV.fiberBundle
  let := hV.vectorBundle
  let := VectorBundle.restrictScalars 𝕜 𝕜' (ι → 𝕜') fun x ↦ V x
  let := hV.contMDiffVectorBundle
  intro p
  obtain ⟨U, hU, hp, Y, hY, hYn⟩ := hV p.proj
  have : MemTrivializationAtlas (hY.trivialization hU) :=
    ⟨(mem_trivializationAtlas_fiberBundle_iff hV _).mpr ⟨U, hU, Y, hY, hYn, rfl⟩⟩
  exact hY.contMDiffAt_totalSpace_subbundle hU hYn hp

/-- A map into the total space of `E` with values in a subbundle given by `C^n` local frames,
which is `C^k` within `s` at `m₀` for some `k ≤ n`, is `C^k` within `s` at `m₀` as a map into the
subbundle, with the structures `hV.fiberBundle` and `hV.vectorBundle` installed by `letI`. -/
theorem contMDiffWithinAt_totalSpace_mk [Fintype ι] [ContMDiffVectorBundle n F E IB]
    {EM : Type*} [NormedAddCommGroup EM] [NormedSpace 𝕜 EM]
    {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners 𝕜 EM HM}
    {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {k : ℕ∞ω}
    (hV : HasLocalContMDiffSubbundleFrames IB n F ι V) (hk : k ≤ n) {b : M → B}
    {w : ∀ m, E (b m)} {s : Set M} {m₀ : M}
    (hw : ContMDiffWithinAt J (IB.prod 𝓘(𝕜, F)) k (fun m ↦ (⟨b m, w m⟩ : TotalSpace F E)) s m₀)
    (hmem : ∀ m, w m ∈ V (b m)) :
    letI := subbundleTopology F (F' := ι → 𝕜') V
    letI := hV.fiberBundle
    letI := hV.vectorBundle
    letI := VectorBundle.restrictScalars 𝕜 𝕜' (ι → 𝕜') fun x ↦ V x
    ContMDiffWithinAt J (IB.prod 𝓘(𝕜, ι → 𝕜')) k
      (fun m ↦ (⟨b m, ⟨w m, hmem m⟩⟩ : TotalSpace (ι → 𝕜') fun x ↦ V x)) s m₀ := by
  let := subbundleTopology F (F' := ι → 𝕜') V
  let := hV.fiberBundle
  let := hV.vectorBundle
  let := VectorBundle.restrictScalars 𝕜 𝕜' (ι → 𝕜') fun x ↦ V x
  have := hV.contMDiffVectorBundle
  have : ContMDiffVectorBundle k (ι → 𝕜') (fun x ↦ V x) IB := .of_le hk
  have : ContMDiffVectorBundle k F E IB := .of_le hk
  have : CompleteSpace 𝕜' := by
    let := IsRCLikeNormedField.rclike 𝕜'
    infer_instance
  obtain ⟨hb, hv⟩ := Bundle.contMDiffWithinAt_totalSpace_iff.mp hw
  obtain ⟨U, hU, hbU, Y, hY, hYn⟩ := hV (b m₀)
  let eV := hY.trivialization hU
  have : MemTrivializationAtlas eV :=
    ⟨(mem_trivializationAtlas_fiberBundle_iff hV _).mpr ⟨U, hU, Y, hY, hYn, rfl⟩⟩
  refine (eV.contMDiffWithinAt_iff (IM := J) (f := fun m ↦ (⟨b m, ⟨w m, hmem m⟩⟩ :
    TotalSpace (ι → 𝕜') fun x ↦ V x)) (eV.mem_source.mpr (by simpa [eV] using hbU))).mpr
    ⟨hb, ?_⟩
  let eE := trivializationAt F E (b m₀)
  have hbE : b m₀ ∈ eE.baseSet := FiberBundle.mem_baseSet_trivializationAt' _
  obtain ⟨L, hL, hLinv⟩ := ContMDiffAt.exists_contMDiffAt_leftInverse
    (IsSubbundleFrameOn.contMDiffAt_trivOperator (𝕜' := 𝕜') (y₀ := b m₀)
      (fun i ↦ ((hYn i).of_le hk).contMDiffAt (hU.mem_nhds hbU)) hbE)
    (.of_injective_of_finiteDimensional_domain (hY.injective_trivOperator hbU))
  have hLr : ContMDiffWithinAt J 𝓘(𝕜, F →L[𝕜] ι → 𝕜') k
      (fun m ↦ (L (b m)).restrictScalars 𝕜) s m₀ :=
    (ContinuousLinearMap.restrictScalarsIsometry 𝕜' F (ι → 𝕜') 𝕜 𝕜
      ).toContinuousLinearMap.contDiff.comp_contMDiffWithinAt (hL.comp_contMDiffWithinAt m₀ hb)
  -- Read in `E`, the frame sends the coordinates `c` of `w m` back to `w m`; `L` undoes this.
  have key (m : M) (hmL : ∀ c, L (b m) (IsSubbundleFrameOn.trivOperator 𝕜' F Y (b m₀) (b m) c) = c)
      (hmU : b m ∈ U) (hmE : b m ∈ eE.baseSet) :
      (eV ⟨b m, ⟨w m, hmem m⟩⟩).2 = (L (b m)).restrictScalars 𝕜 (eE ⟨b m, w m⟩).2 := by
    set c := (hY.basis hmU).equivFun ⟨w m, hmem m⟩
    have hc : IsSubbundleFrameOn.trivOperator 𝕜' F Y (b m₀) (b m) c = (eE ⟨b m, w m⟩).2 := by
      rw [IsSubbundleFrameOn.trivOperator_apply hmE, ← hY.coe_basis_equivFun_symm hmU,
        LinearEquiv.symm_apply_apply]
    rw [IsSubbundleFrameOn.trivialization_apply hY hU (p := ⟨b m, ⟨w m, hmem m⟩⟩) hmU]
    dsimp only
    rw [ContinuousLinearMap.coe_restrictScalars', ← hc, hmL c]
  refine (hLr.clm_apply hv).congr_of_eventuallyEq ?_ (key m₀ hLinv.self_of_nhds hbU hbE)
  filter_upwards [Filter.Tendsto.eventually hb.continuousWithinAt hLinv,
    Filter.Tendsto.eventually hb.continuousWithinAt (hU.mem_nhds hbU),
    Filter.Tendsto.eventually hb.continuousWithinAt (eE.open_baseSet.mem_nhds hbE)]
    with m hmL hmU hmE
  exact key m hmL hmU hmE

/-- A map into the total space of `E` with values in a subbundle given by `C^n` local frames,
which is `C^k` at `m₀` for some `k ≤ n`, is `C^k` at `m₀` as a map into the subbundle, with the
structures `hV.fiberBundle` and `hV.vectorBundle` installed by `letI`. -/
theorem contMDiffAt_totalSpace_mk [Fintype ι] [ContMDiffVectorBundle n F E IB]
    {EM : Type*} [NormedAddCommGroup EM] [NormedSpace 𝕜 EM]
    {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners 𝕜 EM HM}
    {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {k : ℕ∞ω}
    (hV : HasLocalContMDiffSubbundleFrames IB n F ι V) (hk : k ≤ n) {b : M → B}
    {w : ∀ m, E (b m)} {m₀ : M}
    (hw : ContMDiffAt J (IB.prod 𝓘(𝕜, F)) k (fun m ↦ (⟨b m, w m⟩ : TotalSpace F E)) m₀)
    (hmem : ∀ m, w m ∈ V (b m)) :
    letI := subbundleTopology F (F' := ι → 𝕜') V
    letI := hV.fiberBundle
    letI := hV.vectorBundle
    letI := VectorBundle.restrictScalars 𝕜 𝕜' (ι → 𝕜') fun x ↦ V x
    ContMDiffAt J (IB.prod 𝓘(𝕜, ι → 𝕜')) k
      (fun m ↦ (⟨b m, ⟨w m, hmem m⟩⟩ : TotalSpace (ι → 𝕜') fun x ↦ V x)) m₀ :=
  hV.contMDiffWithinAt_totalSpace_mk hk hw hmem

/-- A map into the total space of `E` with values in a subbundle given by `C^n` local frames,
which is `C^k` on `s` for some `k ≤ n`, is `C^k` on `s` as a map into the subbundle, with the
structures `hV.fiberBundle` and `hV.vectorBundle` installed by `letI`. -/
theorem contMDiffOn_totalSpace_mk [Fintype ι] [ContMDiffVectorBundle n F E IB]
    {EM : Type*} [NormedAddCommGroup EM] [NormedSpace 𝕜 EM]
    {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners 𝕜 EM HM}
    {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {k : ℕ∞ω}
    (hV : HasLocalContMDiffSubbundleFrames IB n F ι V) (hk : k ≤ n) {b : M → B}
    {w : ∀ m, E (b m)} {s : Set M}
    (hw : ContMDiffOn J (IB.prod 𝓘(𝕜, F)) k (fun m ↦ (⟨b m, w m⟩ : TotalSpace F E)) s)
    (hmem : ∀ m, w m ∈ V (b m)) :
    letI := subbundleTopology F (F' := ι → 𝕜') V
    letI := hV.fiberBundle
    letI := hV.vectorBundle
    letI := VectorBundle.restrictScalars 𝕜 𝕜' (ι → 𝕜') fun x ↦ V x
    ContMDiffOn J (IB.prod 𝓘(𝕜, ι → 𝕜')) k
      (fun m ↦ (⟨b m, ⟨w m, hmem m⟩⟩ : TotalSpace (ι → 𝕜') fun x ↦ V x)) s :=
  fun m₀ hm₀ ↦ hV.contMDiffWithinAt_totalSpace_mk hk (hw m₀ hm₀) hmem

/-- A `C^k` map into the total space of `E` with values in a subbundle given by `C^n` local
frames, for some `k ≤ n`, is `C^k` as a map into the subbundle, with the structures
`hV.fiberBundle` and `hV.vectorBundle` installed by `letI`. -/
theorem contMDiff_totalSpace_mk [Fintype ι] [ContMDiffVectorBundle n F E IB]
    {EM : Type*} [NormedAddCommGroup EM] [NormedSpace 𝕜 EM]
    {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners 𝕜 EM HM}
    {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {k : ℕ∞ω}
    (hV : HasLocalContMDiffSubbundleFrames IB n F ι V) (hk : k ≤ n) {b : M → B}
    {w : ∀ m, E (b m)}
    (hw : ContMDiff J (IB.prod 𝓘(𝕜, F)) k (fun m ↦ (⟨b m, w m⟩ : TotalSpace F E)))
    (hmem : ∀ m, w m ∈ V (b m)) :
    letI := subbundleTopology F (F' := ι → 𝕜') V
    letI := hV.fiberBundle
    letI := hV.vectorBundle
    letI := VectorBundle.restrictScalars 𝕜 𝕜' (ι → 𝕜') fun x ↦ V x
    ContMDiff J (IB.prod 𝓘(𝕜, ι → 𝕜')) k
      (fun m ↦ (⟨b m, ⟨w m, hmem m⟩⟩ : TotalSpace (ι → 𝕜') fun x ↦ V x)) :=
  fun m₀ ↦ hV.contMDiffAt_totalSpace_mk hk (hw m₀) hmem

end HasLocalContMDiffSubbundleFrames

end ContMDiffFrames

section OrthogonalProjections

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] {n : ℕ∞ω}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {E : B → Type*}
  [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- **Local frames from smooth orthogonal projections.** Let `ε` be a `C^n` family of sections of
`E`, linearly independent at every point of an open set `U₀`, and let `W y` be subspaces of the
coefficient space `ℝ^d` whose orthogonal projections are `C^n` on `U₀`. Near a point `x₀ ∈ U₀`
where `W x₀` has dimension `r`, the images of the `W y` under the synthesis maps
`c ↦ ∑ i, c i • ε i y` have a `C^n` local frame of size `r`: project a basis of `W x₀` onto the
nearby `W y` and synthesize. -/
theorem exists_isSubbundleFrameOn_map_synthesisMap {d r : ℕ} {ε : Fin d → Π x, E x}
    {U₀ : Set B} (hU₀ : IsOpen U₀) (hε : ∀ i, CMDiff[U₀] n (T% (ε i)))
    (hli : ∀ y ∈ U₀, LinearIndependent ℝ (ε · y))
    {W : B → Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    (hP : ContMDiffOn IB 𝓘(ℝ, EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) n
      (fun y ↦ (W y).starProjection) U₀) {x₀ : B} (hx₀ : x₀ ∈ U₀)
    (hr : finrank ℝ (W x₀) = r) :
    ∃ U ⊆ U₀, IsOpen U ∧ x₀ ∈ U ∧ ∃ X : Fin r → Π x, E x,
      IsSubbundleFrameOn F (fun y ↦ (W y).map (synthesisMap ℝ (ε · y))) X U ∧
      ∀ i, CMDiff[U] n (T% (X i)) := by
  let β := Module.finBasisOfFinrankEq ℝ (W x₀) hr
  set Y : B → Fin r → EuclideanSpace ℝ (Fin d) := fun y k ↦ (W y).starProjection (β k)
  have hYc : ContinuousOn Y U₀ :=
    continuousOn_pi.mpr fun k ↦ hP.continuousOn.clm_apply continuousOn_const
  have hY₀ : LinearIndependent ℝ (Y x₀) := by
    have hY : Y x₀ = fun k ↦ ((β k : W x₀) : EuclideanSpace ℝ (Fin d)) :=
      funext fun k ↦ Submodule.starProjection_eq_self_iff.mpr (β k).property
    rw [hY]
    exact β.linearIndependent.map' (W x₀).subtype (Submodule.ker_subtype _)
  -- The rank of a continuous family of projections is locally constant.
  set S := Subtype.val '' {y : U₀ | finrank ℝ (W y).starProjection.range = r}
  have hS : IsOpen S :=
    hU₀.isOpenMap_subtypeVal _ ((isLocallyConstant_finrank_range
      (p := fun y : U₀ ↦ (W y).starProjection) hP.continuousOn.domRestrict
      fun y ↦ (W y).isIdempotentElem_starProjection).isOpen_fiber _)
  -- Synthesizing `C^n` coordinates against the `C^n` sections `ε i` gives `C^n` sections.
  have hX (k : Fin r) : CMDiff[U₀] n (T% (fun y ↦ synthesisMap ℝ (ε · y) (Y y k))) := by
    intro y hy
    have hy' := hU₀.mem_nhds hy
    have hci (i : Fin d) : ContMDiffAt IB 𝓘(ℝ) n (fun y ↦ Y y k i) y :=
      ((EuclideanSpace.proj i).contMDiff.comp_contMDiffOn
        (hP.clm_apply contMDiffOn_const)).contMDiffAt hy'
    have hsec := ContMDiffAt.sum_section (s := Finset.univ) fun i _ ↦
      (hci i).smul_section ((hε i).contMDiffAt hy')
    refine (hsec.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)).contMDiffWithinAt
    simp
  obtain ⟨U, hUS, hU, hx₀U, hYU⟩ := exists_isOpen_linearIndependent_span_range_eq (hS.inter hU₀)
    (hYc.mono inter_subset_right) (fun y _ k ↦ (W y).starProjection_apply_mem _)
    (fun y hy ↦ by
      obtain ⟨⟨z, hzU⟩, hz, rfl⟩ := hy.1
      rwa [Set.mem_ofPred_eq, Submodule.range_starProjection] at hz)
    ⟨⟨⟨x₀, hx₀⟩, by rwa [Set.mem_ofPred_eq, Submodule.range_starProjection], rfl⟩, hx₀⟩ hY₀
  refine ⟨U, fun y hy ↦ (hUS hy).2, hU, hx₀U, fun k y ↦ synthesisMap ℝ (ε · y) (Y y k),
    ⟨fun k ↦ (hX k).continuousOn.mono fun y hy ↦ (hUS hy).2, fun {y} hy ↦ ?_, fun {y} hy ↦ ?_⟩,
    fun k ↦ (hX k).mono fun y hy ↦ (hUS hy).2⟩
  · exact (hYU y hy).1.map' (synthesisMap ℝ (ε · y))
      (LinearMap.ker_eq_bot.mpr ((linearIndependent_iff_injective_synthesisMap _).mp
        (hli y (hUS hy).2)))
  · rw [← (hYU y hy).2, Submodule.map_span, ← range_comp, comp_def]

end OrthogonalProjections

section Operators

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] {n : ℕ∞ω}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F] {E : B → Type*}
  [∀ x, AddCommGroup (E x)] [∀ x, Module 𝕜 (E x)] [TopologicalSpace (TotalSpace F E)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle 𝕜 F E]
  [ContMDiffVectorBundle n F E IB]

/-- **Local frames from a smooth family of operators of constant rank.** Let `e` be a
trivialization of `E` in its atlas and let `A y` be operators on the model fibre `F`, depending
`C^n` on `y` in an open subset `U₀` of the base set of `e`, all of rank `r`. Read through `e`, their
ranges are subspaces of the fibres `E y`; near every point of `U₀` these have a `C^n` local frame
of size `r`. -/
theorem _root_.Bundle.Trivialization.exists_isSubbundleFrameOn_map_symmₗ {r : ℕ}
    (e : Trivialization F (π F E)) [MemTrivializationAtlas e] {U₀ : Set B} (hU₀ : IsOpen U₀)
    (hU₀e : U₀ ⊆ e.baseSet)
    {A : B → F →L[𝕜] F} (hA : ContMDiffOn IB 𝓘(𝕜, F →L[𝕜] F) n A U₀)
    (hr : ∀ y ∈ U₀, finrank 𝕜 (A y).range = r) {x₀ : B} (hx₀ : x₀ ∈ U₀) :
    ∃ U ⊆ U₀, IsOpen U ∧ x₀ ∈ U ∧ ∃ X : Fin r → Π x, E x,
      IsSubbundleFrameOn F (fun y ↦ (A y).range.map (e.symmₗ 𝕜 y)) X U ∧
      ∀ i, CMDiff[U] n (T% (X i)) := by
  let β := Module.finBasisOfFinrankEq 𝕜 (A x₀).range (hr x₀ hx₀)
  choose u hu using fun k ↦ LinearMap.mem_range.mp (β k).property
  set Y : B → Fin r → F := fun y k ↦ A y (u k)
  have hYc : ContinuousOn Y U₀ :=
    continuousOn_pi.mpr fun k ↦ hA.continuousOn.clm_apply continuousOn_const
  have hY₀ : LinearIndependent 𝕜 (Y x₀) := by
    have hY : Y x₀ = fun k ↦ ((β k : (A x₀).range) : F) := funext hu
    rw [hY]
    exact β.linearIndependent.map' (A x₀).range.subtype (Submodule.ker_subtype _)
  obtain ⟨U, hUU₀, hU, hx₀U, hYU⟩ := exists_isOpen_linearIndependent_span_range_eq hU₀ hYc
    (fun y _ k ↦ LinearMap.mem_range_self _ _) hr hx₀ hY₀
  -- Read through `e`, a `C^n` family of vectors of `F` is a `C^n` family of sections.
  have hX (k : Fin r) : CMDiff[U₀] n (T% (fun y ↦ e.symm y (Y y k))) :=
    e.contMDiffOn_section_symm hU₀e (hA.clm_apply contMDiffOn_const)
  refine ⟨U, hUU₀, hU, hx₀U, fun k y ↦ e.symm y (Y y k),
    ⟨fun k ↦ (hX k).continuousOn.mono hUU₀, fun {y} hy ↦ ?_, fun {y} hy ↦ ?_⟩,
    fun k ↦ (hX k).mono hUU₀⟩
  · simpa [Function.comp_def, e.symmₗ_apply (hU₀e (hUU₀ hy))] using
      (hYU y hy).1.map' (e.symmₗ 𝕜 y) (LinearMap.ker_eq_bot.mpr (e.symmₗ_injective 𝕜
        (hU₀e (hUU₀ hy))))
  · rw [← (hYU y hy).2, Submodule.map_span, ← range_comp, e.coe_symmₗ (hU₀e (hUU₀ hy)),
      comp_def]

end Operators

section FibrewiseProjections

variable {𝕜 𝕜' : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜'] [CompleteSpace 𝕜']
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] {n : ℕ∞ω}
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] {E₁ : B → Type*}
  [∀ x, AddCommMonoid (E₁ x)] [∀ x, Module 𝕜 (E₁ x)] [∀ x, Module 𝕜' (E₁ x)]
  [TopologicalSpace (TotalSpace F₁ E₁)] [∀ x, TopologicalSpace (E₁ x)] [FiberBundle F₁ E₁]
  [VectorBundle 𝕜 F₁ E₁] [ContMDiffVectorBundle n F₁ E₁ IB]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂] [NormedSpace 𝕜' F₂]
  [FiniteDimensional 𝕜' F₂] {E₂ : B → Type*} [∀ x, AddCommMonoid (E₂ x)] [∀ x, Module 𝕜' (E₂ x)]
  [TopologicalSpace (TotalSpace F₂ E₂)] [∀ x, TopologicalSpace (E₂ x)] [FiberBundle F₂ E₂]
  [VectorBundle 𝕜' F₂ E₂]

/-- **Local frames from a smooth fibrewise linear map of constant rank.** Let `P x` be
`𝕜'`-linear maps from the fibres `E₁ x` of a `C^n` vector bundle to the fibres `E₂ x` of a
vector bundle over `𝕜'` with finite-dimensional model fibre `F₂`, whose ranges `V x` all have
dimension `r`, and such that `p ↦ ⟨p.proj, P p.proj p.2⟩` is a `C^n` map of total spaces. Then
`V` has `C^n` local frames of size `r`. Typical examples of `P` are fibrewise orthogonal
projections. -/
theorem hasLocalContMDiffSubbundleFrames_of_contMDiff_totalSpace_range {r : ℕ}
    {V : Π x, Submodule 𝕜' (E₂ x)} (P : Π x, E₁ x →ₗ[𝕜'] E₂ x)
    (hP : ContMDiff (IB.prod 𝓘(𝕜, F₁)) (IB.prod 𝓘(𝕜, F₂)) n
      (fun p : TotalSpace F₁ E₁ ↦ (⟨p.proj, P p.proj p.snd⟩ : TotalSpace F₂ E₂)))
    (hPV : ∀ x, LinearMap.range (P x) = V x) (hV : ∀ x, finrank 𝕜' (V x) = r) :
    HasLocalContMDiffSubbundleFrames IB n F₂ (Fin r) V := by
  -- A module over a ring is an additive group, with negation `(-1) • ·`.
  let := fun x ↦ Module.addCommMonoidToAddCommGroup 𝕜' (M := E₂ x)
  refine hasLocalContMDiffSubbundleFrames_iff.mpr fun x₀ ↦ ?_
  let e₁ := trivializationAt F₁ E₁ x₀
  let e₂ := trivializationAt F₂ E₂ x₀
  have hx₁ : x₀ ∈ e₁.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  have hx₂ : x₀ ∈ e₂.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  -- A basis of `V x₀` and preimages of it under `P x₀`.
  have : FiniteDimensional 𝕜' (E₂ x₀) := (e₂.linearEquivAt 𝕜' x₀ hx₂).symm.finiteDimensional
  let β := Module.finBasisOfFinrankEq 𝕜' (V x₀) (hV x₀)
  have hβ (k : Fin r) : (β k : E₂ x₀) ∈ LinearMap.range (P x₀) := by
    rw [hPV]
    exact (β k).property
  choose u hu using fun k ↦ LinearMap.mem_range.mp (hβ k)
  -- Apply `P` to the sections of `E₁` with constant coordinates `u k` in `e₁`.
  let Y : Fin r → Π x, E₂ x := fun k x ↦ P x (e₁.symm x (e₁ ⟨x₀, u k⟩).2)
  have hY (k : Fin r) : CMDiff[e₁.baseSet] n (T% (Y k)) :=
    hP.comp_contMDiffOn (e₁.contMDiffOn_section_symm subset_rfl contMDiffOn_const)
  -- Read through `e₂`, the frame stays a basis of `V` near `x₀`.
  let L := fun x ↦ e₂.linearMapAt 𝕜' x
  have hL {x : B} (hx : x ∈ e₂.baseSet) : Function.Injective (L x) := by
    simp only [L, e₂.linearMapAt_def_of_mem hx, LinearEquiv.coe_toLinearMap]
    exact (e₂.linearEquivAt 𝕜' x hx).injective
  let T : B → Fin r → F₂ := fun x k ↦ L x (Y k x)
  have hT : ContinuousOn T (e₁.baseSet ∩ e₂.baseSet) := by
    refine continuousOn_pi.mpr fun k ↦ ?_
    refine (continuous_snd.comp_continuousOn ((e₂.continuousOn).comp
      ((hY k).continuousOn.mono inter_subset_left) fun x hx ↦ e₂.mem_source.mpr hx.2)).congr
      fun x hx ↦ ?_
    simp [T, L, e₂.coe_linearMapAt_of_mem hx.2]
  have hT₀ : LinearIndependent 𝕜' (T x₀) := by
    have : T x₀ = (L x₀ ∘ₗ (V x₀).subtype) ∘ β :=
      funext fun k ↦ by simp [T, Y, e₁.symm_apply_apply_mk hx₁, hu]
    rw [this]
    exact β.linearIndependent.map' _
      (LinearMap.ker_eq_bot.mpr ((hL hx₂).comp Subtype.val_injective))
  obtain ⟨U, hUU₀, hU, hx₀U, hTU⟩ := exists_isOpen_linearIndependent_span_range_eq
    (e₁.open_baseSet.inter e₂.open_baseSet) hT (W := fun x ↦ (V x).map (L x))
    (fun x _ k ↦ Submodule.mem_map_of_mem (hPV x ▸ LinearMap.mem_range_self _ _))
    (fun x hx ↦ by
      rw [← hV x]
      exact (Submodule.equivMapOfInjective _ (hL hx.2) _).finrank_eq.symm) ⟨hx₁, hx₂⟩ hT₀
  have hUe : U ⊆ e₁.baseSet := hUU₀.trans inter_subset_left
  refine ⟨U, hU, hx₀U, Y, ⟨fun k ↦ ((hY k).mono hUe).continuousOn,
    fun {x} hx ↦ (hTU x hx).1.of_comp (L x), fun {x} hx ↦ ?_⟩, fun k ↦ (hY k).mono hUe⟩
  apply Submodule.map_injective_of_injective (hL (hUU₀ hx).2)
  rw [Submodule.map_span, ← range_comp]
  exact (hTU x hx).2

end FibrewiseProjections

section SubbundleInclusion

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {EB' : Type*} [NormedAddCommGroup EB'] [NormedSpace 𝕜 EB']
  {HB' : Type*} [TopologicalSpace HB'] {IB' : ModelWithCorners 𝕜 EB' HB'}
  {B' : Type*} [TopologicalSpace B'] [ChartedSpace HB' B']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  {E : B → Type*} [∀ x, AddCommMonoid (E x)] [∀ x, Module 𝕜 (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle F E] [VectorBundle 𝕜 F E]
  {n : ℕ∞ω} [ContMDiffVectorBundle n F E IB]

omit [CompleteSpace 𝕜] in
/-- For a fixed vector `w : F'`, reading `x ↦ (f x, eV.symm x w)` in the ambient trivialization `eE`
at `f x₀` gives a `C^n` map on `eV.baseSet ∩ f ⁻¹' eE.baseSet`. -/
private theorem contMDiffOn_subbundleCoord_apply
    {f : B' → B} {V : Π x : B', Submodule 𝕜 (E (f x))}
    [TopologicalSpace (TotalSpace F' (fun x ↦ V x))] [FiberBundle F' (fun x ↦ V x)]
    [VectorBundle 𝕜 F' (fun x ↦ V x)] [ContMDiffVectorBundle n F' (fun x ↦ V x) IB']
    (hinc : ContMDiff (IB'.prod 𝓘(𝕜, F')) (IB.prod 𝓘(𝕜, F)) n
      (fun p : TotalSpace F' (fun x ↦ V x) ↦ (⟨f p.proj, p.snd⟩ : TotalSpace F E)))
    (x₀ : B') (w : F') :
    let eV := trivializationAt F' (fun x ↦ V x) x₀
    let eE := trivializationAt F E (f x₀)
    ContMDiffOn IB' 𝓘(𝕜, F) n
      (fun x ↦ (eE ⟨f x, ((eV.symm x w : V x) : E (f x))⟩).2)
      (eV.baseSet ∩ f ⁻¹' eE.baseSet) := by
  intro eV eE x hx
  have hxV : (x, w) ∈ eV.target := eV.mem_target.mpr hx.1
  have hsecV : ContMDiffAt IB' (IB'.prod 𝓘(𝕜, F')) n
      (fun y ↦ (⟨y, eV.symm y w⟩ : TotalSpace F' (fun x ↦ V x))) x := by
    have hsymm := (eV.contMDiffOn_symm (IB := IB') (n := n)).contMDiffAt
      (eV.open_target.mem_nhds hxV)
    refine (hsymm.comp x (contMDiffAt_id.prodMk contMDiffAt_const)).congr_of_eventuallyEq ?_
    filter_upwards [eV.open_baseSet.mem_nhds hx.1] with y hy
    exact eV.mk_symm hy w
  have hincAt : ContMDiffAt IB' (IB.prod 𝓘(𝕜, F)) n
      (fun y ↦ (⟨f y, ((eV.symm y w : V y) : E (f y))⟩ : TotalSpace F E)) x :=
    (hinc _).comp x hsecV
  have hxE : (⟨f x, ((eV.symm x w : V x) : E (f x))⟩ : TotalSpace F E) ∈ eE.source :=
    eE.mem_source.mpr hx.2
  exact (((eE.contMDiffOn (IB := IB) (n := n)).contMDiffAt
    (eE.open_source.mem_nhds hxE) |>.comp x hincAt).snd).contMDiffWithinAt

/-- Expressing a `C^n` fibrewise subspace inclusion `V x ⊆ E (f x)` in the preferred bundle
trivializations at `x₀` and `f x₀` yields a `C^n` family of continuous linear maps `F' →L[𝕜] F` on
the overlap of their base sets, injective at `x₀`. -/
private theorem exists_contMDiffOn_subbundleCoord [FiniteDimensional 𝕜 F']
    {f : B' → B} {V : Π x : B', Submodule 𝕜 (E (f x))}
    [TopologicalSpace (TotalSpace F' (fun x ↦ V x))] [FiberBundle F' (fun x ↦ V x)]
    [VectorBundle 𝕜 F' (fun x ↦ V x)] [ContMDiffVectorBundle n F' (fun x ↦ V x) IB']
    (hinc : ContMDiff (IB'.prod 𝓘(𝕜, F')) (IB.prod 𝓘(𝕜, F)) n
      (fun p : TotalSpace F' (fun x ↦ V x) ↦ (⟨f p.proj, p.snd⟩ : TotalSpace F E)))
    (x₀ : B') :
    let eV := trivializationAt F' (fun x ↦ V x) x₀
    let eE := trivializationAt F E (f x₀)
    ∃ A : B' → F' →L[𝕜] F,
      ContMDiffOn IB' 𝓘(𝕜, F' →L[𝕜] F) n A (eV.baseSet ∩ f ⁻¹' eE.baseSet) ∧
      (∀ x ∈ eV.baseSet ∩ f ⁻¹' eE.baseSet, ∀ w : F',
        (eE ⟨f x, ((eV.symm x w : V x) : E (f x))⟩).2 = A x w) ∧
      Injective (A x₀) := by
  intro eV eE
  let U : Set B' := eV.baseSet ∩ f ⁻¹' eE.baseSet
  let subL (x : B') : V x →L[𝕜] E (f x) :=
    { toLinearMap := (V x).subtype, cont := continuous_subtypeVal }
  let A : B' → F' →L[𝕜] F := fun x ↦
    ContinuousLinearMap.inCoordinates F' (fun x ↦ V x) F E x₀ x (f x₀) (f x) (subL x)
  have hAeq : ∀ x ∈ U, ∀ w : F', (eE ⟨f x, ((eV.symm x w : V x) : E (f x))⟩).2 = A x w := by
    intro x hx w
    simp only [A, ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply, subL,
      Trivialization.continuousLinearMapAt_apply_of_mem (R := 𝕜) _ hx.2,
      (trivializationAt F' (fun x ↦ V x) x₀).symmL_apply hx.1, eE, eV]
    rfl
  refine ⟨A, fun x hx ↦ contMDiffWithinAt_clm_apply.mpr fun w ↦
    ((contMDiffOn_subbundleCoord_apply hinc x₀ w).congr fun y hy ↦ (hAeq y hy w).symm) x hx,
    hAeq, ?_⟩
  have hx₀V : x₀ ∈ eV.baseSet := FiberBundle.mem_baseSet_trivializationAt F' (fun x ↦ V x) x₀
  have hx₀E : f x₀ ∈ eE.baseSet := FiberBundle.mem_baseSet_trivializationAt F E (f x₀)
  dsimp only [A]
  rw [ContinuousLinearMap.inCoordinates_eq hx₀V hx₀E]
  exact (eE.continuousLinearEquivAt 𝕜 (f x₀) hx₀E).injective.comp
    (Subtype.val_injective.comp (eV.continuousLinearEquivAt 𝕜 x₀ hx₀V).symm.injective)

omit [CompleteSpace 𝕜] [ChartedSpace HB' B'] [VectorBundle 𝕜 F E]
  [ContMDiffVectorBundle n F E IB] in
/-- Over `eV.source ∩ proj ⁻¹' (f ⁻¹' W)`, composing `eV`, `Prod.map f inl₀`,
`fiberwiseLinearPartialDiffeomorph L hW hL hL_inv`, and `eE.symm` recovers the canonical lift
`q ↦ (f q.proj, ↑q.2)` whenever `L y (inl₀ w) = A (r y) w` on `W`. -/
private theorem symm_fiberwiseLinearPartialDiffeomorph_subbundle_eventuallyEq [CompleteSpace F]
    {f : B' → B} {V : Π x : B', Submodule 𝕜 (E (f x))}
    [TopologicalSpace (TotalSpace F' (fun x ↦ V x))] [∀ x, TopologicalSpace (V x)]
    [FiberBundle F' (fun x ↦ V x)]
    {p : TotalSpace F' (fun x ↦ V x)} (hf_cont : Continuous f)
    {r : B → B'} {W : Set B} (hW : IsOpen W) (hfpW : f p.proj ∈ W)
    (hWE : ∀ y ∈ W, y ∈ (trivializationAt F E (f p.proj)).baseSet)
    (hrW : ∀ q : B', f q ∈ W → r (f q) = q)
    {A : B' → F' →L[𝕜] F}
    (hAeq : ∀ x ∈ (trivializationAt F' (fun x ↦ V x) p.proj).baseSet ∩
        f ⁻¹' (trivializationAt F E (f p.proj)).baseSet, ∀ w : F',
      (trivializationAt F E (f p.proj)
        ⟨f x, (((trivializationAt F' (fun x ↦ V x) p.proj).symm x w : V x) : E (f x))⟩).2 =
        A x w)
    {inl₀ : F' → F} {L : B → F →L[𝕜] F}
    (hL : ContMDiffOn IB 𝓘(𝕜, F →L[𝕜] F) n L W)
    (hL_inv : ∀ y ∈ W, (L y).IsInvertible)
    (hL_inl : ∀ y ∈ W, ∀ w : F', L y (inl₀ w) = A (r y) w) :
    let eV := trivializationAt F' (fun x ↦ V x) p.proj
    let eE := trivializationAt F E (f p.proj)
    let Φ := fiberwiseLinearPartialDiffeomorph L hW hL hL_inv
    (⇑eE.toOpenPartialHomeomorph.symm ∘ ⇑Φ ∘ Prod.map f inl₀) ∘ ⇑eV =ᶠ[𝓝 p]
      fun q : TotalSpace F' (fun x ↦ V x) ↦ (⟨f q.proj, q.snd⟩ : TotalSpace F E) := by
  intro eV eE Φ
  have hp_eV : p ∈ eV.source :=
    eV.mem_source.mpr (FiberBundle.mem_baseSet_trivializationAt F' (fun x ↦ V x) p.proj)
  have hmem : eV.source ∩ (fun q : TotalSpace F' (fun x ↦ V x) ↦ f q.proj) ⁻¹' W ∈ 𝓝 p :=
    (eV.open_source.inter (hW.preimage (hf_cont.comp (FiberBundle.continuous_proj F' _)))).mem_nhds
      ⟨hp_eV, hfpW⟩
  filter_upwards [hmem] with q ⟨hqV, hfqW⟩
  have hq_base : q.proj ∈ eV.baseSet := eV.mem_source.mp hqV
  have hfq_base : f q.proj ∈ eE.baseSet := hWE _ hfqW
  dsimp only [Function.comp_apply, Prod.map]
  have hΦq : Φ (f (eV q).1, inl₀ (eV q).2) = (f q.proj, A q.proj (eV q).2) := by
    rw [eV.coe_fst' hq_base, fiberwiseLinearPartialDiffeomorph_apply, hL_inl _ hfqW,
      hrW q.proj hfqW]
  rw [hΦq, ← hAeq q.proj ⟨hq_base, hfq_base⟩ (eV q).2, eV.symm_apply_apply_mk hq_base q.snd]
  let zE : TotalSpace F E := ⟨f q.proj, q.snd⟩
  rw [show (f q.proj, (eE zE).2) = eE zE from Prod.ext (eE.coe_fst' (x := zE) hfq_base).symm rfl]
  exact eE.toOpenPartialHomeomorph.left_inv (eE.mem_source.mpr hfq_base)

/-- Core normal-form construction for a `C^n` subbundle inclusion along a map `f : B' → B` admitting
a local `C^n` retraction near `f p.proj`. -/
private theorem exists_isImmersionAtOfComplement_subbundle_of_retraction
    [FiniteDimensional 𝕜 F] [FiniteDimensional 𝕜 F'] [IsManifold IB n B] [IsManifold IB' n B']
    {P : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P]
    {f : B' → B} {V : Π x : B', Submodule 𝕜 (E (f x))}
    [TopologicalSpace (TotalSpace F' (fun x ↦ V x))] [FiberBundle F' (fun x ↦ V x)]
    [VectorBundle 𝕜 F' (fun x ↦ V x)] [ContMDiffVectorBundle n F' (fun x ↦ V x) IB']
    {p : TotalSpace F' (fun x ↦ V x)}
    (hf : IsImmersionAtOfComplement P IB' IB n f p.proj) (hf_cont : Continuous f)
    {Vr : Set B} (hVr : IsOpen Vr) (hfp : f p.proj ∈ Vr)
    {r : B → B'} (hr : ContMDiffOn IB IB' n r Vr) (hr_inv : ∀ x, f x ∈ Vr → r (f x) = x)
    (hinc : ContMDiff (IB'.prod 𝓘(𝕜, F')) (IB.prod 𝓘(𝕜, F)) n
      (fun q : TotalSpace F' (fun x ↦ V x) ↦ (⟨f q.proj, q.snd⟩ : TotalSpace F E))) :
    ∃ (Q : Submodule 𝕜 F) (_ : Nonempty ((F' × Q) ≃L[𝕜] F)),
      IsImmersionAtOfComplement (P × Q) (IB'.prod 𝓘(𝕜, F')) (IB.prod 𝓘(𝕜, F)) n
        (fun q : TotalSpace F' (fun x ↦ V x) ↦ (⟨f q.proj, q.snd⟩ : TotalSpace F E)) p := by
  have : CompleteSpace F := FiniteDimensional.completeSpace 𝕜 F
  let eV := trivializationAt F' (fun x ↦ V x) p.proj
  let eE := trivializationAt F E (f p.proj)
  have hx₀V : p.proj ∈ eV.baseSet := FiberBundle.mem_baseSet_trivializationAt F' (fun x ↦ V x) _
  have hx₀E : f p.proj ∈ eE.baseSet := FiberBundle.mem_baseSet_trivializationAt F E _
  obtain ⟨A, hAU, hAeq, hAinj⟩ := exists_contMDiffOn_subbundleCoord hinc p.proj
  -- Pull `A` back along the local retraction `r` to obtain a `C^n` operator family on `B`.
  let W₀ : Set B := (Vr ∩ r ⁻¹' (eV.baseSet ∩ f ⁻¹' eE.baseSet)) ∩ eE.baseSet
  have hW₀ : IsOpen W₀ :=
    (hr.continuousOn.isOpen_inter_preimage hVr
      (eV.open_baseSet.inter (eE.open_baseSet.preimage hf_cont))).inter eE.open_baseSet
  have hfx₀W₀ : f p.proj ∈ W₀ :=
    ⟨⟨hfp, by rw [mem_preimage, hr_inv p.proj hfp]; exact ⟨hx₀V, hx₀E⟩⟩, hx₀E⟩
  have hAr : ContMDiffOn IB 𝓘(𝕜, F' →L[𝕜] F) n (fun y ↦ A (r y)) W₀ :=
    hAU.comp (hr.mono fun _ hy ↦ hy.1.1) fun _ hy ↦ hy.1.2
  obtain ⟨Q, _, VQ, hVQ, hfx₀VQ, hInv0⟩ :=
    (hAr.continuousOn.continuousAt (hW₀.mem_nhds hfx₀W₀)).exists_isInvertible_coprod_subtypeL
      (by rw [hr_inv p.proj hfp]; exact .of_injective_of_finiteDimensional hAinj)
  have hW : IsOpen (VQ ∩ W₀) := hVQ.inter hW₀
  have hfx₀W : f p.proj ∈ VQ ∩ W₀ := ⟨hfx₀VQ, hfx₀W₀⟩
  have hInv : ∀ y ∈ VQ ∩ W₀, ((A (r y)).coprod Q.subtypeL).IsInvertible := fun y hy ↦ hInv0 y hy.1
  obtain ⟨e₀, _⟩ := hInv (f p.proj) hfx₀W
  refine ⟨Q, ⟨e₀⟩, ?_⟩
  let L : B → F →L[𝕜] F := fun y ↦ ((A (r y)).coprod Q.subtypeL) ∘L (e₀.symm : F →L[𝕜] F' × Q)
  have hL : ContMDiffOn IB 𝓘(𝕜, F →L[𝕜] F) n L (VQ ∩ W₀) :=
    ((hAr.mono inter_subset_right).clm_coprod contMDiffOn_const).clm_comp contMDiffOn_const
  have hL_inv : ∀ y ∈ VQ ∩ W₀, (L y).IsInvertible :=
    fun y hy ↦ ContinuousLinearMap.isInvertible_comp_equiv.mpr (hInv y hy)
  let Φ := fiberwiseLinearPartialDiffeomorph L hW hL hL_inv
  let inl₀ : F' → F := fun w ↦ e₀ (w, 0)
  have hpV : eV p = (p.proj, (eV p).2) := Prod.ext (eV.coe_fst' hx₀V) rfl
  have hprod : IsImmersionAtOfComplement (P × Q) (IB'.prod 𝓘(𝕜, F')) (IB.prod 𝓘(𝕜, F)) n
      (Prod.map f inl₀) (eV p) :=
    hpV ▸ hf.prodMap (IsImmersionAtOfComplement.mk_of_continuousAt_of_extChartAt
      (e₀.continuous.comp (ContinuousLinearMap.inl 𝕜 F' Q).continuous).continuousAt
      e₀ fun _ _ ↦ rfl)
  have hΦ : IsLocalDiffeomorphAt (IB.prod 𝓘(𝕜, F)) (IB.prod 𝓘(𝕜, F)) n Φ
      (Prod.map f inl₀ (eV p)) :=
    PartialDiffeomorph.isLocalDiffeomorphAt (IB.prod 𝓘(𝕜, F)) (IB.prod 𝓘(𝕜, F)) n Φ
      (by simp [Φ, eV.coe_fst' hx₀V, hfx₀W])
  have heEsymm : IsLocalDiffeomorphAt (IB.prod 𝓘(𝕜, F)) (IB.prod 𝓘(𝕜, F)) n
      eE.toOpenPartialHomeomorph.symm (Φ (Prod.map f inl₀ (eV p))) :=
    eE.isLocalDiffeomorphAt_symm (eE.mem_target.mpr (by simp [Φ, eV.coe_fst' hx₀V, hx₀E]))
  exact (isImmersionAtOfComplement_comp_isLocalDiffeomorphAt
    (eV.isLocalDiffeomorphAt (eV.mem_source.mpr hx₀V))
    (isImmersionAtOfComplement_isLocalDiffeomorphAt_comp heEsymm
      (isImmersionAtOfComplement_isLocalDiffeomorphAt_comp hΦ hprod))).congr_of_eventuallyEq
    (symm_fiberwiseLinearPartialDiffeomorph_subbundle_eventuallyEq hf_cont hW hfx₀W
      (fun _ hy ↦ hy.2.2) (fun q hfq ↦ hr_inv q hfq.2.1.1) hAeq hL hL_inv fun _ _ _ ↦ by
        simp [L, inl₀])

omit [VectorBundle 𝕜 F E] [ContMDiffVectorBundle n F E IB] in
private theorem isImmersion_of_forall_exists_complement [FiniteDimensional 𝕜 F]
    {P : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P]
    {f : B' → B} {V : Π x : B', Submodule 𝕜 (E (f x))}
    [TopologicalSpace (TotalSpace F' (fun x ↦ V x))] [∀ x, TopologicalSpace (V x)]
    [FiberBundle F' (fun x ↦ V x)]
    (h : ∀ p : TotalSpace F' (fun x ↦ V x),
      ∃ (Q : Submodule 𝕜 F) (_ : Nonempty ((F' × Q) ≃L[𝕜] F)),
        IsImmersionAtOfComplement (P × Q) (IB'.prod 𝓘(𝕜, F')) (IB.prod 𝓘(𝕜, F)) n
          (fun q : TotalSpace F' (fun x ↦ V x) ↦ (⟨f q.proj, q.snd⟩ : TotalSpace F E)) p) :
    IsImmersion (IB'.prod 𝓘(𝕜, F')) (IB.prod 𝓘(𝕜, F)) n
      (fun q : TotalSpace F' (fun x ↦ V x) ↦ (⟨f q.proj, q.snd⟩ : TotalSpace F E)) := by
  rcases isEmpty_or_nonempty (TotalSpace F' (fun x ↦ V x)) with _ | ⟨⟨p₀⟩⟩
  · exact IsImmersionOfComplement.isImmersion (F := PUnit.{1}) fun p ↦ isEmptyElim p
  obtain ⟨Q₀, ⟨e₀⟩, _⟩ := h p₀
  refine IsImmersionOfComplement.isImmersion (F := P × Q₀) fun p ↦ ?_
  obtain ⟨Q, ⟨e⟩, hp⟩ := h p
  obtain ⟨eQ⟩ := nonempty_continuousLinearEquiv_of_prod_continuousLinearEquiv e e₀
  exact hp.trans_F (ContinuousLinearEquiv.prodCongr (.refl 𝕜 P) eQ)

section SameBase

variable [FiniteDimensional 𝕜 F] [FiniteDimensional 𝕜 F'] [IsManifold IB n B]
  {V : Π x : B, Submodule 𝕜 (E x)}
  [TopologicalSpace (TotalSpace F' (fun x ↦ V x))] [FiberBundle F' (fun x ↦ V x)]
  [VectorBundle 𝕜 F' (fun x ↦ V x)] [ContMDiffVectorBundle n F' (fun x ↦ V x) IB]

/-- If `V` is a `C^n` vector subbundle of `E` over `B` whose canonical inclusion into
`TotalSpace F E` is `C^n`, that inclusion is a `C^n` immersion at every point. Neither `B` nor its
model need be boundaryless or finite-dimensional. -/
theorem isImmersionAt_totalSpace_subbundle
    (hinc : ContMDiff (IB.prod 𝓘(𝕜, F')) (IB.prod 𝓘(𝕜, F)) n
      (fun p : TotalSpace F' (fun x ↦ V x) ↦ (⟨p.proj, p.snd⟩ : TotalSpace F E)))
    (p : TotalSpace F' (fun x ↦ V x)) :
    IsImmersionAt (IB.prod 𝓘(𝕜, F')) (IB.prod 𝓘(𝕜, F)) n
      (fun q : TotalSpace F' (fun x ↦ V x) ↦ (⟨q.proj, q.snd⟩ : TotalSpace F E)) p := by
  obtain ⟨Q, _, h⟩ := exists_isImmersionAtOfComplement_subbundle_of_retraction
    (P := PUnit.{1}) (f := fun x ↦ x) (V := V) (IsImmersionOfComplement.id p.proj) continuous_id
    isOpen_univ (mem_univ _) contMDiffOn_id (fun _ _ ↦ rfl) hinc
  exact h.isImmersionAt

/-- If `V` is a `C^n` vector subbundle of `E` over `B` whose canonical inclusion into
`TotalSpace F E` is `C^n`, that inclusion is a `C^n` immersion. Neither `B` nor its model need be
boundaryless or finite-dimensional. -/
theorem isImmersion_totalSpace_subbundle
    (hinc : ContMDiff (IB.prod 𝓘(𝕜, F')) (IB.prod 𝓘(𝕜, F)) n
      (fun p : TotalSpace F' (fun x ↦ V x) ↦ (⟨p.proj, p.snd⟩ : TotalSpace F E))) :
    IsImmersion (IB.prod 𝓘(𝕜, F')) (IB.prod 𝓘(𝕜, F)) n
      (fun q : TotalSpace F' (fun x ↦ V x) ↦ (⟨q.proj, q.snd⟩ : TotalSpace F E)) :=
  isImmersion_of_forall_exists_complement (P := PUnit.{1}) (f := fun x ↦ x) (V := V) fun p ↦
    exists_isImmersionAtOfComplement_subbundle_of_retraction (IsImmersionOfComplement.id p.proj)
      continuous_id isOpen_univ (mem_univ _) contMDiffOn_id (fun _ _ ↦ rfl) hinc

end SameBase

/-- With the subspace topology `subbundleTopology`, a `C^n` vector subbundle `V` of `E` over `B`
whose canonical inclusion into `TotalSpace F E` is `C^n` is `C^n`-smoothly embedded in
`TotalSpace F E`. -/
theorem isSmoothEmbedding_totalSpace_subbundle [FiniteDimensional 𝕜 F] [FiniteDimensional 𝕜 F']
    [IsManifold IB n B] {V : Π x : B, Submodule 𝕜 (E x)}
    [letI := subbundleTopology F (F' := F') V; FiberBundle F' (fun x ↦ V x)]
    [letI := subbundleTopology F (F' := F') V; VectorBundle 𝕜 F' (fun x ↦ V x)]
    [letI := subbundleTopology F (F' := F') V; ContMDiffVectorBundle n F' (fun x ↦ V x) IB]
    (hinc :
      letI := subbundleTopology F (F' := F') V
      ContMDiff (IB.prod 𝓘(𝕜, F')) (IB.prod 𝓘(𝕜, F)) n
        (fun p : TotalSpace F' (fun x ↦ V x) ↦ (⟨p.proj, p.snd⟩ : TotalSpace F E))) :
    letI := subbundleTopology F (F' := F') V
    IsSmoothEmbedding (IB.prod 𝓘(𝕜, F')) (IB.prod 𝓘(𝕜, F)) n
      (fun q : TotalSpace F' (fun x ↦ V x) ↦ (⟨q.proj, q.snd⟩ : TotalSpace F E)) := by
  let := subbundleTopology F (F' := F') V
  exact ⟨isImmersion_totalSpace_subbundle hinc, isEmbedding_totalSpace_subbundle F F' V⟩

section AlongEmbedding

variable [FiniteDimensional 𝕜 F] [FiniteDimensional 𝕜 F'] [IsManifold IB n B]
  [IsManifold IB' n B'] [IB'.Boundaryless]

/-- Along a topological embedding `f : B' → B` of a boundaryless manifold `B'` that is a `C^n`
immersion at `p.proj`, a `C^n` vector subbundle `V` of `f *ᵖ E` whose canonical inclusion into
`TotalSpace F E` is `C^n` is a `C^n` immersion at `p`. The ambient manifold `B` need not be
boundaryless. -/
theorem isImmersionAt_lift_totalSpace_subbundle {f : B' → B}
    {V : Π x : B', Submodule 𝕜 (E (f x))}
    [TopologicalSpace (TotalSpace F' (fun x ↦ V x))] [FiberBundle F' (fun x ↦ V x)]
    [VectorBundle 𝕜 F' (fun x ↦ V x)] [ContMDiffVectorBundle n F' (fun x ↦ V x) IB']
    {p : TotalSpace F' (fun x ↦ V x)}
    (hf_imm : IsImmersionAt IB' IB n f p.proj) (hf_emb : IsEmbedding f)
    (hinc : ContMDiff (IB'.prod 𝓘(𝕜, F')) (IB.prod 𝓘(𝕜, F)) n
      (fun q : TotalSpace F' (fun x ↦ V x) ↦ (⟨f q.proj, q.snd⟩ : TotalSpace F E))) :
    IsImmersionAt (IB'.prod 𝓘(𝕜, F')) (IB.prod 𝓘(𝕜, F)) n
      (fun q : TotalSpace F' (fun x ↦ V x) ↦ (⟨f q.proj, q.snd⟩ : TotalSpace F E)) p := by
  obtain ⟨Vr, hVr, hfp, r, hr, hr_inv⟩ := hf_imm.exists_contMDiffOn_retraction hf_emb
  obtain ⟨Q, _, h⟩ := exists_isImmersionAtOfComplement_subbundle_of_retraction
    hf_imm.isImmersionAtOfComplement_complement hf_emb.continuous hVr hfp hr hr_inv hinc
  exact h.isImmersionAt

/-- Along a `C^n` smooth embedding `f : B' → B` of a boundaryless manifold `B'`, a `C^n` vector
subbundle `V` of `f *ᵖ E` whose canonical inclusion into `TotalSpace F E` is `C^n` is a `C^n`
immersion into `TotalSpace F E`. The ambient manifold `B` need not be boundaryless. -/
theorem isImmersion_lift_totalSpace_subbundle {f : B' → B}
    {V : Π x : B', Submodule 𝕜 (E (f x))}
    [TopologicalSpace (TotalSpace F' (fun x ↦ V x))] [FiberBundle F' (fun x ↦ V x)]
    [VectorBundle 𝕜 F' (fun x ↦ V x)] [ContMDiffVectorBundle n F' (fun x ↦ V x) IB']
    (hf : IsSmoothEmbedding IB' IB n f)
    (hinc : ContMDiff (IB'.prod 𝓘(𝕜, F')) (IB.prod 𝓘(𝕜, F)) n
      (fun q : TotalSpace F' (fun x ↦ V x) ↦ (⟨f q.proj, q.snd⟩ : TotalSpace F E))) :
    IsImmersion (IB'.prod 𝓘(𝕜, F')) (IB.prod 𝓘(𝕜, F)) n
      (fun q : TotalSpace F' (fun x ↦ V x) ↦ (⟨f q.proj, q.snd⟩ : TotalSpace F E)) :=
  isImmersion_of_forall_exists_complement (P := hf.isImmersion.complement) (f := f) (V := V)
    fun p ↦ by
      let hfc := hf.isImmersion.isImmersionOfComplement_complement p.proj
      obtain ⟨Vr, hVr, hfp, r, hr, hr_inv⟩ :=
        hfc.isImmersionAt.exists_contMDiffOn_retraction hf.isEmbedding
      exact exists_isImmersionAtOfComplement_subbundle_of_retraction hfc
        hf.isEmbedding.continuous hVr hfp hr hr_inv hinc

/-- Along a `C^n` smooth embedding `f : B' → B` of a boundaryless manifold `B'`, a `C^n` vector
subbundle `V` over `B'` whose canonical inclusion `(x, v) ↦ (f x, v)` into `TotalSpace F E` is
`C^n` and a topological embedding is `C^n`-smoothly embedded in `TotalSpace F E`. -/
theorem isSmoothEmbedding_lift_totalSpace_subbundle {f : B' → B}
    {V : Π x : B', Submodule 𝕜 (E (f x))}
    [TopologicalSpace (TotalSpace F' (fun x ↦ V x))] [FiberBundle F' (fun x ↦ V x)]
    [VectorBundle 𝕜 F' (fun x ↦ V x)] [ContMDiffVectorBundle n F' (fun x ↦ V x) IB']
    (hf : IsSmoothEmbedding IB' IB n f)
    (hemb : IsEmbedding
      (fun q : TotalSpace F' (fun x ↦ V x) ↦ (⟨f q.proj, q.snd⟩ : TotalSpace F E)))
    (hinc : ContMDiff (IB'.prod 𝓘(𝕜, F')) (IB.prod 𝓘(𝕜, F)) n
      (fun p : TotalSpace F' (fun x ↦ V x) ↦ (⟨f p.proj, p.snd⟩ : TotalSpace F E))) :
    IsSmoothEmbedding (IB'.prod 𝓘(𝕜, F')) (IB.prod 𝓘(𝕜, F)) n
      (fun q : TotalSpace F' (fun x ↦ V x) ↦ (⟨f q.proj, q.snd⟩ : TotalSpace F E)) :=
  ⟨isImmersion_lift_totalSpace_subbundle hf hinc, hemb⟩

end AlongEmbedding

end SubbundleInclusion

end TauCeti
