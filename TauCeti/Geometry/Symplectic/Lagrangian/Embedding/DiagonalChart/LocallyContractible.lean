/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.LocallyContractible
public import TauCeti.Geometry.Diffeomorphism.FixingSubgroup.CompactSupport
public import TauCeti.Geometry.Diffeomorphism.Group
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.DiagonalChart.WeakWhitney
import TauCeti.Geometry.Diffeomorphism.FixingSubgroup.InductiveLimit
import TauCeti.Geometry.Manifold.VectorBundle.FiberScaling
import TauCeti.Topology.Algebra.Group.Basic
import TauCeti.Topology.Algebra.Group.LocallyContractible

/-!
# Local contractibility of the symplectomorphism group

Let `M` be a manifold with a two-form `σ`, and let `φ : U ≃ V` be a Weinstein chart of the
diagonal: a chart from an open neighbourhood of the diagonal of `M × M` to an open neighbourhood of
the zero section of `T*M`, sending `(x, x)` to the zero covector at `x` and pulling `ω = -dλ` back
to `pr₂^* σ - pr₁^* σ`. Let `K ⊆ M` be compact; `M` itself need not be. This file studies the group
of the diffeomorphisms preserving `σ` and equal to the identity outside `K`, with the weak Whitney
topology.

Through the chart `Diffeomorph.diagonalChart` and its inverse `Diffeomorph.diagonalChartSymm`, an
element `g` of this group near the identity is read as a closed one-form `θ_g` vanishing outside
`K`. The multiples `t θ_g`, `t ∈ [0, 1]`, are closed and vanish outside `K`, so their inverse charts
preserve `σ` (`Diffeomorph.mpullback_eq_iff_isClosed_of_symm_section_eq_graph`) and are the identity
outside `K`, and `t ↦ Diffeomorph.diagonalChartSymm φ (t θ_g)` joins the identity to `g`,
continuously in `(t, g)` (`Diffeomorph.eventually_continuousWithinAt_diagonalChart_of_isCompact`,
`Diffeomorph.eventually_continuousWithinAt_diagonalChartSymm_of_isCompact`); the multiples are taken
by fibre scaling of `T*M` (`TauCeti.vectorBundleFiberSMul`). Choosing the neighbourhood of the
identity so that these paths stay in it, every neighbourhood of the identity contains a contractible
one. By translation, the group of symplectomorphisms supported in `K` is strongly locally
contractible, and in particular locally path-connected.

For compact `M` and `K = M` this is the whole symplectomorphism group `Symp(M, σ)`.

## Main results

* `Diffeomorph.exists_subset_mem_nhds_contractibleSpace_diffeomorphStabilizer`: every
  neighbourhood of the identity in the group of diffeomorphisms preserving `σ` and equal to the
  identity outside a compact set contains a contractible neighbourhood of the identity.
* `SmoothTwoForm.IsSymplectic.stronglyLocallyContractibleSpace_diffeomorphStabilizer_subgroupOf`:
  the symplectomorphisms equal to the identity outside a compact set form a strongly locally
  contractible group.
* `TauCeti.SmoothTwoForm.IsSymplectic.stronglyLocallyContractibleSpace_diffeomorphStabilizer`: the
  symplectomorphism group of a compact symplectic manifold is strongly locally contractible.

## References

* A. Weinstein, *Symplectic manifolds and their Lagrangian submanifolds*, Advances in Mathematics
  6 (1971), 329–346 (local contractibility of the symplectomorphism group through the chart of the
  diagonal).
-/

public section

noncomputable section

open Bundle Filter Set TopologicalSpace TauCeti
open scoped Manifold ContDiff Topology TauCeti.ManifoldWeakWhitney TauCeti.DiffeomorphWeakWhitney
  TauCeti.FixingSubgroupWeakWhitney

namespace Diffeomorph

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {U : Opens (M × M)} {V : Opens (CotangentBundle I M)}
  (φ : U ≃ₘ⟮I.prod I, I.prod 𝓘(ℝ, E →L[ℝ] ℝ)⟯ V)

/-! ### Contractible neighbourhoods of the identity among form-preserving diffeomorphisms -/

variable {σ : SmoothTwoForm I M}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
/-- If the image under `φ⁻¹` of the graph `S` of a closed one-form is the graph of `h`, then `h`
preserves `σ`. -/
private theorem mem_diffeomorphStabilizer_of_symm_eq_graph
    (hφσ : SmoothForm.mpullback φ φ.contMDiff
        (SmoothForm.mpullback (Subtype.val : V → CotangentBundle I M) contMDiff_subtypeVal
          (CotangentBundle.symplecticForm I M)) =
      SmoothForm.mpullback (Subtype.val : U → M × M) contMDiff_subtypeVal (-σ.twistedProd σ))
    {α : SmoothForm I M ℝ 1} (hα : α.IsClosed)
    {S : C^∞⟮I, M; I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I M⟯}
    (hSα : (SmoothForm.degreeOneEquiv α).toContMDiffMap = S) (hV : ∀ x, S x ∈ V)
    {f h : M ≃ₘ⟮I, I⟯ M} (hgraph : ∀ x, (φ.symm ⟨S x, hV x⟩ : M × M) = (f x, h (f x))) :
    h ∈ SmoothForm.diffeomorphStabilizer σ := by
  subst hSα
  have hV' (x : M) : TotalSpace.mk' (E →L[ℝ] ℝ) x (SmoothForm.degreeOneEquiv α x) ∈ V :=
    ContMDiffSection.toContMDiffMap_apply (SmoothForm.degreeOneEquiv α) x ▸ hV x
  have hgraph' (x : M) : (φ.symm ⟨_, hV' x⟩ : M × M) = (f x, h (f x)) :=
    (congrArg (fun v : V ↦ (φ.symm v : M × M))
      (Subtype.ext (ContMDiffSection.toContMDiffMap_apply _ x).symm)).trans (hgraph x)
  exact SmoothForm.mem_diffeomorphStabilizer.2
    ((φ.mpullback_eq_iff_isClosed_of_symm_section_eq_graph hφσ hV' hgraph').2 hα)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
/-- Along `s ∈ [0, 1]`, the inverse chart of the rescaled graph `s θ_g` of a diffeomorphism `g`
preserving `σ` preserves `σ` again, and stays in the sets `A` and `B'` used to build the
contraction. -/
private theorem mem_diffeomorphStabilizer_diagonalChartSymm_fiberSMul_comp
    (hφσ : SmoothForm.mpullback φ φ.contMDiff
        (SmoothForm.mpullback (Subtype.val : V → CotangentBundle I M) contMDiff_subtypeVal
          (CotangentBundle.symplecticForm I M)) =
      SmoothForm.mpullback (Subtype.val : U → M × M) contMDiff_subtypeVal (-σ.twistedProd σ))
    {A : Set (M ≃ₘ⟮I, I⟯ M)} {B' : Set C^∞⟮I, M; I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I M⟯}
    (hA : ∀ k ∈ A, k ∈ SmoothForm.diffeomorphStabilizer σ → ∃ θ : SmoothForm I M ℝ 1,
      θ.IsClosed ∧ (SmoothForm.degreeOneEquiv θ).toContMDiffMap = φ.diagonalChart k.toContMDiffMap)
    (hB : ∀ S ∈ B', (∃ (hV : ∀ x, S x ∈ V) (f : M ≃ₘ⟮I, I⟯ M),
      ∀ x, (φ.symm ⟨S x, hV x⟩ : M × M) = (f x, φ.diagonalChartSymm S (f x))) ∧
      ((∀ y, (S y).proj = y) → φ.diagonalChart (φ.diagonalChartSymm S).toContMDiffMap = S) ∧
      φ.diagonalChartSymm S ∈ A)
    {g : M ≃ₘ⟮I, I⟯ M} (hg : g ∈ SmoothForm.diffeomorphStabilizer σ) (hgA : g ∈ A)
    (hgB : ∀ s ∈ Icc (0 : ℝ) 1,
      (vectorBundleFiberSMul s).comp (φ.diagonalChart g.toContMDiffMap) ∈ B')
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    φ.diagonalChartSymm ((vectorBundleFiberSMul s).comp (φ.diagonalChart g.toContMDiffMap)) ∈
        SmoothForm.diffeomorphStabilizer σ ∧
      φ.diagonalChartSymm ((vectorBundleFiberSMul s).comp (φ.diagonalChart g.toContMDiffMap)) ∈ A ∧
      ∀ r ∈ Icc (0 : ℝ) 1, (vectorBundleFiberSMul r).comp (φ.diagonalChart (φ.diagonalChartSymm
        ((vectorBundleFiberSMul s).comp (φ.diagonalChart g.toContMDiffMap))).toContMDiffMap) ∈
          B' := by
  obtain ⟨θ, hθc, hθ⟩ := hA g hgA hg
  obtain ⟨⟨hV, f, hgraph⟩, hinv, hΨA⟩ := hB _ (hgB s hs)
  -- The rescaled graph is the graph of the closed one-form `s θ`.
  have hSθ : (SmoothForm.degreeOneEquiv (s • θ)).toContMDiffMap =
      (vectorBundleFiberSMul s).comp (φ.diagonalChart g.toContMDiffMap) := by
    rw [← hθ, vectorBundleFiberSMul_comp_toContMDiffMap, map_smul]
  have hproj (y : M) :
      ((vectorBundleFiberSMul s).comp (φ.diagonalChart g.toContMDiffMap) y).proj = y := by
    rw [← hSθ, ContMDiffSection.toContMDiffMap_apply]
  refine ⟨φ.mem_diffeomorphStabilizer_of_symm_eq_graph hφσ (hθc.smul s) hSθ hV hgraph, hΨA,
    fun r hr ↦ ?_⟩
  rw [hinv hproj]
  convert hgB (r * s) ⟨mul_nonneg hr.1 hs.1, (mul_le_of_le_one_left hs.1 hr.2).trans hs.2⟩ using 1
  exact ContMDiffMap.ext fun x ↦ by simp [mul_smul]

omit [I.Boundaryless] [T2Space M] in
/-- The diffeomorphisms `g` preserving `σ` and equal to the identity outside `K`, in a set `A` on
which the chart is continuous and inverted, whose rescaled graphs `s θ_g`, `s ∈ [0, 1]`, lie in a
set `B` of maps supported in `K` on which the inverse chart is continuous, form a contractible
space: `t ↦ Diffeomorph.diagonalChartSymm φ ((1 - t) θ_g)` contracts them onto the identity. -/
private theorem contractibleSpace_setOf_mem_diffeomorphStabilizer
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    (hφσ : SmoothForm.mpullback φ φ.contMDiff
        (SmoothForm.mpullback (Subtype.val : V → CotangentBundle I M) contMDiff_subtypeVal
          (CotangentBundle.symplecticForm I M)) =
      SmoothForm.mpullback (Subtype.val : U → M × M) contMDiff_subtypeVal (-σ.twistedProd σ))
    {K : Set M} {A : Set (M ≃ₘ⟮I, I⟯ M)}
    {B : Set C^∞⟮I, M; I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I M⟯}
    (hAK : ∀ k ∈ A, k ∈ fixingSubgroup Kᶜ)
    (hBK : B ⊆ {S | ∀ x ∉ K, S x = zeroSection (E →L[ℝ] ℝ)
      (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x})
    (hA : ∀ k ∈ A, ContinuousWithinAt φ.diagonalChart {k | ∀ x ∉ K, k x = x} k.toContMDiffMap ∧
      (k ∈ SmoothForm.diffeomorphStabilizer σ → ∃ θ : SmoothForm I M ℝ 1, θ.IsClosed ∧
        (SmoothForm.degreeOneEquiv θ).toContMDiffMap = φ.diagonalChart k.toContMDiffMap) ∧
      φ.diagonalChartSymm (φ.diagonalChart k.toContMDiffMap) = k)
    (hB : ∀ S ∈ B, ContinuousWithinAt (fun S ↦ (φ.diagonalChartSymm S).toContMDiffMap)
        {S | ∀ x ∉ K, S x = zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x} S ∧
      (∃ (hV : ∀ x, S x ∈ V) (f : M ≃ₘ⟮I, I⟯ M),
        ∀ x, (φ.symm ⟨S x, hV x⟩ : M × M) = (f x, φ.diagonalChartSymm S (f x))) ∧
      ((∀ y, (S y).proj = y) → φ.diagonalChart (φ.diagonalChartSymm S).toContMDiffMap = S) ∧
      φ.diagonalChartSymm S ∈ A)
    {W : Set ((SmoothForm.diffeomorphStabilizer σ).subgroupOf
      (fixingSubgroup (I := I) (n := ∞) Kᶜ))}
    (hW : ∀ g, g ∈ W ↔ g.val.val ∈ A ∧ ∀ s ∈ Icc (0 : ℝ) 1,
      (vectorBundleFiberSMul s).comp (φ.diagonalChart g.val.val.toContMDiffMap) ∈ B)
    (h1 : 1 ∈ W) : ContractibleSpace W := by
  have hpath (g : W) (t : unitInterval) :=
    φ.mem_diffeomorphStabilizer_diagonalChartSymm_fiberSMul_comp hφσ (fun k hk ↦ (hA k hk).2.1)
      (fun S hS ↦ (hB S hS).2) (Subgroup.mem_subgroupOf.1 g.val.property)
      ((hW g).1 g.property).1 ((hW g).1 g.property).2 (unitInterval.symm t).property
  have hval : Continuous fun g : W ↦ g.val.val.val.toContMDiffMap :=
    ((isEmbedding_fixingSubgroup_toContMDiffMap Kᶜ).continuous.comp continuous_subtypeVal).comp
      continuous_subtypeVal
  -- The chart is continuous at each point of `W`.
  have hΘ (p : unitInterval × W) : ContinuousAt (fun q : unitInterval × W ↦
      φ.diagonalChart q.2.val.val.val.toContMDiffMap) p :=
    (hA _ ((hW p.2).1 p.2.property).1).1.tendsto.comp <| tendsto_nhdsWithin_iff.2
      ⟨(hval.comp continuous_snd).tendsto p,
        .of_forall fun q x hx ↦ apply_eq_of_mem_fixingSubgroup q.2.val.val.property hx⟩
  -- Hence so is the contraction.
  have hc : Continuous fun p : unitInterval × W ↦ (φ.diagonalChartSymm ((vectorBundleFiberSMul
      (unitInterval.symm p.1 : ℝ)).comp
        (φ.diagonalChart p.2.val.val.val.toContMDiffMap))).toContMDiffMap :=
    continuous_iff_continuousAt.2 fun p ↦
      (hB _ (((hW p.2).1 p.2.property).2 _ (unitInterval.symm p.1).property)).1.tendsto.comp <|
        tendsto_nhdsWithin_iff.2 ⟨continuous_vectorBundleFiberSMul_comp.continuousAt.comp
          ((hΘ p).prodMk (continuous_subtypeVal.comp (unitInterval.continuous_symm.comp
            continuous_fst)).continuousAt),
          .of_forall fun q ↦ hBK (((hW q.2).1 q.2.property).2 _ (unitInterval.symm q.1).property)⟩
  let H : ContinuousMap.Homotopy (ContinuousMap.id W) (ContinuousMap.const W ⟨1, h1⟩) :=
    { toFun := fun p ↦ ⟨⟨⟨_, hAK _ (hpath p.2 p.1).2.1⟩, (hpath p.2 p.1).1⟩,
        (hW _).2 (hpath p.2 p.1).2⟩
      continuous_toFun := ((continuous_fixingSubgroup_iff.2 hc).subtype_mk _).subtype_mk _
      map_zero_left := fun g ↦ by
        refine Subtype.ext (Subtype.ext (Subtype.ext ?_))
        simp only [unitInterval.symm_zero, Set.Icc.coe_one, vectorBundleFiberSMul_one]
        exact (hA _ ((hW g).1 g.property).1).2.2
      map_one_left := fun g ↦ by
        obtain ⟨θ, -, hθ⟩ := (hA _ ((hW g).1 g.property).1).2.1 g.val.property
        have hproj (y : M) : (φ.diagonalChart g.val.val.val.toContMDiffMap y).proj = y := by
          rw [← hθ, ContMDiffSection.toContMDiffMap_apply]
        refine Subtype.ext (Subtype.ext (Subtype.ext ?_))
        simp only [unitInterval.symm_one, Set.Icc.coe_zero, vectorBundleFiberSMul_zero_comp hproj,
          φ.diagonalChartSymm_zero hφ₀, ContinuousMap.const_apply, Subgroup.coe_one,
          Diffeomorph.one_def] }
  exact (contractible_iff_id_nullhomotopic W).2 ⟨_, ⟨H⟩⟩

/-- The set `A` of diffeomorphisms used to build the contraction: those equal to the identity
outside `K`, with underlying map in `N`, at which the chart is continuous, reads the maps preserving
`σ` as graphs of closed one-forms, and is inverted by the inverse chart. -/
private def contractionDomain (σ : SmoothTwoForm I M) (K : Set M) (N : Set C^∞⟮I, M; I, M⟯) :
    Set (M ≃ₘ⟮I, I⟯ M) :=
  {k | k ∈ fixingSubgroup Kᶜ ∧ k.toContMDiffMap ∈ N ∧
    ContinuousWithinAt φ.diagonalChart {k | ∀ x ∉ K, k x = x} k.toContMDiffMap ∧
    (k ∈ SmoothForm.diffeomorphStabilizer σ → ∃ θ : SmoothForm I M ℝ 1, θ.IsClosed ∧
      (SmoothForm.degreeOneEquiv θ).toContMDiffMap = φ.diagonalChart k.toContMDiffMap) ∧
    φ.diagonalChartSymm (φ.diagonalChart k.toContMDiffMap) = k}

/-- Among the maps equal to the identity outside `K`, the diffeomorphisms near the identity lie in
the set `A` used to build the contraction. -/
private theorem eventually_mem_contractionDomain
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    (hφσ : SmoothForm.mpullback φ φ.contMDiff
        (SmoothForm.mpullback (Subtype.val : V → CotangentBundle I M) contMDiff_subtypeVal
          (CotangentBundle.symplecticForm I M)) =
      SmoothForm.mpullback (Subtype.val : U → M × M) contMDiff_subtypeVal (-σ.twistedProd σ))
    {K : Set M} (hK : IsCompact K) {N : Set C^∞⟮I, M; I, M⟯} (hN : N ∈ 𝓝 ContMDiffMap.id) :
    ∀ᶠ k in 𝓝[{k : C^∞⟮I, M; I, M⟯ | ∀ x ∉ K, k x = x}] ContMDiffMap.id,
      ∀ g : M ≃ₘ⟮I, I⟯ M, g.toContMDiffMap = k → g ∈ φ.contractionDomain σ K N := by
  filter_upwards [mem_nhdsWithin_of_mem_nhds hN, self_mem_nhdsWithin,
    φ.eventually_continuousWithinAt_diagonalChart_of_isCompact hφ₀ hK,
    φ.eventually_exists_smoothForm_symm_section_eq_graph_and_eq_diagonalChart_of_isCompact hφ₀ hK,
    φ.eventually_diagonalChartSymm_diagonalChart_of_isCompact hφ₀ hK]
    with _ h₁ h₂ h₃ ⟨θ, hV, f, hgraph, _, hθ⟩ h₅ g hg'
  subst hg'
  exact ⟨mem_fixingSubgroup_of_forall h₂, h₁, h₃, fun hg ↦
    ⟨θ, (φ.mpullback_eq_iff_isClosed_of_symm_section_eq_graph hφσ hV hgraph).1
      (SmoothForm.mem_diffeomorphStabilizer.1 hg), hθ⟩, toContMDiffMap_injective h₅⟩

/-- **Contractible neighbourhoods of the identity among form-preserving diffeomorphisms.** Let
`φ : U ≃ V` be a Weinstein chart of the diagonal for a two-form `σ` on a manifold `M`, which need
not be compact, sending `(x, x)` to the zero covector at `x` and pulling `ω` back to
`pr₂^* σ - pr₁^* σ`, and let `K ⊆ M` be compact. Every neighbourhood `N` of the identity in the
group of diffeomorphisms preserving `σ` and equal to the identity outside `K`, with the weak Whitney
topology, contains a contractible neighbourhood `W` of the identity. The diffeomorphisms `k ∈ W` are
contracted to the identity along `t ↦ Diffeomorph.diagonalChartSymm φ (t θ_k)`, where `θ_k` is the
closed one-form read by the chart `Diffeomorph.diagonalChart`. -/
theorem exists_subset_mem_nhds_contractibleSpace_diffeomorphStabilizer
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    (hφσ : SmoothForm.mpullback φ φ.contMDiff
        (SmoothForm.mpullback (Subtype.val : V → CotangentBundle I M) contMDiff_subtypeVal
          (CotangentBundle.symplecticForm I M)) =
      SmoothForm.mpullback (Subtype.val : U → M × M) contMDiff_subtypeVal (-σ.twistedProd σ))
    {K : Set M} (hK : IsCompact K)
    {N : Set ((SmoothForm.diffeomorphStabilizer σ).subgroupOf
      (fixingSubgroup (I := I) (n := ∞) Kᶜ))} (hN : N ∈ 𝓝 1) :
    ∃ W ⊆ N, W ∈ 𝓝 1 ∧ ContractibleSpace W := by
  set Z := (0 : Cₛ^∞⟮I; E →L[ℝ] ℝ, fun x : M ↦ TangentSpace I x →L[ℝ] ℝ⟯).toContMDiffMap
  set DZ : Set C^∞⟮I, M; I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I M⟯ :=
    {S | ∀ x ∉ K, S x = zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x}
  have hemb := (isEmbedding_fixingSubgroup_toContMDiffMap (I := I) (n := ∞) Kᶜ).comp
    (.subtypeVal (p := (· ∈ (SmoothForm.diffeomorphStabilizer σ).subgroupOf _)))
  rw [hemb.isInducing.nhds_eq_comap] at hN
  obtain ⟨N', hN', hN'N⟩ := mem_comap.1 hN
  have hA := φ.eventually_mem_contractionDomain hφ₀ hφσ hK (N := N') hN'
  have hstage : Tendsto (fun g : (SmoothForm.diffeomorphStabilizer σ).subgroupOf
      (fixingSubgroup (I := I) (n := ∞) Kᶜ) ↦ g.val.val.toContMDiffMap) (𝓝 1)
      (𝓝[{k : C^∞⟮I, M; I, M⟯ | ∀ x ∉ K, k x = x}] ContMDiffMap.id) :=
    tendsto_nhdsWithin_iff.2 ⟨hemb.continuous.tendsto' _ _ toContMDiffMap_refl,
      .of_forall fun g x hx ↦ apply_eq_of_mem_fixingSubgroup g.val.property hx⟩
  -- The maps near the zero section at which the inverse chart is continuous, reads graphs of
  -- diffeomorphisms in `A`, and is inverted by the chart, and an open set `B'` cutting them out.
  obtain ⟨B', hB'o, hZB', hB'B⟩ := mem_nhdsWithin.1
    ((φ.eventually_continuousWithinAt_diagonalChartSymm_of_isCompact hφ₀ hK).and
      ((φ.eventually_exists_symm_eq_graph_diagonalChartSymm_of_isCompact hφ₀ hK).and
        ((φ.eventually_diagonalChart_diagonalChartSymm_of_isCompact hφ₀ hK).and
          ((φ.tendsto_diagonalChartSymm_of_isCompact hφ₀ hK).eventually hA))))
  -- The rescalings of `Z` by `s ∈ [0, 1]` are `Z`, so the maps all of whose rescalings lie in `B'`
  -- form a neighbourhood of `Z`, and their preimage under the chart a neighbourhood of `1`.
  have hO : ∀ᶠ S in 𝓝[DZ] Z, ∀ s ∈ Icc (0 : ℝ) 1, (vectorBundleFiberSMul s).comp S ∈ B' ∩ DZ := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (eventually_forall_vectorBundleFiberSMul_comp_mem
      isCompact_Icc (fun _ _ ↦ ContMDiffMap.ext fun x ↦ by simp [Z]) (hB'o.mem_nhds hZB')),
      self_mem_nhdsWithin] with S hS hSZ s hs
    exact ⟨hS s hs, fun x hx ↦ by
      rw [ContMDiffMap.comp_apply, hSZ x hx]
      simp [zeroSection]⟩
  set W := {g : (SmoothForm.diffeomorphStabilizer σ).subgroupOf
      (fixingSubgroup (I := I) (n := ∞) Kᶜ) | g.val.val ∈ φ.contractionDomain σ K N' ∧
    ∀ s ∈ Icc (0 : ℝ) 1,
      (vectorBundleFiberSMul s).comp (φ.diagonalChart g.val.val.toContMDiffMap) ∈ B' ∩ DZ}
  have hW : W ∈ 𝓝 1 := by
    filter_upwards [hstage.eventually hA,
      ((φ.tendsto_diagonalChart_of_isCompact hφ₀ hK).comp hstage).eventually hO] with g h₁ h₂
    exact ⟨h₁ _ rfl, h₂⟩
  refine ⟨W, fun g hg ↦ hN'N hg.1.2.1, hW, φ.contractibleSpace_setOf_mem_diffeomorphStabilizer hφ₀
    hφσ (A := φ.contractionDomain σ K N') (fun k hk ↦ hk.1) inter_subset_right (fun k hk ↦ hk.2.2)
    (fun S hS ↦ ?_) (fun g ↦ Iff.rfl) (mem_of_mem_nhds hW)⟩
  obtain ⟨h₁, ⟨hV, f, hf, -⟩, h₃, h₄⟩ := hB'B hS
  exact ⟨h₁, ⟨hV, f, hf⟩, h₃, h₄ _ rfl⟩

end Diffeomorph

namespace TauCeti.SmoothTwoForm.IsSymplectic

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {σ : SmoothTwoForm I M}

/-- **Symplectomorphisms supported in a compact set form a strongly locally contractible group.**
Let `(M, σ)` be a symplectic manifold, which need not be compact, and let `K ⊆ M` be compact. The
group of diffeomorphisms preserving `σ` and equal to the identity outside `K`, with the weak Whitney
(`C^∞`) topology, has a basis of contractible neighbourhoods at each point. -/
theorem stronglyLocallyContractibleSpace_diffeomorphStabilizer_subgroupOf
    [SecondCountableTopology M] (hσ : σ.IsSymplectic) {K : Set M} (hK : IsCompact K) :
    StronglyLocallyContractibleSpace ((SmoothForm.diffeomorphStabilizer σ).subgroupOf
      (Diffeomorph.fixingSubgroup (I := I) (n := ∞) Kᶜ)) := by
  have := Diffeomorph.isTopologicalGroup_fixingSubgroup_compl (I := I) (n := ∞) hK
  obtain ⟨U, V, φ, hφ₀, hφσ⟩ := hσ.exists_diffeomorph_opens_cotangent_diagonal
  exact StronglyLocallyContractibleSpace.of_nhds_one fun _ hN ↦
    φ.exists_subset_mem_nhds_contractibleSpace_diffeomorphStabilizer
      (fun x ↦ (hφ₀ x).imp fun _ h ↦ h.1) hφσ hK hN

/-- **The symplectomorphism group is strongly locally contractible.** On a compact symplectic
manifold `(M, σ)`, the group `Symp(M, σ)` of diffeomorphisms preserving `σ`, with the weak Whitney
(`C^∞`) topology, has a basis of contractible neighbourhoods at each point. In particular it is
locally path-connected. -/
theorem stronglyLocallyContractibleSpace_diffeomorphStabilizer [CompactSpace M]
    (hσ : σ.IsSymplectic) :
    StronglyLocallyContractibleSpace (SmoothForm.diffeomorphStabilizer σ) := by
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  have := hσ.stronglyLocallyContractibleSpace_diffeomorphStabilizer_subgroupOf isCompact_univ
  -- The whole group is its stage at the compact set `M`.
  exact (Diffeomorph.isHomeomorph_compactSupportStage_univ
    (SmoothForm.diffeomorphStabilizer σ)).homeomorph.symm.isOpenEmbedding
      |>.stronglyLocallyContractibleSpace

end TauCeti.SmoothTwoForm.IsSymplectic
