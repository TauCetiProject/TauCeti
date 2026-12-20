/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.LocallyContractible
public import TauCeti.Geometry.Diffeomorphism.Group
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.DiagonalChart.WeakWhitney
import TauCeti.Geometry.Diffeomorphism.Inversion
import TauCeti.Geometry.Manifold.VectorBundle.FiberScaling
import TauCeti.Topology.Algebra.Group.Basic
import TauCeti.Topology.Algebra.Group.LocallyContractible

/-!
# Local contractibility of the symplectomorphism group

Let `M` be a compact manifold with a two-form `σ`, and let `φ : U ≃ V` be a Weinstein chart of the
diagonal: a chart from an open neighbourhood of the diagonal of `M × M` to an open neighbourhood of
the zero section of `T*M`, sending `(x, x)` to the zero covector at `x` and pulling `ω = -dλ` back
to `pr₂^* σ - pr₁^* σ`. Through the chart `Diffeomorph.diagonalChart` and its inverse
`Diffeomorph.diagonalChartSymm`, a diffeomorphism `g` near the identity preserving `σ` is read as a
closed one-form `θ_g`. The multiples `t θ_g`, `t ∈ [0, 1]`, are closed, so their inverse charts
preserve `σ` (`Diffeomorph.mpullback_eq_iff_isClosed_of_symm_section_eq_graph`), and
`t ↦ Diffeomorph.diagonalChartSymm φ (t θ_g)` joins the identity to `g`, continuously in `(t, g)`
(`Diffeomorph.eventually_continuousAt_diagonalChart`,
`Diffeomorph.eventually_continuousAt_diagonalChartSymm`); the multiples are taken by fibre scaling
of `T*M` (`TauCeti.vectorBundleFiberSMul`). Choosing the neighbourhood of the identity so that these
paths stay in it, every neighbourhood of the identity in the group of diffeomorphisms preserving
`σ` contains a contractible one. By translation, the symplectomorphism group `Symp(M, σ)` of a
compact symplectic manifold is strongly locally contractible, and in particular locally
path-connected.

## Main results

* `Diffeomorph.exists_subset_mem_nhds_contractibleSpace_diffeomorphStabilizer`: every
  neighbourhood of the identity in the group of diffeomorphisms preserving `σ` contains a
  contractible neighbourhood of the identity.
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

namespace Diffeomorph

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
  {U : Opens (M × M)} {V : Opens (CotangentBundle I M)}
  (φ : U ≃ₘ⟮I.prod I, I.prod 𝓘(ℝ, E →L[ℝ] ℝ)⟯ V)

/-! ### Contractible neighbourhoods of the identity among form-preserving diffeomorphisms -/

variable {σ : SmoothTwoForm I M}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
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

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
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
/-- The diffeomorphisms `g` preserving `σ` in a set `A` on which the chart is continuous and
inverted, whose rescaled graphs `s θ_g`, `s ∈ [0, 1]`, lie in a set `B'` on which the inverse chart
is continuous, form a contractible space: `t ↦ Diffeomorph.diagonalChartSymm φ ((1 - t) θ_g)`
contracts them onto the identity. -/
private theorem contractibleSpace_setOf_mem_diffeomorphStabilizer
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    (hφσ : SmoothForm.mpullback φ φ.contMDiff
        (SmoothForm.mpullback (Subtype.val : V → CotangentBundle I M) contMDiff_subtypeVal
          (CotangentBundle.symplecticForm I M)) =
      SmoothForm.mpullback (Subtype.val : U → M × M) contMDiff_subtypeVal (-σ.twistedProd σ))
    {A : Set (M ≃ₘ⟮I, I⟯ M)} {B' : Set C^∞⟮I, M; I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I M⟯}
    (hA : ∀ k ∈ A, ContinuousAt φ.diagonalChart k.toContMDiffMap ∧
      (k ∈ SmoothForm.diffeomorphStabilizer σ → ∃ θ : SmoothForm I M ℝ 1, θ.IsClosed ∧
        (SmoothForm.degreeOneEquiv θ).toContMDiffMap = φ.diagonalChart k.toContMDiffMap) ∧
      φ.diagonalChartSymm (φ.diagonalChart k.toContMDiffMap) = k)
    (hB : ∀ S ∈ B', ContinuousAt φ.diagonalChartSymm S ∧ (∃ (hV : ∀ x, S x ∈ V) (f : M ≃ₘ⟮I, I⟯ M),
      ∀ x, (φ.symm ⟨S x, hV x⟩ : M × M) = (f x, φ.diagonalChartSymm S (f x))) ∧
      ((∀ y, (S y).proj = y) → φ.diagonalChart (φ.diagonalChartSymm S).toContMDiffMap = S) ∧
      φ.diagonalChartSymm S ∈ A)
    (h1 : (1 : SmoothForm.diffeomorphStabilizer σ) ∈ {g : SmoothForm.diffeomorphStabilizer σ |
      (g : M ≃ₘ⟮I, I⟯ M) ∈ A ∧ ∀ s ∈ Icc (0 : ℝ) 1,
        (vectorBundleFiberSMul s).comp (φ.diagonalChart (g : M ≃ₘ⟮I, I⟯ M).toContMDiffMap) ∈ B'}) :
    ContractibleSpace {g : SmoothForm.diffeomorphStabilizer σ | (g : M ≃ₘ⟮I, I⟯ M) ∈ A ∧
      ∀ s ∈ Icc (0 : ℝ) 1, (vectorBundleFiberSMul s).comp
        (φ.diagonalChart (g : M ≃ₘ⟮I, I⟯ M).toContMDiffMap) ∈ B'} := by
  set W := {g : SmoothForm.diffeomorphStabilizer σ | (g : M ≃ₘ⟮I, I⟯ M) ∈ A ∧
    ∀ s ∈ Icc (0 : ℝ) 1,
      (vectorBundleFiberSMul s).comp (φ.diagonalChart (g : M ≃ₘ⟮I, I⟯ M).toContMDiffMap) ∈ B'}
  have hpath (g : W) (t : unitInterval) :=
    φ.mem_diffeomorphStabilizer_diagonalChartSymm_fiberSMul_comp hφσ (fun k hk ↦ (hA k hk).2.1)
      (fun S hS ↦ (hB S hS).2) (g : SmoothForm.diffeomorphStabilizer σ).property g.property.1
      g.property.2 (unitInterval.symm t).property
  -- The chart is continuous at each point of `W`.
  have hΘ (p : unitInterval × W) : ContinuousAt (fun q : unitInterval × W ↦
      φ.diagonalChart ((q.2 : SmoothForm.diffeomorphStabilizer σ) : M ≃ₘ⟮I, I⟯ M).toContMDiffMap)
      p :=
    ContinuousAt.comp (g := φ.diagonalChart) (hA _ p.2.property.1).1
      (continuous_toContMDiffMap.comp (continuous_subtypeVal.comp
        (continuous_subtypeVal.comp continuous_snd))).continuousAt
  let H : ContinuousMap.Homotopy (ContinuousMap.id W) (ContinuousMap.const W ⟨1, h1⟩) :=
    { toFun := fun p ↦ ⟨⟨_, (hpath p.2 p.1).1⟩, (hpath p.2 p.1).2⟩
      continuous_toFun := (Continuous.subtype_mk (continuous_iff_continuousAt.2 fun p ↦
        ContinuousAt.comp (g := φ.diagonalChartSymm)
          (hB _ (p.2.property.2 _ (unitInterval.symm p.1).property)).1
          (continuous_vectorBundleFiberSMul_comp.continuousAt.comp ((hΘ p).prodMk
            (continuous_subtypeVal.comp (unitInterval.continuous_symm.comp
              continuous_fst)).continuousAt))) _).subtype_mk _
      map_zero_left := fun g ↦ by
        refine Subtype.ext (Subtype.ext ?_)
        simp only [unitInterval.symm_zero, Set.Icc.coe_one, vectorBundleFiberSMul_one]
        exact (hA _ g.property.1).2.2
      map_one_left := fun g ↦ by
        obtain ⟨θ, -, hθ⟩ :=
          (hA _ g.property.1).2.1 (g : SmoothForm.diffeomorphStabilizer σ).property
        have hproj (y : M) : (φ.diagonalChart ((g : SmoothForm.diffeomorphStabilizer σ) :
            M ≃ₘ⟮I, I⟯ M).toContMDiffMap y).proj = y := by
          rw [← hθ, ContMDiffSection.toContMDiffMap_apply]
        refine Subtype.ext (Subtype.ext ?_)
        simp only [unitInterval.symm_one, Set.Icc.coe_zero, vectorBundleFiberSMul_zero_comp hproj,
          φ.diagonalChartSymm_zero hφ₀, ContinuousMap.const_apply, Subgroup.coe_one,
          Diffeomorph.one_def] }
  exact (contractible_iff_id_nullhomotopic W).2 ⟨_, ⟨H⟩⟩

/-- **Contractible neighbourhoods of the identity among form-preserving diffeomorphisms.** Let `M`
be compact and let `φ : U ≃ V` be a Weinstein chart of the diagonal for a two-form `σ`, sending
`(x, x)` to the zero covector at `x` and pulling `ω` back to `pr₂^* σ - pr₁^* σ`. Every
neighbourhood `N` of the identity in the group of diffeomorphisms preserving `σ`, with the weak
Whitney topology, contains a contractible neighbourhood `W` of the identity. The diffeomorphisms
`k ∈ W` are contracted to the identity along `t ↦ Diffeomorph.diagonalChartSymm φ (t θ_k)`, where
`θ_k` is the closed one-form read by the chart `Diffeomorph.diagonalChart`. -/
theorem exists_subset_mem_nhds_contractibleSpace_diffeomorphStabilizer
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    (hφσ : SmoothForm.mpullback φ φ.contMDiff
        (SmoothForm.mpullback (Subtype.val : V → CotangentBundle I M) contMDiff_subtypeVal
          (CotangentBundle.symplecticForm I M)) =
      SmoothForm.mpullback (Subtype.val : U → M × M) contMDiff_subtypeVal (-σ.twistedProd σ))
    {N : Set (SmoothForm.diffeomorphStabilizer σ)} (hN : N ∈ 𝓝 1) :
    ∃ W ⊆ N, W ∈ 𝓝 1 ∧ ContractibleSpace W := by
  set Z := (0 : Cₛ^∞⟮I; E →L[ℝ] ℝ, fun x : M ↦ TangentSpace I x →L[ℝ] ℝ⟯).toContMDiffMap
  rw [Topology.IsInducing.subtypeVal.nhds_eq_comap, Subgroup.coe_one, Diffeomorph.one_def] at hN
  obtain ⟨N', hN', hN'N⟩ := mem_comap.1 hN
  -- The diffeomorphisms near the identity at which the chart is continuous, reads the
  -- form-preserving ones as graphs of closed one-forms, and is inverted by the inverse chart.
  set A : Set (M ≃ₘ⟮I, I⟯ M) := {k | k ∈ N' ∧ ContinuousAt φ.diagonalChart k.toContMDiffMap ∧
    (k ∈ SmoothForm.diffeomorphStabilizer σ → ∃ θ : SmoothForm I M ℝ 1, θ.IsClosed ∧
      (SmoothForm.degreeOneEquiv θ).toContMDiffMap = φ.diagonalChart k.toContMDiffMap) ∧
    φ.diagonalChartSymm (φ.diagonalChart k.toContMDiffMap) = k}
  have hA : A ∈ 𝓝 (Diffeomorph.refl I M ∞) := by
    have ht := continuous_toContMDiffMap.tendsto (Diffeomorph.refl I M ∞)
    filter_upwards [hN', ht.eventually (φ.eventually_continuousAt_diagonalChart hφ₀),
      ht.eventually (φ.eventually_exists_smoothForm_symm_section_eq_graph_and_eq_diagonalChart hφ₀),
      φ.eventually_diagonalChartSymm_diagonalChart hφ₀] with k h₁ h₂ ⟨θ, hV, f, hgraph, hθ⟩ h₄
    exact ⟨h₁, h₂, fun hk ↦ ⟨θ, (φ.mpullback_eq_iff_isClosed_of_symm_section_eq_graph hφσ hV
      hgraph).1 (SmoothForm.mem_diffeomorphStabilizer.1 hk), hθ⟩, h₄⟩
  -- The maps near the zero section at which the inverse chart is continuous, reads graphs of
  -- diffeomorphisms in `A`, and is inverted by the chart, and an open part `B'` of them.
  obtain ⟨B', hB'B, hB'o, hZB'⟩ : ∃ B' ⊆ {S | ContinuousAt φ.diagonalChartSymm S ∧
      (∃ (hV : ∀ x, S x ∈ V) (f : M ≃ₘ⟮I, I⟯ M),
        ∀ x, (φ.symm ⟨S x, hV x⟩ : M × M) = (f x, φ.diagonalChartSymm S (f x))) ∧
      ((∀ y, (S y).proj = y) → φ.diagonalChart (φ.diagonalChartSymm S).toContMDiffMap = S) ∧
      φ.diagonalChartSymm S ∈ A}, IsOpen B' ∧ Z ∈ B' := by
    refine mem_nhds_iff.1 ?_
    have hΨ := (φ.eventually_continuousAt_diagonalChartSymm hφ₀).self_of_nhds.tendsto
    rw [φ.diagonalChartSymm_zero hφ₀] at hΨ
    filter_upwards [φ.eventually_continuousAt_diagonalChartSymm hφ₀,
      φ.eventually_exists_symm_eq_graph_diagonalChartSymm hφ₀,
      φ.eventually_diagonalChart_diagonalChartSymm hφ₀, hΨ hA] with S h₁ h₂ h₃ h₄
    exact ⟨h₁, h₂, h₃, h₄⟩
  -- The rescalings of `Z` by `s ∈ [0, 1]` are `Z`, so the maps all of whose rescalings lie in `B'`
  -- form a neighbourhood of `Z`, and their preimage under the chart a neighbourhood of `1`.
  have hO : ∀ᶠ S in 𝓝 Z, ∀ s ∈ Icc (0 : ℝ) 1, (vectorBundleFiberSMul s).comp S ∈ B' :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun s _ ↦
      (continuous_vectorBundleFiberSMul_comp.tendsto (Z, s)).eventually (hB'o.mem_nhds (by
        convert hZB' using 1
        exact ContMDiffMap.ext fun x ↦ by simp [Z]))
  have hΘ := (φ.eventually_continuousAt_diagonalChart hφ₀).self_of_nhds.tendsto.comp
    ((continuous_toContMDiffMap.comp continuous_subtypeVal).tendsto
      (1 : SmoothForm.diffeomorphStabilizer σ))
  rw [φ.diagonalChart_id hφ₀] at hΘ
  set W := {g : SmoothForm.diffeomorphStabilizer σ | (g : M ≃ₘ⟮I, I⟯ M) ∈ A ∧
    ∀ s ∈ Icc (0 : ℝ) 1, (vectorBundleFiberSMul s).comp
      (φ.diagonalChart (g : M ≃ₘ⟮I, I⟯ M).toContMDiffMap) ∈ B'}
  have hW : W ∈ 𝓝 1 := by
    filter_upwards [(continuous_subtypeVal.tendsto 1) hA, hΘ hO] with g h₁ h₂
    exact ⟨h₁, h₂⟩
  refine ⟨W, fun g hg ↦ hN'N hg.1.1, hW,
    φ.contractibleSpace_setOf_mem_diffeomorphStabilizer hφ₀
      hφσ (fun k hk ↦ hk.2) (fun S hS ↦ hB'B hS) (mem_of_mem_nhds hW)⟩

end Diffeomorph

namespace TauCeti.SmoothTwoForm.IsSymplectic

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
  {σ : SmoothTwoForm I M}

/-- **The symplectomorphism group is strongly locally contractible.** On a compact symplectic
manifold `(M, σ)`, the group `Symp(M, σ)` of diffeomorphisms preserving `σ`, with the weak Whitney
(`C^∞`) topology, has a basis of contractible neighbourhoods at each point. In particular it is
locally path-connected. -/
theorem stronglyLocallyContractibleSpace_diffeomorphStabilizer (hσ : σ.IsSymplectic) :
    StronglyLocallyContractibleSpace (SmoothForm.diffeomorphStabilizer σ) := by
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  obtain ⟨U, V, φ, hφ₀, hφσ⟩ := hσ.exists_diffeomorph_opens_cotangent_diagonal
  exact StronglyLocallyContractibleSpace.of_nhds_one fun _ hN ↦
    φ.exists_subset_mem_nhds_contractibleSpace_diffeomorphStabilizer
      (fun x ↦ (hφ₀ x).imp fun _ h ↦ h.1) hφσ hN

end TauCeti.SmoothTwoForm.IsSymplectic
