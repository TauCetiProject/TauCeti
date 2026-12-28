/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.SectionTopology
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Topology
import TauCeti.Analysis.Calculus.ContDiff.TimeReparametrization
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.ChartSectionTopology
import TauCeti.Geometry.Manifold.VectorBundle.Section.SequentialFamily
import TauCeti.Topology.Algebra.Module.BilinearForm
import TauCeti.Topology.VectorBundle.Bilinear

/-!
# Open conditions on Riemannian metrics

Let `V` be a vector bundle of finite rank over a compact boundaryless manifold `M`, and let `P` be a
condition on `C¹` Riemannian metrics on `V` which is open along `C¹` families: for every family
`g s` of `C¹` metrics, `s ∈ ℝ`, which is jointly `C¹` on `ℝ × M`, the parameters `s` with `P (g s)`
form an open set. This file proves that the metrics satisfying `P` then form an open set for the
topology of `C^k` convergence, for every `k ≥ 1`, both among the `C^k` metrics
(`Bundle.ContMDiffRiemannianMetric.isOpen_frameTopology_of_forall_isOpen`) and, on the tangent
bundle, among the smooth metrics
(`Bundle.ContMDiffRiemannianMetric.isOpen_chartCkTopology_of_forall_isOpen`).

A convergent sequence of sections of the bundle of symmetric bilinear forms has a subsequence on a
jointly `C¹` family of sections (`ContMDiffSection.isOpen_frameTopology_of_forall_isOpen`). Such a
family need not consist of metrics. But positive definiteness is an open condition, so the family
can be reparametrized to be positive definite throughout without changing it near a given parameter.

## References

* A. Kriegl and P. W. Michor, *The Convenient Setting of Global Analysis*, AMS, 1997, §4, for
  testing openness along curves.
-/

public section

open Bundle Filter Function Set Topology TauCeti TopologicalSpace
open scoped ContDiff Manifold

namespace Bundle.ContMDiffRiemannianMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M]

section VectorBundle

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {P : ContMDiffRiemannianMetric I 1 F V → Prop}

/-- Let `P` be a condition on `C¹` metrics which is open along `C¹` families. Along a `C¹` family of
symmetric sections, the condition to be a metric satisfying `P` is open. -/
private theorem isOpen_setOf_exists_inner_eq
    (hP : ∀ g : ℝ → ContMDiffRiemannianMetric I 1 F V,
      ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) 1
        (fun z : ℝ × M ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ)
          (E := fun x ↦ V x →L[ℝ] V x →L[ℝ] ℝ) z.2 ((g z.1).inner z.2)) → IsOpen {s | P (g s)})
    {v : ℝ → (x : M) → symmetricBilinearMaps ℝ (V x) ℝ}
    (hv : ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, symmetricBilinearMaps ℝ F ℝ)) 1
      (fun z : ℝ × M ↦ TotalSpace.mk' (symmetricBilinearMaps ℝ F ℝ)
        (E := fun x ↦ symmetricBilinearMaps ℝ (V x) ℝ) z.2 (v z.1 z.2))) :
    IsOpen {s | ∃ g : ContMDiffRiemannianMetric I 1 F V,
      (∀ x, g.inner x = (v s x : V x →L[ℝ] V x →L[ℝ] ℝ)) ∧ P g} := by
  refine isOpen_iff_mem_nhds.2 fun s₀ ⟨g₀, hg₀, hPg₀⟩ ↦ ?_
  have hv' := TauCeti.Manifold.contMDiff_symmetricBilinearMaps_iff.1 hv
  -- Reparametrize the family so that every member is positive definite.
  have hO := isCompact_univ.isOpen_setOf_forall_mem_forall_bilinear_apply_self_pos
    (fun s x ↦ (v s x : V x →L[ℝ] V x →L[ℝ] ℝ)) hv'.continuous
  have hs₀ : ∀ x ∈ univ, ∀ w : V x, w ≠ 0 → 0 < (v s₀ x : V x →L[ℝ] V x →L[ℝ] ℝ) w w :=
    fun x _ w hw ↦ hg₀ x ▸ g₀.pos x w hw
  obtain ⟨θ, hθ, hθO, hθs⟩ :=
    exists_contDiff_timeMap_of_mem_interior (mem_interior_iff_mem_nhds.2 (hO.mem_nhds hs₀))
  have hθ' : ContMDiff 𝓘(ℝ) 𝓘(ℝ) 1 θ := hθ.contMDiff.of_le (by simp)
  let g (s : ℝ) : ContMDiffRiemannianMetric I 1 F V :=
    ofPositiveDefiniteSymmetricSection
      ⟨v (θ s), hv.comp (contMDiff_const.prodMk contMDiff_id)⟩
      ((TauCeti.Manifold.mem_positiveDefiniteSymmetricSections _).2 fun x w hw ↦
        hθO s x (mem_univ x) w hw)
  have hg (s : ℝ) (x : M) : (g s).inner x = (v (θ s) x : V x →L[ℝ] V x →L[ℝ] ℝ) :=
    ofPositiveDefiniteSymmetricSection_inner _ _ x
  have hgP := hP g <| by
    simp only [hg]
    exact hv'.comp ((hθ'.comp contMDiff_fst).prodMk contMDiff_snd)
  have hs₀P : P (g s₀) := by
    convert hPg₀ using 1
    ext x : 2
    rw [hg, hθs.self_of_nhds, id_eq, hg₀]
  filter_upwards [hgP.mem_nhds hs₀P, hθs] with s hs hθs
  exact ⟨g s, fun x ↦ by rw [hg, hθs, id_eq], hs⟩

/-- **Conditions on metrics that are open along `C¹` families are open.** Let `V` be a vector bundle
of finite rank over a compact boundaryless manifold, and `P` a condition on `C¹` metrics on `V` such
that, for every family `g` of `C¹` metrics indexed by `ℝ` that is jointly `C¹` on `ℝ × M`, the
parameters `s` with `P (g s)` form an open set. Then the `C^k` metrics satisfying `P` form an open
set in the `C^k` topology, for every `k ≥ 1`. -/
theorem isOpen_frameTopology_of_forall_isOpen [FiniteDimensional ℝ E] [I.Boundaryless] {k : ℕ}
    [ContMDiffVectorBundle k F V I] [IsManifold I k M] (hk : 1 ≤ k) {ι : Type*}
    (e : ι → Trivialization (symmetricBilinearMaps ℝ F ℝ)
      (π (symmetricBilinearMaps ℝ F ℝ) (fun x ↦ symmetricBilinearMaps ℝ (V x) ℝ)))
    [∀ i, MemTrivializationAtlas (e i)]
    (U : ι → Opens M) (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet) (hcover : ∀ x, ∃ i, x ∈ U i)
    (hP : ∀ g : ℝ → ContMDiffRiemannianMetric I 1 F V,
      ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) 1
        (fun z : ℝ × M ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ)
          (E := fun x ↦ V x →L[ℝ] V x →L[ℝ] ℝ) z.2 ((g z.1).inner z.2)) → IsOpen {s | P (g s)}) :
    IsOpen[frameTopology I k e U hU]
      {g : ContMDiffRiemannianMetric I k F V | P (g.ofLE (by exact_mod_cast hk))} := by
  have hQ := ContMDiffSection.isOpen_frameTopology_of_forall_isOpen (I := I) hk e U hU hcover
    (P := fun σ ↦ ∃ g : ContMDiffRiemannianMetric I 1 F V,
      (∀ x, g.inner x = (σ x : V x →L[ℝ] V x →L[ℝ] ℝ)) ∧ P g)
    fun v hv ↦ isOpen_setOf_exists_inner_eq hP hv
  rw [frameTopology_eq_induced_toSymmetricSection]
  refine ⟨_, hQ, ?_⟩
  ext g
  simp only [mem_preimage, mem_ofPred_eq, coe_toSymmetricSection_apply]
  refine ⟨fun ⟨g', hg', h⟩ ↦ ?_, fun h ↦ ⟨_, fun x ↦ by rw [ofLE_inner], h⟩⟩
  convert h using 1
  ext x : 2
  rw [ofLE_inner, hg']

end VectorBundle

/-- **Conditions on smooth metrics that are open along `C¹` families are open.** Let `P` be a
condition on `C¹` metrics on the tangent bundle of a compact boundaryless manifold such that, for
every family `g` of `C¹` metrics indexed by `ℝ` that is jointly `C¹` on `ℝ × M`, the parameters `s`
with `P (g s)` form an open set. Then the smooth metrics satisfying `P` form an open set in the
chart `C^k` topology, for every `k ≥ 1`. -/
theorem isOpen_chartCkTopology_of_forall_isOpen [FiniteDimensional ℝ E] [I.Boundaryless]
    [IsManifold I ∞ M] {k : ℕ∞} (hk : 1 ≤ k)
    {P : ContMDiffRiemannianMetric I 1 E (fun x : M ↦ TangentSpace I x) → Prop}
    (hP : ∀ g : ℝ → ContMDiffRiemannianMetric I 1 E (fun x : M ↦ TangentSpace I x),
      ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 1
        (fun z : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) z.2
          ((g z.1).inner z.2)) → IsOpen {s | P (g s)}) :
    IsOpen[chartCkTopology k]
      {g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x) |
        P (g.ofLE (by simp))} := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  let e (x₀ : M) := trivializationAt (symmetricBilinearMaps ℝ E ℝ)
    (fun x : M ↦ symmetricBilinearMaps ℝ (TangentSpace I x) ℝ) x₀
  let U (x₀ : M) : Opens M := ⟨(e x₀).baseSet, (e x₀).open_baseSet⟩
  have hU (x₀ : M) : (U x₀ : Set M) ⊆ (e x₀).baseSet := subset_rfl
  have hcover (x : M) : ∃ i, x ∈ U i := ⟨x, mem_baseSet_trivializationAt _ _ x⟩
  refine antitone_chartCkTopology hk _ ?_
  rw [chartCkTopology_eq_induced_ofLE 1 e U hU hcover]
  refine ⟨_, isOpen_frameTopology_of_forall_isOpen (k := 1) le_rfl e U hU hcover hP, ?_⟩
  ext g
  -- Unfold membership in the preimage under `ofLE` and in the two sets of metrics.
  change P ((g.ofLE _).ofLE _) ↔ P (g.ofLE _)
  refine iff_of_eq (congrArg P (ContMDiffRiemannianMetric.ext fun x v w ↦ ?_))
  exact congr($((ofLE_inner (g.ofLE _) _).trans ((ofLE_inner g _).trans
    (ofLE_inner g _).symm)) x v w)

end Bundle.ContMDiffRiemannianMetric
