/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.GroupTopology
public import TauCeti.Geometry.Diffeomorphism.InverseJet
public import TauCeti.Geometry.Diffeomorphism.Composition
public import TauCeti.Analysis.Calculus.ContDiff.TaylorInverse

/-!
# Continuity of inversion in the weak Whitney topology

For compact manifolds with a locally compact source model space, the inverse of a
diffeomorphism depends continuously on the diffeomorphism in the weak Whitney topology
(`Diffeomorph.continuous_symm`). Together with continuity of composition, this makes the
self-diffeomorphisms a topological group (`Diffeomorph.isTopologicalGroup`). The result
includes manifolds with boundary and corners and arbitrary differentiability order, including
smooth maps.

The underlying statement concerns families and needs no compactness of the manifolds: if a
family of diffeomorphisms `e p` depends continuously on a parameter `p` in the weak Whitney
topology and its inverse evaluation `(p, y) ↦ (e p)⁻¹ y` is jointly continuous, then the
inverses `(e p)⁻¹` depend continuously on `p` (`Diffeomorph.continuous_toContMDiffMap_symm`).
For compact sources, inverse evaluation is continuous by a closed-graph argument
(`TauCeti.continuous_diffeomorph_symm_eval`).

Higher inverse derivatives are recovered recursively from the Faà di Bruno formula for
`f.symm ∘ f = id`. The singleton-partition term is invertible; every remaining term uses a
strictly lower derivative of the inverse. Compactness of the chart tests then turns joint
continuity of inverse jets into openness of the defining chart tests.

## Main results

* `Diffeomorph.continuous_toContMDiffMap_symm`: inversion is continuous along families with
  continuous inverse evaluation.
* `Diffeomorph.continuous_symm`, `Diffeomorph.isTopologicalGroup`: inversion is continuous, and
  the self-diffeomorphisms form a topological group, for compact manifolds.
* `Diffeomorph.weakWhitneyGroupTopology`: the group topology on the self-diffeomorphisms of a
  manifold which need not be compact, for which `f` and `f⁻¹` both depend continuously on `f` in the
  weak Whitney topology. For compact Hausdorff manifolds it is the weak Whitney topology
  (`Diffeomorph.toTopologicalSpace_weakWhitneyGroupTopology`).

The topology convention follows M. Hirsch, *Differential Topology*, GTM 33, Chapter 2, §1.
-/

public section

open Set Filter Topology
open scoped Manifold ContDiff TauCeti.DiffeomorphWeakWhitney TauCeti.ManifoldWeakWhitney

namespace Diffeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners 𝕜 F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {n : ℕ∞ω} [IsManifold I n M] [IsManifold J n N]

/-- Composing the inverse and forward coordinate Taylor series gives the Taylor series of the
identity at the source point. -/
theorem taylorComp_symm_extChartAt (f : M ≃ₘ^n⟮I, J⟯ N) {x : M} {y : N} {w : F}
    (hw : w ∈ (extChartAt J y).target)
    (hf : f.symm ((extChartAt J y).symm w) ∈ (extChartAt I x).source)
    {m : ℕ} (hm : m ≤ n) :
    (ftaylorSeriesWithin 𝕜 (extChartAt I x ∘ f.symm ∘ (extChartAt J y).symm)
      (extChartAt J y).target w).taylorComp
      (ftaylorSeriesWithin 𝕜 (extChartAt J y ∘ f ∘ (extChartAt I x).symm)
        (extChartAt I x).target (extChartAt I x (f.symm ((extChartAt J y).symm w)))) m =
    iteratedFDerivWithin 𝕜 m (id : E → E) (extChartAt I x).target
      (extChartAt I x (f.symm ((extChartAt J y).symm w))) := by
  set φ := extChartAt I x with hφdef
  set ψ := extChartAt J y with hψdef
  have hfw : f (φ.symm (φ (f.symm (ψ.symm w)))) ∈ ψ.source := by
    simpa only [φ.left_inv hf, Diffeomorph.apply_symm_apply] using ψ.map_target hw
  have h := ContMDiffMap.iteratedFDerivWithin_extChartAt_comp
    f.symm.toContMDiffMap f.toContMDiffMap (x := x) (y := y) (z := x)
    (φ.map_source hf) hfw
    (by simpa only [Diffeomorph.toContMDiffMap, ContMDiffMap.coeFn_mk,
      ← hφdef, φ.left_inv hf, Diffeomorph.symm_apply_apply] using hf) hm
  simp only [Diffeomorph.toContMDiffMap, ContMDiffMap.coeFn_mk, ← hφdef, ← hψdef,
    φ.left_inv hf, Diffeomorph.apply_symm_apply, ψ.right_inv hw] at h
  have heq : φ ∘ f.symm ∘ f ∘ φ.symm
      =ᶠ[𝓝[φ.target] (φ (f.symm (ψ.symm w)))] id := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    simp only [Function.comp_apply, Diffeomorph.symm_apply_apply, φ.right_inv hu, id_eq]
  have hid := heq.iteratedFDerivWithin_eq (𝕜 := 𝕜) (by
    simp only [Function.comp_apply, Diffeomorph.symm_apply_apply,
      φ.right_inv (φ.map_source hf), id_eq]) m
  exact h.symm.trans hid

end Diffeomorph

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners 𝕜 F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {n : ℕ∞ω} [IsManifold I n M] [IsManifold J n N]

/-- The first inverse coordinate differential is a right inverse of the first Taylor coefficient
of the forward coordinate map. -/
private theorem curry_ftaylorSeriesWithin_comp_fderivWithin_symm
    (f : M ≃ₘ^n⟮I, J⟯ N) {x : M} {y : N} {w : F}
    (hn : n ≠ 0) (hw : w ∈ (extChartAt J y).target)
    (hf : f.symm ((extChartAt J y).symm w) ∈ (extChartAt I x).source) :
    (continuousMultilinearCurryFin1 𝕜 E F
      (ftaylorSeriesWithin 𝕜 (extChartAt J y ∘ f ∘ (extChartAt I x).symm)
        (extChartAt I x).target (extChartAt I x (f.symm ((extChartAt J y).symm w))) 1)).comp
      (fderivWithin 𝕜 (extChartAt I x ∘ f.symm ∘ (extChartAt J y).symm)
        (extChartAt J y).target w) = .id 𝕜 F := by
  set φ := extChartAt I x with hφdef
  set ψ := extChartAt J y with hψdef
  have hc : continuousMultilinearCurryFin1 𝕜 E F
      (ftaylorSeriesWithin 𝕜 (ψ ∘ f ∘ φ.symm) φ.target (φ (f.symm (ψ.symm w))) 1) =
      fderivWithin 𝕜 (ψ ∘ f ∘ φ.symm) φ.target (φ (f.symm (ψ.symm w))) := by
    ext u
    exact iteratedFDerivWithin_one_apply
      ((uniqueDiffOn_extChartAt_target x) _ (φ.map_source hf)) _
  rw [hc]
  have hss : f.symm.symm = f := Diffeomorph.ext fun _ ↦ rfl
  simpa only [hss, ← hφdef, ← hψdef, ψ.right_inv hw] using
    fderivWithin_diffeomorph_chart_symm_comp f.symm hn (ψ.map_target hw) hf

variable {P : Type*} [TopologicalSpace P] {e : P → M ≃ₘ^n⟮I, J⟯ N}

/-- The composite of the inverse and forward coordinate Taylor series is the identity jet at the
moving source point, so it is continuous along any net of inverse images in the source chart. -/
private theorem tendsto_taylorComp_symm_extChartAt
    (he : Continuous fun q : P × N ↦ (e q.1).symm q.2) {p₀ : P} {x : M} {y : N} {w₀ : F}
    (hw₀ : w₀ ∈ (extChartAt J y).target)
    (hf₀ : (e p₀).symm ((extChartAt J y).symm w₀) ∈ (extChartAt I x).source)
    {m : ℕ} (hm : m ≤ n) :
    Tendsto (fun q : P × F ↦
      (ftaylorSeriesWithin 𝕜 (extChartAt I x ∘ (e q.1).symm ∘ (extChartAt J y).symm)
        (extChartAt J y).target q.2).taylorComp
      (ftaylorSeriesWithin 𝕜 (extChartAt J y ∘ e q.1 ∘ (extChartAt I x).symm)
        (extChartAt I x).target
        (extChartAt I x ((e q.1).symm ((extChartAt J y).symm q.2)))) m)
      (𝓝 p₀ ×ˢ 𝓝[(extChartAt J y).target] w₀)
      (𝓝 ((ftaylorSeriesWithin 𝕜 (extChartAt I x ∘ (e p₀).symm ∘ (extChartAt J y).symm)
        (extChartAt J y).target w₀).taylorComp
      (ftaylorSeriesWithin 𝕜 (extChartAt J y ∘ e p₀ ∘ (extChartAt I x).symm)
        (extChartAt I x).target
        (extChartAt I x ((e p₀).symm ((extChartAt J y).symm w₀)))) m)) := by
  obtain ⟨hsrc, hφ⟩ := tendsto_extChartAt_diffeomorph_symm_eval he hw₀ hf₀
  rw [Diffeomorph.taylorComp_symm_extChartAt (e p₀) hw₀ hf₀ hm]
  have hid := (contDiff_id.contDiffOn : ContDiffOn 𝕜 n (id : E → E) (extChartAt I x).target)
    |>.continuousOn_iteratedFDerivWithin hm (uniqueDiffOn_extChartAt_target x)
  apply (hid _ ((extChartAt I x).map_source hf₀)).tendsto.comp hφ |>.congr'
  filter_upwards [hsrc, tendsto_snd.eventually self_mem_nhdsWithin] with q hq hw
  exact (Diffeomorph.taylorComp_symm_extChartAt (e q.1) hw hq hm).symm

variable [LocallyCompactSpace E]

/-- Every inverse coordinate derivative varies continuously with the parameter of the family and
the point of the target chart, including boundary and corner points. -/
theorem tendsto_iteratedFDerivWithin_diffeomorph_symm_extChartAt
    (hc : Continuous fun p ↦ (e p).toContMDiffMap)
    (he : Continuous fun q : P × N ↦ (e q.1).symm q.2) {p₀ : P} {x : M} {y : N} {w₀ : F}
    (hw₀ : w₀ ∈ (extChartAt J y).target)
    (hf₀ : (e p₀).symm ((extChartAt J y).symm w₀) ∈ (extChartAt I x).source)
    {m : ℕ} (hm : m ≤ n) :
    Tendsto (fun q : P × F ↦
      iteratedFDerivWithin 𝕜 m (extChartAt I x ∘ (e q.1).symm ∘ (extChartAt J y).symm)
        (extChartAt J y).target q.2)
      (𝓝 p₀ ×ˢ 𝓝[(extChartAt J y).target] w₀)
      (𝓝 (iteratedFDerivWithin 𝕜 m (extChartAt I x ∘ (e p₀).symm ∘ (extChartAt J y).symm)
        (extChartAt J y).target w₀)) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    set φ := extChartAt I x
    set ψ := extChartAt J y
    -- Track the inverse image in a fixed source chart; this also settles order zero.
    let f₀ := e p₀
    let z₀ := f₀.symm (ψ.symm w₀)
    let l := 𝓝 p₀ ×ˢ 𝓝[ψ.target] w₀
    let v := fun q : P × F ↦ (e q.1).symm (ψ.symm q.2)
    obtain ⟨hsrc, hφ⟩ := tendsto_extChartAt_diffeomorph_symm_eval he hw₀ hf₀
    rcases m with _ | m
    · have h := ((continuousMultilinearCurryFin0 𝕜 F E).symm.continuous.tendsto _).comp
        (tendsto_nhdsWithin_iff.mp hφ).1
      simpa only [iteratedFDerivWithin_zero_eq_comp, Function.comp_def] using h
    have h1 : (1 : ℕ∞ω) ≤ m + 1 := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
    have hn : 1 ≤ n := h1.trans hm
    have hn' : n ≠ 0 := by rintro rfl; simp at hn
    have hvis := diffeomorph_toContMDiffMap_symm_extChartAt_mem_source hw₀ hf₀
    -- All forward jets can be evaluated continuously at this moving inverse image.
    have hforward : Tendsto (fun q : P × F ↦ ((e q.1).toContMDiffMap, φ (v q))) l
        (𝓝 f₀.toContMDiffMap ×ˢ 𝓝[φ.target] (φ z₀)) :=
      (hc.continuousAt.tendsto.comp (tendsto_fst : Tendsto Prod.fst l (𝓝 p₀))).prodMk hφ
    let q := fun a : P × F ↦ ftaylorSeriesWithin 𝕜 (φ ∘ (e a.1).symm ∘ ψ.symm) ψ.target a.2
    let p := fun a : P × F ↦ ftaylorSeriesWithin 𝕜 (ψ ∘ e a.1 ∘ φ.symm) φ.target (φ (v a))
    let q₀ := ftaylorSeriesWithin 𝕜 (φ ∘ f₀.symm ∘ ψ.symm) ψ.target w₀
    let p₀' := ftaylorSeriesWithin 𝕜 (ψ ∘ f₀ ∘ φ.symm) φ.target (φ z₀)
    let A := fun a : P × F ↦ fderivWithin 𝕜 (φ ∘ (e a.1).symm ∘ ψ.symm) ψ.target a.2
    let A₀ := fderivWithin 𝕜 (φ ∘ f₀.symm ∘ ψ.symm) ψ.target w₀
    -- Recover the next inverse coefficient from the lower ones and the identity composite.
    apply Filter.Tendsto.of_taylorComp (q := q) (p := p) (q₀ := q₀) (p₀ := p₀')
      (A := A) (A₀ := A₀) (Nat.zero_lt_succ m)
    · intro k _ hk
      have hk' : (k : ℕ∞ω) ≤ m + 1 := by exact_mod_cast Nat.le_of_lt hk
      exact ih k hk (hk'.trans hm)
    · intro k _ hk
      have hk' : (k : ℕ∞ω) ≤ m + 1 := by exact_mod_cast hk
      simpa only [Diffeomorph.toContMDiffMap, ContMDiffMap.coeFn_mk, Function.comp_def,
        ftaylorSeriesWithin, p, p₀', φ, ψ] using
        (ContMDiffMap.tendsto_iteratedFDerivWithin_extChartAt (φ.map_source hf₀) hvis
          (hk'.trans hm)).comp hforward
    · exact tendsto_taylorComp_symm_extChartAt he hw₀ hf₀ hm
    · exact tendsto_fderivWithin_diffeomorph_symm_extChartAt hc he hn hw₀ hf₀
    · filter_upwards [hsrc, tendsto_snd.eventually self_mem_nhdsWithin] with a ha hw
      exact curry_ftaylorSeriesWithin_comp_fderivWithin_symm (e a.1) hn' hw ha
    · exact curry_ftaylorSeriesWithin_comp_fderivWithin_symm f₀ hn' hw₀ hf₀

end TauCeti

namespace Diffeomorph

section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners 𝕜 F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {n : ℕ∞ω}

variable [LocallyCompactSpace E] [IsManifold I n M] [IsManifold J n N]

/-- **Continuity of inversion along families.** Let `e p` be a family of diffeomorphisms over a
topological space `P`, depending continuously on `p` in the weak Whitney topology, whose inverse
evaluation `(p, y) ↦ (e p)⁻¹ y` is jointly continuous. Then the inverse diffeomorphisms depend
continuously on `p` in the weak Whitney topology, at every differentiability order and for
manifolds with boundary and corners. Neither manifold need be compact. -/
theorem continuous_toContMDiffMap_symm {P : Type*} [TopologicalSpace P]
    {e : P → M ≃ₘ^n⟮I, J⟯ N} (hc : Continuous fun p ↦ (e p).toContMDiffMap)
    (he : Continuous fun q : P × N ↦ (e q.1).symm q.2) :
    Continuous fun p ↦ (e p).symm.toContMDiffMap := by
  refine continuous_iff_continuousAt.mpr fun p₀ ↦ ?_
  refine ContMDiffMap.tendsto_manifoldWeakWhitney_iff.mpr fun y x m hm K hK V hV h₀ ↦ ?_
  simp only [ContMDiffMap.mem_chartJetSet, coe_toContMDiffMap] at h₀ ⊢
  refine hK.eventually_forall_of_forall_eventually fun w hw ↦ ?_
  exact TauCeti.eventually_diffeomorph_symm_extChartAt_source_and he (h₀ w hw).1
    ((TauCeti.tendsto_iteratedFDerivWithin_diffeomorph_symm_extChartAt hc he
      w.property (h₀ w hw).1 hm).eventually (hV.mem_nhds (h₀ w hw).2))

variable [CompactSpace M] [CompactSpace N] [T2Space N]

/-- Inversion of diffeomorphisms is continuous for the weak Whitney topology on compact
manifolds whose source model space is locally compact, at every differentiability order. -/
theorem continuous_symm : Continuous (Diffeomorph.symm : (M ≃ₘ^n⟮I, J⟯ N) → N ≃ₘ^n⟮J, I⟯ M) :=
  continuous_weakWhitney_iff.mpr <| continuous_toContMDiffMap_symm (e := id)
    continuous_toContMDiffMap TauCeti.continuous_diffeomorph_symm_eval

variable [T2Space M]

/-- Self-diffeomorphisms of a compact Hausdorff manifold with a locally compact model space
form a topological group for the weak Whitney topology. -/
theorem isTopologicalGroup : IsTopologicalGroup (M ≃ₘ^n⟮I, I⟯ M) where
  continuous_mul := continuousMul.continuous_mul
  continuous_inv := continuous_symm

scoped[TauCeti.DiffeomorphWeakWhitney] attribute [instance] Diffeomorph.isTopologicalGroup

end

/-! ### The weak Whitney group topology without compactness -/

section GroupTopology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [LocallyCompactSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω} [IsManifold I n M]

/-- The **weak Whitney group topology** on the self-diffeomorphisms of a manifold `M` which need not
be compact: the topology induced by `f ↦ (f, f⁻¹)` from the weak Whitney topology on
`C^n⟮I, M; I, M⟯`. For compact Hausdorff `M` it is `Diffeomorph.weakWhitneyTopology`
(`Diffeomorph.toTopologicalSpace_weakWhitneyGroupTopology`). -/
noncomputable def weakWhitneyGroupTopology : GroupTopology (M ≃ₘ^n⟮I, I⟯ M) where
  toTopologicalSpace := .induced (fun f ↦ (f.toContMDiffMap, f.symm.toContMDiffMap)) inferInstance
  toIsTopologicalGroup := by
    let pair (f : M ≃ₘ^n⟮I, I⟯ M) := (f.toContMDiffMap, f.symm.toContMDiffMap)
    let _ : TopologicalSpace (M ≃ₘ^n⟮I, I⟯ M) := .induced pair inferInstance
    have hc : Continuous fun f : M ≃ₘ^n⟮I, I⟯ M ↦ f.toContMDiffMap :=
      continuous_fst.comp (continuous_induced_dom (f := pair))
    have hs : Continuous fun f : M ≃ₘ^n⟮I, I⟯ M ↦ f.symm.toContMDiffMap :=
      continuous_snd.comp (continuous_induced_dom (f := pair))
    have hcomp := ContMDiffMap.continuous_comp_manifoldWeakWhitney (I := I) (J := I) (I' := I)
      (M := M) (N := M) (P := M) (n := n)
    exact
      { continuous_mul := continuous_induced_rng.2 <|
          (hcomp.comp ((hc.comp continuous_fst).prodMk (hc.comp continuous_snd))).prodMk
            (hcomp.comp ((hs.comp continuous_snd).prodMk (hs.comp continuous_fst)))
        continuous_inv := continuous_induced_rng.2 (hs.prodMk hc) }

/-- A family of diffeomorphisms is continuous for the weak Whitney group topology exactly when the
diffeomorphisms and their inverses are continuous families of `C^n` maps. -/
theorem continuous_weakWhitneyGroupTopology_iff {Q : Type*} [TopologicalSpace Q]
    {f : Q → M ≃ₘ^n⟮I, I⟯ M} :
    Continuous[_, weakWhitneyGroupTopology.toTopologicalSpace] f ↔
      (Continuous fun q ↦ (f q).toContMDiffMap) ∧ Continuous fun q ↦ (f q).symm.toContMDiffMap :=
  continuous_induced_rng.trans continuous_prodMk

/-- The underlying `C^n` map depends continuously on the diffeomorphism for the weak Whitney group
topology. -/
theorem continuous_weakWhitneyGroupTopology_toContMDiffMap :
    Continuous[weakWhitneyGroupTopology.toTopologicalSpace, _]
      (toContMDiffMap : (M ≃ₘ^n⟮I, I⟯ M) → C^n⟮I, M; I, M⟯) := by
  let := (weakWhitneyGroupTopology (I := I) (M := M) (n := n)).toTopologicalSpace
  exact (continuous_weakWhitneyGroupTopology_iff.1 continuous_id).1

/-- On a compact Hausdorff manifold the weak Whitney group topology is the weak Whitney topology,
because inversion is continuous for the latter. -/
theorem toTopologicalSpace_weakWhitneyGroupTopology [CompactSpace M] [T2Space M] :
    (weakWhitneyGroupTopology (I := I) (M := M) (n := n)).toTopologicalSpace =
      weakWhitneyTopology := by
  refine le_antisymm ?_ (continuous_id_iff_le.1 (continuous_weakWhitneyGroupTopology_iff.2
    ⟨continuous_toContMDiffMap, continuous_toContMDiffMap.comp continuous_symm⟩))
  rw [isEmbedding_toContMDiffMap.eq_induced]
  exact continuous_iff_le_induced.1 continuous_weakWhitneyGroupTopology_toContMDiffMap

end GroupTopology

end Diffeomorph
