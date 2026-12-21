/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.PathClass
public import TauCeti.Geometry.Symplectic.Flux.DiagonalChart.WeakWhitney
import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Family

/-!
# Short symplectic isotopies with the same end are homotopic through symplectic isotopies

Let `σ` be a symplectic form on a compact manifold `M`, and let `Symp(M, σ)` be the group of
diffeomorphisms preserving `σ` (`TauCeti.SmoothForm.diffeomorphStabilizer σ`). This file proves
that there is a neighbourhood `N` of the identity in the group of diffeomorphisms of `M`, with the
weak Whitney (`C^∞`) topology, such that any two smooth symplectic isotopies `ψ_t` and `ψ'_t` with
the same final map, all of whose maps lie in `N`, are homotopic with fixed ends through symplectic
isotopies (`TauCeti.SmoothTwoForm.IsSymplectic.exists_mem_nhds_homotopicWith`). In other words,
they have the same path class (`TauCeti.Diffeotopy.PathClass.mk_eq_mk_iff`).

This is the local statement behind the comparison of the path classes of smooth symplectic
isotopies with the homotopy classes of continuous paths in `Symp(M, σ)`: a continuous homotopy
between two paths is cut into small squares, and the boundary of each square is a short loop.
That comparison is not made here.

**The chart.** Fix a Weinstein chart `φ : U ≃ V` of the diagonal
(`TauCeti.SmoothTwoForm.IsSymplectic.exists_diffeomorph_opens_cotangent_diagonal`), sending `(x, x)`
to the zero covector at `x` and pulling the canonical form `ω` of `T*M` back to
`pr₂^* σ - pr₁^* σ`. A map `g` near the identity is read in it as the one-form `θ_g` whose graph
`φ⁻¹` carries onto the graph of `g`, and `g` preserves `σ` exactly when `θ_g` is closed
(`Diffeomorph.mpullback_eq_iff_isClosed_of_symm_section_eq_graph`). The neighbourhood `N` consists
of the maps `g` for which the multiples `a θ_g`, `a ∈ [-1, 2]`, are still carried onto graphs of
diffeomorphisms.

**The homotopy.** Let `ψ_t` be a symplectic isotopy in `N` ending at `g`. After a reparametrization
fixing both ends, which does not change its class (`TauCeti.Diffeotopy.reparam_homotopicWith`),
it is the restriction of a family `ψ_u`, `u ∈ ℝ`, jointly smooth with its inverses
(`TauCeti.Diffeotopy.exists_reparam_timeSlice_eq_comp`). Its one-forms `θ_u` form a smooth family
of closed one-forms (`Diffeomorph.exists_contMDiff_symm_section_eq_graph_of_proj`), and the maps
`h_(a, u)` whose graphs are the images of the graphs of `a θ_u` form a smooth two-parameter family
of symplectomorphisms (`Diffeomorph.contMDiff_family_of_symm_section_eq_graph`), with
`h_(1, u) = ψ_u`, `h_(0, u) = id`, `h_(a, 0) = id` and `h_(a, 1)` the map read from `a θ_g`.
Two squares of parameters then give homotopies through symplectic isotopies
(`TauCeti.Diffeotopy.homotopicWith_of_contMDiff`): from `t ↦ h_(1, t) = ψ_t` to the diagonal
path `t ↦ h_(t, t)`, through `t ↦ h_(1 - s + s t, t)`, and from the diagonal path to the path of
graphs `t ↦ h_(t, 1)` of `t θ_g`, through `t ↦ h_(t, (1 - s) t + s)`. The last path only depends on
`g`, so two isotopies in `N` with the same end are both homotopic to it.

## Main results

* `Diffeomorph.exists_mem_nhds_homotopicWith`: for a Weinstein chart of the diagonal, symplectic
  isotopies near the identity with the same end are homotopic through symplectic isotopies.
* `TauCeti.SmoothTwoForm.IsSymplectic.exists_mem_nhds_homotopicWith`: the same on a compact
  symplectic manifold, for a neighbourhood of the identity in the weak Whitney topology.

## References

* D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford, 2017,
  Section 10.2 (the universal cover of the identity component of the symplectomorphism group).
* A. Weinstein, *Symplectic manifolds and their Lagrangian submanifolds*, Advances in Mathematics
  6 (1971), 329–346 (the chart of the symplectomorphism group near the identity).
-/

public section

noncomputable section

open Bundle Filter Set TopologicalSpace TauCeti
open scoped Manifold ContDiff Topology TauCeti.ManifoldWeakWhitney TauCeti.DiffeomorphWeakWhitney

namespace Diffeomorph

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
  {σ : SmoothTwoForm I M} {U : Opens (M × M)} {V : Opens (CotangentBundle I M)}
  (φ : U ≃ₘ⟮I.prod I, I.prod 𝓘(ℝ, E →L[ℝ] ℝ)⟯ V)

/-- The maps `g` read in the chart `φ` as a one-form `θ` whose multiples `a θ`, `a ∈ [-1, 2]`, are
still carried by `φ⁻¹` onto graphs of diffeomorphisms. -/
private def IsShort (g : M ≃ₘ⟮I, I⟯ M) : Prop :=
  ∃ (θ : SmoothForm I M ℝ 1) (hV : ∀ x, TotalSpace.mk' (E →L[ℝ] ℝ) x
      (SmoothForm.degreeOneEquiv θ x) ∈ V) (f : M ≃ₘ⟮I, I⟯ M),
    (∀ x, (φ.symm ⟨_, hV x⟩ : M × M) = (f x, g (f x))) ∧
    ∀ a ∈ Icc (-1 : ℝ) 2, ∃ (hV : ∀ x, TotalSpace.mk' (E →L[ℝ] ℝ) x
      (SmoothForm.degreeOneEquiv (a • θ) x) ∈ V) (f h : M ≃ₘ⟮I, I⟯ M),
      ∀ x, (φ.symm ⟨_, hV x⟩ : M × M) = (f x, h (f x))

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- The image under `φ⁻¹` of the graph of a one-form determines the map whose graph it is. -/
private theorem eq_of_symm_section_eq_graph {α β : SmoothForm I M ℝ 1} (hαβ : α = β)
    (hα : ∀ x, TotalSpace.mk' (E →L[ℝ] ℝ) x (SmoothForm.degreeOneEquiv α x) ∈ V)
    (hβ : ∀ x, TotalSpace.mk' (E →L[ℝ] ℝ) x (SmoothForm.degreeOneEquiv β x) ∈ V)
    {f h f' h' : M ≃ₘ⟮I, I⟯ M} (hgr : ∀ x, (φ.symm ⟨_, hα x⟩ : M × M) = (f x, h (f x)))
    (hgr' : ∀ x, (φ.symm ⟨_, hβ x⟩ : M × M) = (f' x, h' (f' x))) : h = h' := by
  subst hαβ
  refine Diffeomorph.ext fun z ↦ ?_
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj ((hgr (f.symm z)).symm.trans (hgr' (f.symm z)))
  rwa [← h₁, f.apply_symm_apply] at h₂

/-- The maps near the identity whose chart one-forms can be rescaled by `a ∈ [-1, 2]` form a
neighbourhood of the identity. -/
private theorem isShort_mem_nhds
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x) :
    {g : M ≃ₘ⟮I, I⟯ M | IsShort φ g} ∈ 𝓝 (Diffeomorph.refl I M ∞) := by
  rw [isEmbedding_toContMDiffMap.isInducing.nhds_eq_comap, toContMDiffMap_refl]
  refine eventually_comap.2 ?_
  filter_upwards [φ.eventually_exists_smoothForm_symm_section_eq_graph_and_mem hφ₀
    (φ.eventually_forall_smul_exists_symm_section_eq_graph hφ₀
      (isCompact_Icc (a := (-1 : ℝ)) (b := 2)))]
    with k ⟨θ, hV, f, hgraph, hθ⟩ g hgk
  subst hgk
  exact ⟨θ, hV, f, hgraph, hθ θ rfl⟩

omit [CompactSpace M] [T2Space M] in
/-- The one-forms read in the chart from a smooth family `k_u`, `u ∈ ℝ`, of short maps form a smooth
family `θ_u`: the image under `φ⁻¹` of the graph of `θ_u` is the graph of `k_u`, and the multiples
`a θ_u`, `a ∈ [-1, 2]`, are carried onto graphs of diffeomorphisms. -/
private theorem exists_contMDiff_smoothForm_of_forall_isShort {k : ℝ → M ≃ₘ⟮I, I⟯ M}
    (hk : ContMDiff (𝓘(ℝ).prod I) I ∞ fun z : ℝ × M ↦ k z.1 z.2) (hkN : ∀ u, IsShort φ (k u)) :
    ∃ θ : ℝ → SmoothForm I M ℝ 1,
      ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun q : ℝ × M ↦
        TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) q.2
          (SmoothForm.degreeOneEquiv (θ q.1) q.2)) ∧
      ∀ u, ∃ (hV : ∀ x, TotalSpace.mk' (E →L[ℝ] ℝ) x (SmoothForm.degreeOneEquiv (θ u) x) ∈ V)
        (f : M ≃ₘ⟮I, I⟯ M), (∀ x, (φ.symm ⟨_, hV x⟩ : M × M) = (f x, k u (f x))) ∧
        ∀ a ∈ Icc (-1 : ℝ) 2, ∃ (hV : ∀ x, TotalSpace.mk' (E →L[ℝ] ℝ) x
          (SmoothForm.degreeOneEquiv (a • θ u) x) ∈ V) (f h : M ≃ₘ⟮I, I⟯ M),
          ∀ x, (φ.symm ⟨_, hV x⟩ : M × M) = (f x, h (f x)) := by
  choose θ hV f hgr hscal using hkN
  -- The graph of `k_u` lies in `U` and projects to `M` by the inverse of `f_u`.
  have hU (u : (⊤ : Opens ℝ)) (x : M) : (x, k u x) ∈ U := by
    have h := (φ.symm ⟨_, hV u ((f u).symm x)⟩).property
    rwa [hgr, apply_symm_apply] at h
  have hg (u : (⊤ : Opens ℝ)) (x : M) :
      (f u).symm x = (φ ⟨(x, k u x), hU u x⟩ : CotangentBundle I M).proj := by
    have h : φ.symm ⟨_, hV u ((f u).symm x)⟩ = ⟨(x, k u x), hU u x⟩ :=
      Subtype.ext ((hgr u _).trans (by rw [apply_symm_apply]))
    rw [← h, φ.apply_symm_apply]
  -- The smooth family of one-forms read from the `k_u` is `θ`, by uniqueness.
  obtain ⟨θs, hθs, hVθs, hsymm⟩ := φ.exists_contMDiff_symm_section_eq_graph_of_proj
    (k := fun u ↦ ⇑(k u)) hk hU (fun u ↦ (f u).symm) hg
  have hθ (u : ℝ) : θs ⟨u, trivial⟩ = θ u :=
    φ.eq_of_symm_section_mem_graph (hV u) (hVθs ⟨u, trivial⟩) (k := k u)
      (fun z ↦ ⟨(f u).symm z, by rw [hgr, apply_symm_apply]⟩)
      fun x ↦ ⟨_, hsymm ⟨u, trivial⟩ x⟩
  have hW : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ fun u : ℝ ↦ (⟨u, trivial⟩ : (⊤ : Opens ℝ)) :=
    (ContMDiff.subtypeVal_comp_iff (⊤ : Opens ℝ) _).1 contMDiff_id
  exact ⟨θ, (hθs.comp ((hW.comp contMDiff_fst).prodMk contMDiff_snd)).congr fun q ↦ by
    simp only [Function.comp_apply, hθ], fun u ↦ ⟨hV u, f u, hgr u, hscal u⟩⟩

omit [CompactSpace M] [T2Space M] in
/-- The maps whose graphs are the images under `φ⁻¹` of the graphs of the multiples `a θ_u` of a
smooth family of closed one-forms form a smooth two-parameter family of diffeomorphisms preserving
`σ`. -/
private theorem exists_contMDiff_family_smul
    (hφσ : SmoothForm.mpullback φ φ.contMDiff
        (SmoothForm.mpullback (Subtype.val : V → CotangentBundle I M) contMDiff_subtypeVal
          (CotangentBundle.symplecticForm I M)) =
      SmoothForm.mpullback (Subtype.val : U → M × M) contMDiff_subtypeVal (-σ.twistedProd σ))
    {B : Opens ℝ} {θ : ℝ → SmoothForm I M ℝ 1}
    (hθ : ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ fun q : ℝ × M ↦
      TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) q.2
        (SmoothForm.degreeOneEquiv (θ q.1) q.2))
    (hθc : ∀ u, (θ u).IsClosed)
    (hscal : ∀ p : B × ℝ, ∃ (hV : ∀ x, TotalSpace.mk' (E →L[ℝ] ℝ) x
      (SmoothForm.degreeOneEquiv ((p.1 : ℝ) • θ p.2) x) ∈ V) (f h : M ≃ₘ⟮I, I⟯ M),
      ∀ x, (φ.symm ⟨_, hV x⟩ : M × M) = (f x, h (f x))) :
    ∃ h : B × ℝ → M ≃ₘ⟮I, I⟯ M,
      ContMDiff ((𝓘(ℝ).prod 𝓘(ℝ)).prod I) I ∞ (fun z : (B × ℝ) × M ↦ h z.1 z.2) ∧
      (∀ p, h p ∈ SmoothForm.diffeomorphStabilizer σ) ∧
      ∀ p, ∃ (hV : ∀ x, TotalSpace.mk' (E →L[ℝ] ℝ) x
        (SmoothForm.degreeOneEquiv ((p.1 : ℝ) • θ p.2) x) ∈ V) (f : M ≃ₘ⟮I, I⟯ M),
        ∀ x, (φ.symm ⟨_, hV x⟩ : M × M) = (f x, h p (f x)) := by
  choose hV f h hgr using hscal
  have hα : ContMDiff ((𝓘(ℝ).prod 𝓘(ℝ)).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      fun q : (B × ℝ) × M ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) q.2
          (SmoothForm.degreeOneEquiv ((q.1.1 : ℝ) • θ q.1.2) q.2) :=
    ((contMDiff_subtypeVal.comp (contMDiff_fst.comp contMDiff_fst)).smul_totalSpace
      (𝕜' := ℝ) (n := ∞) (hθ.comp ((contMDiff_snd.comp contMDiff_fst).prodMk
        contMDiff_snd))).congr fun q ↦ by simp [map_smul]
  -- A multiple of a closed one-form is closed, so its graph is read as a symplectomorphism.
  exact ⟨h, (φ.contMDiff_family_of_symm_section_eq_graph hα hV f h hgr).2, fun p ↦
    SmoothForm.mem_diffeomorphStabilizer.2
      ((φ.mpullback_eq_iff_isClosed_of_symm_section_eq_graph hφσ (hV p) (hgr p)).2
        ((hθc p.2).smul _)), fun p ↦ ⟨hV p, f p, hgr p⟩⟩

omit [CompactSpace M] [T2Space M] in
/-- **A short symplectic isotopy is homotopic to the path of graphs of its end.** Let `Φ` be a
diffeotopy through diffeomorphisms preserving `σ`, all of whose maps are short for the chart `φ`,
and let `θ` be the one-form read in the chart from its final map. Then `Φ` is homotopic, through
diffeotopies preserving `σ`, to the diffeotopy `G` whose maps have as graphs the images under `φ⁻¹`
of the graphs of `t θ`. -/
private theorem homotopicWith_of_forall_isShort
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    (hφσ : SmoothForm.mpullback φ φ.contMDiff
        (SmoothForm.mpullback (Subtype.val : V → CotangentBundle I M) contMDiff_subtypeVal
          (CotangentBundle.symplecticForm I M)) =
      SmoothForm.mpullback (Subtype.val : U → M × M) contMDiff_subtypeVal (-σ.twistedProd σ))
    {Φ : TauCeti.Diffeotopy I ∞ M}
    (hΦ : Φ ∈ TauCeti.Diffeotopy.sliceSubgroup (SmoothForm.diffeomorphStabilizer σ))
    (hΦN : ∀ t, IsShort φ (Φ.timeSlice t)) {θ : SmoothForm I M ℝ 1}
    (hV : ∀ x, TotalSpace.mk' (E →L[ℝ] ℝ) x (SmoothForm.degreeOneEquiv θ x) ∈ V)
    {f : M ≃ₘ⟮I, I⟯ M} (hgraph : ∀ x, (φ.symm ⟨_, hV x⟩ : M × M) = (f x, Φ.final (f x)))
    (hV' : ∀ (t : unitInterval) x, TotalSpace.mk' (E →L[ℝ] ℝ) x
      (SmoothForm.degreeOneEquiv ((t : ℝ) • θ) x) ∈ V) {F G : TauCeti.Diffeotopy I ∞ M}
    (hgr : ∀ t x, (φ.symm ⟨_, hV' t x⟩ : M × M) = (F (t, x), G (t, F (t, x)))) :
    TauCeti.Diffeotopy.HomotopicWith (SmoothForm.diffeomorphStabilizer σ) Φ G := by
  -- Up to a reparametrization, `Φ` is the restriction of the family `k_u = Φ_(c u)`, `u ∈ ℝ`.
  obtain ⟨ρ, c, hρ₀, hρ₁, -, hslice, hk, -⟩ := Φ.exists_reparam_timeSlice_eq_comp le_rfl
  have hΦρ := TauCeti.Diffeotopy.reparam_homotopicWith hΦ hρ₀ hρ₁
  refine hΦρ.symm.trans ?_ le_rfl
  have hk₀ := hslice 0
  have hk₁ := hslice 1
  rw [TauCeti.Diffeotopy.timeSlice_zero, Set.Icc.coe_zero] at hk₀
  rw [← TauCeti.Diffeotopy.final_def, hΦρ.final_eq, Set.Icc.coe_one] at hk₁
  -- The one-forms `θ_u` of the `k_u` and the maps `h_(a, u)` read from their multiples.
  obtain ⟨θ', hθ', hgr'⟩ := φ.exists_contMDiff_smoothForm_of_forall_isShort (k := fun u ↦
    Φ.timeSlice (c u)) (hk.congr fun z ↦ Φ.timeSlice_apply _ _) fun u ↦ hΦN (c u)
  choose hV₁ f₁ hgr₁ hscal using hgr'
  let B : Opens ℝ := ⟨Ioo (-1) 2, isOpen_Ioo⟩
  obtain ⟨h, hh, hS, hgr₂⟩ := φ.exists_contMDiff_family_smul hφσ (B := B) hθ' (fun u ↦
    (φ.mpullback_eq_iff_isClosed_of_symm_section_eq_graph hφσ (hV₁ u) (hgr₁ u)).1
      (SmoothForm.mem_diffeomorphStabilizer.1 (TauCeti.Diffeotopy.mem_sliceSubgroup.1 hΦ _)))
    fun p ↦ hscal p.2 p.1 (Ioo_subset_Icc_self p.1.property)
  choose hV₂ f₂ hgr₂ using hgr₂
  -- At `u = 0` the map is the identity, so its one-form vanishes; at `u = 1` it is `θ`.
  have hθ'₀ : θ' 0 = 0 := by
    obtain ⟨h0V, h0⟩ := φ.exists_symm_section_eq_of_eq_zero hφ₀ (α := 0) rfl
    exact φ.eq_of_symm_section_mem_graph h0V (hV₁ 0) (fun z ↦ ⟨z, by rw [h0, ← hk₀]; rfl⟩)
      fun x ↦ ⟨_, hgr₁ 0 x⟩
  have hθ'₁ : θ' 1 = θ := φ.eq_of_symm_section_mem_graph hV (hV₁ 1)
    (fun z ↦ ⟨f.symm z, by rw [hgraph, apply_symm_apply, hk₁]⟩) fun x ↦ ⟨_, hgr₁ 1 x⟩
  have hB : Icc (0 : ℝ) 1 ⊆ B := fun a ha ↦ ⟨by linarith [ha.1], by linarith [ha.2]⟩
  refine TauCeti.Diffeotopy.homotopicWith_of_contMDiff_of_apply_eq_self hB h hh (by simp) le_rfl hS
    (fun p hp x ↦ (φ.apply_eq_self_and_apply_eq_self_of_symm_section_eq_graph hφ₀ (hV₂ p)
      (hgr₂ p x) (by rcases hp with hp | hp <;> simp [hp, hθ'₀])).2) (fun t x ↦ ?_) fun t x ↦ ?_
  · -- Along `a = 1` the maps are the `k_t`.
    rw [← TauCeti.Diffeotopy.timeSlice_apply, hslice, φ.eq_of_symm_section_eq_graph
      (by rw [one_smul]) (hV₂ _) (hV₁ t) (hgr₂ _) (hgr₁ t)]
  · -- Along `u = 1` the maps are read from the multiples `t θ`, as are those of `G`.
    suffices key : ∀ p : B × ℝ, (p.1 : ℝ) = t → p.2 = 1 → G (t, x) = h p x from key _ rfl rfl
    intro p hp₁ hp₂
    rw [← TauCeti.Diffeotopy.timeSlice_apply]
    refine congrFun (φ.timeSlice_eq_of_symm_section_smul_eq_graph hV' hgr t (f := f₂ p)
      (k := h p) fun y ↦ ?_) x
    have hpt : (⟨_, hV' t y⟩ : V) = ⟨_, hV₂ p y⟩ := Subtype.ext (congrArg (fun α ↦
      TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) y
        (SmoothForm.degreeOneEquiv α y)) (by rw [hp₁, hp₂, hθ'₁]))
    rw [hpt, hgr₂]

/-- **Short symplectic isotopies with the same end are homotopic through symplectic isotopies.**
Let `M` be compact and let `φ : U ≃ V` be a Weinstein chart of the diagonal for a two-form `σ`,
sending `(x, x)` to the zero covector at `x` and pulling `ω` back to `pr₂^* σ - pr₁^* σ`. There is
a neighbourhood `N` of the identity in the group of diffeomorphisms of `M`, with the weak Whitney
topology, such that any two smooth isotopies through diffeomorphisms preserving `σ`, with the same
final map and all of whose maps lie in `N`, are homotopic with fixed ends through diffeotopies
preserving `σ`. -/
theorem exists_mem_nhds_homotopicWith
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    (hφσ : SmoothForm.mpullback φ φ.contMDiff
        (SmoothForm.mpullback (Subtype.val : V → CotangentBundle I M) contMDiff_subtypeVal
          (CotangentBundle.symplecticForm I M)) =
      SmoothForm.mpullback (Subtype.val : U → M × M) contMDiff_subtypeVal (-σ.twistedProd σ)) :
    ∃ N ∈ 𝓝 (Diffeomorph.refl I M ∞), ∀ Φ Ψ : TauCeti.Diffeotopy I ∞ M,
      Φ ∈ TauCeti.Diffeotopy.sliceSubgroup (SmoothForm.diffeomorphStabilizer σ) →
      Ψ ∈ TauCeti.Diffeotopy.sliceSubgroup (SmoothForm.diffeomorphStabilizer σ) →
      Φ.final = Ψ.final → (∀ t, Φ.timeSlice t ∈ N) → (∀ t, Ψ.timeSlice t ∈ N) →
      TauCeti.Diffeotopy.HomotopicWith (SmoothForm.diffeomorphStabilizer σ) Φ Ψ := by
  refine ⟨_, φ.isShort_mem_nhds hφ₀, fun Φ Ψ hΦ hΨ hfin hΦN hΨN ↦ ?_⟩
  -- The path of graphs of the multiples `t θ` of the one-form `θ` read from the common end.
  obtain ⟨θ, hV, f, hgraph, hscal⟩ : IsShort φ Φ.final := by
    rw [TauCeti.Diffeotopy.final_def]
    exact hΦN 1
  obtain ⟨hV', F, G, hgr⟩ := φ.exists_diffeotopy_symm_section_smul_eq_graph hφ₀ isOpen_Ioo
    (Icc_subset_Ioo (by norm_num) (by norm_num)) fun s hs ↦ hscal s (Ioo_subset_Icc_self hs)
  exact (φ.homotopicWith_of_forall_isShort hφ₀ hφσ hΦ hΦN hV hgraph hV' hgr).trans
    (φ.homotopicWith_of_forall_isShort hφ₀ hφσ hΨ hΨN hV (hfin ▸ hgraph) hV' hgr).symm le_rfl

end Diffeomorph

namespace TauCeti.SmoothTwoForm.IsSymplectic

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
  {σ : SmoothTwoForm I M}

/-- **Short symplectic isotopies with the same end are homotopic through symplectic isotopies.**
Let `σ` be a symplectic form on a compact manifold `M`. There is a neighbourhood `N` of the
identity in the group of diffeomorphisms of `M`, with the weak Whitney (`C^∞`) topology, such that
any two smooth symplectic isotopies `ψ_t` and `ψ'_t` with `ψ₁ = ψ'₁`, all of whose maps lie in `N`,
are homotopic with fixed ends through symplectic isotopies; so they have the same path class. -/
theorem exists_mem_nhds_homotopicWith (hσ : σ.IsSymplectic) :
    ∃ N ∈ 𝓝 (Diffeomorph.refl I M ∞), ∀ Φ Ψ : Diffeotopy I ∞ M,
      Φ ∈ Diffeotopy.sliceSubgroup (SmoothForm.diffeomorphStabilizer σ) →
      Ψ ∈ Diffeotopy.sliceSubgroup (SmoothForm.diffeomorphStabilizer σ) →
      Φ.final = Ψ.final → (∀ t, Φ.timeSlice t ∈ N) → (∀ t, Ψ.timeSlice t ∈ N) →
      Diffeotopy.HomotopicWith (SmoothForm.diffeomorphStabilizer σ) Φ Ψ := by
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  obtain ⟨U, V, φ, hφ₀, hφσ⟩ := hσ.exists_diffeomorph_opens_cotangent_diagonal
  exact φ.exists_mem_nhds_homotopicWith (fun x ↦ (hφ₀ x).imp fun _ h ↦ h.1) hφσ

end TauCeti.SmoothTwoForm.IsSymplectic
