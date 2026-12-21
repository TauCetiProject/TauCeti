/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Flux.CompactSupport.Endpoint
public import TauCeti.Geometry.Symplectic.Flux.DiagonalChart

/-!
# The compactly supported flux of a path of graphs in the Weinstein chart of the diagonal

Let `σ` be a closed two-form on a manifold `M`, which need not be compact, and let `φ : U ≃ V` be a
chart from an open set `U` of `M × M` to an open set `V` of `T*M` pulling the canonical form
`ω = -dλ` back to `pr₂^* σ - pr₁^* σ`, such as the Weinstein chart of the diagonal of a Hausdorff,
second-countable symplectic manifold
(`TauCeti.SmoothTwoForm.IsSymplectic.exists_diffeomorph_opens_cotangent_diagonal`). For a closed
one-form `θ` whose multiples `t θ`, `t ∈ [0, 1]`, have graphs in `V`, suppose that the images of
these graphs are the graphs of a diffeotopy `h_t` of `M`, parametrized by a second diffeotopy
`f_t`: `φ⁻¹(t θ_x) = (f_t x, h_t (f_t x))`. Its flux is `-[θ] ∈ H¹_dR(M)`
(`Diffeomorph.flux_eq_neg_of_symm_section_smul_eq_graph`). This file proves the compactly
supported refinement:

`Flux_c(h) = -[θ] ∈ H¹_c(M)`

whenever `θ` is compactly supported and `f_t` is the identity outside a compact set `K`
(`Diffeomorph.compactFlux_eq_neg_of_symm_section_smul_eq_graph`). The flux form of `f` minus that of
`h ∘ f` is exactly `θ` (`Diffeomorph.fluxForm_sub_fluxForm_trans_of_symm_section_smul_eq_graph`),
and the flux form of `h ∘ f` is the sum of those of `f` and `h` up to the differential of a function
vanishing at every point which `f` never moves
(`TauCeti.Diffeotopy.exists_fluxForm_trans_sub_sub_eq_mextDerivₗ`), hence vanishing outside `K`.
So the flux form of `h` is `-θ` up to a compactly supported exact form
(`Diffeomorph.fluxForm_add_mem_exactCompactlySupportedForms_of_symm_section_smul_eq_graph`). A
class in `H¹_c(M)` can be nonzero even when its image in `H¹_dR(M)` vanishes, so this does not
follow from the ordinary statement.

When the one-forms vanish outside a fixed compact set `K`, the paths of graphs exist for small
one-forms and every map of them is the identity outside `K`
(`Diffeomorph.eventually_exists_diffeotopy_symm_section_smul_eq_graph_of_isCompact`). Hence:

* for a compactly supported closed one-form `θ` vanishing outside `K` and every `c` near `0`, the
  path of graphs of `t c θ` is a path of symplectomorphisms, each the identity outside `K`, with
  compactly supported flux `-c [θ]`
  (`Diffeomorph.eventually_exists_diffeotopy_compactFlux_eq_neg`);
* let `k_p`, `p ∈ P`, be a smooth family of maps with `k_{p₀} = id`, which for `p` near `p₀` are the
  identity outside `K`. Near `p₀`, if `k_p` preserves `σ`, then the chart reads the graph of `k_p`
  as the graph of a closed one-form `θ_p` vanishing outside `K`, and `k_p` is the end of a path of
  symplectomorphisms, each the identity outside `K`, with compactly supported flux `-[θ_p]`
  (`Diffeomorph.eventually_exists_diffeotopy_final_eq_and_compactFlux_eq_neg`). For a family of
  diffeomorphisms, `k_p` lies in the compactly supported isotopy stabilizer `Symp_(c,0)(M, σ)` and
  its compactly supported endpoint flux is the class of `-[θ_p]` modulo the compactly supported
  flux group (`Diffeomorph.eventually_exists_compactEndpointFlux_eq_neg`).

With Weinstein's chart of the diagonal, on any Hausdorff, second-countable symplectic manifold,
symplectomorphisms of a smooth family through the identity which are the identity outside a fixed
compact set are, near the identity, endpoints of compactly supported symplectic isotopies
(`TauCeti.SmoothTwoForm.IsSymplectic.`
`eventually_mem_compactIsotopyStabilizer_of_mem_diffeomorphStabilizer`).

## Main results

* `Diffeomorph.fluxForm_add_mem_exactCompactlySupportedForms_of_symm_section_smul_eq_graph`,
  `Diffeomorph.compactFlux_eq_neg_of_symm_section_smul_eq_graph`: the compactly supported flux of
  the path of graphs of `t θ` is `-[θ]`.
* `Diffeomorph.eventually_exists_diffeotopy_compactFlux_eq_neg`: for small multiples `c θ` of a
  compactly supported closed one-form the path of graphs exists, is compactly supported, and has
  compactly supported flux `-c [θ]`.
* `Diffeomorph.eventually_exists_diffeotopy_final_eq_and_compactFlux_eq_neg`,
  `Diffeomorph.eventually_exists_compactEndpointFlux_eq_neg`: in a smooth family through the
  identity with a common compact support, a symplectic map near the identity is the end of a
  compactly supported symplectic isotopy, with compactly supported flux and endpoint flux minus the
  class of its one-form in the chart.
* `eventually_mem_compactIsotopyStabilizer_of_mem_diffeomorphStabilizer`, in the namespace
  `TauCeti.SmoothTwoForm.IsSymplectic`: such symplectomorphisms lie in `Symp_(c,0)(M, σ)`.

## References

* A. Banyaga, *Sur la structure du groupe des difféomorphismes qui préservent une forme
  symplectique*, Commentarii Mathematici Helvetici 53 (1978), 174–227, Section II (the flux
  homomorphism with compact supports and the Weinstein chart of the diagonal).
* D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford, 2017,
  Section 10.2 (the flux homomorphism, including its compactly supported version).
-/

public section

noncomputable section

open Bundle Filter Set TopologicalSpace TauCeti
open scoped Manifold ContDiff Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace Diffeomorph

variable {U : Opens (M × M)} {V : Opens (CotangentBundle I M)}
  (φ : U ≃ₘ⟮I.prod I, I.prod 𝓘(ℝ, E →L[ℝ] ℝ)⟯ V) {σ : SmoothTwoForm I M}

/-- **The compactly supported flux form of a path of graphs in the Weinstein chart.** Let
`φ : U ≃ V` pull the canonical form `ω` of `T*M` back to `pr₂^* σ - pr₁^* σ` for a closed two-form
`σ`, let `θ` be a closed one-form whose multiples `t θ`, `t ∈ [0, 1]`, have graphs in `V`, and let
`f_t`, `h_t` be diffeotopies with `φ⁻¹(t θ_x) = (f_t x, h_t (f_t x))`, where every `f_t` is the
identity outside a compact set `K`. Then the flux form of `h` is `-θ` up to the differential of a
compactly supported function. -/
theorem fluxForm_add_mem_exactCompactlySupportedForms_of_symm_section_smul_eq_graph [R1Space M]
    (hφσ : SmoothForm.mpullback φ φ.contMDiff
        (SmoothForm.mpullback (Subtype.val : V → CotangentBundle I M) contMDiff_subtypeVal
          (CotangentBundle.symplecticForm I M)) =
      SmoothForm.mpullback (Subtype.val : U → M × M) contMDiff_subtypeVal (-σ.twistedProd σ))
    (hσ : σ.IsClosed) {θ : SmoothForm I M ℝ 1} (hθ : θ.IsClosed)
    (hV : ∀ (t : unitInterval) x, TotalSpace.mk' (E →L[ℝ] ℝ) x
      (SmoothForm.degreeOneEquiv ((t : ℝ) • θ) x) ∈ V)
    {F G : TauCeti.Diffeotopy I ∞ M}
    (hgraph : ∀ t x, (φ.symm ⟨_, hV t x⟩ : M × M) = (F (t, x), G (t, F (t, x))))
    {K : Set M} (hK : IsCompact K) (hFK : ∀ t, EqOn (fun x ↦ F (t, x)) id Kᶜ) :
    G.fluxForm σ + θ ∈ exactCompactlySupportedForms I M 1 := by
  -- The flux form of `h ∘ f` is that of `h` plus that of `f`, up to `d g` for a function `g`
  -- vanishing wherever `f` never moves, since `h₁^* σ = σ`.
  obtain ⟨g, hg0, hg⟩ := F.exists_fluxForm_trans_sub_sub_eq_mextDerivₗ G hσ
  rw [TauCeti.Diffeotopy.final_def,
    φ.mpullback_timeSlice_eq_of_symm_section_smul_eq_graph hφσ hθ hV hgraph 1] at hg
  have hgc : g ∈ compactlySupportedForms I M 0 :=
    (mem_compactlySupportedForms I).mpr
      (HasCompactSupport.intro hK fun x hx ↦ hg0 x fun t ↦ hFK t hx)
  -- The flux form of `f` minus that of `h ∘ f` is `θ`, so the flux form of `h` plus `θ` is `-d g`.
  rw [← φ.fluxForm_sub_fluxForm_trans_of_symm_section_smul_eq_graph hφσ hV hgraph,
    exactCompactlySupportedForms_succ]
  refine ⟨-g, neg_mem hgc, ?_⟩
  rw [map_neg, ← hg]
  abel

/-- **The compactly supported flux of a path of graphs in the Weinstein chart.** Let `φ : U ≃ V`
pull the canonical form `ω` of `T*M` back to `pr₂^* σ - pr₁^* σ` for a closed two-form `σ`, let `θ`
be a compactly supported closed one-form whose multiples `t θ`, `t ∈ [0, 1]`, have graphs in `V`,
and let `f_t`, `h_t` be diffeotopies with `φ⁻¹(t θ_x) = (f_t x, h_t (f_t x))`, so that the graph of
`h_t` is the image of the graph of `t θ`, where every `f_t` is the identity outside a compact set.
Then the compactly supported flux of the path `h` is `-[θ] ∈ H¹_c(M)`. -/
theorem compactFlux_eq_neg_of_symm_section_smul_eq_graph [R1Space M]
    (hφσ : SmoothForm.mpullback φ φ.contMDiff
        (SmoothForm.mpullback (Subtype.val : V → CotangentBundle I M) contMDiff_subtypeVal
          (CotangentBundle.symplecticForm I M)) =
      SmoothForm.mpullback (Subtype.val : U → M × M) contMDiff_subtypeVal (-σ.twistedProd σ))
    (hσ : σ ∈ closedForms I M 2) {θ : compactlySupportedClosedForms I M 1}
    (hV : ∀ (t : unitInterval) x, TotalSpace.mk' (E →L[ℝ] ℝ) x
      (SmoothForm.degreeOneEquiv ((t : ℝ) • θ.val) x) ∈ V)
    {F G : TauCeti.Diffeotopy I ∞ M}
    (hgraph : ∀ t x, (φ.symm ⟨_, hV t x⟩ : M × M) = (F (t, x), G (t, F (t, x))))
    {K : Set M} (hK : IsCompact K) (hFK : ∀ t, EqOn (fun x ↦ F (t, x)) id Kᶜ)
    (hG : G.final ∈ SmoothForm.diffeomorphStabilizer σ)
    (hc : G.fluxForm σ ∈ compactlySupportedForms I M 1) :
    G.compactFlux ⟨σ, hσ⟩ hG hc = -compactlySupportedDeRhamCohomology.mk I 1 θ := by
  rw [TauCeti.Diffeotopy.compactFlux_def, ← map_neg,
    compactlySupportedDeRhamCohomology.mk_eq_mk_iff, NegMemClass.coe_neg, sub_neg_eq_add]
  exact φ.fluxForm_add_mem_exactCompactlySupportedForms_of_symm_section_smul_eq_graph hφσ
    ((SmoothForm.isClosed_def _).mpr ((mem_closedForms I σ).mp hσ))
    ((SmoothForm.isClosed_def _).mpr
      ((mem_closedForms I θ.val).mp ((mem_compactlySupportedClosedForms I).mp θ.property).2))
    hV hgraph hK hFK

/-- **The path of graphs of a small compactly supported multiple has compactly supported flux
minus its class.** Let `φ : U ≃ V` be a Weinstein chart of the diagonal for a closed two-form `σ`,
sending `(x, x)` to the zero covector at `x` and pulling `ω` back to `pr₂^* σ - pr₁^* σ`. For a
compactly supported closed one-form `θ` vanishing outside a compact set `K` and every `c` near `0`,
the images of the graphs of `t c θ`, `t ∈ [0, 1]`, are the graphs of a path `h_t` of
diffeomorphisms preserving `σ`, each the identity outside `K`, and the compactly supported flux of
`h` is `-c [θ]`. The manifold `M` need not be compact. -/
theorem eventually_exists_diffeotopy_compactFlux_eq_neg [FiniteDimensional ℝ E] [I.Boundaryless]
    [T2Space M]
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    (hφσ : SmoothForm.mpullback φ φ.contMDiff
        (SmoothForm.mpullback (Subtype.val : V → CotangentBundle I M) contMDiff_subtypeVal
          (CotangentBundle.symplecticForm I M)) =
      SmoothForm.mpullback (Subtype.val : U → M × M) contMDiff_subtypeVal (-σ.twistedProd σ))
    (hσ : σ ∈ closedForms I M 2) (θ : compactlySupportedClosedForms I M 1) {K : Set M}
    (hK : IsCompact K) (hθK : ∀ x ∉ K, θ.val.val x = 0) :
    ∀ᶠ c in 𝓝 (0 : ℝ), ∃ (hV : ∀ (t : unitInterval) x, TotalSpace.mk' (E →L[ℝ] ℝ) x
        (SmoothForm.degreeOneEquiv ((t : ℝ) • c • θ.val) x) ∈ V) (F G : TauCeti.Diffeotopy I ∞ M),
      (∀ t x, (φ.symm ⟨_, hV t x⟩ : M × M) = (F (t, x), G (t, F (t, x)))) ∧
      (∀ t, EqOn (fun x ↦ G (t, x)) id Kᶜ) ∧
      (∀ t, G.timeSlice t ∈ SmoothForm.diffeomorphStabilizer σ) ∧
      ∃ (hG : G.final ∈ SmoothForm.diffeomorphStabilizer σ)
        (hc : G.fluxForm σ ∈ compactlySupportedForms I M 1),
        G.compactFlux ⟨σ, hσ⟩ hG hc = -(c • compactlySupportedDeRhamCohomology.mk I 1 θ) := by
  filter_upwards [φ.eventually_exists_diffeotopy_symm_section_smul_eq_graph_of_isCompact hφ₀ hφσ
    (θ := fun c : ℝ ↦ c • θ.val) (CotangentBundle.contMDiff_smul_section θ.val) (zero_smul ℝ _) hK
    (.of_forall fun c x hx ↦ by simp [hθK x hx])] with c ⟨hV, F, G, hgraph, hFK, hGK⟩
  have hθ : (c • θ).val.IsClosed := (SmoothForm.isClosed_def _).mpr
    ((mem_closedForms I _).mp ((mem_compactlySupportedClosedForms I).mp (c • θ).property).2)
  have hslice (t : unitInterval) : G.timeSlice t ∈ SmoothForm.diffeomorphStabilizer σ :=
    SmoothForm.mem_diffeomorphStabilizer.2
      (φ.mpullback_timeSlice_eq_of_symm_section_smul_eq_graph hφσ (θ := (c • θ).val) hθ
        (fun t x ↦ by simpa only [Submodule.coe_smul] using hV t x) (F := F) (G := G)
        (fun t x ↦ by simpa only [Submodule.coe_smul] using hgraph t x) t)
  have hG := SmoothForm.final_mem_diffeomorphStabilizer hslice
  refine ⟨hV, F, G, hgraph, hGK, hslice, hG, G.fluxForm_mem_compactlySupportedForms σ hK hGK, ?_⟩
  rw [← map_smul]
  exact φ.compactFlux_eq_neg_of_symm_section_smul_eq_graph hφσ hσ (θ := c • θ)
    (fun t x ↦ by simpa only [Submodule.coe_smul] using hV t x)
    (fun t x ↦ by simpa only [Submodule.coe_smul] using hgraph t x) hK hFK hG _

variable {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [CompleteSpace EP]
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P]
  [IsManifold IP ∞ P] [BoundarylessManifold IP P]

/-- **Compactly supported symplectic maps near the identity are endpoints of compactly supported
symplectic isotopies.** Let `φ : U ≃ V` be a Weinstein chart of the diagonal for a closed two-form
`σ`, sending `(x, x)` to the zero covector at `x` and pulling `ω` back to `pr₂^* σ - pr₁^* σ`. Let
`k_p`, `p ∈ P`, be a smooth family of maps of `M` with `k_{p₀} = id`, which for `p` near `p₀` are
the identity outside a fixed compact set `K`. For every `p` near `p₀` such that `k_p` preserves
`σ`, there are a compactly supported closed one-form `θ` vanishing outside `K` and a
diffeomorphism `f` with `φ⁻¹(θ_x) = (f x, k_p (f x))`, so that the chart carries the graph of `θ`
onto the graph of `k_p`, and a diffeotopy `h_t`, each map the identity outside `K` and preserving
`σ`, with `h_1 = k_p` and compactly supported flux `-[θ]`. The manifold `M` need not be compact. -/
theorem eventually_exists_diffeotopy_final_eq_and_compactFlux_eq_neg [FiniteDimensional ℝ E]
    [I.Boundaryless] [T2Space M]
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    (hφσ : SmoothForm.mpullback φ φ.contMDiff
        (SmoothForm.mpullback (Subtype.val : V → CotangentBundle I M) contMDiff_subtypeVal
          (CotangentBundle.symplecticForm I M)) =
      SmoothForm.mpullback (Subtype.val : U → M × M) contMDiff_subtypeVal (-σ.twistedProd σ))
    (hσ : σ ∈ closedForms I M 2) {k : P → M → M}
    (hk : ContMDiff (IP.prod I) I ∞ fun q : P × M ↦ k q.1 q.2) {p₀ : P} (hk₀ : ∀ x, k p₀ x = x)
    {K : Set M} (hK : IsCompact K) (hkK : ∀ᶠ p in 𝓝 p₀, ∀ x ∉ K, k p x = x) :
    ∀ᶠ p in 𝓝 p₀,
      SmoothForm.mpullback (k p) (hk.comp (contMDiff_const.prodMk contMDiff_id)) σ = σ →
      ∃ (θ : compactlySupportedClosedForms I M 1) (hV : ∀ x, TotalSpace.mk' (E →L[ℝ] ℝ) x
          (SmoothForm.degreeOneEquiv θ.val x) ∈ V) (f : M ≃ₘ⟮I, I⟯ M),
        (∀ x ∉ K, θ.val.val x = 0) ∧ (∀ x, (φ.symm ⟨_, hV x⟩ : M × M) = (f x, k p (f x))) ∧
        ∃ G : TauCeti.Diffeotopy I ∞ M, (∀ t, EqOn (fun x ↦ G (t, x)) id Kᶜ) ∧
          (∀ t, G.timeSlice t ∈ SmoothForm.diffeomorphStabilizer σ) ∧ ⇑G.final = k p ∧
          ∃ (hG : G.final ∈ SmoothForm.diffeomorphStabilizer σ)
            (hc : G.fluxForm σ ∈ compactlySupportedForms I M 1),
            G.compactFlux ⟨σ, hσ⟩ hG hc = -compactlySupportedDeRhamCohomology.mk I 1 θ := by
  obtain ⟨W, hp₀, θ, hθ, hθ₀, hθK, hV, f, -, hgraph⟩ :=
    φ.exists_contMDiff_symm_section_eq_graph_of_isCompact hφ₀ hk hk₀ hK hkK
  -- For `p` near `p₀`, the images of the graphs of `t θ_p` are the graphs of a path `h_t`, and
  -- both this path and its parametrization are the identity outside `K`.
  have hpath : ∀ᶠ p in 𝓝 p₀, ∃ hp : p ∈ W, ∃ (hV' : ∀ (t : unitInterval) x,
      TotalSpace.mk' (E →L[ℝ] ℝ) x (SmoothForm.degreeOneEquiv ((t : ℝ) • θ ⟨p, hp⟩) x) ∈ V)
      (F G : TauCeti.Diffeotopy I ∞ M),
      (∀ t x, (φ.symm ⟨_, hV' t x⟩ : M × M) = (F (t, x), G (t, F (t, x)))) ∧
      (∀ t, EqOn (fun x ↦ F (t, x)) id Kᶜ) ∧ ∀ t, EqOn (fun x ↦ G (t, x)) id Kᶜ := by
    rw [← map_nhds_subtypeVal_eq_nhds hp₀ (W.isOpen.mem_nhds hp₀)]
    exact Filter.eventually_map.2
      ((φ.eventually_exists_diffeotopy_symm_section_smul_eq_graph_of_isCompact hφ₀ hφσ hθ hθ₀ hK
        (.of_forall hθK)).mono fun q hq ↦ ⟨q.property, hq⟩)
  filter_upwards [hpath] with p ⟨hp, hV', F, G, hgr, hFK, hGK⟩ hkσ
  set q : W := ⟨p, hp⟩
  have hfin : ⇑G.final = k p := φ.final_eq_of_symm_section_smul_eq_graph (hV q) (hgraph q) hV' hgr
  -- Since `h_1 = k_p` preserves `σ`, the one-form `θ_p` is closed; it vanishes outside `K`.
  have hθc : (θ q).IsClosed := by
    refine (φ.mpullback_eq_iff_isClosed_of_symm_section_eq_graph hφσ (hV q) (f := f q)
      (h := G.final) fun x ↦ by rw [hgraph q x, hfin]).1 ?_
    exact (SmoothForm.mpullback_congr _ _ hfin σ).trans hkσ
  let θc : compactlySupportedClosedForms I M 1 :=
    ⟨θ q, (mem_compactlySupportedClosedForms I).mpr
      ⟨(mem_compactlySupportedForms I).mpr (HasCompactSupport.intro hK (hθK q)),
        hθc.mem_closedForms⟩⟩
  have hslice (t : unitInterval) : G.timeSlice t ∈ SmoothForm.diffeomorphStabilizer σ :=
    SmoothForm.mem_diffeomorphStabilizer.2
      (φ.mpullback_timeSlice_eq_of_symm_section_smul_eq_graph hφσ hθc hV' hgr t)
  have hG := SmoothForm.final_mem_diffeomorphStabilizer hslice
  exact ⟨θc, hV q, f q, hθK q, hgraph q, G, hGK, hslice, hfin, hG,
    G.fluxForm_mem_compactlySupportedForms σ hK hGK,
    φ.compactFlux_eq_neg_of_symm_section_smul_eq_graph hφσ hσ (θ := θc) hV' hgr hK hFK hG _⟩

/-- **The compactly supported endpoint flux of a compactly supported symplectomorphism near the
identity, read in the Weinstein chart.** Let `φ : U ≃ V` be a Weinstein chart of the diagonal for a
closed two-form `σ`, sending `(x, x)` to the zero covector at `x` and pulling `ω` back to
`pr₂^* σ - pr₁^* σ`. Let `k_p`, `p ∈ P`, be a smooth family of diffeomorphisms of `M` with
`k_{p₀} = id`, which for `p` near `p₀` are the identity outside a fixed compact set `K`. For every
`p` near `p₀` such that `k_p` preserves `σ`, `k_p` lies in the compactly supported isotopy
stabilizer of `σ`, and its compactly supported endpoint flux is the class of `-[θ]` modulo the
compactly supported flux group, where `θ` is the compactly supported closed one-form whose graph
the chart carries onto the graph of `k_p`. -/
theorem eventually_exists_compactEndpointFlux_eq_neg [FiniteDimensional ℝ E] [I.Boundaryless]
    [T2Space M]
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    (hφσ : SmoothForm.mpullback φ φ.contMDiff
        (SmoothForm.mpullback (Subtype.val : V → CotangentBundle I M) contMDiff_subtypeVal
          (CotangentBundle.symplecticForm I M)) =
      SmoothForm.mpullback (Subtype.val : U → M × M) contMDiff_subtypeVal (-σ.twistedProd σ))
    (hσ : σ ∈ closedForms I M 2) {k : P → M ≃ₘ⟮I, I⟯ M}
    (hk : ContMDiff (IP.prod I) I ∞ fun q : P × M ↦ k q.1 q.2) {p₀ : P} (hk₀ : ∀ x, k p₀ x = x)
    {K : Set M} (hK : IsCompact K) (hkK : ∀ᶠ p in 𝓝 p₀, ∀ x ∉ K, k p x = x) :
    ∀ᶠ p in 𝓝 p₀, k p ∈ SmoothForm.diffeomorphStabilizer σ →
      ∃ (θ : compactlySupportedClosedForms I M 1) (hV : ∀ x, TotalSpace.mk' (E →L[ℝ] ℝ) x
          (SmoothForm.degreeOneEquiv θ.val x) ∈ V) (f : M ≃ₘ⟮I, I⟯ M),
        (∀ x ∉ K, θ.val.val x = 0) ∧ (∀ x, (φ.symm ⟨_, hV x⟩ : M × M) = (f x, k p (f x))) ∧
        ∃ h : k p ∈ SmoothForm.compactIsotopyStabilizer σ,
          compactEndpointFlux ⟨σ, hσ⟩ ⟨k p, h⟩ = Multiplicative.ofAdd
            ((-compactlySupportedDeRhamCohomology.mk I 1 θ :
                compactlySupportedDeRhamCohomology I M 1) :
              compactlySupportedDeRhamCohomology I M 1 ⧸ compactFluxGroup ⟨σ, hσ⟩) := by
  filter_upwards [φ.eventually_exists_diffeotopy_final_eq_and_compactFlux_eq_neg hφ₀ hφσ hσ
    (k := fun p ↦ ⇑(k p)) hk hk₀ hK hkK] with p hp hkσ
  obtain ⟨θ, hV, f, hθK, hgraph, G, hGK, hslice, hfin, hG, hc, hflux⟩ :=
    hp (SmoothForm.mem_diffeomorphStabilizer.1 hkσ)
  have hfin' : G.final = k p := Diffeomorph.ext (congrFun hfin)
  refine ⟨θ, hV, f, hθK, hgraph,
    hfin' ▸ SmoothForm.final_mem_compactIsotopyStabilizer hK hGK hslice, ?_⟩
  rw [compactEndpointFlux_apply _ hK hGK hslice hfin' hc, hflux]

end Diffeomorph

namespace TauCeti.SmoothTwoForm.IsSymplectic

variable {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [CompleteSpace EP]
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P]
  [IsManifold IP ∞ P] [BoundarylessManifold IP P]

/-- **Compactly supported symplectomorphisms near the identity lie in `Symp_(c,0)`.** Let `σ` be
a symplectic form on a Hausdorff, second-countable manifold `M`, which need not be compact, and
let `k_p`, `p ∈ P`, be a smooth family of diffeomorphisms of `M` with `k_{p₀} = id`, which for `p`
near `p₀` are the identity outside a fixed compact set `K`. Then for every `p` near `p₀` such that
`k_p` preserves `σ`, `k_p` is the final map of a smooth diffeotopy preserving `σ` at every time and
equal to the identity outside a compact set: it lies in `Symp_(c,0)(M, σ)`. -/
theorem eventually_mem_compactIsotopyStabilizer_of_mem_diffeomorphStabilizer
    [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [SecondCountableTopology M]
    {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic) {k : P → M ≃ₘ⟮I, I⟯ M}
    (hk : ContMDiff (IP.prod I) I ∞ fun q : P × M ↦ k q.1 q.2) {p₀ : P} (hk₀ : ∀ x, k p₀ x = x)
    {K : Set M} (hK : IsCompact K) (hkK : ∀ᶠ p in 𝓝 p₀, ∀ x ∉ K, k p x = x) :
    ∀ᶠ p in 𝓝 p₀, k p ∈ SmoothForm.diffeomorphStabilizer σ →
      k p ∈ SmoothForm.compactIsotopyStabilizer σ := by
  obtain ⟨U, V, φ, hφ₀, hφσ⟩ := hσ.exists_diffeomorph_opens_cotangent_diagonal
  have hσc : σ ∈ closedForms I M 2 := hσ.isClosed.mem_closedForms
  filter_upwards [φ.eventually_exists_compactEndpointFlux_eq_neg
    (fun x ↦ (hφ₀ x).imp fun _ h ↦ h.1) hφσ hσc hk hk₀ hK hkK] with p hp hkσ
  obtain ⟨-, -, -, -, -, h, -⟩ := hp hkσ
  exact h

end TauCeti.SmoothTwoForm.IsSymplectic
