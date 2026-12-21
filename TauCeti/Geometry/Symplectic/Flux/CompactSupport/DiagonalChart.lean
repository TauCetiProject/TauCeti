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

Let `σ` be a closed two-form on a manifold `M`, which need not be compact, and let `φ : U ≃ V` be
a chart from an open set `U` of `M × M` to an open set `V` of `T*M`, sending each diagonal point
`(x, x)` to the zero covector at `x` and pulling the canonical form `ω = -dλ` back to
`pr₂^* σ - pr₁^* σ`, such as the Weinstein chart of the diagonal of a Hausdorff, second-countable
symplectic manifold
(`TauCeti.SmoothTwoForm.IsSymplectic.exists_diffeomorph_opens_cotangent_diagonal`). For a
compactly supported closed one-form `θ` whose multiples `t θ`, `t ∈ [0, 1]`, have graphs in `V`,
suppose that the images of these graphs are the graphs of a diffeotopy `h_t` of `M`, parametrized
by a second diffeotopy `f_t`:

`φ⁻¹(t θ_x) = (f_t x, h_t (f_t x))`.

Where `θ` vanishes the chart carries the graph of `t θ` to the diagonal, so every `f_t` and `h_t`
is the identity outside the support of `θ`, and `h_t` is a path of symplectomorphisms with common
compact support. This file computes its compactly supported flux in `H¹_c(M)`:

`Flux_c(h) = -[θ]_c`

(`Diffeomorph.compactFlux_eq_neg_of_symm_section_smul_eq_graph`). The ordinary flux `-[θ]` of
`TauCeti.Geometry.Symplectic.Flux.DiagonalChart` is its image under the comparison map
`H¹_c(M) → H¹_dR(M)`, which need not be injective; the refinement is that the flux form of `h`
differs from `-θ` by the differential `d g` of a function `g` which vanishes wherever no `f_t`
moves, so outside the support of `θ`
(`Diffeomorph.exists_fluxForm_add_eq_mextDerivₗ_of_symm_section_smul_eq_graph`). Hence `g` is
compactly supported and `Flux_c(h) + [θ]_c = 0`
(`Diffeomorph.fluxForm_add_mem_exactCompactlySupportedForms_of_symm_section_smul_eq_graph`).

**Small compactly supported forms.** If `θ` vanishes outside a compact set `K`, then for `c` near
`0` the path of graphs of `t c θ` exists, every map of it is the identity outside `K`, and its
compactly supported flux is `-c [θ]_c`
(`Diffeomorph.eventually_exists_diffeotopy_compactFlux_eq_neg`).

**Compactly supported symplectomorphisms near the identity.** Let `k_p`, `p ∈ P`, be a smooth
family of maps of `M` with `k_{p₀} = id`, equal to the identity outside a fixed compact set `K`
for `p` near `p₀`. Near `p₀` the chart reads the graph of `k_p` as the graph of a one-form `θ_p`
vanishing outside `K` (`Diffeomorph.exists_contMDiff_symm_section_eq_graph_of_isCompact`). If
`k_p` preserves `σ`, then `θ_p` is closed, so it is a compactly supported closed form, and the path
of graphs of `t θ_p` is a path `h_t` of symplectomorphisms, each the identity outside `K`, from the
identity to `k_p`, with compactly supported flux `-[θ_p]_c`
(`Diffeomorph.eventually_exists_diffeotopy_final_eq_and_compactFlux_eq_neg`). So `k_p` lies in the
group `Symp_(c,0)(M, σ)` of endpoints of compactly supported symplectic isotopies
(`TauCeti.SmoothForm.compactIsotopyStabilizer`), and its compactly supported endpoint flux is the
class of `-[θ_p]_c` modulo the compactly supported flux group `Γ_(σ,c)`
(`Diffeomorph.eventually_exists_compactEndpointFlux_eq_neg`). With Weinstein's chart of the
diagonal, on every Hausdorff second-countable symplectic manifold, compact or not, the
symplectomorphisms of such a family near the identity lie in `Symp_(c,0)(M, σ)`
(`TauCeti.SmoothTwoForm.IsSymplectic.eventually_mem_compactIsotopyStabilizer_of_mem_diffeomorphStabilizer`).

So for a compactly supported symplectomorphism `k` near the identity, the compactly supported
closed one-form `θ_k` read in the chart determines the compactly supported endpoint flux of `k` as
`-[θ_k]_c`.

**Compact manifolds.** On a compact manifold every family is the identity outside `K = M`, and the
comparison map `H¹_c(M) → H¹_dR(M)` sends the compactly supported flux to the flux, so the
compactly supported statements give the ordinary ones: for a closed one-form `θ` and `c` near
`0`, the path of graphs of `t c θ` is a path of symplectomorphisms with flux `-c [θ]`
(`Diffeomorph.eventually_exists_diffeotopy_flux_eq_neg`), a symplectic map of a smooth family near
the identity is the end of a symplectic isotopy with flux minus the class of its one-form
(`Diffeomorph.eventually_exists_diffeotopy_final_eq_and_flux_eq_neg`), its endpoint flux is that
class modulo the flux group (`Diffeomorph.eventually_exists_endpointFlux_eq_neg`), and it is
symplectically isotopic to the identity (`TauCeti.SmoothTwoForm.IsSymplectic.`
`eventually_mem_isotopyStabilizer_of_mem_diffeomorphStabilizer`).

## Main results

* `Diffeomorph.fluxForm_add_mem_exactCompactlySupportedForms_of_symm_section_smul_eq_graph`,
  `Diffeomorph.compactFlux_eq_neg_of_symm_section_smul_eq_graph`: the path of graphs of `t θ`, for
  a compactly supported closed one-form `θ`, has compactly supported flux `-[θ]_c`.
* `Diffeomorph.compactFlux_eq_neg_of_symm_section_smul_eq_graph_of_isCompact` and its flux-form
  version `Diffeomorph.`
  `fluxForm_add_mem_exactCompactlySupportedForms_of_symm_section_smul_eq_graph_of_isCompact`: the
  same, for any chart pulling `ω` back to `pr₂^* σ - pr₁^* σ`, when the parametrizing diffeotopy
  is the identity outside a compact set.
* `Diffeomorph.eventually_exists_diffeotopy_compactFlux_eq_neg`: for small multiples `c θ` of a
  compactly supported closed one-form, the path of graphs exists, with common compact support and
  compactly supported flux `-c [θ]_c`.
* `Diffeomorph.eventually_exists_diffeotopy_final_eq_of_isCompact`: in a smooth family through the
  identity with common compact support `K`, a symplectic map near the identity is the end of the
  path of graphs of a closed one-form vanishing outside `K`.
* `Diffeomorph.eventually_exists_diffeotopy_final_eq_and_compactFlux_eq_neg`,
  `Diffeomorph.eventually_exists_compactEndpointFlux_eq_neg`: in a smooth family through the
  identity with common compact support, a symplectic map near the identity is the end of a
  compactly supported symplectic isotopy with compactly supported flux, and compactly supported
  endpoint flux, minus the class of its one-form in the chart.
* `eventually_mem_compactIsotopyStabilizer_of_mem_diffeomorphStabilizer`, in the namespace
  `TauCeti.SmoothTwoForm.IsSymplectic`: on a symplectic manifold, compact or not, the
  symplectomorphisms of a smooth family through the identity with common compact support lie, near
  the identity, in `Symp_(c,0)(M, σ)`.
* `Diffeomorph.eventually_exists_diffeotopy_flux_eq_neg`: on a compact manifold, for small
  multiples `c θ` of a closed one-form the path of graphs exists, and has flux `-c [θ]`.
* `Diffeomorph.eventually_exists_diffeotopy_final_eq_and_flux_eq_neg`,
  `Diffeomorph.eventually_exists_endpointFlux_eq_neg`: on a compact manifold, a symplectic map of a
  smooth family near the identity is the end of a diffeotopy preserving `σ`, with flux and endpoint
  flux minus the class of its one-form in the chart.
* `eventually_mem_isotopyStabilizer_of_mem_diffeomorphStabilizer`, in the namespace
  `TauCeti.SmoothTwoForm.IsSymplectic`: on a compact symplectic manifold, symplectomorphisms of a
  smooth family through the identity are, near the identity, symplectically isotopic to the
  identity.

## References

* A. Banyaga, *Sur la structure du groupe des difféomorphismes qui préservent une forme
  symplectique*, Commentarii Mathematici Helvetici 53 (1978), 174–227, Section II (the flux
  homomorphism and the Weinstein chart of the diagonal, for compactly supported
  symplectomorphisms).
* D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford, 2017,
  Section 10.2 (the compactly supported flux homomorphism).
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

/-- **The flux form of a path of graphs of a compactly supported form.** Let `φ : U ≃ V` send
`(x, x)` to the zero covector at `x` and pull the canonical form `ω` of `T*M` back to
`pr₂^* σ - pr₁^* σ` for a closed two-form `σ`, let `θ` be a compactly supported closed one-form
whose multiples `t θ`, `t ∈ [0, 1]`, have graphs in `V`, and let `f_t`, `h_t` be diffeotopies with
`φ⁻¹(t θ_x) = (f_t x, h_t (f_t x))`. Then the flux form of `h` is `-θ` up to the differential of a
compactly supported function. -/
theorem fluxForm_add_mem_exactCompactlySupportedForms_of_symm_section_smul_eq_graph
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    (hφσ : SmoothForm.mpullback φ φ.contMDiff
        (SmoothForm.mpullback (Subtype.val : V → CotangentBundle I M) contMDiff_subtypeVal
          (CotangentBundle.symplecticForm I M)) =
      SmoothForm.mpullback (Subtype.val : U → M × M) contMDiff_subtypeVal (-σ.twistedProd σ))
    (hσ : σ.IsClosed) {θ : SmoothForm I M ℝ 1} (hθ : θ.IsClosed)
    (hθc : θ ∈ compactlySupportedForms I M 1)
    (hV : ∀ (t : unitInterval) x, TotalSpace.mk' (E →L[ℝ] ℝ) x
      (SmoothForm.degreeOneEquiv ((t : ℝ) • θ) x) ∈ V)
    {F G : TauCeti.Diffeotopy I ∞ M}
    (hgraph : ∀ t x, (φ.symm ⟨_, hV t x⟩ : M × M) = (F (t, x), G (t, F (t, x)))) :
    G.fluxForm σ + θ ∈ exactCompactlySupportedForms I M 1 := by
  obtain ⟨g, hg0, hg⟩ :=
    φ.exists_fluxForm_add_eq_mextDerivₗ_of_symm_section_smul_eq_graph hφσ hσ hθ hV hgraph
  -- No `f_t` moves a point outside the support of `θ`, so `g` vanishes there.
  have hgc : g ∈ compactlySupportedForms I M 0 :=
    (mem_compactlySupportedForms I).mpr <| HasCompactSupport.intro'
      ((mem_compactlySupportedForms I).mp hθc) (isClosed_tsupport _) fun x hx ↦ hg0 x fun t ↦
        (φ.apply_eq_self_and_apply_eq_self_of_symm_section_smul_eq_graph hφ₀ hV hgraph
          (image_eq_zero_of_notMem_tsupport hx) t).1
  rw [hg, exactCompactlySupportedForms_succ]
  exact Submodule.mem_map_of_mem hgc

/-- **The compactly supported flux of a path of graphs in the Weinstein chart.** Let `φ : U ≃ V`
send `(x, x)` to the zero covector at `x` and pull the canonical form `ω` of `T*M` back to
`pr₂^* σ - pr₁^* σ` for a closed two-form `σ`, let `θ` be a compactly supported closed one-form
whose multiples `t θ`, `t ∈ [0, 1]`, have graphs in `V`, and let `f_t`, `h_t` be diffeotopies with
`φ⁻¹(t θ_x) = (f_t x, h_t (f_t x))`, so that the graph of `h_t` is the image of the graph of
`t θ`. Then the compactly supported flux of the path `h` is `-[θ]_c`. -/
theorem compactFlux_eq_neg_of_symm_section_smul_eq_graph
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    (hφσ : SmoothForm.mpullback φ φ.contMDiff
        (SmoothForm.mpullback (Subtype.val : V → CotangentBundle I M) contMDiff_subtypeVal
          (CotangentBundle.symplecticForm I M)) =
      SmoothForm.mpullback (Subtype.val : U → M × M) contMDiff_subtypeVal (-σ.twistedProd σ))
    (hσ : σ ∈ closedForms I M 2) {θ : compactlySupportedClosedForms I M 1}
    (hV : ∀ (t : unitInterval) x, TotalSpace.mk' (E →L[ℝ] ℝ) x
      (SmoothForm.degreeOneEquiv ((t : ℝ) • θ.val) x) ∈ V)
    {F G : TauCeti.Diffeotopy I ∞ M}
    (hgraph : ∀ t x, (φ.symm ⟨_, hV t x⟩ : M × M) = (F (t, x), G (t, F (t, x))))
    (hG : G.final ∈ SmoothForm.diffeomorphStabilizer σ)
    (hc : G.fluxForm σ ∈ compactlySupportedForms I M 1) :
    G.compactFlux ⟨σ, hσ⟩ hG hc = -compactlySupportedDeRhamCohomology.mk I 1 θ := by
  obtain ⟨hθc, hθ⟩ := (mem_compactlySupportedClosedForms I).mp θ.property
  rw [TauCeti.Diffeotopy.compactFlux_def, ← map_neg,
    compactlySupportedDeRhamCohomology.mk_eq_mk_iff, NegMemClass.coe_neg, sub_neg_eq_add]
  exact φ.fluxForm_add_mem_exactCompactlySupportedForms_of_symm_section_smul_eq_graph hφ₀ hφσ
    ((SmoothForm.isClosed_def _).mpr ((mem_closedForms I σ).mp hσ))
    ((SmoothForm.isClosed_def _).mpr ((mem_closedForms I θ.val).mp hθ)) hθc hV hgraph

/-- **The compactly supported flux form of a path of graphs with compactly supported
parametrization.** Let `φ : U ≃ V` pull the canonical form `ω` of `T*M` back to
`pr₂^* σ - pr₁^* σ` for a closed two-form `σ`, let `θ` be a closed one-form whose multiples `t θ`,
`t ∈ [0, 1]`, have graphs in `V`, and let `f_t`, `h_t` be diffeotopies with
`φ⁻¹(t θ_x) = (f_t x, h_t (f_t x))`, where every `f_t` is the identity outside a compact set `K`.
Then the flux form of `h` is `-θ` up to the differential of a compactly supported function. Unlike
`Diffeomorph.fluxForm_add_mem_exactCompactlySupportedForms_of_symm_section_smul_eq_graph`, this
does not ask `φ` to send the diagonal to the zero section, nor `θ` to be compactly supported. -/
theorem fluxForm_add_mem_exactCompactlySupportedForms_of_symm_section_smul_eq_graph_of_isCompact
    [R1Space M]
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
  obtain ⟨g, hg0, hg⟩ :=
    φ.exists_fluxForm_add_eq_mextDerivₗ_of_symm_section_smul_eq_graph hφσ hσ hθ hV hgraph
  -- No `f_t` moves a point outside `K`, so `g` vanishes there.
  have hgc : g ∈ compactlySupportedForms I M 0 :=
    (mem_compactlySupportedForms I).mpr
      (HasCompactSupport.intro hK fun x hx ↦ hg0 x fun t ↦ hFK t hx)
  rw [hg, exactCompactlySupportedForms_succ]
  exact Submodule.mem_map_of_mem hgc

/-- **The compactly supported flux of a path of graphs with compactly supported
parametrization.** Let `φ : U ≃ V` pull the canonical form `ω` of `T*M` back to
`pr₂^* σ - pr₁^* σ` for a closed two-form `σ`, let `θ` be a compactly supported closed one-form
whose multiples `t θ`, `t ∈ [0, 1]`, have graphs in `V`, and let `f_t`, `h_t` be diffeotopies with
`φ⁻¹(t θ_x) = (f_t x, h_t (f_t x))`, where every `f_t` is the identity outside a compact set. Then
the compactly supported flux of the path `h` is `-[θ]_c`. Unlike
`Diffeomorph.compactFlux_eq_neg_of_symm_section_smul_eq_graph`, this does not ask `φ` to send the
diagonal to the zero section. -/
theorem compactFlux_eq_neg_of_symm_section_smul_eq_graph_of_isCompact [R1Space M]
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
  exact φ.fluxForm_add_mem_exactCompactlySupportedForms_of_symm_section_smul_eq_graph_of_isCompact
    hφσ ((SmoothForm.isClosed_def _).mpr ((mem_closedForms I σ).mp hσ))
    ((SmoothForm.isClosed_def _).mpr
      ((mem_closedForms I θ.val).mp ((mem_compactlySupportedClosedForms I).mp θ.property).2))
    hV hgraph hK hFK

/-- **The path of graphs of a small multiple of a compactly supported form.** Let `φ : U ≃ V` be a
Weinstein chart of the diagonal for a closed two-form `σ`, sending `(x, x)` to the zero covector
at `x` and pulling `ω` back to `pr₂^* σ - pr₁^* σ`, and let `θ` be a closed one-form vanishing
outside a compact set `K`. For every `c` near `0`, the images of the graphs of `t c θ`,
`t ∈ [0, 1]`, are the graphs of a path `h_t` of diffeomorphisms preserving `σ`, each the identity
outside `K`, and the compactly supported flux of `h` is `-c [θ]_c`. The manifold `M` need not be
compact. -/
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
    (.of_forall fun c x hx ↦ by simp [hθK x hx])] with c ⟨hV, F, G, hgraph, _, hGK⟩
  have hθ : (c • θ).val.IsClosed := (SmoothForm.isClosed_def _).mpr ((mem_closedForms I _).mp
    (compactlySupportedClosedForms_le_closedForms I 1 (c • θ).property))
  have hslice (t : unitInterval) : G.timeSlice t ∈ SmoothForm.diffeomorphStabilizer σ :=
    SmoothForm.mem_diffeomorphStabilizer.2 <| φ.mpullback_timeSlice_eq_of_symm_section_smul_eq_graph
      hφσ (θ := (c • θ).val) hθ (fun t x ↦ by simpa only [Submodule.coe_smul] using hV t x)
      (fun t x ↦ by simpa only [Submodule.coe_smul] using hgraph t x) t
  have hG := SmoothForm.final_mem_diffeomorphStabilizer hslice
  refine ⟨hV, F, G, hgraph, hGK, hslice, hG, G.fluxForm_mem_compactlySupportedForms σ hK hGK, ?_⟩
  rw [← map_smul]
  exact φ.compactFlux_eq_neg_of_symm_section_smul_eq_graph hφ₀ hφσ hσ (θ := c • θ)
    (fun t x ↦ by simpa only [Submodule.coe_smul] using hV t x)
    (fun t x ↦ by simpa only [Submodule.coe_smul] using hgraph t x) hG _

/-- **The path of graphs of a small multiple has flux minus its class.** Let `M` be compact and
let `φ : U ≃ V` be a Weinstein chart of the diagonal for a closed two-form `σ`, sending `(x, x)` to
the zero covector at `x` and pulling `ω` back to `pr₂^* σ - pr₁^* σ`. For a closed one-form `θ`
and every `c` near `0`, the images of the graphs of `t c θ`, `t ∈ [0, 1]`, are the graphs of a
path `h_t` of diffeomorphisms preserving `σ`, and the flux of `h` is `-c [θ]`. This is
`Diffeomorph.eventually_exists_diffeotopy_compactFlux_eq_neg` with `K = M`. -/
theorem eventually_exists_diffeotopy_flux_eq_neg [FiniteDimensional ℝ E] [I.Boundaryless]
    [CompactSpace M] [T2Space M]
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    (hφσ : SmoothForm.mpullback φ φ.contMDiff
        (SmoothForm.mpullback (Subtype.val : V → CotangentBundle I M) contMDiff_subtypeVal
          (CotangentBundle.symplecticForm I M)) =
      SmoothForm.mpullback (Subtype.val : U → M × M) contMDiff_subtypeVal (-σ.twistedProd σ))
    (hσ : σ ∈ closedForms I M 2) (θ : closedForms I M 1) :
    ∀ᶠ c in 𝓝 (0 : ℝ), ∃ (hV : ∀ (t : unitInterval) x, TotalSpace.mk' (E →L[ℝ] ℝ) x
        (SmoothForm.degreeOneEquiv ((t : ℝ) • c • θ.val) x) ∈ V) (F G : TauCeti.Diffeotopy I ∞ M),
      (∀ t x, (φ.symm ⟨_, hV t x⟩ : M × M) = (F (t, x), G (t, F (t, x)))) ∧
      (∀ t, SmoothForm.mpullback (G.timeSlice t) (G.timeSlice t).contMDiff σ = σ) ∧
      ∃ hG : G.final ∈ SmoothForm.diffeomorphStabilizer σ,
        G.flux ⟨σ, hσ⟩ hG = -(c • deRhamCohomology.mk I 1 θ) := by
  let θc : compactlySupportedClosedForms I M 1 :=
    ⟨θ.val, (mem_compactlySupportedClosedForms I).mpr
      ⟨by rw [compactlySupportedForms_eq_top]; exact Submodule.mem_top, θ.property⟩⟩
  filter_upwards [φ.eventually_exists_diffeotopy_compactFlux_eq_neg hφ₀ hφσ hσ θc isCompact_univ
    fun x hx ↦ absurd (mem_univ x) hx] with c ⟨hV, F, G, hgraph, _, hslice, hG, hc, hflux⟩
  refine ⟨hV, F, G, hgraph, fun t ↦ SmoothForm.mem_diffeomorphStabilizer.1 (hslice t), hG, ?_⟩
  rw [← TauCeti.Diffeotopy.toDeRhamCohomology_compactFlux G ⟨σ, hσ⟩ hG hc, hflux, map_neg,
    map_smul, compactlySupportedDeRhamCohomology.toDeRhamCohomology_mk]

variable {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [CompleteSpace EP]
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P]
  [IsManifold IP ∞ P] [BoundarylessManifold IP P]

/-- **Symplectic maps near the identity are ends of paths of graphs.** Let `φ : U ≃ V` be a
Weinstein chart of the diagonal for a two-form `σ`, sending `(x, x)` to the zero covector at `x` and
pulling `ω` back to `pr₂^* σ - pr₁^* σ`. Let `k_p`, `p ∈ P`, be a smooth family of maps of `M` with
`k_{p₀} = id`, which for `p` near `p₀` are the identity outside a fixed compact set `K`. For every
`p` near `p₀` such that `k_p` preserves `σ`, there are a closed one-form `θ` vanishing outside `K`
and a diffeomorphism `f` with `φ⁻¹(θ_x) = (f x, k_p (f x))`, and diffeotopies `f_t`, `h_t`, each
map the identity outside `K`, with `φ⁻¹(t θ_x) = (f_t x, h_t (f_t x))`, every `h_t` preserving `σ`
and `h_1 = k_p`. The manifold `M` need not be compact. -/
theorem eventually_exists_diffeotopy_final_eq_of_isCompact [FiniteDimensional ℝ E]
    [I.Boundaryless] [T2Space M]
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    (hφσ : SmoothForm.mpullback φ φ.contMDiff
        (SmoothForm.mpullback (Subtype.val : V → CotangentBundle I M) contMDiff_subtypeVal
          (CotangentBundle.symplecticForm I M)) =
      SmoothForm.mpullback (Subtype.val : U → M × M) contMDiff_subtypeVal (-σ.twistedProd σ))
    {k : P → M → M} (hk : ContMDiff (IP.prod I) I ∞ fun q : P × M ↦ k q.1 q.2) {p₀ : P}
    (hk₀ : ∀ x, k p₀ x = x) {K : Set M} (hK : IsCompact K)
    (hkK : ∀ᶠ p in 𝓝 p₀, ∀ x ∉ K, k p x = x) :
    ∀ᶠ p in 𝓝 p₀,
      SmoothForm.mpullback (k p) (hk.comp (contMDiff_const.prodMk contMDiff_id)) σ = σ →
      ∃ (θ : SmoothForm I M ℝ 1) (hV : ∀ x, TotalSpace.mk' (E →L[ℝ] ℝ) x
          (SmoothForm.degreeOneEquiv θ x) ∈ V) (f : M ≃ₘ⟮I, I⟯ M),
        θ.IsClosed ∧ (∀ x ∉ K, θ.val x = 0) ∧
        (∀ x, (φ.symm ⟨_, hV x⟩ : M × M) = (f x, k p (f x))) ∧
        ∃ (hV' : ∀ (t : unitInterval) x, TotalSpace.mk' (E →L[ℝ] ℝ) x
            (SmoothForm.degreeOneEquiv ((t : ℝ) • θ) x) ∈ V) (F G : TauCeti.Diffeotopy I ∞ M),
          (∀ t x, (φ.symm ⟨_, hV' t x⟩ : M × M) = (F (t, x), G (t, F (t, x)))) ∧
          (∀ t, EqOn (fun x ↦ F (t, x)) id Kᶜ) ∧ (∀ t, EqOn (fun x ↦ G (t, x)) id Kᶜ) ∧
          (∀ t, G.timeSlice t ∈ SmoothForm.diffeomorphStabilizer σ) ∧ ⇑G.final = k p := by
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
  -- Since `h_1 = k_p` preserves `σ`, the one-form `θ_p` is closed.
  have hθc : (θ q).IsClosed := by
    refine (φ.mpullback_eq_iff_isClosed_of_symm_section_eq_graph hφσ (hV q) (f := f q)
      (h := G.final) fun x ↦ by rw [hgraph q x, hfin]).1 ?_
    exact (SmoothForm.mpullback_congr _ _ hfin σ).trans hkσ
  exact ⟨θ q, hV q, f q, hθc, hθK q, hgraph q, hV', F, G, hgr, hFK, hGK, fun t ↦
    SmoothForm.mem_diffeomorphStabilizer.2
      (φ.mpullback_timeSlice_eq_of_symm_section_smul_eq_graph hφσ hθc hV' hgr t), hfin⟩

/-- **Compactly supported symplectic maps near the identity are endpoints of compactly supported
symplectic isotopies.** Let `φ : U ≃ V` be a Weinstein chart of the diagonal for a closed two-form
`σ`, sending `(x, x)` to the zero covector at `x` and pulling `ω` back to `pr₂^* σ - pr₁^* σ`. Let
`k_p`, `p ∈ P`, be a smooth family of maps of `M` with `k_{p₀} = id`, which for `p` near `p₀` are
the identity outside a fixed compact set `K`. For every `p` near `p₀` such that `k_p` preserves
`σ`, there are a compactly supported closed one-form `θ`, vanishing outside `K`, and a
diffeomorphism `f` with `φ⁻¹(θ_x) = (f x, k_p (f x))`, so that the chart carries the graph of `θ`
onto the graph of `k_p`, and a diffeotopy `h_t`, each map of which is the identity outside `K` and
preserves `σ`, with `h_1 = k_p` and compactly supported flux `-[θ]_c`. The manifold `M` need not be
compact. -/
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
        (∀ x, (φ.symm ⟨_, hV x⟩ : M × M) = (f x, k p (f x))) ∧ (∀ x ∉ K, θ.val.val x = 0) ∧
        ∃ G : TauCeti.Diffeotopy I ∞ M, (∀ t, EqOn (fun x ↦ G (t, x)) id Kᶜ) ∧
          (∀ t, G.timeSlice t ∈ SmoothForm.diffeomorphStabilizer σ) ∧ ⇑G.final = k p ∧
          ∃ (hG : G.final ∈ SmoothForm.diffeomorphStabilizer σ)
            (hc : G.fluxForm σ ∈ compactlySupportedForms I M 1),
            G.compactFlux ⟨σ, hσ⟩ hG hc = -compactlySupportedDeRhamCohomology.mk I 1 θ := by
  filter_upwards [φ.eventually_exists_diffeotopy_final_eq_of_isCompact hφ₀ hφσ hk hk₀ hK hkK]
    with p hp hkσ
  obtain ⟨θ, hV, f, hθc, hθK, hgraph, hV', F, G, hgr, -, hGK, hslice, hfin⟩ := hp hkσ
  let θc : compactlySupportedClosedForms I M 1 :=
    ⟨θ, (mem_compactlySupportedClosedForms I).mpr
      ⟨(mem_compactlySupportedForms I).mpr (HasCompactSupport.intro hK hθK),
        hθc.mem_closedForms⟩⟩
  have hG := SmoothForm.final_mem_diffeomorphStabilizer hslice
  exact ⟨θc, hV, f, hgraph, hθK, G, hGK, hslice, hfin, hG,
    G.fluxForm_mem_compactlySupportedForms σ hK hGK,
    φ.compactFlux_eq_neg_of_symm_section_smul_eq_graph hφ₀ hφσ hσ (θ := θc) hV' hgr hG _⟩

/-- **The compactly supported endpoint flux of a symplectomorphism near the identity, read in the
Weinstein chart.** Let `φ : U ≃ V` be a Weinstein chart of the diagonal for a closed two-form `σ`,
sending `(x, x)` to the zero covector at `x` and pulling `ω` back to `pr₂^* σ - pr₁^* σ`. Let
`k_p`, `p ∈ P`, be a smooth family of diffeomorphisms of `M` with `k_{p₀} = id`, which for `p` near
`p₀` are the identity outside a fixed compact set `K`. For every `p` near `p₀` such that `k_p`
preserves `σ`, `k_p` lies in the compactly supported isotopy stabilizer `Symp_(c,0)(M, σ)`, and
its compactly supported endpoint flux is the class of `-[θ]_c` modulo the compactly supported flux
group, where `θ` is the compactly supported closed one-form whose graph the chart carries onto the
graph of `k_p`. The manifold `M` need not be compact. -/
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
        (∀ x, (φ.symm ⟨_, hV x⟩ : M × M) = (f x, k p (f x))) ∧ (∀ x ∉ K, θ.val.val x = 0) ∧
        ∃ h : k p ∈ SmoothForm.compactIsotopyStabilizer σ,
          compactEndpointFlux ⟨σ, hσ⟩ ⟨k p, h⟩ = Multiplicative.ofAdd
            ((-compactlySupportedDeRhamCohomology.mk I 1 θ :
              compactlySupportedDeRhamCohomology I M 1) :
              compactlySupportedDeRhamCohomology I M 1 ⧸ compactFluxGroup ⟨σ, hσ⟩) := by
  filter_upwards [φ.eventually_exists_diffeotopy_final_eq_and_compactFlux_eq_neg hφ₀ hφσ hσ
    (k := fun p ↦ ⇑(k p)) hk hk₀ hK hkK] with p hp hkσ
  obtain ⟨θ, hV, f, hgraph, hθK, G, hGK, hslice, hfin, hG, hc, hflux⟩ :=
    hp (SmoothForm.mem_diffeomorphStabilizer.1 hkσ)
  have hfin' : G.final = k p := Diffeomorph.ext (congrFun hfin)
  refine ⟨θ, hV, f, hgraph, hθK,
    hfin' ▸ SmoothForm.final_mem_compactIsotopyStabilizer hK hGK hslice, ?_⟩
  rw [compactEndpointFlux_apply _ hK hGK hslice hfin' hc, hflux]

/-- **Symplectic maps near the identity are endpoints of symplectic isotopies.** Let `M` be compact
and let `φ : U ≃ V` be a Weinstein chart of the diagonal for a closed two-form `σ`, sending `(x, x)`
to the zero covector at `x` and pulling `ω` back to `pr₂^* σ - pr₁^* σ`. Let `k_p`, `p ∈ P`, be a
smooth family of maps of `M` with `k_{p₀} = id`. For every `p` near `p₀` such that `k_p` preserves
`σ`, there are a closed one-form `θ` and a diffeomorphism `f` with
`φ⁻¹(θ_x) = (f x, k_p (f x))`, so that the chart carries the graph of `θ` onto the graph of `k_p`,
and a diffeotopy `h_t` preserving `σ` at every time with `h_1 = k_p` and flux `-[θ]`. This is
`Diffeomorph.eventually_exists_diffeotopy_final_eq_and_compactFlux_eq_neg` with `K = M`. -/
theorem eventually_exists_diffeotopy_final_eq_and_flux_eq_neg [FiniteDimensional ℝ E]
    [I.Boundaryless] [CompactSpace M] [T2Space M]
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    (hφσ : SmoothForm.mpullback φ φ.contMDiff
        (SmoothForm.mpullback (Subtype.val : V → CotangentBundle I M) contMDiff_subtypeVal
          (CotangentBundle.symplecticForm I M)) =
      SmoothForm.mpullback (Subtype.val : U → M × M) contMDiff_subtypeVal (-σ.twistedProd σ))
    (hσ : σ ∈ closedForms I M 2) {k : P → M → M}
    (hk : ContMDiff (IP.prod I) I ∞ fun q : P × M ↦ k q.1 q.2) {p₀ : P} (hk₀ : ∀ x, k p₀ x = x) :
    ∀ᶠ p in 𝓝 p₀,
      SmoothForm.mpullback (k p) (hk.comp (contMDiff_const.prodMk contMDiff_id)) σ = σ →
      ∃ (θ : closedForms I M 1) (hV : ∀ x, TotalSpace.mk' (E →L[ℝ] ℝ) x
          (SmoothForm.degreeOneEquiv θ.val x) ∈ V) (f : M ≃ₘ⟮I, I⟯ M),
        (∀ x, (φ.symm ⟨_, hV x⟩ : M × M) = (f x, k p (f x))) ∧
        ∃ G : TauCeti.Diffeotopy I ∞ M,
          (∀ t, G.timeSlice t ∈ SmoothForm.diffeomorphStabilizer σ) ∧ ⇑G.final = k p ∧
          ∃ hG : G.final ∈ SmoothForm.diffeomorphStabilizer σ,
            G.flux ⟨σ, hσ⟩ hG = -deRhamCohomology.mk I 1 θ := by
  filter_upwards [φ.eventually_exists_diffeotopy_final_eq_and_compactFlux_eq_neg hφ₀ hφσ hσ hk hk₀
    isCompact_univ (.of_forall fun _ x hx ↦ absurd (mem_univ x) hx)] with p hp hkσ
  obtain ⟨θ, hV, f, hgraph, -, G, -, hslice, hfin, hG, hc, hflux⟩ := hp hkσ
  refine ⟨⟨θ.val, compactlySupportedClosedForms_le_closedForms I 1 θ.property⟩, hV, f, hgraph, G,
    hslice, hfin, hG, ?_⟩
  rw [← TauCeti.Diffeotopy.toDeRhamCohomology_compactFlux G ⟨σ, hσ⟩ hG hc, hflux, map_neg,
    compactlySupportedDeRhamCohomology.toDeRhamCohomology_mk]

/-- **The endpoint flux of a symplectomorphism near the identity, read in the Weinstein chart.**
Let `M` be compact and let `φ : U ≃ V` be a Weinstein chart of the diagonal for a closed two-form
`σ`, sending `(x, x)` to the zero covector at `x` and pulling `ω` back to `pr₂^* σ - pr₁^* σ`. Let
`k_p`, `p ∈ P`, be a smooth family of diffeomorphisms of `M` with `k_{p₀} = id`. For every `p` near
`p₀` such that `k_p` preserves `σ`, `k_p` lies in the isotopy stabilizer of `σ`, and its endpoint
flux is the class of `-[θ]` modulo the flux group, where `θ` is the closed one-form whose graph
the chart carries onto the graph of `k_p`. -/
theorem eventually_exists_endpointFlux_eq_neg [FiniteDimensional ℝ E] [I.Boundaryless]
    [CompactSpace M] [T2Space M]
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    (hφσ : SmoothForm.mpullback φ φ.contMDiff
        (SmoothForm.mpullback (Subtype.val : V → CotangentBundle I M) contMDiff_subtypeVal
          (CotangentBundle.symplecticForm I M)) =
      SmoothForm.mpullback (Subtype.val : U → M × M) contMDiff_subtypeVal (-σ.twistedProd σ))
    (hσ : σ ∈ closedForms I M 2) {k : P → M ≃ₘ⟮I, I⟯ M}
    (hk : ContMDiff (IP.prod I) I ∞ fun q : P × M ↦ k q.1 q.2) {p₀ : P} (hk₀ : ∀ x, k p₀ x = x) :
    ∀ᶠ p in 𝓝 p₀, k p ∈ SmoothForm.diffeomorphStabilizer σ →
      ∃ (θ : closedForms I M 1) (hV : ∀ x, TotalSpace.mk' (E →L[ℝ] ℝ) x
          (SmoothForm.degreeOneEquiv θ.val x) ∈ V) (f : M ≃ₘ⟮I, I⟯ M),
        (∀ x, (φ.symm ⟨_, hV x⟩ : M × M) = (f x, k p (f x))) ∧
        ∃ h : k p ∈ SmoothForm.isotopyStabilizer σ,
          endpointFlux ⟨σ, hσ⟩ ⟨k p, h⟩ = Multiplicative.ofAdd
            ((-deRhamCohomology.mk I 1 θ : deRhamCohomology I M 1) :
              deRhamCohomology I M 1 ⧸ fluxGroup ⟨σ, hσ⟩) := by
  filter_upwards [φ.eventually_exists_diffeotopy_final_eq_and_flux_eq_neg hφ₀ hφσ hσ
    (k := fun p ↦ ⇑(k p)) hk hk₀] with p hp hkσ
  obtain ⟨θ, hV, f, hgraph, G, hslice, hfin, hG, hflux⟩ :=
    hp (SmoothForm.mem_diffeomorphStabilizer.1 hkσ)
  have hfin' : G.final = k p := Diffeomorph.ext (congrFun hfin)
  refine ⟨θ, hV, f, hgraph, hfin' ▸ SmoothForm.final_mem_isotopyStabilizer hslice, ?_⟩
  rw [endpointFlux_apply _ hslice hfin', hflux]

end Diffeomorph

namespace TauCeti.SmoothTwoForm.IsSymplectic

variable {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [CompleteSpace EP]
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P]
  [IsManifold IP ∞ P] [BoundarylessManifold IP P]

/-- **Compactly supported symplectomorphisms near the identity lie in `Symp_(c,0)`.** Let `σ` be a
symplectic form on a Hausdorff second-countable manifold `M`, which need not be compact, and let
`k_p`, `p ∈ P`, be a smooth family of diffeomorphisms of `M` with `k_{p₀} = id`, which for `p`
near `p₀` are the identity outside a fixed compact set `K`. Then for every `p` near `p₀` such that
`k_p` preserves `σ`, `k_p` is the final map of a smooth diffeotopy preserving `σ` at every time and
equal to the identity outside a compact set. -/
theorem eventually_mem_compactIsotopyStabilizer_of_mem_diffeomorphStabilizer
    [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [SecondCountableTopology M]
    {σ : SmoothTwoForm I M}
    (hσ : σ.IsSymplectic) {k : P → M ≃ₘ⟮I, I⟯ M}
    (hk : ContMDiff (IP.prod I) I ∞ fun q : P × M ↦ k q.1 q.2) {p₀ : P} (hk₀ : ∀ x, k p₀ x = x)
    {K : Set M} (hK : IsCompact K) (hkK : ∀ᶠ p in 𝓝 p₀, ∀ x ∉ K, k p x = x) :
    ∀ᶠ p in 𝓝 p₀, k p ∈ SmoothForm.diffeomorphStabilizer σ →
      k p ∈ SmoothForm.compactIsotopyStabilizer σ := by
  obtain ⟨U, V, φ, hφ₀, hφσ⟩ := hσ.exists_diffeomorph_opens_cotangent_diagonal
  filter_upwards [φ.eventually_exists_compactEndpointFlux_eq_neg
    (fun x ↦ (hφ₀ x).imp fun _ h ↦ h.1) hφσ hσ.isClosed.mem_closedForms hk hk₀ hK hkK]
    with p hp hkσ
  obtain ⟨-, -, -, -, -, h, -⟩ := hp hkσ
  exact h

/-- **Symplectomorphisms near the identity are symplectically isotopic to it.** Let `σ` be a
symplectic form on a compact manifold `M`, and let `k_p`, `p ∈ P`, be a smooth family of
diffeomorphisms of `M` with `k_{p₀} = id`. Then for every `p` near `p₀` such that `k_p` preserves
`σ`, `k_p` is the final map of a smooth diffeotopy preserving `σ` at every time. -/
theorem eventually_mem_isotopyStabilizer_of_mem_diffeomorphStabilizer [FiniteDimensional ℝ E]
    [I.Boundaryless] [CompactSpace M] [T2Space M] [SecondCountableTopology M]
    {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic) {k : P → M ≃ₘ⟮I, I⟯ M}
    (hk : ContMDiff (IP.prod I) I ∞ fun q : P × M ↦ k q.1 q.2) {p₀ : P} (hk₀ : ∀ x, k p₀ x = x) :
    ∀ᶠ p in 𝓝 p₀, k p ∈ SmoothForm.diffeomorphStabilizer σ →
      k p ∈ SmoothForm.isotopyStabilizer σ :=
  (hσ.eventually_mem_compactIsotopyStabilizer_of_mem_diffeomorphStabilizer hk hk₀ isCompact_univ
    (.of_forall fun _ x hx ↦ absurd (mem_univ x) hx)).mono fun _ h hkσ ↦
    SmoothForm.compactIsotopyStabilizer_le_isotopyStabilizer (h hkσ)

end TauCeti.SmoothTwoForm.IsSymplectic
