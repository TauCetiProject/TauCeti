/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Family
public import TauCeti.Geometry.Symplectic.Flux.Endpoint
public import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.DiagonalChart

/-!
# The flux of a path of graphs in the Weinstein chart of the diagonal

Let `σ` be a closed two-form on a manifold `M` and let `φ : U ≃ V` be a chart from an open set `U`
of `M × M` to an open set `V` of `T*M` pulling the canonical form `ω = -dλ` back to
`pr₂^* σ - pr₁^* σ`, such as the Weinstein chart of the diagonal of a Hausdorff, second-countable
symplectic manifold, which need not be compact
(`TauCeti.SmoothTwoForm.IsSymplectic.exists_diffeomorph_opens_cotangent_diagonal`). For a closed
one-form `θ` whose multiples `t θ`, `t ∈ [0, 1]`, have graphs in `V`, suppose that the images of
these graphs are the graphs of a diffeotopy `h_t` of `M`, parametrized by a second diffeotopy
`f_t`:

`φ⁻¹(t θ_x) = (f_t x, h_t (f_t x))`.

This file computes the flux of the path `h_t`:

`Flux(h) = -[θ]`

(`Diffeomorph.flux_eq_neg_of_symm_section_smul_eq_graph`), and every `h_t` preserves `σ`
(`Diffeomorph.mpullback_timeSlice_eq_of_symm_section_smul_eq_graph`). No sign convention enters
beyond `ω = -dλ` and the order `pr₂^* σ - pr₁^* σ`: the sign is forced by `φ` carrying one form to
the other. No smallness of `θ` is needed beyond the existence of `f` and `h`, and `M` need not be
compact.

The proof compares the motions on the cylinder `M × [0, 1]`. The map `S(x, t) = t θ_x` pulls `ω`
back to `-d(t θ)`, so the homotopy operator, which integrates the contraction with `∂ₜ`, sends
`S^* ω` to `-θ` (`TauCeti.CotangentBundle.homotopyOperator_mpullback_symplecticForm_smul_section`).
Through the chart, `S^* ω` is the difference of the pullbacks of `σ` along the motions of `h ∘ f`
and of `f`, so the flux form of `h ∘ f` is the flux form of `f` minus `θ`. The flux form of a
pointwise composite is the sum of the flux forms up to an exact form
(`TauCeti.Diffeotopy.fluxForm_trans_sub_sub_mem_exactForms`), which leaves `Flux(h) = -[θ]`.

Such diffeotopies come from graphs over an open set of multiples: if the images of the graphs
of `s θ`, for `s` in an open set containing `[0, 1]`, are graphs of diffeomorphisms, then these
diffeomorphisms depend smoothly on `s`, and the path of graphs of `t θ` is the path of graphs of a
diffeotopy (`Diffeomorph.exists_diffeotopy_symm_section_smul_eq_graph`). It ends at the map whose
graph is the image of the graph of `θ` (`Diffeomorph.final_eq_of_symm_section_smul_eq_graph`).

On a compact manifold such diffeotopies exist for small one-forms. For a smooth family `θ_p`,
`p ∈ P`, with `θ_{p₀} = 0`, and every `p` near `p₀`, the path of graphs of `t θ_p`, `t ∈ [0, 1]`,
is the path of graphs of a diffeotopy
(`Diffeomorph.eventually_exists_diffeotopy_symm_section_smul_eq_graph`): for `(p, s)` near
`{p₀} × [-1, 2]`, a compact set, the images of the graphs of `s θ_p` are graphs of diffeomorphisms
depending smoothly on `s` (`Diffeomorph.eventually_exists_symm_section_eq_graph`), and a path in a
smooth family of diffeomorphisms is a diffeotopy
(`TauCeti.Diffeotopy.exists_apply_eq_of_contMDiff`). On a manifold which need not be compact, if
the `θ_p` vanish, for `p` near `p₀`, outside a fixed compact set `K`, then for every `p` near `p₀`
the path of graphs of `t θ_p` is the path of graphs of a diffeotopy, and every map of it, and of the
diffeotopy parametrizing its graphs, is the identity outside `K`
(`Diffeomorph.eventually_exists_diffeotopy_symm_section_smul_eq_graph_of_isCompact`): where `t θ_p`
vanishes, the chart carries its graph to the diagonal
(`Diffeomorph.symm_section_eq_iff_val_eq_zero`). So on a compact manifold, for a closed one-form
`θ` and `c` near `0`, the path of graphs of `t c θ` is a path of symplectomorphisms with flux
`-c [θ]` (`Diffeomorph.eventually_exists_diffeotopy_flux_eq_neg`).

Conversely, symplectic maps near the identity are endpoints of such paths. Let `k_p`, `p ∈ P`, be a
smooth family of maps of `M` with `k_{p₀} = id`. Near `p₀` the chart reads the graph of `k_p` as
the graph of a one-form `θ_p`, depending smoothly on `p` and vanishing at `p₀`
(`Diffeomorph.exists_contMDiff_symm_section_eq_graph`). For `p` near `p₀`, the path of graphs of
`t θ_p` is the path of graphs of a diffeotopy `h_t`, and at `t = 1` the graph of `h_1` is the
graph of `k_p`, so `h_1 = k_p`. If `k_p` preserves `σ`, then `θ_p` is closed, every `h_t` preserves
`σ`, and the flux of `h` is `-[θ_p]`
(`Diffeomorph.eventually_exists_diffeotopy_final_eq_and_flux_eq_neg`). For a family of
diffeomorphisms this says that `k_p` lies in the isotopy stabilizer of `σ`, with endpoint flux the
class of `-[θ_p]` modulo the flux group (`Diffeomorph.eventually_exists_endpointFlux_eq_neg`). With
Weinstein's chart of the diagonal of a compact symplectic manifold, every symplectomorphism of a
smooth family through the identity, near the identity, is joined to the identity by a smooth
symplectic isotopy (`TauCeti.SmoothTwoForm.IsSymplectic.`
`eventually_mem_isotopyStabilizer_of_mem_diffeomorphStabilizer`). For symplectomorphisms near the
identity in the weak Whitney topology, with no family, see
`TauCeti.Geometry.Symplectic.Flux.DiagonalChart.WeakWhitney`.
For compactly supported one-forms and the compactly supported flux in `H¹_c(M)`, see
`TauCeti.Geometry.Symplectic.Flux.CompactSupport.DiagonalChart`.

## Main results

* `TauCeti.CotangentBundle.homotopyOperator_mpullback_symplecticForm_smul_section`: the homotopy
  operator sends the pullback of `ω` along `(x, t) ↦ t θ_x` to `-θ`.
* `Diffeomorph.mpullback_timeSlice_eq_of_symm_section_smul_eq_graph`: every map of the path of
  graphs preserves `σ`.
* `Diffeomorph.fluxForm_sub_fluxForm_trans_of_symm_section_smul_eq_graph`: the flux form of the
  parametrization `f` minus that of `h ∘ f` is exactly `θ`.
* `Diffeomorph.fluxForm_add_mem_exactForms_of_symm_section_smul_eq_graph`,
  `Diffeomorph.flux_eq_neg_of_symm_section_smul_eq_graph`: the flux of the path of graphs of
  `t θ` is `-[θ]`.
* `Diffeomorph.exists_diffeotopy_symm_section_smul_eq_graph`,
  `Diffeomorph.final_eq_of_symm_section_smul_eq_graph`: graphs of diffeomorphisms over an open set
  of multiples `s θ` containing `[0, 1]` form a path of graphs, ending at the map read in the chart.
* `Diffeomorph.eventually_exists_diffeotopy_symm_section_smul_eq_graph`: on a compact manifold,
  the path of graphs of `t θ_p` exists for `θ_p` in a smooth family near `θ_{p₀} = 0`.
* `Diffeomorph.eventually_exists_diffeotopy_symm_section_smul_eq_graph_of_isCompact`: the same on
  any manifold for a family vanishing outside a fixed compact set `K`, with every map of the path
  the identity outside `K`.
* `Diffeomorph.eventually_exists_diffeotopy_final_eq_of_isCompact`: in a smooth family through
  the identity whose maps are the identity outside a fixed compact set `K`, a symplectic map near
  the identity is the end of a path of graphs of multiples of a closed one-form vanishing outside
  `K`; this is shared by the ordinary and the compactly supported flux statements.
* `Diffeomorph.eventually_exists_diffeotopy_flux_eq_neg`: for small multiples `c θ` of a closed
  one-form the path of graphs exists, and has flux `-c [θ]`.
* `Diffeomorph.eventually_exists_diffeotopy_final_eq_and_flux_eq_neg`,
  `Diffeomorph.eventually_exists_endpointFlux_eq_neg`: in a smooth family through the identity, a
  symplectic map near the identity is the end of a diffeotopy preserving `σ`, with flux and
  endpoint flux minus the class of its one-form in the chart.
* `eventually_mem_isotopyStabilizer_of_mem_diffeomorphStabilizer`, in the namespace
  `TauCeti.SmoothTwoForm.IsSymplectic`: on a compact symplectic manifold, symplectomorphisms of a
  smooth family through the identity are, near the identity, symplectically isotopic to the
  identity.

## References

* A. Banyaga, *Sur la structure du groupe des difféomorphismes qui préservent une forme
  symplectique*, Commentarii Mathematici Helvetici 53 (1978), 174–227, Section II (the flux
  homomorphism and the Weinstein chart of the diagonal).
* D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford, 2017,
  Section 10.2 (the flux homomorphism).
-/

public section

noncomputable section

open Bundle Filter Set TopologicalSpace TauCeti
open scoped Manifold ContDiff Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace TauCeti

namespace CotangentBundle

/-- The graphs of the multiples `t θ`, `t ∈ [0, 1]`, of a smooth one-form `θ`, as one smooth map
`M × [0, 1] → T*M`, `(x, t) ↦ t θ_x`. -/
theorem contMDiff_cylinder_smul_section (θ : SmoothForm I M ℝ 1) :
    ContMDiff (I.prod (𝓡∂ 1)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ fun p : M × unitInterval ↦
      TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) p.1
        (SmoothForm.degreeOneEquiv ((p.2 : ℝ) • θ) p.1) :=
  (CotangentBundle.contMDiff_smul_section θ).comp
    ((contMDiff_subtypeVal_Icc.comp contMDiff_snd).prodMk contMDiff_fst)

/-- Restricting the path of graphs `(x, t) ↦ t θ_x` to a time `c` and pulling the Liouville form
back gives `c θ`. -/
private theorem mpullback_slice_mpullback_liouvilleForm_smul_section (θ : SmoothForm I M ℝ 1)
    (c : unitInterval) :
    SmoothForm.mpullback (fun x ↦ (x, c)) (contMDiff_id.prodMk contMDiff_const)
        (SmoothForm.mpullback _ (contMDiff_cylinder_smul_section θ) (liouvilleForm I M)) =
      (c : ℝ) • θ := by
  rw [SmoothForm.mpullback_mpullback]
  exact (SmoothForm.mpullback_congr _ (SmoothForm.degreeOneEquiv ((c : ℝ) • θ)).contMDiff
    (funext fun _ ↦ rfl) _).trans (mpullback_liouvilleForm _)

/-- **The canonical form along the linear path of graphs.** For a smooth one-form `θ`, the map
`S(x, t) = t θ_x` from the cylinder `M × [0, 1]` to `T*M` pulls `ω = -dλ` back to `-d(t θ)`, and
the homotopy operator `h`, which integrates the contraction with `∂ₜ` over `[0, 1]`, sends `S^* ω`
to `-θ`. -/
theorem homotopyOperator_mpullback_symplecticForm_smul_section (θ : SmoothForm I M ℝ 1) :
    homotopyOperator
        (SmoothForm.mpullback _ (contMDiff_cylinder_smul_section θ) (symplecticForm I M)).val =
      -θ.val := by
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold (I.prod (𝓡∂ 1)) 2 (M × unitInterval) := IsManifold.of_le (n := ∞) (by simp)
  set β := SmoothForm.mpullback _ (contMDiff_cylinder_smul_section θ) (liouvilleForm I M) with hβ
  have hω : SmoothForm.mpullback _ (contMDiff_cylinder_smul_section θ) (symplecticForm I M) =
      -mextDerivₗ (I.prod (𝓡∂ 1)) 1 β := by
    rw [symplecticForm_eq_neg_mextDerivₗ, map_neg, SmoothForm.mextDerivₗ_mpullback]
  -- `β = S^* λ` kills `∂ₜ`, since `S` lies over the projection `M × [0, 1] → M`, so `h β = 0`.
  have hβ₀ : homotopyOperator β.val = 0 := funext fun x ↦ homotopyOperator_apply_eq_zero
    fun t v ↦ by
      rw [hβ, SmoothForm.coe_mpullback, mpullback_liouvilleForm_apply_of_proj_comp_eq
        (g := Prod.fst) (fun _ ↦ rfl)
          (((contMDiff_cylinder_smul_section θ) (x, t)).mdifferentiableAt (by simp)), mfderiv_fst]
      -- The first projection sends `∂ₜ = (0, 1)` to `0`; `Matrix.vecCons` evaluates at `0`
      -- definitionally, so the value is the covector applied to `0`.
      exact map_zero _
  -- The cochain-homotopy identity then gives `h (dβ) = ι₁^* β - ι₀^* β = θ - 0`.
  rw [hω, NegMemClass.coe_neg, mextDerivₗ_apply, ← neg_one_smul ℝ, homotopyOperator_smul,
    neg_one_smul, neg_inj]
  funext x
  have key := mextDeriv_homotopyOperator_add_homotopyOperator_mextDeriv
    (β.isSmoothForm.of_le (by simp)) x
  have h₀ : mextDeriv (homotopyOperator β.val) x = 0 := by
    rw [hβ₀, mextDeriv_zero, Pi.zero_apply]
  rw [h₀, zero_add (homotopyOperator _ x)] at key
  rw [key, ← SmoothForm.coe_mpullback (fun y ↦ (y, 1)) (contMDiff_id.prodMk contMDiff_const),
    ← SmoothForm.coe_mpullback (fun y ↦ (y, 0)) (contMDiff_id.prodMk contMDiff_const),
    mpullback_slice_mpullback_liouvilleForm_smul_section,
    mpullback_slice_mpullback_liouvilleForm_smul_section]
  simp

end CotangentBundle

end TauCeti

namespace Diffeomorph

variable {U : Opens (M × M)} {V : Opens (CotangentBundle I M)}
  (φ : U ≃ₘ⟮I.prod I, I.prod 𝓘(ℝ, E →L[ℝ] ℝ)⟯ V) {σ : SmoothTwoForm I M}

/-- The cylinder form of the path of graphs, in terms of the motions of the two diffeotopies. -/
private theorem mpullback_cylinderMap_trans_sub
    (hφσ : SmoothForm.mpullback φ φ.contMDiff
        (SmoothForm.mpullback (Subtype.val : V → CotangentBundle I M) contMDiff_subtypeVal
          (CotangentBundle.symplecticForm I M)) =
      SmoothForm.mpullback (Subtype.val : U → M × M) contMDiff_subtypeVal (-σ.twistedProd σ))
    {θ : SmoothForm I M ℝ 1}
    (hV : ∀ (t : unitInterval) x, TotalSpace.mk' (E →L[ℝ] ℝ) x
      (SmoothForm.degreeOneEquiv ((t : ℝ) • θ) x) ∈ V)
    {F G : TauCeti.Diffeotopy I ∞ M}
    (hgraph : ∀ t x, (φ.symm ⟨_, hV t x⟩ : M × M) = (F (t, x), G (t, F (t, x)))) :
    SmoothForm.mpullback (F.trans G).cylinderMap (F.trans G).contMDiff_cylinderMap σ -
        SmoothForm.mpullback F.cylinderMap F.contMDiff_cylinderMap σ =
      SmoothForm.mpullback _ (CotangentBundle.contMDiff_cylinder_smul_section θ)
        (CotangentBundle.symplecticForm I M) := by
  -- Through the chart, the pullback of `ω` along `(x, t) ↦ t θ_x` is the difference of the
  -- pullbacks of `σ` along the two components, which are the motions of `h ∘ f` and of `f`.
  refine Eq.trans ?_ (φ.mpullback_snd_sub_mpullback_fst_symm_comp hφσ
    (CotangentBundle.contMDiff_cylinder_smul_section θ) fun p ↦ hV p.2 p.1)
  have hgraph' (p : M × unitInterval) :
      (φ.symm ⟨_, hV p.2 p.1⟩ : M × M) = (F.cylinderMap p, (F.trans G).cylinderMap p) :=
    (hgraph p.2 p.1).trans (by
      rw [Diffeotopy.cylinderMap_apply, Diffeotopy.cylinderMap_apply, Diffeotopy.trans_apply])
  exact congrArg₂ (· - ·)
    (SmoothForm.mpullback_congr _ _ (funext fun p ↦ (congrArg Prod.snd (hgraph' p)).symm) σ)
    (SmoothForm.mpullback_congr _ _ (funext fun p ↦ (congrArg Prod.fst (hgraph' p)).symm) σ)

/-- **The maps of a path of graphs in the Weinstein chart are symplectic.** Let `φ : U ≃ V` pull
the canonical form `ω` of `T*M` back to `pr₂^* σ - pr₁^* σ`, let `θ` be a closed one-form whose
multiples `t θ`, `t ∈ [0, 1]`, have graphs in `V`, and let `f_t`, `h_t` be diffeotopies with
`φ⁻¹(t θ_x) = (f_t x, h_t (f_t x))`. Then every `h_t` preserves `σ`. -/
theorem mpullback_timeSlice_eq_of_symm_section_smul_eq_graph
    (hφσ : SmoothForm.mpullback φ φ.contMDiff
        (SmoothForm.mpullback (Subtype.val : V → CotangentBundle I M) contMDiff_subtypeVal
          (CotangentBundle.symplecticForm I M)) =
      SmoothForm.mpullback (Subtype.val : U → M × M) contMDiff_subtypeVal (-σ.twistedProd σ))
    {θ : SmoothForm I M ℝ 1} (hθ : θ.IsClosed)
    (hV : ∀ (t : unitInterval) x, TotalSpace.mk' (E →L[ℝ] ℝ) x
      (SmoothForm.degreeOneEquiv ((t : ℝ) • θ) x) ∈ V)
    {F G : TauCeti.Diffeotopy I ∞ M}
    (hgraph : ∀ t x, (φ.symm ⟨_, hV t x⟩ : M × M) = (F (t, x), G (t, F (t, x))))
    (t : unitInterval) :
    SmoothForm.mpullback (G.timeSlice t) (G.timeSlice t).contMDiff σ = σ := by
  -- At time `t`, the image of the graph of the closed form `t θ` is the graph of `h_t`.
  refine (φ.mpullback_eq_iff_isClosed_of_symm_section_eq_graph hφσ (hV t) (f := F.timeSlice t)
    fun x ↦ by rw [TauCeti.Diffeotopy.timeSlice_apply, TauCeti.Diffeotopy.timeSlice_apply,
      hgraph t x]).2 ?_
  rw [SmoothForm.isClosed_iff_mextDerivₗ_eq_zero, map_smul,
    (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero θ).1 hθ, smul_zero]

/-- **The flux form of the composite of a path of graphs with its parametrization.** Let
`φ : U ≃ V` pull the canonical form `ω` of `T*M` back to `pr₂^* σ - pr₁^* σ`, let `θ` be a one-form
whose multiples `t θ`, `t ∈ [0, 1]`, have graphs in `V`, and let `f_t`, `h_t` be diffeotopies with
`φ⁻¹(t θ_x) = (f_t x, h_t (f_t x))`. Then the flux form of `f` minus that of `h ∘ f` is exactly
`θ`. -/
theorem fluxForm_sub_fluxForm_trans_of_symm_section_smul_eq_graph
    (hφσ : SmoothForm.mpullback φ φ.contMDiff
        (SmoothForm.mpullback (Subtype.val : V → CotangentBundle I M) contMDiff_subtypeVal
          (CotangentBundle.symplecticForm I M)) =
      SmoothForm.mpullback (Subtype.val : U → M × M) contMDiff_subtypeVal (-σ.twistedProd σ))
    {θ : SmoothForm I M ℝ 1}
    (hV : ∀ (t : unitInterval) x, TotalSpace.mk' (E →L[ℝ] ℝ) x
      (SmoothForm.degreeOneEquiv ((t : ℝ) • θ) x) ∈ V)
    {F G : TauCeti.Diffeotopy I ∞ M}
    (hgraph : ∀ t x, (φ.symm ⟨_, hV t x⟩ : M × M) = (F (t, x), G (t, F (t, x)))) :
    F.fluxForm σ - (F.trans G).fluxForm σ = θ := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  refine Eq.symm ?_
  rw [← neg_sub, ← neg_eq_iff_eq_neg]
  apply Subtype.ext
  rw [Submodule.coe_sub, TauCeti.Diffeotopy.coe_fluxForm, TauCeti.Diffeotopy.coe_fluxForm,
    ← homotopyOperator_sub ((SmoothForm.mpullback _ _ σ).isSmoothForm.of_le (by simp))
      ((SmoothForm.mpullback _ _ σ).isSmoothForm.of_le (by simp)), ← Submodule.coe_sub,
    φ.mpullback_cylinderMap_trans_sub hφσ hV hgraph,
    CotangentBundle.homotopyOperator_mpullback_symplecticForm_smul_section, NegMemClass.coe_neg]

/-- **The flux form of a path of graphs in the Weinstein chart.** Let `φ : U ≃ V` pull the
canonical form `ω` of `T*M` back to `pr₂^* σ - pr₁^* σ` for a closed two-form `σ`, let `θ` be a
closed one-form whose multiples `t θ`, `t ∈ [0, 1]`, have graphs in `V`, and let `f_t`, `h_t` be
diffeotopies with `φ⁻¹(t θ_x) = (f_t x, h_t (f_t x))`. Then the flux form of `h` is `-θ` up to an
exact form. -/
theorem fluxForm_add_mem_exactForms_of_symm_section_smul_eq_graph
    (hφσ : SmoothForm.mpullback φ φ.contMDiff
        (SmoothForm.mpullback (Subtype.val : V → CotangentBundle I M) contMDiff_subtypeVal
          (CotangentBundle.symplecticForm I M)) =
      SmoothForm.mpullback (Subtype.val : U → M × M) contMDiff_subtypeVal (-σ.twistedProd σ))
    (hσ : σ.IsClosed) {θ : SmoothForm I M ℝ 1} (hθ : θ.IsClosed)
    (hV : ∀ (t : unitInterval) x, TotalSpace.mk' (E →L[ℝ] ℝ) x
      (SmoothForm.degreeOneEquiv ((t : ℝ) • θ) x) ∈ V)
    {F G : TauCeti.Diffeotopy I ∞ M}
    (hgraph : ∀ t x, (φ.symm ⟨_, hV t x⟩ : M × M) = (F (t, x), G (t, F (t, x)))) :
    G.fluxForm σ + θ ∈ exactForms I M 1 := by
  -- The flux form of `h ∘ f` is also that of `h` plus that of `f` for `h₁^* σ = σ`.
  have key := F.fluxForm_trans_sub_sub_mem_exactForms G hσ
  rw [TauCeti.Diffeotopy.final_def,
    φ.mpullback_timeSlice_eq_of_symm_section_smul_eq_graph hφσ hθ hV hgraph 1] at key
  convert neg_mem key using 1
  rw [← φ.fluxForm_sub_fluxForm_trans_of_symm_section_smul_eq_graph hφσ hV hgraph]
  abel

/-- **The flux of a path of graphs in the Weinstein chart.** Let `φ : U ≃ V` pull the canonical
form `ω` of `T*M` back to `pr₂^* σ - pr₁^* σ` for a closed two-form `σ`, let `θ` be a closed
one-form whose multiples `t θ`, `t ∈ [0, 1]`, have graphs in `V`, and let `f_t`, `h_t` be
diffeotopies with `φ⁻¹(t θ_x) = (f_t x, h_t (f_t x))`, so that the graph of `h_t` is the image of
the graph of `t θ`. Then the flux of the path `h` is `-[θ]`. -/
theorem flux_eq_neg_of_symm_section_smul_eq_graph
    (hφσ : SmoothForm.mpullback φ φ.contMDiff
        (SmoothForm.mpullback (Subtype.val : V → CotangentBundle I M) contMDiff_subtypeVal
          (CotangentBundle.symplecticForm I M)) =
      SmoothForm.mpullback (Subtype.val : U → M × M) contMDiff_subtypeVal (-σ.twistedProd σ))
    (hσ : σ ∈ closedForms I M 2) {θ : closedForms I M 1}
    (hV : ∀ (t : unitInterval) x, TotalSpace.mk' (E →L[ℝ] ℝ) x
      (SmoothForm.degreeOneEquiv ((t : ℝ) • θ.val) x) ∈ V)
    {F G : TauCeti.Diffeotopy I ∞ M}
    (hgraph : ∀ t x, (φ.symm ⟨_, hV t x⟩ : M × M) = (F (t, x), G (t, F (t, x))))
    (hG : G.final ∈ SmoothForm.diffeomorphStabilizer σ) :
    G.flux ⟨σ, hσ⟩ hG = -deRhamCohomology.mk I 1 θ := by
  rw [TauCeti.Diffeotopy.flux_def, ← map_neg, deRhamCohomology.mk_eq_mk_iff, NegMemClass.coe_neg,
    sub_neg_eq_add]
  exact φ.fluxForm_add_mem_exactForms_of_symm_section_smul_eq_graph hφσ
    ((SmoothForm.isClosed_def _).mpr ((mem_closedForms I σ).mp hσ))
    ((SmoothForm.isClosed_def _).mpr ((mem_closedForms I θ.val).mp θ.property)) hV hgraph

/-- The diffeomorphisms parametrizing the images of the graphs of `s θ`, for `s` in an open set `B`
of parameters, depend smoothly on `s`, and so do the maps whose graphs these images are. -/
private theorem contMDiff_family_of_symm_section_smul_eq_graph [FiniteDimensional ℝ E]
    [I.Boundaryless] {B : Opens ℝ} {θ : SmoothForm I M ℝ 1}
    (hVB : ∀ (s : B) x, TotalSpace.mk' (E →L[ℝ] ℝ) x
      (SmoothForm.degreeOneEquiv ((s : ℝ) • θ) x) ∈ V) (f h : B → M ≃ₘ⟮I, I⟯ M)
    (hgr : ∀ s x, (φ.symm ⟨_, hVB s x⟩ : M × M) = (f s x, h s (f s x))) :
    ContMDiff (𝓘(ℝ).prod I) I ∞ (fun z : B × M ↦ f z.1 z.2) ∧
      ContMDiff (𝓘(ℝ).prod I) I ∞ (fun z : B × M ↦ h z.1 z.2) := by
  -- The image of the graph of `s θ`, as a smooth function of `(s, x)`.
  have hQ : ContMDiff (𝓘(ℝ).prod I) (I.prod I) ∞
      fun z : B × M ↦ (φ.symm ⟨_, hVB z.1 z.2⟩ : M × M) :=
    φ.contMDiff_symm_comp ((CotangentBundle.contMDiff_smul_section θ).comp
      (contMDiff_subtypeVal.prodMap contMDiff_id)) fun z ↦ hVB z.1 z.2
  have hf : ContMDiff (𝓘(ℝ).prod I) I ∞ fun z : B × M ↦ f z.1 z.2 :=
    (contMDiff_fst.comp hQ).congr fun z ↦ (congrArg Prod.fst (hgr z.1 z.2)).symm
  -- The composites `h_s ∘ f_s` are the second components, and `h_s = (h_s ∘ f_s) ∘ f_s⁻¹`.
  have hg : ContMDiff (𝓘(ℝ).prod I) I ∞ fun z : B × M ↦ ((f z.1).trans (h z.1)) z.2 :=
    (contMDiff_snd.comp hQ).congr fun z ↦ (congrArg Prod.snd (hgr z.1 z.2)).symm
  refine ⟨hf, (hg.comp (contMDiff_fst.prodMk
    (Diffeomorph.contMDiff_symm_family hf (by simp)))).congr fun z ↦ ?_⟩
  simp

/-- **Paths of graphs from graphs over an open set of multiples.** Let `φ : U ≃ V` be a chart
sending `(x, x)` to the zero covector at `x`, and let `θ` be a one-form. Suppose that for every `s`
in an open set `B ⊇ [0, 1]` the graph of `s θ` lies in `V` and its image under `φ⁻¹` is the graph
of a diffeomorphism. Then these graphs, for `t ∈ [0, 1]`, are the graphs of a diffeotopy: there
are diffeotopies `f_t`, `h_t` with `φ⁻¹(t θ_x) = (f_t x, h_t (f_t x))`. -/
theorem exists_diffeotopy_symm_section_smul_eq_graph [FiniteDimensional ℝ E] [I.Boundaryless]
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    {θ : SmoothForm I M ℝ 1} {B : Set ℝ} (hB : IsOpen B) (hB₀₁ : Icc 0 1 ⊆ B)
    (hθ : ∀ s ∈ B, ∃ (hV : ∀ x, TotalSpace.mk' (E →L[ℝ] ℝ) x
      (SmoothForm.degreeOneEquiv (s • θ) x) ∈ V) (f h : M ≃ₘ⟮I, I⟯ M),
      ∀ x, (φ.symm ⟨_, hV x⟩ : M × M) = (f x, h (f x))) :
    ∃ (hV : ∀ (t : unitInterval) x, TotalSpace.mk' (E →L[ℝ] ℝ) x
        (SmoothForm.degreeOneEquiv ((t : ℝ) • θ) x) ∈ V) (F G : TauCeti.Diffeotopy I ∞ M),
      ∀ t x, (φ.symm ⟨_, hV t x⟩ : M × M) = (F (t, x), G (t, F (t, x))) := by
  let B' : Opens ℝ := ⟨B, hB⟩
  choose hVB f h hgr using fun s : B' ↦ hθ s s.property
  obtain ⟨hf, hh⟩ := φ.contMDiff_family_of_symm_section_smul_eq_graph hVB f h hgr
  -- At the parameter `0`, the chart sends the zero section back to the diagonal.
  have h₀ (s : B') (hs : (s : ℝ) = 0) (x : M) : f s x = x ∧ h s x = x := by
    obtain ⟨_, hsymm₀⟩ := φ.exists_symm_section_eq_of_eq_zero hφ₀ (α := (s : ℝ) • θ)
      (by rw [hs, zero_smul])
    have hpair := (hsymm₀ x).symm.trans (hgr s x)
    have h₁ : x = f s x := congrArg Prod.fst hpair
    have h₂ : x = h s (f s x) := congrArg Prod.snd hpair
    rw [← h₁] at h₂
    exact ⟨h₁.symm, h₂.symm⟩
  -- The path `t ↦ t` in `B`.
  let γ : unitInterval → B' := fun t ↦ ⟨t, hB₀₁ t.property⟩
  have hγs : ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ γ :=
    (ContMDiff.subtypeVal_comp_iff B' γ).1 contMDiff_subtypeVal_Icc
  have hγ₀ : ((γ 0 : B') : ℝ) = 0 := by simp [γ]
  obtain ⟨F, hF⟩ := TauCeti.Diffeotopy.exists_apply_eq_of_contMDiff f hf (by simp) hγs
    fun x ↦ (h₀ _ hγ₀ x).1
  obtain ⟨G, hG⟩ := TauCeti.Diffeotopy.exists_apply_eq_of_contMDiff h hh (by simp) hγs
    fun x ↦ (h₀ _ hγ₀ x).2
  refine ⟨fun t x ↦ hVB (γ t) x, F, G, fun t x ↦ ?_⟩
  refine (hgr (γ t) x).trans (Prod.ext (hF (t, x)).symm ?_)
  exact ((hG (t, F (t, x))).trans (congrArg (h (γ t)) (hF (t, x)))).symm

/-- **The path of graphs ends at the map read in the chart.** If the images under `φ⁻¹` of the
graphs of `t θ`, `t ∈ [0, 1]`, are the graphs of a diffeotopy `h_t`, parametrized by a diffeotopy
`f_t`, and the image of the graph of `θ` is the graph `{(f x, k (f x))}` of a map `k`, then
`h_1 = k`. -/
theorem final_eq_of_symm_section_smul_eq_graph {θ : SmoothForm I M ℝ 1}
    (hV : ∀ x, TotalSpace.mk' (E →L[ℝ] ℝ) x (SmoothForm.degreeOneEquiv θ x) ∈ V) {f k : M → M}
    (hgraph : ∀ x, (φ.symm ⟨_, hV x⟩ : M × M) = (f x, k (f x)))
    (hV' : ∀ (t : unitInterval) x, TotalSpace.mk' (E →L[ℝ] ℝ) x
      (SmoothForm.degreeOneEquiv ((t : ℝ) • θ) x) ∈ V) {F G : TauCeti.Diffeotopy I ∞ M}
    (hgr : ∀ t x, (φ.symm ⟨_, hV' t x⟩ : M × M) = (F (t, x), G (t, F (t, x)))) :
    ⇑G.final = k := by
  -- At time one the image of the graph of `θ` is both the graph of `h_1` and that of `k`.
  have h1 (x : M) : F (1, x) = f x ∧ G (1, F (1, x)) = k (f x) := by
    have hpt : (⟨_, hV' 1 x⟩ : V) = ⟨_, hV x⟩ := Subtype.ext (by simp)
    exact Prod.ext_iff.1 ((hgr 1 x).symm.trans
      ((congrArg (fun v ↦ (φ.symm v : M × M)) hpt).trans (hgraph x)))
  funext z
  obtain ⟨x, rfl⟩ : ∃ x, F (1, x) = z :=
    ⟨(F.timeSlice 1).symm z, by rw [← TauCeti.Diffeotopy.timeSlice_apply,
      Diffeomorph.apply_symm_apply]⟩
  rw [TauCeti.Diffeotopy.final_apply, (h1 x).2, (h1 x).1]

variable {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [CompleteSpace EP]
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P]
  [IsManifold IP ∞ P] [BoundarylessManifold IP P]

/-- **Paths of graphs exist for small compactly supported one-forms.** Let `φ : U ≃ V` be a
Weinstein chart of the diagonal, sending `(x, x)` to the zero covector at `x` and pulling `ω` back
to `pr₂^* σ - pr₁^* σ`. Let `θ_p`, `p ∈ P`, be a smooth family of one-forms with `θ_{p₀} = 0`,
which for `p` near `p₀` vanish outside a fixed compact set `K`. For every `p` near `p₀`, the
multiples `t θ_p`, `t ∈ [0, 1]`, have graphs in `V`, and there are diffeotopies `f_t`, `h_t`, every
map of which is the identity outside `K`, with `φ⁻¹(t θ_p x) = (f_t x, h_t (f_t x))`: the images of
these graphs are the graphs of the path `h`. The manifold `M` need not be compact. -/
theorem eventually_exists_diffeotopy_symm_section_smul_eq_graph_of_isCompact
    [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    (hφσ : SmoothForm.mpullback φ φ.contMDiff
        (SmoothForm.mpullback (Subtype.val : V → CotangentBundle I M) contMDiff_subtypeVal
          (CotangentBundle.symplecticForm I M)) =
      SmoothForm.mpullback (Subtype.val : U → M × M) contMDiff_subtypeVal (-σ.twistedProd σ))
    {θ : P → SmoothForm I M ℝ 1}
    (hθ : ContMDiff (IP.prod I) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ fun q : P × M ↦
      TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) q.2
        (SmoothForm.degreeOneEquiv (θ q.1) q.2))
    {p₀ : P} (hθ₀ : θ p₀ = 0) {K : Set M} (hK : IsCompact K)
    (hθK : ∀ᶠ p in 𝓝 p₀, ∀ x ∉ K, (θ p).val x = 0) :
    ∀ᶠ p in 𝓝 p₀, ∃ (hV : ∀ (t : unitInterval) x, TotalSpace.mk' (E →L[ℝ] ℝ) x
        (SmoothForm.degreeOneEquiv ((t : ℝ) • θ p) x) ∈ V) (F G : TauCeti.Diffeotopy I ∞ M),
      (∀ t x, (φ.symm ⟨_, hV t x⟩ : M × M) = (F (t, x), G (t, F (t, x)))) ∧
      (∀ t, EqOn (fun x ↦ F (t, x)) id Kᶜ) ∧ ∀ t, EqOn (fun x ↦ G (t, x)) id Kᶜ := by
  -- The multiples `s θ_p` form a smooth family over `P × ℝ`, vanishing on `{p₀} × ℝ`.
  have hsθ : ContMDiff ((IP.prod 𝓘(ℝ)).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      fun q : (P × ℝ) × M ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) q.2
          (SmoothForm.degreeOneEquiv (q.1.2 • θ q.1.1) q.2) := by
    refine ((contMDiff_snd.comp contMDiff_fst).smul_totalSpace (𝕜' := ℝ) (n := ∞)
      (hθ.comp ((contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd))).congr fun q ↦ ?_
    simp [map_smul]
  -- By compactness of `[-1, 2]`, for `p` near `p₀` and every `s ∈ [-1, 2]` the image of the graph
  -- of `s θ_p` is the graph of a diffeomorphism `h_s`, parametrized by a diffeomorphism `f_s`.
  have hKs : ∀ᶠ p in 𝓝 p₀, ∀ s ∈ Icc (-1 : ℝ) 2, ∃ (hV : ∀ x, TotalSpace.mk' (E →L[ℝ] ℝ) x
      (SmoothForm.degreeOneEquiv (s • θ p) x) ∈ V) (f h : M ≃ₘ⟮I, I⟯ M),
      ∀ x, (φ.symm ⟨_, hV x⟩ : M × M) = (f x, h (f x)) :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun s _ ↦
      (φ.eventually_exists_symm_section_eq_graph_of_isCompact hφ₀ hφσ
        (α := fun q : P × ℝ ↦ q.2 • θ q.1) hsθ (p₀ := (p₀, s)) (by simp [hθ₀]) hK
        (((continuous_fst.tendsto (p₀, s)).eventually hθK).mono fun q hq x hx ↦
          by simp [hq x hx])).mono
        fun _ ⟨hV, f, h, hgr, _⟩ ↦ ⟨hV, f, h, hgr⟩
  filter_upwards [hKs, hθK] with p hp hpK
  obtain ⟨hV, F, G, hgr⟩ := φ.exists_diffeotopy_symm_section_smul_eq_graph hφ₀ isOpen_Ioo
    (Icc_subset_Ioo (by norm_num) (by norm_num)) fun s hs ↦ hp s (Ioo_subset_Icc_self hs)
  -- Outside `K` every multiple `t θ_p` vanishes, so the chart carries its graph to the diagonal.
  have hfix (t : unitInterval) (x : M) (hx : x ∈ Kᶜ) : F (t, x) = x ∧ G (t, x) = x :=
    φ.apply_eq_self_and_apply_eq_self_of_symm_section_eq_graph hφ₀ (hV t)
      (f := fun y ↦ F (t, y)) (h := fun y ↦ G (t, y)) (hgr t x) (by simp [hpK x hx])
  exact ⟨hV, F, G, hgr, fun t x hx ↦ (hfix t x hx).1, fun t x hx ↦ (hfix t x hx).2⟩

/-- **Paths of graphs exist for small one-forms.** Let `M` be compact and let `φ : U ≃ V` be a
Weinstein chart of the diagonal, sending `(x, x)` to the zero covector at `x` and pulling `ω` back
to `pr₂^* σ - pr₁^* σ`. Let `θ_p`, `p ∈ P`, be a smooth family of one-forms with `θ_{p₀} = 0`. For
every `p` near `p₀`, the multiples `t θ_p`, `t ∈ [0, 1]`, have graphs in `V`, and there are
diffeotopies `f_t`, `h_t` with `φ⁻¹(t θ_p x) = (f_t x, h_t (f_t x))`: the images of these graphs
are the graphs of the path `h`. -/
theorem eventually_exists_diffeotopy_symm_section_smul_eq_graph [FiniteDimensional ℝ E]
    [I.Boundaryless] [CompactSpace M] [T2Space M]
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    (hφσ : SmoothForm.mpullback φ φ.contMDiff
        (SmoothForm.mpullback (Subtype.val : V → CotangentBundle I M) contMDiff_subtypeVal
          (CotangentBundle.symplecticForm I M)) =
      SmoothForm.mpullback (Subtype.val : U → M × M) contMDiff_subtypeVal (-σ.twistedProd σ))
    {θ : P → SmoothForm I M ℝ 1}
    (hθ : ContMDiff (IP.prod I) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ fun q : P × M ↦
      TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) q.2
        (SmoothForm.degreeOneEquiv (θ q.1) q.2))
    {p₀ : P} (hθ₀ : θ p₀ = 0) :
    ∀ᶠ p in 𝓝 p₀, ∃ (hV : ∀ (t : unitInterval) x, TotalSpace.mk' (E →L[ℝ] ℝ) x
        (SmoothForm.degreeOneEquiv ((t : ℝ) • θ p) x) ∈ V) (F G : TauCeti.Diffeotopy I ∞ M),
      ∀ t x, (φ.symm ⟨_, hV t x⟩ : M × M) = (F (t, x), G (t, F (t, x))) :=
  (φ.eventually_exists_diffeotopy_symm_section_smul_eq_graph_of_isCompact hφ₀ hφσ hθ hθ₀
    isCompact_univ (.of_forall fun _ x hx ↦ absurd (mem_univ x) hx)).mono
    fun _ ⟨hV, F, G, hgr, _⟩ ↦ ⟨hV, F, G, hgr⟩

/-- **The path of graphs of a small multiple has flux minus its class.** Let `M` be compact and
let `φ : U ≃ V` be a Weinstein chart of the diagonal for a closed two-form `σ`, sending `(x, x)` to
the zero covector at `x` and pulling `ω` back to `pr₂^* σ - pr₁^* σ`. For a closed one-form `θ`
and every `c` near `0`, the images of the graphs of `t c θ`, `t ∈ [0, 1]`, are the graphs of a
path `h_t` of diffeomorphisms preserving `σ`, and the flux of `h` is `-c [θ]`. -/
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
  filter_upwards [φ.eventually_exists_diffeotopy_symm_section_smul_eq_graph hφ₀ hφσ
    (θ := fun c : ℝ ↦ c • θ.val) (CotangentBundle.contMDiff_smul_section θ.val) (zero_smul ℝ _)]
    with c ⟨hV, F, G, hgraph⟩
  have hθ : (c • θ).val.IsClosed :=
    (SmoothForm.isClosed_def _).mpr ((mem_closedForms I _).mp (c • θ).property)
  have hslice := φ.mpullback_timeSlice_eq_of_symm_section_smul_eq_graph hφσ (θ := (c • θ).val) hθ
    (fun t x ↦ by simpa only [Submodule.coe_smul] using hV t x) (F := F) (G := G)
    (fun t x ↦ by simpa only [Submodule.coe_smul] using hgraph t x)
  have hG : G.final ∈ SmoothForm.diffeomorphStabilizer σ := by
    rw [SmoothForm.mem_diffeomorphStabilizer, TauCeti.Diffeotopy.final_def]
    exact hslice 1
  refine ⟨hV, F, G, hgraph, hslice, hG, ?_⟩
  rw [← map_smul]
  exact φ.flux_eq_neg_of_symm_section_smul_eq_graph hφσ hσ (θ := c • θ)
    (fun t x ↦ by simpa only [Submodule.coe_smul] using hV t x)
    (fun t x ↦ by simpa only [Submodule.coe_smul] using hgraph t x) hG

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

/-- **Symplectic maps near the identity are endpoints of symplectic isotopies.** Let `M` be compact
and let `φ : U ≃ V` be a Weinstein chart of the diagonal for a closed two-form `σ`, sending `(x, x)`
to the zero covector at `x` and pulling `ω` back to `pr₂^* σ - pr₁^* σ`. Let `k_p`, `p ∈ P`, be a
smooth family of maps of `M` with `k_{p₀} = id`. For every `p` near `p₀` such that `k_p` preserves
`σ`, there are a closed one-form `θ` and a diffeomorphism `f` with
`φ⁻¹(θ_x) = (f x, k_p (f x))`, so that the chart carries the graph of `θ` onto the graph of `k_p`,
and a diffeotopy `h_t` preserving `σ` at every time with `h_1 = k_p` and flux `-[θ]`. -/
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
  filter_upwards [φ.eventually_exists_diffeotopy_final_eq_of_isCompact hφ₀ hφσ hk hk₀
    isCompact_univ (.of_forall fun _ x hx ↦ absurd (mem_univ x) hx)] with p hp hkσ
  obtain ⟨θ, hV, f, hθc, -, hgraph, hV', F, G, hgr, -, -, hslice, hfin⟩ := hp hkσ
  let θc : closedForms I M 1 := ⟨θ, hθc.mem_closedForms⟩
  have hG := SmoothForm.final_mem_diffeomorphStabilizer hslice
  exact ⟨θc, hV, f, hgraph, G, hslice, hfin, hG,
    φ.flux_eq_neg_of_symm_section_smul_eq_graph hφσ hσ (θ := θc) hV' hgr hG⟩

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

/-- **Symplectomorphisms near the identity are symplectically isotopic to it.** Let `σ` be a
symplectic form on a compact manifold `M`, and let `k_p`, `p ∈ P`, be a smooth family of
diffeomorphisms of `M` with `k_{p₀} = id`. Then for every `p` near `p₀` such that `k_p` preserves
`σ`, `k_p` is the final map of a smooth diffeotopy preserving `σ` at every time. -/
theorem eventually_mem_isotopyStabilizer_of_mem_diffeomorphStabilizer [FiniteDimensional ℝ E]
    [I.Boundaryless] [CompactSpace M] [T2Space M] [SecondCountableTopology M]
    {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic) {k : P → M ≃ₘ⟮I, I⟯ M}
    (hk : ContMDiff (IP.prod I) I ∞ fun q : P × M ↦ k q.1 q.2) {p₀ : P} (hk₀ : ∀ x, k p₀ x = x) :
    ∀ᶠ p in 𝓝 p₀, k p ∈ SmoothForm.diffeomorphStabilizer σ →
      k p ∈ SmoothForm.isotopyStabilizer σ := by
  obtain ⟨U, V, φ, hφ₀, hφσ⟩ := hσ.exists_diffeomorph_opens_cotangent_diagonal
  have hσc : σ ∈ closedForms I M 2 := hσ.isClosed.mem_closedForms
  filter_upwards [φ.eventually_exists_endpointFlux_eq_neg (fun x ↦ (hφ₀ x).imp fun _ h ↦ h.1)
    hφσ hσc hk hk₀] with p hp hkσ
  obtain ⟨-, -, -, -, h, -⟩ := hp hkσ
  exact h

end TauCeti.SmoothTwoForm.IsSymplectic
