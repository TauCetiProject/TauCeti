/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Family
public import TauCeti.Geometry.Symplectic.Flux.Trans
public import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.DiagonalChart

/-!
# The flux of a path of graphs in the Weinstein chart of the diagonal

Let `σ` be a closed two-form on a manifold `M` and let `φ : U ≃ V` be a chart from an open set `U`
of `M × M` to an open set `V` of `T*M` pulling the canonical form `ω = -dλ` back to
`pr₂^* σ - pr₁^* σ`, such as the Weinstein chart of the diagonal of a compact symplectic manifold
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

On a compact manifold such diffeotopies exist for all small multiples `c θ`
(`Diffeomorph.eventually_exists_diffeotopy_symm_section_smul_eq_graph`): near `0`, the images of the
graphs of `s θ` are graphs of diffeomorphisms depending smoothly on `s`
(`Diffeomorph.eventually_exists_symm_section_eq_graph`), and a path in a smooth family of
diffeomorphisms is a diffeotopy (`TauCeti.Diffeotopy.exists_apply_eq_of_contMDiff`). So for `c`
near `0`, the path of graphs of `t c θ` is a path of symplectomorphisms with flux `-c [θ]`
(`Diffeomorph.eventually_exists_diffeotopy_flux_eq_neg`). Read with `θ = θ_h`, the one-form of a
symplectomorphism `h` near the identity, and the chart coordinate `η_h = -θ_h`, the path of graphs
of `t θ_h` has flux `[η_h]`.

## Main results

* `TauCeti.CotangentBundle.homotopyOperator_mpullback_symplecticForm_smul_section`: the homotopy
  operator sends the pullback of `ω` along `(x, t) ↦ t θ_x` to `-θ`.
* `Diffeomorph.mpullback_timeSlice_eq_of_symm_section_smul_eq_graph`: every map of the path of
  graphs preserves `σ`.
* `Diffeomorph.fluxForm_add_mem_exactForms_of_symm_section_smul_eq_graph`,
  `Diffeomorph.flux_eq_neg_of_symm_section_smul_eq_graph`: the flux of the path of graphs of
  `t θ` is `-[θ]`.
* `Diffeomorph.eventually_exists_diffeotopy_symm_section_smul_eq_graph`,
  `Diffeomorph.eventually_exists_diffeotopy_flux_eq_neg`: on a compact manifold, for small
  multiples `c θ` the path of graphs exists, and has flux `-c [θ]`.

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
  have h₀ : mextDeriv (homotopyOperator β.val) x = 0 := by rw [hβ₀, mextDeriv_zero]; rfl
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
  -- Restrict the cylinder identity to time `t`: `(h_t ∘ f_t)^* σ - f_t^* σ = -d(t θ) = 0`.
  have hslice (Φ : TauCeti.Diffeotopy I ∞ M) :
      SmoothForm.mpullback (fun x : M ↦ (x, t)) (contMDiff_id.prodMk contMDiff_const)
        (SmoothForm.mpullback Φ.cylinderMap Φ.contMDiff_cylinderMap σ) =
      SmoothForm.mpullback (Φ.timeSlice t) (Φ.timeSlice t).contMDiff σ := by
    rw [SmoothForm.mpullback_mpullback]
    exact SmoothForm.mpullback_congr _ _
      (funext fun x ↦ (Φ.cylinderMap_apply (x, t)).trans (Φ.timeSlice_apply t x).symm) σ
  have hsec : SmoothForm.mpullback (fun x : M ↦ (x, t)) (contMDiff_id.prodMk contMDiff_const)
      (SmoothForm.mpullback _ (CotangentBundle.contMDiff_cylinder_smul_section θ)
        (CotangentBundle.symplecticForm I M)) = 0 := by
    rw [SmoothForm.mpullback_mpullback]
    refine (SmoothForm.mpullback_congr _ (SmoothForm.degreeOneEquiv ((t : ℝ) • θ)).contMDiff
      (funext fun _ ↦ rfl) _).trans ?_
    rw [CotangentBundle.mpullback_symplecticForm, map_smul,
      (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero θ).1 hθ, smul_zero, neg_zero]
  have h := congrArg
    (SmoothForm.mpullback (fun x : M ↦ (x, t)) (contMDiff_id.prodMk contMDiff_const))
    (φ.mpullback_cylinderMap_trans_sub hφσ hV hgraph)
  rw [map_sub, hslice, hslice, hsec, TauCeti.Diffeotopy.timeSlice_trans,
    SmoothForm.mpullback_congr _ ((G.timeSlice t).contMDiff.comp (F.timeSlice t).contMDiff)
      (Diffeomorph.coe_trans (F.timeSlice t) (G.timeSlice t)),
    ← SmoothForm.mpullback_mpullback _ _ (F.timeSlice t).contMDiff (G.timeSlice t).contMDiff,
    sub_eq_zero] at h
  -- Pullback along the diffeomorphism `f_t` is injective.
  have := congrArg (SmoothForm.mpullback (F.timeSlice t).symm (F.timeSlice t).symm.contMDiff) h
  rwa [SmoothForm.mpullback_symm_mpullback, SmoothForm.mpullback_symm_mpullback] at this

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
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  -- The flux form of `h ∘ f` is the flux form of `f` minus `θ`.
  have htrans : θ = F.fluxForm σ - (F.trans G).fluxForm σ := by
    rw [← neg_sub, ← neg_eq_iff_eq_neg]
    apply Subtype.ext
    rw [Submodule.coe_sub, TauCeti.Diffeotopy.coe_fluxForm, TauCeti.Diffeotopy.coe_fluxForm,
      ← homotopyOperator_sub ((SmoothForm.mpullback _ _ σ).isSmoothForm.of_le (by simp))
        ((SmoothForm.mpullback _ _ σ).isSmoothForm.of_le (by simp)), ← Submodule.coe_sub,
      φ.mpullback_cylinderMap_trans_sub hφσ hV hgraph,
      CotangentBundle.homotopyOperator_mpullback_symplecticForm_smul_section, NegMemClass.coe_neg]
  -- The flux form of `h ∘ f` is also that of `h` plus that of `f` for `h₁^* σ = σ`.
  have key := F.fluxForm_trans_sub_sub_mem_exactForms G hσ
  rw [TauCeti.Diffeotopy.final_def,
    φ.mpullback_timeSlice_eq_of_symm_section_smul_eq_graph hφσ hθ hV hgraph 1] at key
  convert neg_mem key using 1
  rw [htrans]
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

/-- **Paths of graphs of small multiples exist.** Let `M` be compact and let `φ : U ≃ V` be a
Weinstein chart of the diagonal, sending `(x, x)` to the zero covector at `x` and pulling `ω` back
to `pr₂^* σ - pr₁^* σ`. For a one-form `θ` and every `c` near `0`, the multiples `t c θ`,
`t ∈ [0, 1]`, have graphs in `V`, and there are diffeotopies `f_t`, `h_t` with
`φ⁻¹(t c θ_x) = (f_t x, h_t (f_t x))`: the images of these graphs are the graphs of the path
`h`. -/
theorem eventually_exists_diffeotopy_symm_section_smul_eq_graph [FiniteDimensional ℝ E]
    [I.Boundaryless] [CompactSpace M] [T2Space M]
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    (hφσ : SmoothForm.mpullback φ φ.contMDiff
        (SmoothForm.mpullback (Subtype.val : V → CotangentBundle I M) contMDiff_subtypeVal
          (CotangentBundle.symplecticForm I M)) =
      SmoothForm.mpullback (Subtype.val : U → M × M) contMDiff_subtypeVal (-σ.twistedProd σ))
    (θ : SmoothForm I M ℝ 1) :
    ∀ᶠ c in 𝓝 (0 : ℝ), ∃ (hV : ∀ (t : unitInterval) x, TotalSpace.mk' (E →L[ℝ] ℝ) x
        (SmoothForm.degreeOneEquiv ((t : ℝ) • c • θ) x) ∈ V) (F G : TauCeti.Diffeotopy I ∞ M),
      ∀ t x, (φ.symm ⟨_, hV t x⟩ : M × M) = (F (t, x), G (t, F (t, x))) := by
  -- For `s` in an interval `(-ε, ε)` the images of the graphs of `s θ` are graphs of
  -- diffeomorphisms `h_s`, parametrized by diffeomorphisms `f_s`.
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    (φ.eventually_exists_symm_section_eq_graph hφ₀ hφσ (α := fun s : ℝ ↦ s • θ)
      (CotangentBundle.contMDiff_smul_section θ) (zero_smul ℝ θ))
  let B : Opens ℝ := ⟨Metric.ball 0 ε, Metric.isOpen_ball⟩
  choose hVB f h hgr _ _ using fun s : B ↦ hball (Metric.mem_ball.1 s.property)
  obtain ⟨hf, hh⟩ := φ.contMDiff_family_of_symm_section_smul_eq_graph hVB f h hgr
  -- At the parameter `0`, the chart sends the zero section back to the diagonal.
  have h₀ (s : B) (hs : (s : ℝ) = 0) (x : M) : f s x = x ∧ h s x = x := by
    obtain ⟨hx, hφx⟩ := hφ₀ x
    have hzero : (⟨_, hVB s x⟩ : V) = φ ⟨(x, x), hx⟩ :=
      Subtype.ext (by rw [hφx]; simp [hs, zeroSection])
    have hpair := hgr s x
    rw [hzero, φ.symm_apply_apply] at hpair
    have h₁ : x = f s x := congrArg Prod.fst hpair
    have h₂ : x = h s (f s x) := congrArg Prod.snd hpair
    rw [← h₁] at h₂
    exact ⟨h₁.symm, h₂.symm⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with c hc
  -- The path `t ↦ t c` in `(-ε, ε)`.
  have hγ (t : unitInterval) : (t : ℝ) * c ∈ B := by
    have ht : ‖(t : ℝ)‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg t.property.1]
      exact t.property.2
    rw [mem_ball_zero_iff] at hc
    change (t : ℝ) * c ∈ Metric.ball (0 : ℝ) ε
    rw [mem_ball_zero_iff, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg c) ht).trans_lt hc
  let γ : unitInterval → B := fun t ↦ ⟨(t : ℝ) * c, hγ t⟩
  have hγs : ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ γ := (ContMDiff.subtypeVal_comp_iff B γ).1
    ((contDiff_id.mul contDiff_const : ContDiff ℝ ∞ fun r : ℝ ↦ r * c).contMDiff.comp
      contMDiff_subtypeVal_Icc)
  have hγ₀ : ((γ 0 : B) : ℝ) = 0 := zero_mul c
  obtain ⟨F, hF⟩ := TauCeti.Diffeotopy.exists_apply_eq_of_contMDiff f hf (by simp) hγs
    fun x ↦ (h₀ _ hγ₀ x).1
  obtain ⟨G, hG⟩ := TauCeti.Diffeotopy.exists_apply_eq_of_contMDiff h hh (by simp) hγs
    fun x ↦ (h₀ _ hγ₀ x).2
  have hsmul (t : unitInterval) : (t : ℝ) • c • θ = ((γ t : B) : ℝ) • θ := smul_smul _ _ _
  refine ⟨fun t x ↦ by rw [hsmul]; exact hVB (γ t) x, F, G, fun t x ↦ ?_⟩
  refine (congrArg (fun z ↦ (φ.symm z : M × M)) (Subtype.ext (congrArg (fun α ↦
    TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x
      (SmoothForm.degreeOneEquiv α x)) (hsmul t)))).trans
    ((hgr (γ t) x).trans (Prod.ext (hF (t, x)).symm ?_))
  exact ((hG (t, F (t, x))).trans (congrArg (h (γ t)) (hF (t, x)))).symm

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
  filter_upwards [φ.eventually_exists_diffeotopy_symm_section_smul_eq_graph hφ₀ hφσ θ.val]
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

end Diffeomorph
