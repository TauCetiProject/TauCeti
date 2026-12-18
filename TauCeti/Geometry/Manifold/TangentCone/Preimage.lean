/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.TangentCone.Basic
import TauCeti.Geometry.Manifold.IsManifold.Prod
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Comp
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Cutting a flattened set by a transverse preimage

Let `F : M → M'` be a `C^n` map (`n ≥ 1`) between manifolds modelled on finite-dimensional spaces
`E` and `E'`, let `s ⊆ M` be flattened near a point `y` by a chart of the maximal atlas, and let
`t ⊆ M'` be flattened near `F y` by a chart of the maximal atlas. If the derivative of `F` at `y`
carries the tangent space of `s` onto a subspace which, together with the tangent space of `t` at
`F y`, spans `E'`, then a chart of the maximal atlas of `M` flattens `s ∩ F⁻¹ t` near `y` onto the
subspace of the tangent vectors of `s` that the derivative of `F` carries into the tangent space of
`t` (`TauCeti.exists_isSliceChart_inter_preimage_of_map_sup_eq_top`). For `s = M` this is the
local form of the theorem that the preimage of an embedded submanifold under a transverse map is
an embedded submanifold. That subspace is the tangent space of the cut at `y`
(`TauCeti.span_mtangentConeAt_inter_preimage_of_map_sup_eq_top`). Both hold for a product `F × M`
with its product model `𝓘(𝕜, F).prod 𝓘(𝕜, E)`, read through the product charts with values in
`F × E` (`TauCeti.exists_isSliceChart_inter_preimage_and_span_mtangentConeAt_eq_prod`).

Near `F y`, `t` is the zero set of its normal coordinates `P ∘ ψ`, for a slice chart `ψ` of `t`
and a linear surjection `P` whose kernel is the model subspace of `ψ`. So `s ∩ F⁻¹ t` is the cut of
`s` by the zero set of `P ∘ ψ ∘ F`, and transversality of `F` makes this cut transverse, so that
`TauCeti.exists_isSliceChart_inter_preimage_of_span_mtangentConeAt_sup_ker_eq_top` applies.

## Main results

* `TauCeti.range_eq_top_and_sup_ker_eq_top_of_isSliceChart`: the normal coordinates of a
  flattened set, read along a linear map transverse to it, are onto with the expected kernel.
* `TauCeti.exists_isSliceChart_inter_preimage_of_map_sup_eq_top`: slice charts of the cut of a
  flattened set by the preimage of a flattened set under a transverse map.
* `TauCeti.span_mtangentConeAt_inter_preimage_of_map_sup_eq_top`: the tangent space of that cut.
* `TauCeti.exists_isSliceChart_inter_preimage_and_span_mtangentConeAt_eq_prod`: both, for a cut
  of a product `F × M` with its product model.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Chapter 6, *Transversality*.
-/

public section

open Function Set
open scoped ContDiff Manifold

namespace TauCeti

variable {𝕜 E E' M M' : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [FiniteDimensional 𝕜 E']
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace M'] [ChartedSpace E' M']
  {n : ℕ∞ω} [IsManifold 𝓘(𝕜, E) n M] [IsManifold 𝓘(𝕜, E') n M'] {F : M → M'} {s : Set M}
  {t : Set M'} {y : M} {ψ : OpenPartialHomeomorph M' E'} {L' : Submodule 𝕜 E'}

omit [FiniteDimensional 𝕜 E] in
/-- **The cut is transverse.** Let `ψ` be a slice chart of `t` at `x ∈ t` and `P` a surjection
whose kernel is its model subspace, so that `t` is the zero set of `P ∘ ψ` near `x`. If a linear
map `d : E → E'` carries a subspace `W` onto a subspace which, together with the tangent space of
`t` at `x`, spans `E'`, then `P ∘ dψ ∘ d` is onto, its kernel is the preimage under `d` of the
tangent space of `t`, and with `W` it spans `E`. For `d` the derivative of a map `F` with
`F y = x` and `W` the tangent space of a set at `y`, this says that the normal coordinates
`P ∘ ψ ∘ F` of `t` along `F` cut that set transversely. -/
theorem range_eq_top_and_sup_ker_eq_top_of_isSliceChart (hn : 1 ≤ n) {x : M'}
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(𝕜, E') n M') (hxψ : x ∈ ψ.source)
    (ht : IsSliceChart ψ (L' : Set E') t) (hxt : x ∈ t) {W : Submodule 𝕜 E} {d : E →ₗ[𝕜] E'}
    (htr : W.map d ⊔ Submodule.span 𝕜 (mtangentConeAt 𝓘(𝕜, E') t x) = ⊤)
    {C : Type*} [AddCommGroup C] [Module 𝕜 C] {P : E' →ₗ[𝕜] C} (hP : Surjective P)
    (hPL : LinearMap.ker P = L') :
    LinearMap.range ((P ∘ₗ (mfderiv 𝓘(𝕜, E') 𝓘(𝕜, E') ψ x).toLinearMap) ∘ₗ d) = ⊤ ∧
      W ⊔ (Submodule.span 𝕜 (mtangentConeAt 𝓘(𝕜, E') t x)).comap d = ⊤ ∧
      LinearMap.ker ((P ∘ₗ (mfderiv 𝓘(𝕜, E') 𝓘(𝕜, E') ψ x).toLinearMap) ∘ₗ d) =
        (Submodule.span 𝕜 (mtangentConeAt 𝓘(𝕜, E') t x)).comap d := by
  set dψ : E' →ₗ[𝕜] E' := (mfderiv 𝓘(𝕜, E') 𝓘(𝕜, E') ψ x).toLinearMap
  -- `dψ` is invertible, and the kernel of `P ∘ dψ` is the tangent space of `t`.
  have hp : LinearMap.range (P ∘ₗ dψ) = ⊤ := LinearMap.range_eq_top.2
    (hP.comp (isInvertible_mfderiv_chart (IsManifold.maximalAtlas_subset_of_le hn hψ)
      hxψ).surjective)
  have hker : LinearMap.ker (P ∘ₗ dψ) = Submodule.span 𝕜 (mtangentConeAt 𝓘(𝕜, E') t x) := by
    rw [LinearMap.ker_comp, hPL, ht.span_mtangentConeAt_eq_comap (zero_lt_one.trans_le hn).ne' hψ
      L'.isClosed_of_finiteDimensional hxψ hxt]
    -- `dψ` is this derivative, read as a linear map of the model space.
    rfl
  -- Transversality moves through the surjection `P ∘ dψ` (`LinearMap.map_eq_top_iff`).
  have hW : W.map ((P ∘ₗ dψ) ∘ₗ d) = ⊤ := by
    rw [Submodule.map_comp, LinearMap.map_eq_top_iff hp, hker]
    exact htr
  have hrange : LinearMap.range ((P ∘ₗ dψ) ∘ₗ d) = ⊤ :=
    eq_top_iff.2 (hW ▸ LinearMap.map_le_range)
  have hker₂ : LinearMap.ker ((P ∘ₗ dψ) ∘ₗ d) =
      (Submodule.span 𝕜 (mtangentConeAt 𝓘(𝕜, E') t x)).comap d := by
    rw [LinearMap.ker_comp, hker]
  have hsup := (LinearMap.map_eq_top_iff hrange).1 hW
  rw [hker₂] at hsup
  exact ⟨hrange, hsup, hker₂⟩

/-- **Cutting a flattened set by a transverse preimage.** Let `F : M → M'` be `C^n` with `n ≥ 1`,
let a chart `q` of the maximal atlas of `M` flatten `s` onto a subspace near `y`, and let a chart
`ψ` of the maximal atlas of `M'` flatten `t` onto a subspace near `F y ∈ t`. If the derivative of
`F` at `y` carries the tangent space of `s` onto a subspace which, together with the tangent space
of `t` at `F y`, spans `E'`, then a chart of the maximal atlas of `M` flattens `s ∩ F⁻¹ t` near
`y` onto the subspace of the tangent vectors of `s` at `y` that the derivative of `F` carries into
the tangent space of `t` at `F y`. -/
theorem exists_isSliceChart_inter_preimage_of_map_sup_eq_top (hn : 1 ≤ n)
    (hF : ContMDiff 𝓘(𝕜, E) 𝓘(𝕜, E') n F) {q : OpenPartialHomeomorph M E} {L : Submodule 𝕜 E}
    (hq : q ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M) (hs : IsSliceChart q (L : Set E) s)
    (hyq : y ∈ q.source) (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(𝕜, E') n M')
    (ht : IsSliceChart ψ (L' : Set E') t) (hyψ : F y ∈ ψ.source) (hyt : F y ∈ t)
    (htr : ((Submodule.span 𝕜 (mtangentConeAt 𝓘(𝕜, E) s y)).map
        ((mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E') F y).toLinearMap : E →ₗ[𝕜] E') : Submodule 𝕜 E') ⊔
      Submodule.span 𝕜 (mtangentConeAt 𝓘(𝕜, E') t (F y)) = ⊤) :
    ∃ q' : OpenPartialHomeomorph M E, y ∈ q'.source ∧
      q' ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M ∧
      IsSliceChart q' ((Submodule.span 𝕜 (mtangentConeAt 𝓘(𝕜, E) s y) ⊓
        (Submodule.span 𝕜 (mtangentConeAt 𝓘(𝕜, E') t (F y))).comap
          ((mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E') F y).toLinearMap : E →ₗ[𝕜] E') : Submodule 𝕜 E) : Set E)
        (s ∩ F ⁻¹' t) := by
  -- Near `F y`, `t` is the zero set of the normal coordinates `P ∘ ψ` of `ψ`.
  obtain ⟨C, hC⟩ := L'.exists_isCompl
  set P : E' →ₗ[𝕜] C := C.projectionOnto L' hC.symm
  have hU : IsOpen (F ⁻¹' ψ.source) := ψ.open_source.preimage hF.continuous
  obtain ⟨hgs, hg⟩ := contMDiffOn_and_hasMFDerivAt_chart_comp hn hF hψ hyψ P.toContinuousLinearMap
  obtain ⟨hrange, hsup, hker⟩ := range_eq_top_and_sup_ker_eq_top_of_isSliceChart hn hψ hyψ ht hyt
    (W := Submodule.span 𝕜 (mtangentConeAt 𝓘(𝕜, E) s y)) htr
    (Submodule.projectionOnto_surjective hC.symm) (Submodule.ker_projectionOnto hC.symm)
  -- Cut `s` by the zero set of `g = P ∘ ψ ∘ F`, whose derivative is `P ∘ dψ ∘ dF`.
  set g : M → C := fun w ↦ P.toContinuousLinearMap (ψ (F w))
  have hlin : (mvfderiv 𝓘(𝕜, E) g y).toLinearMap =
      (P ∘ₗ (mfderiv 𝓘(𝕜, E') 𝓘(𝕜, E') ψ (F y)).toLinearMap) ∘ₗ
        (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E') F y).toLinearMap :=
    LinearMap.ext fun v ↦ by
      rw [ContinuousLinearMap.coe_coe, mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
        NormedSpace.fromTangentSpace_apply, hg.mfderiv]
      -- Both sides apply `P` to `dψ (dF v)`. The composites typecheck only through the
      -- identification of the tangent spaces of `E'` with `E'`, which blocks rewriting with
      -- `comp_apply`, so `exact` applies them.
      exact congrFun (LinearMap.coe_toContinuousLinearMap' P) _
  have hkerg : (mvfderiv 𝓘(𝕜, E) g y).ker =
      (Submodule.span 𝕜 (mtangentConeAt 𝓘(𝕜, E') t (F y))).comap
        ((mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E') F y).toLinearMap : E →ₗ[𝕜] E') :=
    (congrArg LinearMap.ker hlin).trans hker
  have hgy : g y = 0 := by
    simp only [g, LinearMap.coe_toContinuousLinearMap']
    rw [← LinearMap.mem_ker, Submodule.ker_projectionOnto]
    exact (ht.mem_iff hyψ).1 hyt
  have hc (K : Submodule 𝕜 E) : K.ClosedComplemented :=
    .of_finiteDimensional_quotient (Submodule.isClosed_of_finiteDimensional _)
  have := FiniteDimensional.completeSpace 𝕜 E
  have := FiniteDimensional.completeSpace 𝕜 C
  obtain ⟨q', hyq', hq', hsq⟩ :=
    exists_isSliceChart_inter_preimage_of_span_mtangentConeAt_sup_ker_eq_top
      (zero_lt_one.trans_le hn).ne' hq hs hyq hU hyψ hgs hgy (by rw [hlin]; exact hrange)
      (by rw [hkerg]; exact hsup) (hc _) (hc _) (hc _)
  rw [hkerg] at hsq
  -- Where `F` lands in the source of `ψ`, the cut is `s ∩ F⁻¹ t`.
  refine ⟨q'.restr (F ⁻¹' ψ.source), by rw [q'.restr_source' _ hU]; exact ⟨hyq', hyψ⟩,
    restr_mem_maximalAtlas (contDiffGroupoid n 𝓘(𝕜, E)) hq' hU,
    isSliceChart_iff.2 fun w hw ↦ ?_⟩
  rw [q'.restr_source' _ hU] at hw
  refine (and_congr_right fun _ ↦ (ht.mem_iff hw.2).trans ?_).trans (hsq.mem_iff hw.1)
  rw [← Submodule.ker_projectionOnto hC.symm, SetLike.mem_coe, LinearMap.mem_ker, mem_preimage,
    mem_singleton_iff]
  simp only [g, P, LinearMap.coe_toContinuousLinearMap']

/-- **The tangent space of a transverse preimage cut.** Under the hypotheses of
`TauCeti.exists_isSliceChart_inter_preimage_of_map_sup_eq_top`, at a point `y ∈ s` the tangent
cone of `s ∩ F⁻¹ t` spans the subspace of the tangent vectors of `s` at `y` that the derivative of
`F` carries into the tangent space of `t` at `F y`: the inclusion and `F` carry tangent vectors of
the cut into these tangent spaces, and the slice chart of the cut gives both the same dimension. -/
theorem span_mtangentConeAt_inter_preimage_of_map_sup_eq_top (hn : 1 ≤ n)
    (hF : ContMDiff 𝓘(𝕜, E) 𝓘(𝕜, E') n F) {q : OpenPartialHomeomorph M E} {L : Submodule 𝕜 E}
    (hq : q ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M) (hs : IsSliceChart q (L : Set E) s)
    (hyq : y ∈ q.source) (hys : y ∈ s) (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(𝕜, E') n M')
    (ht : IsSliceChart ψ (L' : Set E') t) (hyψ : F y ∈ ψ.source) (hyt : F y ∈ t)
    (htr : ((Submodule.span 𝕜 (mtangentConeAt 𝓘(𝕜, E) s y)).map
        ((mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E') F y).toLinearMap : E →ₗ[𝕜] E') : Submodule 𝕜 E') ⊔
      Submodule.span 𝕜 (mtangentConeAt 𝓘(𝕜, E') t (F y)) = ⊤) :
    Submodule.span 𝕜 (mtangentConeAt 𝓘(𝕜, E) (s ∩ F ⁻¹' t) y) =
      Submodule.span 𝕜 (mtangentConeAt 𝓘(𝕜, E) s y) ⊓
        (Submodule.span 𝕜 (mtangentConeAt 𝓘(𝕜, E') t (F y))).comap
          ((mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E') F y).toLinearMap : E →ₗ[𝕜] E') := by
  have hle : Submodule.span 𝕜 (mtangentConeAt 𝓘(𝕜, E) (s ∩ F ⁻¹' t) y) ≤
      Submodule.span 𝕜 (mtangentConeAt 𝓘(𝕜, E) s y) ⊓
        (Submodule.span 𝕜 (mtangentConeAt 𝓘(𝕜, E') t (F y))).comap
          ((mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E') F y).toLinearMap : E →ₗ[𝕜] E') := by
    refine Submodule.span_le.2 fun v hv ↦ ⟨Submodule.subset_span
      (mtangentConeAt_mono inter_subset_left _ hv), ?_⟩
    have hd := ((hF y).mdifferentiableAt (zero_lt_one.trans_le hn).ne').hasMFDerivAt
      |>.hasMFDerivWithinAt (s := s ∩ F ⁻¹' t)
    refine Submodule.subset_span (mtangentConeAt_mono ?_ _ (hd.mapsTo_mtangentConeAt hv))
    rintro _ ⟨w, hw, rfl⟩
    exact hw.2
  obtain ⟨q', hyq', hq', hs'⟩ :=
    exists_isSliceChart_inter_preimage_of_map_sup_eq_top hn hF hq hs hyq hψ ht hyψ hyt htr
  exact Submodule.eq_of_le_of_finrank_eq hle
    (hs'.finrank_span_mtangentConeAt (zero_lt_one.trans_le hn).ne' hq'
      (Submodule.isClosed_of_finiteDimensional _) hyq' ⟨hys, hyt⟩)


/-- **Cutting a flattened set of a product by a transverse preimage.** The two theorems
`TauCeti.exists_isSliceChart_inter_preimage_of_map_sup_eq_top` and
`TauCeti.span_mtangentConeAt_inter_preimage_of_map_sup_eq_top` for a set `s` of a product `F × M`
with its product model `𝓘(𝕜, F).prod 𝓘(𝕜, E)`: if `G : F × M → M'` is `C^n` with `n ≥ 1` and
transverse at `x ∈ s` to a set `t` flattened near `G x`, then a chart of the maximal atlas of
`F × M` flattens `s ∩ G⁻¹ t` near `x` onto the subspace of the tangent vectors of `s` that the
derivative of `G` carries into the tangent space of `t`, which is the tangent space of the cut. -/
theorem exists_isSliceChart_inter_preimage_and_span_mtangentConeAt_eq_prod {F : Type*}
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F] {G : F × M → M'}
    {s : Set (F × M)} {x : F × M} (hn : 1 ≤ n)
    (hG : ContMDiff (𝓘(𝕜, F).prod 𝓘(𝕜, E)) 𝓘(𝕜, E') n G)
    {q : OpenPartialHomeomorph (F × M) (F × E)} {L : Submodule 𝕜 (F × E)}
    (hq : q ∈ IsManifold.maximalAtlas (𝓘(𝕜, F).prod 𝓘(𝕜, E)) n (F × M))
    (hs : IsSliceChart q (L : Set (F × E)) s) (hxq : x ∈ q.source) (hxs : x ∈ s)
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(𝕜, E') n M') (ht : IsSliceChart ψ (L' : Set E') t)
    (hxψ : G x ∈ ψ.source) (hxt : G x ∈ t)
    (htr : ((Submodule.span 𝕜 (mtangentConeAt (𝓘(𝕜, F).prod 𝓘(𝕜, E)) s x)).map
        ((mfderiv (𝓘(𝕜, F).prod 𝓘(𝕜, E)) 𝓘(𝕜, E') G x).toLinearMap : F × E →ₗ[𝕜] E') :
          Submodule 𝕜 E') ⊔ Submodule.span 𝕜 (mtangentConeAt 𝓘(𝕜, E') t (G x)) = ⊤) :
    (∃ q' : OpenPartialHomeomorph (F × M) (F × E), x ∈ q'.source ∧
      q' ∈ IsManifold.maximalAtlas (𝓘(𝕜, F).prod 𝓘(𝕜, E)) n (F × M) ∧
      IsSliceChart q' ((Submodule.span 𝕜 (mtangentConeAt (𝓘(𝕜, F).prod 𝓘(𝕜, E)) s x) ⊓
        (Submodule.span 𝕜 (mtangentConeAt 𝓘(𝕜, E') t (G x))).comap
          ((mfderiv (𝓘(𝕜, F).prod 𝓘(𝕜, E)) 𝓘(𝕜, E') G x).toLinearMap : F × E →ₗ[𝕜] E') :
            Submodule 𝕜 (F × E)) : Set (F × E)) (s ∩ G ⁻¹' t)) ∧
      Submodule.span 𝕜 (mtangentConeAt (𝓘(𝕜, F).prod 𝓘(𝕜, E)) (s ∩ G ⁻¹' t) x) =
        Submodule.span 𝕜 (mtangentConeAt (𝓘(𝕜, F).prod 𝓘(𝕜, E)) s x) ⊓
          (Submodule.span 𝕜 (mtangentConeAt 𝓘(𝕜, E') t (G x))).comap
            ((mfderiv (𝓘(𝕜, F).prod 𝓘(𝕜, E)) 𝓘(𝕜, E') G x).toLinearMap : F × E →ₗ[𝕜] E') := by
  -- Read `F × M` as a manifold modelled on the vector space `F × E`, as the cutting theorems need.
  let _ := chartedSpaceProd F E F M
  have : IsManifold 𝓘(𝕜, F × E) n (F × M) := isManifold_chartedSpaceProd
  rw [← modelWithCornersSelf_prod] at hq hG htr ⊢
  exact ⟨exists_isSliceChart_inter_preimage_of_map_sup_eq_top hn hG hq hs hxq hψ ht hxψ hxt htr,
    span_mtangentConeAt_inter_preimage_of_map_sup_eq_top hn hG hq hs hxq hxs hψ ht hxψ hxt htr⟩

end TauCeti
