/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import TauCeti.Analysis.Calculus.TangentCone.Chart
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Transverse discs in a flattened set

Let a chart `e` flatten a set `S` onto a closed linear subspace `L` near a point `y` of `S`, and
let `π : E →L[𝕜] G` be a continuous linear surjection onto a finite-dimensional space. If the
tangent space of `S` at `y` and the kernel of `π` together span `E`, then `π` maps the tangent
space of `S` onto `G`, and `S` contains a disc through `y` that `π` sees as a chart of `G`: a map
`ψ : G → E` with `ψ 0 = y`, strictly differentiable at `0` with derivative `ψ'` satisfying
`π ∘ ψ' = id`, whose values near `0` lie in `S`.

When `π` is the projection of a product onto one factor, the disc is parametrized by that factor
and its derivative is a section of the projection. Discs of this kind, in an unstable manifold
crossing the stable plane of a hyperbolic box, are the input of the gluing of broken Morse
trajectories. The disc is `z ↦ e⁻¹ (e y + s z)` for a continuous linear right inverse
`s : G → L` of the restriction of `π ∘ A⁻¹` to `L`, where `A` is the derivative of `e` at `y`.

When moreover `dim L ≤ dim G`, so that `S` and the kernel of `π` have complementary dimensions,
the restriction of `π ∘ A⁻¹` to `L` is an isomorphism onto `G`, and near `y` the set `S` is a
Lipschitz graph over `G`: two of its points are at distance at most a constant times the distance
of their images under `π`. This is what makes the points of `S` with given image under `π` unique
near `y`, for instance in the uniqueness of glued trajectories.

## Main results

* `TauCeti.IsSliceChart.exists_hasStrictFDerivAt_comp_eq_id`: a flattened set transverse to the
  kernel of a surjection onto a finite-dimensional space contains a disc on which the surjection
  restricts to a chart.
* `TauCeti.IsSliceChart.exists_forall_norm_sub_le_mul_norm_sub`: in complementary dimensions, the
  flattened set is locally a Lipschitz graph over the target of the surjection.

## References

* V. Guillemin and A. Pollack, *Differential Topology*, Prentice-Hall, 1974, Chapter 1, §5.
-/

public section

open Filter Set Topology

namespace TauCeti

namespace IsSliceChart

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G] [FiniteDimensional 𝕜 G]
  {e : OpenPartialHomeomorph E F} {L : Submodule 𝕜 F} {S : Set E} {y : E} {A : E ≃L[𝕜] F}

omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 G] in
/-- If the tangent space of a set `S` flattened by `e` onto `L` and the kernel of a surjection `π`
span `E`, then `π` maps the tangent space `A⁻¹ L` onto `G`: the restriction of `π ∘ A⁻¹` to `L` is
onto. -/
private theorem range_comp_eq_top (h : IsSliceChart e (L : Set F) S)
    (hL : IsClosed (L : Set F)) (hy : y ∈ e.source) (hyS : y ∈ S)
    (hA : HasFDerivAt e (A : E →L[𝕜] F) y) {π : E →L[𝕜] G} (hπ : π.range = ⊤)
    (htr : Submodule.span 𝕜 (tangentConeAt 𝕜 S y) ⊔ π.ker = ⊤) :
    (π ∘L (A.symm : F →L[𝕜] E) ∘L L.subtypeL).range = ⊤ := by
  rw [h.span_tangentConeAt_eq_comap hL hy hyS hA] at htr
  refine eq_top_iff.2 fun g _ ↦ ?_
  obtain ⟨x, rfl⟩ : g ∈ π.range := hπ ▸ Submodule.mem_top
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 (htr ▸ Submodule.mem_top : x ∈ _)
  refine ⟨⟨A u, hu⟩, ?_⟩
  simp_all

/-- **A transverse disc in a flattened set.** Let the chart `e`, strictly differentiable at `y`
with invertible derivative `A`, flatten `S` onto a closed subspace `L` near the point `y` of `S`.
If the tangent space of `S` at `y` and the kernel of a continuous linear surjection `π` onto a
finite-dimensional space span `E`, then there is a map `ψ` with `ψ 0 = y`, strictly differentiable
at `0` with derivative `ψ'` such that `π ∘ ψ' = id`, whose values near `0` lie in `S`. -/
theorem exists_hasStrictFDerivAt_comp_eq_id (h : IsSliceChart e (L : Set F) S)
    (hL : IsClosed (L : Set F)) (hy : y ∈ e.source) (hyS : y ∈ S)
    (hA : HasStrictFDerivAt e (A : E →L[𝕜] F) y) {π : E →L[𝕜] G} (hπ : π.range = ⊤)
    (htr : Submodule.span 𝕜 (tangentConeAt 𝕜 S y) ⊔ π.ker = ⊤) :
    ∃ (ψ : G → E) (ψ' : G →L[𝕜] E), HasStrictFDerivAt ψ ψ' 0 ∧
      π ∘L ψ' = ContinuousLinearMap.id 𝕜 G ∧ ψ 0 = y ∧ ∀ᶠ z in 𝓝 0, ψ z ∈ S := by
  -- `π` maps the tangent space `A⁻¹ L` onto `G`, so `π ∘ A⁻¹` has a right inverse on `L`.
  set P : L →L[𝕜] G := π ∘L (A.symm : F →L[𝕜] E) ∘L L.subtypeL with hPdef
  obtain ⟨s, hs⟩ := P.exists_rightInverse_of_surjective
    (range_comp_eq_top h hL hy hyS hA.hasFDerivAt hπ htr)
  have hey : e y ∈ L := (h.mem_iff hy).1 hyS
  have hyt : e y ∈ e.target := e.map_source hy
  have hlin : HasStrictFDerivAt (fun z ↦ e y + (s z : F)) (L.subtypeL ∘L s) 0 :=
    (L.subtypeL ∘L s).hasStrictFDerivAt.const_add (e y)
  refine ⟨fun z ↦ e.symm (e y + (s z : F)), (A.symm : F →L[𝕜] E) ∘L L.subtypeL ∘L s, ?_, ?_,
    by simp [e.left_inv hy], ?_⟩
  · have hsymm : HasStrictFDerivAt e.symm (A.symm : F →L[𝕜] E) (e y + (s 0 : F)) := by
      simpa using e.hasStrictFDerivAt_symm hyt (by rwa [e.left_inv hy])
    exact hsymm.comp 0 hlin
  · rw [← hs, hPdef, ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc]
  · -- Near `0`, the point `e y + s z` lies in `L` and in the target of `e`.
    have ht : ∀ᶠ z in 𝓝 (0 : G), e y + (s z : F) ∈ e.target :=
      hlin.continuousAt.preimage_mem_nhds (by simpa using e.open_target.mem_nhds hyt)
    filter_upwards [ht] with z hz
    rw [h.mem_iff (e.map_target hz), e.right_inv hz]
    exact L.add_mem hey (s z).property

/-- In complementary dimensions, `π ∘ A⁻¹` restricts to an isomorphism from `L` onto `G`, so it
bounds the vectors of `L` from below: `‖u‖ ≤ m ‖π (A⁻¹ u)‖`. -/
private theorem exists_forall_norm_le_mul_norm [FiniteDimensional 𝕜 L]
    (h : IsSliceChart e (L : Set F) S) (hL : IsClosed (L : Set F)) (hy : y ∈ e.source)
    (hyS : y ∈ S) (hA : HasFDerivAt e (A : E →L[𝕜] F) y) {π : E →L[𝕜] G}
    (hπ : π.range = ⊤) (htr : Submodule.span 𝕜 (tangentConeAt 𝕜 S y) ⊔ π.ker = ⊤)
    (hdim : Module.finrank 𝕜 L ≤ Module.finrank 𝕜 G) :
    ∃ m : ℝ, 0 ≤ m ∧ ∀ u : L, ‖u‖ ≤ m * ‖π ((A.symm : F →L[𝕜] E) u)‖ := by
  set P : L →L[𝕜] G := π ∘L (A.symm : F →L[𝕜] E) ∘L L.subtypeL
  have hP := range_comp_eq_top h hL hy hyS hA hπ htr
  have hsurj : Function.Surjective P := LinearMap.range_eq_top.1 hP
  have hrank : Module.finrank 𝕜 L = Module.finrank 𝕜 G := by
    refine le_antisymm hdim ?_
    have := LinearMap.finrank_range_le (P : L →ₗ[𝕜] G)
    rwa [LinearMap.range_eq_top.2 (by rw [ContinuousLinearMap.coe_coe]; exact hsurj),
      finrank_top] at this
  have hinj : Function.Injective P :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).2 hsurj
  set Q : L ≃L[𝕜] G :=
    (LinearEquiv.ofBijective (P : L →ₗ[𝕜] G) ⟨hinj, hsurj⟩).toContinuousLinearEquiv
  refine ⟨‖(Q.symm : G →L[𝕜] L)‖, norm_nonneg _, fun u ↦ ?_⟩
  have h' := (Q.symm : G →L[𝕜] L).le_opNorm (Q u)
  rwa [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] at h'

omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 G] in
/-- The estimate behind `exists_forall_norm_sub_le_mul_norm_sub`: if `x - x'` is `B v` up to an
error `c ‖v‖`, and `π` bounds `v` from below through `B`, `‖v‖ ≤ m ‖π (B v)‖`, with
`m ‖π‖ c ≤ 1 / 2`, then `π` bounds `x - x'` from below. -/
private theorem norm_sub_le_of_norm_sub_sub_le {B : F →L[𝕜] E} {π : E →L[𝕜] G} {c m : ℝ}
    (hc : 0 ≤ c) (hm0 : 0 ≤ m) (hmc : m * ‖π‖ * c ≤ 1 / 2) {x x' : E} {v : F}
    (hr : ‖x - x' - B v‖ ≤ c * ‖v‖) (hv : ‖v‖ ≤ m * ‖π (B v)‖) :
    ‖x - x'‖ ≤ (‖B‖ + c) * (2 * m) * ‖π x - π x'‖ := by
  -- The component of `v` seen by `π` controls it, up to the error.
  have hπr : ‖π (B v)‖ ≤ ‖π x - π x'‖ + ‖π‖ * (c * ‖v‖) := by
    have h₁ : π (B v) = (π x - π x') - π (x - x' - B v) := by
      simp only [map_sub]; abel
    rw [h₁]
    refine (norm_sub_le _ _).trans ?_
    gcongr
    exact (π.le_opNorm _).trans (mul_le_mul_of_nonneg_left hr (norm_nonneg _))
  have hv' : ‖v‖ ≤ 2 * m * ‖π x - π x'‖ := by
    have h₂ : ‖v‖ ≤ m * ‖π x - π x'‖ + m * ‖π‖ * c * ‖v‖ := by
      calc ‖v‖ ≤ m * (‖π x - π x'‖ + ‖π‖ * (c * ‖v‖)) :=
            hv.trans (mul_le_mul_of_nonneg_left hπr hm0)
        _ = m * ‖π x - π x'‖ + m * ‖π‖ * c * ‖v‖ := by ring
    nlinarith [norm_nonneg v, mul_le_mul_of_nonneg_right hmc (norm_nonneg v)]
  calc ‖x - x'‖ ≤ ‖B v‖ + c * ‖v‖ := by
        have := norm_le_insert' (x - x') (B v)
        linarith
    _ ≤ ‖B‖ * ‖v‖ + c * ‖v‖ := by gcongr; exact B.le_opNorm _
    _ = (‖B‖ + c) * ‖v‖ := by ring
    _ ≤ (‖B‖ + c) * (2 * m * ‖π x - π x'‖) := by gcongr
    _ = (‖B‖ + c) * (2 * m) * ‖π x - π x'‖ := by ring

/-- **A flattened set of complementary dimension is locally a Lipschitz graph.** Let the chart
`e`, strictly differentiable at `y` with invertible derivative `A`, flatten `S` onto a closed
finite-dimensional subspace `L` near the point `y` of `S`, and let the tangent space of
`S` at `y` and the kernel of a continuous linear surjection `π` onto a finite-dimensional space `G`
span `E`. If `dim L ≤ dim G`, so that `S` and the kernel of `π` meet transversally in complementary
dimensions, then near `y` the points of `S` are determined by their images under `π`, in a
Lipschitz way: `‖x - x'‖ ≤ K ‖π x - π x'‖`. -/
theorem exists_forall_norm_sub_le_mul_norm_sub [FiniteDimensional 𝕜 L]
    (h : IsSliceChart e (L : Set F) S) (hy : y ∈ e.source)
    (hyS : y ∈ S) (hA : HasStrictFDerivAt e (A : E →L[𝕜] F) y) {π : E →L[𝕜] G}
    (hπ : π.range = ⊤) (htr : Submodule.span 𝕜 (tangentConeAt 𝕜 S y) ⊔ π.ker = ⊤)
    (hdim : Module.finrank 𝕜 L ≤ Module.finrank 𝕜 G) :
    ∃ K : ℝ, ∃ U ∈ 𝓝 y, ∀ x ∈ S ∩ U, ∀ x' ∈ S ∩ U, ‖x - x'‖ ≤ K * ‖π x - π x'‖ := by
  -- `π ∘ A⁻¹` bounds the vectors of `L` from below.
  obtain ⟨m, hm0, hm⟩ := exists_forall_norm_le_mul_norm h L.isClosed_of_finiteDimensional hy hyS
    hA.hasFDerivAt hπ htr hdim
  have hmπ : 0 ≤ m * ‖π‖ := mul_nonneg hm0 (norm_nonneg _)
  -- The inverse of `e` is strictly differentiable at `e y`; take the error below `c`.
  set c : ℝ := 1 / (2 * (m * ‖π‖ + 1)) with hcdef
  have hc : 0 < c := one_div_pos.2 (by linarith)
  have hmc : m * ‖π‖ * c ≤ 1 / 2 := by
    rw [hcdef, mul_one_div, div_le_div_iff₀ (by linarith)
      (by norm_num)]
    nlinarith
  have hyt : e y ∈ e.target := e.map_source hy
  have hsymm : HasStrictFDerivAt e.symm (A.symm : F →L[𝕜] E) (e y) := by
    simpa using e.hasStrictFDerivAt_symm hyt (by rwa [e.left_inv hy])
  have hsmall := (hasStrictFDerivAt_iff_isLittleO.1 hsymm).def hc
  obtain ⟨V₁, hV₁, V₂, hV₂, hV⟩ := mem_nhds_prod_iff.1 hsmall
  set U := e.source ∩ e ⁻¹' (V₁ ∩ V₂ ∩ e.target)
  have hU : U ∈ 𝓝 y := inter_mem (e.open_source.mem_nhds hy)
    ((e.continuousAt hy).preimage_mem_nhds
      (inter_mem (inter_mem hV₁ hV₂) (e.open_target.mem_nhds hyt)))
  refine ⟨(‖(A.symm : F →L[𝕜] E)‖ + c) * (2 * m), U, hU,
    fun x ⟨hxS, hxs, hxV⟩ x' ⟨hx'S, hx's, hx'V⟩ ↦ ?_⟩
  -- Read `x` and `x'` through `e`, as points `ℓ` and `ℓ'` of `L`.
  set ℓ := e x
  set ℓ' := e x'
  have hℓ : ℓ - ℓ' ∈ L := L.sub_mem ((h.mem_iff hxs).1 hxS) ((h.mem_iff hx's).1 hx'S)
  have hr : ‖x - x' - (A.symm : F →L[𝕜] E) (ℓ - ℓ')‖ ≤ c * ‖ℓ - ℓ'‖ := by
    have := hV (mk_mem_prod hxV.1.1 hx'V.1.2)
    simpa only [mem_ofPred_eq, e.left_inv hxs, e.left_inv hx's] using this
  exact norm_sub_le_of_norm_sub_sub_le hc.le hm0 hmc hr (hm ⟨ℓ - ℓ', hℓ⟩)

end IsSliceChart

end TauCeti
