/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.LocallyFlat.Basic
public import TauCeti.Geometry.Manifold.NormalForm.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.NormalForm.Theorem

/-!
# The relative normal form

Let `f : M → N` be a `C^n` map, `1 ≤ n`, between manifolds over `ℝ` or `ℂ`, and let `P ⊆ N` be
flattened near `f x ∈ P` by a `C^n` chart `ψ` of `N` onto a subspace `Z` of the model space `E'`,
with a topological complement `W`: `ψ` is a slice chart of `P` onto `Z`
(`TauCeti.IsSliceChart`). The *transverse component* of a continuous linear map `T` into `E'`
relative to `Z` is its component `W.projectionOntoL Z h ∘L T` in `W` along `Z`. Its kernel is the
preimage of `Z` under `T` (`ContinuousLinearMap.ker_projectionOntoL_comp`), and it has a
continuous right inverse exactly when `T` is transverse to `Z` with a closed complemented preimage
(`ContinuousLinearMap.hasRightInverse_projectionOntoL_comp_iff`).

The relative normal form theorem of Diez and Rudolph says that if the transverse component of the
derivative of `ψ ∘ f` at `x` has a generalized inverse, then `f` reads `y ↦ A y + g y` in suitable
`C^n` charts `κ` of `M` centred at `x` and `ρ` of `N` centred at `f x`, where `ρ` is still a slice
chart of `P` onto `Z`, `A` is an abstract normal form valued in `W` whose linear part is that
transverse component, and `g` is a `C^n` map valued in `Z`. So the normal form theorem describes
the component of `f` transverse to `P`, while the chart of `N` keeps `P` flat.

The proof applies the normal form theorem (`ContMDiffOn.exists_normalFormAt`) to the transverse
component `pr_W ∘ ψ ∘ f` of `f`, a `C^n` map into `W`. Its chart `ρ_W` of `W` is extended to the
chart `v ↦ ρ_W (pr_W v) + pr_Z v - pr_Z (ψ (f x))` of `E'`, which preserves `Z` and so keeps `P`
flat when composed with `ψ`.

## Main results

* `ContMDiffOn.exists_relativeNormalForm`: the relative normal form of a `C^n` map, `1 ≤ n`, with
  respect to a slice chart of `P ⊆ N`, when the transverse component of the derivative has a
  generalized inverse.

## References

* T. Diez and G. Rudolph, *Normal form of equivariant maps in infinite dimensions*, Ann. Global
  Anal. Geom. (2021), doi:10.1007/s10455-021-09777-2, Theorem 3.15 and (3.31).
* S. Lang, *Fundamentals of Differential Geometry*, Graduate Texts in Mathematics 191, Springer
  (1999), Chapter II.
-/

public section

noncomputable section

open Set Submodule
open scoped Manifold Topology

namespace TauCeti

section ExtendAlongComplement

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {W Z : Submodule 𝕜 E} (h : W.IsTopCompl Z) {n : WithTop ℕ∞}

/-- The component in `W` of a sum `w + z` with `w ∈ W` and `z ∈ Z` is `w`. -/
private theorem projectionOntoL_coe_add_coe (w : W) (z : Z) :
    W.projectionOntoL Z h ((w : E) + z) = w := by
  rw [map_add, projectionOntoL_apply_left, projectionOntoL_apply_right, add_zero]

/-- The component in `Z` of a sum `w + z` with `w ∈ W` and `z ∈ Z` is `z`. -/
private theorem projectionOntoL_symm_coe_add_coe (w : W) (z : Z) :
    Z.projectionOntoL W h.symm ((w : E) + z) = z := by
  rw [map_add, projectionOntoL_apply_right, projectionOntoL_apply_left, zero_add]

/-- A partial diffeomorphism `ρ` of `W`, extended to the partial diffeomorphism
`v ↦ ρ (pr_W v) + (pr_Z v - c)` of `E = W ⊕ Z`, for `c ∈ Z`. It acts on the component in `Z` by a
translation, so it maps `v` into `Z` exactly when `ρ (pr_W v) = 0`. -/
private def extendAlongCompl (ρ : PartialDiffeomorph 𝓘(𝕜, W) 𝓘(𝕜, W) W W n) (c : Z) :
    PartialDiffeomorph 𝓘(𝕜, E) 𝓘(𝕜, E) E E n where
  toFun v := (ρ (W.projectionOntoL Z h v) : E) + (Z.projectionOntoL W h.symm v - c : Z)
  invFun u := (ρ.symm (W.projectionOntoL Z h u) : E) + (Z.projectionOntoL W h.symm u + c : Z)
  source := W.projectionOntoL Z h ⁻¹' ρ.source
  target := W.projectionOntoL Z h ⁻¹' ρ.target
  map_source' v hv := by
    rw [mem_preimage, projectionOntoL_coe_add_coe h]
    exact ρ.map_source hv
  map_target' u hu := by
    rw [mem_preimage, projectionOntoL_coe_add_coe h]
    exact ρ.map_target hu
  left_inv' v hv := by
    rw [projectionOntoL_coe_add_coe h, projectionOntoL_symm_coe_add_coe h, sub_add_cancel,
      ρ.symm_apply_apply hv, coe_projectionOntoL_apply, coe_projectionOntoL_apply,
      projectionL_add_projectionL_eq_self]
  right_inv' u hu := by
    rw [projectionOntoL_coe_add_coe h, projectionOntoL_symm_coe_add_coe h, add_sub_cancel_right,
      ρ.apply_symm_apply hu, coe_projectionOntoL_apply, coe_projectionOntoL_apply,
      projectionL_add_projectionL_eq_self]
  open_source := ρ.open_source.preimage (W.projectionOntoL Z h).continuous
  open_target := ρ.open_target.preimage (W.projectionOntoL Z h).continuous
  contMDiffOn_toFun := contMDiffOn_iff_contDiffOn.2 <|
    (W.subtypeL.contDiff.comp_contDiffOn ((contMDiffOn_iff_contDiffOn.1 ρ.contMDiffOn).comp
      (W.projectionOntoL Z h).contDiff.contDiffOn fun _ hv ↦ hv)).add
      (Z.subtypeL.contDiff.comp ((Z.projectionOntoL W h.symm).contDiff.sub
        contDiff_const)).contDiffOn
  contMDiffOn_invFun := contMDiffOn_iff_contDiffOn.2 <|
    (W.subtypeL.contDiff.comp_contDiffOn ((contMDiffOn_iff_contDiffOn.1 ρ.symm.contMDiffOn).comp
      (W.projectionOntoL Z h).contDiff.contDiffOn fun _ hv ↦ hv)).add
      (Z.subtypeL.contDiff.comp ((Z.projectionOntoL W h.symm).contDiff.add
        contDiff_const)).contDiffOn

private theorem extendAlongCompl_apply (ρ : PartialDiffeomorph 𝓘(𝕜, W) 𝓘(𝕜, W) W W n) (c : Z)
    (v : E) :
    extendAlongCompl h ρ c v =
      (ρ (W.projectionOntoL Z h v) : E) + (Z.projectionOntoL W h.symm v - c : Z) :=
  (rfl)

private theorem extendAlongCompl_source (ρ : PartialDiffeomorph 𝓘(𝕜, W) 𝓘(𝕜, W) W W n) (c : Z) :
    (extendAlongCompl h ρ c).source = W.projectionOntoL Z h ⁻¹' ρ.source :=
  (rfl)

/-- A chart `ψ` that is a slice chart of `P` onto `Z`, followed by the extension of a partial
diffeomorphism `ρ` of `W` with `ρ 0 = 0`, is still a slice chart of `P` onto `Z`: the extension
lies in `Z` exactly where `ρ ∘ pr_W` vanishes, that is, where `pr_W` does. -/
private theorem isSliceChart_trans_extendAlongCompl {G N : Type*} [TopologicalSpace G]
    [TopologicalSpace N] [ChartedSpace G N] {J : ModelWithCorners 𝕜 E G}
    {ψ : PartialDiffeomorph J 𝓘(𝕜, E) N E n} {P : Set N}
    (hψP : IsSliceChart ψ.toOpenPartialHomeomorph Z P)
    {ρ : PartialDiffeomorph 𝓘(𝕜, W) 𝓘(𝕜, W) W W n} (h0 : (0 : W) ∈ ρ.source) (hρ0 : ρ 0 = 0)
    (c : Z) : IsSliceChart (ψ.trans (extendAlongCompl h ρ c)).toOpenPartialHomeomorph Z P := by
  refine isSliceChart_iff.2 fun y hy ↦ ?_
  rw [PartialDiffeomorph.toOpenPartialHomeomorph_source, PartialDiffeomorph.trans_source,
    extendAlongCompl_source] at hy
  rw [hψP.mem_iff hy.1, PartialDiffeomorph.toFun'_toOpenPartialHomeomorph,
    PartialDiffeomorph.toFun'_toOpenPartialHomeomorph, SetLike.mem_coe, SetLike.mem_coe,
    ← projectionOntoL_apply_eq_zero_iff h, ← projectionOntoL_apply_eq_zero_iff h,
    PartialDiffeomorph.coe_trans, Function.comp_apply, extendAlongCompl_apply,
    projectionOntoL_coe_add_coe h]
  exact ⟨fun h1 ↦ h1 ▸ hρ0, fun h1 ↦ ρ.injOn hy.2 h0 (h1.trans hρ0.symm)⟩

end ExtendAlongComplement

end TauCeti

open TauCeti

variable {𝕜 : Type*} [RCLike 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {G : Type*} [TopologicalSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 E' G} [I.Boundaryless]
  {n : WithTop ℕ∞} [IsManifold I n M] {f : M → N} {s : Set M} {x : M}

/-- Normal-form charts at `x` of the transverse component `pr_W ∘ ψ ∘ f` of `f`, a `C^n` map into
`W` near `x`, whose chart of `M` has the identity as derivative at `x` and its source in the set
`s ∩ f⁻¹ ψ.source` where `ψ ∘ f` is defined and `C^n`, and whose normal form has the transverse
component of the derivative of `ψ ∘ f` as linear part. -/
private theorem exists_normalFormAt_projectionOntoL_comp [CompleteSpace E]
    (hf : ContMDiffOn I J n f s) (hs : IsOpen s) (hx : x ∈ s) (hn : 1 ≤ n)
    {ψ : PartialDiffeomorph J 𝓘(𝕜, E') N E' n} (hψx : f x ∈ ψ.source) {W Z : Submodule 𝕜 E'}
    (hWZ : W.IsTopCompl Z)
    (hT : (W.projectionOntoL Z hWZ ∘L mfderiv I 𝓘(𝕜, E') (ψ ∘ f) x).HasGeneralizedInverse)
    {C : Submodule 𝕜 E} {Q : Submodule 𝕜 W}
    (hC : (W.projectionOntoL Z hWZ ∘L mfderiv I 𝓘(𝕜, E') (ψ ∘ f) x).ker.IsTopCompl C)
    (hQ : Q.IsTopCompl (W.projectionOntoL Z hWZ ∘L mfderiv I 𝓘(𝕜, E') (ψ ∘ f) x).range) :
    ∃ h : NormalFormAt I 𝓘(𝕜, W) n (W.projectionOntoL Z hWZ ∘ ψ ∘ f) x,
      HasMFDerivAt I 𝓘(𝕜, E) h.domChart x (.id 𝕜 E) ∧
      h.normalForm.linear = W.projectionOntoL Z hWZ ∘L mfderiv I 𝓘(𝕜, E') (ψ ∘ f) x ∧
      h.normalForm.coimage = C ∧ h.normalForm.cokernel = Q ∧
      h.domChart.source ⊆ s ∩ f ⁻¹' ψ.source := by
  set prW := W.projectionOntoL Z hWZ
  set t := s ∩ f ⁻¹' ψ.source
  have ht : IsOpen t := hf.continuousOn.isOpen_inter_preimage hs ψ.open_source
  have hxt : x ∈ t := ⟨hx, hψx⟩
  have hψf : ContMDiffOn I 𝓘(𝕜, E') n (ψ ∘ f) t :=
    ψ.contMDiffOn.comp (hf.mono inter_subset_left) inter_subset_right
  have hderiv : mfderiv I 𝓘(𝕜, W) (prW ∘ ψ ∘ f) x = prW ∘L mfderiv I 𝓘(𝕜, E') (ψ ∘ f) x :=
    (prW.hasMFDerivAt.comp x ((hψf.contMDiffAt (ht.mem_nhds hxt)).mdifferentiableAt
      (zero_lt_one.trans_le hn).ne').hasMFDerivAt).mfderiv
  rw [← hderiv] at hT hC hQ ⊢
  obtain ⟨h, hdom, -, hlin, hcoim, hcok⟩ :=
    (prW.contMDiff.comp_contMDiffOn hψf).exists_normalFormAt ht hxt hn hT hC hQ
  -- Restrict the chart of `M` to `t`.
  refine ⟨h.restr t ht hxt, ?_, ?_, ?_, ?_, ?_⟩
  · rw [NormalFormAt.restr_domChart, PartialDiffeomorph.coe_restrOpen]
    exact hdom
  · rw [NormalFormAt.restr_normalForm, hlin]
  · rw [NormalFormAt.restr_normalForm, hcoim]
  · rw [NormalFormAt.restr_normalForm, hcok]
  · rw [NormalFormAt.restr_domChart, PartialDiffeomorph.restrOpen_source]
    exact inter_subset_right
/-- **The relative normal form** [DR, Theorem 3.15]. Let `f : M → N` be `C^n`, `1 ≤ n`, on an open
set `s ∋ x`, between manifolds over `ℝ` or `ℂ`, the model of `M` being a Banach space without
boundary. Let `ψ` be a `C^n` chart of `N` that is a slice chart of `P ∋ f x` onto a subspace `Z`
of `E'` with topological complement `W`. Suppose that the transverse component
`W.projectionOntoL Z hWZ ∘L mfderiv I 𝓘(𝕜, E') (ψ ∘ f) x` of the derivative of `ψ ∘ f` has a
generalized inverse, and let `C`, `Q` be topological complements of its kernel and of its range.
Then there are

* a `C^n` chart `κ` of `M` centred at `x`, with the identity as derivative at `x`;
* a `C^n` chart `ρ` of `N` centred at `f x` that is still a slice chart of `P` onto `Z`, with
  `f` mapping the source of `κ` into that of `ρ`;
* an abstract normal form `A` valued in `W`, with that transverse component as linear part,
  coimage `C` and cokernel `Q`, whose source contains the target of `κ`;
* a map `g` valued in `Z`, `C^n` on the target of `κ`,

such that `ρ ∘ f ∘ κ⁻¹ = A + g` on the target of `κ`. -/
theorem ContMDiffOn.exists_relativeNormalForm [CompleteSpace E] (hf : ContMDiffOn I J n f s)
    (hs : IsOpen s) (hx : x ∈ s) (hn : 1 ≤ n) {P : Set N} (hxP : f x ∈ P)
    {ψ : PartialDiffeomorph J 𝓘(𝕜, E') N E' n} (hψx : f x ∈ ψ.source) {W Z : Submodule 𝕜 E'}
    (hWZ : W.IsTopCompl Z) (hψP : IsSliceChart ψ.toOpenPartialHomeomorph Z P)
    (hT : (W.projectionOntoL Z hWZ ∘L mfderiv I 𝓘(𝕜, E') (ψ ∘ f) x).HasGeneralizedInverse)
    {C : Submodule 𝕜 E} {Q : Submodule 𝕜 W}
    (hC : (W.projectionOntoL Z hWZ ∘L mfderiv I 𝓘(𝕜, E') (ψ ∘ f) x).ker.IsTopCompl C)
    (hQ : Q.IsTopCompl (W.projectionOntoL Z hWZ ∘L mfderiv I 𝓘(𝕜, E') (ψ ∘ f) x).range) :
    ∃ (κ : PartialDiffeomorph I 𝓘(𝕜, E) M E n) (ρ : PartialDiffeomorph J 𝓘(𝕜, E') N E' n)
      (A : AbstractNormalForm 𝕜 E W n) (g : E → Z),
      x ∈ κ.source ∧ κ x = 0 ∧ HasMFDerivAt I 𝓘(𝕜, E) κ x (.id 𝕜 E) ∧ ρ (f x) = 0 ∧
      IsSliceChart ρ.toOpenPartialHomeomorph Z P ∧ MapsTo f κ.source ρ.source ∧
      A.linear = W.projectionOntoL Z hWZ ∘L mfderiv I 𝓘(𝕜, E') (ψ ∘ f) x ∧ A.coimage = C ∧
      A.cokernel = Q ∧ κ.target ⊆ A.source ∧ ContDiffOn 𝕜 n g κ.target ∧
      EqOn (ρ ∘ f ∘ κ.symm) (fun y ↦ (A y : E') + g y) κ.target := by
  obtain ⟨h, hdom, hlin, hcoim, hcok, hsrc⟩ :=
    exists_normalFormAt_projectionOntoL_comp hf hs hx hn hψx hWZ hT hC hQ
  set prZ := Z.projectionOntoL W hWZ.symm
  have hfbar (y : M) :
      (W.projectionOntoL Z hWZ ∘ ψ ∘ f) y = W.projectionOntoL Z hWZ (ψ (f y)) := by
    rw [Function.comp_apply, Function.comp_apply]
  have hfbarx : (W.projectionOntoL Z hWZ ∘ ψ ∘ f) x = 0 := by
    rw [hfbar, projectionOntoL_apply_eq_zero_iff]
    exact (hψP.mem_iff hψx).1 hxP
  -- The chart of `N` is `ψ` followed by the extension of the chart of `W` to `E' = W ⊕ Z`,
  -- translated in `Z` so that it is centred at `f x`.
  let c : Z := prZ (ψ (f x))
  let σ := extendAlongCompl hWZ h.codChart c
  have hρ (y : N) :
      ψ.trans σ y = (h.codChart (W.projectionOntoL Z hWZ (ψ y)) : E') + (prZ (ψ y) - c : Z) := by
    rw [PartialDiffeomorph.coe_trans, Function.comp_apply, extendAlongCompl_apply]
  refine ⟨h.domChart, ψ.trans σ, h.normalForm, fun v ↦ prZ (ψ (f (h.domChart.symm v))) - c,
    h.mem_domChart_source, h.domChart_self, hdom, ?_,
    isSliceChart_trans_extendAlongCompl hWZ hψP (hfbarx ▸ h.mem_codChart_source)
      (hfbarx ▸ h.codChart_self) c, fun y hy ↦ ?_, hlin, hcoim, hcok, h.target_subset_source,
    ?_, fun v hv ↦ ?_⟩
  · rw [hρ, ← hfbar, h.codChart_self, sub_self, ZeroMemClass.coe_zero, ZeroMemClass.coe_zero,
      add_zero]
  · have hfy := h.mapsTo hy
    rw [hfbar] at hfy
    rw [PartialDiffeomorph.trans_source, extendAlongCompl_source]
    exact ⟨(hsrc hy).2, hfy⟩
  · have hψfκ : ContMDiffOn 𝓘(𝕜, E) 𝓘(𝕜, E') n ((ψ ∘ f) ∘ h.domChart.symm) h.domChart.target :=
      (ψ.contMDiffOn.comp (hf.mono inter_subset_left) inter_subset_right).comp
        h.domChart.symm.contMDiffOn fun v hv ↦ hsrc (h.domChart.symm.map_source hv)
    exact (prZ.contDiff.comp_contDiffOn (contMDiffOn_iff_contDiffOn.1 hψfκ)).sub contDiffOn_const
  · beta_reduce
    rw [Function.comp_apply, Function.comp_apply, hρ, ← h.eqOn hv]
    simp only [Function.comp_apply]
