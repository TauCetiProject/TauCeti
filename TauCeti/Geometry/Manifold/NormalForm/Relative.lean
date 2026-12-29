/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.LocallyFlat.Basic
public import TauCeti.Geometry.Manifold.NormalForm.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.LocallyFlat.ExtendAlongCompl
import TauCeti.Geometry.Manifold.NormalForm.Theorem

/-!
# The relative normal form

Let `f : M → N` be a `C^n` map, `1 ≤ n`, between manifolds over `ℝ` or `ℂ`, and let `P ⊆ N` be
flattened near `f x ∈ P` by a `C^n` chart `ψ` of `N` onto a subspace `Z` of the model space `E'`,
with a topological complement `W`: `ψ` is a slice chart of `P` onto `Z`
(`TauCeti.IsSliceChart`). The *transverse component* of a continuous linear map `T` into `E'`
relative to `Z` is its component `W.projectionOntoL Z h ∘L T` in `W` along `Z`. Its kernel is the
preimage of `Z` under `T` (`ContinuousLinearMap.ker_projectionOntoL_comp`), and, when `E` and `E'`
are Banach spaces, it has a continuous right inverse exactly when `T` is transverse to `Z` with a
closed complemented preimage (`ContinuousLinearMap.hasRightInverse_projectionOntoL_comp_iff`).

The relative normal form theorem of Diez and Rudolph says that if the transverse component of the
derivative of `ψ ∘ f` at `x` has a generalized inverse, then `f` reads `y ↦ A y + g y` in suitable
`C^n` charts `κ` of `M` centred at `x` and `ρ` of `N` centred at `f x`, where `ρ` is still a slice
chart of `P` onto `Z`, `A` is an abstract normal form valued in `W` whose linear part is that
transverse component, and `g` is a `C^n` map valued in `Z`. So the normal form theorem describes
the component of `f` transverse to `P`, while the chart of `N` keeps `P` flat.

The proof applies the normal form theorem (`ContMDiffOn.exists_normalFormAt`) to the transverse
component `pr_W ∘ ψ ∘ f` of `f`, a `C^n` map into `W`. Its chart `ρ_W` of `W` is extended to the
chart `v ↦ ρ_W (pr_W v) + pr_Z v - pr_Z (ψ (f x))` of `E'` (`PartialDiffeomorph.extendAlongCompl`),
which preserves `Z` and so keeps `P` flat when composed with `ψ`.

When the transverse component of the derivative has a continuous right inverse, `f` is transverse
to `P` at `x`, the normal form has trivial cokernel and so no singular part, and the chart of `M`
flattens `f⁻¹ P` onto the kernel of the transverse component
(`TauCeti.IsSliceChart.preimage_of_eqOn_add`). This is the transverse-preimage theorem; for
`P = {f x}` it is the local regular value theorem `ContMDiffOn.exists_isSliceChart_preimage`.

## Main results

* `ContMDiffOn.exists_relativeNormalForm`: the relative normal form of a `C^n` map, `1 ≤ n`, with
  respect to a slice chart of `P ⊆ N`, when the transverse component of the derivative has a
  generalized inverse.
* `ContMDiffOn.exists_isSliceChart_preimage_of_transverse`: the transverse-preimage theorem, a
  `C^n` chart centred at `x` that flattens `f⁻¹ P` onto the kernel of the transverse component
  when that component has a continuous right inverse.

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

* a `C^n` chart `κ` of `M` centred at `x`, with source inside `s` and the identity as derivative
  at `x`;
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
      x ∈ κ.source ∧ κ.source ⊆ s ∧ κ x = 0 ∧ HasMFDerivAt I 𝓘(𝕜, E) κ x (.id 𝕜 E) ∧
      ρ (f x) = 0 ∧ IsSliceChart ρ.toOpenPartialHomeomorph Z P ∧ MapsTo f κ.source ρ.source ∧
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
  let σ := h.codChart.extendAlongCompl hWZ c
  have hρ (y : N) :
      ψ.trans σ y = (h.codChart (W.projectionOntoL Z hWZ (ψ y)) : E') + (prZ (ψ y) - c : Z) := by
    rw [PartialDiffeomorph.coe_trans, Function.comp_apply,
      PartialDiffeomorph.extendAlongCompl_apply]
  refine ⟨h.domChart, ψ.trans σ, h.normalForm, fun v ↦ prZ (ψ (f (h.domChart.symm v))) - c,
    h.mem_domChart_source, fun y hy ↦ (hsrc hy).1, h.domChart_self, hdom, ?_,
    hψP.trans_extendAlongCompl hWZ (hfbarx ▸ h.mem_codChart_source) (hfbarx ▸ h.codChart_self) c,
    fun y hy ↦ ?_, hlin, hcoim, hcok, h.target_subset_source,
    ?_, fun v hv ↦ ?_⟩
  · rw [hρ, ← hfbar, h.codChart_self, sub_self, ZeroMemClass.coe_zero, ZeroMemClass.coe_zero,
      add_zero]
  · have hfy := h.mapsTo hy
    rw [hfbar] at hfy
    rw [PartialDiffeomorph.trans_source, PartialDiffeomorph.extendAlongCompl_source]
    exact ⟨(hsrc hy).2, hfy⟩
  · have hψfκ : ContMDiffOn 𝓘(𝕜, E) 𝓘(𝕜, E') n ((ψ ∘ f) ∘ h.domChart.symm) h.domChart.target :=
      (ψ.contMDiffOn.comp (hf.mono inter_subset_left) inter_subset_right).comp
        h.domChart.symm.contMDiffOn fun v hv ↦ hsrc (h.domChart.symm.map_source hv)
    exact (prZ.contDiff.comp_contDiffOn (contMDiffOn_iff_contDiffOn.1 hψfκ)).sub contDiffOn_const
  · beta_reduce
    rw [Function.comp_apply, Function.comp_apply, hρ, ← h.eqOn hv]
    simp only [Function.comp_apply]

/-- **The transverse-preimage theorem** [DR, Theorem 3.15]. Let `f : M → N` be `C^n`, `1 ≤ n`, on
an open set `s ∋ x`, between manifolds over `ℝ` or `ℂ`, the model of `M` being a Banach space
without boundary. Let `ψ` be a `C^n` chart of `N` that is a slice chart of `P ∋ f x` onto a
subspace `Z` of `E'` with topological complement `W`. If the transverse component
`W.projectionOntoL Z hWZ ∘L mfderiv I 𝓘(𝕜, E') (ψ ∘ f) x` of the derivative of `ψ ∘ f` has a
continuous linear right inverse, then there is a `C^n` chart of `M` centred at `x`, with source
inside `s` and the identity as derivative at `x`, which is a slice chart of `f⁻¹ P` onto the kernel
of that transverse component. This kernel is the preimage of `Z` under the derivative
(`ContinuousLinearMap.ker_projectionOntoL_comp`). -/
theorem ContMDiffOn.exists_isSliceChart_preimage_of_transverse [CompleteSpace E]
    (hf : ContMDiffOn I J n f s) (hs : IsOpen s) (hx : x ∈ s) (hn : 1 ≤ n) {P : Set N}
    (hxP : f x ∈ P) {ψ : PartialDiffeomorph J 𝓘(𝕜, E') N E' n} (hψx : f x ∈ ψ.source)
    {W Z : Submodule 𝕜 E'} (hWZ : W.IsTopCompl Z)
    (hψP : IsSliceChart ψ.toOpenPartialHomeomorph Z P)
    (hT : (W.projectionOntoL Z hWZ ∘L mfderiv I 𝓘(𝕜, E') (ψ ∘ f) x).HasRightInverse) :
    ∃ φ : PartialDiffeomorph I 𝓘(𝕜, E) M E n, x ∈ φ.source ∧ φ.source ⊆ s ∧ φ x = 0 ∧
      HasMFDerivAt I 𝓘(𝕜, E) φ x (.id 𝕜 E) ∧
      IsSliceChart φ.toOpenPartialHomeomorph
        ((W.projectionOntoL Z hWZ ∘L mfderiv I 𝓘(𝕜, E') (ψ ∘ f) x).ker : Set (TangentSpace I x))
        (f ⁻¹' P) := by
  obtain ⟨C, hC⟩ := hT.hasGeneralizedInverse.closedComplemented_ker.exists_isTopCompl
  have hrange : (W.projectionOntoL Z hWZ ∘L mfderiv I 𝓘(𝕜, E') (ψ ∘ f) x).range = ⊤ :=
    LinearMap.range_eq_top.2 hT.surjective
  obtain ⟨κ, ρ, A, g, hκx, hκs, hκ0, hκd, -, hρP, hmaps, hA, -, hAQ, -, -, heq⟩ :=
    hf.exists_relativeNormalForm hs hx hn hxP hψx hWZ hψP hT.hasGeneralizedInverse hC (Q := ⊥)
      (hrange ▸ isTopCompl_bot_top)
  -- Since `ρ` flattens `P` onto `Z`, `κ` flattens `f⁻¹ P` onto the zeros of `A`, which are the
  -- zeros of its linear part since the cokernel is trivial.
  have hslice := hρP.preimage_of_eqOn_add (a := A) hWZ.isCompl.disjoint
    (by rwa [κ.toOpenPartialHomeomorph_source, ρ.toOpenPartialHomeomorph_source])
    (by rwa [κ.toOpenPartialHomeomorph_target, ρ.toFun'_toOpenPartialHomeomorph,
      κ.coe_toOpenPartialHomeomorph_symm])
  have hzero : {v | A v = 0} = (A.linear.ker : Set E) := by
    ext v
    rw [mem_ofPred_eq, A.apply_eq_zero_iff, A.singular_eq_zero_of_cokernel_eq_bot hAQ,
      Pi.zero_apply, eq_self_iff_true, and_true, SetLike.mem_coe]
  rw [hzero, hA] at hslice
  exact ⟨κ, hκx, hκs, hκ0, hκd, hslice⟩
