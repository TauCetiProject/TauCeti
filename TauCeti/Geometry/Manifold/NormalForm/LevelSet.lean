/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import TauCeti.Geometry.Manifold.LocallyFlat.Basic
public import TauCeti.Geometry.Manifold.NormalForm.Basic
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index
import TauCeti.Analysis.Calculus.NormalForm.Index
import TauCeti.Analysis.Normed.Operator.GeneralizedInverse.Operators
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
import TauCeti.Geometry.Manifold.NormalForm.Theorem

/-!
# Level sets in normal-form charts

Let `f : M → N` be a map between manifolds with normal-form charts at `x`
(`TauCeti.NormalFormAt`), in which it reads `v ↦ T v + s v` with linear part `T` and singular part
`s`. Near `x`, the level set `f⁻¹ {f x}` is then the zero set of the normal form: the chart of `M`
carries it onto the set of those `v` in the kernel of `T` with `s v = 0`. On the kernel, `s` is the
Kuranishi map of the normal form (`TauCeti.AbstractNormalForm.coe_kuranishiMap_apply`), with values
in the chosen complement of the range of `T`, so this is the Kuranishi description of the level set.

When the range of `T` is everything there is no singular part, and the chart flattens the level set
onto the kernel of `T`. With the normal form theorem this gives the local regular value theorem: if
the derivative of a `C^n` map, `1 ≤ n`, on a manifold modelled without boundary on a real or
complex Banach space has a continuous linear right inverse at `x`, then a `C^n` chart centred at
`x` flattens the level set through `x` onto the kernel of the derivative. The analytic case `n = ω`
is included. For zero sets of maps between Banach spaces, see also
`HasStrictFDerivAt.exists_isSliceChart_preimage_zero`.

When the derivative is Fredholm instead, the normal form theorem gives normal-form charts whose
linear part is the derivative, so that its kernel and the chosen complement of its range are
finite-dimensional, with dimensions differing by the index of the derivative. The Kuranishi map is
then a `C^n` map between finite-dimensional spaces whose zero set models the level set through `x`:
this is the finite-dimensional reduction of Kuranishi.

## Main results

* `TauCeti.NormalFormAt.apply_eq_apply_self_iff`: on the source of the chart of `M`, `f y = f x`
  exactly when the normal form vanishes at the coordinates of `y`.
* `TauCeti.NormalFormAt.isSliceChart_preimage`: the chart of `M` is a slice chart of `f⁻¹ {f x}`
  onto the zero set of the Kuranishi map.
* `TauCeti.NormalFormAt.isSliceChart_preimage_of_cokernel_eq_bot`: when the cokernel is trivial, it
  is a slice chart of `f⁻¹ {f x}` onto the kernel of the linear part.
* `ContMDiffOn.exists_isSliceChart_preimage`: the local regular value theorem.
* `ContMDiffOn.exists_normalFormAt_of_isFredholm`: at a point where the derivative is Fredholm,
  normal-form charts with finite-dimensional kernel and cokernel, of dimensions differing by the
  index of the derivative.

## References

* T. Diez and G. Rudolph, *Normal form of equivariant maps in infinite dimensions*, Ann. Global
  Anal. Geom. (2021), doi:10.1007/s10455-021-09777-2, (3.2) and the discussion of the
  Lyapunov–Schmidt reduction after Theorem 3.5.
* M. Kuranishi, *New proof for the existence of locally complete families of complex structures*,
  Proc. Conf. Complex Analysis (Minneapolis, 1964), Springer (1965), 142–154.
-/

public section

open Set
open scoped Manifold

namespace TauCeti.NormalFormAt

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {G : Type*} [TopologicalSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 E' G} {n : WithTop ℕ∞}
  {f : M → N} {x : M}

/-- On the source of the chart of `M` of normal-form charts at `x`, the points of the level set of
`f` through `x` are those at whose coordinates the normal form vanishes. -/
theorem apply_eq_apply_self_iff (h : NormalFormAt I J n f x) {y : M}
    (hy : y ∈ h.domChart.source) : f y = f x ↔ h.normalForm (h.domChart y) = 0 := by
  have hy' := h.eqOn_normalForm_comp hy
  rw [Function.comp_apply, Function.comp_apply] at hy'
  rw [← hy', ← h.codChart_self]
  exact (h.codChart.injOn.eq_iff (h.mapsTo hy) h.mem_codChart_source).symm

/-- **The Kuranishi description of a level set.** The chart of `M` of normal-form charts of `f` at
`x` is a slice chart of the level set `f⁻¹ {f x}` onto the zero set of the Kuranishi map: the points
of the kernel of the linear part at which the singular part vanishes [DR, (3.2)]. -/
theorem isSliceChart_preimage (h : NormalFormAt I J n f x) :
    IsSliceChart h.domChart.toOpenPartialHomeomorph
      {v | v ∈ h.normalForm.linear.ker ∧ h.normalForm.singular v = 0} (f ⁻¹' {f x}) :=
  isSliceChart_iff.2 fun y hy ↦ by
    rw [h.domChart.toOpenPartialHomeomorph_source] at hy
    rw [h.domChart.toFun'_toOpenPartialHomeomorph, mem_preimage, mem_singleton_iff,
      h.apply_eq_apply_self_iff hy, h.normalForm.apply_eq_zero_iff, mem_ofPred_eq]

/-- When the cokernel of normal-form charts of `f` at `x` is trivial, the chart of `M` is a slice
chart of the level set `f⁻¹ {f x}` onto the kernel of the linear part. -/
theorem isSliceChart_preimage_of_cokernel_eq_bot (h : NormalFormAt I J n f x)
    (hcoker : h.normalForm.cokernel = ⊥) :
    IsSliceChart h.domChart.toOpenPartialHomeomorph (h.normalForm.linear.ker : Set E)
      (f ⁻¹' {f x}) := by
  simpa only [h.normalForm.singular_eq_zero_of_cokernel_eq_bot hcoker, Pi.zero_apply, and_true,
    SetLike.setOfPred_mem_eq] using h.isSliceChart_preimage

end TauCeti.NormalFormAt

open TauCeti

variable {𝕜 : Type*} [RCLike 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {G : Type*} [TopologicalSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 E' G}
  {n : WithTop ℕ∞} {f : M → N} {s : Set M} {x : M}

/-- **The local regular value theorem on Banach manifolds.** Let `f : M → N` be `C^n`, `1 ≤ n`, on
an open set `s ∋ x`, between manifolds over `ℝ` or `ℂ`, the model of `M` being boundaryless and a
Banach space. If `mfderiv I J f x` has a continuous linear right inverse, then there is a `C^n`
chart of `M` centred at `x`, with source inside `s` and the identity as derivative at `x`, which is
a slice chart of the level set `f⁻¹ {f x}` onto the kernel of `mfderiv I J f x`. -/
theorem ContMDiffOn.exists_isSliceChart_preimage [CompleteSpace E] [I.Boundaryless]
    [IsManifold I n M] [IsManifold J n N] (hf : ContMDiffOn I J n f s) (hs : IsOpen s)
    (hx : x ∈ s) (hn : 1 ≤ n) (hT : (mfderiv I J f x).HasRightInverse) :
    ∃ φ : PartialDiffeomorph I 𝓘(𝕜, E) M E n, x ∈ φ.source ∧ φ.source ⊆ s ∧ φ x = 0 ∧
      HasMFDerivAt I 𝓘(𝕜, E) φ x (.id 𝕜 E) ∧
      IsSliceChart φ.toOpenPartialHomeomorph ((mfderiv I J f x).ker : Set (TangentSpace I x))
        (f ⁻¹' {f x}) := by
  have hn0 : n ≠ 0 := (zero_lt_one.trans_le hn).ne'
  -- Read `f` in the extended chart of `N` at `f x`, whose derivative there is the identity, so
  -- that the target has no boundary. On `t`, this does not change the level set through `x`.
  let t := s ∩ f ⁻¹' (chartAt G (f x)).source
  have ht : IsOpen t := hf.continuousOn.isOpen_inter_preimage hs (chartAt G (f x)).open_source
  have hxt : x ∈ t := ⟨hx, mem_chart_source G (f x)⟩
  have hg : ContMDiffOn I 𝓘(𝕜, E') n (extChartAt J (f x) ∘ f) t :=
    contMDiffOn_extChartAt.comp (hf.mono inter_subset_left) fun _ hy ↦ hy.2
  have hderiv : mfderiv I 𝓘(𝕜, E') (extChartAt J (f x) ∘ f) x = mfderiv I J f x :=
    ((hasMFDerivAt_extChartAt_self (f x)).comp x ((hf.contMDiffAt
      (hs.mem_nhds hx)).mdifferentiableAt hn0).hasMFDerivAt).mfderiv.trans
        (ContinuousLinearMap.id_comp _)
  rw [← hderiv] at hT ⊢
  obtain ⟨C, hC⟩ := hT.hasGeneralizedInverse.closedComplemented_ker.exists_isTopCompl
  have hrange : (mfderiv I 𝓘(𝕜, E') (extChartAt J (f x) ∘ f) x).range = ⊤ :=
    LinearMap.range_eq_top.2 hT.surjective
  obtain ⟨h, hd, -, hlin, -, hcoker⟩ := hg.exists_normalFormAt ht hxt hn hT.hasGeneralizedInverse
    hC (Q := ⊥) (hrange ▸ Submodule.isTopCompl_bot_top)
  have hslice := (h.restr t ht hxt).isSliceChart_preimage_of_cokernel_eq_bot
    (by rw [NormalFormAt.restr_normalForm, hcoker])
  rw [NormalFormAt.restr_normalForm, hlin] at hslice
  have hsource : (h.restr t ht hxt).domChart.source ⊆ t := by
    rw [NormalFormAt.restr_domChart, PartialDiffeomorph.restrOpen_source]
    exact inter_subset_right
  refine ⟨(h.restr t ht hxt).domChart, (h.restr t ht hxt).mem_domChart_source,
    hsource.trans inter_subset_left, (h.restr t ht hxt).domChart_self, ?_,
    isSliceChart_iff.2 fun y hy ↦ Iff.trans ?_ (hslice.mem_iff hy)⟩
  · rwa [NormalFormAt.restr_domChart, PartialDiffeomorph.coe_restrOpen]
  · rw [PartialDiffeomorph.toOpenPartialHomeomorph_source] at hy
    rw [mem_preimage, mem_preimage, mem_singleton_iff, mem_singleton_iff, Function.comp_apply]
    exact ((extChartAt J (f x)).injOn.eq_iff (by simpa using (hsource hy).2)
      (mem_extChartAt_source (f x))).symm

/-- **The finite-dimensional reduction** [DR, Remark 3.4]. Let `f : M → N` be `C^n`, `1 ≤ n`, on
an open set `s ∋ x`, between manifolds over `ℝ` or `ℂ` with boundaryless models, the model of `M`
being a Banach space. If `mfderiv I J f x` is Fredholm, then `f` has normal-form charts at `x`
whose charts have the identity as derivative at `x` and at `f x`, whose linear part is
`mfderiv I J f x`, and whose kernel and cokernel are finite-dimensional, the dimension of the
kernel minus that of the cokernel being the index of `mfderiv I J f x`.

The chart of `M` flattens the level set `f⁻¹ {f x}` onto the zero set of the Kuranishi map
(`TauCeti.NormalFormAt.isSliceChart_preimage`), which is here a `C^n` map between
finite-dimensional spaces. -/
theorem ContMDiffOn.exists_normalFormAt_of_isFredholm [CompleteSpace E] [I.Boundaryless]
    [J.Boundaryless] [IsManifold I n M] [IsManifold J n N] (hf : ContMDiffOn I J n f s)
    (hs : IsOpen s) (hx : x ∈ s) (hn : 1 ≤ n) (hT : (mfderiv I J f x).IsFredholm) :
    ∃ h : NormalFormAt I J n f x,
      HasMFDerivAt I 𝓘(𝕜, E) h.domChart x (.id 𝕜 E) ∧
      HasMFDerivAt J 𝓘(𝕜, E') h.codChart (f x) (.id 𝕜 E') ∧
      h.normalForm.linear = mfderiv I J f x ∧
      FiniteDimensional 𝕜 h.normalForm.linear.ker ∧ FiniteDimensional 𝕜 h.normalForm.cokernel ∧
      (Module.finrank 𝕜 h.normalForm.linear.ker : ℤ) - Module.finrank 𝕜 h.normalForm.cokernel =
        (mfderiv I J f x).index := by
  have hT' := hT.hasGeneralizedInverse
  obtain ⟨C, hC⟩ := hT'.closedComplemented_ker.exists_isTopCompl
  obtain ⟨Q, hQ⟩ := hT'.closedComplemented_range.exists_isTopCompl
  obtain ⟨h, hdom, hcod, hlin, -⟩ := hf.exists_normalFormAt hs hx hn hT' hC hQ.symm
  have hker : FiniteDimensional 𝕜 h.normalForm.linear.ker := hlin ▸ hT.finite_ker
  refine ⟨h, hdom, hcod, hlin, hker,
    h.normalForm.finiteDimensional_cokernel (hlin ▸ hT.finite_coker), ?_⟩
  rw [← h.normalForm.index_linear_eq_finrank_sub, hlin]
  -- The two indices differ only in the identification of the tangent spaces with `E` and `E'`.
  rfl
