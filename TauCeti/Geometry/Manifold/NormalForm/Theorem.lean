/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import TauCeti.Geometry.Manifold.NormalForm.Basic
import TauCeti.Algebra.Module.LinearMap.Index
import TauCeti.Analysis.Calculus.NormalForm.Theorem
import TauCeti.Analysis.Normed.Module.ContinuousInverse
import TauCeti.Analysis.Normed.Operator.GeneralizedInverse.Operators
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred

/-!
# The normal form theorem on Banach manifolds

Let `f : M → N` be a `C^n` map, `1 ≤ n`, on an open set `s ∋ x` between manifolds over `ℝ` or
`ℂ`, modelled without boundary on a Banach space `E` and on a normed space `E'`. The normal form
theorem of Diez and Rudolph says that `f` has normal-form charts at `x`
(`TauCeti.NormalFormAt`) as soon as its derivative `mfderiv I J f x` has a generalized inverse:
in `C^n` charts centred at `x` and at `f x`, it reads `y ↦ T y + s y`, where `T` is the
derivative of `f` at `x` and the singular part `s` takes values in a chosen complement `Q` of the
range of `T`, vanishes on a chosen complement `C` of its kernel, and has derivative `0` at `0`.
The two charts have the identity as derivative at `x` and at `f x`.

Conversely, the derivative of a map with `C^n` normal-form charts has a generalized inverse
between Banach spaces (`TauCeti.NormalFormAt.hasGeneralizedInverse_mfderiv`). So a `C^n` map
between boundaryless Banach manifolds has normal-form charts at `x` exactly when its derivative at
`x` has a generalized inverse. This holds in particular when the derivative has finite rank, for
instance when the source or the target is finite-dimensional.

When the derivative is Fredholm, it has a generalized inverse, and the normal form is a
finite-dimensional reduction: the kernel of its linear part and its cokernel are
finite-dimensional, and the difference of their dimensions is the index of the derivative.

The proof reads `f` in the preferred extended charts (`TauCeti.extChartPartialDiffeomorph`), where
its derivative at the chart image of `x` is `mfderiv I J f x`, and applies the normal form theorem
on Banach spaces (`ContDiffOn.exists_normalForm`). The charts are the extended charts followed by
the charts this theorem provides.

## Main results

* `ContMDiffOn.exists_normalFormAt`: a `C^n` map, `1 ≤ n`, whose derivative at `x` has a
  generalized inverse has normal-form charts at `x`, with the identity as derivative of the charts,
  the derivative of `f` at `x` as linear part, and prescribed coimage and cokernel.
* `ContMDiffOn.hasNormalFormAt_iff`: between Banach manifolds, a `C^n` map, `1 ≤ n`, has
  normal-form charts at `x` exactly when its derivative at `x` has a generalized inverse.
* `ContMDiffOn.hasNormalFormAt_of_finiteDimensional_range`: a `C^n` map, `1 ≤ n`, whose
  derivative at `x` has finite rank has normal-form charts at `x`;
  `ContMDiffOn.hasNormalFormAt_of_finiteDimensional` is the case of a finite-dimensional source or
  target, and `ContMDiffOn.hasNormalFormAt_of_finiteDimensional_source` is the case of a
  finite-dimensional source without a completeness assumption.
* `ContMDiffOn.exists_normalFormAt_of_isFredholm`: a `C^n` map, `1 ≤ n`, whose derivative at `x`
  is Fredholm has normal-form charts at `x` with finite-dimensional kernel and cokernel, the
  difference of whose dimensions is the index of the derivative.

## References

* T. Diez and G. Rudolph, *Normal form of equivariant maps in infinite dimensions*, Ann. Global
  Anal. Geom. (2021), doi:10.1007/s10455-021-09777-2, Theorem 3.5, Lemma 2.2 (the case
  `P = {0}`), Remark 3.4 and Theorem 3.7.
-/

public section

noncomputable section

open Set
open scoped Manifold Topology

variable {𝕜 : Type*} [RCLike 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {G : Type*} [TopologicalSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 E' G} [I.Boundaryless] [J.Boundaryless]
  {n : WithTop ℕ∞} [IsManifold I n M] [IsManifold J n N] {f : M → N} {s : Set M} {x : M}

open TauCeti

/-- Normal-form charts of `f` at `x` from a normal form of `f` read in the preferred extended
charts: if `ρ ∘ g ∘ κ⁻¹ = A` for `g = writtenInExtChartAt I J x f`, then the extended charts at `x`
and at `f x`, followed by `κ` and by `ρ`, are normal-form charts of `f` with normal form `A`. -/
private theorem exists_normalFormAt_of_writtenInExtChartAt
    {κ : PartialDiffeomorph 𝓘(𝕜, E) 𝓘(𝕜, E) E E n}
    {ρ : PartialDiffeomorph 𝓘(𝕜, E') 𝓘(𝕜, E') E' E' n} {A : AbstractNormalForm 𝕜 E E' n}
    (hκx : extChartAt I x x ∈ κ.source) (hκ0 : κ (extChartAt I x x) = 0)
    (hρ0 : ρ (extChartAt J (f x) (f x)) = 0)
    (hκs : κ.source ⊆ (extChartAt I x).symm ⁻¹' (f ⁻¹' (extChartAt J (f x)).source))
    (hmaps : MapsTo (writtenInExtChartAt I J x f) κ.source ρ.source)
    (hκA : κ.target ⊆ A.source) (heq : EqOn (ρ ∘ writtenInExtChartAt I J x f ∘ κ.symm) A κ.target) :
    ∃ h : NormalFormAt I J n f x, h.domChart = (extChartPartialDiffeomorph I n x).trans κ ∧
      h.codChart = (extChartPartialDiffeomorph J n (f x)).trans ρ ∧ h.normalForm = A := by
  refine ⟨
    { domChart := (extChartPartialDiffeomorph I n x).trans κ
      codChart := (extChartPartialDiffeomorph J n (f x)).trans ρ
      mem_domChart_source := ?_
      domChart_self := ?_
      codChart_self := ?_
      mapsTo := fun y hy ↦ ?_
      normalForm := A
      target_subset_source := ?_
      eqOn := fun v hv ↦ ?_ }, rfl, rfl, rfl⟩
  · rw [PartialDiffeomorph.trans_source, mem_inter_iff, mem_preimage,
      extChartPartialDiffeomorph_source_of_boundaryless, coe_extChartPartialDiffeomorph]
    exact ⟨mem_extChartAt_source x, hκx⟩
  · rw [PartialDiffeomorph.coe_trans, Function.comp_apply, coe_extChartPartialDiffeomorph, hκ0]
  · rw [PartialDiffeomorph.coe_trans, Function.comp_apply, coe_extChartPartialDiffeomorph, hρ0]
  · rw [PartialDiffeomorph.trans_source, mem_inter_iff, mem_preimage,
      extChartPartialDiffeomorph_source_of_boundaryless, coe_extChartPartialDiffeomorph] at hy ⊢
    have hfy := hκs hy.2
    have hρy := hmaps hy.2
    rw [mem_preimage, mem_preimage, (extChartAt I x).left_inv hy.1] at hfy
    rw [writtenInExtChartAt, Function.comp_apply, Function.comp_apply,
      (extChartAt I x).left_inv hy.1] at hρy
    exact ⟨hfy, hρy⟩
  · rw [PartialDiffeomorph.trans_target]
    exact inter_subset_left.trans hκA
  · rw [PartialDiffeomorph.trans_target] at hv
    rw [← heq hv.1, Function.comp_apply, Function.comp_apply, PartialDiffeomorph.coe_trans,
      PartialDiffeomorph.coe_trans_symm, Function.comp_apply, Function.comp_apply,
      coe_extChartPartialDiffeomorph, ← PartialDiffeomorph.coe_toPartialEquiv_symm,
      extChartPartialDiffeomorph_symm_apply, writtenInExtChartAt]
    simp only [Function.comp_apply]

/-- **The normal form theorem on Banach manifolds** [DR, Theorem 3.5]. Let `f : M → N` be `C^n`,
`1 ≤ n`, on an open set `s ∋ x`, between manifolds over `ℝ` or `ℂ` with boundaryless models, the
model of `M` being a Banach space. Suppose that `mfderiv I J f x` has a generalized inverse, and
let `C`, `Q` be topological complements of its kernel and of its range. Then `f` has normal-form
charts at `x` whose charts have the identity as derivative at `x` and at `f x`, and whose normal
form has linear part `mfderiv I J f x`, coimage `C` and cokernel `Q`. -/
theorem ContMDiffOn.exists_normalFormAt [CompleteSpace E] (hf : ContMDiffOn I J n f s)
    (hs : IsOpen s) (hx : x ∈ s) (hn : 1 ≤ n) (hT : (mfderiv I J f x).HasGeneralizedInverse)
    {C : Submodule 𝕜 E} {Q : Submodule 𝕜 E'} (hC : (mfderiv I J f x).ker.IsTopCompl C)
    (hQ : Q.IsTopCompl (mfderiv I J f x).range) :
    ∃ h : NormalFormAt I J n f x,
      HasMFDerivAt I 𝓘(𝕜, E) h.domChart x (.id 𝕜 E) ∧
      HasMFDerivAt J 𝓘(𝕜, E') h.codChart (f x) (.id 𝕜 E') ∧
      h.normalForm.linear = mfderiv I J f x ∧ h.normalForm.coimage = C ∧
      h.normalForm.cokernel = Q := by
  -- Read `f` in the preferred extended charts on an open set `t` around the chart image of `x`,
  -- where its derivative is `mfderiv I J f x`, and apply the normal form theorem on Banach spaces.
  obtain ⟨t, ht, hxt, hts, hgt, hderiv⟩ :=
    hf.exists_contDiffOn_writtenInExtChartAt (hs.mem_nhds hx) BoundarylessManifold.isInteriorPoint
  rw [← hderiv] at hT hC hQ ⊢
  obtain ⟨κ, ρ, A, hκx, hκt, hκ0, hκd, -, hρ0, hρd, hAl, hAc, hAk, hmaps, hκA, heq⟩ :=
    hgt.exists_normalForm ht hxt hn hT hC hQ
  rw [writtenInExtChartAt_apply_extChartAt (mem_extChartAt_source x)] at hρ0 hρd
  obtain ⟨h, hdom, hcod, hA⟩ := exists_normalFormAt_of_writtenInExtChartAt hκx hκ0 hρ0
    ((hκt.trans hts).trans fun _ hz ↦ hz.2.2) hmaps hκA heq
  -- The extended charts have the identity as derivative at their centres, and so do `κ`, `ρ`.
  refine ⟨h, ?_, ?_, hA ▸ hAl, hA ▸ hAc, hA ▸ hAk⟩
  · rw [hdom, PartialDiffeomorph.coe_trans, coe_extChartPartialDiffeomorph,
      ← ContinuousLinearMap.id_comp (.id 𝕜 E)]
    exact hκd.hasFDerivAt.hasMFDerivAt.comp x (hasMFDerivAt_extChartAt_self x)
  · rw [hcod, PartialDiffeomorph.coe_trans, coe_extChartPartialDiffeomorph,
      ← ContinuousLinearMap.id_comp (.id 𝕜 E')]
    exact hρd.hasFDerivAt.hasMFDerivAt.comp (f x) (hasMFDerivAt_extChartAt_self (f x))

/-- A `C^n` map, `1 ≤ n`, on an open set `s ∋ x`, between manifolds over `ℝ` or `ℂ` with
boundaryless models, the model of `M` being a Banach space, has normal-form charts at `x` when its
derivative at `x` has a generalized inverse. -/
theorem ContMDiffOn.hasNormalFormAt_of_hasGeneralizedInverse_mfderiv [CompleteSpace E]
    (hf : ContMDiffOn I J n f s) (hs : IsOpen s) (hx : x ∈ s) (hn : 1 ≤ n)
    (hT : (mfderiv I J f x).HasGeneralizedInverse) : HasNormalFormAt I J n f x := by
  obtain ⟨C, hC⟩ := hT.closedComplemented_ker.exists_isTopCompl
  obtain ⟨Q, hQ⟩ := hT.closedComplemented_range.exists_isTopCompl
  obtain ⟨h, -⟩ := hf.exists_normalFormAt hs hx hn hT hC hQ.symm
  exact h.hasNormalFormAt

/-- **The normal form theorem on Banach manifolds** [DR, Theorem 3.5]. A `C^n` map, `1 ≤ n`, on an
open set `s ∋ x`, between manifolds over `ℝ` or `ℂ` modelled without boundary on Banach spaces, has
normal-form charts at `x` exactly when its derivative at `x` has a generalized inverse. -/
theorem ContMDiffOn.hasNormalFormAt_iff [CompleteSpace E] [CompleteSpace E']
    (hf : ContMDiffOn I J n f s) (hs : IsOpen s) (hx : x ∈ s) (hn : 1 ≤ n) :
    HasNormalFormAt I J n f x ↔ (mfderiv I J f x).HasGeneralizedInverse :=
  ⟨fun h ↦ h.hasGeneralizedInverse_mfderiv hn,
    hf.hasNormalFormAt_of_hasGeneralizedInverse_mfderiv hs hx hn⟩

/-- A `C^n` map, `1 ≤ n`, on an open set `s ∋ x`, between manifolds over `ℝ` or `ℂ` with
boundaryless models, the model of `M` being a Banach space, has normal-form charts at `x` when its
derivative at `x` has finite rank [DR, Lemma 2.2]. -/
theorem ContMDiffOn.hasNormalFormAt_of_finiteDimensional_range [CompleteSpace E]
    [hfin : FiniteDimensional 𝕜 (mfderiv I J f x).range] (hf : ContMDiffOn I J n f s)
    (hs : IsOpen s) (hx : x ∈ s) (hn : 1 ≤ n) : HasNormalFormAt I J n f x := by
  -- Read the derivative as a map between the model spaces, which are normed, so that the
  -- generalized inverse of operators of finite rank applies.
  let L : E →L[𝕜] E' := mfderiv I J f x
  have : FiniteDimensional 𝕜 L.range := hfin
  exact hf.hasNormalFormAt_of_hasGeneralizedInverse_mfderiv hs hx hn
    L.hasGeneralizedInverse_of_finiteDimensional_range

/-- A `C^n` map, `1 ≤ n`, on an open set `s ∋ x`, from a manifold over `ℝ` or `ℂ` modelled on a
finite-dimensional space to a manifold, both with boundaryless models, has normal-form charts
at `x`. -/
theorem ContMDiffOn.hasNormalFormAt_of_finiteDimensional_source [FiniteDimensional 𝕜 E]
    (hf : ContMDiffOn I J n f s) (hs : IsOpen s) (hx : x ∈ s) (hn : 1 ≤ n) :
    HasNormalFormAt I J n f x :=
  have := FiniteDimensional.completeSpace 𝕜 E
  hf.hasNormalFormAt_of_finiteDimensional_range hs hx hn

/-- A `C^n` map, `1 ≤ n`, on an open set `s ∋ x`, between manifolds over `ℝ` or `ℂ` with
boundaryless models, one of which is finite-dimensional and the model of `M` being a Banach space,
has normal-form charts at `x` [DR, Theorem 3.5 with Lemma 2.2, Theorem 3.7]. -/
theorem ContMDiffOn.hasNormalFormAt_of_finiteDimensional [CompleteSpace E]
    (hE : FiniteDimensional 𝕜 E ∨ FiniteDimensional 𝕜 E') (hf : ContMDiffOn I J n f s)
    (hs : IsOpen s) (hx : x ∈ s) (hn : 1 ≤ n) : HasNormalFormAt I J n f x := by
  obtain hE | hE' := hE
  · exact hf.hasNormalFormAt_of_finiteDimensional_source hs hx hn
  · exact hf.hasNormalFormAt_of_finiteDimensional_range hs hx hn

/-- **Finite-dimensional reduction of a Fredholm map** [DR, Remark 3.4]. Let `f : M → N` be `C^n`,
`1 ≤ n`, on an open set `s ∋ x`, between manifolds over `ℝ` or `ℂ` with boundaryless models, the
model of `M` being a Banach space. If `mfderiv I J f x` is Fredholm, then `f` has normal-form charts
at `x` whose charts have the identity as derivative at `x` and at `f x`, and whose normal form has
linear part `mfderiv I J f x` and a finite-dimensional cokernel. Then the kernel of the linear part
is finite-dimensional too, and the dimension of the kernel minus that of the cokernel is the index
of `mfderiv I J f x`. -/
theorem ContMDiffOn.exists_normalFormAt_of_isFredholm [CompleteSpace E]
    (hf : ContMDiffOn I J n f s) (hs : IsOpen s) (hx : x ∈ s) (hn : 1 ≤ n)
    (hT : (mfderiv I J f x).IsFredholm) :
    ∃ h : NormalFormAt I J n f x,
      HasMFDerivAt I 𝓘(𝕜, E) h.domChart x (.id 𝕜 E) ∧
      HasMFDerivAt J 𝓘(𝕜, E') h.codChart (f x) (.id 𝕜 E') ∧
      h.normalForm.linear = mfderiv I J f x ∧
      FiniteDimensional 𝕜 h.normalForm.linear.ker ∧ FiniteDimensional 𝕜 h.normalForm.cokernel ∧
      (Module.finrank 𝕜 h.normalForm.linear.ker : ℤ) - Module.finrank 𝕜 h.normalForm.cokernel =
        (mfderiv I J f x).toLinearMap.index := by
  obtain ⟨C, hC⟩ := hT.closedComplemented_ker.exists_isTopCompl
  obtain ⟨Q, hQ⟩ := hT.closedComplemented_range.exists_isTopCompl
  obtain ⟨h, hdom, hcod, hlin, -, hcoker⟩ :=
    hf.exists_normalFormAt hs hx hn hT.hasGeneralizedInverse hC hQ.symm
  refine ⟨h, hdom, hcod, hlin, hlin ▸ hT.finite_ker, ?_, ?_⟩
  · have hfg : h.normalForm.cokernel.FG := hcoker ▸ hT.finite_coker.fg_of_isCompl hQ.isCompl
    exact Module.Finite.iff_fg.2 hfg
  · rw [hcoker, hlin]
    exact (LinearMap.index_eq_finrank_sub_of_isCompl hQ.symm.isCompl).symm
