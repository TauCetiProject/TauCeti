/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft

/-!
# Derivatives of maps into a closed subspace

For maps between topological vector spaces over a nontrivially normed field, if the increments
`f y - f x` lie in a closed subspace `S` for `y` near `x`, that is, if `f` takes its values in the
affine subspace `f x + S` near `x`, then its derivative at `x` takes values in `S`. This is what
shows that the Lie bracket of two vector fields tangent to a fixed subspace is again tangent to it.

The general form `HasFDerivWithinAt.apply_mem_of_eventually_sub_mem` only asks for the increments
to lie in `S` for `y` near `x` within a set `s`, and concludes that the derivative within `s` maps
the tangent cone of `s` at `x` into `S`. A variant asks only for the increments along a direction
`v` in which the set contains a segment through `x`.

Dually, a map vanishing on a subspace near one of its points has derivative vanishing on that
subspace.

In the normed setting, `hasFDerivAt_submodule_iff` and `hasDerivAt_submodule_iff` characterize the
Fréchet and scalar derivatives of a map into any submodule (possibly over a scalar extension) via
its coercion to the ambient space. `IsClosed.differentiableAt_submodule_iff` shows that a map into
a closed submodule is differentiable at a point if and only if its composition with the subtype
inclusion is differentiable there, and `IsClosed.fderiv_coe_apply` commutes `fderiv` with the
subtype coercion.

Between complete inner product spaces, if `f` maps a neighbourhood of `x` into a subspace `V`,
then the adjoint of its derivative at `x` vanishes on `Vᗮ`
(`TauCeti.adjoint_fderiv_apply_eq_zero_of_eventually_mem`).
-/

public section

open Filter Topology

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [ContinuousAdd E] [ContinuousSMul 𝕜 E]
  {F : Type*} [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
  [ContinuousAdd F] [ContinuousSMul 𝕜 F]
  {f : E → F} {f' : E →L[𝕜] F} {x : E} {S : Submodule 𝕜 F}

/-- If `f` has derivative `f'` within `s` at `x` and its increments `f y - f x` lie in the closed
subspace `S` for `y` near `x` within `s`, then `f'` maps the tangent cone of `s` at `x` into `S`. -/
theorem _root_.HasFDerivWithinAt.apply_mem_of_eventually_sub_mem {s : Set E} {v : E}
    (hf : HasFDerivWithinAt f f' s x) (hS : IsClosed (S : Set F))
    (hfS : ∀ᶠ y in 𝓝[s] x, f y - f x ∈ S) (hv : v ∈ tangentConeAt 𝕜 s x) : f' v ∈ S := by
  obtain ⟨_, l, _, c, d, hd₀, hds, hcd⟩ := exists_fun_of_mem_tangentConeAt hv
  have hd : Tendsto (fun n ↦ x + d n) l (𝓝[s] x) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa using tendsto_const_nhds.add hd₀, hds⟩
  refine hS.mem_of_tendsto (hf.lim hd₀ hds hcd) ?_
  filter_upwards [hd.eventually hfS] with n hn
  exact S.smul_mem (c n) hn

/-- If `f` has derivative `f'` at `x` and its increments `f y - f x` lie in the closed subspace `S`
for `y` near `x`, then `f'` takes values in `S`. -/
theorem _root_.HasFDerivAt.apply_mem_of_eventually_sub_mem (hf : HasFDerivAt f f' x)
    (hS : IsClosed (S : Set F)) (hfS : ∀ᶠ y in 𝓝 x, f y - f x ∈ S) (v : E) : f' v ∈ S :=
  (hf.hasFDerivWithinAt (s := Set.univ)).apply_mem_of_eventually_sub_mem hS
    (nhdsWithin_le_nhds hfS) (by simp)

/-- If the increments `f y - f x` lie in the closed subspace `S` for `y` near `x`, then the
derivative of `f` at `x` takes values in `S`. -/
theorem fderiv_apply_mem_of_eventually_sub_mem (hS : IsClosed (S : Set F))
    (hfS : ∀ᶠ y in 𝓝 x, f y - f x ∈ S) (v : E) : fderiv 𝕜 f x v ∈ S := by
  by_cases hf : DifferentiableAt 𝕜 f x
  · exact hf.hasFDerivAt.apply_mem_of_eventually_sub_mem hS hfS v
  · simp [fderiv_zero_of_not_differentiableAt hf, S.zero_mem]

/-- If `f` has derivative `f'` at `x` within `s`, the segment `x + t • v` lies in `s` for small
`t`, and the increments `f (x + t • v) - f x` lie in the closed subspace `S` for small `t`, then
`f' v ∈ S`. -/
theorem _root_.HasFDerivWithinAt.apply_mem_of_eventually_add_smul_sub_mem {s : Set E} {v : E}
    (hf : HasFDerivWithinAt f f' s x) (hS : IsClosed (S : Set F))
    (hs : ∀ᶠ t : 𝕜 in 𝓝 0, x + t • v ∈ s) (hfS : ∀ᶠ t : 𝕜 in 𝓝 0, f (x + t • v) - f x ∈ S) :
    f' v ∈ S := by
  have hd : Tendsto (fun t : 𝕜 ↦ t • v) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (tendsto_id.smul_const v).mono_left (nhdsWithin_le_nhds (a := (0 : 𝕜)))
  have hcd : Tendsto (fun t : 𝕜 ↦ t⁻¹ • t • v) (𝓝[≠] 0) (𝓝 v) :=
    tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun t ht ↦ by
      simp [smul_smul, inv_mul_cancel₀ (show t ≠ 0 from ht)])
  refine hS.mem_of_tendsto (hf.lim hd (hs.filter_mono nhdsWithin_le_nhds) hcd) ?_
  exact (hfS.filter_mono nhdsWithin_le_nhds).mono fun t ht ↦ S.smul_mem _ ht

/-- If `f` vanishes on the subspace `S` near a point `x ∈ S` and has derivative `f'` at `x`, then
`f'` vanishes on `S`. -/
theorem _root_.HasFDerivAt.apply_eq_zero_of_eventually_eq_zero [T2Space F] {S : Submodule 𝕜 E}
    (hf : HasFDerivAt f f' x) (hx : x ∈ S) (hfS : ∀ᶠ y in 𝓝[(S : Set E)] x, f y = 0) {v : E}
    (hv : v ∈ S) : f' v = 0 := by
  have h0 : HasFDerivWithinAt f (0 : E →L[𝕜] F) S x :=
    (hasFDerivWithinAt_const (0 : F) x _).congr_of_eventuallyEq hfS (hfS.self_of_nhdsWithin hx)
  have hv' : v ∈ tangentConeAt 𝕜 (S : Set E) x :=
    mem_tangentConeAt_of_add_smul_mem (l := 𝓝[≠] (0 : 𝕜)) (c := id) tendsto_id
      (Eventually.of_forall fun c ↦ S.add_mem hx (S.smul_mem c hv))
  simpa using hf.hasFDerivWithinAt.unique_on h0 hv'

section Normed

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {S : Submodule 𝕜 F} {f : E → S} {a : E}

/-- A map `g : E → S` into a submodule `S` (possibly over a scalar extension `𝕜'` of `𝕜`) has
Fréchet derivative `g' : E →L[𝕜] S` at `a` if and only if its coercion into the ambient space has
Fréchet derivative `(S.subtypeL.restrictScalars 𝕜).comp g'` at `a`. -/
theorem _root_.hasFDerivAt_submodule_iff {𝕜' : Type*} [NontriviallyNormedField 𝕜']
    [NormedAlgebra 𝕜 𝕜'] [NormedSpace 𝕜' F] [IsScalarTower 𝕜 𝕜' F] {S : Submodule 𝕜' F}
    {g : E → S} {g' : E →L[𝕜] S} :
    HasFDerivAt g g' a ↔
      HasFDerivAt (fun x ↦ (g x : F)) ((S.subtypeL.restrictScalars 𝕜).comp g') a := by
  let incl : S →L[𝕜] F := S.subtypeL.restrictScalars 𝕜
  refine ⟨fun hg ↦ incl.hasFDerivAt.comp a hg, fun hcomp ↦ ?_⟩
  exact HasFDerivAt.of_comp_of_isEmbedding (f := incl) (f' := incl) (g := g) (g' := g')
    (Topology.IsEmbedding.subtypeVal.continuousAt_iff.2 hcomp.continuousAt)
    incl.hasFDerivAt Topology.IsEmbedding.subtypeVal hcomp Filter.EventuallyEq.rfl

/-- A curve `g : 𝕜 → S` into a submodule `S` (possibly over a scalar extension `𝕜'` of `𝕜`) has
derivative `d : S` at `t₀` if and only if its coercion into the ambient space has derivative
`(d : F)` at `t₀`. -/
theorem _root_.hasDerivAt_submodule_iff {𝕜' : Type*} [NontriviallyNormedField 𝕜']
    [NormedAlgebra 𝕜 𝕜'] [NormedSpace 𝕜' F] [IsScalarTower 𝕜 𝕜' F] {S : Submodule 𝕜' F}
    {g : 𝕜 → S} {d : S} {t₀ : 𝕜} :
    HasDerivAt g d t₀ ↔ HasDerivAt (fun t ↦ (g t : F)) (d : F) t₀ := by
  rw [hasDerivAt_iff_hasFDerivAt, hasDerivAt_iff_hasFDerivAt, hasFDerivAt_submodule_iff]
  have hcomp : (S.subtypeL.restrictScalars 𝕜).comp (ContinuousLinearMap.toSpanSingleton 𝕜 d) =
      ContinuousLinearMap.toSpanSingleton 𝕜 (d : F) := by
    ext; simp
  rw [hcomp]

/-- A map into a closed submodule `S` is differentiable at `a` if and only if its composition with
the subtype inclusion is differentiable at `a`. -/
theorem _root_.IsClosed.differentiableAt_submodule_iff (hS : IsClosed (S : Set F)) :
    DifferentiableAt 𝕜 f a ↔ DifferentiableAt 𝕜 (fun x ↦ (f x : F)) a := by
  refine ⟨fun hf ↦ S.subtypeL.differentiableAt.comp a hf, fun hg ↦ ?_⟩
  have hfg := hg.hasFDerivAt
  have hmem : ∀ v, fderiv 𝕜 (fun x ↦ (f x : F)) a v ∈ S :=
    hfg.apply_mem_of_eventually_sub_mem hS
      (Eventually.of_forall fun y ↦ S.sub_mem (f y).property (f a).property)
  let L : E →L[𝕜] S := (fderiv 𝕜 (fun x ↦ (f x : F)) a).codRestrict S hmem
  exact (HasFDerivAt.of_comp_of_isEmbedding (f := S.subtypeL) (f' := S.subtypeL) (g := f) (g' := L)
    (Topology.IsEmbedding.subtypeVal.continuousAt_iff.2 hg.continuousAt)
    S.subtypeL.hasFDerivAt Topology.IsEmbedding.subtypeVal hfg EventuallyEq.rfl).differentiableAt

/-- For a closed submodule `S` (possibly over a scalar extension `𝕜'` of `𝕜`), taking the Fréchet
derivative of a map into `S` commutes with coercing to the ambient space `F`. -/
theorem _root_.IsClosed.fderiv_coe_apply {𝕜' : Type*} [NontriviallyNormedField 𝕜']
    [NormedAlgebra 𝕜 𝕜'] [NormedSpace 𝕜' F] [IsScalarTower 𝕜 𝕜' F] {S : Submodule 𝕜' F}
    (hS : IsClosed (S : Set F)) (f : E → S) (a v : E) :
    fderiv 𝕜 (fun x ↦ (f x : F)) a v = (fderiv 𝕜 f a v : F) := by
  by_cases hf : DifferentiableAt 𝕜 f a
  · exact congrArg (· v) ((S.subtypeL.restrictScalars 𝕜).hasFDerivAt.comp a hf.hasFDerivAt).fderiv
  · have hcoe : ¬DifferentiableAt 𝕜 (fun x ↦ (f x : F)) a := fun h ↦
      hf ((hS.differentiableAt_submodule_iff (S := S.restrictScalars 𝕜) (f := f) (a := a)).2 h)
    simp [fderiv_zero_of_not_differentiableAt hf, fderiv_zero_of_not_differentiableAt hcoe]

end Normed

end TauCeti

namespace TauCeti

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- If `f` maps a neighbourhood of `x` into a subspace `V`, then the adjoint of its derivative at
`x` vanishes on `Vᗮ`. -/
theorem adjoint_fderiv_apply_eq_zero_of_eventually_mem {V : Submodule 𝕜 F} {f : E → F} {x : E}
    (hf : ∀ᶠ y in 𝓝 x, f y ∈ V) {η : F} (hη : η ∈ Vᗮ) : (fderiv 𝕜 f x).adjoint η = 0 := by
  -- `Df(x)` takes values in the closure of `V`, which `η` is orthogonal to.
  refine ext_inner_right 𝕜 fun u ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, inner_zero_left]
  refine Submodule.inner_left_of_mem_orthogonal
    (fderiv_apply_mem_of_eventually_sub_mem V.isClosed_topologicalClosure
      (hf.mono fun y hy ↦ V.le_topologicalClosure (V.sub_mem hy hf.self_of_nhds)) u) ?_
  rwa [Submodule.orthogonal_closure]

end TauCeti
