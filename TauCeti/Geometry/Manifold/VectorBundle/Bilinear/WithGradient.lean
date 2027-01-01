/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.WithGradient
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Algebra.Structures
import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.SmulRight
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity

/-!
# Regularity of fields of bilinear forms with a prescribed gradient

For a field of real bilinear forms `g`, a covector field `α` and a vector field `v` on a vector
bundle, the field `(g y).withGradient (α y) (v y)` (`ContinuousLinearMap.withGradient`), which makes
`v` the gradient of `α`, is as regular as `g`, `α` and `v` wherever `α v ≠ 0`
(`ContMDiffAt.clm_bundle_withGradient`): it is a combination of `g` and of products of the
covectors `α` and `g v` (`ContMDiffAt.clm_bundle_smulRight`), with coefficients which are
functions of `α v` and `g (v, v)`. The three fields may live along a base map `b : M → B`. For the
projection `b : P × B → B` this covers families of fields on `B` depending on a parameter.
-/

public section

open Bundle
open scoped ContDiff Manifold

variable {EM M HM B EB HB : Type*}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  [TopologicalSpace M] [ChartedSpace HM M]
  [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace B]
  [ChartedSpace HB B] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : B → Type*}
  [∀ b, AddCommGroup (V b)] [∀ b, Module ℝ (V b)] [∀ b, TopologicalSpace (V b)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  {n : WithTop ℕ∞} {b : M → B} {g : ∀ m, V (b m) →L[ℝ] V (b m) →L[ℝ] ℝ}
  {α : ∀ m, V (b m) →L[ℝ] ℝ} {v : ∀ m, V (b m)} {x : M}

/-- **Prescribing the gradient of a covector field preserves regularity**: if a field of bilinear
forms `g`, a covector field `α` and a vector field `v`, all along a base map `b`, are `C^n` at `x`
and `α x (v x) ≠ 0`, then the field `m ↦ (g m).withGradient (α m) (v m)`, which makes `v` the
gradient of `α`, is `C^n` at `x`. -/
theorem ContMDiffAt.clm_bundle_withGradient
    (hg : ContMDiffAt IM (IB.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) n
      (fun m ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ)
        (E := fun z ↦ V z →L[ℝ] V z →L[ℝ] ℝ) (b m) (g m)) x)
    (hα : ContMDiffAt IM (IB.prod 𝓘(ℝ, F →L[ℝ] ℝ)) n
      (fun m ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun z ↦ V z →L[ℝ] ℝ) (b m) (α m)) x)
    (hv : ContMDiffAt IM (IB.prod 𝓘(ℝ, F)) n
      (fun m ↦ TotalSpace.mk' F (E := V) (b m) (v m)) x)
    (hx : α x (v x) ≠ 0) :
    ContMDiffAt IM (IB.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) n
      (fun m ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ)
        (E := fun z ↦ V z →L[ℝ] V z →L[ℝ] ℝ) (b m) ((g m).withGradient (α m) (v m))) x := by
  -- The covector field `g v` and the functions `α v` and `g (v, v)`.
  have hgv : ContMDiffAt IM (IB.prod 𝓘(ℝ, F →L[ℝ] ℝ)) n
      (fun m ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun z ↦ V z →L[ℝ] ℝ) (b m) (g m (v m))) x :=
    hg.clm_bundle_apply hv
  have hαv : ContMDiffAt IM 𝓘(ℝ) n (fun m ↦ α m (v m)) x := hα.clm_bundle_apply_scalar hv
  have hgvv : ContMDiffAt IM 𝓘(ℝ) n (fun m ↦ g m (v m) (v m)) x :=
    hgv.clm_bundle_apply_scalar hv
  -- `withGradient` is a combination of these with coefficients `C^n` where `α v ≠ 0`.
  simp only [ContinuousLinearMap.withGradient_def]
  exact (hg.sub_sectionAlong ((hαv.inv₀ hx).smul_totalSpace
    ((hα.clm_bundle_smulRight hgv).add_sectionAlong
      (hgv.clm_bundle_smulRight hα)))).add_sectionAlong
    (((hαv.inv₀ hx).add (hgvv.div₀ (hαv.pow 2) (pow_ne_zero 2 hx))).smul_totalSpace
      (hα.clm_bundle_smulRight hα))
