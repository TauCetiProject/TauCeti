/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.LocalPotentials
public import TauCeti.Geometry.Manifold.DifferentialForm.LocalPrimitive.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Local primitives on real normed spaces

This module bridges the manifold local-primitive predicates (`TauCeti.IsPrimitiveOn`,
`TauCeti.HasLocalPrimitives`, `TauCeti.HasLocalPrimitivesOn`) with Fréchet primitives and
`TauCeti.HasLocalPotentials` on a real normed space `E`:

* `TauCeti.isPrimitiveOn_ofSubsingleton_iff`: on `E`, `IsPrimitiveOn` for the degree-one alternating
  form associated to `α : E → E →L[ℝ] F` is `IsOpen U ∧ ∀ x ∈ U, HasFDerivAt g (α x) x`.
* `TauCeti.exists_isPrimitiveOn_univ_mpullback_subtypeVal_ofSubsingleton_iff`: global primitive of
  the restriction to an open submanifold `U : Opens E` iff `α` has a Fréchet primitive on `U`.
* `TauCeti.IsPrimitiveOn.apply_comm_of_hasFDerivAt`: symmetry of second derivatives obstructs
  local primitives.
* `TauCeti.HasLocalPotentials.hasLocalPrimitivesOn`,
  `TauCeti.HasLocalPotentials.hasLocalPrimitives`,
  `TauCeti.hasLocalPotentials_iff_hasLocalPrimitivesOn`: equivalence between `HasLocalPotentials`
  and `HasLocalPrimitivesOn` for continuous covector fields on open domains.
-/

public section

noncomputable section

open Set
open scoped Manifold ContDiff

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- On a real normed space `E`, `IsPrimitiveOn` for the degree-one alternating form associated to a
covector field `α : E → E →L[ℝ] F` is equivalent to `U` being open and `HasFDerivAt g (α x) x` on
`U`. -/
theorem isPrimitiveOn_ofSubsingleton_iff {α : E → E →L[ℝ] F} {g : E → F} {U : Set E} :
    IsPrimitiveOn (I := 𝓘(ℝ, E))
        ((fun x ↦ ContinuousAlternatingMap.ofSubsingleton ℝ E F (0 : Fin 1) (α x)) :
          RoughForm 𝓘(ℝ, E) E F 1) g U ↔
      IsOpen U ∧ ∀ x ∈ U, HasFDerivAt g (α x) x := by
  constructor
  · rintro ⟨hU, hdiff, heq⟩
    refine ⟨hU, fun x hx ↦ ?_⟩
    have hdx : DifferentiableAt ℝ g x :=
      mdifferentiableAt_iff_differentiableAt.mp ((hdiff x hx).mdifferentiableAt (hU.mem_nhds hx))
    have hfx : fderiv ℝ g x = α x := by
      have h := heq x hx
      rw [mextDeriv_ofFunction, mvfderiv_eq_fderiv] at h
      exact (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := F)
        (0 : Fin 1)).injective h
    exact hfx ▸ hdx.hasFDerivAt
  · rintro ⟨hU, hd⟩
    refine ⟨hU, fun x hx ↦ (mdifferentiableAt_iff_differentiableAt.mpr
        (hd x hx).differentiableAt).mdifferentiableWithinAt, fun x hx ↦ ?_⟩
    ext v
    have h := (hd x hx).fderiv
    simp only [mextDeriv_ofFunction, ContinuousAlternatingMap.ofSubsingleton_apply_apply,
      mvfderiv_eq_fderiv, h]
    -- `NormedSpace.fromTangentSpace` is the identity of `E`, and `ofSubsingleton` evaluates at `0`.
    rfl

/-- On an open submanifold `U : TopologicalSpace.Opens E` of a real normed space, the restriction of
the `1`-form associated to `α : E → E →L[ℝ] F` has a global primitive iff `α` admits a Fréchet
primitive `g : E → F` on `U`. -/
theorem exists_isPrimitiveOn_univ_mpullback_subtypeVal_ofSubsingleton_iff
    {U : TopologicalSpace.Opens E} {α : E → E →L[ℝ] F} :
    (∃ g : U → F, IsPrimitiveOn
        (mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : U → E)
          ((fun x ↦ ContinuousAlternatingMap.ofSubsingleton ℝ E F (0 : Fin 1) (α x)) :
            RoughForm 𝓘(ℝ, E) E F 1))
        g univ) ↔
      ∃ g : E → F, ∀ x ∈ (U : Set E), HasFDerivAt g (α x) x := by
  constructor
  · rintro ⟨g, hg⟩
    have hg' : IsPrimitiveOn (I := 𝓘(ℝ, E))
        ((fun x ↦ ContinuousAlternatingMap.ofSubsingleton ℝ E F (0 : Fin 1) (α x)) :
          RoughForm 𝓘(ℝ, E) E F 1) (Function.extend Subtype.val g 0) (U : Set E) := by
      simpa only [show (Subtype.val : U → E) '' univ = (U : Set E) from
        Subtype.coe_image_univ (U : Set E)] using hg.of_mpullback_subtypeVal
    exact ⟨Function.extend Subtype.val g 0, (isPrimitiveOn_ofSubsingleton_iff.mp hg').2⟩
  · rintro ⟨g, hg⟩
    have hU : IsPrimitiveOn (I := 𝓘(ℝ, E))
        ((fun x ↦ ContinuousAlternatingMap.ofSubsingleton ℝ E F (0 : Fin 1) (α x)) :
          RoughForm 𝓘(ℝ, E) E F 1) g U :=
      isPrimitiveOn_ofSubsingleton_iff.mpr ⟨U.isOpen, hg⟩
    refine ⟨g ∘ Subtype.val, ?_⟩
    convert hU.mpullback_subtypeVal (U := U)
    exact (Subtype.coe_preimage_self (U : Set E)).symm

/-- Symmetry of second derivatives obstructs local primitives: if a covector field
`α : E → E →L[ℝ] F` has Fréchet derivative `A` at `x ∈ U` and admits a primitive on `U`, then `A`
is symmetric. -/
theorem IsPrimitiveOn.apply_comm_of_hasFDerivAt {α : E → E →L[ℝ] F} {A : E →L[ℝ] E →L[ℝ] F}
    {g : E → F} {U : Set E} {x : E}
    (hg : IsPrimitiveOn (I := 𝓘(ℝ, E))
      ((fun p ↦ ContinuousAlternatingMap.ofSubsingleton ℝ E F (0 : Fin 1) (α p)) :
        RoughForm 𝓘(ℝ, E) E F 1) g U)
    (hx : x ∈ U) (hα : HasFDerivAt α A x) (v w : E) :
    A v w = A w v := by
  rw [isPrimitiveOn_ofSubsingleton_iff] at hg
  exact second_derivative_symmetric_of_eventually_of_real
    (Filter.eventually_of_mem (hg.1.mem_nhds hx) hg.2) hα v w

/-- A covector field with local `C¹` potentials (`TauCeti.HasLocalPotentials`) has local
primitives as a `1`-form on `E`. -/
theorem HasLocalPotentials.hasLocalPrimitivesOn {s : Set E} {α : E → E →L[ℝ] F}
    (hα : HasLocalPotentials s α) :
    HasLocalPrimitivesOn (I := 𝓘(ℝ, E))
      ((fun p ↦ ContinuousAlternatingMap.ofSubsingleton ℝ E F (0 : Fin 1) (α p)) :
        RoughForm 𝓘(ℝ, E) E F 1) s := by
  refine hasLocalPrimitivesOn_iff.mpr fun x hx ↦ ?_
  obtain ⟨r, hr, -, g, -, hd⟩ := hasLocalPotentials_iff.mp hα x hx
  exact ⟨g, Metric.ball x r, Metric.mem_ball_self hr,
    isPrimitiveOn_ofSubsingleton_iff.mpr ⟨Metric.isOpen_ball, hd⟩⟩

/-- A covector field with local `C¹` potentials on `univ` has local primitives on `E`. -/
theorem HasLocalPotentials.hasLocalPrimitives {α : E → E →L[ℝ] F}
    (hα : HasLocalPotentials univ α) :
    HasLocalPrimitives (I := 𝓘(ℝ, E))
      ((fun p ↦ ContinuousAlternatingMap.ofSubsingleton ℝ E F (0 : Fin 1) (α p)) :
        RoughForm 𝓘(ℝ, E) E F 1) :=
  (hasLocalPrimitivesOn_univ _).mp hα.hasLocalPrimitivesOn

/-- On an open domain `s`, a continuous covector field `α : E → E →L[ℝ] F` has local `C¹`
potentials (`TauCeti.HasLocalPotentials`) if and only if its associated `1`-form has local
primitives at every point of `s`. -/
theorem hasLocalPotentials_iff_hasLocalPrimitivesOn {s : Set E} {α : E → E →L[ℝ] F}
    (hs : IsOpen s) (hα : ContinuousOn α s) :
    HasLocalPotentials s α ↔
      HasLocalPrimitivesOn (I := 𝓘(ℝ, E))
        ((fun p ↦ ContinuousAlternatingMap.ofSubsingleton ℝ E F (0 : Fin 1) (α p)) :
          RoughForm 𝓘(ℝ, E) E F 1) s := by
  refine ⟨HasLocalPotentials.hasLocalPrimitivesOn, fun h ↦
    hasLocalPotentials_iff.mpr fun x hx ↦ ?_⟩
  obtain ⟨g, U, hxU, hgU⟩ := hasLocalPrimitivesOn_iff.mp h x hx
  obtain ⟨hU, hd⟩ := isPrimitiveOn_ofSubsingleton_iff.mp hgU
  obtain ⟨r, hr, hrs⟩ := Metric.isOpen_iff.mp (hU.inter hs) x ⟨hxU, hx⟩
  have hbrU : Metric.ball x r ⊆ U := hrs.trans inter_subset_left
  have hbrs : Metric.ball x r ⊆ s := hrs.trans inter_subset_right
  have hd_ball : ∀ y ∈ Metric.ball x r, HasFDerivAt g (α y) y := fun y hy ↦ hd y (hbrU hy)
  have hc_fderiv : ContinuousOn (fun y ↦ fderivWithin ℝ g (Metric.ball x r) y) (Metric.ball x r) :=
    (hα.mono hbrs).congr fun y hy ↦ by
      rw [(hd_ball y hy).differentiableAt.fderivWithin (Metric.isOpen_ball.uniqueDiffWithinAt hy),
        (hd_ball y hy).fderiv]
  have hg_c1 : ContDiffOn ℝ 1 g (Metric.ball x r) :=
    contDiffOn_succ_of_fderivWithin
      (fun y hy ↦ (hd_ball y hy).differentiableAt.differentiableWithinAt)
      (by simp) (contDiffOn_zero.mpr hc_fderiv)
  exact ⟨r, hr, hbrs, g, hg_c1, hd_ball⟩

end TauCeti
