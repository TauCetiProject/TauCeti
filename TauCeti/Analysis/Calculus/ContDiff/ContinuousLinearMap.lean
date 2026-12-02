/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.Calculus.ContDiff.Compact

/-!
# Smoothness of coproducts and products of operator families

The coproduct `(f x).coprod (g x)` of two `C^n` families of continuous linear maps is `C^n`
(`ContDiffAt.continuousLinearMapCoprod`, `ContDiffOn.continuousLinearMapCoprod`), the smooth
analogue of Mathlib's `ContinuousAt.continuousLinearMapCoprod`.
(`ContDiffAt.continuousLinearMapCoprod`), the smooth analogue of Mathlib's
`ContinuousAt.continuousLinearMapCoprod`. Likewise the operator
`ContinuousLinearMap.pi (f x)` into a finite product, with `C^n` components `f x i`, is `C^n`
(`ContDiffAt.continuousLinearMapPi`).

Along maps `σ` and `γ`, the derivative of `y ↦ F (σ y) (γ y)` is `F (σ x)` applied to the
derivative of `γ`, plus a commutator term from the motion of the operator. For a family `F` that is
`C¹` near a compact set `S`, this term is bounded by `C ‖∂σ‖ ‖γ‖` whenever `σ x ∈ S`
(`IsCompact.exists_forall_norm_fderiv_clm_apply_sub_le`).
-/

public section

open scoped ContDiff

variable {𝕜 E F G X : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- The coproduct of two families of operators has their common regularity. -/
theorem ContDiffAt.continuousLinearMapCoprod {f : X → E →L[𝕜] G} {g : X → F →L[𝕜] G} {x : X}
    {n : ℕ∞ω} (hf : ContDiffAt 𝕜 n f x) (hg : ContDiffAt 𝕜 n g x) :
    ContDiffAt 𝕜 n (fun y ↦ (f y).coprod (g y)) x := by
  simp_rw [← ContinuousLinearMap.comp_fst_add_comp_snd]
  exact (hf.clm_comp contDiffAt_const).add (hg.clm_comp contDiffAt_const)

/-- The coproduct of two families of operators has their common regularity on a set. -/
theorem ContDiffOn.continuousLinearMapCoprod {f : X → E →L[𝕜] G} {g : X → F →L[𝕜] G}
    {s : Set X} {n : ℕ∞ω} (hf : ContDiffOn 𝕜 n f s) (hg : ContDiffOn 𝕜 n g s) :
    ContDiffOn 𝕜 n (fun y ↦ (f y).coprod (g y)) s := by
  simp_rw [← ContinuousLinearMap.comp_fst_add_comp_snd]
  exact (hf.clm_comp contDiffOn_const).add (hg.clm_comp contDiffOn_const)

/-- An operator into a finite product has the common regularity of its components. -/
theorem ContDiffAt.continuousLinearMapPi {ι : Type*} [Fintype ι] {F' : ι → Type*}
    [∀ i, NormedAddCommGroup (F' i)] [∀ i, NormedSpace 𝕜 (F' i)] {f : X → (i : ι) → E →L[𝕜] F' i}
    {x : X} {n : ℕ∞ω} (hf : ∀ i, ContDiffAt 𝕜 n (fun y ↦ f y i) x) :
    ContDiffAt 𝕜 n (fun y ↦ ContinuousLinearMap.pi (f y)) x := by
  classical
  -- An operator into the product is the sum of its components, placed in their factors.
  have hsum : (fun y ↦ ContinuousLinearMap.pi (f y)) =
      fun y ↦ ∑ i, (ContinuousLinearMap.single 𝕜 F' i).comp (f y i) := by
    funext y
    ext v j : 2
    simp [Finset.sum_apply]
  rw [hsum]
  exact ContDiffAt.sum fun i _ ↦ contDiffAt_const.clm_comp (hf i)

/-- **The commutator of a moving operator family is bounded on a compact window.** Let
`F : X → E →L[𝕜] G` be `C^n`, with `1 ≤ n`, at every point of a compact set `S`. There is a
constant `C` such that for all maps `σ : Y → X` and `γ : Y → E` differentiable at `x` with
`σ x ∈ S`, the derivative of `y ↦ F (σ y) (γ y)` in a direction `d` differs from `F (σ x)` applied
to the derivative of `γ` by at most `C ‖∂_d σ‖ ‖γ x‖`. -/
theorem IsCompact.exists_forall_norm_fderiv_clm_apply_sub_le {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace 𝕜 Y] {F : X → E →L[𝕜] G} {S : Set X} {n : WithTop ℕ∞} (hS : IsCompact S)
    (hn : 1 ≤ n) (hF : ∀ c ∈ S, ContDiffAt 𝕜 n F c) :
    ∃ C, ∀ (σ : Y → X) (γ : Y → E) (x d : Y), σ x ∈ S → DifferentiableAt 𝕜 σ x →
      DifferentiableAt 𝕜 γ x →
      ‖fderiv 𝕜 (fun y ↦ F (σ y) (γ y)) x d - F (σ x) (fderiv 𝕜 γ x d)‖ ≤
        C * ‖fderiv 𝕜 σ x d‖ * ‖γ x‖ := by
  obtain ⟨C, hC⟩ := hS.exists_forall_norm_le_and_norm_fderiv_le hn hF
  refine ⟨C, fun σ γ x d hσS hσ hγ ↦ ?_⟩
  have hFd := ((hF _ hσS).differentiableAt (zero_lt_one.trans_le hn).ne').hasFDerivAt
  have h : HasFDerivAt (fun y ↦ F (σ y) (γ y)) _ x :=
    (hFd.comp x hσ.hasFDerivAt).clm_apply hγ.hasFDerivAt
  rw [h.fderiv]
  simp only [add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.flip_apply, add_sub_cancel_left]
  calc ‖fderiv 𝕜 F (σ x) (fderiv 𝕜 σ x d) (γ x)‖
      ≤ ‖fderiv 𝕜 F (σ x) (fderiv 𝕜 σ x d)‖ * ‖γ x‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖fderiv 𝕜 F (σ x)‖ * ‖fderiv 𝕜 σ x d‖ * ‖γ x‖ := by
        gcongr
        exact ContinuousLinearMap.le_opNorm _ _
    _ ≤ C * ‖fderiv 𝕜 σ x d‖ * ‖γ x‖ := by
        gcongr
        exact (hC _ hσS).2
