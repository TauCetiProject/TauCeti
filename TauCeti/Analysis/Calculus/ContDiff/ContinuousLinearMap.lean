/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Calculus.ContDiff.Compact

/-!
# Smoothness of operator families: coproducts, products and moving operators

The coproduct `(f x).coprod (g x)` of two `C^n` families of continuous linear maps is `C^n`
(`ContDiffAt.continuousLinearMapCoprod`, `ContDiffOn.continuousLinearMapCoprod`), the smooth
analogue of Mathlib's `ContinuousAt.continuousLinearMapCoprod`. Likewise the operator
`ContinuousLinearMap.pi (f x)` into a finite product, with `C^n` components `f x i`, is `C^n`
(`ContDiffAt.continuousLinearMapPi`).

Along maps `σ` and `γ`, the derivative of `y ↦ F (σ y) (γ y)` is `F (σ x)` applied to the
derivative of `γ`, plus a commutator term from the motion of the operator. For a family `F` that is
`C¹` near a compact set `S`, this term is bounded by `C ‖∂σ‖ ‖γ‖` whenever `σ x ∈ S`
(`IsCompact.exists_forall_norm_fderiv_clm_apply_sub_le`).

If a family `K` of left inverses of a family `L` is differentiable, differentiating
`K y (L y v) = v` gives the derivative of `K` on the range of `L x`:
`K' a (L x v) = -K x (L' a v)` (`HasFDerivAt.apply_apply_eq_neg_of_eventually_comp_eq_id`).

A `C¹` family `A` whose member `A x` is injective on a finite-dimensional space controls one-jets:
near `x`, the one-jet of `σ` is bounded by a constant times that of `y ↦ A y (σ y)`
(`ContDiffAt.exists_pos_eventually_norm_add_norm_fderiv_le`). This uses that a bound below for a
linear map persists, with any larger constant, for the nearby linear maps
(`AntilipschitzWith.eventually_nhds_continuousLinearMap`).
-/

public section

open Filter
open scoped ContDiff NNReal Topology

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
  obtain ⟨C, hC⟩ := hS.exists_norm_fderiv_le hn hF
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
        exact hC _ hσS

/-- **The derivative of a family of left inverses on the range.** Let `K y` be a left inverse of
`L y` for `y` near `x`, with `K` and `L` differentiable at `x`. Differentiating
`K y (L y v) = v` gives `K' a (L x v) = -K x (L' a v)`. -/
theorem HasFDerivAt.apply_apply_eq_neg_of_eventually_comp_eq_id {K : X → F →L[𝕜] E}
    {L : X → E →L[𝕜] F} {K' : X →L[𝕜] F →L[𝕜] E} {L' : X →L[𝕜] E →L[𝕜] F} {x : X}
    (hK : HasFDerivAt K K' x) (hL : HasFDerivAt L L' x)
    (hKL : ∀ᶠ y in nhds x, (K y).comp (L y) = .id 𝕜 E) (a : X) (v : E) :
    K' a (L x v) = -K x (L' a v) := by
  have h := hK.clm_apply (hL.clm_apply (hasFDerivAt_const v x))
  have hc : HasFDerivAt (fun y ↦ K y (L y v)) (0 : X →L[𝕜] E) x :=
    (hasFDerivAt_const v x).congr_of_eventuallyEq
      (hKL.mono fun y hy ↦ by simpa using congr($hy v))
  have h0 := congr($(h.unique hc) a)
  simp only [add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.flip_apply, zero_apply, map_zero, zero_add] at h0
  rw [eq_neg_iff_add_eq_zero, add_comm, h0]

/-- **A bound below for a linear map persists nearby.** If `T₀` is antilipschitz with constant `K`,
then the continuous linear maps close to `T₀` are antilipschitz with any larger constant. -/
theorem AntilipschitzWith.eventually_nhds_continuousLinearMap {T₀ : E →L[𝕜] F} {K K' : ℝ≥0}
    (h : AntilipschitzWith K T₀) (hK : K < K') :
    ∀ᶠ T : E →L[𝕜] F in 𝓝 T₀, AntilipschitzWith K' T := by
  obtain ⟨M, hKM, hMK⟩ := exists_between hK
  have hM : 0 < M := pos_of_gt hKM
  have hinv : K'⁻¹ < M⁻¹ := (inv_lt_inv₀ (hM.trans hMK) hM).2 hMK
  have hM₀ : AntilipschitzWith M T₀ := fun x y ↦ (h x y).trans (by gcongr)
  filter_upwards [eventually_nnNorm_sub_lt T₀ (tsub_pos_of_lt hinv)] with T hT
  have hT' : ‖T - T₀‖₊ < M⁻¹ := hT.trans_le tsub_le_self
  have hle : (M⁻¹ - ‖T - T₀‖₊)⁻¹ ≤ K' :=
    inv_le_of_inv_le₀ (hM.trans hMK) (le_tsub_of_add_le_left (lt_tsub_iff_right.1 hT).le)
  have hT₁ := hM₀.add_sub_lipschitzWith (T - T₀).lipschitzWith hT'
  exact fun x y ↦ (hT₁ x y).trans (mul_le_mul_left (ENNReal.coe_le_coe.2 hle) _)

/-- The derivative of a `C¹` function is close to its value at a point. -/
theorem ContDiffAt.eventually_norm_fderiv_sub_lt {f : X → F} {x : X} (hf : ContDiffAt 𝕜 1 f x)
    {η : ℝ} (hη : 0 < η) : ∀ᶠ y in 𝓝 x, ‖fderiv 𝕜 f y - fderiv 𝕜 f x‖ < η :=
  (tendsto_iff_norm_sub_tendsto_zero.1
    (hf.fderiv_right (m := 0) (by norm_num)).continuousAt).eventually (gt_mem_nhds hη)

/-- **A `C¹` family of injective linear maps controls one-jets.** If `A x` is injective and `A` is
`C¹` at `x`, then near `x` the one-jet of a function `σ` is bounded by a constant times the one-jet
of `z ↦ A z (σ z)`. -/
theorem ContDiffAt.exists_pos_eventually_norm_add_norm_fderiv_le [CompleteSpace 𝕜]
    [FiniteDimensional 𝕜 E] {A : X → E →L[𝕜] F} {x : X} (hA : ContDiffAt 𝕜 1 A x)
    (hinj : Function.Injective (A x)) :
    ∃ C > 0, ∀ᶠ z in 𝓝 x, ∀ σ : X → E, DifferentiableAt 𝕜 σ z →
      ‖σ z‖ + ‖fderiv 𝕜 σ z‖ ≤ C * (‖A z (σ z)‖ + ‖fderiv 𝕜 (fun y ↦ A y (σ y)) z‖) := by
  obtain ⟨K₀, -, hK₀⟩ := (A x).injective_iff_antilipschitz.1 hinj
  set K := K₀ + 1
  set B : ℝ := ‖fderiv 𝕜 A x‖ + 1
  have _ : 0 < B := by positivity
  refine ⟨K + K * (B * K), by positivity, ?_⟩
  filter_upwards [hA.continuousAt.eventually
      (hK₀.eventually_nhds_continuousLinearMap (lt_add_one K₀)),
    hA.eventually_norm_fderiv_sub_lt one_pos, hA.eventually (by simp)] with z hz hz1 hAz σ hσ
  -- `A z` is bounded below uniformly in `z`.
  have hlow (v : E) : ‖v‖ ≤ K * ‖A z v‖ := (A z).bound_of_antilipschitz hz v
  have hBz : ‖fderiv 𝕜 A z‖ ≤ B := by
    have := norm_le_norm_add_norm_sub' (fderiv 𝕜 A z) (fderiv 𝕜 A x)
    linarith
  set a : ℝ := ‖A z (σ z)‖
  set b : ℝ := ‖fderiv 𝕜 (fun y ↦ A y (σ y)) z‖
  have hd : ‖fderiv 𝕜 σ z‖ ≤ K * (b + B * (K * a)) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ (hlow _).trans ?_
    have h : A z (fderiv 𝕜 σ z w) =
        fderiv 𝕜 (fun y ↦ A y (σ y)) z w - fderiv 𝕜 A z w (σ z) := by
      rw [fderiv_clm_apply (hAz.differentiableAt one_ne_zero) hσ]
      simp
    have h1 : ‖A z (fderiv 𝕜 σ z w)‖ ≤ (b + B * (K * a)) * ‖w‖ := by
      rw [h]
      calc _ ≤ b * ‖w‖ + B * ‖w‖ * (K * a) :=
            (norm_sub_le _ _).trans (add_le_add (ContinuousLinearMap.le_opNorm _ _)
              ((ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul ((ContinuousLinearMap.le_opNorm _ _).trans (by gcongr)) (hlow _)
                  (norm_nonneg _) (by positivity))))
        _ = _ := by ring
    calc _ ≤ K * ((b + B * (K * a)) * ‖w‖) := by gcongr
      _ = _ := by ring
  have hs := hlow (σ z)
  have _ : 0 ≤ b := norm_nonneg _
  have : 0 ≤ K * (B * K) * b := by positivity
  calc _ ≤ K * a + K * (b + B * (K * a)) := add_le_add hs hd
    _ ≤ _ := by linarith
