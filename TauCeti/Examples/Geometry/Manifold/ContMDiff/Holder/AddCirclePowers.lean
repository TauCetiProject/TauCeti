/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiff.Holder.AddCircle
public import TauCeti.Geometry.Manifold.ContMDiff.Holder.Comp
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import TauCeti.Analysis.Holder.Iterated
import Mathlib.Analysis.Calculus.Deriv.Abs
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Holder.AbsRpow
import TauCeti.Analysis.Holder.Localization
import TauCeti.Analysis.SpecialFunctions.Pow.Regularity
import TauCeti.Geometry.Manifold.ContMDiff.Holder.CompPositiveOrder
import TauCeti.Topology.MetricSpace.Holder

/-!
# Hölder classes of local powers on the circle

On `AddCircle p`, for any period `p > 0`, functions equal near `0` to a power of `|x|` and smooth
elsewhere separate the classes `C^{k,α}`:

* `x ↦ x |x|` near `0` gives a function that is `C^{1,1}`
  (`Examples.HolderCircle.contMDiffHolder_mulAbs`) and not `C^2`
  (`Examples.HolderCircle.not_contMDiffAt_mulAbs_zero`). So `C^{1,1}` is not contained in `C^2`,
  and `C^2 ≠ C^{1,1}`.
* `x ↦ |x|^(k + β)` near `0`, for `0 < β ≤ 1`, gives a function that is `C^{k,β}`
  (`Examples.HolderCircle.contMDiffHolder_absRpow`) and not `C^{k,γ}` at `0` for `β < γ ≤ 1`
  (`Examples.HolderCircle.not_contMDiffHolderAt_absRpow_zero`). For `k = 1` and `β = 1/2` this is
  `|x|^{3/2}`, which is `C^{1,1/2}` and not `C^{1,γ}` for `1/2 < γ ≤ 1`.
* *Composition exponent.* With `f` and `g` equal near `0` to `|x|^{1/2}`, `f` taking values in the
  circle, the composite `g ∘ f` equals `|x|^{1/4}` near `0`. It is `C^{0,1/4}`
  (`Examples.HolderCircle.contMDiffHolder_absRpow_comp_sqrtCircle`), as the composition of a
  `C^{0,1/2}` map with a `C^{0,1/2}` map, and not `C^{0,γ}` for `1/4 < γ ≤ 1`
  (`Examples.HolderCircle.not_contMDiffHolderAt_absRpow_comp_sqrtCircle_zero`): the product of the
  exponents is attained.

The functions are `AddCircle.liftIco` of the power multiplied by a bump equal to one on
`[-p/8, p/8]` and supported in `(-p/4, p/4)`, so `AddCircle.contMDiffHolder_liftIco` gives their
Hölder class. The negative statements precompose with the quotient map `ℝ → AddCircle p` and use
`TauCeti.not_holderOnWith_iteratedFDeriv_abs_rpow`.
-/

public section

open Set Filter
open scoped Manifold NNReal Topology

namespace TauCeti.Examples.HolderCircle

variable (p : ℝ) [Fact (0 < p)]

/-- A smooth bump on `ℝ` equal to one on `[-p/8, p/8]` and supported in `(-p/4, p/4)`. -/
noncomputable def bump : ContDiffBump (0 : ℝ) where
  rIn := p / 8
  rOut := p / 4
  rIn_pos := by have : 0 < p := Fact.out; positivity
  rIn_lt_rOut := by have : 0 < p := Fact.out; linarith

/-- The function on `AddCircle p` equal near `0` to `x ↦ x |x|` and smooth elsewhere. -/
noncomputable def mulAbs : AddCircle p → ℝ :=
  AddCircle.liftIco p (-(p / 2)) fun x ↦ bump p x * (x * |x|)

/-- The function on `AddCircle p` equal near `0` to `x ↦ |x|^(k + β)` and smooth elsewhere. -/
noncomputable def absRpow (k : ℕ) (β : ℝ≥0) : AddCircle p → ℝ :=
  AddCircle.liftIco p (-(p / 2)) fun x ↦ bump p x * |x| ^ ((k : ℝ) + β)

/-- The map `AddCircle p → AddCircle p` equal near `0` to `x ↦ |x|^{1/2}`. -/
noncomputable def sqrtCircle : AddCircle p → AddCircle p :=
  ((↑) : ℝ → AddCircle p) ∘ absRpow p 0 (1 / 2)

variable {p}

/-- A product with the bump is supported in `(-p/4, p/4)`. -/
theorem support_bump_mul_subset (u : ℝ → ℝ) :
    Function.support (fun x ↦ bump p x * u x) ⊆ Ioo (-(p / 4)) (p / 4) := by
  refine (Function.support_mul_subset_left _ _).trans ?_
  rw [ContDiffBump.support_eq]
  intro x hx
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
  exact abs_lt.1 hx

/-- On `[-p/8, p/8]` the function on the circle given by the bump times `u` is `u`. -/
theorem liftIco_bump_mul_coe {u : ℝ → ℝ} {x : ℝ} (hx : |x| ≤ p / 8) :
    AddCircle.liftIco p (-(p / 2)) (fun x ↦ bump p x * u x) x = u x := by
  have hp : 0 < p := Fact.out
  rw [AddCircle.liftIco_coe_apply, (bump p).one_of_mem_closedBall, one_mul]
  · rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
    exact hx
  · obtain ⟨h1, h2⟩ := abs_le.1 hx
    constructor <;> linarith

/-- Near `0`, `mulAbs p` is `x ↦ x |x|`. -/
theorem mulAbs_coe {x : ℝ} (hx : |x| ≤ p / 8) : mulAbs p x = x * |x| :=
  liftIco_bump_mul_coe hx

/-- Near `0`, `absRpow p k β` is `x ↦ |x|^(k + β)`. -/
theorem absRpow_coe (k : ℕ) (β : ℝ≥0) {x : ℝ} (hx : |x| ≤ p / 8) :
    absRpow p k β x = |x| ^ ((k : ℝ) + β) :=
  liftIco_bump_mul_coe hx

/-- The lift of `mulAbs p` agrees with `x ↦ x |x|` near `0`. -/
theorem mulAbs_comp_coe_eventuallyEq :
    mulAbs p ∘ ((↑) : ℝ → AddCircle p) =ᶠ[𝓝 0] fun x ↦ x * |x| := by
  have hp : 0 < p := Fact.out
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) (show 0 < p / 8 by positivity)] with x hx
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hx
  exact mulAbs_coe hx

/-- The lift of `absRpow p k β` agrees with `x ↦ |x|^(k + β)` near `0`. -/
theorem absRpow_comp_coe_eventuallyEq (k : ℕ) (β : ℝ≥0) :
    absRpow p k β ∘ ((↑) : ℝ → AddCircle p) =ᶠ[𝓝 0] fun x ↦ |x| ^ ((k : ℝ) + β) := by
  have hp : 0 < p := Fact.out
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) (show 0 < p / 8 by positivity)] with x hx
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hx
  exact absRpow_coe k β hx

/-! ### `x |x|` -/

/-- The derivative of `x ↦ x |x|` is `2 |x|`. -/
theorem hasDerivAt_mul_abs (x : ℝ) : HasDerivAt (fun y : ℝ ↦ y * |y|) (2 * |x|) x := by
  have h := hasDerivAt_abs_rpow_mul_self (zero_le_one' ℝ) x
  simp only [Real.rpow_one] at h
  convert h using 1
  · ext y
    ring
  · ring

/-- The function `x ↦ x |x|` is `C^1`. -/
theorem contDiff_mul_abs : ContDiff ℝ 1 fun y : ℝ ↦ y * |y| := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_mul_abs x).differentiableAt, ?_⟩
  rw [show deriv (fun y : ℝ ↦ y * |y|) = fun x ↦ 2 * |x| from
    funext fun x ↦ (hasDerivAt_mul_abs x).deriv]
  fun_prop

/-- The first derivative of `x ↦ x |x|` is `2`-Lipschitz. -/
theorem holderWith_iteratedFDeriv_one_mul_abs :
    HolderWith 2 1 (iteratedFDeriv ℝ 1 fun y : ℝ ↦ y * |y|) := by
  rw [iteratedFDeriv_eq_equiv_comp,
    Isometry.holderWith_comp_iff (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin 1) ℝ).isometry,
    iteratedDeriv_one, show deriv (fun y : ℝ ↦ y * |y|) = fun x ↦ 2 * |x| from
      funext fun x ↦ (hasDerivAt_mul_abs x).deriv, holderWith_one]
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_two]
  push_cast
  linarith [abs_abs_sub_abs_le_abs_sub x y]

/-- The bump times `x ↦ x |x|` lies in `C_b^{1,1}(ℝ)`. -/
theorem exists_ckHolderSpace_coe_eq_bump_mul_mulAbs :
    ∃ g : CkHolderSpace 1 1 ℝ ℝ, ⇑g = fun x ↦ bump p x * (x * |x|) := by
  have hp : 0 < p := Fact.out
  have hf : ContDiff ℝ ((1 : ℕ) : WithTop ℕ∞) fun y : ℝ ↦ y * |y| := by
    simpa using contDiff_mul_abs
  obtain ⟨M, -, hM⟩ := hf.contDiffOn.exists_nonneg_bound_iteratedFDeriv_of_isOpen
    isOpen_univ (isCompact_closedBall (0 : ℝ) p) (subset_univ _)
  obtain ⟨N, -, hN⟩ := (bump p).hasCompactSupport.exists_bound_iteratedFDeriv_of_contDiff
    (n := 1 + 1) (bump p).contDiff
  refine ⟨CkHolderSpace.cutoff (M := M.toNNReal) (N := N.toNNReal) hf.contDiffOn
    (show ContDiff ℝ (((1 : ℕ) : WithTop ℕ∞) + 1) (bump p) from (bump p).contDiff)
    Metric.isOpen_ball (convex_ball (0 : ℝ) p) ?_ le_rfl
    (fun i hi x hx ↦ (hM i hi x (Metric.ball_subset_closedBall hx)).trans
      (Real.le_coe_toNNReal M))
    (fun i hi x ↦ (hN i hi x).trans (Real.le_coe_toNNReal N))
    (holderWith_iteratedFDeriv_one_mul_abs.holderOnWith _), ?_⟩
  · rw [ContDiffBump.tsupport_eq]
    exact Metric.closedBall_subset_ball (show p / 4 < p by linarith)
  · rw [CkHolderSpace.coe_cutoff]
    simp only [smul_eq_mul]

/-- **`x |x|` on the circle is `C^{1,1}`.** -/
theorem contMDiffHolder_mulAbs : ContMDiffHolder 𝓘(ℝ) 𝓘(ℝ) 1 1 (mulAbs p) := by
  obtain ⟨g, hg⟩ := exists_ckHolderSpace_coe_eq_bump_mul_mulAbs (p := p)
  obtain ⟨C, hC⟩ := g.memHolder_iteratedFDeriv
  rw [hg] at hC
  exact AddCircle.contMDiffHolder_liftIco (hg ▸ g.contDiff) hC (support_bump_mul_subset _)

/-- **`x |x|` on the circle is not `C^2`** at `0`: its derivative is `2 |x|` near `0`. -/
theorem not_contMDiffAt_mulAbs_zero : ¬ ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) 2 (mulAbs p) 0 := by
  intro h
  rw [← AddCircle.coe_zero] at h
  have hcomp : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) 2 (mulAbs p ∘ ((↑) : ℝ → AddCircle p)) 0 :=
    h.comp 0 (AddCircle.contMDiff_coe p 2 0)
  have hF : ContDiffAt ℝ (1 + 1 : ℕ) (fun x : ℝ ↦ x * |x|) 0 :=
    (contMDiffAt_iff_contDiffAt.1 hcomp).congr_of_eventuallyEq
      mulAbs_comp_coe_eventuallyEq.symm
  obtain ⟨f', ⟨u, hu, hf'⟩, hc⟩ := contDiffAt_succ_iff_hasFDerivAt.1 hF
  have hd : DifferentiableAt ℝ (fun x ↦ f' x 1) 0 :=
    (hc.differentiableAt one_ne_zero).clm_apply (differentiableAt_const 1)
  have heq : (fun x ↦ f' x 1) =ᶠ[𝓝 0] fun x ↦ 2 * |x| := by
    filter_upwards [hu] with x hx
    rw [(hf' x hx).unique (hasDerivAt_mul_abs x).hasFDerivAt]
    simp
  have habs : DifferentiableAt ℝ (fun x : ℝ ↦ |x|) 0 := by
    convert (hd.congr_of_eventuallyEq heq.symm).const_mul (1 / 2 : ℝ) using 1
    funext x
    ring
  exact not_differentiableAt_abs_zero habs

/-! ### `|x|^(k + β)` -/

/-- **`|x|^(k + β)` on the circle is `C^{k,β}`** for `0 < β ≤ 1`. -/
theorem contMDiffHolder_absRpow (k : ℕ) {β : ℝ≥0} (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    ContMDiffHolder 𝓘(ℝ) 𝓘(ℝ) k β (absRpow p k β) := by
  obtain ⟨g, hg⟩ := exists_ckHolderSpace_coe_eq_mul_abs_rpow k hβ0 hβ1 (bump p).contDiff
    (bump p).hasCompactSupport
  obtain ⟨C, hC⟩ := g.memHolder_iteratedFDeriv
  rw [hg] at hC
  exact AddCircle.contMDiffHolder_liftIco (hg ▸ g.contDiff) hC (support_bump_mul_subset _)

/-- A function on the circle whose lift agrees near `0` with `x ↦ |x|^(k + β)`, `0 < β`, is not
`C^{k,γ}` at `0` for `β < γ ≤ 1`. -/
theorem not_contMDiffHolderAt_zero_of_eventuallyEq_abs_rpow {g : AddCircle p → ℝ} {k : ℕ}
    {β γ : ℝ≥0} (hβ : 0 < β) (hβγ : β < γ) (hγ : γ ≤ 1)
    (hg : g ∘ ((↑) : ℝ → AddCircle p) =ᶠ[𝓝 0] fun x ↦ |x| ^ ((k : ℝ) + β)) :
    ¬ ContMDiffHolderAt 𝓘(ℝ) 𝓘(ℝ) k γ g 0 := by
  intro h
  rw [← AddCircle.coe_zero] at h
  have hcomp : ContMDiffHolderAt 𝓘(ℝ) 𝓘(ℝ) k γ (g ∘ ((↑) : ℝ → AddCircle p)) 0 :=
    h.comp_contMDiffAt hγ (AddCircle.contMDiff_coe p _ 0)
  obtain ⟨-, r, hr, C, -, -, hH⟩ := contMDiffHolderAt_iff.1 hcomp
  simp only [modelWithCornersSelf_coe, range_id, univ_inter, extChartAt_model_space_eq_id,
    PartialEquiv.refl_coe, id_eq, writtenInExtChartAt_model_space] at hH
  have hH' := hH.congr (iteratedFDerivWithin_of_isOpen _ Metric.isOpen_ball)
  have hk : (k : ℝ) < k + β := lt_add_of_pos_right _ (by exact_mod_cast hβ)
  refine not_holderOnWith_iteratedFDeriv_abs_rpow hk (C := C) (γ := γ)
    (by rw [add_sub_cancel_left]; exact_mod_cast hβγ)
    (inter_mem (Metric.ball_mem_nhds 0 hr) (hg.iteratedFDeriv ℝ k)) ?_
  exact (hH'.mono inter_subset_left).congr fun x hx ↦ hx.2

/-- **`|x|^(k + β)` on the circle is not `C^{k,γ}`** at `0` for `0 < β < γ ≤ 1`. -/
theorem not_contMDiffHolderAt_absRpow_zero (k : ℕ) {β γ : ℝ≥0} (hβ : 0 < β) (hβγ : β < γ)
    (hγ : γ ≤ 1) : ¬ ContMDiffHolderAt 𝓘(ℝ) 𝓘(ℝ) k γ (absRpow p k β) 0 :=
  not_contMDiffHolderAt_zero_of_eventuallyEq_abs_rpow hβ hβγ hγ
    (absRpow_comp_coe_eventuallyEq k β)

/-- **`|x|^{3/2}` on the circle is `C^{1,1/2}`.** -/
theorem contMDiffHolder_absRpow_three_halves :
    ContMDiffHolder 𝓘(ℝ) 𝓘(ℝ) 1 (1 / 2) (absRpow p 1 (1 / 2)) :=
  contMDiffHolder_absRpow 1 (by norm_num) (by norm_num)

/-- **`|x|^{3/2}` on the circle is not `C^{1,γ}`** at `0` for `1/2 < γ ≤ 1`. -/
theorem not_contMDiffHolderAt_absRpow_three_halves_zero {γ : ℝ≥0} (hγ : 1 / 2 < γ)
    (hγ1 : γ ≤ 1) : ¬ ContMDiffHolderAt 𝓘(ℝ) 𝓘(ℝ) 1 γ (absRpow p 1 (1 / 2)) 0 :=
  not_contMDiffHolderAt_absRpow_zero 1 (by norm_num) hγ hγ1

/-! ### The composition exponent -/

/-- The circle-valued map equal near `0` to `x ↦ |x|^{1/2}` is `C^{0,1/2}`. -/
theorem contMDiffHolder_sqrtCircle : ContMDiffHolder 𝓘(ℝ) 𝓘(ℝ) 0 (1 / 2) (sqrtCircle p) :=
  (AddCircle.contMDiff_coe p _).comp_contMDiffHolder (by norm_num)
    (contMDiffHolder_absRpow 0 (by norm_num) (by norm_num))

/-- **The composite `|x|^{1/4}` is `C^{0,1/4}`**, by the composition of two `C^{0,1/2}` maps. -/
theorem contMDiffHolder_absRpow_comp_sqrtCircle :
    ContMDiffHolder 𝓘(ℝ) 𝓘(ℝ) 0 (1 / 4) (absRpow p 0 (1 / 2) ∘ sqrtCircle p) := by
  have h := (contMDiffHolder_absRpow (p := p) 0 (β := 1 / 2) (by norm_num)
    (by norm_num)).comp_of_order_zero contMDiffHolder_sqrtCircle
  rwa [show (1 / 2 : ℝ≥0) * (1 / 2) = 1 / 4 by norm_num] at h

/-- Near `0`, the lift of the composite is `x ↦ |x|^{1/4}`. -/
theorem absRpow_comp_sqrtCircle_comp_coe_eventuallyEq :
    (absRpow p 0 (1 / 2) ∘ sqrtCircle p) ∘ ((↑) : ℝ → AddCircle p) =ᶠ[𝓝 0]
      fun x ↦ |x| ^ (((0 : ℕ) : ℝ) + ((1 / 4 : ℝ≥0) : ℝ)) := by
  have hp : 0 < p := Fact.out
  have hb : Metric.closedBall (0 : ℝ) (p / 8) ∈ 𝓝 (0 : ℝ) :=
    Metric.closedBall_mem_nhds _ (by positivity)
  have hc : Continuous fun x : ℝ ↦ |x| ^ (((0 : ℕ) : ℝ) + ((1 / 2 : ℝ≥0) : ℝ)) :=
    continuous_abs.rpow_const fun _ ↦ Or.inr (by norm_num)
  have ht : Tendsto (fun x : ℝ ↦ |x| ^ (((0 : ℕ) : ℝ) + ((1 / 2 : ℝ≥0) : ℝ))) (𝓝 0) (𝓝 0) := by
    simpa [Real.zero_rpow] using hc.tendsto 0
  filter_upwards [hb, ht hb] with x hx hx'
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hx
  rw [mem_preimage, Metric.mem_closedBall, Real.dist_eq, sub_zero] at hx'
  simp only [Function.comp_apply, sqrtCircle]
  rw [absRpow_coe 0 _ hx, absRpow_coe 0 _ hx', abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _),
    ← Real.rpow_mul (abs_nonneg x)]
  norm_num

/-- **The composite `|x|^{1/4}` is not `C^{0,γ}`** at `0` for `1/4 < γ ≤ 1`: the exponent `βγ`
of the composition of `C^{0,β}` and `C^{0,γ}` maps is attained. -/
theorem not_contMDiffHolderAt_absRpow_comp_sqrtCircle_zero {γ : ℝ≥0} (hγ : 1 / 4 < γ)
    (hγ1 : γ ≤ 1) :
    ¬ ContMDiffHolderAt 𝓘(ℝ) 𝓘(ℝ) 0 γ (absRpow p 0 (1 / 2) ∘ sqrtCircle p) 0 :=
  not_contMDiffHolderAt_zero_of_eventuallyEq_abs_rpow (by norm_num) hγ hγ1
    absRpow_comp_sqrtCircle_comp_coe_eventuallyEq

end TauCeti.Examples.HolderCircle
