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
import TauCeti.Analysis.Holder.AbsRpow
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
Hölder class. All negative statements precompose with the quotient map `ℝ → AddCircle p`. The
`x |x|` one then reduces to `|x|`, twice the derivative of `x |x|`, not being differentiable at
`0`; the `|x|^(k + β)` and composition ones use `TauCeti.not_holderOnWith_iteratedFDeriv_abs_rpow`.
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

/-- The inner radius of the bump, inside which it is one, is `p/8`. -/
@[simp] theorem bump_rIn : (bump p).rIn = p / 8 := by rfl

/-- The outer radius of the bump, outside which it vanishes, is `p/4`. -/
@[simp] theorem bump_rOut : (bump p).rOut = p / 4 := by rfl

/-- The closed support of a product with the bump lies in `(-p/2, p/2)`. -/
theorem tsupport_bump_mul_subset (u : ℝ → ℝ) :
    tsupport (fun x ↦ bump p x * u x) ⊆ Ioo (-(p / 2)) (p / 2) := by
  have hp : 0 < p := Fact.out
  refine tsupport_mul_subset_left.trans ?_
  rw [ContDiffBump.tsupport_eq]
  intro x hx
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, bump_rOut] at hx
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  constructor <;> linarith

/-- On `[-p/8, p/8]` the function on the circle given by the bump times `u` is `u`. -/
theorem liftIco_bump_mul_coe {u : ℝ → ℝ} {x : ℝ} (hx : |x| ≤ p / 8) :
    AddCircle.liftIco p (-(p / 2)) (fun x ↦ bump p x * u x) x = u x := by
  have hp : 0 < p := Fact.out
  rw [AddCircle.liftIco_coe_apply, (bump p).one_of_mem_closedBall, one_mul]
  · rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, bump_rIn]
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

/-- The lift of the function on the circle given by the bump times `u` agrees with `u` near
`0`. -/
theorem liftIco_bump_mul_comp_coe_eventuallyEq (u : ℝ → ℝ) :
    AddCircle.liftIco p (-(p / 2)) (fun x ↦ bump p x * u x) ∘ ((↑) : ℝ → AddCircle p) =ᶠ[𝓝 0]
      u := by
  have hp : 0 < p := Fact.out
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) (show 0 < p / 8 by positivity)] with x hx
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hx
  exact liftIco_bump_mul_coe hx

/-- The lift of `mulAbs p` agrees with `x ↦ x |x|` near `0`. -/
theorem mulAbs_comp_coe_eventuallyEq :
    mulAbs p ∘ ((↑) : ℝ → AddCircle p) =ᶠ[𝓝 0] fun x ↦ x * |x| :=
  liftIco_bump_mul_comp_coe_eventuallyEq _

/-- The lift of `absRpow p k β` agrees with `x ↦ |x|^(k + β)` near `0`. -/
theorem absRpow_comp_coe_eventuallyEq (k : ℕ) (β : ℝ≥0) :
    absRpow p k β ∘ ((↑) : ℝ → AddCircle p) =ᶠ[𝓝 0] fun x ↦ |x| ^ ((k : ℝ) + β) :=
  liftIco_bump_mul_comp_coe_eventuallyEq _

/-- If the bump times `u` lies in `C_b^{k,α}(ℝ)`, the function on the circle it gives is
`C^{k,α}`. -/
theorem contMDiffHolder_liftIco_bump_mul {k : ℕ} {α : ℝ≥0} {u : ℝ → ℝ}
    (hu : ∃ g : CkHolderSpace k α ℝ ℝ, ⇑g = fun x ↦ bump p x * u x) :
    ContMDiffHolder 𝓘(ℝ) 𝓘(ℝ) k α (AddCircle.liftIco p (-(p / 2)) fun x ↦ bump p x * u x) := by
  obtain ⟨g, hg⟩ := hu
  obtain ⟨C, hC⟩ := g.memHolder_iteratedFDeriv
  rw [hg] at hC
  exact AddCircle.contMDiffHolder_liftIco (hg ▸ g.contDiff) hC (tsupport_bump_mul_subset _)

/-! ### `x |x|` -/

/-- **`x |x|` on the circle is `C^{1,1}`.** -/
theorem contMDiffHolder_mulAbs : ContMDiffHolder 𝓘(ℝ) 𝓘(ℝ) 1 1 (mulAbs p) :=
  contMDiffHolder_liftIco_bump_mul
    (exists_ckHolderSpace_coe_eq_mul_mul_abs (bump p).contDiff (bump p).hasCompactSupport)

/-- **`x |x|` on the circle is not `C^2`** at `0`. -/
theorem not_contMDiffAt_mulAbs_zero : ¬ ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) 2 (mulAbs p) 0 := by
  intro h
  rw [← AddCircle.coe_zero] at h
  have hcomp : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) 2 (mulAbs p ∘ ((↑) : ℝ → AddCircle p)) 0 :=
    h.comp 0 (AddCircle.contMDiff_coe p 2 0)
  have hF : ContDiffAt ℝ 2 (fun x : ℝ ↦ x * |x|) 0 :=
    (contMDiffAt_iff_contDiffAt.1 hcomp).congr_of_eventuallyEq
      mulAbs_comp_coe_eventuallyEq.symm
  rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by norm_num] at hF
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
    ContMDiffHolder 𝓘(ℝ) 𝓘(ℝ) k β (absRpow p k β) :=
  contMDiffHolder_liftIco_bump_mul
    (exists_ckHolderSpace_coe_eq_mul_abs_rpow k hβ0 hβ1 (bump p).contDiff
      (bump p).hasCompactSupport)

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

/-- **The composite `|x|^{1/4}` is `C^{0,1/4}`.** -/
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

/-- **The composite `|x|^{1/4}` is not `C^{0,γ}`** at `0` for `1/4 < γ ≤ 1`: the exponent `ab` of
the composition of `C^{0,a}` and `C^{0,b}` maps is attained (here `a = b = 1/2`). -/
theorem not_contMDiffHolderAt_absRpow_comp_sqrtCircle_zero {γ : ℝ≥0} (hγ : 1 / 4 < γ)
    (hγ1 : γ ≤ 1) :
    ¬ ContMDiffHolderAt 𝓘(ℝ) 𝓘(ℝ) 0 γ (absRpow p 0 (1 / 2) ∘ sqrtCircle p) 0 :=
  not_contMDiffHolderAt_zero_of_eventuallyEq_abs_rpow (by norm_num) hγ hγ1
    absRpow_comp_sqrtCircle_comp_coe_eventuallyEq

end TauCeti.Examples.HolderCircle
