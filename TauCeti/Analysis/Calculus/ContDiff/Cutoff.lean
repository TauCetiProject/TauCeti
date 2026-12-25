/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Topology.Algebra.Support
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Normed.Group.Bounded
import TauCeti.Algebra.Order.Ring.Abs

/-!
# Cutting off a map that is smooth on an open set

Multiplying a map `u` that is `C^n` on an open set `W` by a scalar cutoff `g` that is `C^n` near
every point of a set `U` and vanishes near every point of `U` outside `W` gives a map that is
`C^n` on all of `U` (`TauCeti.contDiffOn_smul_of_eventuallyEq_zero`). This is how a map defined
on a punctured domain is extended across a puncture by a cutoff vanishing near it. The same holds
for a map `C^n` only on a set that is not open, on the part of the domain covered by open sets
where the cutoff vanishes or where the map's domain of smoothness is met
(`TauCeti.contDiffOn_smul_of_eqOn_zero`), in particular when the cutoff is smooth on an open set
containing its closed support (`TauCeti.contDiffOn_smul_of_tsupport_subset`), where the product
rule holds at every point (`TauCeti.hasFDerivAt_smul_of_tsupport_subset`). On a space with smooth
bump functions, a map `C^n` on `W ×ˢ univ` agrees near `x₀ ∈ W` in the first coordinate with a map
`C^n` on the whole product (`ContDiffOn.exists_contDiff_eqOn_ball_prod_univ`). Every derivative
within a set vanishes off the closed support of the function
(`TauCeti.iteratedFDerivWithin_of_notMem_tsupport`). Similarly, if
`φ` is nonzero and `C^n` at every point of the closed support of a `C^n` function `χ`, then
`χ / φ` is `C^n` everywhere (`ContDiff.mul_inv_of_forall_notMem_tsupport`).
A real cutoff vanishing near `0` and equal to `1` on `(c, ∞)` has `c > 0`
(`TauCeti.pos_of_cutoff_eventuallyEq_zero_of_eqOn_one`), and in particular `c ≥ 0`
(`TauCeti.nonneg_of_cutoff_eventuallyEq_zero_of_eqOn_one`).

The cutoff perturbation `x ↦ x + χ x • (f x - x)` is `C^n` when `f` is `C^n` near
`tsupport χ`. Its derivative is given by the product rule
(`DifferentiableAt.hasFDerivAt_cutoff_perturbation`), and its derivative error is controlled by the
value and derivative errors of `f`.

For a cut-off in one linear coordinate `ℓ` of norm at most `1`, the straightening
`p ↦ p + (1 - t χ(ℓ p / ε)) (h p - p)` of a map `h` towards the identity has a derivative term of
order `1 / ε`, coming from the derivative of the weight. When `h` moves `p` by at most `κ |ℓ p|`,
as it does when `h` fixes the hyperplane `ℓ = 0` and has derivative within `κ` of the identity,
this term is at most `κ |u χ'(u)|` with `u = ℓ p / ε`, bounded independently of `ε`. So the
derivative of the straightening is within `κ (1 + B)` of the identity, where `B` bounds
`|u χ'(u)|` (`TauCeti.norm_fderiv_cutoff_perturbation_comp_div_sub_id_le`). When `κ ≤ 1`, moving
`p` by `w (h p - p)` with `|w| ≤ 1` at most doubles `|ℓ p|`
(`TauCeti.abs_apply_add_smul_le_two_mul`).

A `C¹` profile `χ : ℝ → ℝ` with compact support has `|u| |χ'(u)|` bounded and vanishes outside an
interval `(-R, R)` (`TauCeti.exists_abs_mul_abs_deriv_le_and_eq_zero_of_le_abs`), and a profile
vanishing outside `(-R, R)` vanishes at `x / ε` once `R ε ≤ |x|`
(`TauCeti.comp_div_eq_zero_of_mul_le_abs`).

## References

* [lean-eval-submissions](https://github.com/frenzymath/lean-eval-submissions).
* [PoincareConjecture](https://github.com/frenzymath/PoincareConjecture).
-/

public section

open Set Filter
open scoped Topology

namespace TauCeti

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {n : WithTop ℕ∞}

/-- Multiplying a map that is `C^n` on an open set `W` by a cutoff that is `C^n` at every point of
a set `U` and vanishes near every point of `U` outside `W` gives a map that is `C^n` on `U`. -/
theorem contDiffOn_smul_of_eventuallyEq_zero {U W : Set E} (hW : IsOpen W) {g : E → 𝕜}
    {u : E → F} (hg : ∀ z ∈ U, ContDiffAt 𝕜 n g z) (hu : ContDiffOn 𝕜 n u W)
    (h : ∀ z ∈ U, z ∉ W → g =ᶠ[𝓝 z] fun _ ↦ 0) :
    ContDiffOn 𝕜 n (fun z ↦ g z • u z) U := by
  intro z hz
  by_cases hzW : z ∈ W
  · exact ((hg z hz).smul (hu.contDiffAt (hW.mem_nhds hzW))).contDiffWithinAt
  · refine (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_ |>.contDiffWithinAt
    filter_upwards [h z hz hzW] with z' hz'
    rw [hz', zero_smul]

/-- A cut-off map `χ • f` is `C^n` on `t` if `t` is covered by an open set `U` on which the cutoff
`χ` vanishes and an open set `V` on which `χ` is `C^n` and whose trace on `t` lies in a set on
which `f` is `C^n`. Unlike `TauCeti.contDiffOn_smul_of_eventuallyEq_zero`, `f` need only be `C^n`
on a set that is not open, such as a closed slab. -/
theorem contDiffOn_smul_of_eqOn_zero {χ : E → 𝕜} {f : E → F} {s t U V : Set E}
    (hχ : ContDiffOn 𝕜 n χ V) (hf : ContDiffOn 𝕜 n f s) (hU : IsOpen U) (hV : IsOpen V)
    (hχU : Set.EqOn χ 0 U) (htV : t ∩ V ⊆ s) (ht : t ⊆ U ∪ V) :
    ContDiffOn 𝕜 n (fun z ↦ χ z • f z) t := by
  refine contDiffOn_of_locally_contDiffOn fun z hz ↦ (ht hz).elim (fun hzU ↦ ?_) fun hzV ↦ ?_
  · refine ⟨U, hU, hzU, (contDiffOn_const (c := (0 : F))).congr fun w hw ↦ ?_⟩
    rw [hχU hw.2, Pi.zero_apply, zero_smul]
  · exact ⟨V, hV, hzV, (hχ.mono Set.inter_subset_right).smul (hf.mono htV)⟩

/-- A cut-off map `χ • f` is `C^n` on `t` when the cutoff is `C^n` on an open set `U` containing
its closed support and `f` is `C^n` on `t ∩ U`. -/
theorem contDiffOn_smul_of_tsupport_subset {χ : E → 𝕜} {f : E → F} {t U : Set E}
    (hχ : ContDiffOn 𝕜 n χ U) (hf : ContDiffOn 𝕜 n f (t ∩ U)) (hU : IsOpen U)
    (hχU : tsupport χ ⊆ U) : ContDiffOn 𝕜 n (fun z ↦ χ z • f z) t :=
  contDiffOn_smul_of_eqOn_zero hχ hf (isClosed_tsupport χ).isOpen_compl hU
    (fun _ hz ↦ image_eq_zero_of_notMem_tsupport hz) subset_rfl
    fun z _ ↦ (em (z ∈ tsupport χ)).elim (fun h ↦ Or.inr (hχU h)) Or.inl

/-- **The product rule for a cutoff.** If `χ` is differentiable at `z` and its closed support lies
in an open set `U`, and `f` is differentiable on `t ∩ U` for an open set `t ∋ z`, then `χ • f` has
the derivative given by the product rule at `z`. Off `U`, both sides vanish. -/
theorem hasFDerivAt_smul_of_tsupport_subset {χ : E → 𝕜} {f : E → F} {t U : Set E} {z : E}
    (hχ : DifferentiableAt 𝕜 χ z) (hf : DifferentiableOn 𝕜 f (t ∩ U)) (ht : IsOpen t)
    (hU : IsOpen U) (hχU : tsupport χ ⊆ U) (hz : z ∈ t) :
    HasFDerivAt (fun x ↦ χ x • f x) (χ z • fderiv 𝕜 f z + (fderiv 𝕜 χ z).smulRight (f z)) z := by
  by_cases hzU : z ∈ U
  · exact hχ.hasFDerivAt.smul
      (hf.differentiableAt ((ht.inter hU).mem_nhds ⟨hz, hzU⟩)).hasFDerivAt
  · have h0 : χ =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.1 fun h ↦ hzU (hχU h)
    rw [h0.fderiv_eq, h0.eq_of_nhds]
    simpa using (hasFDerivAt_const (0 : F) z).congr_of_eventuallyEq
      (h0.mono fun x hx ↦ by simp [hx])

section BumpCutoff

open Metric

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [HasContDiffBump E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A map `f` on `E × G` which is `C^n` on `W ×ˢ univ`, for an open set `W` of a space with smooth
bump functions, agrees on `ball x₀ r ×ˢ univ`, for some ball around a given point `x₀` of `W`, with
a map which is `C^n` on the whole product: multiply `f` by a smooth bump function of the first
coordinate. -/
theorem _root_.ContDiffOn.exists_contDiff_eqOn_ball_prod_univ {n : ℕ∞} {f : E × G → F}
    {W : Set E} (hf : ContDiffOn ℝ n f (W ×ˢ univ)) (hW : IsOpen W) {x₀ : E} (hx₀ : x₀ ∈ W) :
    ∃ r > 0, ball x₀ r ⊆ W ∧ ∃ g : E × G → F, ContDiff ℝ n g ∧ EqOn g f (ball x₀ r ×ˢ univ) := by
  obtain ⟨r, hr, hrW⟩ := Metric.isOpen_iff.1 hW x₀ hx₀
  let χ : ContDiffBump x₀ := ⟨r / 2, 3 * r / 4, by positivity, by linarith⟩
  have hχW : closedBall x₀ χ.rOut ⊆ W :=
    (closedBall_subset_ball (by simp only [χ]; linarith)).trans hrW
  refine ⟨χ.rIn, χ.rIn_pos, ball_subset_closedBall.trans
    ((closedBall_subset_closedBall χ.rIn_lt_rOut.le).trans hχW), fun z ↦ χ z.1 • f z,
    contDiffOn_univ.1 (contDiffOn_smul_of_eventuallyEq_zero (g := fun z : E × G ↦ χ z.1)
      (hW.prod isOpen_univ) (fun z _ ↦ (χ.contDiff.comp contDiff_fst).contDiffAt) hf
      fun z _ hz ↦ ?_),
    fun z hz ↦ by simp [χ.one_of_mem_closedBall (ball_subset_closedBall hz.1)]⟩
  -- Away from `W`, the bump function vanishes on a neighbourhood.
  have hz' : z.1 ∉ closedBall x₀ χ.rOut := fun h ↦ hz ⟨hχW h, mem_univ _⟩
  filter_upwards [(isClosed_closedBall.isOpen_compl.preimage continuous_fst).mem_nhds hz']
    with z' hz''
  exact Function.notMem_support.1 fun h ↦ hz'' (ball_subset_closedBall (χ.support_eq ▸ h))

end BumpCutoff

/-- Every derivative within a set vanishes off the closed support of the function. -/
theorem iteratedFDerivWithin_of_notMem_tsupport {f : E → F} {s : Set E} {x : E}
    (hx : x ∉ tsupport f) (m : ℕ) : iteratedFDerivWithin 𝕜 m f s x = 0 := by
  have hf : f =ᶠ[𝓝[s] x] fun _ ↦ 0 :=
    (notMem_tsupport_iff_eventuallyEq.1 hx).filter_mono nhdsWithin_le_nhds
  rw [hf.iteratedFDerivWithin_eq (image_eq_zero_of_notMem_tsupport hx) m]
  simp

/-- **Smooth quotients.** If `φ` is nonzero and `C^n` at each point of the closed support of
`χ`, then `χ / φ` is as smooth as `χ`. Outside that support the quotient vanishes locally. -/
theorem _root_.ContDiff.mul_inv_of_forall_notMem_tsupport {𝕜' : Type*} [NormedField 𝕜']
    [NormedAlgebra 𝕜 𝕜'] {χ φ : E → 𝕜'} (hχ : ContDiff 𝕜 n χ)
    (hφ : ∀ y ∈ tsupport χ, ContDiffAt 𝕜 n φ y)
    (h : ∀ y, φ y = 0 → y ∉ tsupport χ) : ContDiff 𝕜 n fun y ↦ χ y * (φ y)⁻¹ := by
  refine contDiff_iff_contDiffAt.2 fun y ↦ ?_
  by_cases hy : y ∈ tsupport χ
  · exact hχ.contDiffAt.mul ((hφ y hy).inv fun he ↦ h y he hy)
  · refine (contDiffAt_const (c := (0 : 𝕜'))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hy] with z hz
    simp [hz]

/-- A cutoff vanishing near `0` and equal to `1` on `(c, ∞)` has `c ≥ 0`. -/
theorem nonneg_of_cutoff_eventuallyEq_zero_of_eqOn_one {χ : ℝ → ℝ} {c : ℝ}
    (hχ₀ : χ =ᶠ[𝓝 0] 0) (hχc : Set.EqOn χ 1 (Set.Ioi c)) : 0 ≤ c := by
  by_contra h
  have h₁ := hχc (show (0 : ℝ) ∈ Set.Ioi c from not_le.1 h)
  rw [hχ₀.eq_of_nhds] at h₁
  exact zero_ne_one h₁

/-- A cutoff vanishing near `0` and equal to `1` on `(c, ∞)` has `c > 0`. -/
theorem pos_of_cutoff_eventuallyEq_zero_of_eqOn_one {χ : ℝ → ℝ} {c : ℝ}
    (hχ₀ : χ =ᶠ[𝓝 0] 0) (hχc : Set.EqOn χ 1 (Set.Ioi c)) : 0 < c := by
  refine (nonneg_of_cutoff_eventuallyEq_zero_of_eqOn_one hχ₀ hχc).lt_of_ne fun h ↦ ?_
  subst h
  obtain ⟨t, ht, ht₀⟩ := ((hχ₀.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  exact zero_ne_one (ht.symm.trans (hχc ht₀))

section Perturbation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A `C^n` scalar cutoff turns a map that is `C^n` near its closed support into a globally
`C^n` perturbation of the identity. -/
theorem _root_.ContDiff.contDiff_cutoff_perturbation_of_contDiffAt
    {χ : E → ℝ} (hχ : ContDiff ℝ n χ) {f : E → E}
    (hf : ∀ x ∈ tsupport χ, ContDiffAt ℝ n f x) :
    ContDiff ℝ n (fun x ↦ x + χ x • (f x - x)) := by
  refine contDiff_id.add (contDiff_iff_contDiffAt.mpr fun x ↦ ?_)
  by_cases hx : x ∈ tsupport χ
  · exact hχ.contDiffAt.smul ((hf x hx).sub contDiffAt_id)
  · refine (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    simp only [Pi.zero_apply] at hy
    simp only [hy, zero_smul]

/-- Outside the closed support of the cutoff, the derivative of its perturbation is the identity. -/
theorem fderiv_cutoff_perturbation_eq_id_of_notMem_tsupport
    {χ : E → ℝ} {f : E → E} {x : E} (hx : x ∉ tsupport χ) :
    fderiv ℝ (fun y ↦ y + χ y • (f y - y)) x = ContinuousLinearMap.id ℝ E := by
  have heq : (fun y ↦ y + χ y • (f y - y)) =ᶠ[𝓝 x] id := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    simp only [Pi.zero_apply] at hy
    simp only [hy, zero_smul, add_zero, id_eq]
  rw [heq.fderiv_eq, fderiv_id]

/-- The derivative of the cutoff perturbation `y ↦ y + χ y • (f y - y)`, by the product rule. -/
theorem _root_.DifferentiableAt.hasFDerivAt_cutoff_perturbation
    {χ : E → ℝ} {f : E → E} {x : E}
    (hχ : DifferentiableAt ℝ χ x) (hf : DifferentiableAt ℝ f x) :
    HasFDerivAt (fun y ↦ y + χ y • (f y - y)) (ContinuousLinearMap.id ℝ E +
      (χ x • (fderiv ℝ f x - ContinuousLinearMap.id ℝ E) +
        (fderiv ℝ χ x).smulRight (f x - x))) x :=
  (hasFDerivAt_id x).fun_add
    (hχ.hasFDerivAt.fun_smul (hf.hasFDerivAt.fun_sub (hasFDerivAt_id x)))

/-- Product-rule bound for the derivative error of a cutoff perturbation, in terms of the value and
derivative errors of the local map. -/
theorem _root_.DifferentiableAt.norm_fderiv_cutoff_perturbation_sub_id_le
    {χ : E → ℝ} {f : E → E} {x : E}
    (hχ : DifferentiableAt ℝ χ x) (hf : DifferentiableAt ℝ f x) :
    ‖fderiv ℝ (fun y ↦ y + χ y • (f y - y)) x - ContinuousLinearMap.id ℝ E‖ ≤
      ‖χ x‖ * ‖fderiv ℝ f x - ContinuousLinearMap.id ℝ E‖ +
        ‖fderiv ℝ χ x‖ * ‖f x - x‖ := by
  rw [(hχ.hasFDerivAt_cutoff_perturbation hf).fderiv, add_sub_cancel_left]
  exact (norm_add_le _ _).trans_eq (by rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply])

/-- Cutoff derivative error from bounds for the cutoff and the two local errors. -/
theorem _root_.DifferentiableAt.norm_fderiv_cutoff_perturbation_sub_id_le_of_bounds
    {χ : E → ℝ} {f : E → E} {x : E} {B₀ B₁ ε : ℝ}
    (hχ : DifferentiableAt ℝ χ x) (hf : DifferentiableAt ℝ f x)
    (h₀ : ‖χ x‖ ≤ B₀) (h₁ : ‖fderiv ℝ χ x‖ ≤ B₁)
    (hf₀ : ‖f x - x‖ ≤ ε) (hf₁ : ‖fderiv ℝ f x - ContinuousLinearMap.id ℝ E‖ ≤ ε) :
    ‖fderiv ℝ (fun y ↦ y + χ y • (f y - y)) x - ContinuousLinearMap.id ℝ E‖ ≤
      (B₀ + B₁) * ε := by
  calc
    _ ≤ ‖χ x‖ * ‖fderiv ℝ f x - ContinuousLinearMap.id ℝ E‖ +
        ‖fderiv ℝ χ x‖ * ‖f x - x‖ :=
      hχ.norm_fderiv_cutoff_perturbation_sub_id_le hf
    _ ≤ B₀ * ε + B₁ * ε := add_le_add
      (mul_le_mul h₀ hf₁ (norm_nonneg _) ((norm_nonneg _).trans h₀))
      (mul_le_mul h₁ hf₀ (norm_nonneg _) ((norm_nonneg _).trans h₁))
    _ = _ := (add_mul _ _ _).symm

/-- **The derivative of a straightening with a cut-off in one coordinate.** Let `ℓ` be a linear
coordinate of norm at most `1`, and at a point `p` let the derivative of `h` be within `κ` of the
identity and the displacement `h p - p` be at most `κ |ℓ p|`. If the profile takes a value in
`[0, 1]` at `u = ℓ p / ε`, with `|u| |χ'(u)| ≤ B`, and `t ∈ [0, 1]`, then the derivative of
`q ↦ q + (1 - t χ(ℓ q / ε)) (h q - q)` at `p` is within `κ (1 + B)` of the identity. The factor
`1 / ε` of the derivative of the weight is compensated by the bound on the displacement. -/
theorem norm_fderiv_cutoff_perturbation_comp_div_sub_id_le {h : E → E} {χ : ℝ → ℝ}
    {ℓ : E →L[ℝ] ℝ} {ε t B κ : ℝ} {p : E} (hh : DifferentiableAt ℝ h p)
    (hχ : DifferentiableAt ℝ χ (ℓ p / ε)) (hℓ : ‖ℓ‖ ≤ 1) (hχ01 : χ (ℓ p / ε) ∈ Icc (0 : ℝ) 1)
    (hB : |ℓ p / ε| * |deriv χ (ℓ p / ε)| ≤ B) (ht : t ∈ Icc (0 : ℝ) 1)
    (hκ : ‖fderiv ℝ h p - ContinuousLinearMap.id ℝ E‖ ≤ κ) (hdisp : ‖h p - p‖ ≤ κ * |ℓ p|) :
    ‖fderiv ℝ (fun q ↦ q + (1 - t * χ (ℓ q / ε)) • (h q - q)) p -
      ContinuousLinearMap.id ℝ E‖ ≤ κ * (1 + B) := by
  have h₁ : HasFDerivAt (fun q ↦ ℓ q / ε) (ε⁻¹ • ℓ) p :=
    (ℓ.hasFDerivAt.mul_const ε⁻¹).congr_of_eventuallyEq
      (Eventually.of_forall fun q ↦ div_eq_mul_inv _ _)
  have hw := ((hχ.hasDerivAt.comp_hasFDerivAt p h₁).const_mul t).const_sub 1
  have hbound := hw.differentiableAt.norm_fderiv_cutoff_perturbation_sub_id_le hh
  rw [hw.fderiv] at hbound
  refine hbound.trans ?_
  have hκ0 : 0 ≤ κ := (norm_nonneg _).trans hκ
  have ht1 : |t| ≤ 1 := by rw [abs_of_nonneg ht.1]; exact ht.2
  have hdw : ‖-(t • deriv χ (ℓ p / ε) • ε⁻¹ • ℓ)‖ * |ℓ p| ≤ B := by
    calc ‖-(t • deriv χ (ℓ p / ε) • ε⁻¹ • ℓ)‖ * |ℓ p|
        = |t| * (|ℓ p / ε| * |deriv χ (ℓ p / ε)|) * ‖ℓ‖ := by
          rw [norm_neg, norm_smul, norm_smul, norm_smul, abs_div]
          simp only [Real.norm_eq_abs, abs_inv]
          ring
      _ ≤ 1 * B * 1 := by
          have hB0 : 0 ≤ B := (by positivity : (0 : ℝ) ≤ _).trans hB
          gcongr
      _ = B := by ring
  calc ‖1 - t * χ (ℓ p / ε)‖ * ‖fderiv ℝ h p - ContinuousLinearMap.id ℝ E‖ +
        ‖-(t • deriv χ (ℓ p / ε) • ε⁻¹ • ℓ)‖ * ‖h p - p‖
      ≤ 1 * κ + ‖-(t • deriv χ (ℓ p / ε) • ε⁻¹ • ℓ)‖ * (κ * |ℓ p|) := by
        gcongr
        exact abs_one_sub_mul_le_one ht hχ01
    _ = κ + κ * (‖-(t • deriv χ (ℓ p / ε) • ε⁻¹ • ℓ)‖ * |ℓ p|) := by ring
    _ ≤ κ * (1 + B) := by nlinarith

/-- **Coordinates of a small displacement.** For a linear coordinate `ℓ` of norm at most `1`,
moving `p` by `w v` with `|w| ≤ 1` and `‖v‖ ≤ |ℓ p|` at most doubles `|ℓ p|`. -/
theorem abs_apply_add_smul_le_two_mul {ℓ : E →L[ℝ] ℝ} (hℓ : ‖ℓ‖ ≤ 1) {w : ℝ} (hw : |w| ≤ 1)
    {p v : E} (hv : ‖v‖ ≤ |ℓ p|) : |ℓ (p + w • v)| ≤ 2 * |ℓ p| := by
  have hℓv : |ℓ v| ≤ |ℓ p| :=
    calc |ℓ v| = ‖ℓ v‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖ℓ‖ * ‖v‖ := ℓ.le_opNorm v
      _ ≤ 1 * |ℓ p| := by gcongr
      _ = |ℓ p| := one_mul _
  calc |ℓ (p + w • v)| = |ℓ p + w * ℓ v| := by rw [map_add, map_smul, smul_eq_mul]
    _ ≤ |ℓ p| + |w| * |ℓ v| := (abs_add_le _ _).trans_eq (by rw [abs_mul])
    _ ≤ |ℓ p| + 1 * |ℓ p| := by gcongr
    _ = 2 * |ℓ p| := by ring

end Perturbation

/-- A `C¹` profile with compact support has `|u| |χ'(u)|` bounded and vanishes outside an
interval `(-R, R)`. -/
theorem exists_abs_mul_abs_deriv_le_and_eq_zero_of_le_abs {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ) :
    ∃ B R : ℝ, 0 ≤ B ∧ 0 < R ∧ (∀ u, |u| * |deriv χ u| ≤ B) ∧ ∀ u, R ≤ |u| → χ u = 0 := by
  obtain ⟨B, hB⟩ :=
    (continuous_id.mul (hχ.continuous_deriv le_rfl)).bounded_above_of_compact_support
      hχc.deriv.mul_left
  obtain ⟨R₀, hR₀⟩ := hχc.isCompact.isBounded.subset_closedBall 0
  refine ⟨B, max R₀ 0 + 1, (norm_nonneg _).trans (hB 0), by positivity,
    fun u ↦ by simpa [abs_mul] using hB u, fun u hu ↦ image_eq_zero_of_notMem_tsupport fun hu' ↦ ?_⟩
  have := hR₀ hu'
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at this
  linarith [le_max_left R₀ 0]

/-- A profile vanishing outside `(-R, R)` vanishes at `x / ε`, `ε > 0`, once `R ε ≤ |x|`. -/
theorem comp_div_eq_zero_of_mul_le_abs {χ : ℝ → ℝ} {R ε x : ℝ} (hχR : ∀ u, R ≤ |u| → χ u = 0)
    (hε : 0 < ε) (hx : R * ε ≤ |x|) : χ (x / ε) = 0 :=
  hχR _ (by rwa [abs_div, abs_of_pos hε, le_div_iff₀ hε])

end TauCeti
