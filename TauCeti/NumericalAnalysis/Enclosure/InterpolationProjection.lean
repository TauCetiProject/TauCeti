/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.D1p0.W1p
public import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
public import TauCeti.NumericalAnalysis.LinearSplineCollocation
import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Order.Interval.Set.Subdivision

/-!
# Piecewise linear interpolation is the `H¹₀`-projection

Let `a = t₀ < t₁ < ⋯ < t_N = b` be a mesh of `[a, b]`. A class of `W^{1,p}(a, b)` is *piecewise
linear* on the mesh when its continuous representative is affine on every cell `[tᵢ, tᵢ₊₁]`,
equivalently when piecewise linear interpolation `TauCeti.pwLinearInterpolation` fixes it. The
piecewise linear interpolant of a continuous function is Lipschitz, so interpolating the continuous
representative defines a linear interpolation operator `I` on `W^{1,p}(a, b)`.

On each cell the weak derivative of a piecewise linear class `v` is the slope of the cell, and the
integral of `w'` over the cell is the increment of `w`. Hence for every `w ∈ W^{1,q}(a, b)`

`∫_a^b w' v' = ∑ᵢ (w(tᵢ₊₁) - w(tᵢ)) (v(tᵢ₊₁) - v(tᵢ)) / (tᵢ₊₁ - tᵢ)`,

which depends on `w` only through its values at the nodes. The interpolation error `u - I u`
vanishes at every node, so its derivative is `L²`-orthogonal to the derivative of every piecewise
linear class. Since `I u` also has the end values of `u`, it lies in `H¹₀(a, b)` when `u` does.
Together these say that on `H¹₀(a, b)`, with the Dirichlet inner product `⟪u', v'⟫_{L²}` of
`TauCeti.D1p0`, the orthogonal projection onto the continuous piecewise linear functions vanishing
at `a` and `b` is interpolation at the nodes. So an interpolation error bound, such as the
constant `h / π` of `TauCeti.sum_integral_sq_deriv_sub_slope_le`, is a bound for this orthogonal
projection, the form in which the constructive Aubin–Nitsche bounds
`ContinuousLinearMap.norm_map_sub_starProjection_le` consume it.

## Main definitions

* `TauCeti.W1p.pwLinearSubmodule hab t`: the classes of `W^{1,p}(a, b)` that are piecewise linear
  on the mesh `t`.
* `TauCeti.W1p.pwLinearInterpolant hab t`: piecewise linear interpolation of Sobolev classes.
* `TauCeti.D1p0.pwLinearSubmodule hab t`: the gradients of the piecewise linear classes of
  `W^{1,p}_0(a, b)`, a finite-dimensional subspace of `D^{1,p}_0(a, b)`.

## Main results

* `TauCeti.W1p.mem_pwLinearSubmodule_iff_forall_eq`: piecewise linear classes are those whose
  representative is affine on every cell.
* `TauCeti.W1p.gradient_ae_eq_of_mem_pwLinearSubmodule`: on each cell their weak derivative is the
  slope of the cell.
* `TauCeti.W1p.setIntegral_gradient_mul_gradient_of_mem_pwLinearSubmodule`: the Dirichlet form
  against a piecewise linear class.
* `TauCeti.W1p.setIntegral_gradient_sub_pwLinearInterpolant_mul_gradient_eq_zero`: Galerkin
  orthogonality of the interpolation error.
* `TauCeti.W1p.pwLinearInterpolant_sub_mem_w1p0Submodule`: the interpolation error vanishes at
  both ends.
* `TauCeti.W1p0.coe_starProjection_toD1p0L_eq_gradient_pwLinearInterpolant`: interpolation is the
  `H¹₀`-orthogonal projection onto the continuous piecewise linear functions vanishing at `a`
  and `b`.

## References

* M. T. Nakao, M. Plum and Y. Watanabe, *Numerical Verification Methods and Computer-Assisted
  Proofs for Partial Differential Equations*, Springer Series in Computational Mathematics 53,
  Springer, 2019, p. 15.
-/

public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal InnerProductSpace

namespace TauCeti.W1p

variable {a b : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {N : ℕ} {t : Fin (N + 1) → ℝ}

/-- Extension by projection is evaluation at the projected point. -/
private theorem iccExtend_eq_apply_projIcc (hab : a < b) (φ : C(Icc a b, ℝ)) (x : ℝ) :
    IccExtend hab.le φ x = φ (projIcc a b hab.le x) :=
  (rfl)

/-- The piecewise linear interpolant of a continuous function on `[a, b]` is the continuous
representative of a class of `W^{1,p}(a, b)`, for every `1 ≤ p ≤ ∞`: it is Lipschitz. -/
theorem pwLinearInterpolation_mem_range_intervalRepresentativeL (hab : a < b)
    (t : Fin (N + 1) → ℝ) (φ : C(Icc a b, ℝ)) :
    pwLinearInterpolation ℝ hab.le t φ ∈ range (intervalRepresentativeL (p := p) hab) := by
  set g : ℝ → ℝ := fun x ↦ φ (projIcc a b hab.le (t 0)) +
    ∑ i : Fin N, (φ (projIcc a b hab.le (t i.succ)) - φ (projIcc a b hab.le (t i.castSucc))) *
      ramp (t i.castSucc) (t i.succ - t i.castSucc) x
  have hg : ∀ s : Icc a b, pwLinearInterpolation ℝ hab.le t φ s = g s := fun s ↦ by
    simp [g, pwLinearInterpolation_apply]
  -- `g` is a constant plus a finite sum of multiples of ramps, each of them Lipschitz
  have hL : ∀ S : Finset (Fin N), ∃ K, LipschitzWith K fun x ↦ ∑ i ∈ S,
      (φ (projIcc a b hab.le (t i.succ)) - φ (projIcc a b hab.le (t i.castSucc))) *
        ramp (t i.castSucc) (t i.succ - t i.castSucc) x := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨0, by simp [LipschitzWith.const (0 : ℝ)]⟩
    | insert i S hi ih =>
      obtain ⟨K, hK⟩ := ih
      set c := φ (projIcc a b hab.le (t i.succ)) - φ (projIcc a b hab.le (t i.castSucc))
      have h := ((lipschitzWith_smul c).comp
        (lipschitzWith_ramp (t i.castSucc) (t i.succ - t i.castSucc))).add hK
      refine ⟨‖c‖₊ * ‖t i.succ - t i.castSucc‖₊⁻¹ + K, ?_⟩
      convert h using 2 with x
      simp [Finset.sum_insert hi, smul_eq_mul, c]
  obtain ⟨K, hK⟩ := hL Finset.univ
  obtain ⟨u, hu, -⟩ := exists_intervalRepresentativeL_eq_of_lipschitzOnWith (p := p) hab
    (((LipschitzWith.const (φ (projIcc a b hab.le (t 0)))).add hK).lipschitzOnWith
      (s := Icc a b))
  exact ⟨u, ContinuousMap.ext fun s ↦ (hu s).trans (hg s).symm⟩

/-- The classes of `W^{1,p}(a, b)` whose continuous representative is piecewise linear on the mesh
`t`: those fixed by piecewise linear interpolation `TauCeti.pwLinearInterpolation` on `t`. For a
mesh `a = t₀ < ⋯ < t_N = b` these are the classes whose representative is affine on every cell
(`TauCeti.W1p.mem_pwLinearSubmodule_iff_forall_eq`). -/
def pwLinearSubmodule (hab : a < b) (t : Fin (N + 1) → ℝ) :
    Submodule ℝ (W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p) :=
  LinearMap.ker (((pwLinearInterpolation ℝ hab.le t - 1).comp (intervalRepresentativeL hab) :
    W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p →L[ℝ] C(Icc a b, ℝ)) :
      W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p →ₗ[ℝ] C(Icc a b, ℝ))

/-- A class is piecewise linear on the mesh when piecewise linear interpolation fixes its
continuous representative. -/
theorem mem_pwLinearSubmodule (hab : a < b) {u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p} :
    u ∈ pwLinearSubmodule hab t ↔
      pwLinearInterpolation ℝ hab.le t (intervalRepresentativeL hab u) =
        intervalRepresentativeL hab u := by
  simp [pwLinearSubmodule, sub_eq_zero]

/-- On every cell `[t i.castSucc, t i.succ]` of a strictly increasing mesh, the representative of a
piecewise linear class is the affine function through its values at the two ends of the cell. -/
theorem intervalRepresentativeL_apply_of_mem_pwLinearSubmodule (hab : a < b) (ht : StrictMono t)
    {u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p} (hu : u ∈ pwLinearSubmodule hab t) (i : Fin N)
    (s : Icc a b) (hs₁ : t i.castSucc ≤ s) (hs₂ : (s : ℝ) ≤ t i.succ) :
    intervalRepresentativeL hab u s =
      (t i.succ - s) / (t i.succ - t i.castSucc) *
          IccExtend hab.le (intervalRepresentativeL hab u) (t i.castSucc) +
        (s - t i.castSucc) / (t i.succ - t i.castSucc) *
          IccExtend hab.le (intervalRepresentativeL hab u) (t i.succ) := by
  conv_lhs => rw [← (mem_pwLinearSubmodule hab).1 hu]
  simpa using (isPiecewiseLinearInterpolation_pwLinearInterpolation (𝕜 := ℝ) hab.le ht).apply
    (intervalRepresentativeL hab u) i s hs₁ hs₂

/-- For a mesh `a = t₀ < ⋯ < t_N = b`, a class is piecewise linear on the mesh exactly when its
continuous representative is affine on every cell. -/
theorem mem_pwLinearSubmodule_iff_forall_eq (hab : a < b) (ht : StrictMono t) (ht0 : t 0 = a)
    (ht1 : t (Fin.last N) = b) {u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p} :
    u ∈ pwLinearSubmodule hab t ↔ ∀ (i : Fin N) (s : Icc a b), t i.castSucc ≤ s →
      (s : ℝ) ≤ t i.succ → intervalRepresentativeL hab u s =
        (t i.succ - s) / (t i.succ - t i.castSucc) *
            IccExtend hab.le (intervalRepresentativeL hab u) (t i.castSucc) +
          (s - t i.castSucc) / (t i.succ - t i.castSucc) *
            IccExtend hab.le (intervalRepresentativeL hab u) (t i.succ) := by
  refine ⟨fun hu ↦ intervalRepresentativeL_apply_of_mem_pwLinearSubmodule hab ht hu,
    fun h ↦ (mem_pwLinearSubmodule hab).2 (ContinuousMap.ext fun s ↦ ?_)⟩
  obtain ⟨i, hi₁, hi₂⟩ :=
    exists_mem_Icc_castSucc_succ_of_map_zero_of_map_last hab.ne ht0 ht1 s.property
  rw [h i s hi₁ hi₂]
  simpa using (isPiecewiseLinearInterpolation_pwLinearInterpolation (𝕜 := ℝ) hab.le ht).apply
    (intervalRepresentativeL hab u) i s hi₁ hi₂

/-- On every cell of a mesh `a = t₀ < ⋯ < t_N = b`, the weak derivative of a piecewise linear class
is almost everywhere the slope of its representative over the cell. -/
theorem gradient_ae_eq_of_mem_pwLinearSubmodule (hab : a < b) (ht : StrictMono t)
    (ht0 : t 0 = a) (ht1 : t (Fin.last N) = b) {u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p}
    (hu : u ∈ pwLinearSubmodule hab t) (i : Fin N) :
    ∀ᵐ x, x ∈ Ioo (t i.castSucc) (t i.succ) → gradient u x =
      (IccExtend hab.le (intervalRepresentativeL hab u) (t i.succ) -
        IccExtend hab.le (intervalRepresentativeL hab u) (t i.castSucc)) /
          (t i.succ - t i.castSucc) := by
  have hmem := ht.monotone.mem_Icc_of_map_zero_of_map_last ht0 ht1
  filter_upwards [ae_hasDerivAt_intervalRepresentativeL hab u] with x hx hxi
  have hxab : x ∈ Ioo a b := ⟨(hmem _).1.trans_lt hxi.1, hxi.2.trans_le (hmem _).2⟩
  refine (hx (uIoc_of_le hab.le ▸ Ioo_subset_Ioc_self hxab)).unique ?_
  set U₀ := IccExtend hab.le (intervalRepresentativeL hab u) (t i.castSucc)
  set U₁ := IccExtend hab.le (intervalRepresentativeL hab u) (t i.succ)
  set Δ := t i.succ - t i.castSucc
  -- near `x` the representative is the affine interpolant of the cell
  have hA : HasDerivAt (fun y ↦ (t i.succ - y) / Δ * U₀ + (y - t i.castSucc) / Δ * U₁)
      ((U₁ - U₀) / Δ) x := by
    convert ((((hasDerivAt_id x).const_sub (t i.succ)).div_const Δ).mul_const U₀).add
      ((((hasDerivAt_id x).sub_const (t i.castSucc)).div_const Δ).mul_const U₁) using 1
    · ext y
      simp
    · ring
  refine hA.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hxi.1 hxi.2] with y hy
  have hy' : y ∈ Icc a b := ⟨(hmem _).1.trans hy.1.le, hy.2.le.trans (hmem _).2⟩
  rw [projIcc_of_mem hab.le hy',
    intervalRepresentativeL_apply_of_mem_pwLinearSubmodule hab ht hu i ⟨y, hy'⟩ hy.1.le hy.2.le]

/-- **The Dirichlet form against a piecewise linear function.** If `v ∈ W^{1,p}(a, b)` is piecewise
linear on a mesh `a = t₀ < ⋯ < t_N = b`, then for every `w ∈ W^{1,q}(a, b)`,
`∫_a^b w' v' = ∑ᵢ (w(tᵢ₊₁) - w(tᵢ)) (v(tᵢ₊₁) - v(tᵢ)) / (tᵢ₊₁ - tᵢ)`: it depends on `w` only
through its values at the nodes. -/
theorem setIntegral_gradient_mul_gradient_of_mem_pwLinearSubmodule (hab : a < b)
    (ht : StrictMono t) (ht0 : t 0 = a) (ht1 : t (Fin.last N) = b)
    (w : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ q) {v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p}
    (hv : v ∈ pwLinearSubmodule hab t) :
    ∫ x in Ioo a b, gradient w x * gradient v x =
      ∑ i : Fin N, (IccExtend hab.le (intervalRepresentativeL hab w) (t i.succ) -
          IccExtend hab.le (intervalRepresentativeL hab w) (t i.castSucc)) *
        (IccExtend hab.le (intervalRepresentativeL hab v) (t i.succ) -
          IccExtend hab.le (intervalRepresentativeL hab v) (t i.castSucc)) /
            (t i.succ - t i.castSucc) := by
  have hmem := ht.monotone.mem_Icc_of_map_zero_of_map_last ht0 ht1
  -- on each cell the gradient of `v` is the slope of the cell
  have hcell (i : Fin N) : ∀ᵐ x, x ∈ Ioo (t i.castSucc) (t i.succ) →
      gradient w x * gradient v x = gradient w x *
        ((IccExtend hab.le (intervalRepresentativeL hab v) (t i.succ) -
          IccExtend hab.le (intervalRepresentativeL hab v) (t i.castSucc)) /
            (t i.succ - t i.castSucc)) := by
    filter_upwards [gradient_ae_eq_of_mem_pwLinearSubmodule hab ht ht0 ht1 hv i] with x hx hxi
    rw [hx hxi]
  have hle (i : Fin N) : t i.castSucc ≤ t i.succ := ht.monotone i.castSucc_le_succ
  have hint (i : Fin N) : IntervalIntegrable (fun x ↦ gradient w x * gradient v x) volume
      (t i.castSucc) (t i.succ) := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (hle i)]
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le (hle i)).1
      ((intervalIntegrable_gradient w (hmem _) (hmem _)).mul_const _)).congr_fun_ae
        (EventuallyEq.symm ((ae_restrict_iff' measurableSet_Ioo).2 (hcell i)))
  have hsplit := TauCeti.intervalIntegral.sum_integral_adjacent_intervals_fin t hint
  rw [ht0, ht1] at hsplit
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le, ← hsplit]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [intervalIntegral.integral_of_le (hle i), integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_ae measurableSet_Ioo (hcell i), integral_mul_const,
    setIntegral_Ioo_gradient_eq_intervalRepresentativeL_sub hab w (s := ⟨_, hmem _⟩)
      (t := ⟨_, hmem _⟩) (hle i)]
  simp only [IccExtend_of_mem _ _ (hmem _)]
  ring

/-- **Piecewise linear interpolation of a Sobolev class** on the mesh `t`: the class of
`W^{1,p}(a, b)` whose continuous representative is the piecewise linear interpolant
`TauCeti.pwLinearInterpolation` of the representative of `u`
(`TauCeti.W1p.intervalRepresentativeL_pwLinearInterpolant`). -/
def pwLinearInterpolant (hab : a < b) (t : Fin (N + 1) → ℝ) :
    W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p →ₗ[ℝ] W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p :=
  LinearMap.codRestrictOfInjective ((pwLinearInterpolation ℝ hab.le t).toLinearMap ∘ₗ
      (intervalRepresentativeL hab).toLinearMap) (intervalRepresentativeL (p := p) hab).toLinearMap
    (intervalRepresentativeL_injective hab) fun _ ↦ LinearMap.mem_range.2
      (pwLinearInterpolation_mem_range_intervalRepresentativeL hab t _)

/-- The continuous representative of the interpolant of `u` is the piecewise linear interpolant
of the representative of `u`. -/
-- Rewrite before simplification of the open-set coercion inside the Sobolev carrier.
@[simp↓]
theorem intervalRepresentativeL_pwLinearInterpolant (hab : a < b) (t : Fin (N + 1) → ℝ)
    (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p) :
    intervalRepresentativeL hab (pwLinearInterpolant hab t u) =
      pwLinearInterpolation ℝ hab.le t (intervalRepresentativeL hab u) := by
  exact LinearMap.codRestrictOfInjective_comp_apply _ _
    (intervalRepresentativeL_injective (p := p) hab) _ u

/-- The interpolant agrees with `u` at the nodes of the mesh. -/
theorem iccExtend_intervalRepresentativeL_pwLinearInterpolant (hab : a < b) (ht : StrictMono t)
    (ht0 : t 0 = a) (ht1 : t (Fin.last N) = b) (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p)
    (j : Fin (N + 1)) :
    IccExtend hab.le (intervalRepresentativeL hab (pwLinearInterpolant hab t u)) (t j) =
      IccExtend hab.le (intervalRepresentativeL hab u) (t j) := by
  rw [intervalRepresentativeL_pwLinearInterpolant]
  exact (isPiecewiseLinearInterpolation_pwLinearInterpolation hab.le ht).iccExtend_apply_node
    hab ht ht0 ht1 _ j

/-- The interpolant is piecewise linear on the mesh. -/
theorem pwLinearInterpolant_mem_pwLinearSubmodule (hab : a < b) (ht : StrictMono t)
    (ht0 : t 0 = a) (ht1 : t (Fin.last N) = b) (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p) :
    pwLinearInterpolant hab t u ∈ pwLinearSubmodule hab t := by
  rw [mem_pwLinearSubmodule, intervalRepresentativeL_pwLinearInterpolant]
  exact DFunLike.congr_fun ((isPiecewiseLinearInterpolation_pwLinearInterpolation hab.le ht
    ).comp_self hab ht ht0 ht1) _

/-- Interpolation fixes the classes that are piecewise linear on the mesh. -/
theorem pwLinearInterpolant_eq_self_iff (hab : a < b) {u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p} :
    pwLinearInterpolant hab t u = u ↔ u ∈ pwLinearSubmodule hab t := by
  rw [mem_pwLinearSubmodule, ← intervalRepresentativeL_pwLinearInterpolant,
    (intervalRepresentativeL_injective hab).eq_iff]

/-- For finite `p`, the interpolation error `I u - u` of `u ∈ W^{1,p}(a, b)` lies in
`W^{1,p}_0(a, b)`: the interpolant has the same values as `u` at `a` and `b`. -/
theorem pwLinearInterpolant_sub_mem_w1p0Submodule (hp : p ≠ ⊤) (hab : a < b) (ht : StrictMono t)
    (ht0 : t 0 = a) (ht1 : t (Fin.last N) = b) (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p) :
    pwLinearInterpolant hab t u - u ∈ w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ p := by
  rw [← intervalTraceL_eq_iff_sub_mem_w1p0Submodule hp hab, intervalTraceL_apply,
    intervalTraceL_apply]
  have h0 := iccExtend_intervalRepresentativeL_pwLinearInterpolant hab ht ht0 ht1 u 0
  have h1 := iccExtend_intervalRepresentativeL_pwLinearInterpolant hab ht ht0 ht1 u (Fin.last N)
  rw [ht0, IccExtend_left, IccExtend_left] at h0
  rw [ht1, IccExtend_right, IccExtend_right] at h1
  rw [h0, h1]

/-- **Galerkin orthogonality of piecewise linear interpolation.** The derivative of the
interpolation error `u - I u` is `L²`-orthogonal to the derivative of every class that is piecewise
linear on the mesh: `∫_a^b (u - I u)' v' = 0`. -/
theorem setIntegral_gradient_sub_pwLinearInterpolant_mul_gradient_eq_zero (hab : a < b)
    (ht : StrictMono t) (ht0 : t 0 = a) (ht1 : t (Fin.last N) = b)
    (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ q) {v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p}
    (hv : v ∈ pwLinearSubmodule hab t) :
    ∫ x in Ioo a b, gradient (u - pwLinearInterpolant hab t u) x * gradient v x = 0 := by
  rw [setIntegral_gradient_mul_gradient_of_mem_pwLinearSubmodule hab ht ht0 ht1 _ hv]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hnode (j : Fin (N + 1)) :
      IccExtend hab.le (intervalRepresentativeL hab (u - pwLinearInterpolant hab t u)) (t j) =
        0 := by
    have h := iccExtend_intervalRepresentativeL_pwLinearInterpolant hab ht ht0 ht1 u j
    rw [iccExtend_eq_apply_projIcc hab, iccExtend_eq_apply_projIcc hab] at h
    rw [iccExtend_eq_apply_projIcc hab, map_sub, sub_apply, h, sub_self]
  rw [hnode, hnode, sub_self, zero_mul, zero_div]

/-- A class that is piecewise linear on the mesh and vanishes at every node is zero. -/
theorem eq_zero_of_mem_pwLinearSubmodule (hab : a < b) {u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p}
    (hu : u ∈ pwLinearSubmodule hab t)
    (h0 : ∀ j, IccExtend hab.le (intervalRepresentativeL hab u) (t j) = 0) : u = 0 := by
  refine intervalRepresentativeL_injective hab ?_
  rw [map_zero, ← (mem_pwLinearSubmodule hab).1 hu]
  have h0' (j : Fin (N + 1)) : intervalRepresentativeL hab u (projIcc a b hab.le (t j)) = 0 := by
    rw [← iccExtend_eq_apply_projIcc hab]
    exact h0 j
  ext s
  simp [pwLinearInterpolation_apply, h0']

/-- A space mapped injectively into the classes that are piecewise linear on a mesh is
finite-dimensional: a piecewise linear class is determined by its values at the nodes. -/
private theorem finiteDimensional_of_injective_of_mem_pwLinearSubmodule (hab : a < b) {M : Type*}
    [AddCommGroup M] [Module ℝ M] (g : M →ₗ[ℝ] W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p)
    (hg : Function.Injective g) (hgt : ∀ x, g x ∈ pwLinearSubmodule hab t) :
    FiniteDimensional ℝ M := by
  let ev : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p →ₗ[ℝ] Fin (N + 1) → ℝ :=
    LinearMap.pi fun j ↦ (ContinuousMap.evalCLM ℝ (projIcc a b hab.le (t j))).toLinearMap ∘ₗ
      (intervalRepresentativeL hab).toLinearMap
  refine FiniteDimensional.of_injective (ev ∘ₗ g) ((injective_iff_map_eq_zero _).2 fun x hx ↦ ?_)
  refine (injective_iff_map_eq_zero g).1 hg x (eq_zero_of_mem_pwLinearSubmodule hab (hgt x)
    fun j ↦ ?_)
  simpa [ev, iccExtend_eq_apply_projIcc hab] using congr_fun hx j

/-- The classes that are piecewise linear on a mesh form a finite-dimensional space. -/
instance (hab : a < b) (t : Fin (N + 1) → ℝ) :
    FiniteDimensional ℝ (pwLinearSubmodule (p := p) hab t) :=
  finiteDimensional_of_injective_of_mem_pwLinearSubmodule (t := t) hab
    (pwLinearSubmodule hab t).subtype Subtype.val_injective fun x ↦ x.property

end TauCeti.W1p

namespace TauCeti

variable {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {N : ℕ} {t : Fin (N + 1) → ℝ}

/-- The gradients of the classes of `W^{1,p}_0(a, b)` that are piecewise linear on the mesh `t`,
as a subspace of `D^{1,p}_0(a, b)`. For `p = 2` and a mesh from `a` to `b` these are the continuous
piecewise linear functions vanishing at `a` and `b`, recorded by their gradients in the Hilbert
space `D^{1,2}_0(a, b)` with the Dirichlet inner product `⟪u', v'⟫_{L²}`. -/
def D1p0.pwLinearSubmodule (hab : a < b) (t : Fin (N + 1) → ℝ) :
    Submodule ℝ (D1p0 volume (⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) p) :=
  ((W1p.pwLinearSubmodule hab t).comap
    (w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ p).toSubmodule.subtype).map
      (W1p0.toD1p0L (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩) (p := p)).toLinearMap

/-- An element of `D^{1,p}_0(a, b)` lies in the piecewise linear subspace when it is the gradient
of a class of `W^{1,p}_0(a, b)` that is piecewise linear on the mesh. -/
theorem D1p0.mem_pwLinearSubmodule (hab : a < b)
    {g : D1p0 volume (⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) p} :
    g ∈ D1p0.pwLinearSubmodule hab t ↔ ∃ v : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ p,
      (v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p) ∈ W1p.pwLinearSubmodule hab t ∧
        W1p0.toD1p0L v = g := by
  simp [D1p0.pwLinearSubmodule]

/-- The piecewise linear subspace of `D^{1,p}_0(a, b)` is finite-dimensional. -/
instance (hab : a < b) (t : Fin (N + 1) → ℝ) :
    FiniteDimensional ℝ (D1p0.pwLinearSubmodule (p := p) hab t) := by
  have : FiniteDimensional ℝ ((W1p.pwLinearSubmodule (p := p) hab t).comap
      (w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ p).toSubmodule.subtype) :=
    W1p.finiteDimensional_of_injective_of_mem_pwLinearSubmodule (t := t) hab
      ((w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ p).toSubmodule.subtype ∘ₗ Submodule.subtype _)
      (Subtype.val_injective.comp Subtype.val_injective) fun x ↦ x.property
  exact Module.Finite.map _ _

/-- **Interpolation is the `H¹₀`-projection.** Let `a = t₀ < ⋯ < t_N = b` be a mesh of `[a, b]`.
For `u ∈ H¹₀(a, b)`, the orthogonal projection of `u` in `H¹₀(a, b)`, with the Dirichlet inner
product `⟪u', v'⟫_{L²}` (`TauCeti.D1p0`), onto the continuous piecewise linear functions vanishing
at `a` and `b` is the piecewise linear interpolant of `u` at the nodes: its gradient is that of
`TauCeti.W1p.pwLinearInterpolant`. -/
theorem W1p0.coe_starProjection_toD1p0L_eq_gradient_pwLinearInterpolant (hab : a < b)
    (ht : StrictMono t) (ht0 : t 0 = a) (ht1 : t (Fin.last N) = b)
    (u : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    (((D1p0.pwLinearSubmodule hab t).starProjection (W1p0.toD1p0L u) :
      D1p0 volume (⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) 2) : Lp ℝ 2 (volume.restrict (Ioo a b))) =
        W1p.gradient (W1p.pwLinearInterpolant hab t (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)) := by
  have hmem : W1p.pwLinearInterpolant hab t (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) ∈
      w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2 := by
    simpa using add_mem (W1p.pwLinearInterpolant_sub_mem_w1p0Submodule ENNReal.ofNat_ne_top hab
      ht ht0 ht1 (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)) u.property
  let v : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2 := ⟨_, hmem⟩
  have hv : (D1p0.pwLinearSubmodule hab t).starProjection (W1p0.toD1p0L u) = W1p0.toD1p0L v := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ((D1p0.mem_pwLinearSubmodule hab).2
      ⟨v, W1p.pwLinearInterpolant_mem_pwLinearSubmodule hab ht ht0 ht1 _, rfl⟩) fun g hg ↦ ?_
    obtain ⟨w, hw, rfl⟩ := (D1p0.mem_pwLinearSubmodule hab).1 hg
    rw [← map_sub, D1p0.inner_def, W1p0.coe_toD1p0L_apply, W1p0.coe_toD1p0L_apply,
      Submodule.coe_sub, ← W1p.setIntegral_gradient_sub_pwLinearInterpolant_mul_gradient_eq_zero
        hab ht ht0 ht1 (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) hw]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ Real.inner_apply _ _)
  rw [hv, W1p0.coe_toD1p0L_apply]

end TauCeti
