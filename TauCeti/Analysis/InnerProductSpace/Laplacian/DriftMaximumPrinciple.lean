/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import TauCeti.Analysis.InnerProductSpace.Laplacian.WeakMaximumPrinciple

/-!
# The maximum principle for `Δ + b·∇` (a first-order drift term)

`TauCeti.Analysis.InnerProductSpace.Laplacian.WeakMaximumPrinciple` proves the maximum
principle for the bare Laplacian `Δ` (subharmonic functions), and
`TauCeti.Analysis.InnerProductSpace.Laplacian.ZerothOrderMaximumPrinciple` adds a
zeroth-order term `c`. This file supplies the missing first-order (transport/advection)
term: the maximum principle for the second-order elliptic operator

`L u = Δ u + ⟪b, ∇u⟫`

with a bounded drift field `b : E → E`. In Lean the directional derivative `⟪b x, ∇u x⟫`
is spelled `fderiv ℝ u x (b x)`, so the operator value at `x` is `Δ u x + fderiv ℝ u x (b x)`.

The two ingredients, both classical:

* **The strict principle needs no hypothesis on `b`.** At an interior local maximum the
  gradient vanishes (`IsLocalMax.fderiv_eq_zero`), so the drift term `fderiv ℝ u x (b x)`
  drops out and only `Δ u x ≤ 0` survives; a strict sign `0 < Δ u x + fderiv ℝ u x (b x)`
  is therefore impossible there. This is `not_isLocalMax_of_laplacian_add_fderiv_pos`.
* **The weak principle needs a bounded drift** `‖b x‖ ≤ β`. Perturbing by the barrier
  `w = exp (α ⟪u, ·⟫)` for a unit vector `u` and `α = β + 1` gives
  `Δ w + ⟪b, ∇w⟫ = α (α + ⟪u, b⟫) w > 0`, because `⟪u, b x⟫ ≥ -‖b x‖ ≥ -β`; letting the
  perturbation vanish recovers the borderline `0 ≤ Δ u + fderiv ℝ u (b)` case.

The exponential-barrier argument follows the weak maximum principle proof in
Gilbarg--Trudinger, *Elliptic Partial Differential Equations of Second Order*, Chapter 3.

## Main declarations

* `TauCeti.laplacian_exp_inner`: `Δ (exp (α ⟪u, ·⟫)) x = α² ‖u‖² exp (α ⟪u, x⟫)`, the
  exponential barrier's Laplacian.
* `TauCeti.fderiv_exp_inner_apply`, `TauCeti.fderiv_fderiv_exp_inner_apply`: the first and
  second derivatives of the same barrier.
* `TauCeti.gradient_exp_inner`: the gradient of the same barrier.
* `TauCeti.exists_barrier_laplacian_add_fderiv_pos`: a positive `C²` barrier that is a strict
  subsolution of `Δ + b·∇` for every drift vector `‖b‖ ≤ β`.
* `TauCeti.not_isLocalMax_of_laplacian_add_fderiv_pos` /
  `TauCeti.not_isLocalMin_of_laplacian_add_fderiv_neg`: a strict sign of `Δ u + ⟪b, ∇u⟫`
  forbids an interior local extremum, with no hypothesis on `b`.
* `TauCeti.exists_mem_frontier_isMaxOn_of_laplacian_add_fderiv_pos` /
  `TauCeti.exists_mem_frontier_isMinOn_of_laplacian_add_fderiv_neg`: strict boundary
  extremum principles.
* `TauCeti.le_of_laplacian_add_fderiv_nonneg_le_frontier` /
  `TauCeti.ge_of_laplacian_add_fderiv_nonpos_ge_frontier`: the **weak maximum principle**
  for `Δ + b·∇` with bounded drift, in bound form.
* `TauCeti.le_of_laplacian_add_fderiv_nonneg_of_lt_le_frontier`: the same bound when the
  hypotheses on `f` and `b` are only known at the interior points where `f` exceeds the bound.
* `TauCeti.le_of_laplacian_add_fderiv_nonneg_of_lt_le_cylinder`: the bound above a level on the
  cylinder `ℝ × (ℝ ⧸ ℤ)`, read as functions on the complex plane periodic of period `I`, for a
  drift bounded on each band `|ℜ z| ≤ S` and a function bounded on the two ends of the cylinder.
* `TauCeti.le_of_laplacian_nonneg_of_lt_le_cylinder`: its case `b = 0`, for subharmonic functions.
* `TauCeti.exists_mem_frontier_isMaxOn_of_laplacian_add_fderiv_nonneg` /
  `TauCeti.exists_mem_frontier_isMinOn_of_laplacian_add_fderiv_nonpos`: the `∃`-form of the
  weak principle.
-/

public section

noncomputable section

namespace TauCeti

open InnerProductSpace Laplacian Topology RealInnerProductSpace

open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The exponential barrier `y ↦ exp (α ⟪u, y⟫)` has derivative `exp (α ⟪u, x⟫) • (α • ⟪u, ·⟫)`.
This is the shared first-derivative computation feeding both `laplacian_exp_inner` and
`fderiv_exp_inner_apply`. -/
private theorem hasFDerivAt_exp_inner (α : ℝ) (u x : E) :
    HasFDerivAt (fun y : E ↦ Real.exp (α * ⟪u, y⟫))
      (Real.exp (α * ⟪u, x⟫) • (α • innerSL ℝ u)) x := by
  have h1 : HasFDerivAt (fun z : E ↦ (⟪u, z⟫ : ℝ)) (innerSL ℝ u) x := by
    simpa only [coe_innerSL_apply] using (innerSL ℝ u).hasFDerivAt
  have h2 : HasFDerivAt (fun z : E ↦ α * ⟪u, z⟫) (α • innerSL ℝ u) x := h1.const_mul α
  exact (Real.hasDerivAt_exp (α * ⟪u, x⟫)).comp_hasFDerivAt x h2

/-- The exponential barrier `y ↦ exp (α ⟪u, y⟫)` is smooth, being the exponential of a continuous
linear form. -/
theorem contDiff_exp_inner (α : ℝ) (u : E) :
    ContDiff ℝ ∞ fun y : E ↦ Real.exp (α * ⟪u, y⟫) := by
  have hi : ContDiff ℝ ∞ (fun y : E ↦ (⟪u, y⟫ : ℝ)) := by
    simpa only [coe_innerSL_apply] using (innerSL ℝ u).contDiff
  exact (by simpa only [smul_eq_mul] using hi.const_smul α : ContDiff ℝ ∞ _).exp

/-- The directional derivative of the exponential barrier `y ↦ exp (α ⟪u, y⟫)`. -/
@[simp] theorem fderiv_exp_inner_apply (α : ℝ) (u x v : E) :
    fderiv ℝ (fun y : E ↦ Real.exp (α * ⟪u, y⟫)) x v
      = Real.exp (α * ⟪u, x⟫) * (α * ⟪u, v⟫) := by
  rw [(hasFDerivAt_exp_inner α u x).fderiv]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]

/-- The second derivative of the exponential barrier `y ↦ exp (α ⟪u, y⟫)`: it is the rank-one
form `α² ⟪u, v⟫ ⟪u, w⟫` scaled by the barrier itself. -/
@[simp] theorem fderiv_fderiv_exp_inner_apply (α : ℝ) (u x v w : E) :
    fderiv ℝ (fderiv ℝ fun y : E ↦ Real.exp (α * ⟪u, y⟫)) x v w
      = α ^ 2 * ⟪u, v⟫ * ⟪u, w⟫ * Real.exp (α * ⟪u, x⟫) := by
  rw [funext fun y ↦ (hasFDerivAt_exp_inner α u y).fderiv,
    ((hasFDerivAt_exp_inner α u x).smul_const (α • innerSL ℝ u)).fderiv]
  simp only [ContinuousLinearMap.smulRight_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
  ring

/-- The gradient of the exponential barrier `y ↦ exp (α ⟪u, y⟫)` is `α exp (α ⟪u, x⟫) • u`. -/
@[simp] theorem gradient_exp_inner [CompleteSpace E] (α : ℝ) (u x : E) :
    gradient (fun y : E ↦ Real.exp (α * ⟪u, y⟫)) x = (α * Real.exp (α * ⟪u, x⟫)) • u := by
  refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.2 ?_)
  refine (hasFDerivAt_exp_inner α u x).congr_fderiv ?_
  ext v
  rw [toDual_apply_apply, real_inner_smul_left, smul_apply, smul_apply, innerSL_apply_apply,
    smul_eq_mul, smul_eq_mul]
  ring

section FiniteDimensional

variable [FiniteDimensional ℝ E]

/-- **The Laplacian of the exponential barrier.** For a fixed vector `u`, the function
`y ↦ exp (α ⟪u, y⟫)` has Laplacian `α² ‖u‖² exp (α ⟪u, y⟫)`, because it is an exponential of
a linear form: the second directional derivative along an orthonormal basis vector `eᵢ`
contributes `α² ⟪u, eᵢ⟫²`, and these sum to `α² ‖u‖²`. This is the barrier for the weak
maximum principle with drift. -/
@[simp] theorem laplacian_exp_inner (α : ℝ) (u x : E) :
    Δ (fun y : E ↦ Real.exp (α * ⟪u, y⟫)) x
      = α ^ 2 * ‖u‖ ^ 2 * Real.exp (α * ⟪u, x⟫) := by
  set w : E → ℝ := fun y ↦ Real.exp (α * ⟪u, y⟫)
  -- Each diagonal Hessian entry along the standard orthonormal basis.
  have hterm : ∀ i, iteratedFDeriv ℝ 2 w x
      ![(stdOrthonormalBasis ℝ E) i, (stdOrthonormalBasis ℝ E) i]
      = α ^ 2 * ⟪u, (stdOrthonormalBasis ℝ E) i⟫ ^ 2 * Real.exp (α * ⟪u, x⟫) := by
    intro i
    rw [iteratedFDeriv_two_apply, fderiv_fderiv_exp_inner_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis w
    (stdOrthonormalBasis ℝ E)) x]
  calc ∑ i, iteratedFDeriv ℝ 2 w x
        ![(stdOrthonormalBasis ℝ E) i, (stdOrthonormalBasis ℝ E) i]
      = ∑ i, α ^ 2 * ⟪u, (stdOrthonormalBasis ℝ E) i⟫ ^ 2 * Real.exp (α * ⟪u, x⟫) :=
        Finset.sum_congr rfl fun i _ ↦ hterm i
    _ = α ^ 2 * Real.exp (α * ⟪u, x⟫) * ∑ i, ⟪u, (stdOrthonormalBasis ℝ E) i⟫ ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = α ^ 2 * Real.exp (α * ⟪u, x⟫) * ‖u‖ ^ 2 := by
        rw [(stdOrthonormalBasis ℝ E).sum_sq_inner_left u]
    _ = α ^ 2 * ‖u‖ ^ 2 * Real.exp (α * ⟪u, x⟫) := by ring

/-- **Strict interior obstruction.** If `0 < Δ f x + fderiv ℝ f x v` at a point where `f` is
`C²`, then `f` has no local maximum at `x`. The direction `v` is arbitrary: at a local
maximum the derivative `fderiv ℝ f x` vanishes, so the first-order term contributes nothing
and only the Laplacian's nonpositivity survives. -/
theorem not_isLocalMax_of_laplacian_add_fderiv_pos {f : E → ℝ} {x v : E}
    (hf : ContDiffAt ℝ 2 f x) (hpos : 0 < Δ f x + fderiv ℝ f x v) :
    ¬ IsLocalMax f x := by
  intro hmax
  have hlap : Δ f x ≤ 0 := laplacian_nonpos_of_isLocalMax hf hmax
  rw [hmax.fderiv_eq_zero] at hpos
  simp only [zero_apply, add_zero] at hpos
  exact absurd hlap (not_le.2 hpos)

/-- **Strict interior obstruction, minimum form.** If `Δ f x + fderiv ℝ f x v < 0` at a point
where `f` is `C²`, then `f` has no local minimum at `x`. -/
theorem not_isLocalMin_of_laplacian_add_fderiv_neg {f : E → ℝ} {x v : E}
    (hf : ContDiffAt ℝ 2 f x) (hneg : Δ f x + fderiv ℝ f x v < 0) :
    ¬ IsLocalMin f x := by
  intro hmin
  have hlap : 0 ≤ Δ f x := laplacian_nonneg_of_isLocalMin hf hmin
  rw [hmin.fderiv_eq_zero] at hneg
  simp only [zero_apply, add_zero] at hneg
  exact absurd hlap (not_le.2 hneg)

/-- **Strict boundary maximum principle for `Δ + b·∇`.** Let `K` be compact and nonempty. If
`f` is continuous on `K`, is `C²` on `interior K`, and satisfies
`0 < Δ f x + fderiv ℝ f x (b x)` throughout `interior K`, then some maximum point of `f` on
`K` lies on `frontier K`. No hypothesis on the drift field `b` is needed. -/
theorem exists_mem_frontier_isMaxOn_of_laplacian_add_fderiv_pos {K : Set E} (hK : IsCompact K)
    (hne : K.Nonempty) {f : E → ℝ} {b : E → E} (hcont : ContinuousOn f K)
    (hcd : ∀ ⦃x⦄, x ∈ interior K → ContDiffAt ℝ 2 f x)
    (hpos : ∀ ⦃x⦄, x ∈ interior K → 0 < Δ f x + fderiv ℝ f x (b x)) :
    ∃ x ∈ frontier K, IsMaxOn f K x := by
  exact hK.exists_mem_frontier_isMaxOn_of_forall_mem_interior_not_isLocalMax hne hcont
    fun {_} hx ↦ not_isLocalMax_of_laplacian_add_fderiv_pos (hcd hx) (hpos hx)

/-- **Strict boundary minimum principle for `Δ + b·∇`.** The dual of
`exists_mem_frontier_isMaxOn_of_laplacian_add_fderiv_pos`. -/
theorem exists_mem_frontier_isMinOn_of_laplacian_add_fderiv_neg {K : Set E} (hK : IsCompact K)
    (hne : K.Nonempty) {f : E → ℝ} {b : E → E} (hcont : ContinuousOn f K)
    (hcd : ∀ ⦃x⦄, x ∈ interior K → ContDiffAt ℝ 2 f x)
    (hneg : ∀ ⦃x⦄, x ∈ interior K → Δ f x + fderiv ℝ f x (b x) < 0) :
    ∃ x ∈ frontier K, IsMinOn f K x := by
  exact hK.exists_mem_frontier_isMinOn_of_forall_mem_interior_not_isLocalMin hne hcont
    fun {_} hx ↦ not_isLocalMin_of_laplacian_add_fderiv_neg (hcd hx) (hneg hx)

section Nontrivial

variable [Nontrivial E]

omit [Nontrivial E] in
/-- The normalized exponential barrier for a drift bounded by `β` is a strict subsolution of
`Δ + b·∇`. -/
theorem laplacian_add_fderiv_exp_inner_pos_of_norm_le {u b : E} {β : ℝ}
    (hu : ‖u‖ = 1) (hb : ‖b‖ ≤ β) (x : E) :
    0 < Δ (fun y ↦ Real.exp ((β + 1) * ⟪u, y⟫)) x +
      fderiv ℝ (fun y ↦ Real.exp ((β + 1) * ⟪u, y⟫)) x b := by
  have hβ0 : 0 ≤ β := (norm_nonneg b).trans hb
  have hinner : -β ≤ ⟪u, b⟫ := by
    have h := (abs_le.mp (abs_real_inner_le_norm u b)).1
    rw [hu, one_mul] at h
    exact (neg_le_neg hb).trans h
  have hL : Δ (fun y ↦ Real.exp ((β + 1) * ⟪u, y⟫)) x +
      fderiv ℝ (fun y ↦ Real.exp ((β + 1) * ⟪u, y⟫)) x b =
        (β + 1) * (β + 1 + ⟪u, b⟫) * Real.exp ((β + 1) * ⟪u, x⟫) := by
    rw [laplacian_exp_inner, fderiv_exp_inner_apply, hu]
    ring
  rw [hL]
  have : 0 < β + 1 + ⟪u, b⟫ := by linarith
  positivity

/-- **The exponential barrier for a bounded drift.** On a nontrivial space there is a positive `C²`
function `w` that is a strict subsolution of `Δ + b·∇` for every drift vector `b` with
`‖b‖ ≤ β`: namely `w = exp ((β + 1) ⟪u, ·⟫)` for a unit vector `u`
(`TauCeti.laplacian_add_fderiv_exp_inner_pos_of_norm_le`). -/
theorem exists_barrier_laplacian_add_fderiv_pos (β : ℝ) :
    ∃ w : E → ℝ, ContDiff ℝ 2 w ∧ (∀ y, 0 < w y) ∧
      ∀ ⦃b : E⦄, ‖b‖ ≤ β → ∀ y, 0 < Δ w y + fderiv ℝ w y b := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  exact ⟨fun y ↦ Real.exp ((β + 1) * ⟪‖v‖⁻¹ • v, y⟫),
    (contDiff_exp_inner (β + 1) _).of_le (by norm_cast), fun _ ↦ Real.exp_pos _,
    fun _ hb ↦ laplacian_add_fderiv_exp_inner_pos_of_norm_le (norm_smul_inv_norm hv) hb⟩

omit [Nontrivial E] in
/-- The operator `Δ + b·∇` is linear under addition of a constant multiple. -/
theorem laplacian_add_fderiv_add_const_smul (f w : E → ℝ) (b : E) (ε : ℝ) (x : E)
    (hf : ContDiffAt ℝ 2 f x) (hw : ContDiffAt ℝ 2 w x) :
    Δ (fun y ↦ f y + ε • w y) x + fderiv ℝ (fun y ↦ f y + ε • w y) x b =
      (Δ f x + fderiv ℝ f x b) + ε * (Δ w x + fderiv ℝ w x b) := by
  have hfd : DifferentiableAt ℝ f x := hf.differentiableAt (by norm_num)
  have hwd : DifferentiableAt ℝ w x := hw.differentiableAt (by norm_num)
  have hΔ : Δ (fun y ↦ f y + ε • w y) x = Δ f x + ε * Δ w x := by
    have hadd : Δ (fun y ↦ f y + ε • w y) x =
        Δ f x + Δ (fun y ↦ ε • w y) x := hf.laplacian_add (hw.const_smul ε)
    have hsmul : Δ (fun y ↦ ε • w y) x = ε • Δ w x := laplacian_smul ε hw
    rw [hadd, hsmul, smul_eq_mul]
  have hderiv : fderiv ℝ (fun y ↦ f y + ε • w y) x b =
      fderiv ℝ f x b + ε * fderiv ℝ w x b := by
    have hadd : fderiv ℝ (fun y ↦ f y + ε • w y) x =
        fderiv ℝ f x + fderiv ℝ (fun y ↦ ε • w y) x :=
      fderiv_add hfd (hwd.const_smul ε)
    have hsmul : fderiv ℝ (fun y ↦ ε • w y) x = ε • fderiv ℝ w x :=
      fderiv_const_smul hwd ε
    rw [hadd, hsmul]
    simp only [add_apply, smul_apply, smul_eq_mul]
  rw [hΔ, hderiv]
  ring

omit [Nontrivial E] in
/-- **Weak maximum principle via a strict-subsolution barrier.** Let `K` be compact and `f`
continuous on `K` and `C²` on `interior K`. If `f` is a subsolution of `Δ + b·∇` there
(`0 ≤ Δ f + fderiv ℝ f (b)`) that is bounded by `m` on `frontier K`, and `w` is a barrier —
continuous on `K` and a `C²` *strict* subsolution on `interior K` (`0 < Δ w + fderiv ℝ w (b)`) —
then `f ≤ m` throughout `K`. -/
private theorem le_of_strict_subsolution_barrier {K : Set E} (hK : IsCompact K)
    {f w : E → ℝ} {b : E → E} {m : ℝ} (hcont : ContinuousOn f K)
    (hcd : ∀ ⦃x⦄, x ∈ interior K → ContDiffAt ℝ 2 f x)
    (hlap : ∀ ⦃x⦄, x ∈ interior K → 0 ≤ Δ f x + fderiv ℝ f x (b x))
    (hbdry : ∀ ⦃x⦄, x ∈ frontier K → f x ≤ m)
    (hwcont : ContinuousOn w K) (hwcd : ∀ ⦃x⦄, x ∈ interior K → ContDiffAt ℝ 2 w x)
    (hwlap : ∀ ⦃x⦄, x ∈ interior K → 0 < Δ w x + fderiv ℝ w x (b x)) :
    ∀ ⦃x⦄, x ∈ K → f x ≤ m := by
  intro x hxK
  refine (hK.bddAbove_image hwcont).le_of_forall_pos_exists_add_mul_le fun ε hε => ?_
  set g : E → ℝ := fun y ↦ f y + ε • w y with hgdef
  have hgcont : ContinuousOn g K := hcont.add (hwcont.const_smul ε)
  have hgcd : ∀ ⦃y⦄, y ∈ interior K → ContDiffAt ℝ 2 g y :=
    fun y hy ↦ (hcd hy).add ((hwcd hy).const_smul ε)
  -- The perturbed function is a strict subsolution of `Δ + b·∇`.
  have hgpos : ∀ ⦃y⦄, y ∈ interior K → 0 < Δ g y + fderiv ℝ g y (b y) := by
    intro y hy
    rw [hgdef, laplacian_add_fderiv_add_const_smul f w (b y) ε y (hcd hy) (hwcd hy)]
    linarith [mul_pos hε (hwlap hy), hlap hy]
  -- Its maximum over `K` is attained on the frontier.
  obtain ⟨z, hzfr, hzmax⟩ :=
    exists_mem_frontier_isMaxOn_of_laplacian_add_fderiv_pos hK ⟨x, hxK⟩ hgcont hgcd hgpos
  exact ⟨z, hK.isClosed.frontier_subset hzfr,
    by simpa only [hgdef, smul_eq_mul] using isMaxOn_iff.mp hzmax x hxK, hbdry hzfr⟩

/-- **Weak maximum principle for `Δ + b·∇` with bounded drift.**

Let `K` be compact. If `f` is continuous on `K`, is `C²` on `interior K`, the drift field is
bounded there (`‖b x‖ ≤ β`), and `0 ≤ Δ f x + fderiv ℝ f x (b x)` (a subsolution of
`Δ + b·∇`), then any bound `m` that `f` respects on `frontier K` bounds `f` on all of `K`. -/
theorem le_of_laplacian_add_fderiv_nonneg_le_frontier {K : Set E} (hK : IsCompact K)
    {f : E → ℝ} {b : E → E} {β m : ℝ} (hcont : ContinuousOn f K)
    (hcd : ∀ ⦃x⦄, x ∈ interior K → ContDiffAt ℝ 2 f x) (hb : ∀ ⦃x⦄, x ∈ interior K → ‖b x‖ ≤ β)
    (hlap : ∀ ⦃x⦄, x ∈ interior K → 0 ≤ Δ f x + fderiv ℝ f x (b x))
    (hbdry : ∀ ⦃x⦄, x ∈ frontier K → f x ≤ m) :
    ∀ ⦃x⦄, x ∈ K → f x ≤ m := by
  obtain ⟨w, hwCD, -, hw⟩ := exists_barrier_laplacian_add_fderiv_pos (E := E) β
  exact le_of_strict_subsolution_barrier hK hcont hcd hlap hbdry hwCD.continuous.continuousOn
    (fun _ _ ↦ hwCD.contDiffAt) fun y hy ↦ hw (hb hy) y

/-- **Weak minimum principle for `Δ + b·∇` with bounded drift.** The dual of
`le_of_laplacian_add_fderiv_nonneg_le_frontier` for supersolutions
(`Δ f x + fderiv ℝ f x (b x) ≤ 0`). -/
theorem ge_of_laplacian_add_fderiv_nonpos_ge_frontier {K : Set E} (hK : IsCompact K)
    {f : E → ℝ} {b : E → E} {β m : ℝ} (hcont : ContinuousOn f K)
    (hcd : ∀ ⦃x⦄, x ∈ interior K → ContDiffAt ℝ 2 f x) (hb : ∀ ⦃x⦄, x ∈ interior K → ‖b x‖ ≤ β)
    (hlap : ∀ ⦃x⦄, x ∈ interior K → Δ f x + fderiv ℝ f x (b x) ≤ 0)
    (hbdry : ∀ ⦃x⦄, x ∈ frontier K → m ≤ f x) :
    ∀ ⦃x⦄, x ∈ K → m ≤ f x := by
  intro x hxK
  have hle := le_of_laplacian_add_fderiv_nonneg_le_frontier (f := -f) (b := b) (β := β) (m := -m)
    hK hcont.neg (fun y hy ↦ (hcd hy).neg) hb
    (fun y hy ↦ by
      have h1 : Δ (-f) y = -Δ f y := by rw [congrFun laplacian_neg y, Pi.neg_apply]
      have h2 : fderiv ℝ (-f) y (b y) = -fderiv ℝ f y (b y) := by
        rw [fderiv_neg, neg_apply]
      rw [h1, h2]
      linarith [hlap hy])
    (fun y hy ↦ neg_le_neg (hbdry hy)) hxK
  simp only [Pi.neg_apply] at hle
  linarith

/-- **Weak maximum principle for `Δ + b·∇` above a level.** Let `K` be compact and `f` continuous
on `K`, with `f ≤ m` on `frontier K`. If at the interior points of `K` where `f` exceeds `m` the
function `f` is `C²`, the drift is bounded, `‖b x‖ ≤ β`, and `0 ≤ Δ f x + fderiv ℝ f x (b x)`,
then `f ≤ m` on all of `K`. Nothing is assumed at interior points where `f ≤ m`. -/
theorem le_of_laplacian_add_fderiv_nonneg_of_lt_le_frontier {K : Set E} (hK : IsCompact K)
    {f : E → ℝ} {b : E → E} {β m : ℝ} (hcont : ContinuousOn f K)
    (hcd : ∀ ⦃x⦄, x ∈ interior K → m < f x → ContDiffAt ℝ 2 f x)
    (hb : ∀ ⦃x⦄, x ∈ interior K → m < f x → ‖b x‖ ≤ β)
    (hlap : ∀ ⦃x⦄, x ∈ interior K → m < f x → 0 ≤ Δ f x + fderiv ℝ f x (b x))
    (hbdry : ∀ ⦃x⦄, x ∈ frontier K → f x ≤ m) :
    ∀ ⦃x⦄, x ∈ K → f x ≤ m := by
  -- Apply the weak maximum principle to the compact superlevel set `K' = {f ≥ m + ε}`, on whose
  -- interior `f > m`, and on whose frontier `f ≤ m + ε`.
  intro x hx
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set K' := K ∩ f ⁻¹' Set.Ici (m + ε) with hK'
  have hK'c : IsClosed K' := hcont.preimage_isClosed_of_isClosed hK.isClosed isClosed_Ici
  by_cases hxK' : x ∈ K'
  swap
  · simp only [hK', Set.mem_inter_iff, hx, Set.mem_preimage, Set.mem_Ici, true_and,
      not_le] at hxK'
    exact hxK'.le
  -- Interior points of `K'` are interior points of `K` where `f > m`.
  have hint : ∀ ⦃y⦄, y ∈ interior K' → y ∈ interior K ∧ m < f y := fun y hy => by
    have h : m + ε ≤ f y := (interior_subset hy).2
    exact ⟨interior_mono Set.inter_subset_left hy, by linarith⟩
  refine le_of_laplacian_add_fderiv_nonneg_le_frontier
    (hK.of_isClosed_subset hK'c Set.inter_subset_left) (hcont.mono Set.inter_subset_left)
    (fun y hy => hcd (hint hy).1 (hint hy).2) (fun y hy => hb (hint hy).1 (hint hy).2)
    (fun y hy => hlap (hint hy).1 (hint hy).2)
    (fun y hy => le_of_mem_frontier_inter_preimage_Ici hK.isClosed hcont (by linarith) hbdry hy)
    hxK'

/-- **Comparison principle for `Δ + b·∇`.** Two functions acted on by the same bounded drift
are ordered on a compact set if their operator values and frontier values are ordered. -/
theorem le_of_laplacian_add_fderiv_le_laplacian_add_fderiv_of_le_frontier {K : Set E}
    (hK : IsCompact K) {f g : E → ℝ} {b : E → E} {β : ℝ}
    (hfcont : ContinuousOn f K) (hgcont : ContinuousOn g K)
    (hfcd : ∀ ⦃x⦄, x ∈ interior K → ContDiffAt ℝ 2 f x)
    (hgcd : ∀ ⦃x⦄, x ∈ interior K → ContDiffAt ℝ 2 g x) (hb : ∀ ⦃x⦄, x ∈ interior K → ‖b x‖ ≤ β)
    (hL : ∀ ⦃x⦄, x ∈ interior K →
      Δ g x + fderiv ℝ g x (b x) ≤ Δ f x + fderiv ℝ f x (b x))
    (hbdry : ∀ ⦃x⦄, x ∈ frontier K → f x ≤ g x) :
    ∀ ⦃x⦄, x ∈ K → f x ≤ g x := by
  intro x hx
  have h := le_of_laplacian_add_fderiv_nonneg_le_frontier (f := f - g) (b := b) (β := β)
    (m := 0) hK (hfcont.sub hgcont) (fun y hy ↦ (hfcd hy).sub (hgcd hy)) hb
    (fun y hy ↦ by
      have hfd : DifferentiableAt ℝ f y := (hfcd hy).differentiableAt (by norm_num)
      have hgd : DifferentiableAt ℝ g y := (hgcd hy).differentiableAt (by norm_num)
      rw [(hfcd hy).laplacian_sub (hgcd hy), fderiv_sub hfd hgd]
      simp only [sub_apply]
      linarith [hL hy])
    (fun y hy ↦ sub_nonpos.mpr (hbdry hy)) hx
  exact sub_nonpos.mp h

/-- **Uniqueness principle for `Δ + b·∇`.** Functions with equal operator values for the same
bounded drift and equal frontier data agree throughout the compact set. -/
theorem eqOn_of_laplacian_add_fderiv_eq_of_eqOn_frontier {K : Set E} (hK : IsCompact K)
    {f g : E → ℝ} {b : E → E} {β : ℝ} (hfcont : ContinuousOn f K) (hgcont : ContinuousOn g K)
    (hfcd : ∀ ⦃x⦄, x ∈ interior K → ContDiffAt ℝ 2 f x)
    (hgcd : ∀ ⦃x⦄, x ∈ interior K → ContDiffAt ℝ 2 g x) (hb : ∀ ⦃x⦄, x ∈ interior K → ‖b x‖ ≤ β)
    (hL : ∀ ⦃x⦄, x ∈ interior K →
      Δ f x + fderiv ℝ f x (b x) = Δ g x + fderiv ℝ g x (b x))
    (hbdry : Set.EqOn f g (frontier K)) :
    Set.EqOn f g K := by
  intro x hx
  apply le_antisymm
  · exact le_of_laplacian_add_fderiv_le_laplacian_add_fderiv_of_le_frontier hK hfcont hgcont
      hfcd hgcd hb (fun y hy ↦ (hL hy).ge) (fun y hy ↦ (hbdry hy).le) hx
  · exact le_of_laplacian_add_fderiv_le_laplacian_add_fderiv_of_le_frontier hK hgcont hfcont
      hgcd hfcd hb (fun y hy ↦ (hL hy).le) (fun y hy ↦ (hbdry hy).ge) hx

/-- The `∃`-form of the weak maximum principle for `Δ + b·∇`: a subsolution with bounded drift
on a nonempty compact set attains a maximum on the frontier. -/
theorem exists_mem_frontier_isMaxOn_of_laplacian_add_fderiv_nonneg {K : Set E} (hK : IsCompact K)
    (hne : K.Nonempty) {f : E → ℝ} {b : E → E} {β : ℝ} (hcont : ContinuousOn f K)
    (hcd : ∀ ⦃x⦄, x ∈ interior K → ContDiffAt ℝ 2 f x) (hb : ∀ ⦃x⦄, x ∈ interior K → ‖b x‖ ≤ β)
    (hlap : ∀ ⦃x⦄, x ∈ interior K → 0 ≤ Δ f x + fderiv ℝ f x (b x)) :
    ∃ x ∈ frontier K, IsMaxOn f K x := by
  exact hK.exists_mem_frontier_isMaxOn_of_le_frontier hne
    (hcont.mono hK.isClosed.frontier_subset) fun hbdry ↦
    le_of_laplacian_add_fderiv_nonneg_le_frontier hK hcont hcd hb hlap hbdry

/-- The `∃`-form of the weak minimum principle for `Δ + b·∇`: a supersolution with bounded
drift on a nonempty compact set attains a minimum on the frontier. -/
theorem exists_mem_frontier_isMinOn_of_laplacian_add_fderiv_nonpos {K : Set E} (hK : IsCompact K)
    (hne : K.Nonempty) {f : E → ℝ} {b : E → E} {β : ℝ} (hcont : ContinuousOn f K)
    (hcd : ∀ ⦃x⦄, x ∈ interior K → ContDiffAt ℝ 2 f x) (hb : ∀ ⦃x⦄, x ∈ interior K → ‖b x‖ ≤ β)
    (hlap : ∀ ⦃x⦄, x ∈ interior K → Δ f x + fderiv ℝ f x (b x) ≤ 0) :
    ∃ x ∈ frontier K, IsMinOn f K x := by
  obtain ⟨z, hzfr, hzmax⟩ := exists_mem_frontier_isMaxOn_of_laplacian_add_fderiv_nonneg
    hK hne hcont.neg (fun y hy ↦ (hcd hy).neg) hb (fun y hy ↦ by
      rw [congrFun laplacian_neg y, Pi.neg_apply, fderiv_neg, neg_apply]
      linarith [hlap hy])
  refine ⟨z, hzfr, isMinOn_iff.mpr fun y hyK ↦ ?_⟩
  simpa using neg_le_neg (isMaxOn_iff.mp hzmax y hyK)

end Nontrivial

end FiniteDimensional

open Complex in
/-- **The weak maximum principle for `Δ + b·∇` on a cylinder, above a level.** Let `f` be a
continuous function on the complex plane, periodic of period `I`, that is a function on the
cylinder `ℝ × (ℝ ⧸ ℤ)`. Suppose that at the points where `f` exceeds `m` it is `C²` and
`0 ≤ Δ f z + fderiv ℝ f z (b z)`, for a drift `b` which is bounded at these points on each band
`|ℜ z| ≤ S`. If `f ≤ m` on the two ends `|ℜ z| ≥ T` of the cylinder, then `f ≤ m` everywhere.

The proof adds the barrier `ε exp ((β + 1) ℜ w)`, which is constant along the circles of the
cylinder and a strict subsolution of `Δ + b·∇` for every drift of norm at most `β`. -/
theorem le_of_laplacian_add_fderiv_nonneg_of_lt_le_cylinder {f : ℂ → ℝ} {b : ℂ → ℂ} {m T : ℝ}
    (hcont : Continuous f) (hper : Function.Periodic f I)
    (hcd : ∀ ⦃z : ℂ⦄, m < f z → ContDiffAt ℝ 2 f z)
    (hb : ∀ S : ℝ, ∃ β : ℝ, ∀ ⦃z : ℂ⦄, |z.re| ≤ S → m < f z → ‖b z‖ ≤ β)
    (hlap : ∀ ⦃z : ℂ⦄, m < f z → 0 ≤ Δ f z + fderiv ℝ f z (b z))
    (hends : ∀ z : ℂ, T ≤ |z.re| → f z ≤ m) (z : ℂ) : f z ≤ m := by
  by_contra! hz
  set S := max T |z.re|
  obtain ⟨β, hβ⟩ := hb S
  -- The barrier `w = exp ((β + 1) ⟪1, ·⟫) = exp ((β + 1) ℜ ·)` is at most `C` on `|ℜ w| ≤ S`.
  set w : ℂ → ℝ := fun y ↦ Real.exp ((β + 1) * ⟪(1 : ℂ), y⟫)
  have hw (y : ℂ) : w y = Real.exp ((β + 1) * y.re) := by simp [w, Complex.inner]
  set C := Real.exp (|β + 1| * S)
  have hwC (y : ℂ) (hy : |y.re| ≤ S) : w y ≤ C := by
    rw [hw]
    refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hy (abs_nonneg _)
  -- Choose `ε` with `ε C < f z - m`.
  set ε := (f z - m) / (2 * C) with hε_def
  have hC : 0 < C := Real.exp_pos _
  have hε : 0 < ε := div_pos (sub_pos.2 hz) (by positivity)
  have hεC : ε * C < f z - m := by
    rw [hε_def, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [sub_pos.2 hz]
  set g : ℂ → ℝ := fun y ↦ f y + ε • w y
  have hwcd : ContDiff ℝ 2 w := (contDiff_exp_inner (β + 1) (1 : ℂ)).of_le (by norm_cast)
  have hgc : Continuous g := hcont.add (hwcd.continuous.const_smul ε)
  have hgper : Function.Periodic g I := fun y ↦ by simp only [g, hper y, hw, add_re, I_re,
    add_zero]
  -- On the circles `|ℜ y| = S`, `g ≤ m + ε C < f z ≤ g z`, so `g` has a local maximum `z₁` with
  -- `|ℜ z₁| < S` and `g z ≤ g z₁`.
  obtain ⟨z₁, hgz, hz₁S, hloc⟩ := exists_isLocalMax_of_periodic hgc hgper
    (le_max_right T |z.re|) fun y hy ↦ by
      have hf₁ : f y ≤ m := hends y (hy ▸ le_max_left _ _)
      have h₁ : ε * w y ≤ ε * C := mul_le_mul_of_nonneg_left (hwC y hy.le) hε.le
      have h₂ : 0 ≤ ε * w z := mul_nonneg hε.le (Real.exp_pos _).le
      simp only [g, smul_eq_mul]
      linarith
  -- At `z₁` the function `f` exceeds `m`, so `f` is a subsolution there and `g` a strict one.
  have hf₁ : m < f z₁ := by
    have h₁ : ε * w z₁ ≤ ε * C := mul_le_mul_of_nonneg_left (hwC z₁ hz₁S.le) hε.le
    have h₂ : 0 ≤ ε * w z := mul_nonneg hε.le (Real.exp_pos _).le
    simp only [g, smul_eq_mul] at hgz
    linarith
  have hpos : 0 < Δ g z₁ + fderiv ℝ g z₁ (b z₁) := by
    rw [laplacian_add_fderiv_add_const_smul f w (b z₁) ε z₁ (hcd hf₁) hwcd.contDiffAt]
    have hwpos := laplacian_add_fderiv_exp_inner_pos_of_norm_le (u := (1 : ℂ)) (by simp)
      (hβ hz₁S.le hf₁) z₁
    nlinarith [hlap hf₁]
  exact not_isLocalMax_of_laplacian_add_fderiv_pos ((hcd hf₁).add (hwcd.contDiffAt.const_smul ε))
    hpos hloc

open Complex in
/-- **The weak maximum principle on a cylinder, above a level.** Let `f` be a continuous function
on the complex plane, periodic of period `I`, that is a function on the cylinder `ℝ × (ℝ ⧸ ℤ)`, and
let `f` be `C²` and subharmonic at the points where it exceeds `m`. If `f ≤ m` on the two ends
`|ℜ z| ≥ T` of the cylinder, then `f ≤ m` everywhere. Unlike on a strip, no boundary line has to
be controlled. This is the case `b = 0` of
`TauCeti.le_of_laplacian_add_fderiv_nonneg_of_lt_le_cylinder`. -/
theorem le_of_laplacian_nonneg_of_lt_le_cylinder {f : ℂ → ℝ} {m T : ℝ} (hcont : Continuous f)
    (hper : Function.Periodic f I) (hcd : ∀ ⦃z : ℂ⦄, m < f z → ContDiffAt ℝ 2 f z)
    (hlap : ∀ ⦃z : ℂ⦄, m < f z → 0 ≤ Δ f z) (hends : ∀ z : ℂ, T ≤ |z.re| → f z ≤ m) (z : ℂ) :
    f z ≤ m :=
  le_of_laplacian_add_fderiv_nonneg_of_lt_le_cylinder (b := 0) hcont hper hcd
    (fun _ ↦ ⟨0, fun _ _ _ ↦ by simp⟩) (fun _ hz ↦ by simpa using hlap hz) hends z

end TauCeti

end
