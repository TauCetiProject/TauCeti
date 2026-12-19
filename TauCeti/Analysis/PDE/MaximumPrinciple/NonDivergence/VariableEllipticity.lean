/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.MaximumPrinciple.NonDivergence.Basic
import TauCeti.Analysis.PDE.MaximumPrinciple.HopfLemma
import TauCeti.Topology.Frontier

/-!
# Maximum principles with a variable ellipticity function

Let `K` be a compact subset of `ℝⁿ = EuclideanSpace ℝ ι`. On the interior of `K` consider the
operator in non-divergence form

`L u = ∑ᵢⱼ aⁱʲ ∂ᵢ∂ⱼu + bⁱ ∂ᵢu`

with zeroth-order coefficient `c`, where `a` is elliptic with respect to a positive function `λ`,

`λ(x) ‖ξ‖² ≤ ξᵀ a(x) ξ`,

and the drift satisfies the structural condition `‖b(x)‖ ≤ β λ(x)`, that is, `|b| / λ` is bounded.
This is the setting of Gilbarg–Trudinger's weak maximum principle (Theorem 3.1), in which `λ` is
the smallest eigenvalue of the symmetric part of `a`. Nothing bounds `λ` away from zero: the
operator may degenerate towards `frontier K`, and `a` and `b` may be unbounded, as long as `b` is
controlled by `λ`. For a constant `λ` these are the principles of
`TauCeti.Analysis.PDE.MaximumPrinciple.NonDivergence.Basic`, with `β` there equal to `β λ` here.

This file proves:

* **the weak maximum principle** for `c = 0`
  (`TauCeti.PDE.le_of_sum_mul_fderiv_fderiv_add_fderiv_nonneg_le_frontier`, Gilbarg–Trudinger,
  Theorem 3.1): if `0 ≤ L f` in the interior of `K`, then every bound for `f` on `frontier K`
  bounds `f` on `K`;
* **the weak maximum principle** for `c ≥ 0`, with the subsolution condition written `c f ≤ L f`
  (`TauCeti.PDE.le_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv_le_frontier_of_norm_le_mul`,
  Gilbarg–Trudinger, Corollary 3.2, whose sign convention for `c` is the opposite one): every
  nonnegative bound for `f` on `frontier K` bounds `f` on `K`;
* **the comparison principle** and **uniqueness for the Dirichlet problem** for
  `L u - c u` (Gilbarg–Trudinger, Corollary 3.3);
* the same four principles in Gilbarg–Trudinger's form, on a bounded open set `Ω` for
  `f ∈ C²(Ω) ∩ C⁰(closure Ω)`, with every hypothesis imposed on `Ω` only and the boundary values
  taken on `frontier Ω`: the theorems with the suffix `_of_isOpen`, for instance
  `TauCeti.PDE.le_of_sum_mul_fderiv_fderiv_add_fderiv_nonneg_le_frontier_of_isOpen`. The
  principles on `K` are their case `Ω = interior K`;
* **the a priori bound** (Gilbarg–Trudinger, Theorem 3.7): if `|L f - c f| ≤ F λ` in the interior
  of `K`, that is `sup |L f - c f| / λ ≤ F`, then
  `sup_K |f| ≤ sup_{frontier K} |f| + (exp ((β + 1) diam K) - 1) F`, with a constant depending
  only on `β` and the diameter of `K`. The one-sided form is
  `TauCeti.PDE.le_add_of_mul_sub_mul_le_sum_mul_fderiv_fderiv_add_fderiv_le_frontier`;
* **the strong maximum principle** (Gilbarg–Trudinger, Theorem 3.5) on a preconnected open set
  `U`, where only the ratios `tr a / λ`, `‖b‖ / λ` and `c / λ` need to be bounded above near each
  point of `U`: a subsolution `c f ≤ L f` with `c ≥ 0` attaining a nonnegative maximum over `U` in
  `U` is constant, as is a function with `0 ≤ L f` attaining its maximum over `U` in `U`, and the
  **strong comparison principle** holds for `L u - c u` with no sign condition on `c`. The first
  and the last are
`TauCeti.PDE.eqOn_const_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv_of_isMaxOn_of_isBoundedUnder_div`
  and
`TauCeti.PDE.eqOn_of_sum_mul_fderiv_fderiv_add_fderiv_sub_mul_le_of_le_of_eq_of_isBoundedUnder_div`.

## The argument

Dividing the operator by `λ(x)` at each point replaces the coefficients by `a / λ`, `b / λ` and
`c / λ` (`TauCeti.PDE.sum_smul_mul_fderiv_fderiv_add_fderiv_smul`). The new principal coefficient
is elliptic with constant `1`, the new drift is bounded by `β`, the new zeroth-order coefficient
has the sign of `c`, and since `λ > 0` the sub- and supersolutions are the same. The principles
with a constant ellipticity constant then apply: the weak principles of
`TauCeti.Analysis.PDE.MaximumPrinciple.NonDivergence.Basic`, and the strong principles of
`TauCeti.Analysis.PDE.MaximumPrinciple.HopfLemma`, which need the divided coefficients only to be
locally bounded. No regularity of `λ` is needed, since the argument is pointwise.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Section 3.1 (Theorem 3.1 and Corollaries 3.2 and 3.3), Section 3.2 (Theorem 3.5) and
  Section 3.3 (Theorem 3.7).
-/

public section

noncomputable section

namespace TauCeti

namespace PDE

open Filter Function Matrix Set Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Dividing a matrix `A` with `l ‖ξ‖² ≤ ξᵀ A ξ`, for `l > 0`, by `l` gives a matrix that is
elliptic with constant `1`. -/
private theorem one_mul_norm_sq_le_toQuadraticForm'_inv_smul {A : Matrix ι ι ℝ} {l : ℝ}
    (hl : 0 < l) (hA : ∀ ξ : EuclideanSpace ℝ ι, l * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ)
    (ξ : EuclideanSpace ℝ ι) : 1 * ‖ξ‖ ^ 2 ≤ (l⁻¹ • A).toQuadraticForm' ξ := by
  rw [toQuadraticForm'_apply, smul_mulVec, dotProduct_smul, smul_eq_mul,
    ← toQuadraticForm'_apply, one_mul, le_inv_mul_iff₀ hl]
  exact hA ξ

/-- Dividing coefficients `A` and `v` with `l ‖ξ‖² ≤ ξᵀ A ξ` and `‖v‖ ≤ β l`, for `l > 0`, by `l`
gives a matrix that is elliptic with constant `1` and a vector of norm at most `β`. -/
private theorem one_mul_norm_sq_le_toQuadraticForm'_inv_smul_and_norm_inv_smul_le
    {A : Matrix ι ι ℝ} {v : EuclideanSpace ℝ ι} {l β : ℝ} (hl : 0 < l)
    (hA : ∀ ξ : EuclideanSpace ℝ ι, l * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ) (hv : ‖v‖ ≤ β * l) :
    (∀ ξ : EuclideanSpace ℝ ι, 1 * ‖ξ‖ ^ 2 ≤ (l⁻¹ • A).toQuadraticForm' ξ) ∧ ‖l⁻¹ • v‖ ≤ β := by
  refine ⟨one_mul_norm_sq_le_toQuadraticForm'_inv_smul hl hA, ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hl.le), inv_mul_le_iff₀ hl, mul_comm]
  exact hv

variable [Nonempty ι]

/-- **The weak maximum principle with a variable ellipticity function on a bounded open set.** Let
`Ω` be a bounded open set, and on `Ω` let `λ > 0` be a function with `λ ‖ξ‖² ≤ ξᵀ a ξ`, let
`‖b‖ ≤ β λ` and `c ≥ 0`. If `f` is continuous on `closure Ω`, `C²` on `Ω`, and satisfies
`c f ≤ ∑ᵢⱼ aⁱʲ ∂ᵢ∂ⱼf + bⁱ ∂ᵢf` there, then every nonnegative bound `m` for `f` on `frontier Ω`
bounds `f` on `closure Ω` (Gilbarg–Trudinger, Corollary 3.2, for `f ∈ C²(Ω) ∩ C⁰(closure Ω)`). -/
theorem le_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv_le_frontier_of_norm_le_mul_of_isOpen
    {Ω : Set (EuclideanSpace ℝ ι)} (hΩo : IsOpen Ω) (hΩ : Bornology.IsBounded Ω)
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c f lam : EuclideanSpace ℝ ι → ℝ} {β m : ℝ} (hlam : ∀ ⦃x⦄, x ∈ Ω → 0 < lam x)
    (ha : ∀ ⦃x⦄, x ∈ Ω → ∀ ξ : EuclideanSpace ℝ ι, lam x * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ)
    (hb : ∀ ⦃x⦄, x ∈ Ω → ‖b x‖ ≤ β * lam x) (hc : ∀ ⦃x⦄, x ∈ Ω → 0 ≤ c x)
    (hm : 0 ≤ m) (hcont : ContinuousOn f (closure Ω)) (hcd : ∀ ⦃x⦄, x ∈ Ω → ContDiffAt ℝ 2 f x)
    (hsub : ∀ ⦃x⦄, x ∈ Ω → c x * f x ≤
      ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ f x (b x))
    (hbdry : ∀ ⦃x⦄, x ∈ frontier Ω → f x ≤ m) :
    ∀ ⦃x⦄, x ∈ closure Ω → f x ≤ m :=
  le_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv_le_frontier_of_isOpen
    (a := fun x ↦ (lam x)⁻¹ • a x) (b := fun x ↦ (lam x)⁻¹ • b x)
    (c := fun x ↦ (lam x)⁻¹ * c x) hΩo hΩ one_pos
    (fun _ hx ↦ (one_mul_norm_sq_le_toQuadraticForm'_inv_smul_and_norm_inv_smul_le (hlam hx)
      (ha hx) (hb hx)).1)
    (fun _ hx ↦ (one_mul_norm_sq_le_toQuadraticForm'_inv_smul_and_norm_inv_smul_le (hlam hx)
      (ha hx) (hb hx)).2)
    (fun _ hx ↦ mul_nonneg (inv_nonneg.2 (hlam hx).le) (hc hx)) hm hcont hcd
    (fun x hx ↦ by
      rw [sum_smul_mul_fderiv_fderiv_add_fderiv_smul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hsub hx) (inv_nonneg.2 (hlam hx).le))
    hbdry

/-- **The weak maximum principle with a variable ellipticity function.** Let `K` be compact, and
on its interior let `λ > 0` be a function with `λ ‖ξ‖² ≤ ξᵀ a ξ`, let `‖b‖ ≤ β λ` and `c ≥ 0`. If
`f` is continuous on `K`, `C²` on its interior, and satisfies `c f ≤ ∑ᵢⱼ aⁱʲ ∂ᵢ∂ⱼf + bⁱ ∂ᵢf`
there, then every nonnegative bound `m` for `f` on `frontier K` bounds `f` on `K`. -/
theorem le_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv_le_frontier_of_norm_le_mul
    {K : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K) {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c f lam : EuclideanSpace ℝ ι → ℝ} {β m : ℝ}
    (hlam : ∀ ⦃x⦄, x ∈ interior K → 0 < lam x)
    (ha : ∀ ⦃x⦄, x ∈ interior K → ∀ ξ : EuclideanSpace ℝ ι,
      lam x * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ)
    (hb : ∀ ⦃x⦄, x ∈ interior K → ‖b x‖ ≤ β * lam x) (hc : ∀ ⦃x⦄, x ∈ interior K → 0 ≤ c x)
    (hm : 0 ≤ m) (hcont : ContinuousOn f K) (hcd : ∀ ⦃x⦄, x ∈ interior K → ContDiffAt ℝ 2 f x)
    (hsub : ∀ ⦃x⦄, x ∈ interior K → c x * f x ≤
      ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ f x (b x))
    (hbdry : ∀ ⦃x⦄, x ∈ frontier K → f x ≤ m) :
    ∀ ⦃x⦄, x ∈ K → f x ≤ m :=
  hK.isClosed.forall_mem_of_forall_mem_closure_interior
    (le_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv_le_frontier_of_norm_le_mul_of_isOpen
      isOpen_interior (hK.isBounded.subset interior_subset) hlam ha hb hc hm
      (hcont.mono hK.isClosed.closure_interior_subset) hcd hsub) hbdry

/-- **The weak maximum principle without zeroth-order term on a bounded open set.** Let `Ω` be a
bounded open set, and on `Ω` let `λ > 0` be a function with `λ ‖ξ‖² ≤ ξᵀ a ξ` and let
`‖b‖ ≤ β λ`. If `f` is continuous on `closure Ω`, `C²` on `Ω`, and satisfies
`0 ≤ ∑ᵢⱼ aⁱʲ ∂ᵢ∂ⱼf + bⁱ ∂ᵢf` there, then every bound `m` for `f` on `frontier Ω`, of either sign,
bounds `f` on `closure Ω` (Gilbarg–Trudinger, Theorem 3.1, for `f ∈ C²(Ω) ∩ C⁰(closure Ω)`). -/
theorem le_of_sum_mul_fderiv_fderiv_add_fderiv_nonneg_le_frontier_of_isOpen
    {Ω : Set (EuclideanSpace ℝ ι)} (hΩo : IsOpen Ω) (hΩ : Bornology.IsBounded Ω)
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {f lam : EuclideanSpace ℝ ι → ℝ} {β m : ℝ} (hlam : ∀ ⦃x⦄, x ∈ Ω → 0 < lam x)
    (ha : ∀ ⦃x⦄, x ∈ Ω → ∀ ξ : EuclideanSpace ℝ ι, lam x * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ)
    (hb : ∀ ⦃x⦄, x ∈ Ω → ‖b x‖ ≤ β * lam x) (hcont : ContinuousOn f (closure Ω))
    (hcd : ∀ ⦃x⦄, x ∈ Ω → ContDiffAt ℝ 2 f x)
    (hsub : ∀ ⦃x⦄, x ∈ Ω → 0 ≤
      ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ f x (b x))
    (hbdry : ∀ ⦃x⦄, x ∈ frontier Ω → f x ≤ m) :
    ∀ ⦃x⦄, x ∈ closure Ω → f x ≤ m := by
  intro x hx
  -- Without a zeroth-order term, `f - m` is a subsolution with the nonnegative bound `0`.
  have hd : fderiv ℝ (fun y ↦ f y - m) = fderiv ℝ f := funext fun _ ↦ fderiv_sub_const m
  have h := le_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv_le_frontier_of_norm_le_mul_of_isOpen
    (f := fun y ↦ f y - m) (c := 0) (m := 0) hΩo hΩ hlam ha hb (fun _ _ ↦ le_rfl) le_rfl
    (hcont.sub continuousOn_const) (fun y hy ↦ (hcd hy).sub contDiffAt_const)
    (fun y hy ↦ by simpa only [hd, Pi.zero_apply, zero_mul] using hsub hy)
    (fun y hy ↦ sub_nonpos.mpr (hbdry hy)) hx
  exact sub_nonpos.mp h

/-- **The weak maximum principle without zeroth-order term.** Let `K` be compact, and on its
interior let `λ > 0` be a function with `λ ‖ξ‖² ≤ ξᵀ a ξ` and let `‖b‖ ≤ β λ`. If `f` is
continuous on `K`, `C²` on its interior, and satisfies `0 ≤ ∑ᵢⱼ aⁱʲ ∂ᵢ∂ⱼf + bⁱ ∂ᵢf` there, then
every bound `m` for `f` on `frontier K`, of either sign, bounds `f` on `K`. -/
theorem le_of_sum_mul_fderiv_fderiv_add_fderiv_nonneg_le_frontier
    {K : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K) {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {f lam : EuclideanSpace ℝ ι → ℝ} {β m : ℝ}
    (hlam : ∀ ⦃x⦄, x ∈ interior K → 0 < lam x)
    (ha : ∀ ⦃x⦄, x ∈ interior K → ∀ ξ : EuclideanSpace ℝ ι,
      lam x * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ)
    (hb : ∀ ⦃x⦄, x ∈ interior K → ‖b x‖ ≤ β * lam x) (hcont : ContinuousOn f K)
    (hcd : ∀ ⦃x⦄, x ∈ interior K → ContDiffAt ℝ 2 f x)
    (hsub : ∀ ⦃x⦄, x ∈ interior K → 0 ≤
      ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ f x (b x))
    (hbdry : ∀ ⦃x⦄, x ∈ frontier K → f x ≤ m) :
    ∀ ⦃x⦄, x ∈ K → f x ≤ m :=
  hK.isClosed.forall_mem_of_forall_mem_closure_interior
    (le_of_sum_mul_fderiv_fderiv_add_fderiv_nonneg_le_frontier_of_isOpen isOpen_interior
      (hK.isBounded.subset interior_subset) hlam ha hb
      (hcont.mono hK.isClosed.closure_interior_subset) hcd hsub) hbdry

/-- **The comparison principle with a variable ellipticity function on a bounded open set.**
Write `L u = ∑ᵢⱼ aⁱʲ ∂ᵢ∂ⱼu + bⁱ ∂ᵢu - c u` with `a`, `b`, `c` and `λ` as in
`le_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv_le_frontier_of_norm_le_mul_of_isOpen`. If `f` and
`g` are continuous on `closure Ω` and `C²` on `Ω`, `L g ≤ L f` there and `f ≤ g` on
`frontier Ω`, then `f ≤ g` on `closure Ω`. -/
theorem le_of_sum_mul_fderiv_fderiv_add_fderiv_sub_mul_le_of_le_frontier_of_norm_le_mul_of_isOpen
    {Ω : Set (EuclideanSpace ℝ ι)} (hΩo : IsOpen Ω) (hΩ : Bornology.IsBounded Ω)
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c f g lam : EuclideanSpace ℝ ι → ℝ} {β : ℝ} (hlam : ∀ ⦃x⦄, x ∈ Ω → 0 < lam x)
    (ha : ∀ ⦃x⦄, x ∈ Ω → ∀ ξ : EuclideanSpace ℝ ι, lam x * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ)
    (hb : ∀ ⦃x⦄, x ∈ Ω → ‖b x‖ ≤ β * lam x) (hc : ∀ ⦃x⦄, x ∈ Ω → 0 ≤ c x)
    (hfcont : ContinuousOn f (closure Ω)) (hgcont : ContinuousOn g (closure Ω))
    (hfcd : ∀ ⦃x⦄, x ∈ Ω → ContDiffAt ℝ 2 f x) (hgcd : ∀ ⦃x⦄, x ∈ Ω → ContDiffAt ℝ 2 g x)
    (hL : ∀ ⦃x⦄, x ∈ Ω →
      ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ g x (b x) - c x * g x ≤
      ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ f x (b x) - c x * f x)
    (hbdry : ∀ ⦃x⦄, x ∈ frontier Ω → f x ≤ g x) :
    ∀ ⦃x⦄, x ∈ closure Ω → f x ≤ g x :=
  le_of_sum_mul_fderiv_fderiv_add_fderiv_sub_mul_le_of_le_frontier_of_isOpen
    (a := fun x ↦ (lam x)⁻¹ • a x) (b := fun x ↦ (lam x)⁻¹ • b x)
    (c := fun x ↦ (lam x)⁻¹ * c x) hΩo hΩ one_pos
    (fun _ hx ↦ (one_mul_norm_sq_le_toQuadraticForm'_inv_smul_and_norm_inv_smul_le (hlam hx)
      (ha hx) (hb hx)).1)
    (fun _ hx ↦ (one_mul_norm_sq_le_toQuadraticForm'_inv_smul_and_norm_inv_smul_le (hlam hx)
      (ha hx) (hb hx)).2)
    (fun _ hx ↦ mul_nonneg (inv_nonneg.2 (hlam hx).le) (hc hx)) hfcont hgcont hfcd hgcd
    (fun x hx ↦ by
      rw [sum_smul_mul_fderiv_fderiv_add_fderiv_smul, sum_smul_mul_fderiv_fderiv_add_fderiv_smul,
        mul_assoc, mul_assoc, ← mul_sub, ← mul_sub]
      exact mul_le_mul_of_nonneg_left (hL hx) (inv_nonneg.2 (hlam hx).le))
    hbdry

/-- **The comparison principle with a variable ellipticity function.** Write
`L u = ∑ᵢⱼ aⁱʲ ∂ᵢ∂ⱼu + bⁱ ∂ᵢu - c u` with `a`, `b`, `c` and `λ` as in
`le_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv_le_frontier_of_norm_le_mul`. If `f` and `g` are
continuous on `K` and `C²` on its interior, `L g ≤ L f` there and `f ≤ g` on `frontier K`, then
`f ≤ g` on `K`. -/
theorem le_of_sum_mul_fderiv_fderiv_add_fderiv_sub_mul_le_of_le_frontier_of_norm_le_mul
    {K : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K) {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c f g lam : EuclideanSpace ℝ ι → ℝ} {β : ℝ}
    (hlam : ∀ ⦃x⦄, x ∈ interior K → 0 < lam x)
    (ha : ∀ ⦃x⦄, x ∈ interior K → ∀ ξ : EuclideanSpace ℝ ι,
      lam x * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ)
    (hb : ∀ ⦃x⦄, x ∈ interior K → ‖b x‖ ≤ β * lam x) (hc : ∀ ⦃x⦄, x ∈ interior K → 0 ≤ c x)
    (hfcont : ContinuousOn f K) (hgcont : ContinuousOn g K)
    (hfcd : ∀ ⦃x⦄, x ∈ interior K → ContDiffAt ℝ 2 f x)
    (hgcd : ∀ ⦃x⦄, x ∈ interior K → ContDiffAt ℝ 2 g x)
    (hL : ∀ ⦃x⦄, x ∈ interior K →
      ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ g x (b x) - c x * g x ≤
      ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ f x (b x) - c x * f x)
    (hbdry : ∀ ⦃x⦄, x ∈ frontier K → f x ≤ g x) :
    ∀ ⦃x⦄, x ∈ K → f x ≤ g x :=
  hK.isClosed.forall_mem_of_forall_mem_closure_interior
    (le_of_sum_mul_fderiv_fderiv_add_fderiv_sub_mul_le_of_le_frontier_of_norm_le_mul_of_isOpen
      isOpen_interior (hK.isBounded.subset interior_subset) hlam ha hb hc
      (hfcont.mono hK.isClosed.closure_interior_subset)
      (hgcont.mono hK.isClosed.closure_interior_subset) hfcd hgcd hL) hbdry

/-- **Uniqueness for the Dirichlet problem with a variable ellipticity function on a bounded open
set.** With `L` as in
`le_of_sum_mul_fderiv_fderiv_add_fderiv_sub_mul_le_of_le_frontier_of_norm_le_mul_of_isOpen`, two
functions that are continuous on `closure Ω`, `C²` on `Ω`, have the same values of `L` there and
agree on `frontier Ω` agree on `closure Ω`. -/
theorem
    eqOn_of_sum_mul_fderiv_fderiv_add_fderiv_sub_mul_eq_of_eqOn_frontier_of_norm_le_mul_of_isOpen
    {Ω : Set (EuclideanSpace ℝ ι)} (hΩo : IsOpen Ω) (hΩ : Bornology.IsBounded Ω)
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c f g lam : EuclideanSpace ℝ ι → ℝ} {β : ℝ} (hlam : ∀ ⦃x⦄, x ∈ Ω → 0 < lam x)
    (ha : ∀ ⦃x⦄, x ∈ Ω → ∀ ξ : EuclideanSpace ℝ ι, lam x * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ)
    (hb : ∀ ⦃x⦄, x ∈ Ω → ‖b x‖ ≤ β * lam x) (hc : ∀ ⦃x⦄, x ∈ Ω → 0 ≤ c x)
    (hfcont : ContinuousOn f (closure Ω)) (hgcont : ContinuousOn g (closure Ω))
    (hfcd : ∀ ⦃x⦄, x ∈ Ω → ContDiffAt ℝ 2 f x) (hgcd : ∀ ⦃x⦄, x ∈ Ω → ContDiffAt ℝ 2 g x)
    (hL : ∀ ⦃x⦄, x ∈ Ω →
      ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ f x (b x) - c x * f x =
      ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ g x (b x) - c x * g x)
    (hbdry : Set.EqOn f g (frontier Ω)) : Set.EqOn f g (closure Ω) := fun _ hx ↦ le_antisymm
  (le_of_sum_mul_fderiv_fderiv_add_fderiv_sub_mul_le_of_le_frontier_of_norm_le_mul_of_isOpen hΩo hΩ
    hlam ha hb hc hfcont hgcont hfcd hgcd (fun _ hy ↦ (hL hy).ge) (fun _ hy ↦ (hbdry hy).le) hx)
  (le_of_sum_mul_fderiv_fderiv_add_fderiv_sub_mul_le_of_le_frontier_of_norm_le_mul_of_isOpen hΩo hΩ
    hlam ha hb hc hgcont hfcont hgcd hfcd (fun _ hy ↦ (hL hy).le) (fun _ hy ↦ (hbdry hy).ge) hx)

/-- **Uniqueness for the Dirichlet problem with a variable ellipticity function.** With `L` as in
`le_of_sum_mul_fderiv_fderiv_add_fderiv_sub_mul_le_of_le_frontier_of_norm_le_mul`, two functions
that are continuous on `K`, `C²` on its interior, have the same values of `L` there and agree on
`frontier K` agree on `K`. -/
theorem eqOn_of_sum_mul_fderiv_fderiv_add_fderiv_sub_mul_eq_of_eqOn_frontier_of_norm_le_mul
    {K : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K) {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c f g lam : EuclideanSpace ℝ ι → ℝ} {β : ℝ}
    (hlam : ∀ ⦃x⦄, x ∈ interior K → 0 < lam x)
    (ha : ∀ ⦃x⦄, x ∈ interior K → ∀ ξ : EuclideanSpace ℝ ι,
      lam x * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ)
    (hb : ∀ ⦃x⦄, x ∈ interior K → ‖b x‖ ≤ β * lam x) (hc : ∀ ⦃x⦄, x ∈ interior K → 0 ≤ c x)
    (hfcont : ContinuousOn f K) (hgcont : ContinuousOn g K)
    (hfcd : ∀ ⦃x⦄, x ∈ interior K → ContDiffAt ℝ 2 f x)
    (hgcd : ∀ ⦃x⦄, x ∈ interior K → ContDiffAt ℝ 2 g x)
    (hL : ∀ ⦃x⦄, x ∈ interior K →
      ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ f x (b x) - c x * f x =
      ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ g x (b x) - c x * g x)
    (hbdry : Set.EqOn f g (frontier K)) : Set.EqOn f g K := fun _ hx ↦ le_antisymm
  (le_of_sum_mul_fderiv_fderiv_add_fderiv_sub_mul_le_of_le_frontier_of_norm_le_mul hK hlam ha hb
    hc hfcont hgcont hfcd hgcd (fun _ hy ↦ (hL hy).ge) (fun _ hy ↦ (hbdry hy).le) hx)
  (le_of_sum_mul_fderiv_fderiv_add_fderiv_sub_mul_le_of_le_frontier_of_norm_le_mul hK hlam ha hb
    hc hgcont hfcont hgcd hfcd (fun _ hy ↦ (hL hy).le) (fun _ hy ↦ (hbdry hy).ge) hx)

/-- **The a priori bound with a variable ellipticity function.** Let `a`, `b`, `c` and `λ` be as
in `le_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv_le_frontier_of_norm_le_mul`, and let `f`,
continuous on `K` and `C²` on its interior, satisfy `c f - F λ ≤ ∑ᵢⱼ aⁱʲ ∂ᵢ∂ⱼf + bⁱ ∂ᵢf` there
for a constant `F ≥ 0`. Then every nonnegative bound `m` for `f` on `frontier K` gives

`f ≤ m + (exp ((β + 1) diam K) - 1) F` on `K`.

The constant depends only on `β` and the diameter of `K`. The hypothesis `0 ≤ β`, automatic when
`K` has interior points, keeps the bound valid when it has none. -/
theorem le_add_of_mul_sub_mul_le_sum_mul_fderiv_fderiv_add_fderiv_le_frontier
    {K : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K) {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c f lam : EuclideanSpace ℝ ι → ℝ}
    {β m F : ℝ} (hlam : ∀ ⦃x⦄, x ∈ interior K → 0 < lam x)
    (ha : ∀ ⦃x⦄, x ∈ interior K → ∀ ξ : EuclideanSpace ℝ ι,
      lam x * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ)
    (hb : ∀ ⦃x⦄, x ∈ interior K → ‖b x‖ ≤ β * lam x) (hc : ∀ ⦃x⦄, x ∈ interior K → 0 ≤ c x)
    (hβ : 0 ≤ β) (hm : 0 ≤ m) (hF : 0 ≤ F) (hcont : ContinuousOn f K)
    (hcd : ∀ ⦃x⦄, x ∈ interior K → ContDiffAt ℝ 2 f x)
    (hsub : ∀ ⦃x⦄, x ∈ interior K → c x * f x - F * lam x ≤
      ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ f x (b x))
    (hbdry : ∀ ⦃x⦄, x ∈ frontier K → f x ≤ m) :
    ∀ ⦃x⦄, x ∈ K → f x ≤ m + (Real.exp ((β + 1) * Metric.diam K) - 1) * F := by
  intro x hx
  have h := le_add_of_mul_sub_le_sum_mul_fderiv_fderiv_add_fderiv_le_frontier
    (a := fun x ↦ (lam x)⁻¹ • a x) (b := fun x ↦ (lam x)⁻¹ • b x)
    (c := fun x ↦ (lam x)⁻¹ * c x) hK one_pos
    (fun _ hy ↦ (one_mul_norm_sq_le_toQuadraticForm'_inv_smul_and_norm_inv_smul_le (hlam hy)
      (ha hy) (hb hy)).1)
    (fun _ hy ↦ (one_mul_norm_sq_le_toQuadraticForm'_inv_smul_and_norm_inv_smul_le (hlam hy)
      (ha hy) (hb hy)).2)
    (fun _ hy ↦ mul_nonneg (inv_nonneg.2 (hlam hy).le) (hc hy)) hβ hm hF hcont hcd
    (fun y hy ↦ by
      have hl := hlam hy
      rw [sum_smul_mul_fderiv_fderiv_add_fderiv_smul, mul_assoc]
      calc (lam y)⁻¹ * (c y * f y) - F = (lam y)⁻¹ * (c y * f y - F * lam y) := by
            field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (hsub hy) (inv_nonneg.2 hl.le))
    hbdry hx
  simpa only [div_one] using h

/-- **The a priori bound on `sup |u|` with a variable ellipticity function.** Let `a`, `b`, `c`
and `λ` be as in `le_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv_le_frontier_of_norm_le_mul`, and
let `f`, continuous on `K` and `C²` on its interior, satisfy
`|∑ᵢⱼ aⁱʲ ∂ᵢ∂ⱼf + bⁱ ∂ᵢf - c f| ≤ F λ` there. Then every bound `M` for `|f|` on `frontier K` gives

`|f| ≤ M + (exp ((β + 1) diam K) - 1) F` on `K`. -/
theorem abs_le_add_of_abs_sum_mul_fderiv_fderiv_add_fderiv_sub_mul_le_mul_abs_le_frontier
    {K : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K) {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c f lam : EuclideanSpace ℝ ι → ℝ}
    {β M F : ℝ} (hlam : ∀ ⦃x⦄, x ∈ interior K → 0 < lam x)
    (ha : ∀ ⦃x⦄, x ∈ interior K → ∀ ξ : EuclideanSpace ℝ ι,
      lam x * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ)
    (hb : ∀ ⦃x⦄, x ∈ interior K → ‖b x‖ ≤ β * lam x) (hc : ∀ ⦃x⦄, x ∈ interior K → 0 ≤ c x)
    (hβ : 0 ≤ β) (hF : 0 ≤ F) (hcont : ContinuousOn f K)
    (hcd : ∀ ⦃x⦄, x ∈ interior K → ContDiffAt ℝ 2 f x)
    (hL : ∀ ⦃x⦄, x ∈ interior K →
      |∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ f x (b x) - c x * f x| ≤ F * lam x)
    (hbdry : ∀ ⦃x⦄, x ∈ frontier K → |f x| ≤ M) :
    ∀ ⦃x⦄, x ∈ K → |f x| ≤ M + (Real.exp ((β + 1) * Metric.diam K) - 1) * F := by
  intro x hx
  have h := abs_le_add_of_abs_sum_mul_fderiv_fderiv_add_fderiv_sub_mul_le_abs_le_frontier
    (a := fun x ↦ (lam x)⁻¹ • a x) (b := fun x ↦ (lam x)⁻¹ • b x)
    (c := fun x ↦ (lam x)⁻¹ * c x) hK one_pos
    (fun _ hy ↦ (one_mul_norm_sq_le_toQuadraticForm'_inv_smul_and_norm_inv_smul_le (hlam hy)
      (ha hy) (hb hy)).1)
    (fun _ hy ↦ (one_mul_norm_sq_le_toQuadraticForm'_inv_smul_and_norm_inv_smul_le (hlam hy)
      (ha hy) (hb hy)).2)
    (fun _ hy ↦ mul_nonneg (inv_nonneg.2 (hlam hy).le) (hc hy)) hβ hF hcont hcd
    (fun y hy ↦ by
      have hl := hlam hy
      rw [sum_smul_mul_fderiv_fderiv_add_fderiv_smul, mul_assoc, ← mul_sub, abs_mul,
        abs_of_pos (inv_pos.2 hl), inv_mul_le_iff₀ hl]
      exact (hL hy).trans_eq (mul_comm _ _))
    hbdry hx
  simpa only [div_one] using h

/-! ### The strong maximum principle -/

omit [Nonempty ι] in
/-- **The strong maximum principle with a variable ellipticity function** (Gilbarg–Trudinger,
Theorem 3.5). Let `U` be a preconnected open set, and on `U` let `λ > 0` be a function with
`λ ‖ξ‖² ≤ ξᵀ a ξ`, let `c ≥ 0`, and let the ratios `tr a / λ`, `‖b‖ / λ` and `c / λ` be bounded
above on a neighbourhood of each point of `U`. A function that is `C²` on `U`, is a subsolution
`c u ≤ ∑ᵢⱼ aⁱʲ ∂ᵢ∂ⱼu + bⁱ ∂ᵢu` there, and attains a nonnegative maximum over `U` at a point
`p ∈ U`, is constant on `U`.

Nothing bounds `λ` away from zero, even locally, and `a`, `b` and `c` may be locally unbounded,
as long as they are controlled by `λ`. When `λ` lies between two positive constants near each
point of `U`, the ratio bounds amount to local upper bounds on `tr a`, `‖b‖` and `c`, and the
hypotheses become those of `eqOn_const_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv_of_isMaxOn`. -/
theorem eqOn_const_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv_of_isMaxOn_of_isBoundedUnder_div
    {U : Set (EuclideanSpace ℝ ι)} {p : EuclideanSpace ℝ ι}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c u lam : EuclideanSpace ℝ ι → ℝ} (hU : IsOpen U) (hp : p ∈ U) (hUconn : IsPreconnected U)
    (hcd : ∀ x ∈ U, ContDiffAt ℝ 2 u x) (hlam : ∀ x ∈ U, 0 < lam x)
    (ha : ∀ x ∈ U, ∀ ξ : EuclideanSpace ℝ ι, lam x * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ)
    (htr : ∀ x ∈ U, (𝓝 x).IsBoundedUnder (· ≤ ·) fun z ↦ (a z).trace / lam z)
    (hb : ∀ x ∈ U, (𝓝 x).IsBoundedUnder (· ≤ ·) fun z ↦ ‖b z‖ / lam z)
    (hc : ∀ x ∈ U, 0 ≤ c x)
    (hcbdd : ∀ x ∈ U, (𝓝 x).IsBoundedUnder (· ≤ ·) fun z ↦ c z / lam z)
    (hsub : ∀ x ∈ U, c x * u x ≤
      ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ u x (b x))
    (hnonneg : 0 ≤ u p) (hmax : IsMaxOn u U p) :
    EqOn u (const _ (u p)) U :=
  eqOn_const_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv_of_isMaxOn
    (a := fun x ↦ (lam x)⁻¹ • a x) (b := fun x ↦ (lam x)⁻¹ • b x)
    (c := fun x ↦ (lam x)⁻¹ * c x) hU hp hUconn hcd
    (fun x hx ↦ ⟨1, one_pos, eventually_of_mem (hU.mem_nhds hx) fun z hz ↦
      one_mul_norm_sq_le_toQuadraticForm'_inv_smul (hlam z hz) (ha z hz)⟩)
    (fun x hx ↦ by simpa only [trace_smul, smul_eq_mul, inv_mul_eq_div] using htr x hx)
    (fun x hx ↦ (hb x hx).mono_le (eventually_of_mem (hU.mem_nhds hx) fun z hz ↦
      (norm_smul_of_nonneg (inv_nonneg.2 (hlam z hz).le) _).trans_le (inv_mul_eq_div _ _).le))
    (fun x hx ↦ mul_nonneg (inv_nonneg.2 (hlam x hx).le) (hc x hx))
    (fun x hx ↦ by simpa only [inv_mul_eq_div] using hcbdd x hx)
    (fun x hx ↦ by
      rw [sum_smul_mul_fderiv_fderiv_add_fderiv_smul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hsub x hx) (inv_nonneg.2 (hlam x hx).le))
    hnonneg hmax

omit [Nonempty ι] in
/-- **The strong comparison principle with a variable ellipticity function.** Write
`L u = ∑ᵢⱼ aⁱʲ ∂ᵢ∂ⱼu + bⁱ ∂ᵢu - c u` with `a`, `b`, `λ` and the local bounds on `tr a / λ`,
`‖b‖ / λ` and `c / λ` as in
`eqOn_const_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv_of_isMaxOn_of_isBoundedUnder_div`, but with
no sign condition on `c`. Let `u` and `v` be `C²` on the preconnected open set `U` with `L v ≤ L u`
there. If `u ≤ v` on `U` and they agree at a point of `U`, then they agree on all of `U`. -/
theorem eqOn_of_sum_mul_fderiv_fderiv_add_fderiv_sub_mul_le_of_le_of_eq_of_isBoundedUnder_div
    {U : Set (EuclideanSpace ℝ ι)} {p : EuclideanSpace ℝ ι}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c u v lam : EuclideanSpace ℝ ι → ℝ} (hU : IsOpen U) (hp : p ∈ U)
    (hUconn : IsPreconnected U) (hucd : ∀ x ∈ U, ContDiffAt ℝ 2 u x)
    (hvcd : ∀ x ∈ U, ContDiffAt ℝ 2 v x) (hlam : ∀ x ∈ U, 0 < lam x)
    (ha : ∀ x ∈ U, ∀ ξ : EuclideanSpace ℝ ι, lam x * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ)
    (htr : ∀ x ∈ U, (𝓝 x).IsBoundedUnder (· ≤ ·) fun z ↦ (a z).trace / lam z)
    (hb : ∀ x ∈ U, (𝓝 x).IsBoundedUnder (· ≤ ·) fun z ↦ ‖b z‖ / lam z)
    (hcbdd : ∀ x ∈ U, (𝓝 x).IsBoundedUnder (· ≤ ·) fun z ↦ c z / lam z)
    (hL : ∀ x ∈ U,
      ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ v x (b x) - c x * v x ≤
      ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ u x (b x) - c x * u x)
    (hle : ∀ x ∈ U, u x ≤ v x) (heq : u p = v p) :
    EqOn u v U :=
  eqOn_of_sum_mul_fderiv_fderiv_add_fderiv_sub_mul_le_of_le_of_eq
    (a := fun x ↦ (lam x)⁻¹ • a x) (b := fun x ↦ (lam x)⁻¹ • b x)
    (c := fun x ↦ (lam x)⁻¹ * c x) hU hp hUconn hucd hvcd
    (fun x hx ↦ ⟨1, one_pos, eventually_of_mem (hU.mem_nhds hx) fun z hz ↦
      one_mul_norm_sq_le_toQuadraticForm'_inv_smul (hlam z hz) (ha z hz)⟩)
    (fun x hx ↦ by simpa only [trace_smul, smul_eq_mul, inv_mul_eq_div] using htr x hx)
    (fun x hx ↦ (hb x hx).mono_le (eventually_of_mem (hU.mem_nhds hx) fun z hz ↦
      (norm_smul_of_nonneg (inv_nonneg.2 (hlam z hz).le) _).trans_le (inv_mul_eq_div _ _).le))
    (fun x hx ↦ by simpa only [inv_mul_eq_div] using hcbdd x hx)
    (fun x hx ↦ by
      rw [sum_smul_mul_fderiv_fderiv_add_fderiv_smul, sum_smul_mul_fderiv_fderiv_add_fderiv_smul,
        mul_assoc, mul_assoc, ← mul_sub, ← mul_sub]
      exact mul_le_mul_of_nonneg_left (hL x hx) (inv_nonneg.2 (hlam x hx).le))
    hle heq

omit [Nonempty ι] in
/-- **The strong maximum principle without zeroth-order term, with a variable ellipticity
function** (Gilbarg–Trudinger, Theorem 3.5). Let `U` be a preconnected open set, and on `U` let
`λ > 0` be a function with `λ ‖ξ‖² ≤ ξᵀ a ξ` such that `tr a / λ` and `‖b‖ / λ` are locally bounded
above. A function that is `C²` on `U` with `0 ≤ ∑ᵢⱼ aⁱʲ ∂ᵢ∂ⱼu + bⁱ ∂ᵢu` there and attains its
maximum over `U` at a point `p ∈ U` is constant on `U`. -/
theorem eqOn_const_of_sum_mul_fderiv_fderiv_add_fderiv_nonneg_of_isMaxOn_of_isBoundedUnder_div
    {U : Set (EuclideanSpace ℝ ι)} {p : EuclideanSpace ℝ ι}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {u lam : EuclideanSpace ℝ ι → ℝ} (hU : IsOpen U) (hp : p ∈ U) (hUconn : IsPreconnected U)
    (hcd : ∀ x ∈ U, ContDiffAt ℝ 2 u x) (hlam : ∀ x ∈ U, 0 < lam x)
    (ha : ∀ x ∈ U, ∀ ξ : EuclideanSpace ℝ ι, lam x * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ)
    (htr : ∀ x ∈ U, (𝓝 x).IsBoundedUnder (· ≤ ·) fun z ↦ (a z).trace / lam z)
    (hb : ∀ x ∈ U, (𝓝 x).IsBoundedUnder (· ≤ ·) fun z ↦ ‖b z‖ / lam z)
    (hL : ∀ x ∈ U, 0 ≤ ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ u x (b x))
    (hmax : IsMaxOn u U p) :
    EqOn u (const _ (u p)) U :=
  eqOn_of_sum_mul_fderiv_fderiv_add_fderiv_sub_mul_le_of_le_of_eq_of_isBoundedUnder_div (c := 0) hU
    hp hUconn hcd (fun _ _ ↦ contDiffAt_const) hlam ha htr hb
    (fun _ _ ↦ by simpa only [Pi.zero_apply, zero_div] using isBoundedUnder_const)
    (fun x hx ↦ by simpa using hL x hx) (fun _ hx ↦ hmax hx) rfl

end PDE

end TauCeti
