/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Laplacian.DriftMaximumPrinciple
import Mathlib.Analysis.Calculus.Deriv.Shift
import TauCeti.Analysis.SpecialFunctions.Exp.Deriv

/-!
# The weak maximum principle for the heat equation

Let `K` be a compact subset of a finite-dimensional real inner product space `E` and `T` a time.
On the space-time cylinder `[0, T] × K` consider the parabolic operator

`∂ₜu - Δu - b·∇u`,

with a time-dependent drift field `b : ℝ → E → E`; for `b = 0` this is the heat operator. A
function `u : ℝ → E → ℝ` (time first, so `u t` is the spatial slice at time `t`) is a
*subsolution* when `∂ₜu ≤ Δu + b·∇u` at every point of the open cylinder `(0, T) × interior K`.
In Lean the drift term `⟪b, ∇u⟫` is spelled `fderiv ℝ (u t) x (b t x)`, as in
`TauCeti.Analysis.InnerProductSpace.Laplacian.DriftMaximumPrinciple`.

The **parabolic boundary** of the cylinder is its bottom `{0} × K` together with its lateral
side `[0, T] × frontier K`; the top `{T} × interior K` is *not* part of it. The weak maximum
principle says that a subsolution which is continuous on the closed cylinder is bounded on the
whole cylinder by any bound it satisfies on the parabolic boundary.

The proof perturbs `u` to `u - εt` for `ε > 0` and considers its maximum over `[0, τ] × K` for
`τ < T`. The general comparison applies to a compact subset of any topological space. At each
spatial local maximum `(t, x)` in the open cylinder with `u t x > m`, it requires a backward-time
lower barrier `ψ`, with `ψ s ≤ u s x` for `s ≤ t` near `t`, `ψ t = u t x`, and left derivative
`v ≤ 0` at `t`. If the perturbed maximum were above `m` at such a point, `ψ s - ε * s` would
have a local maximum from the left with negative left derivative `v - ε`, a contradiction.
Letting `ε → 0` gives the bound for `t < T`, and continuity carries it to `t = T`.

For the differentiable comparison, take `ψ s = u s x` and use `∂ₜu(t, x) ≤ 0` at the spatial
maximum. For the drift subsolution this follows from `Δ(u t) x ≤ 0` and `∇(u t) x = 0` at that
point. No bound on the drift is needed, because the perturbation depends only on time.

Weighting by `e^{-Lt}` extends the lower-contact comparison to contacts whose slope is at most
`L u`. Applied to `u - φ` with `ψ s = u s x - φ s`, this gives the time-dependent bound `φ`
when the growth of the difference at its spatial maxima is controlled by `L (u - φ)`, as for
a reaction term which is Lipschitz with constant `L`.

For the drift subsolution, `C²` regularity in space and differentiability in time are only
required on the open cylinder, together with continuity on `[0, T] × K`.

## Main declarations

* `IsCompact.le_of_hasDerivWithinAt_lower_contact_le_parabolicBoundary`: the perturbation argument
  using a backward-time lower barrier at an excessive spatial maximum.
* `IsCompact.nonpos_of_hasDerivWithinAt_lower_contact_le_mul`: the lower-contact comparison
  on any closed time interval when the contact slope is bounded by linear growth.
* `TauCeti.le_of_deriv_nonpos_of_isLocalMax_le_parabolicBoundary`: the differentiable comparison
  when `∂ₜu ≤ 0` at a spatial local maximum above the bound.
* `TauCeti.le_of_deriv_sub_deriv_le_mul_of_isLocalMax_le_parabolicBoundary`: comparison on an
  arbitrary closed time interval with a time-dependent bound `φ`, when `∂ₜu - φ' ≤ L (u - φ)` at
  spatial local maxima above `φ`; this is the form used for comparison with an ODE
  `φ' = F(t, φ)`.
* `TauCeti.le_of_continuousOn_of_forall_mem_Ico_le`: continuity carries a bound below the top of
  the cylinder to the top.
* `TauCeti.le_of_deriv_le_laplacian_add_fderiv_le_parabolicBoundary`: the **weak maximum
  principle** for `∂ₜ - Δ - b·∇`, in bound form.
* `TauCeti.le_of_deriv_le_laplacian_le_parabolicBoundary`: its case `b = 0`, the weak maximum
  principle for subsolutions of the heat equation `∂ₜu ≤ Δu`.
* `TauCeti.ge_of_laplacian_add_fderiv_le_deriv_ge_parabolicBoundary`: the weak minimum
  principle for supersolutions.
* `TauCeti.le_of_deriv_sub_laplacian_sub_fderiv_le_of_le_parabolicBoundary`: the comparison
  principle.
* `TauCeti.eqOn_of_deriv_sub_laplacian_sub_fderiv_eq_of_eqOn_parabolicBoundary`: uniqueness for
  the initial-boundary value problem `∂ₜu - Δu - b·∇u = f`, `u = g` on the parabolic boundary.
* `TauCeti.ge_of_laplacian_le_deriv_ge_parabolicBoundary`,
  `TauCeti.le_of_deriv_sub_laplacian_le_of_le_parabolicBoundary`,
  `TauCeti.eqOn_of_deriv_sub_laplacian_eq_of_eqOn_parabolicBoundary`: the minimum principle,
  comparison principle and uniqueness for the heat equation (`b = 0`).

## References

* L. C. Evans, *Partial Differential Equations*, Section 2.3.3, Theorems 4 (i) and 5, and
  Section 7.1.4, Theorem 8.
-/

public section

noncomputable section

namespace TauCeti

open InnerProductSpace Laplacian Set

section Cylinder

variable {X : Type*} [TopologicalSpace X] {K : Set X} {T : ℝ} {u : ℝ → X → ℝ}

/-- Continuity carries a bound below the top of the cylinder `[0, T] × K` to the top: if `u` is
continuous on `[0, T] × K`, `x ∈ K`, `u 0 x ≤ m` and `u s x ≤ m` for every `s ∈ [0, T)`, then
`u t x ≤ m` for every `t ∈ [0, T]`. -/
theorem le_of_continuousOn_of_forall_mem_Ico_le {m : ℝ} {x : X}
    (hcont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ K)) (hx : x ∈ K)
    (hinit : u 0 x ≤ m) (hlt : ∀ s ∈ Ico 0 T, u s x ≤ m) :
    ∀ ⦃t⦄, t ∈ Icc 0 T → u t x ≤ m := by
  intro t ht
  rcases ht.2.lt_or_eq with htT | rfl
  · exact hlt t ⟨ht.1, htT⟩
  rcases ht.1.eq_or_lt with h0 | hpos
  · exact h0 ▸ hinit
  -- At the top `t = T > 0`, pass to the limit from below by continuity.
  have hcw : ContinuousWithinAt (fun s ↦ u s x) (Ico 0 t) t :=
    ((hcont.comp (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ ⟨hs, hx⟩) t ht).mono
      Ico_subset_Icc_self
  exact hcw.closure_le (by rw [closure_Ico hpos.ne]; exact ht) continuousWithinAt_const hlt

open Filter in
open scoped Topology in
/-- A continuous function bounded on the parabolic boundary of a compact cylinder is bounded
throughout it when every excessive spatial local maximum admits a backward-time lower barrier
with nonpositive left derivative. -/
theorem _root_.IsCompact.le_of_hasDerivWithinAt_lower_contact_le_parabolicBoundary
    (hK : IsCompact K) {m : ℝ}
    (hcont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ K))
    (hinit : ∀ x ∈ K, u 0 x ≤ m)
    (hside : ∀ t ∈ Icc 0 T, ∀ x ∈ K \ interior K, u t x ≤ m)
    (hcontact : ∀ t ∈ Ioo 0 T, ∀ x ∈ interior K, IsLocalMax (u t) x → m < u t x →
      ∃ (ψ : ℝ → ℝ) (v : ℝ), ψ t = u t x ∧ (∀ᶠ s in 𝓝[≤] t, ψ s ≤ u s x) ∧
        HasDerivWithinAt ψ v (Iic t) t ∧ v ≤ 0) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ K, u t x ≤ m := by
  intro t ht x hx
  refine le_of_continuousOn_of_forall_mem_Ico_le hcont hx (hinit x hx) (fun τ hτ ↦ ?_) ht
  -- Below the top, let `ε → 0` in the perturbed bound `u - εt ≤ m` on `[0, τ] × K`.
  refine le_of_forall_pos_mul_le (C := τ) fun ε hε ↦ ?_
  suffices h : u τ x - ε * τ ≤ m by linarith
  set w : ℝ × X → ℝ := fun p ↦ Function.uncurry u p - ε * p.1
  have hsub' : Icc 0 τ ×ˢ K ⊆ Icc 0 T ×ˢ K := prod_mono (Icc_subset_Icc_right hτ.2.le) le_rfl
  have hwcont : ContinuousOn w (Icc 0 τ ×ˢ K) :=
    (hcont.mono hsub').sub (continuousOn_const.mul continuousOn_fst)
  obtain ⟨⟨t₀, x₀⟩, hmem, hmax⟩ :=
    (isCompact_Icc.prod hK).exists_isMaxOn ⟨(τ, x), ⟨hτ.1, le_rfl⟩, hx⟩ hwcont
  have ht₀ : t₀ ∈ Icc 0 τ := hmem.1
  have hx₀ : x₀ ∈ K := hmem.2
  have hmax' : ∀ ⦃s⦄, s ∈ Icc 0 τ → ∀ ⦃y⦄, y ∈ K → u s y - ε * s ≤ u t₀ x₀ - ε * t₀ :=
    fun s hs y hy ↦ isMaxOn_iff.mp hmax (s, y) ⟨hs, hy⟩
  refine (hmax' ⟨hτ.1, le_rfl⟩ hx).trans ?_
  -- The maximizer lies on the parabolic boundary, where `u ≤ m`.
  rcases ht₀.1.eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero, sub_zero]
    exact hinit x₀ hx₀
  by_cases hint : x₀ ∈ interior K
  swap
  · exact (sub_le_self _ (mul_nonneg hε.le ht₀.1)).trans
      (hside t₀ ⟨ht₀.1, ht₀.2.trans hτ.2.le⟩ x₀ ⟨hx₀, hint⟩)
  -- Otherwise `(t₀, x₀)` is a point of the open cylinder, where the maximum cannot exceed `m`.
  by_contra hlt
  have ht₀T : t₀ ∈ Ioo 0 T := ⟨hpos, ht₀.2.trans_lt hτ.2⟩
  -- In space, `x₀` is a local maximum of `u t₀`.
  have hlocmax : IsLocalMax (u t₀) x₀ :=
    Filter.eventually_of_mem (isOpen_interior.mem_nhds hint) fun y hy ↦ by
      linarith [hmax' ht₀ (interior_subset hy)]
  obtain ⟨ψ, v, heq, hψ, hd, hv⟩ := hcontact t₀ ht₀T x₀ hint hlocmax (by nlinarith)
  -- The perturbed lower barrier has a left maximum but a strictly negative derivative.
  have hg : HasDerivWithinAt (fun s ↦ ψ s - ε * s) (v - ε) (Iic t₀) t₀ := by
    simpa using hd.fun_sub (((hasDerivAt_id t₀).const_mul ε).hasDerivWithinAt)
  have hleft : IsLocalMaxOn (fun s ↦ ψ s - ε * s) (Iic t₀) t₀ := by
    filter_upwards [Icc_mem_nhdsLE hpos, hψ] with s hs hsψ
    calc
      ψ s - ε * s ≤ u s x₀ - ε * s := sub_le_sub_right hsψ _
      _ ≤ u t₀ x₀ - ε * t₀ := hmax' ⟨hs.1, hs.2.trans ht₀.2⟩ hx₀
      _ = ψ t₀ - ε * t₀ := congrArg (· - ε * t₀) heq.symm
  linarith [hleft.hasDerivWithinAt_Iic_nonneg hg]

/-- **The differentiable comparison behind the weak parabolic maximum principle.**

Let `K` be compact, and let `u` be continuous on the closed cylinder `[0, T] × K` and
differentiable in time on the open cylinder `(0, T) × interior K`. Suppose that `∂ₜu ≤ 0` at
every point `(t, x)` of the open cylinder at which `x` is a spatial local maximum of `u t` and
`u t x > m`. If `u ≤ m` on the parabolic boundary, then `u ≤ m` on all of `[0, T] × K`. -/
theorem le_of_deriv_nonpos_of_isLocalMax_le_parabolicBoundary (hK : IsCompact K) {m : ℝ}
    (hcont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ K))
    (hdiff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior K →
      DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hloc : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior K → IsLocalMax (u t) x → m < u t x →
      deriv (fun s ↦ u s x) t ≤ 0)
    (hinit : ∀ ⦃x⦄, x ∈ K → u 0 x ≤ m)
    (hlat : ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ ⦃x⦄, x ∈ frontier K → u t x ≤ m) :
    ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ ⦃x⦄, x ∈ K → u t x ≤ m := by
  intro t ht x hx
  refine hK.le_of_hasDerivWithinAt_lower_contact_le_parabolicBoundary hcont
    (fun _ hy ↦ hinit hy) (fun s hs y hy ↦ hlat hs ?_) ?_ t ht x hx
  · rw [frontier]
    exact ⟨subset_closure hy.1, hy.2⟩
  · intro s hs y hy hmax hlarge
    exact ⟨fun r ↦ u r y, _, rfl, Filter.Eventually.of_forall fun _ ↦ le_rfl,
      (hdiff hs hy).hasDerivAt.hasDerivWithinAt, hloc hs hy hmax hlarge⟩

end Cylinder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {K : Set E} {T : ℝ} {u : ℝ → E → ℝ} {b : ℝ → E → E}

/-- **Weak maximum principle for `∂ₜ - Δ - b·∇`.**

Let `K` be compact. Suppose `u` is continuous on the closed cylinder `[0, T] × K`, is `C²` in
space and differentiable in time on the open cylinder `(0, T) × interior K`, and is a subsolution
there: `∂ₜu ≤ Δu + b·∇u`. If `u ≤ m` on the parabolic boundary, that is on the bottom `{0} × K`
and on the lateral side `[0, T] × frontier K`, then `u ≤ m` on all of `[0, T] × K`. No bound on
the drift `b` is needed. -/
theorem le_of_deriv_le_laplacian_add_fderiv_le_parabolicBoundary (hK : IsCompact K) {m : ℝ}
    (hcont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ K))
    (hcd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior K → ContDiffAt ℝ 2 (u t) x)
    (hdiff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior K →
      DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hsub : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior K →
      deriv (fun s ↦ u s x) t ≤ Δ (u t) x + fderiv ℝ (u t) x (b t x))
    (hinit : ∀ ⦃x⦄, x ∈ K → u 0 x ≤ m)
    (hlat : ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ ⦃x⦄, x ∈ frontier K → u t x ≤ m) :
    ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ ⦃x⦄, x ∈ K → u t x ≤ m :=
  -- At a spatial local maximum `Δu + b·∇u ≤ 0`, so `∂ₜu ≤ 0`.
  le_of_deriv_nonpos_of_isLocalMax_le_parabolicBoundary hK hcont hdiff
    (fun _ ht _ hx hloc _ ↦ (hsub ht hx).trans <| not_lt.mp fun hpos ↦
      not_isLocalMax_of_laplacian_add_fderiv_pos (hcd ht hx) hpos hloc)
    hinit hlat

/-- **Weak maximum principle for the heat equation.** A subsolution `∂ₜu ≤ Δu` of the heat
equation, continuous on the closed cylinder `[0, T] × K` over a compact `K` and regular on the
open cylinder `(0, T) × interior K`, is bounded on `[0, T] × K` by any bound it satisfies on the
parabolic boundary `({0} × K) ∪ ([0, T] × frontier K)`. -/
theorem le_of_deriv_le_laplacian_le_parabolicBoundary (hK : IsCompact K) {m : ℝ}
    (hcont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ K))
    (hcd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior K → ContDiffAt ℝ 2 (u t) x)
    (hdiff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior K →
      DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hsub : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior K → deriv (fun s ↦ u s x) t ≤ Δ (u t) x)
    (hinit : ∀ ⦃x⦄, x ∈ K → u 0 x ≤ m)
    (hlat : ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ ⦃x⦄, x ∈ frontier K → u t x ≤ m) :
    ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ ⦃x⦄, x ∈ K → u t x ≤ m :=
  le_of_deriv_le_laplacian_add_fderiv_le_parabolicBoundary (b := 0) hK hcont hcd hdiff
    (fun t ht x hx ↦ by simpa using hsub ht hx) hinit hlat

/-- **Weak minimum principle for `∂ₜ - Δ - b·∇`.** The dual of
`le_of_deriv_le_laplacian_add_fderiv_le_parabolicBoundary` for supersolutions
(`Δu + b·∇u ≤ ∂ₜu`): any lower bound on the parabolic boundary holds on all of `[0, T] × K`. -/
theorem ge_of_laplacian_add_fderiv_le_deriv_ge_parabolicBoundary (hK : IsCompact K) {m : ℝ}
    (hcont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ K))
    (hcd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior K → ContDiffAt ℝ 2 (u t) x)
    (hdiff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior K →
      DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hsuper : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior K →
      Δ (u t) x + fderiv ℝ (u t) x (b t x) ≤ deriv (fun s ↦ u s x) t)
    (hinit : ∀ ⦃x⦄, x ∈ K → m ≤ u 0 x)
    (hlat : ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ ⦃x⦄, x ∈ frontier K → m ≤ u t x) :
    ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ ⦃x⦄, x ∈ K → m ≤ u t x := by
  intro t ht x hx
  have h := le_of_deriv_le_laplacian_add_fderiv_le_parabolicBoundary (u := -u) (b := b)
    (m := -m) hK hcont.neg (fun s hs y hy ↦ (hcd hs hy).neg)
    (fun s hs y hy ↦ (hdiff hs hy).neg)
    (fun s hs y hy ↦ by
      simp only [Pi.neg_apply, deriv.fun_neg, congrFun laplacian_neg y, fderiv_neg, neg_apply]
      linarith [hsuper hs hy])
    (fun y hy ↦ neg_le_neg (hinit hy)) (fun s hs y hy ↦ neg_le_neg (hlat hs hy)) ht hx
  simp only [Pi.neg_apply] at h
  linarith

/-- **Weak minimum principle for the heat equation.** A supersolution `Δu ≤ ∂ₜu` of the heat
equation, continuous on the closed cylinder `[0, T] × K` over a compact `K` and regular on the
open cylinder `(0, T) × interior K`, satisfies on `[0, T] × K` any lower bound it satisfies on the
parabolic boundary `({0} × K) ∪ ([0, T] × frontier K)`. -/
theorem ge_of_laplacian_le_deriv_ge_parabolicBoundary (hK : IsCompact K) {m : ℝ}
    (hcont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ K))
    (hcd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior K → ContDiffAt ℝ 2 (u t) x)
    (hdiff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior K →
      DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hsuper : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior K → Δ (u t) x ≤ deriv (fun s ↦ u s x) t)
    (hinit : ∀ ⦃x⦄, x ∈ K → m ≤ u 0 x)
    (hlat : ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ ⦃x⦄, x ∈ frontier K → m ≤ u t x) :
    ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ ⦃x⦄, x ∈ K → m ≤ u t x :=
  ge_of_laplacian_add_fderiv_le_deriv_ge_parabolicBoundary (b := 0) hK hcont hcd hdiff
    (fun t ht x hx ↦ by simpa using hsuper ht hx) hinit hlat

/-- **Comparison principle for `∂ₜ - Δ - b·∇`.** If `(∂ₜ - Δ - b·∇) u ≤ (∂ₜ - Δ - b·∇) v` on the
open cylinder `(0, T) × interior K` and `u ≤ v` on the parabolic boundary, then `u ≤ v` on all of
`[0, T] × K`. -/
theorem le_of_deriv_sub_laplacian_sub_fderiv_le_of_le_parabolicBoundary (hK : IsCompact K)
    {v : ℝ → E → ℝ}
    (hucont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ K))
    (hvcont : ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ K))
    (hucd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior K → ContDiffAt ℝ 2 (u t) x)
    (hvcd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior K → ContDiffAt ℝ 2 (v t) x)
    (hudiff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior K →
      DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hvdiff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior K →
      DifferentiableAt ℝ (fun s ↦ v s x) t)
    (hL : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior K →
      deriv (fun s ↦ u s x) t - (Δ (u t) x + fderiv ℝ (u t) x (b t x)) ≤
        deriv (fun s ↦ v s x) t - (Δ (v t) x + fderiv ℝ (v t) x (b t x)))
    (hinit : ∀ ⦃x⦄, x ∈ K → u 0 x ≤ v 0 x)
    (hlat : ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ ⦃x⦄, x ∈ frontier K → u t x ≤ v t x) :
    ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ ⦃x⦄, x ∈ K → u t x ≤ v t x := by
  intro t ht x hx
  have h := le_of_deriv_le_laplacian_add_fderiv_le_parabolicBoundary (u := u - v) (b := b)
    (m := 0) hK (hucont.sub hvcont) (fun s hs y hy ↦ (hucd hs hy).sub (hvcd hs hy))
    (fun s hs y hy ↦ (hudiff hs hy).sub (hvdiff hs hy))
    (fun s hs y hy ↦ by
      have hud : DifferentiableAt ℝ (u s) y := (hucd hs hy).differentiableAt (by norm_num)
      have hvd : DifferentiableAt ℝ (v s) y := (hvcd hs hy).differentiableAt (by norm_num)
      simp only [Pi.sub_apply, deriv_fun_sub (hudiff hs hy) (hvdiff hs hy),
        (hucd hs hy).laplacian_sub (hvcd hs hy), fderiv_sub hud hvd,
        sub_apply]
      linarith [hL hs hy])
    (fun y hy ↦ sub_nonpos.mpr (hinit hy)) (fun s hs y hy ↦ sub_nonpos.mpr (hlat hs hy)) ht hx
  exact sub_nonpos.mp h

/-- **Comparison principle for the heat equation.** If `∂ₜu - Δu ≤ ∂ₜv - Δv` on the open
cylinder `(0, T) × interior K` and `u ≤ v` on the parabolic boundary, then `u ≤ v` on all of
`[0, T] × K`. -/
theorem le_of_deriv_sub_laplacian_le_of_le_parabolicBoundary (hK : IsCompact K)
    {v : ℝ → E → ℝ}
    (hucont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ K))
    (hvcont : ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ K))
    (hucd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior K → ContDiffAt ℝ 2 (u t) x)
    (hvcd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior K → ContDiffAt ℝ 2 (v t) x)
    (hudiff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior K →
      DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hvdiff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior K →
      DifferentiableAt ℝ (fun s ↦ v s x) t)
    (hL : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior K →
      deriv (fun s ↦ u s x) t - Δ (u t) x ≤ deriv (fun s ↦ v s x) t - Δ (v t) x)
    (hinit : ∀ ⦃x⦄, x ∈ K → u 0 x ≤ v 0 x)
    (hlat : ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ ⦃x⦄, x ∈ frontier K → u t x ≤ v t x) :
    ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ ⦃x⦄, x ∈ K → u t x ≤ v t x :=
  le_of_deriv_sub_laplacian_sub_fderiv_le_of_le_parabolicBoundary (b := 0) hK hucont hvcont
    hucd hvcd hudiff hvdiff (fun t ht x hx ↦ by simpa using hL ht hx) hinit hlat

/-- **Uniqueness for the initial-boundary value problem of `∂ₜ - Δ - b·∇`.** Two functions with
equal values of `∂ₜ - Δ - b·∇` on the open cylinder `(0, T) × interior K` and equal values on the
parabolic boundary agree on all of `[0, T] × K`. -/
theorem eqOn_of_deriv_sub_laplacian_sub_fderiv_eq_of_eqOn_parabolicBoundary (hK : IsCompact K)
    {v : ℝ → E → ℝ}
    (hucont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ K))
    (hvcont : ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ K))
    (hucd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior K → ContDiffAt ℝ 2 (u t) x)
    (hvcd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior K → ContDiffAt ℝ 2 (v t) x)
    (hudiff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior K →
      DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hvdiff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior K →
      DifferentiableAt ℝ (fun s ↦ v s x) t)
    (hL : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior K →
      deriv (fun s ↦ u s x) t - (Δ (u t) x + fderiv ℝ (u t) x (b t x)) =
        deriv (fun s ↦ v s x) t - (Δ (v t) x + fderiv ℝ (v t) x (b t x)))
    (hinit : EqOn (u 0) (v 0) K)
    (hlat : ∀ ⦃t⦄, t ∈ Icc 0 T → EqOn (u t) (v t) (frontier K)) :
    EqOn (Function.uncurry u) (Function.uncurry v) (Icc 0 T ×ˢ K) := by
  rintro ⟨t, x⟩ ⟨ht, hx⟩
  apply le_antisymm
  · exact le_of_deriv_sub_laplacian_sub_fderiv_le_of_le_parabolicBoundary hK hucont hvcont
      hucd hvcd hudiff hvdiff (fun s hs y hy ↦ (hL hs hy).le) (fun y hy ↦ (hinit hy).le)
      (fun s hs y hy ↦ (hlat hs hy).le) ht hx
  · exact le_of_deriv_sub_laplacian_sub_fderiv_le_of_le_parabolicBoundary hK hvcont hucont
      hvcd hucd hvdiff hudiff (fun s hs y hy ↦ (hL hs hy).ge) (fun y hy ↦ (hinit hy).ge)
      (fun s hs y hy ↦ (hlat hs hy).ge) ht hx

/-- **Uniqueness for the initial-boundary value problem of the heat equation.** Two functions with
equal values of `∂ₜ - Δ` on the open cylinder `(0, T) × interior K` and equal values on the
parabolic boundary agree on all of `[0, T] × K`. -/
theorem eqOn_of_deriv_sub_laplacian_eq_of_eqOn_parabolicBoundary (hK : IsCompact K)
    {v : ℝ → E → ℝ}
    (hucont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ K))
    (hvcont : ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ K))
    (hucd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior K → ContDiffAt ℝ 2 (u t) x)
    (hvcd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior K → ContDiffAt ℝ 2 (v t) x)
    (hudiff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior K →
      DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hvdiff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior K →
      DifferentiableAt ℝ (fun s ↦ v s x) t)
    (hL : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior K →
      deriv (fun s ↦ u s x) t - Δ (u t) x = deriv (fun s ↦ v s x) t - Δ (v t) x)
    (hinit : EqOn (u 0) (v 0) K)
    (hlat : ∀ ⦃t⦄, t ∈ Icc 0 T → EqOn (u t) (v t) (frontier K)) :
    EqOn (Function.uncurry u) (Function.uncurry v) (Icc 0 T ×ˢ K) :=
  eqOn_of_deriv_sub_laplacian_sub_fderiv_eq_of_eqOn_parabolicBoundary (b := 0) hK hucont hvcont
    hucd hvcd hudiff hvdiff (fun t ht x hx ↦ by simpa using hL ht hx) hinit hlat

open Filter in
open scoped Topology in
/-- A continuous function that is nonpositive on the parabolic boundary of a compact cylinder
remains nonpositive when, at each positive spatial local maximum in the open cylinder, a
backward-time lower contact has left derivative bounded above by `L * u t x`. -/
theorem _root_.IsCompact.nonpos_of_hasDerivWithinAt_lower_contact_le_mul
    {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    {a b L : ℝ} {u : ℝ → X → ℝ}
    (hcont : ContinuousOn (Function.uncurry u) (Icc a b ×ˢ K))
    (hinit : ∀ x ∈ K, u a x ≤ 0)
    (hside : ∀ t ∈ Icc a b, ∀ x ∈ K \ interior K, u t x ≤ 0)
    (hcontact : ∀ t ∈ Ioo a b, ∀ x ∈ interior K, IsLocalMax (u t) x → 0 < u t x →
      ∃ (ψ : ℝ → ℝ) (v : ℝ), ψ t = u t x ∧ (∀ᶠ s in 𝓝[≤] t, ψ s ≤ u s x) ∧
        HasDerivWithinAt ψ v (Iic t) t ∧ v ≤ L * u t x) :
    ∀ t ∈ Icc a b, ∀ x ∈ K, u t x ≤ 0 := by
  let w (s : ℝ) := Real.exp (-L * s)
  have hw (s : ℝ) : 0 < w s := Real.exp_pos _
  have hshift {s : ℝ} (hs : s ∈ Icc 0 (b - a)) : a + s ∈ Icc a b :=
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hweighted : ContinuousOn (fun p : ℝ × X ↦ w p.1 * u (a + p.1) p.2)
      (Icc 0 (b - a) ×ˢ K) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).continuousOn.mul
      (hcont.comp ((continuous_const.add continuous_fst).prodMk continuous_snd).continuousOn
        (fun p hp ↦ ⟨hshift hp.1, hp.2⟩))
  suffices h : ∀ s ∈ Icc 0 (b - a), ∀ x ∈ K, w s * u (a + s) x ≤ 0 by
    intro t ht x hx
    have hs : t - a ∈ Icc 0 (b - a) := ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 a⟩
    exact nonpos_of_mul_nonpos_right (by simpa only [add_sub_cancel] using h _ hs x hx) (hw _)
  refine hK.le_of_hasDerivWithinAt_lower_contact_le_parabolicBoundary hweighted
    (fun x hx ↦ mul_nonpos_of_nonneg_of_nonpos (hw 0).le (by simpa using hinit x hx))
    (fun s hs x hx ↦ mul_nonpos_of_nonneg_of_nonpos (hw s).le (hside _ (hshift hs) x hx)) ?_
  intro s hs x hx hmax hpos
  have ht : a + s ∈ Ioo a b := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hmax' : IsLocalMax (u (a + s)) x := by
    filter_upwards [hmax] with y hy
    exact le_of_mul_le_mul_left hy (hw s)
  obtain ⟨ψ, v, heq, hevent, hd, hv⟩ := hcontact _ ht x hx hmax'
    (pos_of_mul_pos_right hpos (hw s).le)
  have hm : MapsTo (fun z : ℝ ↦ a + z) (Iic s) (Iic (a + s)) :=
    fun z hz ↦ mem_Iic.mpr (add_le_add_right (mem_Iic.mp hz) a)
  have hc : Continuous (fun z : ℝ ↦ a + z) := continuous_const.add continuous_id
  have hder : HasDerivWithinAt (fun z ↦ ψ (a + z)) v (Iic s) s := by
    simpa only [Function.comp_def, mul_one] using
      hd.comp s (((hasDerivAt_id s).const_add a).hasDerivWithinAt) hm
  refine ⟨fun z ↦ w z * ψ (a + z), _, congrArg (w s * ·) heq, ?_,
    (Real.hasDerivAt_exp_mul (-L) s).hasDerivWithinAt.mul hder, ?_⟩
  · filter_upwards [(hc.continuousWithinAt.tendsto_nhdsWithin hm).eventually hevent] with z hz
    exact mul_le_mul_of_nonneg_left hz (hw z).le
  rw [heq]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hv) (hw s).le]

/-- **Comparison with a time-dependent bound, from the growth of `u` at spatial maxima.**

Let `K` be compact, let `u` be continuous on the closed cylinder `[a, b] × K` and differentiable
in time on the open cylinder `(a, b) × interior K`, and let `φ` be continuous on `[a, b]` and
differentiable on `(a, b)`. Suppose that `∂ₜu - φ' ≤ L (u - φ)` at every point `(t, x)` of the
open cylinder at which `x` is a spatial local maximum of `u t` and `u t x > φ t`. If `u ≤ φ` on
the parabolic boundary, then `u ≤ φ` on all of `[a, b] × K`.

This is the form taken by comparison with a solution `φ` of an ODE `φ' ≥ F(t, φ)` when the
reaction `F(t, ·)` is Lipschitz from above with constant `L`. -/
theorem le_of_deriv_sub_deriv_le_mul_of_isLocalMax_le_parabolicBoundary
    {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    {a b : ℝ} {u : ℝ → X → ℝ} {φ : ℝ → ℝ} {L : ℝ}
    (hcont : ContinuousOn (Function.uncurry u) (Icc a b ×ˢ K))
    (hφc : ContinuousOn φ (Icc a b))
    (hdiff : ∀ ⦃t⦄, t ∈ Ioo a b → ∀ ⦃x⦄, x ∈ interior K →
      DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hφd : ∀ ⦃t⦄, t ∈ Ioo a b → DifferentiableAt ℝ φ t)
    (hloc : ∀ ⦃t⦄, t ∈ Ioo a b → ∀ ⦃x⦄, x ∈ interior K → IsLocalMax (u t) x → φ t < u t x →
      deriv (fun s ↦ u s x) t - deriv φ t ≤ L * (u t x - φ t))
    (hinit : ∀ ⦃x⦄, x ∈ K → u a x ≤ φ a)
    (hlat : ∀ ⦃t⦄, t ∈ Icc a b → ∀ ⦃x⦄, x ∈ frontier K → u t x ≤ φ t) :
    ∀ ⦃t⦄, t ∈ Icc a b → ∀ ⦃x⦄, x ∈ K → u t x ≤ φ t := by
  intro t ht x hx
  refine sub_nonpos.mp (hK.nonpos_of_hasDerivWithinAt_lower_contact_le_mul
    (u := fun s y ↦ u s y - φ s) (L := L)
    (hcont.sub (hφc.comp continuousOn_fst fun _ hp ↦ hp.1))
    (fun y hy ↦ sub_nonpos.mpr (hinit hy))
    (fun s hs y hy ↦ sub_nonpos.mpr (hlat hs ⟨subset_closure hy.1, hy.2⟩)) ?_ t ht x hx)
  intro s hs y hy hmax hpos
  have hm : IsLocalMax (u s) y := by
    filter_upwards [hmax] with z hz
    exact (sub_le_sub_iff_right _).mp hz
  exact ⟨fun p ↦ u p y - φ p, _, rfl, Filter.Eventually.of_forall (fun _ ↦ le_rfl),
    ((hdiff hs hy).hasDerivAt.sub (hφd hs).hasDerivAt).hasDerivWithinAt,
    hloc hs hy hm (sub_pos.mp hpos)⟩

end TauCeti

end
