/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Laplacian.DriftMaximumPrinciple
import Mathlib.Analysis.Calculus.Deriv.Shift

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

The proof is the classical one. For `ε > 0` the function `u - εt` is a strict subsolution, so it
cannot attain its maximum over `[0, τ] × K` (for `τ < T`) at a point `(t₀, x₀)` with `t₀ > 0` and
`x₀ ∈ interior K`: there `Δ(u t₀) x₀ ≤ 0` and `∇(u t₀) x₀ = 0` because `x₀` is a spatial local
maximum, while `∂ₜu(t₀, x₀) ≥ ε` because `t₀` is a maximum from the left. Letting `ε → 0` gives
the bound for `t < T`, and continuity carries it to the top `t = T`. Unlike the elliptic
principle for `Δ + b·∇`, no bound on the drift is needed, because the perturbation `εt` does not
depend on the space variable. This perturbation argument only uses, at an interior maximizer, that
a spatial local maximum above the bound forces `∂ₜu ≤ 0`; it is stated in that form, for a compact
subset of any topological space, so that other parabolic operators can share it. Applied to the
weighted difference `e^{-Lt} (u - φ)`, it compares `u` with a time-dependent bound `φ` when the
growth of `u - φ` at its spatial maxima is controlled by `L (u - φ)`, as for a reaction term
which is Lipschitz with constant `L`.

Regularity is only required on the open cylinder `(0, T) × interior K` (`C²` in space,
differentiable in time), together with continuity on the closed cylinder `[0, T] × K`.

## Main declarations

* `TauCeti.le_of_hasDerivAt_nonpos_of_isLocalMax_Icc`: compact-domain weak comparison on an
  arbitrary closed time interval.
* `TauCeti.le_of_deriv_nonpos_of_isLocalMax_le_parabolicBoundary`: the perturbation argument,
  for any operator for which `∂ₜu ≤ 0` at a spatial local maximum above the bound.
* `TauCeti.le_of_hasDerivWithinAt_lower_contact_le_parabolicBoundary`: comparison using
  a backward-time lower barrier at an excessive spatial maximum.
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

/-- **The perturbation argument behind the weak parabolic maximum principle.**

Let `K` be compact, and let `u` be continuous on the closed cylinder `[0, T] × K` and
differentiable in time on the open cylinder `(0, T) × interior K`. Suppose that `∂ₜu ≤ 0` at
every point `(t, x)` of the open cylinder at which `x` is a spatial local maximum of `u t` and
`u t x > m`. If `u ≤ m` on the parabolic boundary, then `u ≤ m` on all of `[0, T] × K`.

Each concrete weak maximum principle supplies the interior hypothesis from its own operator. -/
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
  refine le_of_continuousOn_of_forall_mem_Ico_le hcont hx (hinit hx) (fun τ hτ ↦ ?_) ht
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
    exact hinit hx₀
  by_cases hfr : x₀ ∈ frontier K
  · have := hlat ⟨ht₀.1, ht₀.2.trans hτ.2.le⟩ hfr
    nlinarith
  -- Otherwise `(t₀, x₀)` is a point of the open cylinder, where the maximum cannot exceed `m`.
  by_contra hlt
  have ht₀T : t₀ ∈ Ioo 0 T := ⟨hpos, ht₀.2.trans_lt hτ.2⟩
  have hint : x₀ ∈ interior K := by
    rw [← self_sdiff_frontier]
    exact ⟨hx₀, hfr⟩
  -- In space, `x₀` is a local maximum of `u t₀`.
  have hlocmax : IsLocalMax (u t₀) x₀ :=
    Filter.eventually_of_mem (isOpen_interior.mem_nhds hint) fun y hy ↦ by
      linarith [hmax' ht₀ (interior_subset hy)]
  -- In time, `t₀` maximizes `s ↦ u s x₀ - ε s` from the left, so `∂ₜu ≥ ε > 0`.
  have hg : HasDerivAt (fun s ↦ u s x₀ - ε * s) (deriv (fun s ↦ u s x₀) t₀ - ε) t₀ := by
    simpa using (hdiff ht₀T hint).hasDerivAt.fun_sub ((hasDerivAt_id t₀).const_mul ε)
  have hleft : IsLocalMaxOn (fun s ↦ u s x₀ - ε * s) (Iic t₀) t₀ :=
    Filter.mem_of_superset (Icc_mem_nhdsLE hpos) fun s hs ↦ hmax' ⟨hs.1, hs.2.trans ht₀.2⟩ hx₀
  linarith [hleft.hasDerivWithinAt_Iic_nonneg hg.hasDerivWithinAt,
    hloc ht₀T hint hlocmax (by nlinarith)]

open Filter in
open scoped Topology in
/-- A continuous function bounded on the parabolic boundary of a compact cylinder is bounded
throughout it when every excessive spatial local maximum admits a backward-time lower barrier
with strictly negative left derivative. -/
theorem le_of_hasDerivWithinAt_lower_contact_le_parabolicBoundary (hK : IsCompact K) {B : ℝ}
    (hcont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ K))
    (hinit : ∀ x ∈ K, u 0 x ≤ B)
    (hside : ∀ t ∈ Icc 0 T, ∀ x ∈ K \ interior K, u t x ≤ B)
    (hcontact : ∀ t ∈ Ioo 0 T, ∀ x ∈ interior K, IsLocalMax (u t) x → B < u t x →
      ∃ (ψ : ℝ → ℝ) (v : ℝ), ψ t = u t x ∧ (∀ᶠ s in 𝓝[≤] t, ψ s ≤ u s x) ∧
        HasDerivWithinAt ψ v (Iic t) t ∧ v < 0) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ K, u t x ≤ B := by
  intro t ht x hx
  refine le_of_continuousOn_of_forall_mem_Ico_le hcont hx (hinit x hx) ?_ ht
  intro τ hτ
  have hsub : Icc 0 τ ×ˢ K ⊆ Icc 0 T ×ˢ K := prod_mono (Icc_subset_Icc_right hτ.2.le) le_rfl
  obtain ⟨⟨s, y⟩, ⟨hs, hy⟩, hmax⟩ := (isCompact_Icc.prod hK).exists_isMaxOn
    ⟨(τ, x), ⟨hτ.1, le_rfl⟩, hx⟩ (hcont.mono hsub)
  refine (isMaxOn_iff.mp hmax (τ, x) ⟨⟨hτ.1, le_rfl⟩, hx⟩).trans ?_
  simp only [Function.uncurry_apply_pair]
  rcases hs.1.eq_or_lt with h0 | hs0
  · have hzero : s = 0 := h0.symm
    rw [hzero]
    exact hinit y hy
  by_cases hyi : y ∈ interior K
  · by_contra! hB
    have hsp : IsLocalMax (u s) y := Filter.eventually_of_mem (isOpen_interior.mem_nhds hyi)
      fun z hz ↦ isMaxOn_iff.mp hmax (s, z) ⟨hs, interior_subset hz⟩
    obtain ⟨ψ, v, heq, hψ, hd, hv⟩ := hcontact s ⟨hs0, hs.2.trans_lt hτ.2⟩ y hyi hsp hB
    have hleft : IsLocalMaxOn ψ (Iic s) s := by
      filter_upwards [Icc_mem_nhdsLE hs0, hψ] with z hz hzψ
      rw [heq]
      exact hzψ.trans (isMaxOn_iff.mp hmax (z, y) ⟨⟨hz.1, hz.2.trans hs.2⟩, hy⟩)
    exact hv.not_ge (hleft.hasDerivWithinAt_Iic_nonneg hd)
  exact hside s ⟨hs.1, hs.2.trans hτ.2.le⟩ y ⟨hy, hyi⟩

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

/-- Compact-domain parabolic comparison on an arbitrary closed time interval. -/
theorem le_of_hasDerivAt_nonpos_of_isLocalMax_Icc
    {X : Type*} [TopologicalSpace X] {C : Set X} (hC : IsCompact C)
    {a b : ℝ} {u v : ℝ → X → ℝ}
    (hcont : ContinuousOn (Function.uncurry u) (Icc a b ×ˢ C))
    (hderiv : ∀ t ∈ Ioo a b, ∀ x ∈ interior C, HasDerivAt (fun s ↦ u s x) (v t x) t)
    (hloc : ∀ t ∈ Ioo a b, ∀ x ∈ interior C, IsLocalMax (u t) x → 0 < u t x → v t x ≤ 0)
    (hinit : ∀ x ∈ C, u a x ≤ 0)
    (hlat : ∀ t ∈ Icc a b, ∀ x ∈ frontier C, u t x ≤ 0) :
    ∀ t ∈ Icc a b, ∀ x ∈ C, u t x ≤ 0 := by
  have hshift : MapsTo (fun s : ℝ ↦ a + s) (Icc 0 (b - a)) (Icc a b) := by
    intro s hs
    constructor <;> linarith [hs.1, hs.2]
  have hc : ContinuousOn (fun p : ℝ × X ↦ u (a + p.1) p.2)
      (Icc 0 (b - a) ×ˢ C) :=
    hcont.comp ((continuous_const.add continuous_fst).prodMk continuous_snd).continuousOn
      (fun p hp ↦ ⟨hshift hp.1, hp.2⟩)
  have htime {s : ℝ} (hs : s ∈ Ioo 0 (b - a)) : a + s ∈ Ioo a b := by
    constructor <;> linarith [hs.1, hs.2]
  have hd {s : ℝ} (hs : s ∈ Ioo 0 (b - a)) {x : X} (hx : x ∈ interior C) :
      HasDerivAt (fun r ↦ u (a + r) x) (v (a + s) x) s := by
    simpa only [Function.comp_def, mul_one] using
      (hderiv (a + s) (htime hs) x hx).comp s ((hasDerivAt_id s).const_add a)
  have h := TauCeti.le_of_deriv_nonpos_of_isLocalMax_le_parabolicBoundary
    (u := fun s x ↦ u (a + s) x) (T := b - a) (m := 0) hC hc
    (fun _ hs _ hx ↦ (hd hs hx).differentiableAt)
    (fun _ hs _ hx hmax hpos ↦ by
      rw [(hd hs hx).deriv]
      exact hloc _ (htime hs) _ hx hmax hpos)
    (fun x hx ↦ by simpa only [add_zero] using hinit x hx)
    (fun s hs x hx ↦ hlat _ (hshift hs) x hx)
  intro t ht x hx
  have ht' : t - a ∈ Icc 0 (b - a) := by constructor <;> linarith [ht.1, ht.2]
  simpa only [add_sub_cancel] using h ht' hx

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
  -- Apply the constant-bound comparison to `w = e^{-Lt} (u - φ)` with the bound `0`.
  have hexp (s : ℝ) : HasDerivAt (fun r ↦ Real.exp (-L * r)) (Real.exp (-L * s) * -L) s := by
    simpa using ((hasDerivAt_id s).const_mul (-L)).exp
  have hw := le_of_hasDerivAt_nonpos_of_isLocalMax_Icc hK
    (u := fun s y ↦ Real.exp (-L * s) * (u s y - φ s))
    (v := fun s y ↦ Real.exp (-L * s) * -L * (u s y - φ s) +
      Real.exp (-L * s) * (deriv (fun r ↦ u r y) s - deriv φ s))
    ((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).continuousOn.mul
      (hcont.sub (hφc.comp continuousOn_fst fun _ hp ↦ hp.1)))
    (fun t ht x hx ↦ (hexp t).mul ((hdiff ht hx).hasDerivAt.sub (hφd ht).hasDerivAt))
    (fun t ht x hx hmax hpos ↦ by
      have he := Real.exp_pos (-L * t)
      have hlt : φ t < u t x := sub_pos.mp (pos_of_mul_pos_right hpos he.le)
      -- A spatial local maximum of `w t` is one of `u t`, since `w t` is an increasing affine
      -- function of `u t`.
      have hmax' : IsLocalMax (u t) x := by
        filter_upwards [hmax] with y hy
        exact sub_le_sub_iff_right _ |>.mp (le_of_mul_le_mul_left hy he)
      have := mul_nonpos_of_nonneg_of_nonpos he.le (sub_nonpos.mpr (hloc ht hx hmax' hlt))
      linarith)
    (fun x hx ↦ mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (hinit hx)))
    (fun t ht x hx ↦ mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (sub_nonpos.mpr (hlat ht hx)))
  intro t ht x hx
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right (hw t ht x hx) (Real.exp_pos _))

end TauCeti

end
