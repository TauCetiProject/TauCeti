/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import TauCeti.Analysis.ODE.Wronskian
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Analysis.Calculus.InverseFunctionTheorem.Zeros
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Sturm's comparison and separation theorems

For real solutions of the Sturm–Liouville equation `(p y')' + q y = 0` on an interval, written out
as `p y'' + p' y' + q y = 0`, this file proves the two classical theorems of Sturm on the zeros of
solutions.

*Comparison.* Let `u` solve the equation with `q = q₁` and `v` with `q = q₂`, where `p > 0` and
`q₁ ≤ q₂` on `(a, b)`, and let `a < b` be consecutive zeros of `u`. Then `v` has a zero in
`(a, b)`, unless `q₁ = q₂` on `(a, b)` and `v` is a constant multiple of `u` on `[a, b]`. The proof
follows the product `W = p (u v' - u' v)` of `p` with the Wronskian. By Lagrange's identity
(`TauCeti.hasDerivAt_mul_wronskian_of_sturmLiouville`) its derivative is `(q₁ - q₂) u v`. If `v`
has no zero in `(a, b)`, then `u v` has a constant sign `σ` there, so `σ W` is antitone on
`[a, b]`; at the zeros `a`, `b` of `u` the signs of `(u v)'` force `σ W(a) ≤ 0 ≤ σ W(b)`, so `W`
vanishes on `[a, b]`, which gives `q₁ = q₂` and `(v / u)' = 0` on `(a, b)`.

*Separation.* If the Wronskian `u v' - u' v` of two differentiable functions has no zero on
`[a, b]` and `v(a) = v(b) = 0`, then `u` has a zero in `(a, b)`: otherwise Rolle's theorem applied
to `v / u` produces a zero of the Wronskian. For two solutions of the same equation the product
`p (u v' - u' v)` is constant by Abel's identity, so this applies to every pair of solutions whose
product `p (u v' - u' v)` is nonzero at one point, and the zeros of such solutions interlace:
between two consecutive zeros of one lies exactly one zero of the other.

*Simple zeros and the zero count.* Where `p ≠ 0` and `q` is continuous, a solution `u` with
`u(x₀) = u'(x₀) = 0` vanishes identically, since the vector `(u, p u')` satisfies a linear
Grönwall bound. So the zeros of a nontrivial solution on an interval `I` are simple, and finitely
many in `I` when they lie in a compact subset of `I`. For a family of nontrivial solutions
depending continuously on a parameter, together with their derivatives, whose zeros stay away from
the ends of the interval locally uniformly in the parameter, the number of zeros is therefore a
locally constant function of the parameter
(`TauCeti.continuousOn_ncard_setOf_eq_zero_of_sturmLiouville`, an instance of the stability of
nondegenerate zeros `IsCompact.eventually_ncard_sep_eq_zero_eq`).

These theorems are the tools for locating and counting the real zeros of the Bessel and the
Legendre functions; for the Legendre functions the equation is `((1 - x²) y')' + q y = 0` on a
subinterval of `(-1, 1)`, and, multiplied by `-1`, on a subinterval of `(1, ∞)`. The theorems on
simple zeros and the zero count assume only `p ≠ 0`, so they apply to `p = 1 - x²` on both.

## Main results

* `TauCeti.exists_mem_Ioo_eq_zero_or_eq_mul_of_sturmLiouville`: **Sturm's comparison theorem**.
* `TauCeti.exists_mem_Ioo_eq_zero_of_sturmLiouville_of_lt`: the comparison theorem when
  `q₁ < q₂` at some point of `(a, b)`.
* `TauCeti.exists_mem_Ioo_eq_zero_of_wronskian_ne_zero`: between two zeros of `v` lies a zero
  of `u` when the Wronskian of `u` and `v` does not vanish.
* `TauCeti.existsUnique_mem_Ioo_eq_zero_of_sturmLiouville`: **Sturm's separation theorem**:
  between two consecutive zeros of a solution `u` lies exactly one zero of every solution `v`
  whose product `p (u v' - u' v)` is nonzero at one point.
* `TauCeti.eqOn_zero_of_sturmLiouville`: a solution vanishing together with its derivative at one
  point vanishes identically.
* `TauCeti.deriv_ne_zero_of_sturmLiouville`: the zeros of a nontrivial solution are simple.
* `TauCeti.finite_setOf_eq_zero_of_sturmLiouville`: a nontrivial solution whose zeros in `I` lie
  in a compact subset of `I` has finitely many zeros in `I`.
* `TauCeti.continuousOn_ncard_setOf_eq_zero_of_sturmLiouville`: **continuity of the zero count**
  of a family of solutions with fixed behaviour at the ends of the interval.

## References

* R. Beals and R. Wong, *Special Functions: A Graduate Text*, Cambridge University Press, 2010,
  Theorem 3.3.3.
* N. M. Temme, *Special Functions: An Introduction to the Classical Functions of Mathematical
  Physics*, Wiley, 1996, §4.3, Theorem 4.4.
* NIST *Digital Library of Mathematical Functions*, §14.16, <https://dlmf.nist.gov/14.16>, for the
  zeros of the Legendre functions.
-/

public section

open Set Filter Topology

namespace TauCeti

variable {p p' q q₁ q₂ u v : ℝ → ℝ} {a b : ℝ}

/-- The core of Sturm's comparison theorem: if `u` vanishes at `a` and `b` and `u v` has the
sign of `σ` on `(a, b)`, then the product `p (u v' - u' v)` of `p` with the Wronskian vanishes
on `[a, b]`. -/
private theorem mul_wronskian_eq_zero_of_sturmLiouville {σ : ℝ} (hab : a < b)
    (hp : ∀ x ∈ Icc a b, HasDerivAt p (p' x) x) (hp₀ : ∀ x ∈ Ioo a b, 0 < p x)
    (hu : ∀ x ∈ Icc a b, DifferentiableAt ℝ u x)
    (hu' : ∀ x ∈ Icc a b, DifferentiableAt ℝ (deriv u) x)
    (hv : ∀ x ∈ Icc a b, DifferentiableAt ℝ v x)
    (hv' : ∀ x ∈ Icc a b, DifferentiableAt ℝ (deriv v) x)
    (huq : ∀ x ∈ Icc a b, p x * deriv (deriv u) x + p' x * deriv u x + q₁ x * u x = 0)
    (hvq : ∀ x ∈ Icc a b, p x * deriv (deriv v) x + p' x * deriv v x + q₂ x * v x = 0)
    (hq : ∀ x ∈ Ioo a b, q₁ x ≤ q₂ x) (hua : u a = 0) (hub : u b = 0)
    (hσ : ∀ x ∈ Ioo a b, 0 < σ * (u x * v x)) {x : ℝ} (hx : x ∈ Icc a b) :
    p x * (u x * deriv v x - deriv u x * v x) = 0 := by
  have ha : a ∈ Icc a b := left_mem_Icc.2 hab.le
  have hb : b ∈ Icc a b := right_mem_Icc.2 hab.le
  -- `σ W` is antitone on `[a, b]`, by Lagrange's identity.
  have hW (y : ℝ) (hy : y ∈ Icc a b) := (hasDerivAt_mul_wronskian_of_sturmLiouville (hp y hy)
    (hu y hy) (hu' y hy) (hv y hy) (hv' y hy) (huq y hy) (hvq y hy)).const_mul σ
  have hanti : AntitoneOn (fun y ↦ σ * (p y * (u y * deriv v y - deriv u y * v y))) (Icc a b) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun y ↦ σ * ((q₁ y - q₂ y) * u y * v y))
      (convex_Icc a b)
      (fun y hy ↦ (hW y hy).continuousAt.continuousWithinAt) (fun y hy ↦ ?_) (fun y hy ↦ ?_)
    · rw [interior_Icc] at hy ⊢
      exact (hW y (Ioo_subset_Icc_self hy)).hasDerivWithinAt
    · rw [interior_Icc] at hy
      nlinarith [hq y hy, hσ y hy]
  -- The derivative of `σ u v` is nonnegative at `a` and nonpositive at `b`.
  have hg (y : ℝ) (hy : y ∈ Icc a b) : HasDerivAt (fun x ↦ σ * (u x * v x))
      (σ * (deriv u y * v y + u y * deriv v y)) y :=
    ((hu y hy).hasDerivAt.mul (hv y hy).hasDerivAt).const_mul σ
  have hga : 0 ≤ σ * (deriv u a * v a) := by
    have := (hasDerivAt_iff_tendsto_slope_left_right.1 (hg a ha)).2
    rw [hua, zero_mul, add_zero] at this
    refine ge_of_tendsto this ?_
    filter_upwards [Ioo_mem_nhdsGT hab] with y hy
    rw [slope_def_field, hua]
    simpa using div_nonneg (hσ y hy).le (sub_nonneg.2 hy.1.le)
  have hgb : σ * (deriv u b * v b) ≤ 0 := by
    have := (hasDerivAt_iff_tendsto_slope_left_right.1 (hg b hb)).1
    rw [hub, zero_mul, add_zero] at this
    refine le_of_tendsto this ?_
    filter_upwards [Ioo_mem_nhdsLT hab] with y hy
    rw [slope_def_field, hub]
    simpa using div_nonpos_of_nonneg_of_nonpos (hσ y hy).le (sub_nonpos.2 hy.2.le)
  -- Hence `σ W(a) ≤ 0 ≤ σ W(b)`, and `σ W` vanishes on `[a, b]`.
  have h₁ := hanti ha hx hx.1
  have h₂ := hanti hx hb hx.2
  have hσ₀ : σ ≠ 0 := by
    rintro rfl
    simpa using hσ ((a + b) / 2) ⟨by linarith, by linarith⟩
  -- `p ≥ 0` at the endpoints, by continuity.
  have hp₀' (y : ℝ) (hy : y ∈ Icc a b) : 0 ≤ p y := by
    rw [← closure_Ioo hab.ne] at hy
    refine le_on_closure (fun y hy ↦ (hp₀ y hy).le) continuousOn_const (fun y hy ↦ ?_) hy
    rw [closure_Ioo hab.ne] at hy
    exact (hp y hy).continuousAt.continuousWithinAt
  simp only [hua, hub] at h₁ h₂
  refine (mul_eq_zero.1 (le_antisymm ?_ ?_)).resolve_left hσ₀
  · nlinarith [hp₀' a ha]
  · nlinarith [hp₀' b hb]

/-- **Sturm's comparison theorem.** Let `u` solve `p y'' + p' y' + q₁ y = 0` and `v` solve
`p y'' + p' y' + q₂ y = 0` on `[a, b]`, where `p > 0` and `q₁ ≤ q₂` on `(a, b)`, and let `a < b` be
consecutive zeros of `u`. Then `v` has a zero in `(a, b)`, unless `q₁ = q₂` on `(a, b)` and `v`
is a constant multiple of `u` on `[a, b]`. -/
theorem exists_mem_Ioo_eq_zero_or_eq_mul_of_sturmLiouville (hab : a < b)
    (hp : ∀ x ∈ Icc a b, HasDerivAt p (p' x) x) (hp₀ : ∀ x ∈ Ioo a b, 0 < p x)
    (hu : ∀ x ∈ Icc a b, DifferentiableAt ℝ u x)
    (hu' : ∀ x ∈ Icc a b, DifferentiableAt ℝ (deriv u) x)
    (hv : ∀ x ∈ Icc a b, DifferentiableAt ℝ v x)
    (hv' : ∀ x ∈ Icc a b, DifferentiableAt ℝ (deriv v) x)
    (huq : ∀ x ∈ Icc a b, p x * deriv (deriv u) x + p' x * deriv u x + q₁ x * u x = 0)
    (hvq : ∀ x ∈ Icc a b, p x * deriv (deriv v) x + p' x * deriv v x + q₂ x * v x = 0)
    (hq : ∀ x ∈ Ioo a b, q₁ x ≤ q₂ x) (hua : u a = 0) (hub : u b = 0)
    (hu₀ : ∀ x ∈ Ioo a b, u x ≠ 0) :
    (∃ x ∈ Ioo a b, v x = 0) ∨ (EqOn q₁ q₂ (Ioo a b) ∧ ∃ k : ℝ, ∀ x ∈ Icc a b, v x = k * u x) := by
  by_cases hv₀ : ∃ x ∈ Ioo a b, v x = 0
  · exact Or.inl hv₀
  push Not at hv₀
  have huv (x : ℝ) (hx : x ∈ Ioo a b) : u x * v x ≠ 0 := mul_ne_zero (hu₀ x hx) (hv₀ x hx)
  -- `u v` has the constant sign `σ = u(m) v(m)` on `(a, b)`, by the intermediate value theorem.
  obtain ⟨m, hm⟩ := nonempty_Ioo.2 hab
  have hcont : ContinuousOn (fun x ↦ u m * v m * (u x * v x)) (Ioo a b) := fun x hx ↦
    (((hu x (Ioo_subset_Icc_self hx)).continuousAt.mul
      (hv x (Ioo_subset_Icc_self hx)).continuousAt).const_mul _).continuousWithinAt
  have hσ (x : ℝ) (hx : x ∈ Ioo a b) : 0 < u m * v m * (u x * v x) := by
    by_contra! h
    obtain ⟨y, hy, hy₀⟩ := isPreconnected_Ioo.intermediate_value₂ hx hm hcont continuousOn_const h
      (mul_self_nonneg _)
    exact mul_ne_zero (huv m hm) (huv y hy) hy₀
  have hW (x : ℝ) (hx : x ∈ Icc a b) : p x * (u x * deriv v x - deriv u x * v x) = 0 :=
    mul_wronskian_eq_zero_of_sturmLiouville hab hp hp₀ hu hu' hv hv' huq hvq hq hua hub hσ hx
  have hW' (x : ℝ) (hx : x ∈ Ioo a b) : u x * deriv v x - deriv u x * v x = 0 :=
    (mul_eq_zero.1 (hW x (Ioo_subset_Icc_self hx))).resolve_left (hp₀ x hx).ne'
  refine Or.inr ⟨fun x hx ↦ ?_, v m / u m, ?_⟩
  · -- Lagrange's identity gives `(q₁ - q₂) u v = 0`, as the derivative of `W = 0` near `x`.
    have hx' := Ioo_subset_Icc_self hx
    have h0 : HasDerivAt (fun x ↦ p x * (u x * deriv v x - deriv u x * v x)) 0 x :=
      (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq <| by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using hW y (Ioo_subset_Icc_self hy)
    have := (hasDerivAt_mul_wronskian_of_sturmLiouville (hp x hx') (hu x hx') (hu' x hx')
      (hv x hx') (hv' x hx') (huq x hx') (hvq x hx')).unique h0
    rw [mul_assoc] at this
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (huv x hx))
  · -- `v / u` has derivative `(u v' - u' v) / u² = 0` on `(a, b)`, so it is constant there.
    have hd (x : ℝ) (hx : x ∈ Ioo a b) : HasDerivAt (fun y ↦ v y / u y) 0 x := by
      have hx' := Ioo_subset_Icc_self hx
      convert HasDerivAt.fun_div (hv x hx').hasDerivAt (hu x hx').hasDerivAt (hu₀ x hx) using 1
      rw [eq_comm, div_eq_zero_iff]
      exact Or.inl (by linear_combination hW' x hx)
    have hk (x : ℝ) (hx : x ∈ Ioo a b) : v x = v m / u m * u x := by
      rw [← isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun y hy ↦ (hd y hy).differentiableAt.differentiableWithinAt)
        (fun y hy ↦ (hd y hy).deriv) hx hm, div_mul_cancel₀ _ (hu₀ x hx)]
    have hvc : ContinuousOn v (Icc a b) := fun x hx ↦ (hv x hx).continuousAt.continuousWithinAt
    have huc : ContinuousOn (fun x ↦ v m / u m * u x) (Icc a b) := fun x hx ↦
      ((hu x hx).continuousAt.const_mul _).continuousWithinAt
    exact fun x hx ↦ EqOn.of_subset_closure hk hvc huc Ioo_subset_Icc_self
      (closure_Ioo hab.ne).ge hx

/-- **Sturm's comparison theorem**, strict form: if moreover `q₁ < q₂` at some point of `(a, b)`,
then `v` has a zero in `(a, b)`. -/
theorem exists_mem_Ioo_eq_zero_of_sturmLiouville_of_lt (hab : a < b)
    (hp : ∀ x ∈ Icc a b, HasDerivAt p (p' x) x) (hp₀ : ∀ x ∈ Ioo a b, 0 < p x)
    (hu : ∀ x ∈ Icc a b, DifferentiableAt ℝ u x)
    (hu' : ∀ x ∈ Icc a b, DifferentiableAt ℝ (deriv u) x)
    (hv : ∀ x ∈ Icc a b, DifferentiableAt ℝ v x)
    (hv' : ∀ x ∈ Icc a b, DifferentiableAt ℝ (deriv v) x)
    (huq : ∀ x ∈ Icc a b, p x * deriv (deriv u) x + p' x * deriv u x + q₁ x * u x = 0)
    (hvq : ∀ x ∈ Icc a b, p x * deriv (deriv v) x + p' x * deriv v x + q₂ x * v x = 0)
    (hq : ∀ x ∈ Ioo a b, q₁ x ≤ q₂ x) (hlt : ∃ x ∈ Ioo a b, q₁ x < q₂ x)
    (hua : u a = 0) (hub : u b = 0) (hu₀ : ∀ x ∈ Ioo a b, u x ≠ 0) :
    ∃ x ∈ Ioo a b, v x = 0 := by
  refine (exists_mem_Ioo_eq_zero_or_eq_mul_of_sturmLiouville hab hp hp₀ hu hu' hv hv' huq hvq hq
    hua hub hu₀).resolve_right fun ⟨h, _⟩ ↦ ?_
  obtain ⟨x, hx, hlt⟩ := hlt
  exact hlt.ne (h hx)

/-- Between two zeros of `v` lies a zero of `u` when the Wronskian `u v' - u' v` has no zero on
the closed interval. -/
theorem exists_mem_Ioo_eq_zero_of_wronskian_ne_zero (hab : a < b) (hu : ContinuousOn u (Icc a b))
    (hu' : DifferentiableOn ℝ u (Ioo a b)) (hv : ContinuousOn v (Icc a b))
    (hv' : DifferentiableOn ℝ v (Ioo a b))
    (hW : ∀ x ∈ Icc a b, u x * deriv v x - deriv u x * v x ≠ 0) (hva : v a = 0) (hvb : v b = 0) :
    ∃ x ∈ Ioo a b, u x = 0 := by
  by_contra! hu₀
  -- At the endpoints `v = 0`, so the Wronskian is `u v'`, and `u ≠ 0` there too.
  have hu₀' (x : ℝ) (hx : x ∈ Icc a b) : u x ≠ 0 := by
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hx with rfl | rfl | hx
    · exact fun h ↦ hW x (left_mem_Icc.2 hab.le) (by simp [h, hva])
    · exact fun h ↦ hW x (right_mem_Icc.2 hab.le) (by simp [h, hvb])
    · exact hu₀ x hx
  obtain ⟨c, hc, hc₀⟩ := exists_deriv_eq_zero hab (hv.div hu hu₀') (by simp [hva, hvb])
  have hcn : Ioo a b ∈ 𝓝 c := Ioo_mem_nhds hc.1 hc.2
  rw [deriv_div (hv'.differentiableAt hcn) (hu'.differentiableAt hcn) (hu₀ c hc),
    div_eq_zero_iff, or_iff_left (pow_ne_zero 2 (hu₀ c hc))] at hc₀
  exact hW c (Ioo_subset_Icc_self hc) (by linear_combination hc₀)

/-- **Sturm's separation theorem.** Let `u` and `v` solve the same equation
`p y'' + p' y' + q y = 0` on an open preconnected set `V`, with `p (u v' - u' v)` nonzero at one
point of `V`. If `a < b` are consecutive zeros of `u` with `[a, b] ⊆ V`, then `v` has exactly one
zero in `(a, b)`. -/
theorem existsUnique_mem_Ioo_eq_zero_of_sturmLiouville {V : Set ℝ} (hV : IsOpen V)
    (hVc : IsPreconnected V) (hp : ∀ x ∈ V, HasDerivAt p (p' x) x)
    (hu : DifferentiableOn ℝ u V) (hu' : DifferentiableOn ℝ (deriv u) V)
    (hv : DifferentiableOn ℝ v V) (hv' : DifferentiableOn ℝ (deriv v) V)
    (huq : ∀ x ∈ V, p x * deriv (deriv u) x + p' x * deriv u x + q x * u x = 0)
    (hvq : ∀ x ∈ V, p x * deriv (deriv v) x + p' x * deriv v x + q x * v x = 0)
    {x₀ : ℝ} (hx₀ : x₀ ∈ V) (hW : p x₀ * (u x₀ * deriv v x₀ - deriv u x₀ * v x₀) ≠ 0)
    (hab : a < b) (habV : Icc a b ⊆ V) (hua : u a = 0) (hub : u b = 0)
    (hu₀ : ∀ x ∈ Ioo a b, u x ≠ 0) :
    ∃! x, x ∈ Ioo a b ∧ v x = 0 := by
  have hW' (x : ℝ) (hx : x ∈ V) : u x * deriv v x - deriv u x * v x ≠ 0 :=
    wronskian_ne_zero_of_sturmLiouville hV hVc hp hu hu' hv hv' huq hvq hx₀ hx hW
  -- Between any two zeros `c < d` in `V` of one of `u`, `v` lies a zero of the other.
  have hsep {f g : ℝ → ℝ} (hf : DifferentiableOn ℝ f V) (hg : DifferentiableOn ℝ g V)
      (hfg : ∀ x ∈ V, f x * deriv g x - deriv f x * g x ≠ 0) {c d : ℝ} (hcd : c < d)
      (hcdV : Icc c d ⊆ V) (hgc : g c = 0) (hgd : g d = 0) : ∃ x ∈ Ioo c d, f x = 0 :=
    exists_mem_Ioo_eq_zero_of_wronskian_ne_zero hcd (hf.mono hcdV).continuousOn
      ((hf.mono hcdV).mono Ioo_subset_Icc_self) (hg.mono hcdV).continuousOn
      ((hg.mono hcdV).mono Ioo_subset_Icc_self) (fun x hx ↦ hfg x (hcdV hx)) hgc hgd
  obtain ⟨x, hx, hvx⟩ := hsep hv hu
    (fun x hx h ↦ hW' x hx (by linear_combination -h)) hab habV hua hub
  refine ⟨x, ⟨hx, hvx⟩, fun y ⟨hy, hvy⟩ ↦ ?_⟩
  -- A second zero `y ≠ x` of `v` in `(a, b)` would give a zero of `u` between `x` and `y`.
  have hsub {c d : ℝ} (hc : c ∈ Ioo a b) (hd : d ∈ Ioo a b) : Icc c d ⊆ V :=
    (Icc_subset_Ioo hc.1 hd.2).trans (Ioo_subset_Icc_self.trans habV)
  rcases lt_trichotomy y x with hyx | rfl | hxy
  · obtain ⟨z, hz, huz⟩ := hsep hu hv hW' hyx (hsub hy hx) hvy hvx
    exact absurd huz (hu₀ z ⟨hy.1.trans hz.1, hz.2.trans hx.2⟩)
  · rfl
  · obtain ⟨z, hz, huz⟩ := hsep hu hv hW' hxy (hsub hx hy) hvx hvy
    exact absurd huz (hu₀ z ⟨hx.1.trans hz.1, hz.2.trans hy.2⟩)

/-- **Uniqueness for the Sturm–Liouville equation.** Let `u` solve `p y'' + p' y' + q y = 0` on an
interval `I`, where `p` is differentiable with `p ≠ 0` on `I` and `q` is continuous on `I`. If `u`
and `u'` both vanish at a point of `I`, then `u` vanishes on `I`. -/
theorem eqOn_zero_of_sturmLiouville {I : Set ℝ} (hI : I.OrdConnected)
    (hp : ∀ x ∈ I, HasDerivAt p (p' x) x) (hp₀ : ∀ x ∈ I, p x ≠ 0) (hq : ContinuousOn q I)
    (hu : ∀ x ∈ I, DifferentiableAt ℝ u x) (hu' : ∀ x ∈ I, DifferentiableAt ℝ (deriv u) x)
    (huq : ∀ x ∈ I, p x * deriv (deriv u) x + p' x * deriv u x + q x * u x = 0)
    {x₀ : ℝ} (hx₀ : x₀ ∈ I) (hu₀ : u x₀ = 0) (hu₁ : deriv u x₀ = 0) : EqOn u 0 I := by
  intro x hx
  have hJ : uIcc x₀ x ⊆ I := hI.uIcc_subset hx₀ hx
  -- Bounds for `1 / p` and `q` on `uIcc x₀ x`.
  have hpc : ContinuousOn (fun s ↦ (p s)⁻¹) (uIcc x₀ x) := fun s hs ↦
    ((hp s (hJ hs)).continuousAt.inv₀ (hp₀ s (hJ hs))).continuousWithinAt
  obtain ⟨K₁, hK₁⟩ := isCompact_uIcc.exists_bound_of_continuousOn hpc
  obtain ⟨K₂, hK₂⟩ := isCompact_uIcc.exists_bound_of_continuousOn (hq.mono hJ)
  -- `(u, p u')` has derivative `(u', -q u)`, of norm at most `max K₁ K₂` times its own norm.
  have hderiv (s : ℝ) (hs : s ∈ I) :
      HasDerivAt (fun r ↦ (u r, p r * deriv u r)) (deriv u s, -(q s * u s)) s := by
    refine ((hu s hs).hasDerivAt.prodMk ((hp s hs).mul (hu' s hs).hasDerivAt)).congr_deriv ?_
    rw [Prod.mk.injEq]
    exact ⟨rfl, by linear_combination huq s hs⟩
  have hbound (s : ℝ) (hs : s ∈ uIcc x₀ x) :
      ‖(deriv u s, -(q s * u s))‖ ≤ max K₁ K₂ * ‖(u s, p s * deriv u s)‖ := by
    have h₁ := hK₁ s hs
    have h₂ := hK₂ s hs
    simp only [Prod.norm_def, Real.norm_eq_abs, abs_neg] at h₁ h₂ ⊢
    have hu's : |deriv u s| = |(p s)⁻¹| * |p s * deriv u s| := by
      rw [← abs_mul, inv_mul_cancel_left₀ (hp₀ s (hJ hs))]
    rw [hu's, abs_mul (q s)]
    have hK : 0 ≤ max K₁ K₂ := (abs_nonneg _).trans (h₂.trans (le_max_right _ _))
    exact max_le
      (mul_le_mul (h₁.trans (le_max_left _ _)) (le_max_right _ _) (abs_nonneg _) hK)
      (mul_le_mul (h₂.trans (le_max_right _ _)) (le_max_left _ _) (abs_nonneg _) hK)
  have h := eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc (a := x₀ ⊓ x) (b := x₀ ⊔ x)
    (fun s hs ↦ (hderiv s (hJ hs)).hasDerivWithinAt) hbound left_mem_uIcc
    (by simp [hu₀, hu₁]) x right_mem_uIcc
  exact congrArg Prod.fst h

/-- **The zeros of a nontrivial solution are simple.** Let `u` solve `p y'' + p' y' + q y = 0` on
an interval `I`, where `p` is differentiable with `p ≠ 0` on `I` and `q` is continuous on `I`. If
`u` does not vanish identically on `I`, then `u' ≠ 0` at every zero of `u` in `I`. -/
theorem deriv_ne_zero_of_sturmLiouville {I : Set ℝ} (hI : I.OrdConnected)
    (hp : ∀ x ∈ I, HasDerivAt p (p' x) x) (hp₀ : ∀ x ∈ I, p x ≠ 0) (hq : ContinuousOn q I)
    (hu : ∀ x ∈ I, DifferentiableAt ℝ u x) (hu' : ∀ x ∈ I, DifferentiableAt ℝ (deriv u) x)
    (huq : ∀ x ∈ I, p x * deriv (deriv u) x + p' x * deriv u x + q x * u x = 0)
    (hne : ∃ x ∈ I, u x ≠ 0) {x₀ : ℝ} (hx₀ : x₀ ∈ I) (hu₀ : u x₀ = 0) : deriv u x₀ ≠ 0 := by
  intro hu₁
  obtain ⟨x, hx, hux⟩ := hne
  exact hux (eqOn_zero_of_sturmLiouville hI hp hp₀ hq hu hu' huq hx₀ hu₀ hu₁ hx)

/-- A nontrivial solution of `p y'' + p' y' + q y = 0` on an interval `I`, where `p` is
differentiable with `p ≠ 0` on `I` and `q` is continuous on `I`, whose zeros in `I` lie in a
compact set `C ⊆ I`, has only finitely many zeros in `I`. -/
theorem finite_setOf_eq_zero_of_sturmLiouville {I C : Set ℝ} (hI : I.OrdConnected)
    (hp : ∀ x ∈ I, HasDerivAt p (p' x) x) (hp₀ : ∀ x ∈ I, p x ≠ 0) (hq : ContinuousOn q I)
    (hu : ∀ x ∈ I, DifferentiableAt ℝ u x) (hu' : ∀ x ∈ I, DifferentiableAt ℝ (deriv u) x)
    (huq : ∀ x ∈ I, p x * deriv (deriv u) x + p' x * deriv u x + q x * u x = 0)
    (hne : ∃ x ∈ I, u x ≠ 0) (hC : IsCompact C) (hCI : C ⊆ I) (hzero : ∀ x ∈ I \ C, u x ≠ 0) :
    {x ∈ I | u x = 0}.Finite := by
  refine (hC.finite_inter_preimage_of_isInvertible_fderiv (𝕜 := ℝ) (y := 0)
    (fun x hx ↦ (hu x (hCI hx)).continuousAt.continuousWithinAt) fun x hx ↦ ?_).subset
    fun x hx ↦ ⟨by_contra fun h ↦ hzero x ⟨hx.1, h⟩ hx.2, hx.2⟩
  rw [← toSpanSingleton_deriv, ContinuousLinearMap.isInvertible_toSpanSingleton_iff]
  exact deriv_ne_zero_of_sturmLiouville hI hp hp₀ hq hu hu' huq hne (hCI hx.1) hx.2

/-- **Continuity of the zero count.** Let `y t`, for `t` in a set `T` of parameters, be nontrivial
solutions of `p y'' + p' y' + q t y = 0` on an open interval `I`, where `p` is differentiable with
`p ≠ 0` on `I` and each `q t` is continuous on `I`. Suppose that `(t, x) ↦ y t x` and
`(t, x) ↦ (y t)' x` are continuous on `T × I`, and that the zeros stay away from the ends of `I`
locally uniformly in `t`: near each parameter the zeros of `y t` lie in a fixed compact subset of
`I`. Then the number of zeros of `y t` in `I`, which is finite
(`TauCeti.finite_setOf_eq_zero_of_sturmLiouville`), is a continuous, that is locally constant,
function of `t ∈ T`. -/
theorem continuousOn_ncard_setOf_eq_zero_of_sturmLiouville {τ : Type*} [TopologicalSpace τ]
    {T : Set τ} {I : Set ℝ} {q y : τ → ℝ → ℝ} (hI : IsOpen I) (hIc : I.OrdConnected)
    (hp : ∀ x ∈ I, HasDerivAt p (p' x) x) (hp₀ : ∀ x ∈ I, p x ≠ 0)
    (hq : ∀ t ∈ T, ContinuousOn (q t) I) (hy : ∀ t ∈ T, ∀ x ∈ I, DifferentiableAt ℝ (y t) x)
    (hy' : ∀ t ∈ T, ∀ x ∈ I, DifferentiableAt ℝ (deriv (y t)) x)
    (hyq : ∀ t ∈ T, ∀ x ∈ I,
      p x * deriv (deriv (y t)) x + p' x * deriv (y t) x + q t x * y t x = 0)
    (hne : ∀ t ∈ T, ∃ x ∈ I, y t x ≠ 0) (hyc : ContinuousOn (Function.uncurry y) (T ×ˢ I))
    (hy'c : ContinuousOn (Function.uncurry fun t ↦ deriv (y t)) (T ×ˢ I))
    (hend : ∀ t ∈ T, ∃ C ⊆ I, IsCompact C ∧ ∀ᶠ s in 𝓝[T] t, ∀ x ∈ I \ C, y s x ≠ 0) :
    ContinuousOn (fun t ↦ {x ∈ I | y t x = 0}.ncard) T := by
  intro t ht
  obtain ⟨C, hCI, hC, hendt⟩ := hend t ht
  -- A compact `K ⊆ I` whose interior contains all zeros of `y s` in `I`, for `s` near `t`.
  obtain ⟨K, hK, hCK, hKI⟩ := exists_compact_between hC hI hCI
  have hTK : T ×ˢ K ⊆ T ×ˢ I := prod_mono_right hKI
  have hfderiv : ContinuousOn (fun r : τ × ℝ ↦ fderiv ℝ (y r.1) r.2) (T ×ˢ K) := by
    simp only [← toSpanSingleton_deriv]
    exact (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous.comp_continuousOn
      (hy'c.mono hTK)
  have hcount := hK.eventually_ncard_sep_eq_zero_eq (fun s hs x hx ↦ hy s hs x (hKI hx))
    (hyc.mono hTK) hfderiv ht fun x hx hx₀ ↦
      ⟨hCK (by_contra fun h ↦ hendt.self_of_nhdsWithin ht x ⟨hKI hx, h⟩ hx₀), by
        rw [← toSpanSingleton_deriv, ContinuousLinearMap.isInvertible_toSpanSingleton_iff]
        exact deriv_ne_zero_of_sturmLiouville hIc hp hp₀ (hq t ht) (hy t ht) (hy' t ht)
          (hyq t ht) (hne t ht) (hKI hx) hx₀⟩
  -- The zeros in `I` are the zeros in `K`.
  have hzeros {s : τ} (hs : ∀ x ∈ I \ C, y s x ≠ 0) :
      {x ∈ I | y s x = 0} = {x ∈ K | y s x = 0} :=
    Subset.antisymm
      (fun x hx ↦ ⟨interior_subset (hCK (by_contra fun h ↦ hs x ⟨hx.1, h⟩ hx.2)), hx.2⟩)
      fun x hx ↦ ⟨hKI hx.1, hx.2⟩
  rw [ContinuousWithinAt, nhds_discrete, tendsto_pure]
  filter_upwards [hcount, hendt] with s hs hends
  rw [hzeros hends, hs, hzeros (hendt.self_of_nhdsWithin ht)]

end TauCeti
