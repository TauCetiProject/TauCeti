/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.Wronskian
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Topology.Order.IntermediateValue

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
Wronskian is nonzero at one point, and the zeros of such solutions interlace: between two
consecutive zeros of one lies exactly one zero of the other.

These theorems are the tools for locating and counting the real zeros of the Bessel and the
Legendre functions; for the Legendre functions the equation is `((1 - x²) y')' + q y = 0` on a
subinterval of `(-1, 1)`, and, multiplied by `-1`, on a subinterval of `(1, ∞)`.

## Main results

* `TauCeti.exists_mem_Ioo_eq_zero_or_eq_mul_of_sturmLiouville`: **Sturm's comparison theorem**.
* `TauCeti.exists_mem_Ioo_eq_zero_of_sturmLiouville_of_lt`: the comparison theorem when
  `q₁ < q₂` at some point of `(a, b)`.
* `TauCeti.exists_mem_Ioo_eq_zero_of_wronskian_ne_zero`: between two zeros of `v` lies a zero
  of `u` when the Wronskian of `u` and `v` does not vanish.
* `TauCeti.existsUnique_mem_Ioo_eq_zero_of_sturmLiouville`: **Sturm's separation theorem**:
  between two consecutive zeros of a solution lies exactly one zero of every solution whose
  Wronskian with it is nonzero.

## References

* R. Beals and R. Wong, *Special Functions: A Graduate Text*, Cambridge University Press, 2010,
  Theorem 3.3.3.
* N. M. Temme, *Special Functions: An Introduction to the Classical Functions of Mathematical
  Physics*, Wiley, 1996, §4.3, Theorem 4.4.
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
the closed interval: otherwise Rolle's theorem applied to `v / u` would produce one. -/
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

end TauCeti
