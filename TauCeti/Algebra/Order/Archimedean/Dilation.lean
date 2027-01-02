/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Order.Interval.Set.OrdConnected
import TauCeti.Algebra.Order.Archimedean.Basic

/-!
# Bounds that propagate along a dilation

Let `K` be an Archimedean linearly ordered semifield in which `a ≤ b` implies `b = a + c` for some
`c` (`ExistsAddOfLE`), for instance a linearly ordered field, and let `C > 1` and `x₁ > 0`. If a
function `g` on `K` satisfies `g (C * x) ≤ g x` for every `x ≥ x₁` and `g ≤ M` on the interval
`[x₁, C * x₁)`, then `g ≤ M` on the whole half-line `[x₁, ∞)`. The intervals
`[x₁, C ^ (n + 1) * x₁)` exhaust this half-line, and the bound passes from one of them to the next
by the dilation.

Similarly, a property of the elements of `(0, R]` that is invariant under `u ↦ u / C`, and that
passes to the elements between two others, holds on all of `(0, R]` if it holds at one point. In
particular, a property that holds at `R`, that passes to larger elements, and that passes from
`C * v` to `v`, holds on all of `(0, R]`.

## Main statements

* `TauCeti.le_of_mem_Ici_of_map_mul_le`: the bound on `[x₁, C * x₁)` extends to `[x₁, ∞)`.
* `TauCeti.forall_mem_Ioc_of_div_iff`: a property invariant under `u ↦ u / C` spreads from one
  point to `(0, R]`.
* `TauCeti.forall_mem_Ioc_of_mul`: a property that passes to larger elements and from `C * v` to `v`
  spreads from `R` to `(0, R]`.
-/

public section

open Set

namespace TauCeti

variable {K β : Type*} [Semifield K] [LinearOrder K] [IsStrictOrderedRing K] [Archimedean K]
  [ExistsAddOfLE K] [Preorder β] {g : K → β} {C x₁ x : K} {M : β}

/-- A function that does not increase under the dilation `x ↦ C * x` on `[x₁, ∞)`, with
`C > 1` and `x₁ > 0`, and that is bounded above by `M` on `[x₁, C * x₁)`, is bounded above by
`M` on `[x₁, ∞)`. -/
theorem le_of_mem_Ici_of_map_mul_le (hC : 1 < C) (hx₁ : 0 < x₁)
    (hg : ∀ y ∈ Ici x₁, g (C * y) ≤ g y) (hM : ∀ y ∈ Ico x₁ (C * x₁), g y ≤ M)
    (hx : x ∈ Ici x₁) : g x ≤ M := by
  have hC0 : 0 < C := zero_lt_one.trans hC
  have key : ∀ n : ℕ, ∀ y ∈ Ico x₁ (C ^ (n + 1) * x₁), g y ≤ M := by
    intro n
    induction n with
    | zero => simpa only [zero_add, pow_one] using hM
    | succ n ih =>
      intro y hy
      by_cases hlt : y < C ^ (n + 1) * x₁
      · exact ih y ⟨hy.1, hlt⟩
      have hCn : C * x₁ ≤ C ^ (n + 1) * x₁ :=
        mul_le_mul_of_nonneg_right (le_self_pow₀ hC.le n.succ_ne_zero) hx₁.le
      have hlow : x₁ ≤ y / C := by
        rw [le_div_iff₀ hC0, mul_comm]
        exact hCn.trans (not_lt.mp hlt)
      have hup : y / C < C ^ (n + 1) * x₁ := by
        rw [div_lt_iff₀ hC0]
        calc y < C ^ (n + 1 + 1) * x₁ := hy.2
          _ = C ^ (n + 1) * x₁ * C := by rw [pow_succ, mul_right_comm]
      calc g y = g (C * (y / C)) := by rw [mul_div_cancel₀ y hC0.ne']
        _ ≤ g (y / C) := hg _ hlow
        _ ≤ M := ih _ ⟨hlow, hup⟩
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (x / x₁) hC
  refine key n x ⟨hx, ?_⟩
  rw [div_lt_iff₀ hx₁] at hn
  exact hn.trans_le (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC.le n.le_succ) hx₁.le)

/-- Let `P` be a property of the elements of `(0, R]` that is invariant under `u ↦ u / C`, for
`C > 1`, and that passes to the elements between two others. If `P` holds at one point, then it
holds on all of `(0, R]`. -/
theorem forall_mem_Ioc_of_div_iff {P : K → Prop} {R t : K} (hC : 1 < C) (ht : t ∈ Ioc 0 R)
    (hPt : P t) (hdiv : ∀ u ∈ Ioc 0 R, P (u / C) ↔ P u)
    (hconn : (Ioc 0 R ∩ {u | P u}).OrdConnected) : ∀ u ∈ Ioc 0 R, P u := by
  have hn (n : ℕ) : 0 < C ^ n := pow_pos (zero_lt_one.trans hC) n
  have hmem {u : K} (hu : u ∈ Ioc 0 R) (n : ℕ) : u / C ^ n ∈ Ioc 0 R :=
    ⟨div_pos hu.1 (hn n), (div_le_self hu.1.le (one_le_pow₀ hC.le)).trans hu.2⟩
  have hpow {u : K} (hu : u ∈ Ioc 0 R) (n : ℕ) : P (u / C ^ n) ↔ P u := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← div_div, hdiv _ (hmem hu n), ih]
  -- The points `t / C ^ n` tend to zero, so the property holds at all points at most `t`.
  have hsmall (u : K) (hu : 0 < u) (hut : u ≤ t) : P u := by
    obtain ⟨n, h⟩ := exists_div_pow_lt t hC hu
    exact (hconn.out ⟨hmem ht n, (hpow ht n).2 hPt⟩ ⟨ht, hPt⟩ ⟨h.le, hut⟩).2
  -- A larger point `u` is reached from `u / C ^ n ≤ t`.
  intro u hu
  obtain ⟨n, h⟩ := exists_div_pow_lt u hC ht.1
  exact (hpow hu n).1 (hsmall _ (hmem hu n).1 h.le)

/-- Let `P` be a property of the elements of `(0, R]` that passes to larger elements, and that
passes from `C * v` to `v`, for `C > 1`. If `P` holds at `R`, then it holds on all of `(0, R]`. -/
theorem forall_mem_Ioc_of_mul {P : K → Prop} {R : K} (hC : 1 < C) (hR : P R)
    (hmono : ∀ u v, 0 < u → u ≤ v → v ≤ R → P u → P v)
    (hstep : ∀ v, 0 < v → C * v ≤ R → P (C * v) → P v) : ∀ u ∈ Ioc 0 R, P u := by
  intro u hu
  have hC0 : 0 < C := zero_lt_one.trans hC
  refine forall_mem_Ioc_of_div_iff hC ⟨hu.1.trans_le hu.2, le_rfl⟩ hR (fun w hw ↦ ⟨?_, fun h ↦ ?_⟩)
    ⟨fun v hv w hw z hz ↦ ?_⟩ u hu
  · exact hmono _ _ (div_pos hw.1 hC0) (div_le_self hw.1.le hC.le) hw.2
  · have hw' : C * (w / C) = w := mul_div_cancel₀ w hC0.ne'
    exact hstep _ (div_pos hw.1 hC0) (hw'.trans_le hw.2) (hw'.symm ▸ h)
  · have hzR := hz.2.trans hw.1.2
    exact ⟨⟨hv.1.1.trans_le hz.1, hzR⟩, hmono _ _ hv.1.1 hz.1 hzR hv.2⟩

end TauCeti

end
