/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.ThompsonF.Halves
import TauCeti.Dynamics.FixedPoints.Topology

/-!
# The action of Thompson's group `F` on the open unit interval

Thompson's group `F` acts transitively on the dyadic numbers in `(0, 1)`. Moreover it compresses
compact subintervals: for `0 < s`, `t < 1` and every interval `(p, q)` that meets `(0, 1)`, some
element of `F` maps `[s, t]` into `(p, q)`.

Transitivity is proved by halving: `x 0` maps `1/2` to `1/4` and `3/4` to `1/2`, and rescaling an
element of `F` to `[0, 1/2]` or to `[1/2, 1]` halves the distance of the points of its orbits to `0`
or to `1`. For the compression, choose a dyadic number `d` in `(p, q)`. Powers of `x 0` move every
point of `(0, 1)` towards `0`, so a power of `(x 0)⁻¹` maps `s` and `t` into `(d, 1)`. A conjugate
of `x 1` fixes `d` and moves the points of `(d, 1)` towards `d`, so its powers map `s` and `t` into
`(d, q)`.

## Main results

* `TauCeti.ThompsonF.exists_apply_eq`: `F` acts transitively on the dyadic numbers in `(0, 1)`.
* `TauCeti.ThompsonF.exists_lt_apply_and_apply_lt`: `F` compresses `[s, t]` into `(p, q)`.

## References

* J. W. Cannon, W. J. Floyd and W. R. Parry, *Introductory notes on Richard Thompson's groups*,
  Enseign. Math. 42 (1996), 215–256, §4.
-/

public section

open Filter Set Topology

namespace TauCeti.ThompsonF

/-! ### Transitivity on dyadic numbers -/

private theorem x_zero_apply_half : (x 0 : ℝ ≃o ℝ) (1 / 2) = 1 / 4 := by
  rw [x_apply_eq_sub 0 (by norm_num)]
  norm_num

private theorem inv_x_zero_apply_half : ((x 0)⁻¹ : ℝ ≃o ℝ) (1 / 2) = 3 / 4 := by
  have h : (x 0 : ℝ ≃o ℝ) (3 / 4) = 1 / 2 := by
    rw [x_apply_eq_sub 0 (by norm_num)]
    norm_num
  rw [← h, RelIso.inv_apply_self]

/-- Every number `a / 2 ^ n` in `(0, 1)` is in the orbit of `1/2` under `F`. -/
private theorem exists_apply_half_eq (n : ℕ) (a : ℤ) (h0 : (0 : ℝ) < a / 2 ^ n)
    (h1 : (a : ℝ) / 2 ^ n < 1) : ∃ f : ThompsonF, (f : ℝ ≃o ℝ) (1 / 2) = a / 2 ^ n := by
  induction n generalizing a with
  | zero =>
    simp only [pow_zero, div_one] at h0 h1
    norm_cast at h0 h1
    omega
  | succ n ih =>
    have h2 : (a : ℝ) / 2 ^ (n + 1) = a / 2 ^ n / 2 := by rw [pow_succ, div_div]
    have h3 : ((a - 2 ^ n : ℤ) : ℝ) / 2 ^ n = a / 2 ^ n - 1 := by
      push_cast
      rw [sub_div, div_self (by positivity)]
    rw [h2] at h0 h1 ⊢
    rcases lt_trichotomy ((a : ℝ) / 2 ^ n) 1 with h | h | h
    · obtain ⟨f, hf⟩ := ih a (by linarith) h
      refine ⟨leftShift f * x 0, ?_⟩
      rw [Subgroup.coe_mul, RelIso.mul_apply, x_zero_apply_half, leftShift_apply, ← hf]
      norm_num
    · exact ⟨1, by simp [h]⟩
    · obtain ⟨f, hf⟩ := ih (a - 2 ^ n) (by linarith) (by linarith)
      refine ⟨shift f * (x 0)⁻¹, ?_⟩
      rw [Subgroup.coe_mul, RelIso.mul_apply, Subgroup.coe_inv, inv_x_zero_apply_half, shift_apply,
        show (2 * (3 / 4) - 1 : ℝ) = 1 / 2 by norm_num, hf, h3]
      ring

/-- Thompson's group `F` acts transitively on the dyadic numbers in `(0, 1)`. -/
theorem exists_apply_eq {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hsd : s.IsDyadic)
    (ht : t ∈ Ioo (0 : ℝ) 1) (htd : t.IsDyadic) : ∃ f : ThompsonF, (f : ℝ ≃o ℝ) s = t := by
  obtain ⟨a, m, rfl⟩ := Real.isDyadic_iff.1 hsd
  obtain ⟨b, n, rfl⟩ := Real.isDyadic_iff.1 htd
  obtain ⟨f, hf⟩ := exists_apply_half_eq m a hs.1 hs.2
  obtain ⟨g, hg⟩ := exists_apply_half_eq n b ht.1 ht.2
  exact ⟨g * f⁻¹, by rw [← hf, Subgroup.coe_mul, RelIso.mul_apply, Subgroup.coe_inv,
    RelIso.inv_apply_self, hg]⟩

/-! ### Compression of intervals -/

private theorem coe_pow_eq_iterate (f : ThompsonF) (n : ℕ) :
    ⇑((f ^ n : ThompsonF) : ℝ ≃o ℝ) = (f : ℝ ≃o ℝ)^[n] := by
  rw [Subgroup.coe_pow]
  exact hom_coe_pow _ RelIso.coe_one RelIso.coe_mul _ n

/-- If an element of `F` fixes `d` and moves the points of `(d, 1)` to the left, then its powers
move them towards `d`. -/
private theorem exists_pow_apply_lt {f : ThompsonF} {d t c : ℝ} (hd : (f : ℝ ≃o ℝ) d = d)
    (hf : ∀ s ∈ Ioo d 1, (f : ℝ ≃o ℝ) s < s) (ht : t ∈ Ioo d 1) (hc : d < c) :
    ∃ n : ℕ, ((f ^ n : ThompsonF) : ℝ ≃o ℝ) t < c := by
  have hle : ∀ s ∈ Icc d t, (f : ℝ ≃o ℝ) s ≤ s := fun s hs ↦ by
    rcases hs.1.eq_or_lt with rfl | h
    · exact hd.le
    · exact (hf s ⟨h, hs.2.trans_lt ht.2⟩).le
  have hlim : Tendsto (fun n ↦ (f : ℝ ≃o ℝ)^[n] t) atTop (𝓝 d) :=
    MapsTo.tendsto_iterate_of_map_le
      (fun s hs ↦ ⟨hd.symm.trans_le ((f : ℝ ≃o ℝ).monotone hs.1), (hle s hs).trans hs.2⟩) hle
      (f : ℝ ≃o ℝ).continuous.continuousOn
      (fun s hs h ↦ by_contra fun hne ↦
        (hf s ⟨lt_of_le_of_ne hs.1 (Ne.symm hne), hs.2.trans_lt ht.2⟩).ne h) ⟨ht.1.le, le_rfl⟩
  obtain ⟨n, hn⟩ := (hlim.eventually_lt_const hc).exists
  exact ⟨n, by rwa [coe_pow_eq_iterate]⟩

/-- **Compression.** For `0 < s` and `t < 1`, and every interval `(p, q)` that meets `(0, 1)`, some
element of Thompson's group `F` maps `s` to the right of `p` and `t` to the left of `q`. For
`s ≤ t` it thus maps `[s, t]` into `(p, q)`. -/
theorem exists_lt_apply_and_apply_lt {s t p q : ℝ} (hs : 0 < s) (ht : t < 1) (hp : p < 1)
    (hq : 0 < q) (hpq : p < q) :
    ∃ f : ThompsonF, p < (f : ℝ ≃o ℝ) s ∧ (f : ℝ ≃o ℝ) t < q := by
  -- We may shrink `s` and enlarge `t` so that `s ≤ t`.
  wlog hst : s ≤ t generalizing s t
  · obtain ⟨f, h₁, h₂⟩ := this (s := min s (1 / 2)) (t := max t (1 / 2)) (by positivity)
      (max_lt ht (by norm_num)) ((min_le_right _ _).trans (le_max_right _ _))
    exact ⟨f, h₁.trans_le ((f : ℝ ≃o ℝ).monotone (min_le_left _ _)),
      ((f : ℝ ≃o ℝ).monotone (le_max_left _ _)).trans_lt h₂⟩
  obtain ⟨d, hdd, hd₁, hd₂⟩ := Real.exists_isDyadic_btwn
    (max_lt (lt_min hpq hp) (lt_min hq one_pos))
  obtain ⟨hpd, hd0⟩ := max_lt_iff.1 hd₁
  obtain ⟨hdq, hd1⟩ := lt_min_iff.1 hd₂
  -- `u` is a power of `(x 0)⁻¹` that maps `s` to the right of `d`.
  obtain ⟨n, hn⟩ := exists_pow_apply_lt (f := x 0) (apply_zero _)
    (fun r hr ↦ x_apply_lt 0 (by simpa using hr)) ⟨hd0, hd1⟩ hs
  set u : ThompsonF := (x 0 ^ n)⁻¹ with hu
  have hus : d < (u : ℝ ≃o ℝ) s := by
    have := (u : ℝ ≃o ℝ).strictMono hn
    rwa [hu, Subgroup.coe_inv, RelIso.inv_apply_self] at this
  have hut : (u : ℝ ≃o ℝ) t < 1 := by simpa using (u : ℝ ≃o ℝ).strictMono ht
  -- `y`, a conjugate of `x 1`, fixes `d` and moves the points of `(d, 1)` to the left.
  obtain ⟨g, hg⟩ := exists_apply_eq (s := 1 / 2) (by norm_num)
    (Real.isDyadic_iff.2 ⟨1, 1, by norm_num⟩) ⟨hd0, hd1⟩ hdd
  have hy (r : ℝ) : ((g * x 1 * g⁻¹ : ThompsonF) : ℝ ≃o ℝ) ((g : ℝ ≃o ℝ) r) =
      (g : ℝ ≃o ℝ) ((x 1 : ℝ ≃o ℝ) r) := by
    simp only [Subgroup.coe_mul, RelIso.mul_apply, Subgroup.coe_inv, RelIso.inv_apply_self]
  have hyd : ((g * x 1 * g⁻¹ : ThompsonF) : ℝ ≃o ℝ) d = d := by
    rw [← hg, hy, x_apply_of_le 1 (by norm_num)]
  obtain ⟨m, hm⟩ := exists_pow_apply_lt hyd (fun r hr ↦ by
    obtain ⟨r, rfl⟩ := (g : ℝ ≃o ℝ).surjective r
    rw [hy]
    refine (g : ℝ ≃o ℝ).strictMono (x_apply_lt 1 ⟨?_, ?_⟩)
    · have := (g : ℝ ≃o ℝ).lt_iff_lt.1 (hg.trans_lt hr.1)
      norm_num at this ⊢
      exact this
    · exact (g : ℝ ≃o ℝ).lt_iff_lt.1 (by simpa using hr.2))
    ⟨hus.trans_le ((u : ℝ ≃o ℝ).monotone hst), hut⟩ hdq
  refine ⟨(g * x 1 * g⁻¹) ^ m * u, ?_, ?_⟩
  · have hdm : (((g * x 1 * g⁻¹) ^ m : ThompsonF) : ℝ ≃o ℝ) d = d := by
      rw [coe_pow_eq_iterate]
      exact Function.iterate_fixed hyd m
    rw [Subgroup.coe_mul, RelIso.mul_apply]
    exact hpd.trans (hdm.symm.trans_lt ((OrderIso.strictMono _) hus))
  · rwa [Subgroup.coe_mul, RelIso.mul_apply]

end TauCeti.ThompsonF
