/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.Analysis.RoughPath.Control
import Mathlib.Analysis.PSeries

/-!
# Multiplicative functionals and uniqueness of their extensions

A functional of degree `N` over `ℝ^d` is written in word coordinates, as a map
`M : List (Fin d) → ℝ → ℝ → ℝ`: `M w s t` is the coordinate of the word `w` of the increment over
`[s, t]`. It is multiplicative of degree `N` on `[0, T]` (`TauCeti.RoughPath.IsMultiplicative`) if
`M [] = 1` and, on words of length at most `N`, it is continuous on the simplex and satisfies
Chen's identity `M w s t = ∑ₖ M (w.take k) s u * M (w.drop k) u t` for `0 ≤ s ≤ u ≤ t ≤ T`.
It has finite `p`-variation controlled by `ω` with constant `β`
(`TauCeti.RoughPath.HasPVariation`) if the Hilbert–Schmidt norm of its degree-`n` part
(`TauCeti.RoughPath.levelNorm`) is at most `ω(s, t) ^ (n / p) / (β Γ(n / p + 1))` for
`1 ≤ n ≤ N`.

The main result is the uniqueness half of Lyons' extension theorem: two multiplicative functionals
of degree `N` and finite `p`-variation, `p > 0`, that agree on the simplex `0 ≤ s ≤ t ≤ T` for
words of length at most `⌊p⌋` agree there for every word of length at most `N`, whatever their
controls and constants. For `N = ⊤` this covers all words. By induction on the length
`⌊p⌋ < n ≤ N` of a word `w`, Chen's
identity and the agreement on shorter words make the difference `D s t` of the two coordinates of
`w` additive, and `|D s t| ≤ C (ω₁ + ω₂)(s, t) ^ (n / p)` with `n / p > 1`, so `D = 0` by
uniqueness in the sewing lemma with a control (`TauCeti.ControlOn.eq_zero_of_norm_le_mul_rpow`).
The existence half of the extension theorem is not proved here.

## Main definitions

* `TauCeti.RoughPath.levelNorm`: the Hilbert–Schmidt norm of the degree-`n` coordinates.
* `TauCeti.RoughPath.IsMultiplicative`: multiplicative functionals of degree `N`.
* `TauCeti.RoughPath.lyonsBeta`: the constant `p² (1 + ∑_{k ≥ 1} (2 / k) ^ ((⌊p⌋ + 1) / p))` of
  the extension theorem.
* `TauCeti.RoughPath.HasPVariation`: finite `p`-variation controlled by `ω` with constant `β`.

## Main results

* `TauCeti.RoughPath.abs_le_levelNorm`: a coordinate is bounded by the level norm.
* `TauCeti.RoughPath.lyonsBeta_pos`: `β_p > 0` for `p ≠ 0`.
* `TauCeti.RoughPath.HasPVariation.abs_le_mul_rpow`: the coordinate bound
  `|M w s t| ≤ |(β Γ(n / p + 1))⁻¹| ω(s, t) ^ (n / p)` on the simplex for `1 ≤ n = |w| ≤ N`.
* `TauCeti.RoughPath.IsMultiplicative.sub_eq_sub_add_sub`: if two multiplicative functionals
  agree on the simplex on words shorter than `w` and `|w| ≤ N`, the difference of their
  `w`-coordinates is additive there.
* `TauCeti.RoughPath.IsMultiplicative.eq_of_hasPVariation`: uniqueness of multiplicative
  extensions of finite `p`-variation on the simplex through degree `N`.

## References

* T. J. Lyons, M. Caruana and T. Lévy, *Differential Equations Driven by Rough Paths*, Springer,
  2007, Definitions 3.1 and 3.6 and Theorem 3.7 (pp. 42–46).
* P. K. Friz and N. B. Victoir, *Multidimensional Stochastic Processes as Rough Paths*, Cambridge
  University Press, 2010, Theorem 9.5.
-/

public section

noncomputable section

open Set
open scoped NNReal

namespace TauCeti.RoughPath

variable {d : ℕ}

/-- The Hilbert–Schmidt norm of the degree-`n` part of a map on words:
`(∑_{|w| = n} M w ^ 2) ^ (1 / 2)`. -/
def levelNorm (M : List (Fin d) → ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (∑ w : Fin n → Fin d, M (List.ofFn w) ^ 2)

/-- `levelNorm M n` unfolded. -/
theorem levelNorm_def (M : List (Fin d) → ℝ) (n : ℕ) :
    levelNorm M n = Real.sqrt (∑ w : Fin n → Fin d, M (List.ofFn w) ^ 2) := by
  rw [levelNorm]

/-- The level norm depends only on the coordinates of words of length `n`. -/
theorem levelNorm_congr {M M' : List (Fin d) → ℝ} {n : ℕ}
    (h : ∀ w, w.length = n → M w = M' w) : levelNorm M n = levelNorm M' n := by
  unfold levelNorm
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun w _ ↦ ?_)
  rw [h (List.ofFn w) List.length_ofFn]

/-- The level norm is nonnegative. -/
@[simp] theorem levelNorm_nonneg (M : List (Fin d) → ℝ) (n : ℕ) : 0 ≤ levelNorm M n :=
  Real.sqrt_nonneg _

/-- The degree-`0` part is the coordinate of the empty word. -/
@[simp]
theorem levelNorm_zero (M : List (Fin d) → ℝ) : levelNorm M 0 = |M []| := by
  rw [levelNorm_def, Fintype.sum_unique, List.ofFn_zero, Real.sqrt_sq_eq_abs]

/-- A coordinate is bounded by the level norm of its degree. -/
theorem abs_le_levelNorm (M : List (Fin d) → ℝ) (w : List (Fin d)) :
    |M w| ≤ levelNorm M w.length := by
  rw [levelNorm_def, ← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  have h := Finset.single_le_sum (f := fun v : Fin w.length → Fin d ↦ M (List.ofFn v) ^ 2)
    (fun v _ ↦ sq_nonneg _) (Finset.mem_univ w.get)
  rwa [List.ofFn_get] at h

/-- A multiplicative functional of degree `N` on `[0, T]` (`N = ⊤` for all degrees), in word
coordinates: value `1` on the empty word, and continuity on the simplex and Chen's identity on
words of length at most `N`; the values on longer words are not constrained. -/
structure IsMultiplicative (N : ℕ∞) (T : ℝ) (M : List (Fin d) → ℝ → ℝ → ℝ) : Prop where
  /-- The coordinate of the empty word is `1`. -/
  nil : ∀ s t, M [] s t = 1
  /-- Chen's identity on words of length at most `N`. -/
  chen : ∀ w : List (Fin d), (w.length : ℕ∞) ≤ N → ∀ s u t, 0 ≤ s → s ≤ u → u ≤ t → t ≤ T →
    M w s t = ∑ k ∈ Finset.range (w.length + 1), M (w.take k) s u * M (w.drop k) u t
  /-- Continuity on the simplex, on words of length at most `N`. -/
  cont : ∀ w : List (Fin d), (w.length : ℕ∞) ≤ N →
    ContinuousOn (fun q : ℝ × ℝ ↦ M w q.1 q.2) {q | 0 ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ T}

/-- Multiplicativity through degree `N` implies multiplicativity through any smaller degree. -/
theorem IsMultiplicative.mono {N N' : ℕ∞} {T : ℝ} {M : List (Fin d) → ℝ → ℝ → ℝ}
    (h : IsMultiplicative N T M) (hN : N' ≤ N) : IsMultiplicative N' T M where
  nil := h.nil
  chen w hw := h.chen w (hw.trans hN)
  cont w hw := h.cont w (hw.trans hN)

/-- The constant of the extension theorem, `p² (1 + ∑_{k ≥ 1} (2 / k) ^ ((⌊p⌋ + 1) / p))`. -/
def lyonsBeta (p : ℝ) : ℝ :=
  p ^ 2 * (1 + ∑' k : ℕ, (2 / ((k : ℝ) + 1)) ^ (((⌊p⌋₊ : ℝ) + 1) / p))

/-- `lyonsBeta p` unfolded. -/
theorem lyonsBeta_def (p : ℝ) :
    lyonsBeta p = p ^ 2 * (1 + ∑' k : ℕ, (2 / ((k : ℝ) + 1)) ^ (((⌊p⌋₊ : ℝ) + 1) / p)) := by
  rw [lyonsBeta]

/-- The series defining `lyonsBeta p` converges for positive `p`. -/
theorem summable_lyonsBeta {p : ℝ} (hp : 0 < p) :
    Summable fun k : ℕ ↦ (2 / ((k : ℝ) + 1)) ^ (((⌊p⌋₊ : ℝ) + 1) / p) := by
  let s := ((⌊p⌋₊ : ℝ) + 1) / p
  have hs : 1 < s := (one_lt_div hp).2 (Nat.lt_floor_add_one p)
  refine (((Real.summable_one_div_nat_add_rpow 1 s).2 hs).mul_left (2 ^ s)).congr fun k ↦ ?_
  rw [abs_of_nonneg (by positivity : 0 ≤ (k : ℝ) + 1), mul_one_div,
    Real.div_rpow (by norm_num) (by positivity)]

/-- The constant of the extension theorem is positive for `p ≠ 0`. -/
theorem lyonsBeta_pos {p : ℝ} (hp : p ≠ 0) : 0 < lyonsBeta p := by
  rw [lyonsBeta_def]
  exact mul_pos (pow_pos (abs_pos.mpr hp) 2 |>.trans_eq (sq_abs p))
    (add_pos_of_pos_of_nonneg one_pos (tsum_nonneg fun k ↦ by positivity))

/-- `M` has finite `p`-variation controlled by `ω` with constant `β`, at the degrees `1 ≤ n ≤ N`:
`‖M^n_{s,t}‖ ≤ ω(s,t)^{n/p} / (β Γ(n/p + 1))`. -/
def HasPVariation (p β : ℝ) (N : ℕ∞) (T : ℝ) (ω : ControlOn ℝ (Icc 0 T))
    (M : List (Fin d) → ℝ → ℝ → ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → (n : ℕ∞) ≤ N → ∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
    levelNorm (fun w ↦ M w s t) n ≤
      (ω.toFun s t : ℝ) ^ ((n : ℝ) / p) / (β * Real.Gamma ((n : ℝ) / p + 1))

/-- `HasPVariation p β N T ω M` unfolded. -/
theorem hasPVariation_iff {p β : ℝ} {N : ℕ∞} {T : ℝ} {ω : ControlOn ℝ (Icc 0 T)}
    {M : List (Fin d) → ℝ → ℝ → ℝ} :
    HasPVariation p β N T ω M ↔ ∀ n : ℕ, 1 ≤ n → (n : ℕ∞) ≤ N → ∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
      levelNorm (fun w ↦ M w s t) n ≤
        (ω.toFun s t : ℝ) ^ ((n : ℝ) / p) / (β * Real.Gamma ((n : ℝ) / p + 1)) :=
  Iff.rfl

/-- The same control and constant bound the `p`-variation through any smaller degree. -/
theorem HasPVariation.mono {p β : ℝ} {N N' : ℕ∞} {T : ℝ} {ω : ControlOn ℝ (Icc 0 T)}
    {M : List (Fin d) → ℝ → ℝ → ℝ} (h : HasPVariation p β N T ω M) (hN : N' ≤ N) :
    HasPVariation p β N' T ω M :=
  fun n hn hnN ↦ h n hn (hnN.trans hN)

/-- Finite `p`-variation bounds every coordinate of degree `1 ≤ n ≤ N`:
`|M w s t| ≤ |(β Γ(n / p + 1))⁻¹| ω(s, t) ^ (n / p)` for a word `w` of length `n`. -/
theorem HasPVariation.abs_le_mul_rpow {p β : ℝ} {N : ℕ∞} {T : ℝ} {ω : ControlOn ℝ (Icc 0 T)}
    {M : List (Fin d) → ℝ → ℝ → ℝ} (hM : HasPVariation p β N T ω M) {w : List (Fin d)}
    (hw : 1 ≤ w.length) (hwN : (w.length : ℕ∞) ≤ N) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ T) :
    |M w s t| ≤ |(β * Real.Gamma ((w.length : ℝ) / p + 1))⁻¹| *
      (ω.toFun s t : ℝ) ^ ((w.length : ℝ) / p) := by
  refine (abs_le_levelNorm (fun v ↦ M v s t) w).trans ((hM _ hw hwN s t hs hst ht).trans ?_)
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)

namespace IsMultiplicative

variable {N : ℕ∞} {T : ℝ} {M₁ M₂ : List (Fin d) → ℝ → ℝ → ℝ}

/-- If two multiplicative functionals of degree `N` agree on the simplex on all words shorter
than a word `w` of length at most `N`, then the difference of their `w`-coordinates is additive:
`D s t = D s u + D u t` for `0 ≤ s ≤ u ≤ t ≤ T`. -/
theorem sub_eq_sub_add_sub (h₁ : IsMultiplicative N T M₁) (h₂ : IsMultiplicative N T M₂)
    {w : List (Fin d)} (hw : (w.length : ℕ∞) ≤ N)
    (h : ∀ v : List (Fin d), v.length < w.length → ∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
      M₁ v s t = M₂ v s t)
    {s u t : ℝ} (hs : 0 ≤ s) (hsu : s ≤ u) (hut : u ≤ t) (ht : t ≤ T) :
    M₁ w s t - M₂ w s t = (M₁ w s u - M₂ w s u) + (M₁ w u t - M₂ w u t) := by
  rw [h₁.chen w hw s u t hs hsu hut ht, h₂.chen w hw s u t hs hsu hut ht]
  cases w with
  | nil => simp [h₁.nil, h₂.nil]
  | cons a v =>
  -- Peel off the terms `k = 0` and `k = |w|`; the middle terms agree by hypothesis.
  have hsplit (f : ℕ → ℝ) : ∑ k ∈ Finset.range ((a :: v).length + 1), f k =
      f 0 + ∑ k ∈ Finset.range v.length, f (k + 1) + f (a :: v).length := by
    rw [List.length_cons, Finset.sum_range_succ, Finset.sum_range_succ']
    ring
  have hmid : ∑ k ∈ Finset.range v.length,
      M₁ ((a :: v).take (k + 1)) s u * M₁ ((a :: v).drop (k + 1)) u t =
      ∑ k ∈ Finset.range v.length,
        M₂ ((a :: v).take (k + 1)) s u * M₂ ((a :: v).drop (k + 1)) u t := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk : k < v.length := Finset.mem_range.mp hk
    have hlen : ((a :: v).take (k + 1)).length < (a :: v).length ∧
        ((a :: v).drop (k + 1)).length < (a :: v).length := by
      simp only [List.length_take, List.length_drop, List.length_cons]
      omega
    rw [h _ hlen.1 s u hs hsu (hut.trans ht), h _ hlen.2 u t (hs.trans hsu) hut ht]
  rw [hsplit, hsplit, hmid]
  simp only [List.take_zero, List.drop_zero, List.take_length, List.drop_length, h₁.nil, h₂.nil]
  ring

/-- **Uniqueness of multiplicative extensions** (Lyons–Caruana–Lévy, Theorem 3.7, uniqueness
part). Let `p > 0`. Two multiplicative functionals of degree `N` on `[0, T]` with finite
`p`-variation, for any controls `ω₁`, `ω₂` and constants `β₁`, `β₂`, that agree on the simplex on
the words of length at most `⌊p⌋` agree on the simplex on all words of length at most `N`. -/
theorem eq_of_hasPVariation {p β₁ β₂ : ℝ} (hp : 0 < p) {ω₁ ω₂ : ControlOn ℝ (Icc 0 T)}
    (h₁ : IsMultiplicative N T M₁) (h₂ : IsMultiplicative N T M₂)
    (hv₁ : HasPVariation p β₁ N T ω₁ M₁) (hv₂ : HasPVariation p β₂ N T ω₂ M₂)
    (h : ∀ w : List (Fin d), w.length ≤ ⌊p⌋₊ → ∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
      M₁ w s t = M₂ w s t)
    {w : List (Fin d)} (hw : (w.length : ℕ∞) ≤ N) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ T) : M₁ w s t = M₂ w s t := by
  obtain ⟨n, hn⟩ : ∃ n, w.length = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing w s t with
  | _ n ih =>
  rcases le_or_gt n ⌊p⌋₊ with hle | hlt
  · exact h w (hn ▸ hle) s t hs hst ht
  -- Above `⌊p⌋` the difference `D` is additive and `|D| ≤ C (ω₁ + ω₂) ^ θ` with `θ = n / p > 1`.
  have hθ : 1 < (n : ℝ) / p :=
    (one_lt_div hp).mpr ((Nat.lt_floor_add_one p).trans_le (by exact_mod_cast hlt))
  have hn1 : 1 ≤ w.length := hn ▸ (Nat.zero_le _).trans_lt hlt
  have hadd s u t (hs : 0 ≤ s) (hsu : s ≤ u) (hut : u ≤ t) (ht : t ≤ T) :=
    h₁.sub_eq_sub_add_sub h₂ hw (fun v hv s t hs hst ht ↦
      ih v.length (hn ▸ hv) (hw.trans' (by exact_mod_cast hv.le)) hs hst ht rfl) hs hsu hut ht
  have hbound s t (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
      ‖M₁ w s t - M₂ w s t‖ ≤ (|(β₁ * Real.Gamma ((n : ℝ) / p + 1))⁻¹| +
        |(β₂ * Real.Gamma ((n : ℝ) / p + 1))⁻¹|) * ((ω₁ + ω₂).toFun s t : ℝ) ^ ((n : ℝ) / p) := by
    have hle₁ : (ω₁.toFun s t : ℝ) ^ ((n : ℝ) / p) ≤ ((ω₁ + ω₂).toFun s t : ℝ) ^ ((n : ℝ) / p) :=
      Real.rpow_le_rpow (NNReal.coe_nonneg _) (by simp) (by positivity)
    have hle₂ : (ω₂.toFun s t : ℝ) ^ ((n : ℝ) / p) ≤ ((ω₁ + ω₂).toFun s t : ℝ) ^ ((n : ℝ) / p) :=
      Real.rpow_le_rpow (NNReal.coe_nonneg _) (by simp) (by positivity)
    have hb₁ := hv₁.abs_le_mul_rpow hn1 hw hs hst ht
    have hb₂ := hv₂.abs_le_mul_rpow hn1 hw hs hst ht
    rw [hn] at hb₁ hb₂
    rw [Real.norm_eq_abs, add_mul]
    calc |M₁ w s t - M₂ w s t| ≤ |M₁ w s t| + |M₂ w s t| := abs_sub _ _
      _ ≤ _ := add_le_add (hb₁.trans (mul_le_mul_of_nonneg_left hle₁ (abs_nonneg _)))
        (hb₂.trans (mul_le_mul_of_nonneg_left hle₂ (abs_nonneg _)))
  exact sub_eq_zero.mp ((ω₁ + ω₂).eq_zero_of_norm_le_mul_rpow hθ hadd hbound hs hst ht)

end IsMultiplicative

end TauCeti.RoughPath
