/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Order.Northcott
public import TauCeti.Dynamics.PeriodicPts.Preperiodic
public import TauCeti.NumberTheory.Height.Class
import TauCeti.Algebra.Group.Basic
import TauCeti.Analysis.SpecificLimits.Normed

/-!
# Tate's limit

Let `φ : S → S` be a self-map of an arbitrary type, let `d > 1`, and let `f : S → ℝ` scale by `d`
along `φ` up to a uniformly bounded error: `|f (φ s) - d * f s| ≤ C` for every `s`. Tate's limit
replaces `f` by the unique function `f̂` that scales by `d` along `φ` *exactly* and stays at
bounded distance from `f`:

`f̂ s = f s + ∑_{m ≥ 0} (f (φ^[m+1] s) - d * f (φ^[m] s)) / d ^ (m + 1)`,

and `f̂ s = lim_{n → ∞} f (φ^[n] s) / dⁿ`.

This is the engine behind every canonical height. For the multiplication-by-two map on an abelian
variety and a Weil height of a symmetric line bundle (`d = 4`) it gives the Néron–Tate height; for
an endomorphism of projective space of degree `d ≥ 2` and the Weil height it gives the canonical
height of the dynamical system. Nothing here depends on the arithmetic: `S` is an arbitrary type
and `f` an arbitrary real function.

## Main definitions

* `TauCeti.tateLimit φ d f`: the series above.
* `TauCeti.HeightClass.tateLimit φ d η`: the Tate limit of any function of height class `η`.

## Main results

* `TauCeti.summable_tateLimit`: under the bounded-error hypothesis the defining series converges
  absolutely, so the definition is not the junk value `0` of a divergent `tsum`.
* `TauCeti.abs_tateLimit_sub_le`: `|f̂ s - f s| ≤ C / (d - 1)`.
* `TauCeti.tateLimit_comp` and `TauCeti.tateLimit_iterate`: `f̂ (φ s) = d * f̂ s`, and hence
  `f̂ (φ^[n] s) = dⁿ * f̂ s`.
* `TauCeti.abs_div_pow_sub_tateLimit_le` and `TauCeti.tendstoUniformly_tateLimit`: the normalized
  iterates `f (φ^[n] s) / dⁿ` converge to `f̂ s`, uniformly in `s`, with error at most
  `C / ((d - 1) dⁿ)`; `TauCeti.tendsto_tateLimit` is the pointwise limit.
* `TauCeti.tateLimit_unique` and `TauCeti.tateLimit_eq_iff`: `f̂` is the only function that scales
  by `d` along `φ` and lies at bounded distance from `f`. Uniqueness needs no hypothesis on `f`:
  the existence of such a function already bounds the error of `f`.
* `TauCeti.tateLimit_iterate_pow`: replacing `(φ, d)` by `(φ^[k], d ^ k)` with `k ≥ 1` leaves the
  Tate limit unchanged.
* `TauCeti.eq_zero_of_comp_eq_mul_of_abs_le`: the rigidity behind uniqueness, a bounded function
  that scales by `d > 1` along `φ` vanishes.
* `TauCeti.tateLimit_eq_of_abs_sub_le`: functions at bounded distance from each other have the same
  Tate limit, so the Tate limit only depends on the class of `f` modulo bounded functions.
* `TauCeti.tateLimit_add` and `TauCeti.tateLimit_smul`: additivity and homogeneity in `f`.
* `TauCeti.add_sum_range_eq_div_pow`: the partial sums of the defining series are the normalized
  iterates `f (φ^[n] s) / dⁿ`, for every `d ≠ 0`.
* `TauCeti.tateLimit_nonneg`: the Tate limit of a nonnegative function is nonnegative, for every
  `d`, with no bounded-error hypothesis.
* `TauCeti.tateLimit_eq_zero_of_abs_le`, `TauCeti.tateLimit_eq_zero_of_abs_le_of_mem_forwardOrbit`
  and `TauCeti.tateLimit_eq_zero_of_isPreperiodicPt`: for `d > 1`, a bounded function has Tate
  limit zero, the Tate limit vanishes at every point along whose forward orbit `f` is bounded, and
  so every Tate limit vanishes at the preperiodic points of `φ`, with no hypothesis on `f`.
* `TauCeti.le_div_sub_one_of_isPreperiodicPt`: `f` is at most `C / (d - 1)` at every preperiodic
  point of `φ`.
* `TauCeti.isPreperiodicPt_of_tateLimit_eq_zero` and
  `TauCeti.tateLimit_eq_zero_iff_isPreperiodicPt`: the converse, on a forward-invariant set where
  `f` has the Northcott property, that is, takes values `≤ B` at only finitely many points for
  every `B`.
* `TauCeti.tateLimit_comp_of_semiconj` and `TauCeti.tateLimit_eq_of_semiconj`: Tate limits are
  transported along semiconjugacies.

* `TauCeti.eq_zero_and_eq_zero_of_abs_add_le`: two functions that scale by different factors
  `d, e > 1` along `φ` vanish if their sum is bounded.
* `TauCeti.HeightClass.tateLimit`: the Tate limit of a height class, that is, of a function modulo
  bounded functions. If `η ∘ φ = d • η`, it is the only function of class `η` that scales by `d`
  along `φ` (`TauCeti.HeightClass.mk_tateLimit`, `TauCeti.HeightClass.tateLimit_comp`,
  `TauCeti.HeightClass.tateLimit_unique`).

## Implementation notes

The definition is the series rather than `limUnder` of the normalized iterates: the series makes
`tateLimit_comp` an index shift and `abs_tateLimit_sub_le` a comparison with a geometric series,
and `tateLimit_smul` holds with no hypothesis at all. The limit description is then recovered from
the scaling law and the distance bound.

## References

* G. S. Call and J. H. Silverman, *Canonical heights on varieties with morphisms*, Compositio
  Math. 89 (1993), Theorem 1.1, Corollary 1.1.1 and Proposition 1.2.
* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], VIII.9.
-/

public section

open Filter Topology

namespace TauCeti

variable {S : Type*}

/-- **Tate's limit** of `f : S → ℝ` along `φ : S → S` with scaling factor `d`:
`f s + ∑_{m ≥ 0} (f (φ^[m+1] s) - d * f (φ^[m] s)) / d ^ (m + 1)`.

When `1 < d` and `f ∘ φ - d • f` is bounded this is the limit of `f (φ^[n] s) / dⁿ`
(`tendsto_tateLimit`), and it is the unique function scaling by `d` along `φ` at bounded distance
from `f` (`tateLimit_unique`). -/
noncomputable def tateLimit (φ : S → S) (d : ℝ) (f : S → ℝ) (s : S) : ℝ :=
  f s + ∑' m : ℕ, (f (φ^[m + 1] s) - d * f (φ^[m] s)) / d ^ (m + 1)

theorem tateLimit_def (φ : S → S) (d : ℝ) (f : S → ℝ) (s : S) :
    tateLimit φ d f s = f s + ∑' m : ℕ, (f (φ^[m + 1] s) - d * f (φ^[m] s)) / d ^ (m + 1) :=
  (rfl)

variable {φ : S → S} {d C : ℝ} {f : S → ℝ}

/-- The `m`-th term of the series defining `tateLimit` is at most `C / d ^ (m + 1)`. -/
private theorem norm_tateTerm_le (hd : 1 < d) (hf : ∀ s, |f (φ s) - d * f s| ≤ C) (s : S)
    (m : ℕ) :
    ‖(f (φ^[m + 1] s) - d * f (φ^[m] s)) / d ^ (m + 1)‖ ≤ C * d⁻¹ ^ (m + 1) := by
  have hpos : (0 : ℝ) < d ^ (m + 1) := pow_pos (by linarith) _
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos, inv_pow, ← div_eq_mul_inv,
    Function.iterate_succ_apply']
  exact div_le_div_of_nonneg_right (hf _) hpos.le

/-- Under the bounded-error hypothesis the series defining `tateLimit` converges absolutely. -/
theorem summable_tateLimit (hd : 1 < d) (hf : ∀ s, |f (φ s) - d * f s| ≤ C) (s : S) :
    Summable fun m : ℕ ↦ (f (φ^[m + 1] s) - d * f (φ^[m] s)) / d ^ (m + 1) :=
  (hasSum_mul_inv_pow_succ_of_one_lt_norm (hd.trans_le (Real.le_norm_self d)) C).summable
    |>.of_norm_bounded (norm_tateTerm_le hd hf s)

/-- **Tate's limit is at bounded distance from `f`**: `|tateLimit φ d f s - f s| ≤ C / (d - 1)`
when `|f (φ s) - d * f s| ≤ C` for every `s`. -/
theorem abs_tateLimit_sub_le (hd : 1 < d) (hf : ∀ s, |f (φ s) - d * f s| ≤ C) (s : S) :
    |tateLimit φ d f s - f s| ≤ C / (d - 1) := by
  rw [tateLimit_def, add_sub_cancel_left]
  exact tsum_of_norm_bounded
    (hasSum_mul_inv_pow_succ_of_one_lt_norm (hd.trans_le (Real.le_norm_self d)) C)
    (norm_tateTerm_le hd hf s)

/-- **Tate's limit scales by `d` along `φ`**: `tateLimit φ d f (φ s) = d * tateLimit φ d f s`.
The series at `φ s` is `d` times the tail of the series at `s`. -/
theorem tateLimit_comp (hd : 1 < d) (hf : ∀ s, |f (φ s) - d * f s| ≤ C) (s : S) :
    tateLimit φ d f (φ s) = d * tateLimit φ d f s := by
  have hd0 : d ≠ 0 := by linarith
  have hshift : ∀ m : ℕ, (f (φ^[m + 1] (φ s)) - d * f (φ^[m] (φ s))) / d ^ (m + 1)
      = d * ((f (φ^[m + 1 + 1] s) - d * f (φ^[m + 1] s)) / d ^ (m + 1 + 1)) := by
    intro m
    rw [← Function.iterate_succ_apply, ← Function.iterate_succ_apply, pow_succ _ (m + 1)]
    field_simp
  rw [tateLimit_def, tateLimit_def, tsum_congr hshift, tsum_mul_left,
    (summable_tateLimit hd hf s).tsum_eq_zero_add]
  simp only [Function.iterate_one, Function.iterate_zero, id_eq, zero_add, pow_one]
  field_simp
  ring

/-- Iterating `tateLimit_comp`: `tateLimit φ d f (φ^[n] s) = d ^ n * tateLimit φ d f s`. -/
theorem tateLimit_iterate (hd : 1 < d) (hf : ∀ s, |f (φ s) - d * f s| ≤ C) (n : ℕ) (s : S) :
    tateLimit φ d f (φ^[n] s) = d ^ n * tateLimit φ d f s :=
  apply_iterate_eq_pow_mul (tateLimit_comp hd hf) n s

/-- **The normalized iterates approximate Tate's limit geometrically**:
`|f (φ^[n] s) / dⁿ - tateLimit φ d f s| ≤ C / ((d - 1) * dⁿ)`. -/
theorem abs_div_pow_sub_tateLimit_le (hd : 1 < d) (hf : ∀ s, |f (φ s) - d * f s| ≤ C) (n : ℕ)
    (s : S) :
    |f (φ^[n] s) / d ^ n - tateLimit φ d f s| ≤ C / ((d - 1) * d ^ n) := by
  have hpos : (0 : ℝ) < d ^ n := pow_pos (by linarith) _
  have h := abs_tateLimit_sub_le hd hf (φ^[n] s)
  rw [tateLimit_iterate hd hf, abs_sub_comm] at h
  have e : f (φ^[n] s) / d ^ n - tateLimit φ d f s
      = (f (φ^[n] s) - d ^ n * tateLimit φ d f s) / d ^ n := by
    field_simp
  rw [e, abs_div, abs_of_pos hpos, ← div_div]
  exact div_le_div_of_nonneg_right h hpos.le

/-- **Tate's limit is the uniform limit of the normalized iterates** `f (φ^[n] s) / dⁿ`. -/
theorem tendstoUniformly_tateLimit (hd : 1 < d) (hf : ∀ s, |f (φ s) - d * f s| ≤ C) :
    TendstoUniformly (fun (n : ℕ) (s : S) ↦ f (φ^[n] s) / d ^ n) (tateLimit φ d f) atTop := by
  have hlim : Tendsto (fun n : ℕ ↦ C / (d - 1) / d ^ n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt hd)
  refine Metric.tendstoUniformly_iff.mpr fun ε hε ↦ ?_
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn s
  rw [Real.dist_eq, abs_sub_comm]
  exact (abs_div_pow_sub_tateLimit_le hd hf n s).trans_lt (by rwa [← div_div])

/-- **Tate's limit is the limit of the normalized iterates** `f (φ^[n] s) / dⁿ`. -/
theorem tendsto_tateLimit (hd : 1 < d) (hf : ∀ s, |f (φ s) - d * f s| ≤ C) (s : S) :
    Tendsto (fun n : ℕ ↦ f (φ^[n] s) / d ^ n) atTop (𝓝 (tateLimit φ d f s)) :=
  (tendstoUniformly_tateLimit hd hf).tendsto_at s

/-- A function at distance at most `C'` from a function with scaling error at most `C` has scaling
error at most `C + (1 + |d|) * C'`. -/
theorem abs_comp_sub_mul_le_of_abs_sub_le {g : S → ℝ} {C' : ℝ}
    (hf : ∀ s, |f (φ s) - d * f s| ≤ C) (hfg : ∀ s, |g s - f s| ≤ C') (s : S) :
    |g (φ s) - d * g s| ≤ C + (1 + |d|) * C' := by
  have h1 := hfg (φ s)
  have h2 : |d * (g s - f s)| ≤ |d| * C' := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hfg s) (abs_nonneg d)
  calc |g (φ s) - d * g s| = |(f (φ s) - d * f s) + (g (φ s) - f (φ s)) - d * (g s - f s)| := by
        congr 1; ring
    _ ≤ |f (φ s) - d * f s| + |g (φ s) - f (φ s)| + |d * (g s - f s)| := by
        have := abs_add_le (f (φ s) - d * f s) (g (φ s) - f (φ s))
        have := abs_sub (f (φ s) - d * f s + (g (φ s) - f (φ s))) (d * (g s - f s))
        linarith
    _ ≤ C + C' + |d| * C' := by gcongr; exact hf s
    _ = C + (1 + |d|) * C' := by ring

/-- **Rigidity**: a bounded function that scales by `d > 1` along `φ` vanishes. -/
theorem eq_zero_of_comp_eq_mul_of_abs_le {h : S → ℝ} {B : ℝ} (hd : 1 < d)
    (hh : ∀ s, h (φ s) = d * h s) (hB : ∀ s, |h s| ≤ B) (s : S) : h s = 0 := by
  by_contra hne
  have hpos : 0 < |h s| := abs_pos.mpr hne
  obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hd).atTop_mul_const hpos).eventually
    (eventually_gt_atTop B) |>.exists
  have := hB (φ^[n] s)
  rw [apply_iterate_eq_pow_mul hh, abs_mul, abs_of_pos (pow_pos (by linarith) n)] at this
  linarith

/-- **Rigidity for two scaling factors**: let `q` scale by `d > 1` and `l` by `e > 1` along `φ`,
with `d ≠ e`. If `q + l` is bounded, then `q` and `l` vanish. -/
theorem eq_zero_and_eq_zero_of_abs_add_le {q l : S → ℝ} {e B : ℝ} (hd : 1 < d) (he : 1 < e)
    (hde : d ≠ e) (hq : ∀ s, q (φ s) = d * q s) (hl : ∀ s, l (φ s) = e * l s)
    (hB : ∀ s, |q s + l s| ≤ B) : q = 0 ∧ l = 0 := by
  have hq₀ : q = 0 := by
    -- The scaling error of `q + l` for the factor `e` is `(d - e) q`, so `q` is bounded.
    refine funext <| eq_zero_of_comp_eq_mul_of_abs_le hd hq (B := (B + e * B) / |d - e|) fun s ↦ ?_
    rw [le_div_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hde)), ← abs_mul,
      show q s * (d - e) = (q (φ s) + l (φ s)) - e * (q s + l s) by rw [hq, hl]; ring]
    refine (abs_sub _ _).trans (add_le_add (hB _) ?_)
    rw [abs_mul, abs_of_pos (by linarith)]
    exact mul_le_mul_of_nonneg_left (hB s) (by linarith)
  exact ⟨hq₀, funext <| eq_zero_of_comp_eq_mul_of_abs_le he hl fun s ↦ by simpa [hq₀] using hB s⟩

/-- A function at distance at most `C'` from `f` is at distance at most `C / (d - 1) + C'` from
`tateLimit φ d f`. -/
theorem abs_tateLimit_sub_le_of_abs_sub_le (hd : 1 < d) (hf : ∀ s, |f (φ s) - d * f s| ≤ C)
    {g : S → ℝ} {C' : ℝ} (hgf : ∀ s, |g s - f s| ≤ C') (s : S) :
    |tateLimit φ d f s - g s| ≤ C / (d - 1) + C' :=
  (abs_sub_le _ (f s) _).trans <|
    add_le_add (abs_tateLimit_sub_le hd hf s) ((abs_sub_comm _ _).trans_le (hgf s))

/-- **Uniqueness of Tate's limit**: a function `g` that scales by `d > 1` along `φ` and lies at
bounded distance from `f` is `tateLimit φ d f`. No hypothesis on `f` is needed: such a `g` already
bounds the scaling error of `f`. -/
theorem tateLimit_unique (hd : 1 < d) {g : S → ℝ} (hg : ∀ s, g (φ s) = d * g s) {C' : ℝ}
    (hgf : ∀ s, |g s - f s| ≤ C') : tateLimit φ d f = g := by
  have hf : ∀ s, |f (φ s) - d * f s| ≤ 0 + (1 + |d|) * C' :=
    abs_comp_sub_mul_le_of_abs_sub_le (C := 0) (g := f) (f := g)
      (fun s ↦ by rw [hg, sub_self, abs_zero])
      (fun s ↦ by rw [abs_sub_comm]; exact hgf s)
  have hscale : ∀ s, tateLimit φ d f (φ s) - g (φ s) = d * (tateLimit φ d f s - g s) := by
    intro s
    rw [tateLimit_comp hd hf, hg]
    ring
  funext s
  exact sub_eq_zero.mp <| eq_zero_of_comp_eq_mul_of_abs_le (h := fun s ↦ tateLimit φ d f s - g s)
    hd hscale (abs_tateLimit_sub_le_of_abs_sub_le hd hf hgf) s

/-- **Characterization of Tate's limit**: when `f` scales by `d > 1` along `φ` up to a bounded
error, `tateLimit φ d f` is exactly the function that scales by `d` along `φ` and lies at bounded
distance from `f`. -/
theorem tateLimit_eq_iff (hd : 1 < d) (hf : ∀ s, |f (φ s) - d * f s| ≤ C) {g : S → ℝ} :
    tateLimit φ d f = g ↔ (∀ s, g (φ s) = d * g s) ∧ ∃ C' : ℝ, ∀ s, |g s - f s| ≤ C' := by
  refine ⟨?_, fun ⟨hg, C', hgf⟩ ↦ tateLimit_unique hd hg hgf⟩
  rintro rfl
  exact ⟨tateLimit_comp hd hf, C / (d - 1), abs_tateLimit_sub_le hd hf⟩

/-- **Tate's limit is unchanged under iteration**: for `k ≥ 1`, the Tate limit of `f` along
`φ^[k]` with factor `d ^ k` is the Tate limit along `φ` with factor `d`. -/
theorem tateLimit_iterate_pow (hd : 1 < d) (hf : ∀ s, |f (φ s) - d * f s| ≤ C) {k : ℕ}
    (hk : k ≠ 0) : tateLimit φ^[k] (d ^ k) f = tateLimit φ d f :=
  tateLimit_unique (one_lt_pow₀ hd hk) (tateLimit_iterate hd hf k) (abs_tateLimit_sub_le hd hf)

/-- A function that already scales by `d` along `φ` is its own Tate limit: every term of the
defining series vanishes. -/
theorem tateLimit_eq_self (hf : ∀ s, f (φ s) = d * f s) : tateLimit φ d f = f := by
  funext s
  simp [tateLimit_def, Function.iterate_succ_apply', hf]

/-- **Tate's limit only depends on `f` up to bounded functions**: if `f` has bounded scaling error
and `g` is at bounded distance from `f`, then `f` and `g` have the same Tate limit. -/
theorem tateLimit_eq_of_abs_sub_le (hd : 1 < d) (hf : ∀ s, |f (φ s) - d * f s| ≤ C)
    {g : S → ℝ} {C' : ℝ} (hfg : ∀ s, |g s - f s| ≤ C') : tateLimit φ d g = tateLimit φ d f :=
  tateLimit_unique hd (tateLimit_comp hd hf) (abs_tateLimit_sub_le_of_abs_sub_le hd hf hfg)

/-- **Tate's limit is additive** in functions with bounded scaling error. -/
theorem tateLimit_add (hd : 1 < d) (hf : ∀ s, |f (φ s) - d * f s| ≤ C) {g : S → ℝ} {C' : ℝ}
    (hg : ∀ s, |g (φ s) - d * g s| ≤ C') :
    tateLimit φ d (f + g) = tateLimit φ d f + tateLimit φ d g := by
  funext s
  simp only [tateLimit_def, Pi.add_apply]
  rw [add_add_add_comm, ← (summable_tateLimit hd hf s).tsum_add (summable_tateLimit hd hg s)]
  congr 1
  exact tsum_congr fun m ↦ by ring

/-- **Tate's limit is homogeneous** in `f`. This needs no hypothesis: scalars pass through every
`tsum` in `ℝ`, summable or not. -/
@[simp]
theorem tateLimit_smul (φ : S → S) (d c : ℝ) (f : S → ℝ) :
    tateLimit φ d (c • f) = c • tateLimit φ d f := by
  funext s
  simp only [tateLimit_def, Pi.smul_apply, smul_eq_mul]
  rw [mul_add, ← tsum_mul_left]
  congr 1
  exact tsum_congr fun m ↦ by ring

/-! ### Partial sums, nonnegativity and preperiodic points -/

/-- **The partial sums of the series defining `tateLimit` are the normalized iterates**: for
`d ≠ 0`, `f s + ∑_{m < n} (f (φ^[m+1] s) - d * f (φ^[m] s)) / d ^ (m + 1) = f (φ^[n] s) / dⁿ`.
-/
theorem add_sum_range_eq_div_pow (hd : d ≠ 0) (φ : S → S) (f : S → ℝ) (s : S) (n : ℕ) :
    f s + ∑ m ∈ Finset.range n, (f (φ^[m + 1] s) - d * f (φ^[m] s)) / d ^ (m + 1) =
      f (φ^[n] s) / d ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih, pow_succ]
    field_simp
    ring

/-- **The Tate limit of a nonnegative function is nonnegative.** This holds for every `d`, with
no bounded-error hypothesis on `f`. -/
theorem tateLimit_nonneg (hf : ∀ s, 0 ≤ f s) (s : S) : 0 ≤ tateLimit φ d f s := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp [tateLimit_def, hf s]
  by_cases hsum : Summable fun m : ℕ ↦ (f (φ^[m + 1] s) - d * f (φ^[m] s)) / d ^ (m + 1)
  · have hlim := (hsum.hasSum.tendsto_sum_nat.const_add (f s)).comp
      (tendsto_id.const_mul_atTop' two_pos)
    refine ge_of_tendsto hlim (Eventually.of_forall fun n ↦ ?_)
    rw [Function.comp_apply, id_eq, add_sum_range_eq_div_pow hd, pow_mul]
    exact div_nonneg (hf _) (pow_nonneg (sq_nonneg d) n)
  · rw [tateLimit_def, tsum_eq_zero_of_not_summable hsum, add_zero]
    exact hf s

/-- The value of Tate's limit at `s` only depends on `f` along the forward orbit of `s`. -/
theorem tateLimit_congr_forwardOrbit {g : S → ℝ} {s : S}
    (h : Set.EqOn f g (Function.forwardOrbit φ s)) : tateLimit φ d f s = tateLimit φ d g s := by
  have hit (m : ℕ) : f (φ^[m] s) = g (φ^[m] s) := h (Function.iterate_mem_forwardOrbit φ s m)
  rw [tateLimit_def, tateLimit_def, h (Function.self_mem_forwardOrbit φ s)]
  exact congrArg _ (tsum_congr fun m ↦ by rw [hit, hit])

/-- **A bounded function has Tate limit zero** for `d > 1`. -/
theorem tateLimit_eq_zero_of_abs_le (hd : 1 < d) {M : ℝ} (hf : ∀ s, |f s| ≤ M) :
    tateLimit φ d f = 0 :=
  tateLimit_unique hd (g := 0) (fun _ ↦ by simp) fun s ↦ by simpa using hf s

/-- **A function bounded along a forward orbit has Tate limit zero there**: for `d > 1`, if `|f|`
is bounded on the forward orbit of `s` under `φ`, then the Tate limit of `f` vanishes at `s`. -/
theorem tateLimit_eq_zero_of_abs_le_of_mem_forwardOrbit (hd : 1 < d) {s : S} {M : ℝ}
    (hf : ∀ t ∈ Function.forwardOrbit φ s, |f t| ≤ M) : tateLimit φ d f s = 0 := by
  classical
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hf s (Function.self_mem_forwardOrbit φ s))
  rw [tateLimit_congr_forwardOrbit (g := (Function.forwardOrbit φ s).indicator f)
    fun t ht ↦ (Set.indicator_of_mem ht f).symm]
  refine congrFun (tateLimit_eq_zero_of_abs_le hd (M := M) fun t ↦ ?_) s
  by_cases ht : t ∈ Function.forwardOrbit φ s
  · rw [Set.indicator_of_mem ht]
    exact hf t ht
  · rwa [Set.indicator_of_notMem ht, abs_zero]

/-- **Preperiodic points have Tate limit zero**: for `d > 1`, every Tate limit along `φ` vanishes
at a preperiodic point `s` of `φ`, with no hypothesis on `f`. -/
theorem tateLimit_eq_zero_of_isPreperiodicPt (hd : 1 < d) {s : S}
    (hs : Function.IsPreperiodicPt φ s) : tateLimit φ d f s = 0 := by
  obtain ⟨M, hM⟩ := (hs.finite_forwardOrbit.image fun t ↦ |f t|).bddAbove
  exact tateLimit_eq_zero_of_abs_le_of_mem_forwardOrbit hd fun t ht ↦
    hM (Set.mem_image_of_mem _ ht)

/-- **Preperiodic points have bounded height**: if `f` scales by `d > 1` along `φ` with error at
most `C`, then `f s ≤ C / (d - 1)` at every preperiodic point `s` of `φ`. -/
theorem le_div_sub_one_of_isPreperiodicPt (hd : 1 < d) (hf : ∀ s, |f (φ s) - d * f s| ≤ C) {s : S}
    (hs : Function.IsPreperiodicPt φ s) : f s ≤ C / (d - 1) := by
  have h := abs_tateLimit_sub_le hd hf s
  rw [tateLimit_eq_zero_of_isPreperiodicPt hd hs, zero_sub, abs_neg] at h
  exact (le_abs_self _).trans h

/-- **Zero Tate limit and the Northcott property give preperiodicity.** Let `f` scale by `d > 1`
along `φ` up to a bounded error, and let `A` be a forward-invariant set on which `f` takes values
`≤ B` at only finitely many points, for every `B`. Then every point of `A` with Tate limit zero is
preperiodic for `φ`.

The finiteness hypothesis cannot be dropped: along the successor map of `ℤ` the zero function has
Tate limit zero, and no point is preperiodic. -/
theorem isPreperiodicPt_of_tateLimit_eq_zero (hd : 1 < d) (hf : ∀ s, |f (φ s) - d * f s| ≤ C)
    {A : Set S} (hA : Set.MapsTo φ A A) (hfin : ∀ B : ℝ, {t ∈ A | f t ≤ B}.Finite) {s : S}
    (hs : s ∈ A) (h0 : tateLimit φ d f s = 0) : Function.IsPreperiodicPt φ s := by
  -- Along the orbit of `s` the Tate limit is zero, so `f` stays below `C / (d - 1)`.
  refine Function.isPreperiodicPt_iff_finite_forwardOrbit.mpr
    ((hfin (C / (d - 1))).subset fun t ht ↦ ?_)
  obtain ⟨n, rfl⟩ := Function.mem_forwardOrbit.mp ht
  refine ⟨hA.iterate n hs, ?_⟩
  have h := abs_tateLimit_sub_le hd hf (φ^[n] s)
  rw [tateLimit_iterate hd hf, h0, mul_zero, zero_sub, abs_neg] at h
  exact (le_abs_self _).trans h

/-- **The points of Tate limit zero are the preperiodic points**, for a function `f` with the
Northcott property that scales by `d > 1` along `φ` up to a bounded error. -/
theorem tateLimit_eq_zero_iff_isPreperiodicPt [Northcott f] (hd : 1 < d)
    (hf : ∀ s, |f (φ s) - d * f s| ≤ C) {s : S} :
    tateLimit φ d f s = 0 ↔ Function.IsPreperiodicPt φ s :=
  ⟨isPreperiodicPt_of_tateLimit_eq_zero hd hf (Set.mapsTo_univ φ _)
    (fun B ↦ by simpa using Northcott.finite_le (h := f) B) (Set.mem_univ s),
    tateLimit_eq_zero_of_isPreperiodicPt hd⟩

section Semiconj

variable {T : Type*} {ψ : T → T} {π : S → T}

/-- Pulling a function `g` back along a semiconjugacy `π` from `φ` to `ψ` pulls its Tate limit
back, with no hypothesis on `g` or `d`. -/
theorem tateLimit_comp_of_semiconj (hπ : Function.Semiconj π φ ψ) (d : ℝ) (g : T → ℝ) (s : S) :
    tateLimit φ d (g ∘ π) s = tateLimit ψ d g (π s) := by
  simp only [tateLimit_def, Function.comp_apply, (hπ.iterate_right _).eq]

/-- **Tate's limit is transported along semiconjugacies**: let `π` be a semiconjugacy from `φ` to
`ψ`, let `g` scale by `d > 1` along `ψ` up to a bounded error, and let `f` be at bounded distance
from `g ∘ π`. Then the Tate limit of `f` along `φ` is that of `g` along `ψ`, composed with `π`. -/
theorem tateLimit_eq_of_semiconj (hπ : Function.Semiconj π φ ψ) (hd : 1 < d) {g : T → ℝ}
    (hg : ∀ t, |g (ψ t) - d * g t| ≤ C) {C' : ℝ} (hfg : ∀ s, |f s - g (π s)| ≤ C') :
    tateLimit φ d f = tateLimit ψ d g ∘ π :=
  (tateLimit_eq_of_abs_sub_le hd (f := g ∘ π) (fun s ↦ by simpa [hπ.eq] using hg (π s)) hfg).trans
    (funext fun s ↦ tateLimit_comp_of_semiconj hπ d g s)

end Semiconj

/-! ### Tate's limit of a height class -/

namespace HeightClass

/-- The height class of `f` is multiplied by `d` under pullback along `φ` exactly when `f` scales by
`d` along `φ` up to a bounded error. -/
theorem pullback_mk_eq_smul_mk_iff :
    pullback φ (mk f) = d • mk f ↔ ∃ C, ∀ s, |f (φ s) - d * f s| ≤ C := by
  rw [pullback_mk, ← Submodule.Quotient.mk_smul, mk_eq_mk_iff]
  simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul]

/-- **Tate's limit of a height class** `η` along `φ : S → S` with scaling factor `d`: the Tate limit
of any function of class `η`. It does not depend on the function if `1 < d` and the pullback of `η`
along `φ` is `d • η` (`TauCeti.HeightClass.tateLimit_mk`), and then it is the only function of class
`η` that scales by `d` along `φ` (`TauCeti.HeightClass.tateLimit_unique`). -/
noncomputable def tateLimit (φ : S → S) (d : ℝ) (η : HeightClass S) : S → ℝ :=
  TauCeti.tateLimit φ d (Function.surjInv (Submodule.Quotient.mk_surjective _) η)

/-- The Tate limit of the height class of `f` is the Tate limit of `f`. -/
theorem tateLimit_mk (hd : 1 < d) (hf : pullback φ (mk f) = d • mk f) :
    tateLimit φ d (mk f) = TauCeti.tateLimit φ d f := by
  obtain ⟨C, hC⟩ := pullback_mk_eq_smul_mk_iff.mp hf
  obtain ⟨C', hC'⟩ := mk_eq_mk_iff.mp
    (Function.surjInv_eq (Submodule.Quotient.mk_surjective _) (mk f))
  exact tateLimit_eq_of_abs_sub_le hd hC hC'

variable {η θ : HeightClass S}

/-- The Tate limit of a height class is a function of this class. -/
theorem mk_tateLimit (hd : 1 < d) (hη : pullback φ η = d • η) : mk (tateLimit φ d η) = η := by
  induction η using Submodule.Quotient.induction_on with | H f => ?_
  obtain ⟨C, hC⟩ := pullback_mk_eq_smul_mk_iff.mp hη
  rw [tateLimit_mk hd hη]
  exact mk_eq_mk_iff.mpr ⟨_, abs_tateLimit_sub_le hd hC⟩

/-- The Tate limit of a height class scales by `d` along `φ`. -/
theorem tateLimit_comp (hd : 1 < d) (hη : pullback φ η = d • η) (s : S) :
    tateLimit φ d η (φ s) = d * tateLimit φ d η s := by
  induction η using Submodule.Quotient.induction_on with | H f => ?_
  obtain ⟨C, hC⟩ := pullback_mk_eq_smul_mk_iff.mp hη
  rw [tateLimit_mk hd hη]
  exact TauCeti.tateLimit_comp hd hC s

/-- **Uniqueness of the Tate limit of a height class**: it is the only function of this class that
scales by `d > 1` along `φ`. -/
theorem tateLimit_unique (hd : 1 < d) {g : S → ℝ} (hg : ∀ s, g (φ s) = d * g s) (hgη : mk g = η) :
    tateLimit φ d η = g := by
  subst hgη
  rw [tateLimit_mk hd (pullback_mk_eq_smul_mk_iff.mpr ⟨0, fun s ↦ by simp [hg]⟩),
    tateLimit_eq_self hg]

/-- Let `f` scale by `d > 1` along `φ`, and let `ψ` commute with `φ`. If `f` scales by `m` along `ψ`
up to a bounded error, then it does so exactly. -/
theorem comp_eq_mul_of_pullback_mk_eq_smul (hd : 1 < d) (hf : ∀ s, f (φ s) = d * f s) {ψ : S → S}
    (hψ : Function.Commute ψ φ) {m : ℝ} (h : pullback ψ (mk f) = m • mk f) (s : S) :
    f (ψ s) = m * f s := by
  have h₁ : tateLimit φ d (m • mk f) = f ∘ ψ :=
    tateLimit_unique hd (fun t ↦ by simp only [Function.comp_apply, hψ.eq, hf])
      ((pullback_mk ψ f).symm.trans h)
  have h₂ : tateLimit φ d (m • mk f) = m • f :=
    tateLimit_unique hd (fun t ↦ by simp only [Pi.smul_apply, smul_eq_mul, hf]; ring)
      (Submodule.Quotient.mk_smul _ _ _)
  exact congrFun (h₁.symm.trans h₂) s

/-- The Tate limit is additive in height classes that `φ` multiplies by `d`. -/
theorem tateLimit_add (hd : 1 < d) (hη : pullback φ η = d • η) (hθ : pullback φ θ = d • θ) :
    tateLimit φ d (η + θ) = tateLimit φ d η + tateLimit φ d θ :=
  tateLimit_unique hd
    (fun s ↦ by simp only [Pi.add_apply, tateLimit_comp hd hη, tateLimit_comp hd hθ, mul_add])
    ((Submodule.Quotient.mk_add _).trans
      (congrArg₂ (· + ·) (mk_tateLimit hd hη) (mk_tateLimit hd hθ)))

end HeightClass

end TauCeti
