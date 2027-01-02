/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Calculus.Deriv.ChordGraph
import TauCeti.Analysis.Calculus.Deriv.MeanValue

/-!
# Linear growth from a convergent derivative

If the derivative of a function `f` of one real variable tends to `c` at `+∞`, then `f` grows like
`x • c`: `x⁻¹ • f x → c` (`TauCeti.tendsto_inv_smul_atTop_of_tendsto_deriv`). This is the `∞ / ∞`
form of l'Hôpital's rule with denominator `x`, which Mathlib's `HasDerivAt.lhopital_zero_atTop`
(a `0 / 0` statement) does not cover. The local counterpart at a point, integrating a little-o
bound on the derivative, is Mathlib's `Convex.isLittleO_pow_succ_real`.

In particular a real function whose derivative tends to a positive limit at `+∞` tends to `+∞`
(`TauCeti.tendsto_atTop_atTop_of_tendsto_deriv`); if its derivative also tends to a negative limit
at `-∞`, it is bounded below (`TauCeti.bddBelow_range_of_tendsto_deriv`). A function which is
bounded near `+∞` and whose derivative converges there has derivative tending to `0`
(`TauCeti.eq_zero_of_isBoundedUnder_of_tendsto_deriv`, with the convergent case
`TauCeti.eq_zero_of_tendsto_of_tendsto_deriv`). For a solution of an autonomous equation `x' = F x`
with continuous `F`, the convergent case implies that a limit of the solution at `+∞` or at `-∞`
is a zero of `F` (`TauCeti.apply_eq_zero_of_tendsto_atTop_of_hasDerivAt`,
`TauCeti.apply_eq_zero_of_tendsto_atBot_of_hasDerivAt`).

If `f` is bounded near `0⁺` and `x • f' x` converges there, the limit is `0`
(`TauCeti.eq_zero_of_isBoundedUnder_of_tendsto_smul_deriv_nhdsGT_zero`).

A function whose derivative tends to `b` at `+∞` outgrows every line of smaller slope:
`c x - f x → -∞` for `c < b` (`TauCeti.tendsto_mul_sub_atTop_atBot_of_tendsto_deriv`). So a
continuous function, differentiable near both ends, whose derivative tends to `a` at `-∞` and to
`b` at `+∞` lies above `c x` up to a constant for every `a < c < b`
(`TauCeti.exists_forall_mul_sub_le_of_tendsto_deriv`), as a decay weight `δ |s|` does for
`|c| < δ`.

More generally, the comparison form of the `∞ / ∞` rule holds for any real denominator: if
`g → +∞` with `g' ≥ 0` eventually, and `f' = o(g')`, then `f = o(g)`
(`TauCeti.isLittleO_atTop_of_hasDerivAt`), and likewise as `x` tends to the right end of any
interval (`TauCeti.isLittleO_map_val_atTop_of_hasDerivAt`). For real `f` it gives the form for
asymptotic equivalence: `f' ∼ g'` implies `f ∼ g`
(`TauCeti.isEquivalent_atTop_of_hasDerivAt`). It compares a function with an
explicit primitive of a dominant integrand, as in the asymptotics of `∫ˣ e^{2ξ} ξ' (1 + o(1))`,
where only the derivatives are known in closed form. The proof is the mean value inequality with
variable bound (`image_norm_le_of_norm_deriv_right_le_deriv_boundary'`). The linear-growth
statement above is derived from it with `g x = x`, applied to `f x - x • c`.

At a finite left endpoint, if `f → 0`, `g' ≥ 0` eventually and `f' = o(g')` as `x ↓ a`, then
`f = o(g)` (`TauCeti.isLittleO_nhdsGT_of_hasDerivAt`). Here `g` need not tend to zero.

Two real functions can also be compared through their derivatives alone: if `g → +∞` and
eventually `g' ≤ f'`, then `f → +∞` (`TauCeti.tendsto_atTop_atTop_of_hasDerivAt_le`). A real
function whose derivative tends to `+∞` grows faster than linearly
(`TauCeti.isLittleO_id_of_tendsto_deriv_atTop`).

At a singular endpoint, if `r^(n+1) • f' r → 0` as `r → 0⁺` for a positive integer `n`, then
`r^n • f r → 0` (`TauCeti.tendsto_pow_smul_nhdsGT_zero_of_hasDerivAt`). This follows by
comparing `f (1/t)` with `t^n` at `+∞`.
-/

public section

open Filter Topology Set Asymptotics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f f' : ℝ → E}

namespace TauCeti

/-- **L'Hôpital's rule for little-o from the right at `a`.** Let `f` take values in a real normed
space and let `g` be real, with derivatives `f'` and `g'` near `a` on the right. If `f → 0`,
`g' ≥ 0` near `a` and `f' = o(g')`, then `f = o(g)` as `x ↓ a`. -/
theorem isLittleO_nhdsGT_of_hasDerivAt {a : ℝ} {g g' : ℝ → ℝ}
    (hf : ∀ᶠ x in 𝓝[>] a, HasDerivAt f (f' x) x) (hg : ∀ᶠ x in 𝓝[>] a, HasDerivAt g (g' x) x)
    (hg₀ : ∀ᶠ x in 𝓝[>] a, 0 ≤ g' x) (hf₀ : Tendsto f (𝓝[>] a) (𝓝 0))
    (hfg : f' =o[𝓝[>] a] g') : f =o[𝓝[>] a] g := by
  refine IsLittleO.of_bound fun ε hε ↦ ?_
  obtain ⟨b, hab, hb⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    ((hf.and hg).and (hg₀.and (hfg.bound hε)))
  rw [mem_Ioi] at hab
  have hIoo : ∀ᶠ x in 𝓝[>] a, x ∈ Ioo a b := Ioo_mem_nhdsGT hab
  by_cases hneg : ∃ x₀ ∈ Ioo a b, g x₀ < 0
  · -- `g ≤ g x₀ < 0` on `(a, x₀)`, so `g` is bounded away from `0`, while `f → 0`
    obtain ⟨x₀, hx₀, hgx₀⟩ := hneg
    have hmono := monotoneOn_of_hasDerivAt_nonneg (convex_Ioo a b) (fun x hx ↦ (hb hx).1.2)
      fun x hx ↦ (hb (interior_subset hx)).2.1
    filter_upwards [Ioo_mem_nhdsGT hx₀.1,
      hf₀.norm.eventually_le_const (u := ε * -g x₀) (by simpa using mul_pos hε (neg_pos.2 hgx₀))]
      with x hx hfx
    have hle := hmono ⟨hx.1, hx.2.trans hx₀.2⟩ hx₀ hx.2.le
    refine hfx.trans (mul_le_mul_of_nonneg_left ?_ hε.le)
    rw [Real.norm_of_nonpos (hle.trans hgx₀.le)]
    exact neg_le_neg hle
  · push Not at hneg
    filter_upwards [hIoo] with x hx
    rw [Real.norm_of_nonneg (hneg x hx)]
    have hlim : Tendsto (fun s ↦ ‖f x - f s‖) (𝓝[>] a) (𝓝 ‖f x‖) := by
      simpa using (hf₀.const_sub (f x)).norm
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT hx.1] with s hs
    -- the mean value inequality on `[s, x]`
    have hd (y : ℝ) (hy : y ∈ Icc s x) := hb ⟨hs.1.trans_le hy.1, hy.2.trans_lt hx.2⟩
    have hmv := norm_sub_le_mul_sub_of_norm_deriv_le_mul_deriv
      (x := g) (x' := g') (w := f) (w' := f') (ε := ε)
      (fun y hy ↦ (hd y hy).1.2.hasDerivWithinAt)
      (fun y hy ↦ (hd y hy).1.1.hasDerivWithinAt)
      (fun y hy ↦ by
        obtain ⟨h0, h⟩ := (hd y (Ico_subset_Icc_self hy)).2
        rwa [Real.norm_of_nonneg h0] at h) (left_mem_Icc.2 hs.2.le) (right_mem_Icc.2 hs.2.le)
    exact hmv.trans (mul_le_mul_of_nonneg_left
      (sub_le_self _ (hneg s ⟨hs.1, hs.2.trans hx.2⟩)) hε.le)

/-- **L'Hôpital's rule for little-o at the right end of an interval.** Let `s` be an
order-connected set of reals and let `l` be the filter `x → sup s` within `s`, the image of
`atTop` on the subtype `s`. Let `f` take values in a real normed space and let `g` be real, with
derivatives `f'` and `g'` eventually along `l`. If `g → +∞`, `g' ≥ 0` eventually and
`f' = o(g')` along `l`, then `f = o(g)` along `l`. For `s = (a, b)` the filter `l` is `𝓝[<] b`
(`Filter.map_coe_Ioo_atTop`), and for `s = (a, ∞)` it is `atTop` (`Filter.map_val_Ioi_atTop`). -/
theorem isLittleO_map_val_atTop_of_hasDerivAt {s : Set ℝ} (hs : s.OrdConnected) {g g' : ℝ → ℝ}
    (hf : ∀ᶠ x in map ((↑) : s → ℝ) atTop, HasDerivAt f (f' x) x)
    (hg : ∀ᶠ x in map ((↑) : s → ℝ) atTop, HasDerivAt g (g' x) x)
    (hg₀ : ∀ᶠ x in map ((↑) : s → ℝ) atTop, 0 ≤ g' x)
    (hgt : Tendsto g (map ((↑) : s → ℝ) atTop) atTop)
    (hfg : f' =o[map ((↑) : s → ℝ) atTop] g') : f =o[map ((↑) : s → ℝ) atTop] g := by
  refine IsLittleO.of_bound fun c hc ↦ ?_
  rcases isEmpty_or_nonempty s with hs0 | hs0
  · exact eventually_map.2 (Eventually.of_forall fun y ↦ isEmptyElim y)
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.1 <| eventually_map.1 <|
    (hf.and hg).and (hg₀.and (hfg.bound (half_pos hc)))
  -- the mean value inequality on `[x₀, x] ⊆ s`: `‖f x - f x₀‖ ≤ c / 2 (g x - g x₀)`
  have hmv (x : ℝ) (hxs : x ∈ s) (hx : (x₀ : ℝ) ≤ x) :
      ‖f x - f x₀‖ ≤ c / 2 * (g x - g x₀) := by
    have hd (y : ℝ) (hy : y ∈ Icc (x₀ : ℝ) x) :=
      hx₀ ⟨y, hs.out x₀.property hxs hy⟩ (Subtype.mk_le_mk.2 hy.1)
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary' (f := fun y ↦ f y - f x₀)
      (f' := f') (B := fun y ↦ c / 2 * (g y - g x₀)) (B' := fun y ↦ c / 2 * g' y)
      (fun y hy ↦ ((hd y hy).1.1.continuousAt.sub continuousAt_const).continuousWithinAt)
      (fun y hy ↦ ((hd y (Ico_subset_Icc_self hy)).1.1.sub_const (f x₀)).hasDerivWithinAt)
      (by simp) (fun y hy ↦ (((hd y hy).1.2.continuousAt.sub
        continuousAt_const).const_mul _).continuousWithinAt)
      (fun y hy ↦ (((hd y (Ico_subset_Icc_self hy)).1.2.sub_const (g x₀)).const_mul
        (c / 2)).hasDerivWithinAt) (fun y hy ↦ ?_) ⟨hx, le_rfl⟩
    obtain ⟨h0, h⟩ := (hd y (Ico_subset_Icc_self hy)).2
    rwa [Real.norm_of_nonneg h0] at h
  have hx₀' : ∀ᶠ x in map ((↑) : s → ℝ) atTop, x ∈ s ∧ (x₀ : ℝ) ≤ x :=
    eventually_map.2 ((eventually_ge_atTop x₀).mono fun y hy ↦ ⟨y.property, hy⟩)
  filter_upwards [hx₀',
    hgt.eventually_ge_atTop (2 / c * ‖f x₀‖ + |g x₀|), hgt.eventually_ge_atTop 0] with x hx hgx hg0
  rw [Real.norm_of_nonneg hg0]
  have h1 := norm_sub_norm_le (f x) (f x₀)
  have h2 := hmv x hx.1 hx.2
  have h3 := neg_le_abs (g x₀)
  have h4 : c / 2 * (2 / c * ‖f x₀‖ + |g x₀|) ≤ c / 2 * g x :=
    mul_le_mul_of_nonneg_left hgx (by positivity)
  have h5 : c / 2 * (2 / c * ‖f x₀‖) = ‖f x₀‖ := by field_simp
  nlinarith [h1, h2, h3, h4, h5, abs_nonneg (g x₀)]

/-- **L'Hôpital's rule for little-o at `+∞`.** Let `f` take values in a real normed space and let
`g` be real, with derivatives `f'` and `g'` eventually. If `g → +∞`, `g' ≥ 0` eventually and
`f' = o(g')`, then `f = o(g)`. -/
theorem isLittleO_atTop_of_hasDerivAt {g g' : ℝ → ℝ} (hf : ∀ᶠ x in atTop, HasDerivAt f (f' x) x)
    (hg : ∀ᶠ x in atTop, HasDerivAt g (g' x) x) (hg₀ : ∀ᶠ x in atTop, 0 ≤ g' x)
    (hgt : Tendsto g atTop atTop) (hfg : f' =o[atTop] g') : f =o[atTop] g := by
  have h : map ((↑) : ↥(univ : Set ℝ) → ℝ) atTop = atTop :=
    map_val_atTop_of_Ici_subset (a := 0) (subset_univ _)
  have := isLittleO_map_val_atTop_of_hasDerivAt (f := f) (f' := f') (g := g) (g' := g')
    ordConnected_univ (by rwa [h]) (by rwa [h])
    (by rwa [h]) (by rwa [h]) (by rwa [h])
  rwa [h] at this

/-- **L'Hôpital's rule for asymptotic equivalence at `+∞`.** If `f` and `g` are real with
derivatives `f'` and `g'` eventually, `g → +∞`, `g' ≥ 0` eventually and `f' ∼ g'`, then
`f ∼ g`. -/
theorem isEquivalent_atTop_of_hasDerivAt {f f' g g' : ℝ → ℝ}
    (hf : ∀ᶠ x in atTop, HasDerivAt f (f' x) x) (hg : ∀ᶠ x in atTop, HasDerivAt g (g' x) x)
    (hg₀ : ∀ᶠ x in atTop, 0 ≤ g' x) (hgt : Tendsto g atTop atTop) (hfg : f' ~[atTop] g') :
    f ~[atTop] g :=
  isLittleO_atTop_of_hasDerivAt (hf.mp (hg.mono fun _ h h' ↦ h'.sub h)) hg hg₀ hgt hfg.isLittleO

/-- If eventually `v′(x) = x w(x)` and `v(x)/x² = o(w(x))` at infinity, the derivative
of `v(x)/x` is asymptotic to `w(x)`. -/
theorem eventually_hasDerivAt_div_self_and_isEquivalent_atTop {v w : ℝ → ℝ}
    (hv : ∀ᶠ x in atTop, HasDerivAt v (x * w x) x)
    (h : (fun x ↦ v x / x ^ 2) =o[atTop] w) :
    (∀ᶠ x in atTop, HasDerivAt (fun y ↦ v y / y) (w x - v x / x ^ 2) x) ∧
      (fun x ↦ w x - v x / x ^ 2) ~[atTop] w := by
  refine ⟨?_, IsEquivalent.refl.sub_isLittleO h⟩
  filter_upwards [hv, eventually_ne_atTop 0] with x hx hx₀
  exact (hx.div (hasDerivAt_id' x) hx₀).congr_deriv (by field_simp)

/-- **Comparison of derivatives at `+∞`.** If `g → +∞` and eventually `g' ≤ f'`, then
`f → +∞`. -/
theorem tendsto_atTop_atTop_of_hasDerivAt_le {f f' g g' : ℝ → ℝ}
    (hf : ∀ᶠ x in atTop, HasDerivAt f (f' x) x) (hg : ∀ᶠ x in atTop, HasDerivAt g (g' x) x)
    (hle : ∀ᶠ x in atTop, g' x ≤ f' x) (hgt : Tendsto g atTop atTop) : Tendsto f atTop atTop := by
  obtain ⟨a, ha⟩ := eventually_atTop.1 (hf.and (hg.and hle))
  have hmono : MonotoneOn (fun x ↦ f x - g x) (Ici a) :=
    monotoneOn_of_hasDerivAt_nonneg (convex_Ici a) (fun x hx ↦ (ha x hx).1.sub (ha x hx).2.1)
      fun x hx ↦ sub_nonneg.2 (ha x (interior_subset hx)).2.2
  refine tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_right atTop (f a - g a) hgt)
  filter_upwards [eventually_ge_atTop a] with x hx
  linarith [hmono (mem_Ici.2 le_rfl) (mem_Ici.2 hx) hx]

/-- **Superlinear growth.** If the derivative of a real function `g` tends to `+∞` at `+∞`, then
`x = o(g x)`. -/
theorem isLittleO_id_of_tendsto_deriv_atTop {g g' : ℝ → ℝ}
    (hg : ∀ᶠ x in atTop, HasDerivAt g (g' x) x) (hg' : Tendsto g' atTop atTop) :
    id =o[atTop] g :=
  isLittleO_atTop_of_hasDerivAt (.of_forall hasDerivAt_id) hg (hg'.eventually_ge_atTop 0)
    (tendsto_atTop_atTop_of_hasDerivAt_le hg (.of_forall hasDerivAt_id)
      (hg'.eventually_ge_atTop 1) tendsto_id)
    (isLittleO_const_left.2 (.inr (tendsto_abs_atTop_atTop.comp hg')))

/-- If `r^(n+1) f'(r) → 0` as `r → 0⁺` for a positive integer `n`, then `r^n f(r) → 0`.
No differentiability at the endpoint is needed. -/
theorem tendsto_pow_smul_nhdsGT_zero_of_hasDerivAt {n : ℕ} (hn : 0 < n)
    (hf : ∀ᶠ r in 𝓝[>] (0 : ℝ), HasDerivAt f (f' r) r)
    (h : Tendsto (fun r ↦ r ^ (n + 1) • f' r) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto (fun r ↦ r ^ n • f r) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  -- Compare `f(1/t)` with `t^n` as `t → ∞`.
  have hd : ∀ᶠ t : ℝ in atTop,
      HasDerivAt (fun s : ℝ ↦ f s⁻¹) (-(t ^ 2)⁻¹ • f' t⁻¹) t := by
    filter_upwards [eventually_gt_atTop 0, tendsto_inv_atTop_nhdsGT_zero.eventually hf]
      with t ht ht'
    exact ht'.scomp t (hasDerivAt_inv ht.ne')
  have ho : (fun t : ℝ ↦ -(t ^ 2)⁻¹ • f' t⁻¹) =o[atTop] fun t ↦ (n : ℝ) * t ^ (n - 1) := by
    rw [← isLittleO_norm_left]
    refine isLittleO_of_tendsto' ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with t ht
      exact fun he ↦ absurd he (by positivity)
    have ht := (h.comp tendsto_inv_atTop_nhdsGT_zero).norm.div_const (n : ℝ)
    rw [norm_zero, zero_div] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    simp only [Function.comp_apply, norm_smul, norm_neg, inv_pow, norm_inv, norm_pow,
      Real.norm_of_nonneg ht.le]
    rw [pow_succ, ← pow_sub_one_mul hn.ne' t]
    field_simp
  have hsmall := isLittleO_atTop_of_hasDerivAt hd (.of_forall (hasDerivAt_pow n))
    ((eventually_gt_atTop 0).mono fun t ht ↦ by positivity) (tendsto_pow_atTop hn.ne') ho
  simpa [Function.comp_def, inv_pow] using
    hsmall.tendsto_inv_smul_nhds_zero.comp tendsto_inv_nhdsGT_zero

/-- **Linear growth from a convergent derivative.** If the derivative of `f` tends to `c` at
`+∞`, then `x⁻¹ • f x` tends to `c`. -/
theorem tendsto_inv_smul_atTop_of_tendsto_deriv {c : E}
    (hf : ∀ᶠ x in atTop, HasDerivAt f (f' x) x) (hf' : Tendsto f' atTop (𝓝 c)) :
    Tendsto (fun x ↦ x⁻¹ • f x) atTop (𝓝 c) := by
  -- Subtract the linear function `x • c`: by l'Hôpital's rule with denominator `x`, the
  -- remainder is `o(x)`, as its derivative `f' - c` tends to `0`.
  have ho : (fun x ↦ f x - x • c) =o[atTop] id :=
    isLittleO_atTop_of_hasDerivAt (f' := fun x ↦ f' x - c) (g' := fun _ ↦ 1)
      (hf.mono fun x hx ↦ by
        convert hx.sub ((hasDerivAt_id x).smul_const c) using 1 <;> first | rfl | simp)
      (Eventually.of_forall hasDerivAt_id) (Eventually.of_forall fun _ ↦ zero_le_one) tendsto_id
      ((isLittleO_one_iff ℝ).2 (by simpa using hf'.sub_const c))
  refine (by simpa using ho.tendsto_inv_smul_nhds_zero.add_const c :
    Tendsto (fun x ↦ x⁻¹ • (f x - x • c) + c) atTop (𝓝 c)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  simp [smul_sub, smul_smul, inv_mul_cancel₀ hx.ne']

/-- **A derivative with a positive limit makes the function tend to `+∞`.** If the derivative of a
real function `g` tends to `c > 0` at `+∞`, then `g` tends to `+∞`. -/
theorem tendsto_atTop_atTop_of_tendsto_deriv {g g' : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hg : ∀ᶠ x in atTop, HasDerivAt g (g' x) x) (hg' : Tendsto g' atTop (𝓝 c)) :
    Tendsto g atTop atTop := by
  -- `g x = x * (x⁻¹ * g x)`, where `x⁻¹ * g x` tends to `c`.
  refine (tendsto_id.atTop_mul_pos hc
    (by simpa using tendsto_inv_smul_atTop_of_tendsto_deriv hg hg')).congr' ?_
  filter_upwards [eventually_ne_atTop 0] with x hx
  simp [mul_inv_cancel_left₀ hx]

/-- **A derivative with limits of opposite signs bounds the function below.** If the derivative of
a real function `g` tends to `a < 0` at `-∞` and to `b > 0` at `+∞`, then `g` tends to `+∞` at both
ends, so it is bounded below. -/
theorem bddBelow_range_of_tendsto_deriv {g g' : ℝ → ℝ} {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    (hg : ∀ x, HasDerivAt g (g' x) x) (hbot : Tendsto g' atBot (𝓝 a))
    (htop : Tendsto g' atTop (𝓝 b)) : BddBelow (range g) := by
  have hneg : Tendsto (fun x ↦ g (-x)) atTop atTop :=
    tendsto_atTop_atTop_of_tendsto_deriv (neg_pos.2 ha)
      (.of_forall fun x ↦ by simpa [Function.comp_def] using (hg (-x)).scomp x (hasDerivAt_neg x))
      (hbot.comp tendsto_neg_atTop_atBot).neg
  have hcocompact : Tendsto g (cocompact ℝ) atTop := by
    rw [cocompact_eq_atBot_atTop]
    exact (by simpa [Function.comp_def] using hneg.comp tendsto_neg_atBot_atTop :
      Tendsto g atBot atTop).sup (tendsto_atTop_atTop_of_tendsto_deriv hb (.of_forall hg) htop)
  obtain ⟨x, hx⟩ :=
    (continuous_iff_continuousAt.2 fun x ↦ (hg x).continuousAt).exists_forall_le hcocompact
  exact ⟨g x, by rintro _ ⟨y, rfl⟩; exact hx y⟩

/-- **The limit of the derivative of a bounded function is `0`.** If `f` is bounded near `+∞` and
its derivative tends to `c`, then `c = 0`: otherwise `f` would grow like `x • c`. -/
theorem eq_zero_of_isBoundedUnder_of_tendsto_deriv {c : E}
    (hf : ∀ᶠ x in atTop, HasDerivAt f (f' x) x) (hf' : Tendsto f' atTop (𝓝 c))
    (hb : IsBoundedUnder (· ≤ ·) atTop (norm ∘ f)) : c = 0 :=
  tendsto_nhds_unique (tendsto_inv_smul_atTop_of_tendsto_deriv hf hf')
    (tendsto_inv_atTop_zero.zero_smul_isBoundedUnder_le hb)

/-- **A convergent function has derivative tending to `0`, if the derivative converges.** If `f`
converges at `+∞` and its derivative tends to `c`, then `c = 0`: otherwise `f` would grow like
`x • c`. -/
theorem eq_zero_of_tendsto_of_tendsto_deriv {c L : E}
    (hf : ∀ᶠ x in atTop, HasDerivAt f (f' x) x) (hf' : Tendsto f' atTop (𝓝 c))
    (hL : Tendsto f atTop (𝓝 L)) : c = 0 :=
  eq_zero_of_isBoundedUnder_of_tendsto_deriv hf hf' hL.norm.isBoundedUnder_le

/-- **A bounded function has no logarithmic growth at `0`.** If `f` is bounded near `0` from the
right and `x • f' x` tends to `c` there, then `c = 0`: otherwise `f` would grow like `log x • c`. -/
theorem eq_zero_of_isBoundedUnder_of_tendsto_smul_deriv_nhdsGT_zero {c : E}
    (hf : ∀ᶠ x in 𝓝[>] 0, HasDerivAt f (f' x) x)
    (hf' : Tendsto (fun x ↦ x • f' x) (𝓝[>] 0) (𝓝 c))
    (hb : IsBoundedUnder (· ≤ ·) (𝓝[>] 0) (norm ∘ f)) : c = 0 := by
  -- Substitute `x = exp (-t)`: the derivative in `t` is `-(x • f' x)`.
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝[>] 0) :=
    Real.tendsto_exp_atBot_nhdsGT.comp tendsto_neg_atTop_atBot
  refine neg_eq_zero.1 (eq_zero_of_isBoundedUnder_of_tendsto_deriv
    (f := fun t ↦ f (Real.exp (-t))) (f' := fun t ↦ -(Real.exp (-t) • f' (Real.exp (-t))))
    ?_ (hf'.comp hexp).neg (hexp.isBoundedUnder_comp hb))
  filter_upwards [hexp.eventually hf] with t ht
  simpa [Function.comp_def] using ht.scomp t (hasDerivAt_neg t).exp

/-- **A limit at `+∞` of a solution of an autonomous equation is an equilibrium.** If `x' = F x`
near `+∞` and `x` tends to `L` at `+∞`, where `F` is continuous at `L`, then `F L = 0`. -/
theorem apply_eq_zero_of_tendsto_atTop_of_hasDerivAt {F : E → E} {x : ℝ → E} {L : E}
    (hF : ContinuousAt F L) (hx : ∀ᶠ t in atTop, HasDerivAt x (F (x t)) t)
    (hL : Tendsto x atTop (𝓝 L)) : F L = 0 :=
  eq_zero_of_tendsto_of_tendsto_deriv hx (hF.tendsto.comp hL) hL

/-- **A limit at `-∞` of a solution of an autonomous equation is an equilibrium.** If `x' = F x`
near `-∞` and `x` tends to `L` at `-∞`, where `F` is continuous at `L`, then `F L = 0`. -/
theorem apply_eq_zero_of_tendsto_atBot_of_hasDerivAt {F : E → E} {x : ℝ → E} {L : E}
    (hF : ContinuousAt F L) (hx : ∀ᶠ t in atBot, HasDerivAt x (F (x t)) t)
    (hL : Tendsto x atBot (𝓝 L)) : F L = 0 := by
  have hL' := hL.comp tendsto_neg_atTop_atBot
  refine neg_eq_zero.1 (eq_zero_of_tendsto_of_tendsto_deriv (f := fun t ↦ x (-t)) ?_
    (hF.tendsto.comp hL').neg hL')
  filter_upwards [tendsto_neg_atTop_atBot.eventually hx] with t ht
  simpa [Function.comp_def] using ht.scomp t (hasDerivAt_neg t)

/-- **A function whose slope tends to `b` outgrows every line of smaller slope.** If the derivative
of `f` tends to `b` at `+∞` and `c < b`, then `c x - f x` tends to `-∞`. -/
theorem tendsto_mul_sub_atTop_atBot_of_tendsto_deriv {f : ℝ → ℝ} {b c : ℝ}
    (hf : ∀ᶠ x in atTop, HasDerivAt f (deriv f x) x) (hb : Tendsto (deriv f) atTop (𝓝 b))
    (hcb : c < b) : Tendsto (fun x ↦ c * x - f x) atTop atBot := by
  -- `c x - f x = x (c - x⁻¹ f x)` and `x⁻¹ f x → b`.
  have h := tendsto_id.atTop_mul_neg (sub_neg.2 hcb)
    (tendsto_const_nhds.sub (by simpa using tendsto_inv_smul_atTop_of_tendsto_deriv hf hb))
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with x hx
  simp only [id_eq]
  field_simp

/-- **A function with convergent slopes lies above every line of intermediate slope, up to a
constant.** If a continuous `f` is differentiable near `-∞` and near `+∞`, and its derivative tends
to `a` at `-∞` and to `b` at `+∞`, then for every `c` with `a < c < b` the function
`x ↦ c x - f x` is bounded above, since it tends to `-∞` at both ends. Corners on a compact set, as
for `|x|`, are allowed. For a weight `w` with slopes `-δ` and `δ`, such as `δ |s|`, this says that
`exp (c s - w s)` is bounded for `|c| < δ`. -/
theorem exists_forall_mul_sub_le_of_tendsto_deriv {f : ℝ → ℝ} (hf : Continuous f)
    (hfbot : ∀ᶠ x in atBot, HasDerivAt f (deriv f x) x)
    (hftop : ∀ᶠ x in atTop, HasDerivAt f (deriv f x) x) {a b c : ℝ}
    (ha : Tendsto (deriv f) atBot (𝓝 a)) (hb : Tendsto (deriv f) atTop (𝓝 b)) (hac : a < c)
    (hcb : c < b) : ∃ M, ∀ x, c * x - f x ≤ M := by
  have htop := tendsto_mul_sub_atTop_atBot_of_tendsto_deriv hftop hb hcb
  -- At `-∞`, apply the same to `x ↦ f (-x)`, whose derivative `-f' (-x)` tends to `-a > -c`.
  have hderiv : deriv (fun x ↦ f (-x)) = fun x ↦ -deriv f (-x) :=
    funext fun x ↦ deriv_comp_neg f x
  have hneg : ∀ᶠ x in atTop, HasDerivAt (fun x ↦ f (-x)) (deriv (fun x ↦ f (-x)) x) x := by
    filter_upwards [tendsto_neg_atTop_atBot.eventually hfbot] with x hx
    rw [hderiv]
    simpa [Function.comp_def] using hx.scomp x (hasDerivAt_neg x)
  have hbot := tendsto_mul_sub_atTop_atBot_of_tendsto_deriv (c := -c) hneg
    (by rw [hderiv]; exact (ha.comp tendsto_neg_atTop_atBot).neg) (neg_lt_neg hac)
  have hbot' : Tendsto (fun x ↦ c * x - f x) atBot atBot := by
    refine (hbot.comp tendsto_neg_atBot_atTop).congr fun x ↦ ?_
    simp
  obtain ⟨x₀, hx₀⟩ := ((continuous_const.mul continuous_id).sub hf).exists_forall_ge
    (by rw [cocompact_eq_atBot_atTop]; exact hbot'.sup htop)
  exact ⟨_, hx₀⟩

end TauCeti
