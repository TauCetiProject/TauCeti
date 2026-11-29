/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Subdifferential

/-!
# One-sided directional derivatives of extended-real functions

For `f : E → EReal` on a real vector space, the *directional derivative* of `f` at `x` in the
direction `d` is

`dirDeriv f x d = ⨅ t > 0, t⁻¹ * (f (x + t • d) - f x)`.

For a convex `f`, the difference quotient is nondecreasing in `t > 0`, so the infimum is the limit
of the difference quotients as `t ↓ 0` (`TauCeti.tendsto_dirDeriv`); it is the one-sided
derivative when `f x` is finite. For a nonconvex `f` the infimum is a junk value, not the
one-sided derivative.

The directional derivative determines the subdifferential of every `f`, without convexity:
`y ∈ ∂f(x)` exactly when `B d y ≤ dirDeriv f x d` for every direction `d`
(`TauCeti.mem_subdifferential_iff_forall_le_dirDeriv`), since the difference quotient at `t = 1`
is already the subgradient inequality.

## Main declarations

* `TauCeti.dirDeriv`: the directional derivative, the infimum of the difference quotients.
* `TauCeti.dirDeriv_le` and `TauCeti.le_dirDeriv_iff`: it is a lower bound of every difference
  quotient, and the greatest one.
* `TauCeti.apply_add_smul_le_of_convex_epigraph` and
  `TauCeti.apply_add_smul_eq_bot_of_convex_epigraph`: a function with convex epigraph lies below
  its chords along a ray, and a value `⊥` propagates towards a point where it is below a real.
* `TauCeti.monotoneOn_dirDeriv_quotient`: for a convex `f`, the difference quotient is monotone
  in `t > 0`.
* `TauCeti.tendsto_dirDeriv`: for a convex `f`, the difference quotients tend to
  `dirDeriv f x d` as `t ↓ 0`.
* `TauCeti.mem_subdifferential_iff_forall_le_dirDeriv`: subgradients are the `y` with
  `B d y ≤ dirDeriv f x d` for every `d`.

## References

* H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., Springer, 2017, Prop. 17.2.
* J. M. Borwein and A. S. Lewis, *Convex Analysis and Nonlinear Optimization*, 2nd ed.,
  Springer, 2006, Prop. 3.1.6.
-/

public section

noncomputable section

open Filter Set Topology

namespace TauCeti

variable {E F : Type*} [AddCommGroup E] [Module ℝ E]

/-- The one-sided directional derivative `f'(x; d)` of `f : E → EReal`, the infimum over `t > 0`
of the difference quotients `t⁻¹ * (f (x + t • d) - f x)`. For a convex `f` it is their limit as
`t ↓ 0` (`tendsto_dirDeriv`); for other `f` it is a junk value. -/
def dirDeriv (f : E → EReal) (x d : E) : EReal :=
  ⨅ t : Ioi (0 : ℝ), (((t : ℝ)⁻¹ : ℝ) : EReal) * (f (x + (t : ℝ) • d) - f x)

variable {f : E → EReal} {x d : E}

theorem dirDeriv_def (f : E → EReal) (x d : E) :
    dirDeriv f x d = ⨅ t : Ioi (0 : ℝ), (((t : ℝ)⁻¹ : ℝ) : EReal) * (f (x + (t : ℝ) • d) - f x) :=
  (rfl)

/-- The directional derivative is at most every difference quotient. -/
theorem dirDeriv_le {t : ℝ} (ht : 0 < t) :
    dirDeriv f x d ≤ ((t⁻¹ : ℝ) : EReal) * (f (x + t • d) - f x) :=
  iInf_le (fun t : Ioi (0 : ℝ) ↦ (((t : ℝ)⁻¹ : ℝ) : EReal) * (f (x + (t : ℝ) • d) - f x))
    ⟨t, ht⟩

/-- The directional derivative is the greatest lower bound of the difference quotients. -/
theorem le_dirDeriv_iff {c : EReal} :
    c ≤ dirDeriv f x d ↔ ∀ t : ℝ, 0 < t → c ≤ ((t⁻¹ : ℝ) : EReal) * (f (x + t • d) - f x) := by
  rw [dirDeriv_def, le_iInf_iff, Subtype.forall]
  rfl

/-- The directional derivative is at most the increment `f (x + d) - f x`. -/
theorem dirDeriv_le_sub : dirDeriv f x d ≤ f (x + d) - f x := by
  simpa using dirDeriv_le (f := f) (x := x) (d := d) one_pos

/-- Along a ray from `x`, a function with convex epigraph lies below the chord: if `f x ≤ r` and
`f (x + t • d) ≤ c` with `0 ≤ s ≤ t`, then `f (x + s • d) ≤ (1 - s / t) * r + s / t * c`. -/
theorem apply_add_smul_le_of_convex_epigraph (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
    {r c s t : ℝ} (hr : f x ≤ r) (hc : f (x + t • d) ≤ c) (hs : 0 ≤ s) (hst : s ≤ t) :
    f (x + s • d) ≤ (((1 - s / t) * r + s / t * c : ℝ) : EReal) := by
  rcases (hs.trans hst).eq_or_lt with rfl | ht
  · obtain rfl : s = 0 := le_antisymm hst hs
    simpa using hr
  have h := hf (x := (x, r)) (y := (x + t • d, c)) hr hc (sub_nonneg.2 ((div_le_one ht).2 hst))
    (div_nonneg hs ht.le) (by ring)
  have hpt : (1 - s / t) • x + (s / t) • (x + t • d) = x + s • d := by
    rw [smul_add, smul_smul, div_mul_cancel₀ s ht.ne']
    module
  simpa only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul, hpt] using h

/-- Along a ray from a point where a function with convex epigraph is below some real number, a
value `⊥` at `x + t • d` propagates to every `x + s • d` with `0 < s ≤ t`. -/
theorem apply_add_smul_eq_bot_of_convex_epigraph (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
    {r s t : ℝ} (hr : f x ≤ r) (hbot : f (x + t • d) = ⊥) (hs : 0 < s) (hst : s ≤ t) :
    f (x + s • d) = ⊥ := by
  have ht : 0 < s / t := div_pos hs (hs.trans_le hst)
  refine (EReal.eq_bot_iff_forall_lt _).2 fun y ↦ ?_
  refine (apply_add_smul_le_of_convex_epigraph hf hr (hbot ▸ bot_le) hs.le hst
    (c := (y - 1 - (1 - s / t) * r) / (s / t))).trans_lt (EReal.coe_lt_coe_iff.2 ?_)
  rw [mul_div_cancel₀ _ ht.ne']
  linarith

/-- For a convex `f`, the difference quotient `t ↦ t⁻¹ * (f (x + t • d) - f x)` is monotone on
`t > 0`. -/
theorem monotoneOn_dirDeriv_quotient (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (x d : E) :
    MonotoneOn (fun t : ℝ ↦ ((t⁻¹ : ℝ) : EReal) * (f (x + t • d) - f x)) (Ioi 0) := by
  intro s (hs : 0 < s) t (ht : 0 < t) hst
  dsimp only
  rcases eq_or_ne (f x) ⊤ with hxt | hxt
  · rw [hxt, EReal.sub_top, EReal.sub_top, EReal.coe_mul_bot_of_pos (inv_pos.2 hs)]
    exact bot_le
  rcases eq_or_ne (f (x + t • d)) ⊥ with hbt | hbt
  · rw [apply_add_smul_eq_bot_of_convex_epigraph hf (EReal.le_coe_toReal hxt) hbt hs hst,
      EReal.bot_sub, EReal.coe_mul_bot_of_pos (inv_pos.2 hs)]
    exact bot_le
  rcases eq_or_ne (f x) ⊥ with hxb | hxb
  · rw [hxb, EReal.sub_bot hbt, EReal.coe_mul_top_of_pos (inv_pos.2 ht)]
    exact le_top
  set r := (f x).toReal
  have hr : f x = r := (EReal.coe_toReal hxt hxb).symm
  rcases eq_or_ne (f (x + t • d)) ⊤ with htop | htop
  · rw [htop, hr, EReal.top_sub_coe, EReal.coe_mul_top_of_pos (inv_pos.2 ht)]
    exact le_top
  set b := (f (x + t • d)).toReal
  have hb : f (x + t • d) = b := (EReal.coe_toReal htop hbt).symm
  have hconv := apply_add_smul_le_of_convex_epigraph hf hr.le hb.le hs.le hst
  rw [hr, hb, ← EReal.coe_sub, ← EReal.coe_mul]
  refine (mul_le_mul_of_nonneg_left (EReal.sub_le_sub hconv le_rfl)
    (EReal.coe_nonneg.2 (inv_nonneg.2 hs.le))).trans_eq ?_
  rw [← EReal.coe_sub, ← EReal.coe_mul, EReal.coe_eq_coe_iff]
  field_simp
  ring

/-- **The directional derivative as a one-sided limit**: for a convex `f`, the difference
quotients `t⁻¹ * (f (x + t • d) - f x)` converge to `dirDeriv f x d` as `t ↓ 0`. (Where `f x`
is infinite both sides are junk values.) -/
theorem tendsto_dirDeriv (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (x d : E) :
    Tendsto (fun t : ℝ ↦ ((t⁻¹ : ℝ) : EReal) * (f (x + t • d) - f x)) (𝓝[>] 0)
      (𝓝 (dirDeriv f x d)) := by
  have h := (monotoneOn_dirDeriv_quotient hf x d).tendsto_nhdsGT (OrderBot.bddBelow _)
  rwa [sInf_image', ← dirDeriv_def] at h

variable [AddCommMonoid F] [Module ℝ F]

/-- **Subgradients and directional derivatives**: for any pairing `B` and any `f`, `y` is a
subgradient of `f` at `x` exactly when `B d y ≤ dirDeriv f x d` for every direction `d`. No
convexity is needed. (Where `f x` is infinite both sides fail: the subdifferential is empty, and
`dirDeriv f x 0 = ⊥`.) -/
theorem mem_subdifferential_iff_forall_le_dirDeriv (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) {y : F} :
    y ∈ subdifferential B f x ↔ ∀ d, (B d y : EReal) ≤ dirDeriv f x d := by
  rw [mem_subdifferential_iff]
  constructor
  · rintro ⟨hxb, hx, h⟩ d
    have hr : f x = (f x).toReal := (EReal.coe_toReal hx hxb).symm
    refine le_dirDeriv_iff.2 fun t ht ↦ ?_
    have hsub := h (x + t • d)
    rw [add_sub_cancel_left, map_smul, LinearMap.smul_apply, smul_eq_mul, hr] at hsub
    rw [← EReal.coe_mul_le_iff_le_coe_inv_mul ht, hr, ← EReal.coe_mul,
      EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _)), add_comm]
    exact hsub
  · intro h
    have h0 := (h 0).trans dirDeriv_le_sub
    rw [map_zero, LinearMap.zero_apply, add_zero] at h0
    have hxb : f x ≠ ⊥ := fun he ↦ by simp [he] at h0
    have hx : f x ≠ ⊤ := fun he ↦ by simp [he] at h0
    refine ⟨hxb, hx, fun x' ↦ ?_⟩
    have h1 := (h (x' - x)).trans dirDeriv_le_sub
    rwa [add_sub_cancel, EReal.le_sub_iff_add_le (.inl hxb) (.inl hx), add_comm] at h1

end TauCeti
