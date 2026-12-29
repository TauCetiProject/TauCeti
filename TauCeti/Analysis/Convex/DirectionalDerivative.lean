/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import TauCeti.Analysis.Convex.Subdifferential.Basic

import TauCeti.Analysis.Convex.EpigraphOperations
import TauCeti.Topology.Algebra.Module.AddSMul

/-!
# One-sided directional derivatives of extended-real functions

For `f : E → EReal` on a real vector space, the *directional derivative* of `f` at `x` in the
direction `d` is

`dirDeriv f x d = ⨅ t > 0, t⁻¹ * (f (x + t • d) - f x)`.

For a convex `f`, the difference quotient is nondecreasing in `t > 0`, so the infimum is the limit
of the difference quotients as `t ↓ 0` (`Convex.tendsto_dirDeriv`); it is the one-sided
derivative when `f x` is finite. For a nonconvex `f` the infimum is a junk value, not the
one-sided derivative.

The directional derivative determines the subdifferential of every `f`, without convexity:
`y ∈ ∂f(x)` exactly when `B d y ≤ dirDeriv f x d` for every direction `d`
(`TauCeti.mem_subdifferential_iff_forall_le_dirDeriv`), since the difference quotient at `t = 1`
is already the subgradient inequality.

For a convex `f` the function `dirDeriv f x` is sublinear: it is positively homogeneous and its real
epigraph is convex. It is subadditive wherever the sum on the right does not add `⊥` and `⊤`, and
at an interior point of the effective domain where `f` is not `⊥` it is finite in every direction.

## Main declarations

* `TauCeti.dirDeriv`: the directional derivative, the infimum of the difference quotients.
* `TauCeti.dirDeriv_le` and `TauCeti.le_dirDeriv_iff`: it is a lower bound of every difference
  quotient, and the greatest one.
* `TauCeti.dirDeriv_zero_eq_sub`, `TauCeti.dirDeriv_smul_of_pos`,
  `TauCeti.dirDeriv_eq_bot_of_eq_top`, `TauCeti.dirDeriv_add_const`,
  `TauCeti.dirDeriv_const_mul_of_nonneg`: the zero direction, positive homogeneity in the
  direction, the value `⊥` where `f x = ⊤`, invariance under adding a real constant, and scaling
  of `f` by a nonnegative real.
* `TauCeti.dirDeriv_le_dirDeriv_of_le`: monotonicity among functions with the same value at `x`.
* `Convex.monotoneOn_ray_slope`: for a convex `f`, the difference quotient is monotone in
  `t > 0`.
* `Convex.tendsto_dirDeriv`: for a convex `f`, the difference quotients tend to
  `dirDeriv f x d` as `t ↓ 0`.
* `ConvexOn.tendsto_slope_dirDeriv`: the same limit for a convex real function, with the
  difference quotients `(f (x + t • d) - f x) / t` taken in `ℝ`.
* `ConvexOn.dirDeriv_eq_of_hasLineDerivAt`: for a convex real function with a two-sided line
  derivative, `dirDeriv` is that derivative.
* `Convex.convex_epigraph_dirDeriv` and `Convex.dirDeriv_add_le`: for a convex `f`, the
  directional derivative is convex in the direction, hence subadditive as long as `⊥` and `⊤` are
  not added.
* `Convex.neg_dirDeriv_neg_le`: for a convex `f` finite at `x`, the left derivative
  `-dirDeriv f x (-d)` is at most the right derivative `dirDeriv f x d`.
* `TauCeti.dirDeriv_ne_top_iff_exists`: where `f x` is finite, `dirDeriv f x d ≠ ⊤` exactly when
  `f (x + t • d) ≠ ⊤` for some `t > 0`.
* `TauCeti.dirDeriv_ne_top_of_mem_interior`, `Convex.dirDeriv_ne_bot_of_mem_interior` and
  `Convex.dirDeriv_add_le_of_mem_interior`: at an interior point of the effective domain of a
  convex `f` with `f x ≠ ⊥`, the directional derivative is finite in every direction, and it is
  subadditive with no exception.
* `TauCeti.mem_subdifferential_iff_forall_le_dirDeriv`: subgradients are the `y` with
  `B d y ≤ dirDeriv f x d` for every `d`.

## References

* H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., Springer, 2017, Prop. 17.2.
* J. M. Borwein and A. S. Lewis, *Convex Analysis and Nonlinear Optimization*, 2nd ed.,
  Springer, 2006, Props. 3.1.2 and 3.1.6.
-/

public section

noncomputable section

open Filter Set Topology

namespace TauCeti

variable {E F : Type*} {f : E → EReal} {x d : E}

section Add

variable [Add E] [SMul ℝ E]

variable (f x d) in
/-- The one-sided directional derivative `f'(x; d)` of `f : E → EReal`, the infimum over `t > 0`
of the difference quotients `t⁻¹ * (f (x + t • d) - f x)`. For a convex `f` it is their limit as
`t ↓ 0` (`Convex.tendsto_dirDeriv`); for other `f` it is a junk value. -/
def dirDeriv : EReal :=
  ⨅ t : Ioi (0 : ℝ), (((t : ℝ)⁻¹ : ℝ) : EReal) * (f (x + (t : ℝ) • d) - f x)

variable (f x d) in
theorem dirDeriv_def :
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
  simp only [dirDeriv_def, le_iInf_iff, Subtype.forall, Set.mem_Ioi]

/-- Directional derivatives are monotone among functions with the same value at `x`: if `g ≤ f` and
`f x ≤ g x`, then `dirDeriv g x d ≤ dirDeriv f x d`. -/
theorem dirDeriv_le_dirDeriv_of_le {g : E → EReal} (hle : g ≤ f) (hx : f x ≤ g x) :
    dirDeriv g x d ≤ dirDeriv f x d :=
  le_dirDeriv_iff.2 fun _ ht ↦ (dirDeriv_le ht).trans
    (mul_le_mul_of_nonneg_left (EReal.sub_le_sub (hle _) hx)
      (EReal.coe_nonneg.2 (inv_nonneg.2 ht.le)))

/-- At a point where `f x = ⊤` every difference quotient is `⊥`, and so is the directional
derivative. -/
theorem dirDeriv_eq_bot_of_eq_top (hx : f x = ⊤) : dirDeriv f x d = ⊥ :=
  le_bot_iff.1 ((dirDeriv_le one_pos).trans (by simp [hx]))

@[simp]
theorem dirDeriv_top : dirDeriv (fun _ ↦ (⊤ : EReal)) x d = ⊥ :=
  dirDeriv_eq_bot_of_eq_top rfl

@[simp]
theorem dirDeriv_bot : dirDeriv (fun _ ↦ (⊥ : EReal)) x d = ⊥ :=
  le_bot_iff.1 ((dirDeriv_le one_pos).trans (by simp))

/-- A real constant has directional derivative `0`. -/
@[simp]
theorem dirDeriv_const (c : ℝ) : dirDeriv (fun _ ↦ (c : EReal)) x d = 0 := by
  have hq (t : ℝ) : ((t⁻¹ : ℝ) : EReal) * ((c : EReal) - c) = 0 := by
    rw [← EReal.coe_sub, sub_self, EReal.coe_zero, mul_zero]
  exact le_antisymm ((dirDeriv_le one_pos).trans_eq (hq 1))
    (le_dirDeriv_iff.2 fun t _ ↦ (hq t).ge)

/-- Adding a real constant to `f` does not change its directional derivatives. -/
@[simp]
theorem dirDeriv_add_const (c : ℝ) : dirDeriv (fun y ↦ f y + c) x d = dirDeriv f x d := by
  simp only [dirDeriv_def, EReal.add_sub_add_comm (.inr (EReal.coe_ne_top c))
    (.inr (EReal.coe_ne_bot c)), ← EReal.coe_sub, sub_self, EReal.coe_zero, add_zero]

/-- Adding a real constant to `f` does not change its directional derivatives. -/
@[simp]
theorem dirDeriv_const_add (c : ℝ) : dirDeriv (fun y ↦ c + f y) x d = dirDeriv f x d := by
  simp only [add_comm (c : EReal), dirDeriv_add_const]

/-- Scaling `f` by a nonnegative real `c` scales its directional derivatives by `c`. -/
theorem dirDeriv_const_mul_of_nonneg {c : ℝ} (hc : 0 ≤ c) :
    dirDeriv (fun y ↦ (c : EReal) * f y) x d = c * dirDeriv f x d := by
  rcases hc.eq_or_lt with rfl | hc
  · simp only [EReal.coe_zero, zero_mul]
    exact_mod_cast dirDeriv_const (E := E) (x := x) (d := d) 0
  have hq (t : ℝ) : ((t⁻¹ : ℝ) : EReal) * ((c : EReal) * f (x + t • d) - c * f x) =
      c * (((t⁻¹ : ℝ) : EReal) * (f (x + t • d) - f x)) := by
    rw [← EReal.mul_sub_of_nonneg_of_ne_top (EReal.coe_nonneg.2 hc.le) (EReal.coe_ne_top c),
      mul_left_comm]
  refine le_antisymm ?_ (le_dirDeriv_iff.2 fun t ht ↦ (hq t).symm ▸
    mul_le_mul_of_nonneg_left (dirDeriv_le ht) (EReal.coe_nonneg.2 hc.le))
  rw [EReal.le_coe_mul_iff_coe_inv_mul_le hc]
  refine le_dirDeriv_iff.2 fun t ht ↦ (mul_le_mul_of_nonneg_left
    (dirDeriv_le (f := fun y ↦ (c : EReal) * f y) ht)
    (EReal.coe_nonneg.2 (inv_nonneg.2 hc.le))).trans_eq ?_
  rw [hq, EReal.coe_inv_mul_cancel_left hc.ne']

end Add

section Zero

variable [AddZeroClass E] [SMulZeroClass ℝ E]

/-- In the zero direction the directional derivative is `f x - f x`: `0` where `f x` is finite
and `⊥` where it is infinite. -/
theorem dirDeriv_zero_eq_sub : dirDeriv f x 0 = f x - f x := by
  rcases eq_or_ne (f x) ⊤ with h | h
  · rw [dirDeriv_eq_bot_of_eq_top h, h, EReal.sub_top]
  rcases eq_or_ne (f x) ⊥ with h' | h'
  · rw [h', EReal.bot_sub]
    exact le_bot_iff.1 ((dirDeriv_le one_pos).trans (by simp [h']))
  rw [EReal.sub_self h h']
  exact le_antisymm ((dirDeriv_le one_pos).trans (by simp [EReal.sub_self h h']))
    (le_dirDeriv_iff.2 fun t _ ↦ by simp [EReal.sub_self h h'])

/-- Where `f x` is finite, the directional derivative in the zero direction is `0`. -/
@[simp]
theorem dirDeriv_zero (hb : f x ≠ ⊥) (ht : f x ≠ ⊤) : dirDeriv f x 0 = 0 := by
  rw [dirDeriv_zero_eq_sub, EReal.sub_self ht hb]

end Zero

section MulAction

variable [Add E] [MulAction ℝ E]

/-- The directional derivative is at most the increment `f (x + d) - f x`. -/
theorem dirDeriv_le_sub : dirDeriv f x d ≤ f (x + d) - f x := by
  simpa using dirDeriv_le (f := f) (x := x) (d := d) one_pos

/-- The directional derivative is positively homogeneous in the direction. -/
theorem dirDeriv_smul_of_pos {c : ℝ} (hc : 0 < c) :
    dirDeriv f x (c • d) = c * dirDeriv f x d := by
  refine le_antisymm ?_ (le_dirDeriv_iff.2 fun t ht ↦ ?_)
  · rw [EReal.le_coe_mul_iff_coe_inv_mul_le hc]
    refine le_dirDeriv_iff.2 fun t ht ↦ ?_
    have h := dirDeriv_le (f := f) (x := x) (d := c • d) (div_pos ht hc)
    rw [smul_smul, div_mul_cancel₀ t hc.ne'] at h
    refine (mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.2 (inv_nonneg.2 hc.le))).trans_eq ?_
    rw [← mul_assoc, ← EReal.coe_mul, inv_div, div_eq_mul_inv, inv_mul_cancel_left₀ hc.ne']
  · have h := dirDeriv_le (f := f) (x := x) (d := d) (mul_pos ht hc)
    rw [← smul_smul] at h
    refine (mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.2 hc.le)).trans_eq ?_
    rw [← mul_assoc, ← EReal.coe_mul, mul_inv_rev, mul_inv_cancel_left₀ hc.ne']

end MulAction

section Module

variable [AddCommMonoid E] [Module ℝ E]

/-- For a convex `f`, the difference quotient `t ↦ t⁻¹ * (f (x + t • d) - f x)` is monotone on
`t > 0`. -/
theorem _root_.Convex.monotoneOn_ray_slope (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (x d : E) :
    MonotoneOn (fun t : ℝ ↦ ((t⁻¹ : ℝ) : EReal) * (f (x + t • d) - f x)) (Ioi 0) := by
  intro s hs t ht hst
  rw [Set.mem_Ioi] at hs ht
  dsimp only
  rcases eq_or_ne (f x) ⊤ with hxt | hxt
  · rw [hxt, EReal.sub_top, EReal.sub_top, EReal.coe_mul_bot_of_pos (inv_pos.2 hs)]
    exact bot_le
  rcases eq_or_ne (f (x + t • d)) ⊥ with hbt | hbt
  · rw [hf.apply_add_smul_eq_bot_of_convex_epigraph (EReal.le_coe_toReal hxt) hbt hs hst,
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
  have hconv := hf.apply_add_smul_le_of_convex_epigraph hr.le hb.le hs.le hst
  rw [hr, hb, ← EReal.coe_sub, ← EReal.coe_mul]
  refine (mul_le_mul_of_nonneg_left (EReal.sub_le_sub hconv le_rfl)
    (EReal.coe_nonneg.2 (inv_nonneg.2 hs.le))).trans_eq ?_
  rw [← EReal.coe_sub, ← EReal.coe_mul, EReal.coe_eq_coe_iff]
  field_simp
  ring

/-- **The directional derivative as a one-sided limit**: for a convex `f`, the difference
quotients `t⁻¹ * (f (x + t • d) - f x)` converge to `dirDeriv f x d` as `t ↓ 0`. (Where `f x`
is infinite both sides are junk values.) -/
theorem _root_.Convex.tendsto_dirDeriv (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (x d : E) :
    Tendsto (fun t : ℝ ↦ ((t⁻¹ : ℝ) : EReal) * (f (x + t • d) - f x)) (𝓝[>] 0)
      (𝓝 (dirDeriv f x d)) := by
  have h := (hf.monotoneOn_ray_slope x d).tendsto_nhdsGT (OrderBot.bddBelow _)
  rwa [sInf_image', ← dirDeriv_def] at h

/-- For a real convex function, the difference quotients `(f (x + t • d) - f x) / t` converge, as
`t ↓ 0`, to the directional derivative of `f` viewed as an extended-real function. -/
theorem _root_.ConvexOn.tendsto_slope_dirDeriv {f : E → ℝ} (hf : ConvexOn ℝ univ f) (x d : E) :
    Tendsto (fun t : ℝ ↦ (((f (x + t • d) - f x) / t : ℝ) : EReal)) (𝓝[>] 0)
      (𝓝 (dirDeriv (fun y ↦ (f y : EReal)) x d)) := by
  have hq (t : ℝ) : ((t⁻¹ : ℝ) : EReal) * ((f (x + t • d) : EReal) - f x) =
      (((f (x + t • d) - f x) / t : ℝ) : EReal) := by
    rw [← EReal.coe_sub, ← EReal.coe_mul, div_eq_inv_mul]
  simpa only [hq] using
    Convex.tendsto_dirDeriv (f := fun y ↦ (f y : EReal)) hf.convex_epigraph_coe x d

/-- **The directional derivative of a convex function is convex in the direction.** Together with
positive homogeneity (`TauCeti.dirDeriv_smul_of_pos`) this says that `dirDeriv f x` is sublinear.
Nothing is assumed about the value `f x`. -/
theorem _root_.Convex.convex_epigraph_dirDeriv (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (x : E) :
    Convex ℝ {p : E × ℝ | dirDeriv f x p.1 ≤ p.2} := by
  let : AddCommGroup E := Module.addCommMonoidToAddCommGroup ℝ
  refine convex_epigraph_of_tendsto (l := 𝓝[>] (0 : ℝ)) ?_ (hf.tendsto_dirDeriv x)
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hcomp : Convex ℝ {p : E × ℝ | f (x + t • p.1) ≤ p.2} := by
    simpa [add_comm] using
      convex_epigraph_comp_affineMap hf (t • AffineMap.id ℝ E + AffineMap.const ℝ E x)
  exact (convex_epigraph_coe_mul_iff (inv_pos.2 ht) fun d ↦ f (x + t • d) - f x).2
    (hcomp.convex_epigraph_add_const (f := fun d ↦ f (x + t • d)) (-f x))

/-- The directional derivative of a convex function is subadditive in the direction, unless the
two values on the right are `⊥` and `⊤`. In that case their sum is `⊥` in `EReal` and the
inequality can fail. -/
theorem _root_.Convex.dirDeriv_add_le (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) {d e : E}
    (h₁ : dirDeriv f x d ≠ ⊥ ∨ dirDeriv f x e ≠ ⊤) (h₂ : dirDeriv f x d ≠ ⊤ ∨ dirDeriv f x e ≠ ⊥) :
    dirDeriv f x (d + e) ≤ dirDeriv f x d + dirDeriv f x e :=
  Convex.apply_add_le_of_convex_epigraph_of_forall_smul_eq (g := fun v ↦ dirDeriv f x v)
    (hf.convex_epigraph_dirDeriv x) (fun _ hc _ ↦ dirDeriv_smul_of_pos hc) h₁ h₂

end Module

/-- Where a real convex function has a two-sided derivative `f'` along the line through `x` with
direction `d`, its one-sided directional derivative is `f'`. -/
theorem _root_.ConvexOn.dirDeriv_eq_of_hasLineDerivAt [AddCommGroup E] [Module ℝ E] {f : E → ℝ}
    {f' : ℝ} (hf : ConvexOn ℝ univ f) (hd : HasLineDerivAt ℝ f f' x d) :
    dirDeriv (fun y ↦ (f y : EReal)) x d = f' := by
  have h := hd.tendsto_slope_zero_right
  simp only [smul_eq_mul, ← div_eq_inv_mul] at h
  exact tendsto_nhds_unique (hf.tendsto_slope_dirDeriv x d)
    ((continuous_coe_real_ereal.tendsto f').comp h)

/-- Where `f x` is finite, the directional derivative in the direction `d` is not `⊤` exactly when
the ray from `x` in the direction `d` meets the effective domain of `f` at some `t > 0`. -/
theorem dirDeriv_ne_top_iff_exists [Add E] [SMul ℝ E] (hxb : f x ≠ ⊥) (hx : f x ≠ ⊤) :
    dirDeriv f x d ≠ ⊤ ↔ ∃ t : ℝ, 0 < t ∧ f (x + t • d) ≠ ⊤ := by
  have hr : f x = (f x).toReal := (EReal.coe_toReal hx hxb).symm
  constructor
  · contrapose!
    intro h
    refine top_le_iff.1 (le_dirDeriv_iff.2 fun t ht ↦ ?_)
    rw [h t ht, hr, EReal.top_sub_coe, EReal.coe_mul_top_of_pos (inv_pos.2 ht)]
  · rintro ⟨t, ht, hd⟩ htop
    have h := dirDeriv_le (f := f) (x := x) (d := d) ht
    rw [htop, ← EReal.coe_mul_le_iff_le_coe_inv_mul ht, EReal.coe_mul_top_of_pos ht,
      top_le_iff] at h
    exact EReal.add_ne_top hd (by simpa using hxb) h

/-- At an interior point `x` of the effective domain of `f` with `f x ≠ ⊥`, no directional
derivative is `⊤`. No convexity is needed. -/
theorem dirDeriv_ne_top_of_mem_interior [AddZeroClass E] [SMulWithZero ℝ E] [TopologicalSpace E]
    [SeparatelyContinuousAdd E] [ContinuousSMul ℝ E] (hxb : f x ≠ ⊥)
    (hx : x ∈ interior {y | f y ≠ ⊤}) (d : E) : dirDeriv f x d ≠ ⊤ :=
  (dirDeriv_ne_top_iff_exists hxb (interior_subset hx)).2
    (exists_pos_add_smul_mem_of_mem_interior hx d)

/-- For a convex `f` that is finite at `x`, the one-sided derivative from the left along `d`,
which is `-dirDeriv f x (-d)`, is at most the one from the right. -/
theorem _root_.Convex.neg_dirDeriv_neg_le [AddCommGroup E] [Module ℝ E]
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hxb : f x ≠ ⊥) (hx : f x ≠ ⊤) (d : E) :
    -dirDeriv f x (-d) ≤ dirDeriv f x d := by
  rcases eq_or_ne (dirDeriv f x (-d)) ⊤ with hn | hn
  · simp [hn]
  rcases eq_or_ne (dirDeriv f x d) ⊤ with hd | hd
  · simp [hd]
  have h := hf.dirDeriv_add_le (.inr hn) (.inl hd)
  rw [add_neg_cancel, dirDeriv_zero hxb hx] at h
  rwa [← zero_sub, EReal.sub_le_iff_le_add (.inr hd) (.inl hn)]

section Topology

variable [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E] [SeparatelyContinuousAdd E]
  [ContinuousSMul ℝ E]

/-- At an interior point `x` of the effective domain of a convex `f` with `f x ≠ ⊥`, no directional
derivative is `⊥`. With `TauCeti.dirDeriv_ne_top_of_mem_interior`, every directional derivative
there is finite. -/
theorem _root_.Convex.dirDeriv_ne_bot_of_mem_interior (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
    (hxb : f x ≠ ⊥) (hx : x ∈ interior {y | f y ≠ ⊤}) (d : E) : dirDeriv f x d ≠ ⊥ := by
  let : AddCommGroup E := Module.addCommMonoidToAddCommGroup ℝ
  refine ne_bot_of_le_ne_bot ?_ (hf.neg_dirDeriv_neg_le hxb (interior_subset hx) d)
  simpa using dirDeriv_ne_top_of_mem_interior hxb hx (-d)

/-- If a convex `f` takes the value `⊥` at an interior point `x` of its effective domain, every
directional derivative at `x` is `⊥`. -/
theorem _root_.Convex.dirDeriv_eq_bot_of_eq_bot_of_mem_interior
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hxb : f x = ⊥)
    (hx : x ∈ interior {y | f y ≠ ⊤}) (d : E) : dirDeriv f x d = ⊥ := by
  let : AddCommGroup E := Module.addCommMonoidToAddCommGroup ℝ
  obtain ⟨t, ht, htop⟩ := exists_pos_add_smul_mem_of_mem_interior (R := ℝ) hx d
  -- `f` is `⊥` at the midpoint of `x` and `x + t • d`.
  have hmid := hf.apply_smul_add_smul_eq_bot_of_convex_epigraph hxb htop
    (a := 2⁻¹) (b := 2⁻¹) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2⁻¹ : ℝ) • x + (2⁻¹ : ℝ) • (x + t • d) = x + (t / 2) • d by module] at hmid
  refine le_bot_iff.1 ((dirDeriv_le (half_pos ht)).trans_eq ?_)
  rw [hmid, EReal.bot_sub, EReal.coe_mul_bot_of_pos (inv_pos.2 (half_pos ht))]

/-- At an interior point of its effective domain, the directional derivative of a convex `f` is
subadditive in the direction, with no exception. -/
theorem _root_.Convex.dirDeriv_add_le_of_mem_interior (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
    (hx : x ∈ interior {y | f y ≠ ⊤}) (d e : E) :
    dirDeriv f x (d + e) ≤ dirDeriv f x d + dirDeriv f x e := by
  rcases eq_or_ne (f x) ⊥ with hxb | hxb
  · simp [hf.dirDeriv_eq_bot_of_eq_bot_of_mem_interior hxb hx]
  · exact hf.dirDeriv_add_le (.inl (hf.dirDeriv_ne_bot_of_mem_interior hxb hx d))
      (.inl (dirDeriv_ne_top_of_mem_interior hxb hx d))

end Topology

variable [AddCommGroup E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]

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
