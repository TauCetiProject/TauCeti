/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.ClosedProperConvex
public import TauCeti.Analysis.Convex.Recession.Basic
public import TauCeti.Analysis.Convex.Recession.Constant
public import TauCeti.Analysis.Convex.SupportFunction
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Normed.Affine.AsymptoticCone
import TauCeti.Analysis.Convex.DirectionalDerivative
import TauCeti.Analysis.Convex.EffectiveDomain.Basic
import TauCeti.Analysis.Convex.SupportFunction.Epigraph
import TauCeti.Data.EReal.Operations

/-!
# Recession functions of extended-real functions

The *recession function* of `f : E → EReal` is

`recessionFunction f d = ⨆ x ∈ {x | f x ≠ ⊤}, (f (x + d) - f x)`,

the least upper bound of the increments of `f` under the translation by `d`. It is `⊥` when `f` is
identically `⊤`. For a convex function it describes the growth at infinity: its real epigraph is the
recession cone of the real epigraph of `f`
(`Convex.setOf_recessionFunction_le_eq_recessionCone`), so it is convex
and positively homogeneous, and when `f` is moreover lower semicontinuous the slopes
`t⁻¹ * (f (x + t • d) - f x)` increase to `recessionFunction f d` as `t → ∞`, whatever the point
`x` of the domain (`Convex.tendsto_recessionFunction`).

Two further descriptions make it useful. For a closed proper convex function it is the support
function of the domain of the Legendre–Fenchel conjugate
(`TauCeti.recessionFunction_eq_supportFunction_flip`), and its sign decides whether the sublevel
sets are bounded: in finite dimension they all are exactly when `0 < recessionFunction f d` for
every `d ≠ 0` (`Convex.forall_isBounded_setOf_le_iff_recessionFunction_pos`).

## Main declarations

* `TauCeti.recessionFunction`: the recession function.
* `TauCeti.recessionFunction_le_coe_iff`: `recessionFunction f d ≤ r` exactly when
  `f (x + d) ≤ f x + r` for every `x`.
* `Convex.setOf_recessionFunction_le_eq_recessionCone`: the real epigraph of the recession function
  of a convex function is the recession cone of its real epigraph.
* `TauCeti.ClosedProperConvex.recessionFunction`: the recession function of a closed proper convex
  function is closed proper convex.
* `TauCeti.recessionFunction_add_le`, `Convex.recessionFunction_smul`: sublinearity.
* `Convex.iSup_slope_eq_recessionFunction`, `Convex.tendsto_recessionFunction`: the recession
  function as the supremum, and as the limit at infinity, of the slopes from one point.
* `LinearMap.recessionFunction_fenchelConjugate`: the recession function of the conjugate of any
  function `f`, unless that conjugate is identically `⊤`, is the support function of the domain of
  `f`.
* `TauCeti.recessionFunction_eq_supportFunction_flip`: the recession function is the support
  function of the domain of the conjugate;
  `TauCeti.recessionFunction_eq_supportFunction_innerₗ` is the Hilbert space case.
* `Convex.mem_recessionCone_setOf_le_iff`: the recession cone of a nonempty sublevel set.
* `Convex.isBounded_setOf_le_iff_recessionFunction_pos`,
  `Convex.forall_isBounded_setOf_le_iff_recessionFunction_pos`: bounded sublevel sets.
* `ConvexOn.recessionConstant_line_eq_recessionFunction`: along a line, the recession function of a
  real convex function is the one-variable `TauCeti.recessionConstant`.
* `TauCeti.recessionFunction_norm`, `TauCeti.recessionFunction_sq_norm`,
  `Convex.recessionFunction_constraintIndicator`: the recession functions of a norm, of its square
  and of the indicator of a convex set.

## References

* H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., CMS Books in Mathematics, Springer, 2017, Propositions 9.29, 9.30 and 13.49.
* R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Grundlehren 317, Springer, 1998,
  Theorems 3.26 and 11.5 and Corollary 3.27.
* J.-B. Hiriart-Urruty and C. Lemaréchal, *Convex Analysis and Minimization Algorithms II*,
  Grundlehren 306, Springer, 1993, Chapter X, Proposition 1.2.2.
-/

public section

noncomputable section

open Filter Set Topology

namespace TauCeti

variable {E F : Type*} {f : E → EReal} {d : E}

section Add

variable [Add E]

/-- The recession function `d ↦ ⨆ x ∈ dom f, (f (x + d) - f x)` of `f : E → EReal`, the least
upper bound of the increments of `f` under the translation by `d`. For a convex lower semicontinuous
`f` that is not identically `⊤` it is the slope of `f` at infinity in the direction `d`
(`Convex.tendsto_recessionFunction`). -/
def recessionFunction (f : E → EReal) (d : E) : EReal :=
  ⨆ x ∈ {x | f x ≠ ⊤}, (f (x + d) - f x)

/-- The defining formula of the recession function. -/
theorem recessionFunction_def (f : E → EReal) (d : E) :
    recessionFunction f d = ⨆ x ∈ {x | f x ≠ ⊤}, (f (x + d) - f x) := (rfl)

/-- Every increment from a point of the domain is at most the recession function. -/
theorem sub_le_recessionFunction {x : E} (hx : f x ≠ ⊤) (d : E) :
    f (x + d) - f x ≤ recessionFunction f d :=
  le_iSup₂_of_le x hx le_rfl

/-- The recession function is the least upper bound of the increments from points of the domain. -/
theorem recessionFunction_le_iff {a : EReal} :
    recessionFunction f d ≤ a ↔ ∀ x, f x ≠ ⊤ → f (x + d) - f x ≤ a :=
  iSup₂_le_iff

/-- A real number bounds the recession function in the direction `d` exactly when the translation
by `d` increases `f` by at most that number everywhere. -/
theorem recessionFunction_le_coe_iff {r : ℝ} :
    recessionFunction f d ≤ r ↔ ∀ x, f (x + d) ≤ f x + r := by
  refine recessionFunction_le_iff.trans (forall_congr' fun x ↦ ?_)
  rcases eq_or_ne (f x) ⊤ with hx | hx
  · simp [hx]
  · rw [EReal.sub_le_iff_le_add (.inr (EReal.coe_ne_top r)) (.inl hx), add_comm (r : EReal)]
    simp [hx]

/-- The recession function takes the value `⊥` exactly where the translation sends the domain into
the set where `f` is `⊥`. -/
theorem recessionFunction_eq_bot_iff :
    recessionFunction f d = ⊥ ↔ ∀ x, f x ≠ ⊤ → f (x + d) = ⊥ := by
  rw [← le_bot_iff, recessionFunction_le_iff]
  refine forall₂_congr fun x hx ↦ ?_
  rw [le_bot_iff, sub_eq_add_neg, EReal.add_eq_bot_iff, EReal.neg_eq_bot_iff, or_iff_left hx]

/-- The recession function of a function that is never `⊥` and not identically `⊤` is never `⊥`. -/
theorem recessionFunction_ne_bot (hbot : ∀ x, f x ≠ ⊥) (hdom : ∃ x, f x ≠ ⊤) (d : E) :
    recessionFunction f d ≠ ⊥ := fun h ↦
  let ⟨x, hx⟩ := hdom
  hbot _ (recessionFunction_eq_bot_iff.1 h x hx)

/-- The recession function of the constant `⊤` is `⊥`. -/
@[simp]
theorem recessionFunction_top (d : E) : recessionFunction (fun _ ↦ ⊤) d = ⊥ :=
  recessionFunction_eq_bot_iff.2 fun _ h ↦ (h rfl).elim

/-- The recession function of the constant `⊥` is `⊥`. -/
@[simp]
theorem recessionFunction_bot (d : E) : recessionFunction (fun _ ↦ ⊥) d = ⊥ :=
  recessionFunction_eq_bot_iff.2 fun _ _ ↦ rfl

/-- The recession function of a real constant is `0`. -/
@[simp]
theorem recessionFunction_const [Nonempty E] (c : ℝ) (d : E) :
    recessionFunction (fun _ ↦ (c : EReal)) d = 0 := by
  simp [recessionFunction_def]

/-- Adding a real constant to `f` does not change its recession function. -/
@[simp]
theorem recessionFunction_add_const (f : E → EReal) (c : ℝ) (d : E) :
    recessionFunction (fun x ↦ f x + c) d = recessionFunction f d := by
  have hc : ((c : EReal) - c) = 0 := by rw [← EReal.coe_sub, sub_self, EReal.coe_zero]
  have hdom (x : E) : f x + c ≠ ⊤ ↔ f x ≠ ⊤ := by
    simp [EReal.add_eq_top_iff_eq_top_left (EReal.coe_ne_bot c) (EReal.coe_ne_top c)]
  simp only [recessionFunction_def, mem_ofPred_eq, hdom, EReal.add_sub_add_comm
    (.inr (EReal.coe_ne_top c)) (.inr (EReal.coe_ne_bot c)), hc, add_zero]

end Add

section AddMonoid

/-- In the zero direction the recession function of a function that is finite somewhere is `0`. -/
theorem recessionFunction_zero [AddZeroClass E] {x : E} (hb : f x ≠ ⊥) (ht : f x ≠ ⊤) :
    recessionFunction f 0 = 0 := by
  refine le_antisymm (recessionFunction_le_coe_iff (r := 0).2 fun y ↦ by simp) ?_
  simpa [EReal.sub_self ht hb] using sub_le_recessionFunction ht 0

/-- Real upper bounds of the recession function in two directions add up to an upper bound in the
sum of the directions. No assumption on `f` is needed. -/
theorem recessionFunction_add_le_coe [AddSemigroup E] {e : E} {r s : ℝ}
    (hd : recessionFunction f d ≤ r) (he : recessionFunction f e ≤ s) :
    recessionFunction f (d + e) ≤ ((r + s : ℝ) : EReal) := by
  refine recessionFunction_le_coe_iff.2 fun x ↦ ?_
  calc f (x + (d + e)) = f (x + d + e) := by rw [add_assoc]
    _ ≤ f (x + d) + s := recessionFunction_le_coe_iff.1 he _
    _ ≤ f x + r + s := add_le_add_left (recessionFunction_le_coe_iff.1 hd x) _
    _ = f x + ((r + s : ℝ) : EReal) := by rw [add_assoc, ← EReal.coe_add]

/-- The recession function of a function that is never `⊥` is subadditive. -/
theorem recessionFunction_add_le [AddSemigroup E] (hbot : ∀ x, f x ≠ ⊥) (d e : E) :
    recessionFunction f (d + e) ≤ recessionFunction f d + recessionFunction f e := by
  by_cases hdom : ∃ x, f x ≠ ⊤
  · refine EReal.le_add_of_forall_gt (.inl (recessionFunction_ne_bot hbot hdom d))
      (.inr (recessionFunction_ne_bot hbot hdom e)) fun a ha b hb ↦ ?_
    obtain ⟨r, hr, hra⟩ := EReal.lt_iff_exists_real_btwn.1 ha
    obtain ⟨s, hs, hsb⟩ := EReal.lt_iff_exists_real_btwn.1 hb
    refine (recessionFunction_add_le_coe hr.le hs.le).trans ?_
    rw [EReal.coe_add]
    exact add_le_add hra.le hsb.le
  · push Not at hdom
    exact (recessionFunction_eq_bot_iff.2 fun x hx ↦ (hx (hdom x)).elim).trans_le bot_le

/-- If the recession function in the direction `d` is at most `r`, then `n` translations by `d`
increase `f` by at most `n * r`. No convexity is needed. -/
theorem apply_add_nsmul_le_of_recessionFunction_le [AddMonoid E] {r : ℝ}
    (h : recessionFunction f d ≤ r) (x : E) (n : ℕ) :
    f (x + n • d) ≤ f x + ((n * r : ℝ) : EReal) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, ← add_assoc]
    refine (recessionFunction_le_coe_iff.1 h _).trans ((add_le_add_left ih _).trans_eq ?_)
    rw [add_assoc, ← EReal.coe_add]
    congr 2
    push_cast
    ring

end AddMonoid

/-- The recession function of a lower semicontinuous function is lower semicontinuous. -/
theorem _root_.LowerSemicontinuous.recessionFunction [Add E] [TopologicalSpace E] [ContinuousAdd E]
    (hf : LowerSemicontinuous f) : LowerSemicontinuous (TauCeti.recessionFunction f) := by
  refine lowerSemicontinuous_iff_isClosed_preimage.2 fun a ↦ ?_
  have hset : TauCeti.recessionFunction f ⁻¹' Iic a =
      ⋂ (r : ℝ) (_ : a < r) (x : E), {d | f (x + d) ≤ f x + r} := by
    ext d
    simp only [mem_preimage, mem_Iic, mem_iInter, mem_ofPred_eq, ← recessionFunction_le_coe_iff]
    exact EReal.le_of_forall_lt_iff_le.symm
  rw [hset]
  exact isClosed_iInter fun r ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun x ↦
    (hf.isClosed_preimage _).preimage (continuous_const_add x)

section Convex

variable [AddCommGroup E] [Module ℝ E]

/-- **The epigraph of the recession function.** The real epigraph of the recession function of a
convex function is the recession cone of the real epigraph of the function. -/
theorem _root_.Convex.setOf_recessionFunction_le_eq_recessionCone
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) :
    {p : E × ℝ | recessionFunction f p.1 ≤ p.2} = recessionCone ℝ {p : E × ℝ | f p.1 ≤ p.2} := by
  ext ⟨d, r⟩
  rw [SetLike.mem_coe, hf.mem_recessionCone_iff_forall_add_mem, mem_ofPred_eq,
    recessionFunction_le_coe_iff]
  constructor
  · rintro h ⟨x, s⟩ hx
    calc f (x + d) ≤ f x + r := h x
      _ ≤ (s : EReal) + r := add_le_add_left hx _
      _ = ((s + r : ℝ) : EReal) := (EReal.coe_add s r).symm
  · intro h x
    induction hx : f x with
    | top => simp
    | coe s => exact h (x, s) hx.le
    | bot =>
      rw [EReal.bot_add, le_bot_iff, EReal.eq_bot_iff_forall_lt]
      intro y
      refine (h (x, y - r - 1) (hx.trans_le bot_le)).trans_lt (EReal.coe_lt_coe_iff.2 ?_)
      simp only [Prod.mk_add_mk]
      linarith

/-- The recession function of a convex function has convex real epigraph. -/
theorem _root_.Convex.convex_epigraph_recessionFunction
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) :
    Convex ℝ {p : E × ℝ | recessionFunction f p.1 ≤ p.2} := by
  rw [hf.setOf_recessionFunction_le_eq_recessionCone]
  exact PointedCone.convex _

/-- The recession function of a closed proper convex function is closed proper convex. -/
theorem ClosedProperConvex.recessionFunction [TopologicalSpace E] [ContinuousAdd E]
    (hf : ClosedProperConvex f) : ClosedProperConvex (TauCeti.recessionFunction f) where
  convex_epigraph := hf.convex_epigraph.convex_epigraph_recessionFunction
  lowerSemicontinuous := hf.lowerSemicontinuous.recessionFunction
  ne_bot := recessionFunction_ne_bot hf.ne_bot hf.exists_ne_top
  exists_ne_top :=
    let ⟨x, hx⟩ := hf.exists_ne_top
    ⟨0, by simp [recessionFunction_zero (hf.ne_bot x) hx]⟩

/-- The recession function of a convex function is positively homogeneous. -/
theorem _root_.Convex.recessionFunction_smul (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
    {c : ℝ} (hc : 0 < c) (d : E) :
    recessionFunction f (c • d) = c * recessionFunction f d := by
  have key {c : ℝ} (hc : 0 < c) (d : E) :
      recessionFunction f (c • d) ≤ c * recessionFunction f d := by
    rw [EReal.le_coe_mul_iff_coe_inv_mul_le hc]
    refine EReal.le_of_forall_lt_iff_le.1 fun r hr ↦ ?_
    rw [← EReal.le_coe_mul_iff_coe_inv_mul_le hc, ← EReal.coe_mul]
    have hmem : (d, r) ∈ (recessionCone ℝ {p : E × ℝ | f p.1 ≤ p.2} : Set (E × ℝ)) :=
      hf.setOf_recessionFunction_le_eq_recessionCone ▸ hr.le
    have h := PointedCone.smul_mem _ hc.le hmem
    rwa [← SetLike.mem_coe, ← hf.setOf_recessionFunction_le_eq_recessionCone] at h
  refine le_antisymm (key hc d) ?_
  have h := key (inv_pos.2 hc) (c • d)
  rwa [inv_smul_smul₀ hc.ne', EReal.le_coe_mul_iff_coe_inv_mul_le (inv_pos.2 hc), inv_inv] at h

/-- If the recession function of a convex function `f` in the direction `d` is at most `r`, then `f`
grows with slope at most `r` along every ray in that direction. -/
theorem _root_.Convex.apply_add_smul_le_of_recessionFunction_le
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) {r : ℝ} (h : recessionFunction f d ≤ r) (x : E)
    {t : ℝ} (ht : 0 ≤ t) : f (x + t • d) ≤ f x + ((t * r : ℝ) : EReal) := by
  rcases ht.eq_or_lt with rfl | ht
  · simp
  refine recessionFunction_le_coe_iff.1 ?_ x
  rw [hf.recessionFunction_smul ht, EReal.coe_mul]
  exact mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.2 ht.le)

section Closed

variable [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

/-- For a convex lower semicontinuous function, a bound on the growth along a single ray starting
from a point of the real epigraph bounds the recession function. -/
theorem _root_.Convex.recessionFunction_le_coe_iff_of_le
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hlsc : LowerSemicontinuous f) {x : E} {s r : ℝ}
    (hx : f x ≤ s) :
    recessionFunction f d ≤ r ↔ ∀ t : ℝ, 0 ≤ t → f (x + t • d) ≤ ((s + t * r : ℝ) : EReal) := by
  have hcl : IsClosed {p : E × ℝ | f p.1 ≤ p.2} :=
    hlsc.isClosed_epigraph.preimage (continuous_id.prodMap continuous_coe_real_ereal)
  have hepi : recessionFunction f d ≤ r ↔ (d, r) ∈ recessionCone ℝ {p : E × ℝ | f p.1 ≤ p.2} := by
    rw [← SetLike.mem_coe, ← hf.setOf_recessionFunction_le_eq_recessionCone, mem_ofPred_eq]
  rw [hepi, hf.mem_recessionCone_iff_of_mem hcl (p := (x, s)) hx]
  simp

/-- **The recession function as a supremum of slopes.** For a convex lower semicontinuous function
and any point `x` of its domain, the recession function is the supremum of the slopes from `x`. -/
theorem _root_.Convex.iSup_slope_eq_recessionFunction
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hlsc : LowerSemicontinuous f) {x : E}
    (hx : f x ≠ ⊤) (d : E) :
    ⨆ t : Ioi (0 : ℝ), (((t : ℝ)⁻¹ : ℝ) : EReal) * (f (x + (t : ℝ) • d) - f x) =
      recessionFunction f d := by
  have hslope {t r : ℝ} (ht : 0 < t) :
      ((t⁻¹ : ℝ) : EReal) * (f (x + t • d) - f x) ≤ r ↔
        f (x + t • d) ≤ f x + ((t * r : ℝ) : EReal) := by
    rw [← EReal.le_coe_mul_iff_coe_inv_mul_le ht, ← EReal.coe_mul,
      EReal.sub_le_iff_le_add (.inr (EReal.coe_ne_top _)) (.inl hx), add_comm _ (f x)]
  refine le_antisymm (iSup_le fun t ↦ ?_) ?_
  · exact EReal.le_of_forall_lt_iff_le.1 fun r hr ↦ (hslope t.property).2 <|
      hf.apply_add_smul_le_of_recessionFunction_le hr.le x (le_of_lt t.property)
  · refine EReal.le_of_forall_lt_iff_le.1 fun r hr ↦ ?_
    refine (hf.recessionFunction_le_coe_iff_of_le hlsc (EReal.le_coe_toReal hx)).2 fun t ht ↦ ?_
    rcases ht.eq_or_lt with rfl | ht
    · simpa using EReal.le_coe_toReal hx
    · rw [EReal.coe_add]
      exact ((hslope ht).1 ((le_iSup_of_le (⟨t, ht⟩ : Ioi (0 : ℝ)) le_rfl).trans hr.le)).trans
        (add_le_add_left (EReal.le_coe_toReal hx) _)

/-- **The recession function as a limit of slopes.** For a convex lower semicontinuous function and
any point `x` of its domain, the slopes `t⁻¹ * (f (x + t • d) - f x)` tend to the recession function
as `t → ∞`. -/
theorem _root_.Convex.tendsto_recessionFunction
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hlsc : LowerSemicontinuous f) {x : E}
    (hx : f x ≠ ⊤) (d : E) :
    Tendsto (fun t : ℝ ↦ ((t⁻¹ : ℝ) : EReal) * (f (x + t • d) - f x)) atTop
      (𝓝 (recessionFunction f d)) := by
  rw [← hf.iSup_slope_eq_recessionFunction hlsc hx d, ← tendsto_comp_val_Ioi_atTop (a := 0)]
  exact tendsto_atTop_iSup fun s t hst ↦ hf.monotoneOn_ray_slope x d s.property t.property hst

/-- The recession directions of a nonempty sublevel set of a convex lower semicontinuous function
are the directions in which the recession function is nonpositive. They do not depend on the
level. -/
theorem _root_.Convex.mem_recessionCone_setOf_le_iff
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hlsc : LowerSemicontinuous f) {r : ℝ}
    (hne : {x | f x ≤ r}.Nonempty) :
    d ∈ recessionCone ℝ {x | f x ≤ r} ↔ recessionFunction f d ≤ 0 := by
  rw [mem_recessionCone]
  refine ⟨fun h ↦ ?_, fun h y hy t ht ↦ ?_⟩
  · obtain ⟨x, hx⟩ := hne
    exact (hf.recessionFunction_le_coe_iff_of_le hlsc (r := 0) hx).2 fun t ht ↦ by
      simpa using h x hx t ht
  · have h' := hf.apply_add_smul_le_of_recessionFunction_le (r := 0) h y ht
    rw [mul_zero, EReal.coe_zero, add_zero] at h'
    exact h'.trans hy

end Closed

/-- The recession function of the indicator of a nonempty convex set is the indicator of its
recession cone. -/
theorem _root_.Convex.recessionFunction_constraintIndicator {C : Set E} (hC : Convex ℝ C)
    (hne : C.Nonempty) :
    recessionFunction (constraintIndicator C) =
      constraintIndicator (recessionCone ℝ C : Set E) := by
  funext d
  obtain ⟨x₀, hx₀⟩ := hne
  have h₀ : (0 : EReal) ≤ recessionFunction (constraintIndicator C) d := by
    refine le_trans ?_ (sub_le_recessionFunction (x := x₀) (by simp [hx₀]) d)
    by_cases h : x₀ + d ∈ C <;> simp [hx₀, h]
  by_cases hd : d ∈ recessionCone ℝ C
  · rw [constraintIndicator_of_mem hd]
    refine le_antisymm (recessionFunction_le_iff.2 fun x hx ↦ ?_) h₀
    have hxC : x ∈ C := by simpa using hx
    simp [hxC, hC.mem_recessionCone_iff_forall_add_mem.1 hd x hxC]
  · rw [constraintIndicator_of_notMem hd, eq_top_iff]
    rw [hC.mem_recessionCone_iff_forall_add_mem] at hd
    push Not at hd
    obtain ⟨x, hx, hxd⟩ := hd
    simpa [hx, hxd] using sub_le_recessionFunction (f := constraintIndicator C) (x := x)
      (by simp [hx]) d

end Convex

section Support

/-- For a function that is not identically `⊤`, the support function of the domain of the conjugate
is at most the recession function. Neither convexity nor lower semicontinuity is needed. -/
theorem supportFunction_flip_le_recessionFunction [AddCommMonoid E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (hdom : ∃ x, f x ≠ ⊤) :
    supportFunction B.flip {u | fenchelConjugate B f u ≠ ⊤} ≤ recessionFunction f := by
  obtain ⟨x, hx⟩ := hdom
  intro d
  refine (supportFunction_le_iff _).2 fun u hu ↦ EReal.le_of_forall_lt_iff_le.1 fun r hr ↦ ?_
  rw [LinearMap.flip_apply, EReal.coe_le_coe_iff]
  have hbot (y : E) : f y ≠ ⊥ := fun h ↦ hu (fenchelConjugate_eq_top_of_eq_bot B h u)
  -- Along `x + n • d` the Fenchel–Young inequality bounds `n * (B d u - r)` independently of `n`.
  have hbound (n : ℕ) : n * (B d u - r) ≤
      (f x).toReal + (fenchelConjugate B f u).toReal - B x u := by
    have h := (apply_add_nsmul_le_of_recessionFunction_le hr.le x n).trans
      (add_le_add_left (EReal.le_coe_toReal hx) _)
    rw [← EReal.coe_add] at h
    have hfin := ne_top_of_le_ne_top (EReal.coe_ne_top _) h
    have hreal : (f (x + n • d)).toReal ≤ (f x).toReal + n * r := by
      exact_mod_cast (EReal.coe_toReal_le (hbot _)).trans h
    have hyoung := le_toReal_add_toReal_fenchelConjugate B hfin hu
    simp only [map_add, map_nsmul, LinearMap.add_apply, LinearMap.smul_apply, nsmul_eq_mul]
      at hyoung
    linarith
  by_contra! hlt
  obtain ⟨n, hn⟩ := exists_nat_gt
    (((f x).toReal + (fenchelConjugate B f u).toReal - B x u) / (B d u - r))
  exact (hbound n).not_gt ((div_lt_iff₀ (sub_pos.2 hlt)).1 hn)

/-- The recession function of the conjugate of `f` is the support function of the domain of `f`,
unless that conjugate is identically `⊤`. Neither convexity nor lower semicontinuity is needed. -/
theorem _root_.LinearMap.recessionFunction_fenchelConjugate [AddCommMonoid E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ)
    (hdom : ∃ u, fenchelConjugate B f u ≠ ⊤) :
    recessionFunction (fenchelConjugate B f) = supportFunction B {x | f x ≠ ⊤} := by
  refine le_antisymm (fun v ↦ EReal.le_of_forall_lt_iff_le.1 fun r hr ↦ ?_) ?_
  · -- Subadditivity of the support function of the epigraph of `f`, at `(u, 1)` and `(v, 0)`.
    refine recessionFunction_le_coe_iff.2 fun u ↦ ?_
    have h := supportFunction_add_le (epigraphPairing B) {p : E × ℝ | f p.1 ≤ p.2} (u, 1) (v, 0)
    rw [Prod.mk_add_mk, add_zero, supportFunction_epigraph_one, supportFunction_epigraph_one,
      supportFunction_epigraph_zero] at h
    exact h.trans (add_le_add_right hr.le _)
  · refine le_trans (supportFunction_mono _ fun x hx ↦ ?_)
      (supportFunction_flip_le_recessionFunction B.flip hdom)
    exact ne_top_of_le_ne_top hx (fenchelConjugate_flip_fenchelConjugate_le B f x)

variable [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]

/-- **The recession function is the support function of the domain of the conjugate.** Let the
pairing `B` represent every continuous linear functional on the locally convex space `E`. For a
closed proper convex function `f` on `E`, the recession function of `f` is the support function, for
the transposed pairing, of the set where the conjugate of `f` is not `⊤`. -/
theorem recessionFunction_eq_supportFunction_flip [AddCommGroup F] [Module ℝ F]
    {B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ} (hB : ∀ ℓ : E →L[ℝ] ℝ, ∃ y, ∀ x, B x y = ℓ x)
    (hf : ClosedProperConvex f) :
    recessionFunction f = supportFunction B.flip {u | fenchelConjugate B f u ≠ ⊤} := by
  have hFM := fenchelConjugate_flip_fenchelConjugate_eq hB hf.convex_epigraph
    hf.lowerSemicontinuous hf.ne_bot
  simpa only [hFM] using
    B.flip.recessionFunction_fenchelConjugate (f := fenchelConjugate B f)
      (by simpa only [hFM] using hf.exists_ne_top)

/-- On a real Hilbert space, the recession function of a closed proper convex function is the
support function of the domain of its conjugate. -/
theorem recessionFunction_eq_supportFunction_innerₗ {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → EReal} (hf : ClosedProperConvex f) :
    recessionFunction f =
      supportFunction (innerₗ H) {u | fenchelConjugate (innerₗ H) f u ≠ ⊤} := by
  simpa only [flip_innerₗ] using recessionFunction_eq_supportFunction_flip exists_innerₗ_eq hf

end Support

/-- The recession function of the norm is the norm. -/
@[simp]
theorem recessionFunction_norm [SeminormedAddCommGroup E] (d : E) :
    recessionFunction (fun x : E ↦ (‖x‖ : EReal)) d = ‖d‖ := by
  refine le_antisymm (recessionFunction_le_coe_iff.2 fun x ↦ ?_) ?_
  · exact_mod_cast norm_add_le x d
  · simpa using sub_le_recessionFunction (f := fun x : E ↦ (‖x‖ : EReal)) (x := 0) (by simp) d

/-- The recession function of the squared norm is `0` where the norm vanishes and `⊤` elsewhere. -/
theorem recessionFunction_sq_norm [SeminormedAddCommGroup E] [NormedSpace ℝ E] (d : E)
    [Decidable (‖d‖ = 0)] :
    recessionFunction (fun x : E ↦ ((‖x‖ ^ 2 : ℝ) : EReal)) d = if ‖d‖ = 0 then 0 else ⊤ := by
  split_ifs with hd
  · refine le_antisymm (recessionFunction_le_coe_iff (r := 0).2 fun x ↦ ?_) ?_
    · have h : ‖x + d‖ ≤ ‖x‖ := by simpa [hd] using norm_add_le x d
      rw [EReal.coe_zero, add_zero]
      exact EReal.coe_le_coe (pow_le_pow_left₀ (norm_nonneg _) h 2)
    · have h := sub_le_recessionFunction (f := fun x : E ↦ ((‖x‖ ^ 2 : ℝ) : EReal))
        (x := 0) (EReal.coe_ne_top _) d
      rwa [zero_add, hd, norm_zero, ← EReal.coe_sub, sub_self, EReal.coe_zero] at h
  · -- The increment from `s • d` to `s • d + d` is `(2 * s + 1) * ‖d‖ ^ 2`.
    refine (EReal.eq_top_iff_forall_lt _).2 fun a ↦ ?_
    have hd2 : 0 < ‖d‖ ^ 2 := by positivity
    set s := |a| / ‖d‖ ^ 2
    have hs : 0 ≤ s := by positivity
    have hsa : s * ‖d‖ ^ 2 = |a| := div_mul_cancel₀ _ hd2.ne'
    have hnorm : ‖s • d + d‖ = (s + 1) * ‖d‖ := by
      have h : s • d + d = (s + 1) • d := by module
      rw [h, norm_smul, Real.norm_of_nonneg (by positivity)]
    refine lt_of_lt_of_le ?_ (sub_le_recessionFunction
      (f := fun x : E ↦ ((‖x‖ ^ 2 : ℝ) : EReal)) (x := s • d) (EReal.coe_ne_top _) d)
    rw [← EReal.coe_sub, EReal.coe_lt_coe_iff, hnorm, norm_smul, Real.norm_of_nonneg hs]
    nlinarith [le_abs_self a, abs_nonneg a]

section Bounded

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Bounded sublevel sets.** In finite dimension, a nonempty sublevel set of a convex lower
semicontinuous function is bounded exactly when the recession function is positive in every nonzero
direction. In particular, if one nonempty sublevel set is bounded, then they all are. -/
theorem _root_.Convex.isBounded_setOf_le_iff_recessionFunction_pos
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hlsc : LowerSemicontinuous f) {r : ℝ}
    (hne : {x | f x ≤ r}.Nonempty) :
    Bornology.IsBounded {x | f x ≤ r} ↔ ∀ d : E, d ≠ 0 → 0 < recessionFunction f d := by
  have hconv : Convex ℝ {x | f x ≤ r} := fun x hx y hy a b ha hb hab ↦ by
    simpa [← add_mul, hab] using convex_epigraph_iff.1 hf hx hy ha hb hab
  rw [isBounded_iff_asymptoticCone_subset_singleton,
    ← hconv.recessionCone_eq_asymptoticCone (hlsc.isClosed_preimage r) hne]
  refine forall_congr' fun d ↦ ?_
  rw [SetLike.mem_coe, hf.mem_recessionCone_setOf_le_iff hlsc hne, mem_singleton_iff,
    ← not_imp_not, not_le]

/-- **The recession criterion for bounded sublevel sets.** In finite dimension, all sublevel sets of
a convex lower semicontinuous function that is not identically `⊤` are bounded exactly when its
recession function is positive in every nonzero direction. -/
theorem _root_.Convex.forall_isBounded_setOf_le_iff_recessionFunction_pos
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hlsc : LowerSemicontinuous f)
    (hdom : ∃ x, f x ≠ ⊤) :
    (∀ r : ℝ, Bornology.IsBounded {x | f x ≤ r}) ↔ ∀ d : E, d ≠ 0 → 0 < recessionFunction f d := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := hdom
    exact (hf.isBounded_setOf_le_iff_recessionFunction_pos hlsc
      ⟨x, EReal.le_coe_toReal hx⟩).1 (h _)
  · intro h r
    rcases {x | f x ≤ r}.eq_empty_or_nonempty with he | hne
    · simp [he]
    · exact (hf.isBounded_setOf_le_iff_recessionFunction_pos hlsc hne).2 h

end Bounded

/-- Along the line through `x` in the direction `d`, the one-variable recession constant of a convex
real function is its recession function at `d`. No topology on the space is needed. -/
theorem _root_.ConvexOn.recessionConstant_line_eq_recessionFunction [AddCommGroup E] [Module ℝ E]
    {f : E → ℝ} (hf : ConvexOn ℝ univ f) (x d : E) :
    recessionConstant (fun t ↦ f (x + t • d)) = recessionFunction (fun y ↦ (f y : EReal)) d := by
  -- Pulled back to the plane through `x` and `y` in the direction `d`, the function is continuous,
  -- so its slopes from `x` tend to the recession function of the pullback.
  have key (y : E) : recessionConstant (fun t ↦ f (x + t • d)) =
      recessionFunction (fun p : ℝ × ℝ ↦ (f (x + p.1 • (y - x) + p.2 • d) : EReal)) (0, 1) := by
    have hconv : ConvexOn ℝ univ fun p : ℝ × ℝ ↦ f (x + p.1 • (y - x) + p.2 • d) := by
      refine ⟨convex_univ, fun p _ q _ a b ha hb hab ↦ ?_⟩
      convert hf.2 (mem_univ (x + p.1 • (y - x) + p.2 • d))
        (mem_univ (x + q.1 • (y - x) + q.2 • d)) ha hb hab using 2
      obtain rfl := eq_sub_of_add_eq hab
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      module
    have hcp := hconv.closedProperConvex_coe hconv.locallyLipschitz.continuous.lowerSemicontinuous
    have h := hcp.convex_epigraph.tendsto_recessionFunction hcp.lowerSemicontinuous
      (x := 0) (EReal.coe_ne_top _) (0, 1)
    refine recessionConstant_eq_of_tendsto <|
      tendsto_div_atTop_of_tendsto_sub_const_div (c := f x) (h.congr fun t ↦ ?_)
    simp [← EReal.coe_sub, ← EReal.coe_mul, div_eq_inv_mul]
  refine le_antisymm ?_ (recessionFunction_le_iff.2 fun y _ ↦ ?_)
  · rw [key x]
    refine recessionFunction_le_iff.2 fun p _ ↦ ?_
    simpa [add_smul, add_assoc] using sub_le_recessionFunction
      (f := fun y ↦ (f y : EReal)) (x := x + p.2 • d) (EReal.coe_ne_top _) d
  · rw [key y]
    simpa using sub_le_recessionFunction
      (f := fun p : ℝ × ℝ ↦ (f (x + p.1 • (y - x) + p.2 • d) : EReal)) (x := (1, 0))
      (EReal.coe_ne_top _) (0, 1)

end TauCeti
