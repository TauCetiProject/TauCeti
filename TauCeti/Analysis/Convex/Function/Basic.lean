/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Invertible
public import Mathlib.Analysis.Convex.Function
public import Mathlib.LinearAlgebra.AffineSpace.Midpoint
import Mathlib.Analysis.Convex.Slope
import Mathlib.LinearAlgebra.AffineSpace.Slope
import Mathlib.Tactic.Linarith
import TauCeti.Algebra.Order.Interval.Set.Group

/-!
# Convex functions: affine maps, affine pullback, level sets and increments

An affine map between modules is both convex and concave on any convex set (`AffineMap.convexOn`,
`AffineMap.concaveOn`), complementing `LinearMap.convexOn` and `LinearMap.concaveOn`. Moreover, an
injective affine pullback preserves strict convexity (`StrictConvexOn.comp_affineMap_of_injective`);
this is used to restrict a strictly convex function to a line before applying the strict tangent
inequality.

A strictly convex function of one variable takes each value at most twice
(`StrictConvexOn.eq_or_eq_of_apply_eq`), since its slopes on adjacent intervals strictly increase.
The increments of a convex function of one variable over a fixed width `c ≥ 0` increase
(`ConvexOn.sub_le_sub_of_le`). A function of one variable that is both convex and concave on a
set agrees there with an affine function `x ↦ a * x + b`
(`ConvexOn.exists_forall_eq_mul_add_of_concaveOn`), since its adjacent slopes agree.

A convex function lies below its chords at the midpoint (`ConvexOn.map_midpoint_le`), and its
values at two complementary points `lineMap p q t` and `lineMap q p t` of a segment add up to at
most `f p + f q` (`ConvexOn.map_lineMap_add_map_lineMap_le`). On an interval `[a, b]` of an
ordered field these give `2 φ ((a + b) / 2) ≤ φ x + φ (a + b - x) ≤ φ a + φ b`
(`ConvexOn.two_mul_map_add_div_two_le`, `ConvexOn.map_add_map_add_sub_le`).

`StrictConvexOn.comp_affineMap_of_injective` is extracted from the tangent argument adapted
from the [KLS formalization](https://github.com/human-ai-mathematics/kls-lean/blob/e60bc39b18ef691263c66e2dba8d64726f18060d/formalization/FunctionalInequalities/Analysis/Convex/ContactMeasure.lean#L993).
-/

public section

open Set

/-- An affine map is convex on any convex set. -/
theorem AffineMap.convexOn {𝕜 E β : Type*} [Ring 𝕜] [PartialOrder 𝕜] [AddCommGroup E]
    [AddCommGroup β] [PartialOrder β] [Module 𝕜 E] [Module 𝕜 β] (f : E →ᵃ[𝕜] β) {s : Set E}
    (hs : Convex 𝕜 s) : ConvexOn 𝕜 s f :=
  ⟨hs, fun _ _ _ _ _ _ _ _ hab => (Convex.combo_affine_apply hab).le⟩

/-- An affine map is concave on any convex set. -/
theorem AffineMap.concaveOn {𝕜 E β : Type*} [Ring 𝕜] [PartialOrder 𝕜] [AddCommGroup E]
    [AddCommGroup β] [PartialOrder β] [Module 𝕜 E] [Module 𝕜 β] (f : E →ᵃ[𝕜] β) {s : Set E}
    (hs : Convex 𝕜 s) : ConcaveOn 𝕜 s f :=
  ⟨hs, fun _ _ _ _ _ _ _ _ hab => (Convex.combo_affine_apply hab).ge⟩

/-- An injective affine change of variables preserves strict convexity on the preimage. -/
theorem StrictConvexOn.comp_affineMap_of_injective
    {𝕜 E F β : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]
    [AddCommMonoid β] [PartialOrder β] [SMul 𝕜 β]
    {S : Set E} {v : E → β} (hv : StrictConvexOn 𝕜 S v) (A : F →ᵃ[𝕜] E)
    (hA : Function.Injective A) : StrictConvexOn 𝕜 (A ⁻¹' S) (v ∘ A) := by
  refine ⟨hv.1.affine_preimage A, fun a ha b hb hab p q hp hq hpq => ?_⟩
  simp only [Function.comp_apply, Convex.combo_affine_apply hpq]
  exact hv.2 ha hb (fun h => hab (hA h)) hp hq hpq

/-- A strictly convex function takes each value at most twice: if `f x = f y = c` with `x < y`,
then every `z` with `f z = c` is `x` or `y`. -/
theorem StrictConvexOn.eq_or_eq_of_apply_eq {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {S : Set 𝕜} {f : 𝕜 → 𝕜} {x y z c : 𝕜}
    (hf : StrictConvexOn 𝕜 S f) (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (hxy : x < y)
    (hfx : f x = c) (hfy : f y = c) (hfz : f z = c) : z = x ∨ z = y := by
  -- Three points of `S` in increasing order cannot share the value `c`.
  have key : ∀ {a b d : 𝕜}, a ∈ S → d ∈ S → a < b → b < d → f a = c → f b = c → f d = c →
      False := fun ha hd hab hbd hfa hfb hfd => by
    have := hf.slope_strict_mono_adjacent ha hd hab hbd
    rw [hfa, hfb, hfd, sub_self, zero_div, zero_div] at this
    exact lt_irrefl _ this
  by_contra! h
  rcases lt_trichotomy z x with hzx | hzx | hxz
  · exact key hz hy hzx hxy hfz hfx hfy
  · exact h.1 hzx
  rcases lt_trichotomy z y with hzy | hzy | hyz
  · exact key hx hy hxz hzy hfx hfz hfy
  · exact h.2 hzy
  · exact key hx hz hxy hyz hfx hfy hfz

/-- For a convex function on `D ⊆ 𝕜`, increments over a fixed width `c ≥ 0` increase: if `s ≤ t`
with `s ∈ D` and `t + c ∈ D`, then `f (s + c) - f s ≤ f (t + c) - f t`. -/
theorem ConvexOn.sub_le_sub_of_le {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {D : Set 𝕜} {f : 𝕜 → 𝕜} (hf : ConvexOn 𝕜 D f) {s t c : 𝕜}
    (hs : s ∈ D) (htc : t + c ∈ D) (hc : 0 ≤ c) (hst : s ≤ t) :
    f (s + c) - f s ≤ f (t + c) - f t := by
  rcases hc.eq_or_lt with rfl | hc
  · simp
  have hsc : s + c ∈ D := hf.1.ordConnected.out hs htc ⟨by linarith, by linarith⟩
  have ht : t ∈ D := hf.1.ordConnected.out hs htc ⟨hst, by linarith⟩
  -- Both increments are compared with the common secant from `s` to `t + c`.
  have key : slope f s (s + c) ≤ slope f t (t + c) := calc
    slope f s (s + c) ≤ slope f s (t + c) := by
      rw [slope_def_field, slope_def_field]
      exact hf.secant_mono hs hsc htc (by linarith) (by linarith) (by linarith)
    _ = slope f (t + c) s := slope_comm f s (t + c)
    _ ≤ slope f (t + c) t := by
      rw [slope_def_field, slope_def_field]
      exact hf.secant_mono htc hs ht (by linarith) (by linarith) hst
    _ = slope f t (t + c) := slope_comm f (t + c) t
  simp only [slope_def_field, add_sub_cancel_left] at key
  exact (div_le_div_iff_of_pos_right hc).1 key

/-- A convex function at the midpoint of two points of its domain is at most the midpoint of its
values there. -/
theorem ConvexOn.map_midpoint_le {𝕜 E β : Type*} [Ring 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [Invertible (2 : 𝕜)] [AddCommGroup E] [Module 𝕜 E] [AddCommGroup β]
    [PartialOrder β] [Module 𝕜 β] {s : Set E} {f : E → β} (hf : ConvexOn 𝕜 s f) {p q : E}
    (hp : p ∈ s) (hq : q ∈ s) :
    f (midpoint 𝕜 p q) ≤ midpoint 𝕜 (f p) (f q) := by
  have h2 : (0 : 𝕜) ≤ ⅟2 := invOf_nonneg.2 zero_le_two
  simpa only [midpoint_eq_smul_add, smul_add] using hf.2 hp hq h2 h2 invOf_two_add_invOf_two

/-- The values of a convex function at the two complementary points `lineMap p q t` and
`lineMap q p t` of a segment of its domain add up to at most the sum of its values at the
endpoints. -/
theorem ConvexOn.map_lineMap_add_map_lineMap_le {𝕜 E β : Type*} [CommRing 𝕜]
    [PartialOrder 𝕜] [IsOrderedRing 𝕜] [AddCommGroup E] [Module 𝕜 E] [AddCommGroup β]
    [PartialOrder β] [IsOrderedAddMonoid β] [Module 𝕜 β] {s : Set E} {f : E → β}
    (hf : ConvexOn 𝕜 s f) {p q : E} (hp : p ∈ s) (hq : q ∈ s) {t : 𝕜} (ht : t ∈ Icc 0 1) :
    f (AffineMap.lineMap p q t) + f (AffineMap.lineMap q p t) ≤ f p + f q := by
  have h1 := sub_nonneg.2 ht.2
  rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module]
  calc f ((1 - t) • p + t • q) + f ((1 - t) • q + t • p)
      ≤ ((1 - t) • f p + t • f q) + ((1 - t) • f q + t • f p) :=
        add_le_add (hf.2 hp hq h1 ht.1 (by ring)) (hf.2 hq hp h1 ht.1 (by ring))
    _ = f p + f q := by module

/-- For `φ` convex on `[a, b]` and `x ∈ [a, b]`: `2 φ ((a + b) / 2) ≤ φ x + φ (a + b - x)`. -/
theorem ConvexOn.two_mul_map_add_div_two_le {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {a b x : 𝕜} {φ : 𝕜 → 𝕜} (hφ : ConvexOn 𝕜 (Icc a b) φ)
    (hx : x ∈ Icc a b) : 2 * φ ((a + b) / 2) ≤ φ x + φ (a + b - x) := by
  have h := hφ.map_midpoint_le hx (add_sub_mem_Icc hx)
  simp only [midpoint_eq_smul_add, add_sub_cancel, smul_eq_mul, invOf_eq_inv, inv_mul_eq_div] at h
  linarith

/-- For `φ` convex on `[a, b]` and `x ∈ [a, b]`: `φ x + φ (a + b - x) ≤ φ a + φ b`. -/
theorem ConvexOn.map_add_map_add_sub_le {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {a b x : 𝕜} {φ : 𝕜 → 𝕜} (hφ : ConvexOn 𝕜 (Icc a b) φ)
    (hx : x ∈ Icc a b) : φ x + φ (a + b - x) ≤ φ a + φ b := by
  have hab := hx.1.trans hx.2
  obtain ⟨c, d, hc, hd, hcd, rfl⟩ := (Convex.mem_Icc hab).1 hx
  obtain rfl : c = 1 - d := by linarith
  have h := hφ.map_lineMap_add_map_lineMap_le (left_mem_Icc.2 hab) (right_mem_Icc.2 hab)
    (t := d) ⟨hd, by linarith⟩
  simp only [AffineMap.lineMap_apply_module, smul_eq_mul] at h
  convert h using 3
  ring

/-- A function of one variable that is both convex and concave on a set `s` agrees on `s` with an
affine function `x ↦ a * x + b`. -/
theorem ConvexOn.exists_forall_eq_mul_add_of_concaveOn {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {s : Set 𝕜} {f : 𝕜 → 𝕜} (hf : ConvexOn 𝕜 s f)
    (hf' : ConcaveOn 𝕜 s f) : ∃ a b : 𝕜, ∀ x ∈ s, f x = a * x + b := by
  -- On three points `x < y < z` of `s` the two adjacent slopes agree.
  have hslope {x y z : 𝕜} (hx : x ∈ s) (hz : z ∈ s) (hxy : x < y) (hyz : y < z) :
      (f y - f x) / (y - x) = (f z - f y) / (z - y) :=
    (hf.slope_mono_adjacent hx hz hxy hyz).antisymm (hf'.slope_anti_adjacent hx hz hxy hyz)
  rcases s.subsingleton_or_nontrivial with hs | ⟨p, hp, q, hq, hpq⟩
  · rcases s.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
    · exact ⟨0, 0, by simp⟩
    · exact ⟨0, f p, fun x hx ↦ by rw [hs hx hp, zero_mul, zero_add]⟩
  wlog hlt : p < q generalizing p q
  · exact this q hq p hp hpq.symm (hpq.lt_or_gt.resolve_left hlt)
  refine ⟨(f q - f p) / (q - p), f p - (f q - f p) / (q - p) * p, fun z hz ↦ ?_⟩
  have hqp : q - p ≠ 0 := sub_ne_zero.2 hlt.ne'
  -- With cleared denominators: `(z, f z)` lies on the line through `(p, f p)` and `(q, f q)`.
  have hline : (f z - f p) * (q - p) = (f q - f p) * (z - p) := by
    rcases lt_trichotomy z p with hzp | rfl | hpz
    · have h := hslope hz hq hzp hlt
      rw [div_eq_div_iff (sub_ne_zero.2 hzp.ne') hqp] at h
      linear_combination -h
    · ring
    rcases lt_trichotomy z q with hzq | rfl | hqz
    · have h := hslope hp hq hpz hzq
      rw [div_eq_div_iff (sub_ne_zero.2 hpz.ne') (sub_ne_zero.2 hzq.ne')] at h
      linear_combination h
    · ring
    · have h := hslope hp hz hlt hqz
      rw [div_eq_div_iff hqp (sub_ne_zero.2 hqz.ne')] at h
      linear_combination -h
  have hz' : f z - f p = (f q - f p) * (z - p) / (q - p) := by
    rw [eq_div_iff hqp]
    exact hline
  linear_combination hz'
