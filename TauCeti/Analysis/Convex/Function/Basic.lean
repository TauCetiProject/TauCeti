/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Invertible
public import Mathlib.Analysis.Convex.Function
public import Mathlib.LinearAlgebra.AffineSpace.Midpoint
public import Mathlib.LinearAlgebra.AffineSpace.Slope
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Group.Indicator
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Slope
import Mathlib.Tactic.Linarith
import TauCeti.Algebra.BigOperators.Finset.ProductWeight
import TauCeti.Algebra.BigOperators.Finset.Superset
import TauCeti.Algebra.Order.Interval.Set.Group

/-!
# Convex functions: affine maps, affine pullback, level sets and increments

An affine map between modules is both convex and concave on any convex set (`AffineMap.convexOn`,
`AffineMap.concaveOn`), complementing `LinearMap.convexOn` and `LinearMap.concaveOn`. Moreover, an
injective affine pullback preserves strict convexity (`StrictConvexOn.comp_affineMap_of_injective`);
this is used to restrict a strictly convex function to a line before applying the strict tangent
inequality. The restriction `t ↦ f (x + t • v)` of a convex function to a line is convex
(`ConvexOn.comp_add_smul`).

`TauCeti.le_affine_of_le_outside` extends an affine upper bound across two successive
intervals on which the function is bounded by its earlier endpoint values.

The contact set of an affine minorant of a convex function is convex
(`ConvexOn.convex_contact`). A function with a strictly supporting plane at every point of a convex
set is strictly convex there (`Convex.strictConvexOn_of_forall_exists_add_lt`), and conversely an
affine minorant of a strictly convex function touches it at most once
(`StrictConvexOn.add_lt_of_forall_add_le`).

A strictly convex function of one variable takes each value at most twice
(`StrictConvexOn.eq_or_eq_of_apply_eq`), since its slopes on adjacent intervals strictly increase.
Secant slopes of a convex function increase when both endpoints increase
(`ConvexOn.slope_le_slope`).
The increments of a convex function of one variable over a fixed width `c ≥ 0` increase
(`ConvexOn.sub_le_sub_of_le`). A convex function of one variable below a value `m` at `x` and
above it at `x ± ε` stays above `m` at distance at least `ε` from `x`
(`ConvexOn.lt_of_le_abs_sub`). If a step of size `τ` in a direction does not increase a convex
function, neither does any shorter step in that direction (`ConvexOn.map_add_smul_le_of_le`).

A convex function lies below its chords at the midpoint (`ConvexOn.map_midpoint_le`), and its
values at two complementary points `lineMap p q t` and `lineMap q p t` of a segment add up to at
most `f p + f q` (`ConvexOn.map_lineMap_add_map_lineMap_le`). On an interval `[a, b]` of an
ordered field these give `2 φ ((a + b) / 2) ≤ φ x + φ (a + b - x) ≤ φ a + φ b`
(`ConvexOn.two_mul_map_add_div_two_le`, `ConvexOn.map_add_map_add_sub_le`). On the unit cube a
convex function is at most the multilinear interpolation of its values at the vertices
(`ConvexOn.map_le_sum_indicator_one`).

If a convex function `f` maps its domain into a set on which `g` is convex and monotone, then
`g ∘ f` is convex (`ConvexOn.comp_of_mapsTo`).

If `f` is convex with values in an ordered semiring and `c ≥ 0` is a constant of that semiring, then
`c * f` is convex (`ConvexOn.const_mul`).

A finite sum of convex functions is convex on a convex set (`TauCeti.convexOn_sum`).
It is strictly convex if each interior chord inequality is strict for some summand
(`Convex.strictConvexOn_sum`). In particular, summing a strictly convex function over the
coordinates gives a strictly convex function on the product domain (`StrictConvexOn.sum_pi`).
A pointwise supremum of convex functions is convex where the
family is bounded above at each point
(`TauCeti.convexOn_ciSup`), and the positive part `x ↦ max (x - t) 0` of `x - t` is convex on a
linearly ordered ring (`TauCeti.convexOn_max_sub_zero`).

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

/-- The contact set of an affine function below a convex function is convex. -/
theorem ConvexOn.convex_contact {𝕜 E β : Type*} [Semiring 𝕜] [PartialOrder 𝕜]
    [AddCommMonoid E] [Module 𝕜 E] [AddCommGroup β] [PartialOrder β] [IsOrderedAddMonoid β]
    [Module 𝕜 β] [PosSMulMono 𝕜 β] {Ω : Set E} {u : E → β} {ℓ : E →ₗ[𝕜] β} {c : β}
    (hu : ConvexOn 𝕜 Ω u) (hℓ : ∀ y ∈ Ω, ℓ y + c ≤ u y) : Convex 𝕜 {y ∈ Ω | u y = ℓ y + c} := by
  have h : {y ∈ Ω | u y = ℓ y + c} = {y ∈ Ω | (u - ⇑ℓ) y ≤ c} := by
    ext y
    simp only [mem_ofPred_eq, Pi.sub_apply, sub_le_iff_le_add', and_congr_right_iff]
    exact fun hy => ⟨Eq.le, fun h => h.antisymm (hℓ y hy)⟩
  rw [h]
  exact (hu.sub (ℓ.concaveOn hu.1)).convex_le c

/-- **Strict convexity from strictly supporting planes.** If at every point `x` of a convex set `s`
some affine function equal to `f x` at `x` lies strictly below `f` at the other points of `s`, then
`f` is strictly convex on `s`. -/
theorem Convex.strictConvexOn_of_forall_exists_add_lt {𝕜 E β : Type*} [Ring 𝕜]
    [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E] [AddCommGroup β] [PartialOrder β]
    [IsOrderedAddMonoid β] [Module 𝕜 β] [PosSMulStrictMono 𝕜 β] {s : Set E} {f : E → β}
    (hs : Convex 𝕜 s)
    (h : ∀ x ∈ s, ∃ ℓ : E →ₗ[𝕜] β, ∀ y ∈ s, y ≠ x → f x + ℓ (y - x) < f y) :
    StrictConvexOn 𝕜 s f := by
  refine ⟨hs, fun x hx y hy hxy a b ha hb hab => ?_⟩
  set z := a • x + b • y with hz
  obtain ⟨ℓ, hℓ⟩ := h z (hs hx hy ha.le hb.le hab)
  have hle (w : E) (hw : w ∈ s) : f z + ℓ (w - z) ≤ f w := by
    rcases eq_or_ne w z with rfl | hne
    · simp
    · exact (hℓ w hw hne).le
  -- The plane at `z = a x + b y` averages to `f z` over `x` and `y`, and one of them is not `z`.
  have key : a • (f z + ℓ (x - z)) + b • (f z + ℓ (y - z)) = f z := by
    let A : E →ᵃ[𝕜] β := .mk' (fun w => f z + ℓ (w - z)) ℓ z fun w => by simp [add_comm]
    simpa [A, ← hz] using (Convex.combo_affine_apply (f := A) (x := x) (y := y) hab).symm
  rw [← key]
  rcases eq_or_ne x z with hxz | hxz
  · exact add_lt_add_of_le_of_lt (smul_le_smul_of_nonneg_left (hle x hx) ha.le)
      (smul_lt_smul_of_pos_left (hℓ y hy (hxz ▸ hxy.symm)) hb)
  · exact add_lt_add_of_lt_of_le (smul_lt_smul_of_pos_left (hℓ x hx hxz) ha)
      (smul_le_smul_of_nonneg_left (hle y hy) hb.le)

/-- **An affine minorant of a strictly convex function touches it at most once.** If `f` is strictly
convex on `s` and an affine function equal to `f x` at `x ∈ s` lies below `f` on `s`, then it lies
strictly below `f` at the other points of `s`. -/
theorem StrictConvexOn.add_lt_of_forall_add_le {𝕜 E β : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup E] [Module 𝕜 E] [AddCommGroup β] [PartialOrder β]
    [IsOrderedAddMonoid β] [Module 𝕜 β] [PosSMulMono 𝕜 β] {s : Set E} {f : E → β}
    (hf : StrictConvexOn 𝕜 s f) {ℓ : E →ₗ[𝕜] β} {x y : E} (hx : x ∈ s)
    (hℓ : ∀ z ∈ s, f x + ℓ (z - x) ≤ f z) (hy : y ∈ s) (hne : y ≠ x) :
    f x + ℓ (y - x) < f y := by
  refine (hℓ y hy).lt_of_ne fun heq => hne ?_
  -- Both `x` and `y` minimize the strictly convex function `f - ℓ` on `s`.
  have hmin (z : E) (hz : z ∈ s) : (f - ℓ) x ≤ (f - ℓ) z := by
    have h := hℓ z hz
    rw [map_sub, add_sub_left_comm, ← le_sub_iff_add_le'] at h
    simpa only [Pi.sub_apply] using h
  have hxy : (f - ℓ) y = (f - ℓ) x := by
    simp only [Pi.sub_apply, ← heq, map_sub]
    abel
  exact (hf.sub_concaveOn (ℓ.concaveOn hf.1)).eq_of_isMinOn
    (fun z hz => hxy.trans_le (hmin z hz)) hmin hy hx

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

/-- The restriction `t ↦ f (x + t • v)` of a convex function to a line is convex. -/
theorem ConvexOn.comp_add_smul {𝕜 E β : Type*} [Field 𝕜] [LinearOrder 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [AddCommMonoid β] [PartialOrder β] [SMul 𝕜 β] {s : Set E} {f : E → β}
    (hf : ConvexOn 𝕜 s f) (x v : E) :
    ConvexOn 𝕜 ((fun t : 𝕜 ↦ x + t • v) ⁻¹' s) fun t ↦ f (x + t • v) := by
  have hline : ⇑(AffineMap.lineMap x (x + v) : 𝕜 →ᵃ[𝕜] E) = fun t ↦ x + t • v := by
    ext t
    rw [AffineMap.lineMap_apply_module', add_sub_cancel_left, add_comm]
  simpa only [hline, Function.comp_def] using hf.comp_affineMap (AffineMap.lineMap x (x + v))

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

/-- Secant slopes of a convex function increase when both endpoints increase.
The intervals may overlap; only the outer endpoints need to be assumed in the domain. -/
theorem ConvexOn.slope_le_slope {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {s : Set 𝕜} {f : 𝕜 → 𝕜} (hf : ConvexOn 𝕜 s f)
    {a b c d : 𝕜} (ha : a ∈ s) (hd : d ∈ s)
    (hab : a < b) (hcd : c < d) (hac : a ≤ c) (hbd : b ≤ d) :
    slope f a b ≤ slope f c d := by
  have had : a < d := hab.trans_le hbd
  have hb : b ∈ s := hf.1.ordConnected.out ha hd ⟨hab.le, hbd⟩
  have hc : c ∈ s := hf.1.ordConnected.out ha hd ⟨hac, hcd.le⟩
  have h₁ := hf.secant_mono ha hb hd hab.ne' had.ne' hbd
  have h₂ := hf.secant_mono hd ha hc had.ne hcd.ne hac
  rw [← slope_def_field, ← slope_def_field, slope_comm _ d a, slope_comm _ d c] at h₂
  rw [← slope_def_field, ← slope_def_field] at h₁
  exact h₁.trans h₂

/-- For a convex function on `D ⊆ 𝕜`, increments over a fixed width `c ≥ 0` increase: if `s ≤ t`
with `s ∈ D` and `t + c ∈ D`, then `f (s + c) - f s ≤ f (t + c) - f t`. -/
theorem ConvexOn.sub_le_sub_of_le {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {D : Set 𝕜} {f : 𝕜 → 𝕜} (hf : ConvexOn 𝕜 D f) {s t c : 𝕜}
    (hs : s ∈ D) (htc : t + c ∈ D) (hc : 0 ≤ c) (hst : s ≤ t) :
    f (s + c) - f s ≤ f (t + c) - f t := by
  rcases hc.eq_or_lt with rfl | hc
  · simp
  have key := hf.slope_le_slope hs htc (lt_add_of_pos_right s hc) (lt_add_of_pos_right t hc)
    hst (add_le_add hst (le_refl c))
  simp only [slope_def_field, add_sub_cancel_left] at key
  exact (div_le_div_iff_of_pos_right hc).1 key

/-- A convex function on `I` which is below `m` at `x ∈ I`, and above `m` at `x - ε` and at
`x + ε` for some `ε > 0`, is above `m` at every point of `I` at distance at least `ε` from `x`. -/
theorem ConvexOn.lt_of_le_abs_sub {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {φ : 𝕜 → 𝕜} {I : Set 𝕜} {x ε m a : 𝕜} (hφ : ConvexOn 𝕜 I φ)
    (hx : x ∈ I) (ha : a ∈ I) (hε : 0 < ε) (hφx : φ x < m) (hl : m < φ (x - ε))
    (hu : m < φ (x + ε)) (hax : ε ≤ |a - x|) : m < φ a := by
  rcases le_abs'.1 hax with h | h
  · rcases (show a ≤ x - ε by linarith).lt_or_eq with h' | rfl
    · have hz : x - ε ∈ openSegment 𝕜 x a := by
        rw [openSegment_symm, openSegment_eq_Ioo (by linarith)]
        exact ⟨h', by linarith⟩
      exact hl.trans (hφ.lt_right_of_left_lt hx ha hz (hφx.trans hl))
    · exact hl
  · rcases (show x + ε ≤ a by linarith).lt_or_eq with h' | rfl
    · have hz : x + ε ∈ openSegment 𝕜 x a := by
        rw [openSegment_eq_Ioo (by linarith)]
        exact ⟨by linarith, h'⟩
      exact hu.trans (hφ.lt_right_of_left_lt hx ha hz (hφx.trans hu))
    · exact hu

/-- If a step of size `τ` in the direction `y` from `x` does not increase a convex function `f`,
then neither does a step of any size `0 ≤ σ ≤ τ`: the point `x + σ • y` lies on the segment from `x`
to `x + τ • y`, so it lies in the sublevel set `{z ∈ s | f z ≤ f x}`. -/
theorem ConvexOn.map_add_smul_le_of_le {𝕜 E β : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup E] [Module 𝕜 E] [AddCommMonoid β] [PartialOrder β]
    [IsOrderedAddMonoid β] [Module 𝕜 β] [PosSMulMono 𝕜 β] {s : Set E} {f : E → β}
    (hf : ConvexOn 𝕜 s f) {x y : E} {σ τ : 𝕜} (hx : x ∈ s) (hτ : x + τ • y ∈ s)
    (hfτ : f (x + τ • y) ≤ f x) (hσ : 0 ≤ σ) (hστ : σ ≤ τ) : f (x + σ • y) ≤ f x := by
  rcases hσ.eq_or_lt with rfl | hσ
  · simp
  have hτ0 : 0 < τ := hσ.trans_le hστ
  have h := (hf.convex_le (f x)).add_smul_mem ⟨hx, le_rfl⟩ ⟨hτ, hfτ⟩
    ⟨div_nonneg hσ.le hτ0.le, div_le_one_of_le₀ hστ hτ0.le⟩
  simpa [smul_smul, div_mul_cancel₀ σ hτ0.ne'] using h.2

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

/-- If `g` is convex and monotone on `t` and `f` is convex on `s` and maps `s` into `t`, then
`g ∘ f` is convex on `s`. In contrast to `ConvexOn.comp`, the image `f '' s` need not be convex. -/
theorem ConvexOn.comp_of_mapsTo {𝕜 E α β : Type*} [Semiring 𝕜] [PartialOrder 𝕜]
    [AddCommMonoid E] [SMul 𝕜 E] [AddCommMonoid α] [PartialOrder α] [SMul 𝕜 α] [AddCommMonoid β]
    [PartialOrder β] [SMul 𝕜 β] {s : Set E} {t : Set α} {f : E → α} {g : α → β}
    (hg : ConvexOn 𝕜 t g) (hf : ConvexOn 𝕜 s f) (hmono : MonotoneOn g t) (hmaps : MapsTo f s t) :
    ConvexOn 𝕜 s (g ∘ f) :=
  ⟨hf.1, fun _ hx _ hy _ _ ha hb hab ↦
    (hmono (hmaps (hf.1 hx hy ha hb hab)) (hg.1 (hmaps hx) (hmaps hy) ha hb hab)
      (hf.2 hx hy ha hb hab)).trans (hg.2 (hmaps hx) (hmaps hy) ha hb hab)⟩

/-- **A convex function on the unit cube is at most its multilinear interpolation.** For `φ` convex
on `[0, 1]^ι` and `x` in the cube, `φ x` is at most the sum over the vertices `1_s`, `s ⊆ ι`, of
the values `φ 1_s` with the product weights `∏_{i ∈ s} x i · ∏_{i ∉ s} (1 - x i)`. -/
theorem ConvexOn.map_le_sum_indicator_one {ι 𝕜 β : Type*} [Fintype ι] [DecidableEq ι]
    [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup β] [PartialOrder β]
    [IsOrderedAddMonoid β] [Module 𝕜 β] [PosSMulMono 𝕜 β] {φ : (ι → 𝕜) → β}
    (hφ : ConvexOn 𝕜 (Icc 0 1) φ) {x : ι → 𝕜} (hx : x ∈ Icc 0 1) :
    φ x ≤ ∑ s : Finset ι, ((∏ i ∈ s, x i) * ∏ i ∈ sᶜ, (1 - x i)) •
      φ ((s : Set ι).indicator 1) := by
  have hbary : ∑ s : Finset ι, ((∏ i ∈ s, x i) * ∏ i ∈ sᶜ, (1 - x i)) •
      (s : Set ι).indicator (1 : ι → 𝕜) = x := by
    ext j
    -- The weights of the sets containing `j` sum to `x j`.
    simpa [Finset.prod_mul_prod_compl_eq_prod_ite, indicator_apply, Finset.sum_filter,
      sub_eq_add_neg] using Fintype.sum_superset_prod_ite_neg_add (fun _ ↦ 1) (fun i ↦ -x i) {j}
  have : PosSMulStrictMono 𝕜 β := PosSMulMono.toPosSMulStrictMono
  have : IsStrictOrderedModule 𝕜 β := {}
  have h := hφ.map_sum_le (t := Finset.univ)
    (w := fun s : Finset ι ↦ (∏ i ∈ s, x i) * ∏ i ∈ sᶜ, (1 - x i))
    (p := fun s : Finset ι ↦ (s : Set ι).indicator 1)
    (fun s _ ↦ mul_nonneg (Finset.prod_nonneg fun i _ ↦ hx.1 i)
      (Finset.prod_nonneg fun i _ ↦ sub_nonneg.2 (hx.2 i)))
    (by simp [← Fintype.prod_add]) fun s _ ↦
      ⟨indicator_nonneg fun _ _ ↦ zero_le_one, indicator_le_self' fun _ _ ↦ zero_le_one⟩
  rwa [hbary] at h

/-- A multiple of a convex function by a nonnegative constant of the codomain is convex. For a
constant in the scalars, this is Mathlib's `ConvexOn.smul`. -/
theorem ConvexOn.const_mul {𝕜 E β : Type*} [Semiring 𝕜] [PartialOrder 𝕜] [AddCommMonoid E]
    [SMul 𝕜 E] [NonUnitalNonAssocSemiring β] [PartialOrder β] [PosMulMono β] [SMul 𝕜 β]
    [SMulCommClass 𝕜 β β] {s : Set E} {f : E → β} (hf : ConvexOn 𝕜 s f) {c : β} (hc : 0 ≤ c) :
    ConvexOn 𝕜 s fun x ↦ c * f x := by
  refine ⟨hf.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simpa only [mul_add, mul_smul_comm] using mul_le_mul_of_nonneg_left (hf.2 hx hy ha hb hab) hc

namespace TauCeti

/-- **A finite sum of convex functions is convex.** If the functions `F i` for `i ∈ t` are convex
on a convex set `s`, then `x ↦ ∑ i ∈ t, F i x` is convex on `s`. -/
theorem convexOn_sum {𝕜 E β ι : Type*} [Semiring 𝕜] [PartialOrder 𝕜] [AddCommMonoid E]
    [SMul 𝕜 E] [AddCommMonoid β] [PartialOrder β] [IsOrderedAddMonoid β] [Module 𝕜 β]
    {F : ι → E → β} {s : Set E} {t : Finset ι} (hs : Convex 𝕜 s)
    (hF : ∀ i ∈ t, ConvexOn 𝕜 s (F i)) : ConvexOn 𝕜 s fun x => ∑ i ∈ t, F i x := by
  have h := Finset.sum_induction F (ConvexOn 𝕜 s) (fun _ _ => ConvexOn.add)
    (convexOn_const 0 hs) hF
  rwa [Finset.sum_fn] at h

/-- A finite sum of convex functions on a convex set is strictly convex if, for every
positive mixture of distinct points, at least one summand satisfies Jensen’s inequality strictly. -/
theorem _root_.Convex.strictConvexOn_sum {𝕜 E β ι : Type*}
    [Semiring 𝕜] [PartialOrder 𝕜] [AddCommMonoid E]
    [SMul 𝕜 E] [AddCommMonoid β] [PartialOrder β] [IsOrderedCancelAddMonoid β] [DistribSMul 𝕜 β]
    {F : ι → E → β} {s : Set E} {t : Finset ι} (hs : Convex 𝕜 s)
    (hF : ∀ i ∈ t, ConvexOn 𝕜 s (F i))
    (hlt : ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → x ≠ y → ∀ ⦃a b : 𝕜⦄, 0 < a → 0 < b → a + b = 1 →
      ∃ i ∈ t, F i (a • x + b • y) < a • F i x + b • F i y) :
    StrictConvexOn 𝕜 s fun x ↦ ∑ i ∈ t, F i x := by
  refine ⟨hs, fun x hx y hy hne a b ha hb hab ↦ ?_⟩
  rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_lt_sum (fun i hi ↦ (hF i hi).2 hx hy ha.le hb.le hab)
    (hlt hx hy hne ha hb hab)

/-- Summing a strictly convex function over the coordinates of a finite product gives a
strictly convex function on the product domain. -/
theorem _root_.StrictConvexOn.sum_pi {𝕜 E β ι : Type*} [Fintype ι]
    [Semiring 𝕜] [PartialOrder 𝕜] [AddCommMonoid E] [Module 𝕜 E]
    [AddCommMonoid β] [PartialOrder β] [IsOrderedCancelAddMonoid β] [Module 𝕜 β]
    {s : Set E} {φ : E → β} (hφ : StrictConvexOn 𝕜 s φ) :
    StrictConvexOn 𝕜 (univ.pi fun _ : ι ↦ s) fun z ↦ ∑ i, φ (z i) := by
  have hs : Convex 𝕜 (univ.pi fun _ : ι ↦ s) := convex_pi fun _ _ ↦ hφ.1
  refine hs.strictConvexOn_sum (fun j _ ↦ ⟨hs, ?_⟩) ?_
  · exact fun _ hu _ hv _ _ ha hb hab ↦
      hφ.convexOn.2 (mem_univ_pi.mp hu j) (mem_univ_pi.mp hv j) ha hb hab
  · intro u hu v hv hne a b ha hb hab
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    exact ⟨i, Finset.mem_univ _, hφ.2 (mem_univ_pi.mp hu i) (mem_univ_pi.mp hv i) hi ha hb hab⟩

/-- **A pointwise supremum of convex functions is convex.** If the functions `f i` of a nonempty
family are convex on `s` and the family is bounded above at each point of `s`, then
`x ↦ ⨆ i, f i x` is convex on `s`. -/
theorem convexOn_ciSup {𝕜 E β : Type*} {ι : Sort*} [Semiring 𝕜] [PartialOrder 𝕜]
    [AddCommMonoid E] [SMul 𝕜 E] [AddCommMonoid β] [ConditionallyCompleteLattice β]
    [IsOrderedAddMonoid β] [Module 𝕜 β] [PosSMulMono 𝕜 β] [Nonempty ι] {f : ι → E → β} {s : Set E}
    (hf : ∀ i, ConvexOn 𝕜 s (f i)) (hbdd : ∀ x ∈ s, BddAbove (range fun i ↦ f i x)) :
    ConvexOn 𝕜 s fun x ↦ ⨆ i, f i x := by
  refine ⟨(hf (Classical.arbitrary ι)).1, fun x hx y hy a b ha hb hab ↦ ciSup_le fun i ↦ ?_⟩
  refine ((hf i).2 hx hy ha hb hab).trans ?_
  gcongr
  · exact le_ciSup (hbdd x hx) i
  · exact le_ciSup (hbdd y hy) i

/-- The positive part `x ↦ max (x - t) 0` of `x - t` is convex. -/
theorem convexOn_max_sub_zero {𝕜 : Type*} [Ring 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    (t : 𝕜) : ConvexOn 𝕜 univ fun x : 𝕜 ↦ max (x - t) 0 :=
  ((convexOn_id convex_univ).sub (concaveOn_const t convex_univ)).sup
    (convexOn_const 0 convex_univ)

/-- For `l ≤ u`, suppose `F u ≤ F w`, `F t ≤ F w`, and `F` is bounded by `F u` on `[u, t)` and
by `max (F u) (F t)` on `[t, w)`. An affine bound on `[l, u]` and `[w, ∞)` then holds on
`[l, ∞)` if it also holds at `t` or `F t ≤ F u`. -/
theorem le_affine_of_le_outside {K : Type*} [Semiring K] [LinearOrder K]
    [IsStrictOrderedRing K] [ExistsAddOfLE K]
    {F : K → K} {a b l u t w : K}
    (h1 : ∀ s ∈ Ico u t, F s ≤ F u)
    (h2 : ∀ s ∈ Ico t w, F s ≤ max (F u) (F t)) (hu : l ≤ u) (hFuw : F u ≤ F w) (hFtw : F t ≤ F w)
    (hlow : ∀ s, l ≤ s → s ≤ u → F s ≤ a + b * s) (hhigh : ∀ s, w ≤ s → F s ≤ a + b * s)
    (h : F t ≤ F u ∨ F t ≤ a + b * t) (s : K) (hs : l ≤ s) : F s ≤ a + b * s := by
  -- An affine function that is at least `c` at both ends of an interval is at least `c` on it.
  have key {c p q r : K} (hp : c ≤ a + b * p) (hq : c ≤ a + b * q) (hpr : p ≤ r) (hrq : r ≤ q) :
      c ≤ a + b * r := by
    rcases le_total 0 b with hb | hb
    · exact hp.trans (add_le_add_right (mul_le_mul_of_nonneg_left hpr hb) _)
    · exact hq.trans (add_le_add_right (mul_le_mul_of_nonpos_left hrq hb) _)
  rcases le_or_gt s u with hsu | hus
  · exact hlow s hs hsu
  rcases le_or_gt w s with hws | hsw
  · exact hhigh s hws
  have hu' := hlow u hu le_rfl
  have hw' := hhigh w le_rfl
  rcases lt_or_ge s t with hst | hts
  · exact (h1 s ⟨hus.le, hst⟩).trans (key hu' (hFuw.trans hw') hus.le hsw.le)
  · refine (h2 s ⟨hts, hsw⟩).trans (max_le (key hu' (hFuw.trans hw') hus.le hsw.le) ?_)
    rcases h with h | h
    · exact h.trans (key hu' (hFuw.trans hw') hus.le hsw.le)
    · exact key h (hFtw.trans hw') hts hsw.le

end TauCeti
