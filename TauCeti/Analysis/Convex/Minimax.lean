/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Algebra.Order.UpperLower
import TauCeti.Analysis.Convex.EReal
-- Proof-only: separation of a point from a closed convex upper set by positive weights.
import TauCeti.Analysis.Convex.Separation
import TauCeti.Data.EReal.BigOperators
import TauCeti.Topology.Instances.EReal

/-!
# Minimax theorems for convex functions with infinite values

## Concave–convex functions

Let `D` be a convex subset of a real vector space and `K` a nonempty compact convex subset of an
additive commutative monoid `W` with a real scalar action and a topology; no compatibility between
the topology and the algebraic structure of `W` is needed. Let `f : V → W → EReal` be concave in
its first variable on `D`,
and convex and lower semicontinuous in its second variable on `K`, never taking the value `⊥`
on `D × K`. Then the supremum over `D` and the minimum over `K` may be interchanged, and the
minimum is attained:
`∃ y ∈ K, ⨆ x ∈ D, f x y = ⨆ x ∈ D, ⨅ z ∈ K, f x z`.

No topology on `D` and no semicontinuity in the first variable is required, in contrast with
Sion's theorem `Sion.exists_isSaddlePointOn`, and `f` may take the value `⊤`. Concavity and
convexity are only required along segments with positive coefficients. Such minimax theorems
select weights that work simultaneously for a whole family of operators, as in the factorization
theorems of Maurey and Rubio de Francia.

## Finitely many convex functions

If one of the two variables ranges over the weights on a finite set, no topology is needed on the
other one. For finitely many convex functions `g i` with values in `[0, ∞]`, on a convex set `s`,
`⨅ x ∈ s, ⨆ i, g i x = ⨆ w, ⨅ x ∈ s, ∑ i, w i * g i x`, with a supremum over the positive weights of
sum `1`. The weights are positive, so that the products `w i * g i x` keep the infinite values of
`g i`. The set `s` lies in any commutative monoid with an action of `ℝ≥0`, for instance the finite
measures on a measurable space.

## Main results

* `TauCeti.Kneser.exists_iSup₂_eq_iSup₂_iInf₂`: a point of `K` at which the supremum over `D`
  equals the supremum over `D` of the infima over `K`.
* `TauCeti.Kneser.iInf₂_iSup₂_eq_iSup₂_iInf₂`: the minimax equality.
* `TauCeti.iInf₂_iSup_eq_iSup₂_iInf₂_sum_mul`: the minimax equality for finitely many convex
  functions with values in `[0, ∞]`.
* `ConvexOn.iInf₂_max_eq_iSup₂_iInf₂`: the case of two functions, with the weights `a` and `1 - a`
  for `a ∈ (0, 1)`.

## Proof

By compactness of `K` and lower semicontinuity it suffices to find, for finitely many points
`x₁, …, xₙ ∈ D`, a common `y ∈ K` with `f xᵢ y ≤ α`, where `α` is the supremum of the infima,
which we may assume to be finite. The real vectors lying above `(f xᵢ y)ᵢ` for some `y ∈ K` form
a closed convex upper set `U ⊆ ℝⁿ`; closedness uses compactness of `K`. If the constant vector
`α` were not in `U`, a separating functional with nonnegative coefficients, perturbed to have
positive coefficients using lower bounds on `U` (`Convex.exists_pos_weights_of_isUpperSet`), would
give a convex combination `x'` of the `xᵢ` with `⨅ z ∈ K, f x' z > α` by concavity, a contradiction.

For finitely many functions `g i`, the same separation is applied to the closure of the set of
vectors above `(g i x)ᵢ` for some `x ∈ s`, and to a constant vector below the infimum.

## References

* H. Kneser, *Sur un théorème fondamental de la théorie des jeux*, C. R. Acad. Sci. Paris **234**
  (1952), 2418–2420.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II.
  Probabilistic Methods and Operator Theory*, Springer, 2017, 8.2.9, pp. 187–188.
-/

public section

open Set Finset
open scoped ENNReal NNReal

namespace TauCeti

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommMonoid W] [SMul ℝ W]

namespace Kneser

variable [TopologicalSpace W]

variable {D : Set V} {K : Set W} {f : V → W → EReal}

/-- The finite step: finitely many points of `D` have a common point of `K` at which all their
values are at most any real upper bound `r` of the infima over `K`. -/
private theorem exists_forall_le_of_finite {ι : Type*} [Finite ι] (hk : K.Nonempty)
    (hdc : Convex ℝ D) (hkc : Convex ℝ K) (hc : IsCompact K)
    (hb : ∀ x ∈ D, ∀ y ∈ K, f x y ≠ ⊥) (hl : ∀ x ∈ D, LowerSemicontinuousOn (f x) K)
    (hx : ∀ x ∈ D, ∀ z ∈ D, ∀ y ∈ K, ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 →
      a * f x y + b * f z y ≤ f (a • x + b • z) y)
    (hy : ∀ x ∈ D, ∀ y ∈ K, ∀ z ∈ K, ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 →
      f x (a • y + b • z) ≤ a * f x y + b * f x z)
    (x : ι → V) (hxD : ∀ i, x i ∈ D) {r : ℝ} (hr : ∀ x ∈ D, ⨅ z ∈ K, f x z ≤ r) :
    ∃ y ∈ K, ∀ i, f (x i) y ≤ r := by
  classical
  have := Fintype.ofFinite ι
  rcases isEmpty_or_nonempty ι with hι | hι
  · obtain ⟨y, hyK⟩ := hk
    exact ⟨y, hyK, isEmptyElim⟩
  by_contra hcon
  let U := {v : ι → ℝ | ∃ y ∈ K, ∀ i, f (x i) y ≤ v i}
  have hrU : (fun _ ↦ r) ∉ U := by
    rintro ⟨y, hyK, h⟩
    exact hcon ⟨y, hyK, h⟩
  have hup : IsUpperSet U := by
    rintro v v' hvv' ⟨y, hyK, h⟩
    exact ⟨y, hyK, fun i ↦ (h i).trans (EReal.coe_le_coe_iff.2 (hvv' i))⟩
  -- Lower bounds on `U` from the minima of the lower semicontinuous functions on `K`.
  have hmin (i : ι) : ∃ m : ℝ, ∀ y ∈ K, (m : EReal) ≤ f (x i) y :=
    (hl _ (hxD i)).exists_forall_coe_le hc (hb _ (hxD i))
  choose m hm using hmin
  have hmU : m ∈ lowerBounds U := by
    rintro v ⟨y, hyK, h⟩ i
    exact EReal.coe_le_coe_iff.1 ((hm i y hyK).trans (h i))
  obtain ⟨w, hw, c, hcr, hcU⟩ := (hkc.setOf_exists_le fun i ↦ hy _ (hxD i))
    |>.exists_pos_weights_of_isUpperSet (hc.isClosed_setOf_exists_le fun i ↦ hl _ (hxD i)) hup
      ⟨m, hmU⟩ hrU
  simp only [← Finset.sum_mul] at hcr
  set s := ∑ i, w i
  have hs : 0 < s := Finset.sum_pos (fun i _ ↦ hw i) Finset.univ_nonempty
  have hp₀ (i : ι) : 0 < w i / s := div_pos (hw i) hs
  have hp : ∑ i, w i / s = 1 := by rw [← Finset.sum_div, div_self hs.ne']
  set x' := ∑ i, (w i / s) • x i
  have hx' : x' ∈ D := hdc.sum_mem (fun i _ ↦ (hp₀ i).le) hp fun i _ ↦ hxD i
  -- At every point of `K`, concavity bounds the value at `x'` below by `c / s`.
  have hbound (y : W) (hyK : y ∈ K) : ((c / s : ℝ) : EReal) ≤ f x' y := by
    refine le_trans ?_ (sum_coe_mul_le_map_sum_smul hdc
      (fun x₁ h₁ x₂ h₂ a b ↦ hx x₁ h₁ x₂ h₂ y hyK a b) Finset.univ (fun i _ ↦ (hp₀ i).le) hp
      fun i _ ↦ hxD i)
    exact EReal.coe_div_le_sum hw (fun i ↦ hb _ (hxD i) y hyK) fun v hv ↦
      hcU v ⟨y, hyK, fun i ↦ (hv i).le⟩
  have h₁ : ((c / s : ℝ) : EReal) ≤ r := (le_iInf₂ hbound).trans (hr x' hx')
  have h₂ : r < c / s := by
    rw [lt_div_iff₀ hs, mul_comm]
    exact hcr
  exact absurd (EReal.coe_le_coe_iff.1 h₁) (not_le.2 h₂)

/-- **Kneser's minimax theorem** for functions with values in `(-∞, ∞]`. Let `D` be a convex set,
`K` a nonempty compact convex set and `f` concave along segments of `D` in its first variable,
convex along segments of `K` and lower semicontinuous on `K` in its second variable, and never
`⊥` on `D × K`. Then some `y ∈ K` attains `⨆ x ∈ D, f x y = ⨆ x ∈ D, ⨅ z ∈ K, f x z`. -/
theorem exists_iSup₂_eq_iSup₂_iInf₂ (hk : K.Nonempty) (hdc : Convex ℝ D) (hkc : Convex ℝ K)
    (hc : IsCompact K) (hb : ∀ x ∈ D, ∀ y ∈ K, f x y ≠ ⊥)
    (hl : ∀ x ∈ D, LowerSemicontinuousOn (f x) K)
    (hx : ∀ x ∈ D, ∀ z ∈ D, ∀ y ∈ K, ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 →
      a * f x y + b * f z y ≤ f (a • x + b • z) y)
    (hy : ∀ x ∈ D, ∀ y ∈ K, ∀ z ∈ K, ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 →
      f x (a • y + b • z) ≤ a * f x y + b * f x z) :
    ∃ y ∈ K, (⨆ x ∈ D, f x y) = ⨆ x ∈ D, ⨅ z ∈ K, f x z := by
  set α := ⨆ x ∈ D, ⨅ z ∈ K, f x z with hα_def
  suffices h : ∃ y ∈ K, ∀ x ∈ D, f x y ≤ α by
    obtain ⟨y, hyK, h⟩ := h
    exact ⟨y, hyK, le_antisymm (iSup₂_le h) (iSup₂_mono fun x _ ↦ iInf₂_le y hyK)⟩
  obtain ⟨y₀, hy₀⟩ := hk
  rcases eq_or_ne α ⊤ with hα | hα
  · exact ⟨y₀, hy₀, fun x _ ↦ hα ▸ le_top⟩
  rcases D.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨y₀, hy₀, by simp⟩
  have hαbot : α ≠ ⊥ := by
    obtain ⟨m, hm⟩ := (hl x₀ hx₀).exists_forall_coe_le hc (hb x₀ hx₀)
    refine ne_bot_of_le_ne_bot (EReal.coe_ne_bot m)
      ((le_iInf₂ (f := fun z (_ : z ∈ K) ↦ f x₀ z) hm).trans ?_)
    exact le_iSup₂ (f := fun x _ ↦ ⨅ z ∈ K, f x z) x₀ hx₀
  obtain ⟨r, hr⟩ : ∃ r : ℝ, (r : EReal) = α := ⟨α.toReal, EReal.coe_toReal hα hαbot⟩
  rw [← hr]
  -- By compactness, it suffices to treat finitely many points of `D` at a time.
  have : CompactSpace K := isCompact_iff_compactSpace.1 hc
  obtain ⟨y, -, hy⟩ := isCompact_univ.inter_iInter_nonempty
    (fun x : D ↦ K.domRestrict (f x) ⁻¹' Iic (r : EReal))
    (fun x ↦ (lowerSemicontinuous_restrict_iff.2 (hl x x.prop)).isClosed_preimage _) fun u ↦ by
      obtain ⟨y, hyK, hy⟩ := exists_forall_le_of_finite ⟨y₀, hy₀⟩ hdc hkc hc hb hl hx hy
        (fun i : u ↦ (i : D).val) (fun i ↦ (i : D).prop)
        fun x hx ↦ (le_iSup₂ (f := fun x _ ↦ ⨅ z ∈ K, f x z) x hx).trans_eq hr.symm
      exact ⟨⟨y, hyK⟩, mem_univ _, mem_iInter₂.2 fun i hi ↦ hy ⟨i, hi⟩⟩
  exact ⟨y, y.prop, fun x hx ↦ mem_iInter.1 hy ⟨x, hx⟩⟩

/-- **Kneser's minimax equality** for functions with values in `(-∞, ∞]`, under the hypotheses of
`TauCeti.Kneser.exists_iSup₂_eq_iSup₂_iInf₂`. -/
theorem iInf₂_iSup₂_eq_iSup₂_iInf₂ (hk : K.Nonempty) (hdc : Convex ℝ D) (hkc : Convex ℝ K)
    (hc : IsCompact K) (hb : ∀ x ∈ D, ∀ y ∈ K, f x y ≠ ⊥)
    (hl : ∀ x ∈ D, LowerSemicontinuousOn (f x) K)
    (hx : ∀ x ∈ D, ∀ z ∈ D, ∀ y ∈ K, ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 →
      a * f x y + b * f z y ≤ f (a • x + b • z) y)
    (hy : ∀ x ∈ D, ∀ y ∈ K, ∀ z ∈ K, ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 →
      f x (a • y + b • z) ≤ a * f x y + b * f x z) :
    (⨅ y ∈ K, ⨆ x ∈ D, f x y) = ⨆ x ∈ D, ⨅ y ∈ K, f x y := by
  obtain ⟨y, hyK, h⟩ := exists_iSup₂_eq_iSup₂_iInf₂ hk hdc hkc hc hb hl hx hy
  exact le_antisymm (h ▸ iInf₂_le y hyK)
    (le_iInf₂ fun y hyK ↦ iSup₂_mono fun x _ ↦ iInf₂_le y hyK)

end Kneser

/-! ### Finitely many convex functions -/

section FiniteFamily

variable {E : Type*} [AddCommMonoid E] [SMul ℝ≥0 E] {s : Set E}

/-- The vectors of real upper bounds for the values `(g i x)ᵢ` at some point `x ∈ s` form a convex
set, if the functions `g i` are convex on `s`. -/
private theorem convex_setOf_exists_le_ofReal {ι : Type*} {g : ι → E → ℝ≥0∞} (hs : Convex ℝ≥0 s)
    (hg : ∀ i, ConvexOn ℝ≥0 s (g i)) :
    Convex ℝ {v : ι → ℝ | 0 ≤ v ∧ ∃ x ∈ s, ∀ i, g i x ≤ ENNReal.ofReal (v i)} := by
  rintro v ⟨hv, x, hx, hxv⟩ v' ⟨hv', y, hy, hyv'⟩ a b ha hb hab
  lift a to ℝ≥0 using ha
  lift b to ℝ≥0 using hb
  have hab' : a + b = 1 := by exact_mod_cast hab
  refine ⟨add_nonneg (smul_nonneg a.coe_nonneg hv) (smul_nonneg b.coe_nonneg hv'), a • x + b • y,
    hs hx hy zero_le zero_le hab', fun i ↦ ?_⟩
  calc g i (a • x + b • y) ≤ a • g i x + b • g i y := (hg i).2 hx hy zero_le zero_le hab'
    _ ≤ a • ENNReal.ofReal (v i) + b • ENNReal.ofReal (v' i) := by
        gcongr
        exacts [hxv i, hyv' i]
    _ = ENNReal.ofReal (a * v i + b * v' i) := by
        rw [ENNReal.ofReal_add (mul_nonneg a.coe_nonneg (hv i)) (mul_nonneg b.coe_nonneg (hv' i)),
          ENNReal.ofReal_mul a.coe_nonneg, ENNReal.ofReal_mul b.coe_nonneg]
        simp [ENNReal.smul_def]

/-- A number below the infimum of the maximum of finitely many convex functions is at most some
convex combination of these functions with positive weights, at every point. -/
private theorem exists_pos_weights_forall_le_sum {ι : Type*} [Fintype ι] [Nonempty ι]
    {g : ι → E → ℝ≥0∞} (hs : Convex ℝ≥0 s) (hg : ∀ i, ConvexOn ℝ≥0 s (g i)) {r : ℝ≥0}
    (hr : r < ⨅ x ∈ s, ⨆ i, g i x) :
    ∃ w : ι → ℝ≥0, (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧ ∀ x ∈ s, (r : ℝ≥0∞) ≤ ∑ i, w i * g i x := by
  set U := {v : ι → ℝ | 0 ≤ v ∧ ∃ x ∈ s, ∀ i, g i x ≤ ENNReal.ofReal (v i)}
  have hU : IsUpperSet U := fun v v' hvv' ⟨hv, x, hx, h⟩ ↦
    ⟨hv.trans hvv', x, hx, fun i ↦ (h i).trans (ENNReal.ofReal_le_ofReal (hvv' i))⟩
  have hUb : BddBelow U := ⟨0, fun v hv ↦ hv.1⟩
  -- The constant vector `r` is not in the closure of `U`, since `r` is below the infimum.
  obtain ⟨r', hrr', hr'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hr
  have hrU : (fun _ ↦ (r : ℝ)) ∉ closure U := fun hmem ↦ by
    have hopen : IsOpen {v : ι → ℝ | ∀ i, v i < r'} := by
      simp only [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun i ↦ isOpen_lt (continuous_apply i) continuous_const
    obtain ⟨v, hvr', -, x, hx, hxv⟩ :=
      mem_closure_iff.1 hmem _ hopen fun _ ↦ by exact_mod_cast hrr'
    refine hr'.not_ge (iInf₂_le_of_le x hx (iSup_le fun i ↦ (hxv i).trans ?_))
    simpa using ENNReal.ofReal_le_ofReal (hvr' i).le
  obtain ⟨w, hw, c, hcr, hcU⟩ := (convex_setOf_exists_le_ofReal hs hg).closure
    |>.exists_pos_weights_of_isUpperSet isClosed_closure hU.closure hUb.closure hrU
  -- Normalize the weights.
  set S := ∑ i, w i
  have hS : 0 < S := Finset.sum_pos (fun i _ ↦ hw i) Finset.univ_nonempty
  have hwS (i : ι) : 0 < w i / S := div_pos (hw i) hS
  refine ⟨fun i ↦ (w i / S).toNNReal, fun i ↦ Real.toNNReal_pos.2 (hwS i), ?_, fun x hx ↦ ?_⟩
  · rw [← Real.toNNReal_sum_of_nonneg fun i _ ↦ (hwS i).le, ← Finset.sum_div, div_self hS.ne',
      Real.toNNReal_one]
  by_cases htop : ∃ i, g i x = ∞
  · obtain ⟨i, hi⟩ := htop
    refine le_top.trans_eq (ENNReal.sum_eq_top.2 ⟨i, Finset.mem_univ i, ?_⟩).symm
    rw [hi, ENNReal.mul_top (by simpa using hwS i)]
  push Not at htop
  have hx' := hcU _ (subset_closure ⟨fun i ↦ ENNReal.toReal_nonneg, x, hx, fun i ↦
    (ENNReal.ofReal_toReal (htop i)).ge⟩)
  have hle : (r : ℝ) ≤ ∑ i, w i / S * (g i x).toReal := by
    rw [← Finset.sum_mul] at hcr
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
    rw [le_div_iff₀ hS, mul_comm]
    exact hcr.le.trans hx'
  calc (r : ℝ≥0∞) ≤ ENNReal.ofReal (∑ i, w i / S * (g i x).toReal) := by
        simpa using ENNReal.ofReal_le_ofReal hle
    _ = _ := by
        rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦
          mul_nonneg (hwS i).le ENNReal.toReal_nonneg]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [ENNReal.ofReal_mul (hwS i).le, ENNReal.ofReal_toReal (htop i),
          ENNReal.ofNNReal_toNNReal]

/-- **Minimax theorem for finitely many convex functions.** For finitely many convex functions
`g i` with values in `[0, ∞]` on a convex set `s`, the infimum of their maximum is the supremum,
over the positive weights `w` of sum `1`, of the infimum of `∑ i, w i * g i`. No topology is
needed, and the supremum need not be attained at positive weights. -/
theorem iInf₂_iSup_eq_iSup₂_iInf₂_sum_mul {ι : Type*} [Fintype ι] [Nonempty ι]
    {g : ι → E → ℝ≥0∞} (hg : ∀ i, ConvexOn ℝ≥0 s (g i)) :
    ⨅ x ∈ s, ⨆ i, g i x =
      ⨆ w ∈ {w : ι → ℝ≥0 | (∀ i, 0 < w i) ∧ ∑ i, w i = 1}, ⨅ x ∈ s, ∑ i, w i * g i x := by
  have hs : Convex ℝ≥0 s := (hg (Classical.arbitrary ι)).1
  refine le_antisymm (le_of_forall_lt fun c hc ↦ ?_)
    (iSup₂_le fun w hw ↦ iInf₂_mono fun x _ ↦ ?_)
  · obtain ⟨r, hcr, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hc
    obtain ⟨w, hw, hw₁, hle⟩ := exists_pos_weights_forall_le_sum hs hg hr
    exact hcr.trans_le (le_iSup₂_of_le w ⟨hw, hw₁⟩ (le_iInf₂ hle))
  · calc ∑ i, w i * g i x ≤ ∑ i, w i * ⨆ j, g j x := by
          gcongr with i
          exact le_iSup (fun j ↦ g j x) i
      _ = ⨆ j, g j x := by
          rw [← Finset.sum_mul, ← ENNReal.ofNNReal_finsetSum, hw.2, ENNReal.coe_one, one_mul]

/-- **Minimax theorem for two convex functions.** For two convex functions `f` and `g` with values
in `[0, ∞]` on a convex set `s`, the infimum of `max f g` is the supremum over `a ∈ (0, 1)` of the
infimum of `a * f + (1 - a) * g`. -/
theorem _root_.ConvexOn.iInf₂_max_eq_iSup₂_iInf₂ {f g : E → ℝ≥0∞} (hf : ConvexOn ℝ≥0 s f)
    (hg : ConvexOn ℝ≥0 s g) :
    ⨅ x ∈ s, max (f x) (g x) =
      ⨆ a ∈ Ioo (0 : ℝ) 1, ⨅ x ∈ s, ENNReal.ofReal a * f x + ENNReal.ofReal (1 - a) * g x := by
  have h := iInf₂_iSup_eq_iSup₂_iInf₂_sum_mul (s := s) (g := fun b : Bool ↦ cond b f g)
    (Bool.forall_bool.2 ⟨hg, hf⟩)
  simp only [iSup_bool_eq, Bool.cond_true, Bool.cond_false, Fintype.sum_bool] at h
  refine h.trans (le_antisymm (iSup₂_le fun w ⟨hw, hw₁⟩ ↦ ?_) (iSup₂_le fun a ha ↦ ?_))
  · have hw₁' : (w true : ℝ) + w false = 1 := by exact_mod_cast hw₁
    have hpos (b : Bool) : (0 : ℝ) < w b := hw b
    refine le_iSup₂_of_le (w true : ℝ) ⟨hpos true, by linarith [hpos false]⟩ ?_
    rw [← hw₁', add_sub_cancel_left, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
  · refine le_iSup₂_of_le (fun b ↦ cond b a.toNNReal (1 - a).toNNReal) ⟨?_, ?_⟩ le_rfl
    · simpa using ha.symm
    · simp only [Bool.cond_true, Bool.cond_false]
      rw [← Real.toNNReal_add ha.1.le (sub_nonneg.2 ha.2.le)]
      simp

end FiniteFamily

end TauCeti
