/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Analysis.Normed.Order.UpperLower
import Mathlib.Topology.Algebra.Order.UpperLower
import TauCeti.Analysis.Convex.EReal
-- Proof-only: separation of a point from a closed convex upper set by positive weights.
import TauCeti.Analysis.Convex.Separation
import TauCeti.Data.EReal.BigOperators
import TauCeti.Data.EReal.Operations
import TauCeti.Topology.Instances.EReal

/-!
# Minimax theorems for convex functions with infinite values

## Families of convex functions on a compact set

Let `K` be a nonempty compact convex subset of an additive commutative monoid `W` with a real scalar
action and a topology; no compatibility between the topology and the algebraic structure of `W` is
needed.

**Ky Fan's lemma.** Let `φ i : W → EReal`, `i : ι`, be any family of functions that are convex and
lower semicontinuous on `K` and never take the value `⊥` there, and let `b i` be real numbers. If
for every convex combination `∑ i ∈ s, c i * φ i` with positive coefficients the infimum over `K` is
at most `∑ i ∈ s, c i * b i`, then a single `y ∈ K` satisfies `φ i y ≤ b i` for all `i`.

**Kneser's theorem.** Let `D` be a convex subset of a real vector space `V` and let
`f : V → W → EReal` be concave in its first variable on `D`, and convex and lower semicontinuous in
its second variable on `K`, never taking the value `⊥` on `D × K`. Then the supremum over `D` and
the minimum over `K` may be interchanged, and the minimum is attained:
`∃ y ∈ K, ⨆ x ∈ D, f x y = ⨆ x ∈ D, ⨅ z ∈ K, f x z`.

No topology on `D` and no semicontinuity in the first variable is required, in contrast with
Sion's theorem `Sion.exists_isSaddlePointOn`, and the functions may take the value `⊤`. Concavity
and convexity are only required along segments with positive coefficients. Such minimax theorems
select weights that work simultaneously for a whole family of operators, as in the factorization
theorems of Maurey and Rubio de Francia.

## Finitely many convex functions

If one of the two variables ranges over the weights on a finite set, no topology is needed on the
other one. For a finite nonempty family of convex functions `g i` with values in `[0, ∞]`, on a
convex set `s`, `⨅ x ∈ s, ⨆ i, g i x = ⨆ w, ⨅ x ∈ s, ∑ i, w i * g i x`, with a supremum over the
positive weights of sum `1`. The weights are positive, so that the products `w i * g i x` keep the
infinite values of `g i`. The set `s` lies in any commutative monoid with an action of `ℝ≥0`, for
instance the finite measures on a measurable space.

## Main results

* `TauCeti.KyFan.exists_forall_le_of_fintype`: for a finite family of functions, a common point of
  `K` at which every function lies below its prescribed bound. Only the convex combinations in which
  all coefficients are positive have to be tested.
* `TauCeti.KyFan.exists_forall_le`: the same for an arbitrary family. Here the convex combinations
  of all finite subfamilies have to be tested.
* `TauCeti.Kneser.exists_iSup₂_eq_iSup₂_iInf₂`: a point of `K` at which the supremum over `D`
  equals the supremum over `D` of the infima over `K`.
* `TauCeti.Kneser.iInf₂_iSup₂_eq_iSup₂_iInf₂`: the minimax equality.
* `TauCeti.iInf₂_iSup_eq_iSup₂_iInf₂_sum_mul`: the minimax equality for a finite nonempty family of
  convex functions with values in `[0, ∞]`.
* `ConvexOn.iInf₂_max_eq_iSup₂_iInf₂`: the case of two functions, with the weights `a` and `1 - a`
  for `a ∈ (0, 1)`.

## Proof

By compactness of `K` and lower semicontinuity it suffices in Ky Fan's lemma to treat finite
families `φ₁, …, φₙ`. The real vectors lying above `(φᵢ y)ᵢ` for some `y ∈ K` form a closed convex
upper set `U ⊆ ℝⁿ`; closedness uses compactness of `K`. If the vector `(bᵢ)ᵢ` were not in `U`, a
separating functional with nonnegative coefficients, perturbed to have positive coefficients using
lower bounds on `U` (`Convex.exists_pos_weights_of_isUpperSet`), would after normalization give a
convex combination `∑ cᵢ φᵢ` whose infimum over `K` exceeds `∑ cᵢ bᵢ`, a contradiction.

Kneser's theorem is Ky Fan's lemma for the family `f x`, `x ∈ D`, with all bounds equal to the
supremum `α` of the infima, which we may assume to be finite: by concavity a convex combination of
the functions `f xᵢ` lies below `f x'` for the corresponding convex combination `x'` of the `xᵢ`.

For finitely many functions `g i`, the same separation is applied to the closure of the set of
vectors above `(g i x)ᵢ` for some `x ∈ s`, and to a constant vector below the infimum.

## References

* K. Fan, *Minimax theorems*, Proc. Nat. Acad. Sci. U.S.A. **39** (1953), 42–47.
* H. Kneser, *Sur un théorème fondamental de la théorie des jeux*, C. R. Acad. Sci. Paris **234**
  (1952), 2418–2420.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II.
  Probabilistic Methods and Operator Theory*, Springer, 2017, 8.2.9, pp. 187–188.
-/

public section

open Set Finset
open scoped ENNReal NNReal

namespace TauCeti

variable {W : Type*} [AddCommMonoid W] [SMul ℝ W] [TopologicalSpace W] {K : Set W}

namespace KyFan

/-- **Ky Fan's lemma for finite families** of functions with values in `(-∞, ∞]`. Let `K` be a
nonempty compact convex set and `φ i` a finite family of functions, each convex along segments of
`K`, lower semicontinuous on `K` and never `⊥` on `K`. If the infimum over `K` of every convex
combination `∑ i, c i * φ i` with `c i > 0` for all `i` is at most `∑ i, c i * b i`, then some
`y ∈ K` satisfies `φ i y ≤ b i` for every `i`. Compared with `TauCeti.KyFan.exists_forall_le`, the
convex combinations in which some coefficients vanish need not be tested. -/
theorem exists_forall_le_of_fintype {ι : Type*} [Fintype ι] {φ : ι → W → EReal} {b : ι → ℝ}
    (hk : K.Nonempty) (hkc : Convex ℝ K) (hc : IsCompact K) (hb : ∀ i, ∀ y ∈ K, φ i y ≠ ⊥)
    (hl : ∀ i, LowerSemicontinuousOn (φ i) K)
    (hy : ∀ i, ∀ y ∈ K, ∀ z ∈ K, ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 →
      φ i (a • y + b • z) ≤ a * φ i y + b * φ i z)
    (h : ∀ c : ι → ℝ, (∀ i, 0 < c i) → ∑ i, c i = 1 →
      ⨅ y ∈ K, ∑ i, (c i : EReal) * φ i y ≤ ((∑ i, c i * b i : ℝ) : EReal)) :
    ∃ y ∈ K, ∀ i, φ i y ≤ b i := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · obtain ⟨y, hyK⟩ := hk
    exact ⟨y, hyK, isEmptyElim⟩
  by_contra hcon
  let U := {v : ι → ℝ | ∃ y ∈ K, ∀ i, φ i y ≤ v i}
  have hbU : b ∉ U := by
    rintro ⟨y, hyK, h⟩
    exact hcon ⟨y, hyK, h⟩
  have hup : IsUpperSet U := by
    rintro v v' hvv' ⟨y, hyK, h⟩
    exact ⟨y, hyK, fun i ↦ (h i).trans (EReal.coe_le_coe_iff.2 (hvv' i))⟩
  -- Lower bounds on `U` from the minima of the lower semicontinuous functions on `K`.
  have hmin (i : ι) : ∃ m : ℝ, ∀ y ∈ K, (m : EReal) ≤ φ i y := (hl i).exists_forall_coe_le hc (hb i)
  choose m hm using hmin
  have hmU : m ∈ lowerBounds U := by
    rintro v ⟨y, hyK, h⟩ i
    exact EReal.coe_le_coe_iff.1 ((hm i y hyK).trans (h i))
  obtain ⟨w, hw, c, hcb, hcU⟩ := (hkc.setOf_exists_le hy).exists_pos_weights_of_isUpperSet
    (hc.isClosed_setOf_exists_le hl) hup ⟨m, hmU⟩ hbU
  set s := ∑ i, w i
  have hs : 0 < s := Finset.sum_pos (fun i _ ↦ hw i) Finset.univ_nonempty
  -- At every point of `K`, the normalized weighted sum is at least `c / s`.
  have hbound (y : W) (hyK : y ∈ K) :
      ((c / s : ℝ) : EReal) ≤ ∑ i, ((w i / s : ℝ) : EReal) * φ i y :=
    EReal.coe_div_le_sum hw (fun i ↦ hb i y hyK) fun v hv ↦ hcU v ⟨y, hyK, fun i ↦ (hv i).le⟩
  have h₁ := EReal.coe_le_coe_iff.1 ((le_iInf₂ hbound).trans
    (h (fun i ↦ w i / s) (fun i ↦ div_pos (hw i) hs) (by rw [← Finset.sum_div, div_self hs.ne'])))
  simp only [div_mul_eq_mul_div, ← Finset.sum_div] at h₁
  exact h₁.not_gt (div_lt_div_of_pos_right hcb hs)

/-- **Ky Fan's lemma** for functions with values in `(-∞, ∞]`. Let `K` be a nonempty compact convex
set and `φ i` a family of functions, each convex along segments of `K`, lower semicontinuous on `K`
and never `⊥` on `K`. If the infimum over `K` of every convex combination `∑ i ∈ s, c i * φ i` with
positive coefficients is at most `∑ i ∈ s, c i * b i`, then some `y ∈ K` satisfies `φ i y ≤ b i` for
every `i`. -/
theorem exists_forall_le {ι : Type*} {φ : ι → W → EReal} {b : ι → ℝ} (hk : K.Nonempty)
    (hkc : Convex ℝ K) (hc : IsCompact K) (hb : ∀ i, ∀ y ∈ K, φ i y ≠ ⊥)
    (hl : ∀ i, LowerSemicontinuousOn (φ i) K)
    (hy : ∀ i, ∀ y ∈ K, ∀ z ∈ K, ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 →
      φ i (a • y + b • z) ≤ a * φ i y + b * φ i z)
    (h : ∀ (s : Finset ι) (c : ι → ℝ), (∀ i ∈ s, 0 < c i) → ∑ i ∈ s, c i = 1 →
      ⨅ y ∈ K, ∑ i ∈ s, (c i : EReal) * φ i y ≤ ((∑ i ∈ s, c i * b i : ℝ) : EReal)) :
    ∃ y ∈ K, ∀ i, φ i y ≤ b i := by
  classical
  -- By compactness, it suffices to treat finitely many indices at a time.
  have : CompactSpace K := isCompact_iff_compactSpace.1 hc
  obtain ⟨y, -, hy⟩ := isCompact_univ.inter_iInter_nonempty
    (fun i : ι ↦ K.domRestrict (φ i) ⁻¹' Iic (b i : EReal))
    (fun i ↦ (lowerSemicontinuous_restrict_iff.2 (hl i)).isClosed_preimage _) fun u ↦ by
      obtain ⟨y, hyK, hy⟩ := exists_forall_le_of_fintype (ι := u) (φ := fun i ↦ φ i)
        (b := fun i ↦ b i) hk hkc hc (fun i ↦ hb i) (fun i ↦ hl i) (fun i ↦ hy i) fun c hc₀ hc₁ ↦ by
          -- Extend the coefficients by zero to the whole index type.
          let c' : ι → ℝ := fun i ↦ if hi : i ∈ u then c ⟨i, hi⟩ else 0
          have hc' (i : u) : c' i = c i := by simp [c']
          have := h u c' (fun i hi ↦ by simpa [c', hi] using hc₀ ⟨i, hi⟩)
            (by rw [← Finset.sum_coe_sort]; simpa only [hc'] using hc₁)
          rw [← Finset.sum_coe_sort u fun i ↦ c' i * b i] at this
          simp only [← Finset.sum_coe_sort u, hc'] at this
          exact this
      exact ⟨⟨y, hyK⟩, mem_univ _, mem_iInter₂.2 fun i hi ↦ hy ⟨i, hi⟩⟩
  exact ⟨y, y.prop, fun i ↦ mem_iInter.1 hy i⟩

end KyFan

namespace Kneser

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {D : Set V} {f : V → W → EReal}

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
  obtain ⟨y, hyK, h⟩ := KyFan.exists_forall_le (φ := fun x : D ↦ f x) (b := fun _ ↦ r) ⟨y₀, hy₀⟩ hkc
    hc (fun x ↦ hb x x.prop) (fun x ↦ hl x x.prop) (fun x ↦ hy x x.prop) fun s c hc₀ hc₁ ↦ by
      -- By concavity, the convex combination of the functions `f x` lies below `f x'`.
      have hx' : ∑ x ∈ s, c x • (x : V) ∈ D :=
        hdc.sum_mem (fun i hi ↦ (hc₀ i hi).le) hc₁ fun i _ ↦ i.prop
      rw [← Finset.sum_mul, hc₁, one_mul, hr]
      refine (iInf₂_mono fun y hyK ↦ ?_).trans
        (le_iSup₂ (f := fun x _ ↦ ⨅ z ∈ K, f x z) _ hx')
      exact sum_coe_mul_le_map_sum_smul hdc (fun x₁ h₁ x₂ h₂ a b ↦ hx x₁ h₁ x₂ h₂ y hyK a b) s
        (fun i hi ↦ (hc₀ i hi).le) hc₁ fun i _ ↦ i.prop
  exact ⟨y, hyK, fun x hx ↦ h ⟨x, hx⟩⟩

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

/-- A number below the infimum of the maximum of a finite nonempty family of convex functions is at
most some convex combination of these functions with positive weights, at every point. -/
private theorem exists_pos_weights_forall_le_sum {ι : Type*} [Fintype ι] [Nonempty ι]
    {g : ι → E → ℝ≥0∞} (hg : ∀ i, ConvexOn ℝ≥0 s (g i)) {r : ℝ≥0} (hr : r < ⨅ x ∈ s, ⨆ i, g i x) :
    ∃ w : ι → ℝ≥0, (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧ ∀ x ∈ s, (r : ℝ≥0∞) ≤ ∑ i, w i * g i x := by
  set U := {v : ι → ℝ | 0 ≤ v ∧ ∃ x ∈ s, ∀ i, g i x ≤ ENNReal.ofReal (v i)}
  have hU : IsUpperSet U := fun v v' hvv' ⟨hv, x, hx, h⟩ ↦
    ⟨hv.trans hvv', x, hx, fun i ↦ (h i).trans (ENNReal.ofReal_le_ofReal (hvv' i))⟩
  have hUb : BddBelow U := ⟨0, fun v hv ↦ hv.1⟩
  -- The constant vector `r` is not in the closure of `U`, since `r` is below the infimum.
  obtain ⟨r', hrr', hr'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hr
  have hrU : (fun _ ↦ (r : ℝ)) ∉ closure U := fun hmem ↦ by
    obtain ⟨-, x, hx, hxr'⟩ := interior_subset <|
      hU.mem_interior_of_forall_lt hmem (y := fun _ ↦ (r' : ℝ)) fun _ ↦ by exact_mod_cast hrr'
    refine hr'.not_ge (iInf₂_le_of_le x hx (iSup_le fun i ↦ ?_))
    simpa using hxr' i
  obtain ⟨w, hw, c, hcr, hcU⟩ := (convex_setOf_exists_le_ofReal hg).closure
    |>.exists_pos_weights_of_isUpperSet isClosed_closure hU.closure hUb.closure hrU
  -- Normalize the weights.
  set S := ∑ i, w i
  have hS : 0 < S := Finset.sum_pos (fun i _ ↦ hw i) Finset.univ_nonempty
  have hwS (i : ι) : 0 < w i / S := div_pos (hw i) hS
  refine ⟨fun i ↦ (w i / S).toNNReal, fun i ↦ Real.toNNReal_pos.2 (hwS i), ?_, fun x hx ↦ ?_⟩
  · rw [← Real.toNNReal_sum_of_nonneg fun i _ ↦ (hwS i).le, ← Finset.sum_div, div_self hS.ne',
      Real.toNNReal_one]
  -- The bound `c` for real vectors above `g · x` passes to the normalized sum in `EReal`.
  have hsum := EReal.coe_div_le_sum hw (c := c) (a := fun i ↦ (g i x : EReal))
    (fun i ↦ EReal.coe_ennreal_ne_bot _) fun v hv ↦ by
      have hv' (i : ι) := EReal.coe_ennreal_eq_coe_iff.1 (hv i)
      exact hcU v (subset_closure ⟨fun i ↦ (hv' i).1, x, hx, fun i ↦ (hv' i).2.le⟩)
  have hrS : (r : ℝ) ≤ c / S := by
    rw [le_div_iff₀ hS, mul_comm, Finset.sum_mul]
    exact hcr.le
  have hcoe : ((∑ i, ((w i / S).toNNReal : ℝ≥0∞) * g i x : ℝ≥0∞) : EReal) =
      ∑ i, ((w i / S : ℝ) : EReal) * g i x := by
    rw [EReal.coe_ennreal_finsetSum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [EReal.coe_ennreal_mul, ENNReal.ofNNReal_toNNReal, EReal.coe_ennreal_ofReal,
      max_eq_left (hwS i).le]
  rw [← EReal.coe_ennreal_le_coe_ennreal_iff, hcoe, EReal.coe_nnreal_eq_coe_real]
  exact (EReal.coe_le_coe_iff.2 hrS).trans hsum

/-- **Minimax theorem for finitely many convex functions.** For a finite nonempty family of convex
functions `g i` with values in `[0, ∞]` on a convex set `s`, the infimum of their maximum is the
supremum, over the positive weights `w` of sum `1`, of the infimum of `∑ i, w i * g i`. No topology
is needed, and the supremum need not be attained at positive weights. -/
theorem iInf₂_iSup_eq_iSup₂_iInf₂_sum_mul {ι : Type*} [Fintype ι] [Nonempty ι]
    {g : ι → E → ℝ≥0∞} (hg : ∀ i, ConvexOn ℝ≥0 s (g i)) :
    ⨅ x ∈ s, ⨆ i, g i x =
      ⨆ w ∈ {w : ι → ℝ≥0 | (∀ i, 0 < w i) ∧ ∑ i, w i = 1}, ⨅ x ∈ s, ∑ i, w i * g i x := by
  refine le_antisymm (ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_)
    (iSup₂_le fun w hw ↦ iInf₂_mono fun x _ ↦ ?_)
  · obtain ⟨w, hw, hw₁, hle⟩ := exists_pos_weights_forall_le_sum hg hr
    exact le_iSup₂_of_le w ⟨hw, hw₁⟩ (le_iInf₂ hle)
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
    have hpos (b : Bool) : (0 : ℝ) < w b := NNReal.coe_pos.2 (hw b)
    refine le_iSup₂_of_le (w true : ℝ) ⟨hpos true, by linarith [hpos false]⟩ ?_
    rw [← hw₁', add_sub_cancel_left, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
  · refine le_iSup₂_of_le (fun b ↦ cond b a.toNNReal (1 - a).toNNReal) ⟨?_, ?_⟩ ?_
    · simpa using ha.symm
    · simp only [Bool.cond_true, Bool.cond_false]
      rw [← Real.toNNReal_add ha.1.le (sub_nonneg.2 ha.2.le)]
      simp
    · simp only [Bool.cond_true, Bool.cond_false, ENNReal.ofNNReal_toNNReal, le_refl]

end FiniteFamily

end TauCeti
