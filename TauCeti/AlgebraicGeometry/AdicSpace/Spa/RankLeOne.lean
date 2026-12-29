/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Basic
public import TauCeti.RingTheory.Huber.Basic

import Mathlib.GroupTheory.ArchimedeanDensely
import TauCeti.RingTheory.Valuation.Continuous.TopologicallyNilpotent

/-!
# The points of rank at most one of `Spa(A, A⁺)` form a Hausdorff subspace

The adic spectrum `Spa(A, A⁺)` of a Tate ring `A` is rarely Hausdorff, because a point of rank one
can have points of higher rank in its closure: in the closed unit disc, the points of type (5) lie
in the closure of a point of type (2). Discarding the points of higher rank repairs this. The points
of rank at most one, those whose value group embeds into the positive reals, form a Hausdorff
subspace. In the closed unit disc over an algebraically closed field these are the points of types
(1) to (4) of Wedhorn's Example 7.57, where he notes that this subspace is Hausdorff. They are the
points of the Berkovich disc, but the subspace topology is strictly finer than the Berkovich
topology: for a constant `c` with `0 < |c| < 1` the subset `|T| ≤ |c|` and its complement, the union
of the subsets `|c'| ≤ |T|` over the constants `c'` with `|c| < |c'|`, are both open and nonempty,
while the Berkovich disc is connected.

The separation uses a topologically nilpotent unit `π`, so that `0 < v(π) < 1` at every point `v`.
Let `x ≠ y` be points of rank at most one. Since their valuative relations differ, after swapping
`x` and `y` there are `f` and `g` with `x(f) ≤ x(g)` and `y(g) < y(f)`. As the value group of `y`
is archimedean, some power of the ratio `y(g) / y(f)` drops below `y(π)²`, so

```text
x(π fⁿ) < x(gⁿ)    and    y(gⁿ) < y(π² fⁿ)
```

for some `n`, if `x(g) ≠ 0`. If `x(g) = 0`, then `g` is replaced by a power `πᵏ` with
`y(πᵏ) < y(f)`, which exists because `y` has rank at most one. With `P = π fⁿ` and `Q = gⁿ` this
gives `x(P) < x(Q)` and `y(Q) < y(π P)`, so `x` and `y` lie in the basic opens
`{v : v(P) ≤ v(Q) ≠ 0}` and `{v : v(Q) ≤ v(π P) ≠ 0}`. At a point `v` of both,
`v(P) ≤ v(π P) ≠ 0` forces `1 ≤ v(π)`, so no point with `v(π) < 1` lies in both.
Only the point with the strict inequality uses its rank, but either point may be that one,
so both need rank at most one. This is necessary: the points of type (5) of the closed unit disc
cannot be separated from the point of type (2) in whose closure they lie.

## Main results

* `TauCeti.ValuationSpectrum.exists_lt_and_lt_of_ne`: two distinct points `x` and `y` of `Spv A`
  of rank at most one, with `0 < x(π), y(π) < 1`, satisfy `x(P) < x(Q)` and `y(Q) < y(π P)` for
  some `P` and `Q`.
* `TauCeti.ValuationSpectrum.exists_isOpen_inter_subset_setOf_one_vle_of_ne`: two distinct
  points `x` and `y` of `Spv A` of rank at most one, with `0 < x(π), y(π) < 1`, have open
  neighbourhoods meeting only at points `v` with `1 ≤ v(π)`.
* `TauCeti.ValuationSpectrum.t2Space_spa_isRankLeOne`: if `A` has a topologically nilpotent unit,
  then the points of `Spa(A, A⁺)` of rank at most one form a Hausdorff subspace.

## References

* [T. Wedhorn, *Adic Spaces*][wedhorn_adic] (arXiv:1910.05934v1), Example 7.57.
* V. G. Berkovich, *Spectral theory and analytic geometry over non-Archimedean fields*,
  Mathematical Surveys and Monographs 33, AMS, 1990, Theorem 1.2.1, for the Hausdorff property
  of the Berkovich spectrum.
-/

public section

namespace TauCeti.ValuationSpectrum

variable {A : Type*} [CommRing A]

/-- If `y(g) < y(f)` with `y` of rank at most one, `x(f) ≤ x(g) ≠ 0`, `x(π) < 1` and
`y(π) ≠ 0`, then some `P` and `Q` satisfy `x(P) < x(Q)` and `y(Q) < y(π P)`. -/
private theorem exists_lt_and_lt_of_le_of_ne_zero {π f g : A} {x y : Spv A}
    (hy : @ValuativeRel.IsRankLeOne A _ y.toValuativeRel) (hxπ : x.valuation π < 1)
    (hyπ : y.valuation π ≠ 0) (hfg : x.valuation f ≤ x.valuation g) (hg : x.valuation g ≠ 0)
    (hgf : y.valuation g < y.valuation f) :
    ∃ P Q : A, x.valuation P < x.valuation Q ∧ y.valuation Q < y.valuation (π * P) := by
  let := y.toValuativeRel
  have hf : y.valuation f ≠ 0 := (zero_le.trans_lt hgf).ne'
  -- the value group of `y` is archimedean, so `(y(g) / y(f))ⁿ < y(π)²` for some `n`
  obtain ⟨n, hn⟩ := exists_pow_lt₀ ((div_lt_one₀ (pos_iff_ne_zero.mpr hf)).mpr hgf)
    (Units.mk0 _ (pow_ne_zero 2 hyπ))
  rw [Units.val_mk0, div_pow, div_lt_iff₀ (pow_pos (pos_iff_ne_zero.mpr hf) n)] at hn
  refine ⟨π * f ^ n, g ^ n, ?_, ?_⟩
  · rw [map_mul, map_pow, map_pow]
    calc x.valuation π * x.valuation f ^ n
        ≤ x.valuation π * x.valuation g ^ n := mul_le_mul_right (pow_le_pow_left₀ zero_le hfg n) _
      _ < 1 * x.valuation g ^ n :=
        mul_lt_mul_of_pos_right hxπ (pos_iff_ne_zero.mpr (pow_ne_zero n hg))
      _ = x.valuation g ^ n := one_mul _
  · simpa only [← mul_assoc, ← pow_two, map_mul, map_pow] using hn

/-- The same conclusion when `x(g)` may vanish: a power of `π` then takes the place of `g`. -/
private theorem exists_lt_and_lt_of_le_of_lt {π f g : A} {x y : Spv A}
    (hy : @ValuativeRel.IsRankLeOne A _ y.toValuativeRel) (hxπ₀ : x.valuation π ≠ 0)
    (hxπ : x.valuation π < 1) (hyπ₀ : y.valuation π ≠ 0) (hyπ : y.valuation π < 1)
    (hfg : x.valuation f ≤ x.valuation g) (hgf : y.valuation g < y.valuation f) :
    ∃ P Q : A, x.valuation P < x.valuation Q ∧ y.valuation Q < y.valuation (π * P) := by
  rcases eq_or_ne (x.valuation g) 0 with hg | hg
  · let := y.toValuativeRel
    have hf : y.valuation f ≠ 0 := (zero_le.trans_lt hgf).ne'
    obtain ⟨k, hk⟩ := exists_pow_lt₀ hyπ (Units.mk0 _ hf)
    rw [Units.val_mk0] at hk
    refine exists_lt_and_lt_of_le_of_ne_zero (g := π ^ (k + 1)) hy hxπ hyπ₀
      (hfg.trans (hg ▸ zero_le)) (by rw [map_pow]; exact pow_ne_zero _ hxπ₀) ?_
    rw [map_pow, pow_succ]
    exact (mul_le_of_le_one_right' hyπ.le).trans_lt hk
  · exact exists_lt_and_lt_of_le_of_ne_zero hy hxπ hyπ₀ hfg hg hgf

/-- **Separating distinct points of rank at most one by strict inequalities.** If `x ≠ y` are
points of `Spv A` of rank at most one with `0 < x(π) < 1` and `0 < y(π) < 1`, then some `P` and `Q`
satisfy `x(P) < x(Q)` and `y(Q) < y(π P)`. -/
theorem exists_lt_and_lt_of_ne {π : A} {x y : Spv A} (hxy : x ≠ y)
    (hx : @ValuativeRel.IsRankLeOne A _ x.toValuativeRel)
    (hy : @ValuativeRel.IsRankLeOne A _ y.toValuativeRel)
    (hxπ₀ : x.valuation π ≠ 0) (hxπ : x.valuation π < 1)
    (hyπ₀ : y.valuation π ≠ 0) (hyπ : y.valuation π < 1) :
    ∃ P Q : A, x.valuation P < x.valuation Q ∧ y.valuation Q < y.valuation (π * P) := by
  -- the two valuative relations differ at some pair `(f, g)`
  obtain ⟨f, g, hfg⟩ :
      ∃ f g : A, ¬ (x.valuation f ≤ x.valuation g ↔ y.valuation f ≤ y.valuation g) := by
    by_contra! h
    exact hxy (ext' fun f g ↦ by simpa only [valuation_le_iff] using h f g)
  by_cases hxfg : x.valuation f ≤ x.valuation g
  · exact exists_lt_and_lt_of_le_of_lt hy hxπ₀ hxπ hyπ₀ hyπ hxfg
      (not_le.mp fun h ↦ hfg (iff_of_true hxfg h))
  · obtain ⟨P, Q, hy', hx'⟩ := exists_lt_and_lt_of_le_of_lt hx hyπ₀ hyπ hxπ₀ hxπ
      (of_not_not fun h ↦ hfg (iff_of_false hxfg h)) (not_le.mp hxfg)
    refine ⟨Q, π * P, hx', ?_⟩
    rw [map_mul, map_mul _ π Q]
    exact mul_lt_mul_of_pos_left hy' (pos_iff_ne_zero.mpr hyπ₀)

/-- **Distinct points of rank at most one are separated off the locus `1 ≤ v(π)`.** If `x ≠ y` are
points of `Spv A` of rank at most one with `0 < x(π) < 1` and `0 < y(π) < 1`, then they have open
neighbourhoods `U` and `V` whose intersection contains only points `v` with `1 ≤ v(π)`. In
particular `U` and `V` are disjoint on any set of points at which `π` has value below `1`. -/
theorem exists_isOpen_inter_subset_setOf_one_vle_of_ne {π : A} {x y : Spv A} (hxy : x ≠ y)
    (hx : @ValuativeRel.IsRankLeOne A _ x.toValuativeRel)
    (hy : @ValuativeRel.IsRankLeOne A _ y.toValuativeRel)
    (hxπ₀ : ¬ x.toValuativeRel.vle π 0) (hxπ : x.toValuativeRel.vlt π 1)
    (hyπ₀ : ¬ y.toValuativeRel.vle π 0) (hyπ : y.toValuativeRel.vlt π 1) :
    ∃ U V : Set (Spv A), IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ y ∈ V ∧
      U ∩ V ⊆ {v | v.toValuativeRel.vle 1 π} := by
  rw [← valuation_le_iff, map_zero, nonpos_iff_eq_zero] at hxπ₀ hyπ₀
  rw [← valuation_lt_iff, map_one] at hxπ hyπ
  obtain ⟨P, Q, hP, hQ⟩ := exists_lt_and_lt_of_ne hxy hx hy hxπ₀ hxπ hyπ₀ hyπ
  refine ⟨basicOpen P Q, basicOpen Q (π * P), isOpen_basicOpen _ _, isOpen_basicOpen _ _,
    (mem_basicOpen_iff_valuation _ _ _).mpr ⟨hP.le, (zero_le.trans_lt hP).ne'⟩,
    (mem_basicOpen_iff_valuation _ _ _).mpr ⟨hQ.le, (zero_le.trans_lt hQ).ne'⟩, ?_⟩
  rintro v ⟨hU, hV⟩
  rw [mem_basicOpen_iff_valuation] at hU hV
  -- `v(P) ≤ v(Q) ≤ v(π) v(P)` with `v(P) ≠ 0`
  have hle := hU.1.trans hV.1
  have hne := hV.2
  rw [map_mul] at hle hne
  rw [Set.mem_ofPred_eq, ← valuation_le_iff, map_one]
  exact le_of_mul_le_mul_right ((one_mul _).trans_le hle)
    (pos_iff_ne_zero.mpr (right_ne_zero_of_mul hne))

variable [TopologicalSpace A]

/-- **The points of `Spa(A, A⁺)` of rank at most one form a Hausdorff subspace** when `A` has a
topologically nilpotent unit, as every Tate ring does. For the closed unit disc over an
algebraically closed field this subspace has the points of the Berkovich disc (Wedhorn, Example
7.57) with a strictly finer topology; see the module docstring. -/
theorem t2Space_spa_isRankLeOne {π : A} (hπ : Huber.IsPseudoUniformizer π)
    (Aplus : Subring A) :
    T2Space {x : spa Aplus // @ValuativeRel.IsRankLeOne A _ x.val.toValuativeRel} := by
  -- at every point of `Spa(A, A⁺)`, `0 < v(π) < 1`
  have hπv (v : spa Aplus) : ¬ v.val.toValuativeRel.vle π 0 ∧ v.val.toValuativeRel.vlt π 1 := by
    have hcont := (isContinuous_def v.val).mp ((mem_spa_iff Aplus v.val).mp v.property).1
    rw [← valuation_le_iff, ← valuation_lt_iff, map_zero, map_one, nonpos_iff_eq_zero]
    exact ⟨(hπ.isUnit.map v.val.valuation).ne_zero,
      hcont.lt_one_of_isTopologicallyNilpotent hπ.isTopologicallyNilpotent⟩
  refine ⟨fun x y hxy ↦ ?_⟩
  have hne : x.val.val ≠ y.val.val := fun h ↦ hxy (Subtype.ext (Subtype.ext h))
  obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := exists_isOpen_inter_subset_setOf_one_vle_of_ne hne
    x.property y.property (hπv x.val).1 (hπv x.val).2 (hπv y.val).1 (hπv y.val).2
  have hc := (continuous_subtypeVal (p := (· ∈ spa Aplus))).comp
    (continuous_subtypeVal (p := fun x : spa Aplus ↦
      @ValuativeRel.IsRankLeOne A _ x.val.toValuativeRel))
  refine ⟨_, _, hU.preimage hc, hV.preimage hc, hxU, hyV,
    Set.disjoint_left.mpr fun z hzU hzV ↦ ?_⟩
  exact (hπv z.val).2 (hUV ⟨hzU, hzV⟩)

end TauCeti.ValuationSpectrum
