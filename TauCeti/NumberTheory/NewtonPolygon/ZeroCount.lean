/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NewtonPolygon.ActiveFace
public import TauCeti.NumberTheory.NewtonPolygon.Entire
public import TauCeti.NumberTheory.NewtonPolygon.Multiplicity
public import TauCeti.NumberTheory.NewtonPolygon.Weierstrass
public import TauCeti.RingTheory.PowerSeries.Weierstrass.ZeroCount
import TauCeti.RingTheory.Valuation.NormNormalization

/-!
# Counting zeros with multiplicity by Newton polygons

Let `K` be an ultrametric normed field whose norm comes from a real additive valuation `v`
with base `b > 1`, so `‖x‖ = b ^ (-v x)` for `x ≠ 0`. Let `f` be a series restricted at `b ^ σ`,
prepared there as `f = u * P` with `u` a unit of the ring of series restricted at `b ^ σ` and `P` a
polynomial. If `K` is complete and `f ≠ 0`, the multiplicity of a zero `a` of `f` in the closed
disc `‖a‖ ≤ b ^ σ`, the order of the good zero `PowerSeries.IsGoodZero f a h`, is the root
multiplicity of `a` in `P` (`PowerSeries.isGoodZero_iff_rootMultiplicity_eq_of_isUnit_mul`). If `P`
has degree at most the degree in which `f` is distinguished, every root of `P` lies in that closed
disc (`TauCeti.PowerSeries.IsDistinguished.norm_le_of_mem_roots_of_isUnit_mul`), so over a complete
algebraically closed `K` the zeros of `f` there number the degree in which `f` is distinguished
(`TauCeti.PowerSeries.IsDistinguished.exists_card_eq_isGoodZero`). Reading the roots of `P` off its Newton polygon turns this into
exact counts with multiplicity on spheres and open discs:

* when the Newton polygon of `f` has a finite face of slope `σ` and `P` splits, the multiplicity
  of the slope `σ` is the number of roots of `P` on the sphere `‖a‖ = b ^ σ`, counted with
  multiplicity (`PowerSeries.newtonSlopeMultiplicity_eq_card_filter_roots_of_isUnit_mul`). Over a
  complete algebraically closed `K` it is therefore the number of zeros of `f` of norm `b ^ σ`,
  counted with multiplicity (`PowerSeries.exists_card_eq_newtonSlopeMultiplicity_isGoodZero`). If
  that face runs from `l` to `j` and `P` splits, then `P` has exactly `l` roots in the open disc
  `‖a‖ < b ^ σ` (`PowerSeries.card_filter_roots_norm_lt_of_isUnit_mul`), so over a complete
  algebraically closed `K` the zeros of `f` there number `l`, counted with multiplicity
  (`PowerSeries.exists_card_eq_isGoodZero_of_isFiniteFace`).

The sphere count also holds in any algebraically closed complete normed field extension `L` (here
`K` itself need not be complete), in
terms of the multiset of zeros of `f` in `L`: the endpoints `l ≤ u` of the face
are the lowest dominant and distinguished degrees of `f` at `b ^ σ`
(`PowerSeries.isLowestDominant_and_isDistinguished_of_isFiniteFace_newtonPolygon`), the slope
multiplicity is the width `u - l` of the face, and there are exactly `u - l` zeros on the sphere
(`TauCeti.PowerSeries.card_filter_zeroMultiset_norm_eq_eq`), giving
`PowerSeries.newtonSlopeMultiplicity_eq_card_filter_zeroMultiset_norm_eq`.

A nonzero entire series has a finite face of every slope, so over a complete algebraically closed
field
the multiplicity of each slope `σ` of its Newton polygon is the number of its zeros of norm
`b ^ σ`, counted with multiplicity
(`PowerSeries.IsEntire.exists_card_eq_newtonSlopeMultiplicity_isGoodZero`, and
`PowerSeries.IsEntire.newtonSlopeMultiplicity_eq_card_filter_zeroMultiset_norm_eq` in an
extension). The slopes of a canonical Weierstrass product `∏' i, (1 - αᵢ⁻¹ X)` are counted in
`TauCeti.NumberTheory.NewtonPolygon.InfiniteProd`, without assuming `K` algebraically closed.
For the Fredholm series `det (1 - T u)` of a compact operator, a zero `a` gives the eigenvalue
`a⁻¹`, so this is the count by which the slopes of the Fredholm polygon describe the valuations of
eigenvalues with their algebraic multiplicities.

## Main results

* `PowerSeries.newtonSlopeMultiplicity_eq_card_filter_roots_of_isUnit_mul`: when the prepared
  polynomial splits, the multiplicity of a slope is the number of its roots on the corresponding
  sphere.
* `PowerSeries.card_filter_roots_norm_lt_of_isUnit_mul`: when the prepared polynomial splits, the
  left endpoint of a finite face is the number of its roots in the corresponding open disc.
* `PowerSeries.exists_card_eq_newtonSlopeMultiplicity_isGoodZero`,
  `PowerSeries.IsEntire.exists_card_eq_newtonSlopeMultiplicity_isGoodZero`: over a complete
  algebraically closed field, the multiplicity of a slope `σ` is the number of zeros of norm
  `b ^ σ`, counted with multiplicity.
* `PowerSeries.exists_card_eq_isGoodZero_of_isFiniteFace`: over a complete algebraically closed
  field, the left endpoint of the finite face of slope `σ` is the number of zeros of norm less than
  `b ^ σ`, counted with multiplicity.
* `PowerSeries.newtonSlopeMultiplicity_eq_card_filter_zeroMultiset_norm_eq`,
  `PowerSeries.IsEntire.newtonSlopeMultiplicity_eq_card_filter_zeroMultiset_norm_eq`: in an
  algebraically closed complete extension, the multiplicity of the slope of a finite face counts
  the zeros on the corresponding sphere.

## References

* S. Bosch, U. Güntzer and R. Remmert, *Non-Archimedean Analysis*, Grundlehren 261, Springer,
  1984, §5.2.
* N. Koblitz, *p-adic Numbers, p-adic Analysis, and Zeta-Functions*, second edition,
  Graduate Texts in Mathematics 58, Springer, 1984, Chapter IV §4.
* M. Lazard, *Les zéros d'une fonction analytique d'une variable sur un corps valué complet*,
  Publications Mathématiques de l'IHÉS 14 (1962), §§1, 3.
-/

public section

open TauCeti

namespace PowerSeries

variable {K : Type*} [NormedField K] [IsUltrametricDist K]
  (v : AddValuation K (WithTop ℝ)) {b : ℝ} (hb : 1 < b)
  (hv : ∀ x ≠ 0, ‖x‖ = b ^ (-(v x).untop₀))
  {f : K⟦X⟧} {σ : ℝ} {j : ℕ} {u : IsRestricted.subring (R := K) (b ^ σ)} {P : Polynomial K}

include hb hv

/-- **Roots in the open disc.** Suppose the Newton polygon of a series `f` has a finite face of
slope `σ` running from `l` to `j`, and `f = u * P` with `u` a unit of the ring of series
restricted at `b ^ σ` and `P` a polynomial which splits. Then `P` has exactly `l` roots of norm
less than `b ^ σ`, counted with multiplicity. -/
theorem card_filter_roots_norm_lt_of_isUnit_mul {l : ℕ}
    (hface : IsFiniteFace (f.newtonPolygon v) σ l j) (hu : IsUnit u)
    (hmul : (u : K⟦X⟧) * (P : K⟦X⟧) = f) (hP : P.Splits) :
    (P.roots.filter fun α ↦ ‖α‖ < b ^ σ).card = l := by
  have hl := (isLowestDominant_and_isDistinguished_of_isFiniteFace_newtonPolygon
    f v hb hv hface).1
  simpa using hl.card_filter_roots_map_norm_lt_eq (L := K)
    (Real.rpow_pos_of_pos (zero_lt_one.trans hb) σ).le hu hmul (by simpa using hP)

/-- **Slope multiplicity and roots on a sphere.** Suppose the Newton polygon of a series `f` has a
finite face of slope `σ`, and `f = u * P` with `u` a unit of the ring of series restricted at
`b ^ σ` and `P` a polynomial which splits. Then the multiplicity of the slope `σ` is the number of
roots of `P` of norm `b ^ σ`, counted with multiplicity. -/
theorem newtonSlopeMultiplicity_eq_card_filter_roots_of_isUnit_mul {l : ℕ}
    (hface : IsFiniteFace (f.newtonPolygon v) σ l j) (hu : IsUnit u)
    (hmul : (u : K⟦X⟧) * (P : K⟦X⟧) = f) (hP : P.Splits) :
    f.newtonSlopeMultiplicity v σ = (P.roots.filter fun α ↦ ‖α‖ = b ^ σ).card := by
  obtain ⟨hl, hd⟩ := isLowestDominant_and_isDistinguished_of_isFiniteFace_newtonPolygon
    f v hb hv hface
  rw [newtonSlopeMultiplicity_eq_of_isFiniteFace hface]
  symm
  simpa using TauCeti.PowerSeries.card_filter_roots_map_norm_eq_eq (L := K) hd hl
    (Real.rpow_pos_of_pos (zero_lt_one.trans hb) σ).le hu hmul (by simpa using hP)

end PowerSeries

namespace PowerSeries

section ZeroMultiset

variable {K : Type*} [NormedField K]
  (v : AddValuation K (WithTop ℝ)) {b : ℝ} (hb : 1 < b)
  (hv : ∀ x ≠ 0, ‖x‖ = b ^ (-(v x).untop₀)) (L : Type*) [NormedField L] [NormedAlgebra K L]
  [CompleteSpace L] [IsAlgClosed L] {f : K⟦X⟧}

include hb hv

/-- **Slope multiplicities count zeros on a sphere.** If the Newton polygon of `f` has a finite
face of slope `σ`, then in any algebraically closed complete normed field extension `L` the
multiplicity of the slope `σ` is the number of zeros of `f` with `‖x‖ = b ^ σ`, counted with
multiplicity. The face itself makes `f` restricted at `b ^ σ`. -/
theorem newtonSlopeMultiplicity_eq_card_filter_zeroMultiset_norm_eq {σ : ℝ} {l u : ℕ}
    (hface : IsFiniteFace (f.newtonPolygon v) σ l u) :
    f.newtonSlopeMultiplicity v σ = ((f.zeroMultiset (b ^ σ) L).filter (‖·‖ = b ^ σ)).card := by
  have : IsUltrametricDist K := v.isUltrametricDist hb.le hv
  obtain ⟨hl, hu⟩ := isLowestDominant_and_isDistinguished_of_isFiniteFace_newtonPolygon f v hb hv
    hface
  rw [newtonSlopeMultiplicity_eq_of_isFiniteFace hface,
    TauCeti.PowerSeries.card_filter_zeroMultiset_norm_eq_eq hu hl
      (Real.rpow_nonneg (zero_le_one.trans hb.le) σ)
      (isRestricted_of_isFiniteFace_newtonPolygon f v hb hv hface)]

/-- **Slope multiplicities of entire series count zeros.** For a nonzero entire series `f` and any
algebraically closed complete normed field extension `L`, the multiplicity of every slope `σ` of
the Newton polygon of `f` is the number of zeros of `f` in `L` with `‖x‖ = b ^ σ`, counted with
multiplicity. For `f = 0` both sides are zero, since the zero multiset of the zero series is empty
by convention. -/
theorem IsEntire.newtonSlopeMultiplicity_eq_card_filter_zeroMultiset_norm_eq (hf : f.IsEntire)
    (σ : ℝ) :
    f.newtonSlopeMultiplicity v σ = ((f.zeroMultiset (b ^ σ) L).filter (‖·‖ = b ^ σ)).card := by
  have : IsUltrametricDist K := v.isUltrametricDist hb.le hv
  rcases eq_or_ne f 0 with rfl | hf0
  · simp
  obtain ⟨l, u, hface⟩ := hf.exists_isFiniteFace_newtonPolygon v hb hv hf0 σ
  exact PowerSeries.newtonSlopeMultiplicity_eq_card_filter_zeroMultiset_norm_eq v hb hv L hface

end ZeroMultiset

end PowerSeries

namespace PowerSeries

variable {K : Type*} [NormedField K]
  (v : AddValuation K (WithTop ℝ)) {b : ℝ} (hb : 1 < b)
  (hv : ∀ x ≠ 0, ‖x‖ = b ^ (-(v x).untop₀))
  {f : K⟦X⟧} {σ : ℝ} {j : ℕ} [CompleteSpace K] [IsAlgClosed K] [DecidableEq K]

include hb hv

/-- **Zeros on a sphere, with multiplicity.** Over a complete algebraically closed field, if the
Newton polygon of a series `f` has a finite face of slope `σ`, the zeros of `f` of norm `b ^ σ`,
counted with multiplicity, form a multiset `Z` with as many elements as the multiplicity of the
slope `σ`: `f` has a good zero of order `Z.count a` at every `a` of norm `b ^ σ`. -/
theorem exists_card_eq_newtonSlopeMultiplicity_isGoodZero {l : ℕ}
    (hface : IsFiniteFace (f.newtonPolygon v) σ l j) :
    ∃ Z : Multiset K, Multiset.card Z = f.newtonSlopeMultiplicity v σ ∧
      (∀ a ∈ Z, ‖a‖ = b ^ σ) ∧ ∀ a, ‖a‖ = b ^ σ → f.IsGoodZero a (Z.count a) := by
  have : IsUltrametricDist K := v.isUltrametricDist hb.le hv
  refine ⟨(f.zeroMultiset (b ^ σ) K).filter (‖·‖ = b ^ σ),
    (newtonSlopeMultiplicity_eq_card_filter_zeroMultiset_norm_eq v hb hv K hface).symm,
    fun a ha ↦ (Multiset.mem_filter.1 ha).2, fun a ha ↦ ?_⟩
  rw [Multiset.count_filter_of_pos (p := (‖·‖ = b ^ σ)) ha]
  exact (isRestricted_of_isFiniteFace_newtonPolygon f v hb hv hface).isGoodZero_count_zeroMultiset
    (isDistinguished_of_isFiniteFace v hb hv hface).ne_zero ha.le

/-- **Zeros in an open disc, with multiplicity.** Over a complete algebraically closed field, if
the Newton polygon of a series `f` has a finite face of slope `σ` from `l` to `j`, the zeros of `f`
of norm less than `b ^ σ`, counted with multiplicity, form a multiset `Z` with exactly `l`
elements: `f` has a good zero of order `Z.count a` at every `a` of norm less than `b ^ σ`. -/
theorem exists_card_eq_isGoodZero_of_isFiniteFace {l : ℕ}
    (hface : IsFiniteFace (f.newtonPolygon v) σ l j) :
    ∃ Z : Multiset K, Multiset.card Z = l ∧ (∀ a ∈ Z, ‖a‖ < b ^ σ) ∧
      ∀ a, ‖a‖ < b ^ σ → f.IsGoodZero a (Z.count a) := by
  have : IsUltrametricDist K := v.isUltrametricDist hb.le hv
  have hfr := isRestricted_of_isFiniteFace_newtonPolygon f v hb hv hface
  have hl := (isLowestDominant_and_isDistinguished_of_isFiniteFace_newtonPolygon f v hb hv hface).1
  refine ⟨(f.zeroMultiset (b ^ σ) K).filter (‖·‖ < b ^ σ),
    hl.card_filter_zeroMultiset_norm_lt_eq (Real.rpow_nonneg (zero_le_one.trans hb.le) σ) hfr,
    fun a ha ↦ (Multiset.mem_filter.1 ha).2, fun a ha ↦ ?_⟩
  rw [Multiset.count_filter_of_pos (p := (‖·‖ < b ^ σ)) ha]
  exact hfr.isGoodZero_count_zeroMultiset hl.ne_zero ha.le

/-- **Zeros of an entire series on a sphere, with multiplicity.** Over a complete algebraically
closed field, for every real `σ` the zeros of a nonzero entire series `f` of norm `b ^ σ`, counted
with multiplicity, form a multiset with as many elements as the multiplicity of the slope `σ` of
the Newton polygon of `f`. -/
theorem IsEntire.exists_card_eq_newtonSlopeMultiplicity_isGoodZero (hf : f.IsEntire)
    (hf0 : f ≠ 0) (σ : ℝ) :
    ∃ Z : Multiset K, Multiset.card Z = f.newtonSlopeMultiplicity v σ ∧
      (∀ a ∈ Z, ‖a‖ = b ^ σ) ∧ ∀ a, ‖a‖ = b ^ σ → f.IsGoodZero a (Z.count a) := by
  have : IsUltrametricDist K := v.isUltrametricDist hb.le hv
  obtain ⟨l, j, hface⟩ := hf.exists_isFiniteFace_newtonPolygon v hb hv hf0 σ
  exact PowerSeries.exists_card_eq_newtonSlopeMultiplicity_isGoodZero v hb hv hface

end PowerSeries
