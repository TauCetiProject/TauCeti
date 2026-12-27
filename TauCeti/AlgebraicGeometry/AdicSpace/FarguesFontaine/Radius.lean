/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.FarguesFontaine.Window
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Basic.Real.Pointwise

/-!
# The real radius on `𝒴`

At a point `v` of `𝒴 = D(p) ∩ D([ϖ]) ⊆ Spa(𝕎 R, 𝕎 R)` the *radius* is heuristically
`κ(v) = log v([ϖ]) / log v(p)`. The valuation of `v` may have higher rank, so this ratio is not
formed directly. Instead the radius is the real Dedekind cut of the rational lower bounds
`TauCeti.FarguesFontaine.IsRadiusLowerBound`: the supremum of the `q` with `v([ϖ]) ≤ v(p) ^ q`.

A bound `q ≤ κ(v)` in the sense of the valuation gives `q ≤ radius`, and `q < radius` gives back
the bound; in the same way for upper bounds. At points of higher rank the two non-strict notions
can differ, which is why only these implications hold.

## Main definitions

* `TauCeti.FarguesFontaine.radius` : the radius of a point, as a real number.

## Main results

* `TauCeti.FarguesFontaine.radius_pos` : the radius is positive on `𝒴`.
* `TauCeti.FarguesFontaine.lt_radius_iff`, `TauCeti.FarguesFontaine.radius_lt_iff` : strict
  inequalities for the radius are detected by rational bounds.
* `TauCeti.FarguesFontaine.continuous_radius` : the radius is continuous on `𝒴`.
* `TauCeti.FarguesFontaine.radius_comap_frobenius` : Frobenius multiplies the radius by `p`.

## References

* K. S. Kedlaya, *Sheaves, stacks, and shtukas*, lecture notes, Arizona Winter School 2017,
  §3.1.
* P. Scholze and J. Weinstein, *Berkeley lectures on p-adic geometry*, §12.2.
-/

public section

namespace TauCeti.FarguesFontaine

open TauCeti.ValuationSpectrum _root_.WittVector Topology
open scoped Pointwise

variable (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R]

/-- The **radius** `κ(v)` of a point `v` of `Spv (𝕎 R)`: the supremum in `ℝ` of the rational lower
radius bounds of `v`. It has its intended meaning on `𝒴`; elsewhere the supremum may be taken of
an unbounded set and is then a junk value. -/
noncomputable def radius (ϖ : R) (v : Spv (WittVector p R)) : ℝ :=
  sSup ((fun q : ℚ≥0 ↦ (q : ℝ)) '' {q | IsRadiusLowerBound p ϖ q v})

variable {p} {ϖ : R}

private theorem exists_nnratCast_btwn {a b : ℝ} (ha : 0 ≤ a) (h : a < b) :
    ∃ q : ℚ≥0, a < q ∧ (q : ℝ) < b := by
  obtain ⟨r, har, hrb⟩ := exists_rat_btwn h
  have hr : (0 : ℚ) ≤ r := by exact_mod_cast ha.trans har.le
  have hcast : ((r.toNNRat : ℚ≥0) : ℝ) = (r : ℝ) := by
    rw [← Rat.cast_nnratCast, Rat.coe_toNNRat r hr]
  exact ⟨r.toNNRat, hcast ▸ har, hcast ▸ hrb⟩

section

variable [TopologicalSpace (WittVector p R)]

variable (hI : IsAdic (Ideal.span {(p : WittVector p R), teichmuller p ϖ}))
  {v : Spv (WittVector p R)} (hv : v ∈ spaY p ϖ)
include hI hv

private theorem bddAbove_lowerBounds :
    BddAbove ((fun q : ℚ≥0 ↦ (q : ℝ)) '' {q | IsRadiusLowerBound p ϖ q v}) := by
  obtain ⟨n, -, hn⟩ := exists_isRadiusLowerBound_zpow hI hv
  refine ⟨(((p : ℚ≥0) ^ (n + 1) : ℚ≥0) : ℝ), ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  exact NNRat.cast_le.mpr (le_of_not_gt fun h ↦ hq.not_isRadiusUpperBound hI hv h hn)

/-- A rational lower radius bound of a point of `𝒴` is at most its radius. -/
theorem IsRadiusLowerBound.le_radius {q : ℚ≥0} (h : IsRadiusLowerBound p ϖ q v) :
    (q : ℝ) ≤ radius p ϖ v :=
  le_csSup (bddAbove_lowerBounds hI hv) ⟨q, h, rfl⟩

/-- The radius of a point of `𝒴` is positive. -/
theorem radius_pos : 0 < radius p ϖ v := by
  obtain ⟨n, hn, -⟩ := exists_isRadiusLowerBound_zpow hI hv
  have hp : (0 : ℚ≥0) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  exact (NNRat.cast_pos.mpr (zpow_pos hp n)).trans_le (hn.le_radius hI hv)

/-- A rational number strictly below the radius is a lower radius bound. -/
theorem isRadiusLowerBound_of_lt_radius {q : ℚ≥0} (h : (q : ℝ) < radius p ϖ v) :
    IsRadiusLowerBound p ϖ q v := by
  obtain ⟨n, hn, -⟩ := exists_isRadiusLowerBound_zpow hI hv
  obtain ⟨_, ⟨q', hq', rfl⟩, hlt⟩ :=
    exists_lt_of_lt_csSup (Set.Nonempty.image _ ⟨_, hn⟩) h
  exact hq'.of_le ((mem_spaY_iff p ϖ v).mp hv).1 (NNRat.cast_lt.mp hlt).le

/-- A rational upper radius bound of a point of `𝒴` is at least its radius. -/
theorem IsRadiusUpperBound.radius_le {q : ℚ≥0} (h : IsRadiusUpperBound p ϖ q v) :
    radius p ϖ v ≤ q := by
  obtain ⟨n, hn, -⟩ := exists_isRadiusLowerBound_zpow hI hv
  refine csSup_le (Set.Nonempty.image _ ⟨_, hn⟩) ?_
  rintro _ ⟨q', hq', rfl⟩
  exact NNRat.cast_le.mpr (le_of_not_gt fun hlt ↦ hq'.not_isRadiusUpperBound hI hv hlt h)

/-- A rational number strictly above the radius is an upper radius bound. -/
theorem isRadiusUpperBound_of_radius_lt {q : ℚ≥0} (h : radius p ϖ v < q) :
    IsRadiusUpperBound p ϖ q v :=
  isRadiusUpperBound_of_not_isRadiusLowerBound fun hq ↦ (hq.le_radius hI hv).not_gt h

/-- A real number lies below the radius exactly when some larger rational is a lower radius
bound. -/
theorem lt_radius_iff {a : ℝ} :
    a < radius p ϖ v ↔ ∃ q : ℚ≥0, a < q ∧ IsRadiusLowerBound p ϖ q v := by
  refine ⟨fun h ↦ ?_, fun ⟨q, haq, hq⟩ ↦ haq.trans_le (hq.le_radius hI hv)⟩
  obtain ⟨q, haq, hq⟩ := exists_nnratCast_btwn (le_max_right a 0)
    (max_lt h (radius_pos hI hv))
  exact ⟨q, (le_max_left _ _).trans_lt haq, isRadiusLowerBound_of_lt_radius hI hv hq⟩

/-- A real number lies above the radius exactly when some smaller rational is an upper radius
bound. -/
theorem radius_lt_iff {b : ℝ} :
    radius p ϖ v < b ↔ ∃ q : ℚ≥0, (q : ℝ) < b ∧ IsRadiusUpperBound p ϖ q v := by
  refine ⟨fun h ↦ ?_, fun ⟨q, hqb, hq⟩ ↦ (hq.radius_le hI hv).trans_lt hqb⟩
  obtain ⟨q, hq, hqb⟩ := exists_nnratCast_btwn (radius_pos hI hv).le h
  exact ⟨q, hqb, isRadiusUpperBound_of_radius_lt hI hv hq⟩

end

variable [TopologicalSpace (WittVector p R)] in
/-- **The radius is continuous on `𝒴`.** -/
theorem continuous_radius (hI : IsAdic (Ideal.span {(p : WittVector p R), teichmuller p ϖ})) :
    Continuous fun v : spaY p ϖ ↦ radius p ϖ v.val := by
  refine continuous_iff_continuousAt.mpr fun x ↦ tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨q, haq, hq⟩ := exists_nnratCast_btwn (le_max_right a 0)
      (max_lt ha (radius_pos hI x.prop))
    obtain ⟨q', hq', -⟩ := exists_nnratCast_btwn (radius_pos hI x.prop).le (lt_add_one _)
    have hq0 : q ≠ 0 := by
      rintro rfl
      exact (le_max_right a 0).not_gt (by rwa [NNRat.cast_zero] at haq)
    filter_upwards [(isOpen_val_preimage_setOf_isRadiusLowerBound_isRadiusUpperBound hI
      (q' := q') hq0).mem_nhds ⟨x.prop, isRadiusLowerBound_of_lt_radius hI x.prop hq,
        isRadiusUpperBound_of_radius_lt hI x.prop hq'⟩] with y hy
    exact ((le_max_left _ _).trans_lt haq).trans_le (hy.2.1.le_radius hI y.prop)
  · obtain ⟨q', hq', hq'b⟩ := exists_nnratCast_btwn (radius_pos hI x.prop).le hb
    obtain ⟨n, hn, -⟩ := exists_isRadiusLowerBound_zpow hI x.prop
    have hq0 : (p : ℚ≥0) ^ n ≠ 0 :=
      zpow_ne_zero n (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
    filter_upwards [(isOpen_val_preimage_setOf_isRadiusLowerBound_isRadiusUpperBound hI
      (q' := q') hq0).mem_nhds ⟨x.prop, hn,
        isRadiusUpperBound_of_radius_lt hI x.prop hq'⟩] with y hy
    exact (hy.2.2.radius_le hI y.prop).trans_lt hq'b

/-- **Frobenius multiplies the radius by `p`.** -/
theorem radius_comap_frobenius [CharP R p] (v : Spv (WittVector p R)) :
    radius p ϖ (comap frobenius v) = p * radius p ϖ v := by
  have hp : (p : ℚ≥0) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hS : (fun q : ℚ≥0 ↦ (q : ℝ)) '' {q | IsRadiusLowerBound p ϖ q (comap frobenius v)} =
      (p : ℝ) • ((fun q : ℚ≥0 ↦ (q : ℝ)) '' {q | IsRadiusLowerBound p ϖ q v}) := by
    ext x
    simp only [Set.mem_smul_set, Set.mem_image, Set.mem_ofPred_eq,
      isRadiusLowerBound_comap_frobenius_iff, smul_eq_mul]
    constructor
    · rintro ⟨q, hq, rfl⟩
      refine ⟨_, ⟨q / p, hq, rfl⟩, ?_⟩
      rw [NNRat.cast_div, NNRat.cast_natCast, mul_div_cancel₀]
      exact_mod_cast (Fact.out : p.Prime).ne_zero
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      refine ⟨p * q, by rwa [mul_div_cancel_left₀ _ hp], ?_⟩
      rw [NNRat.cast_mul, NNRat.cast_natCast]
  rw [radius, hS, Real.sSup_smul_of_nonneg (Nat.cast_nonneg p), smul_eq_mul, radius]

end TauCeti.FarguesFontaine
