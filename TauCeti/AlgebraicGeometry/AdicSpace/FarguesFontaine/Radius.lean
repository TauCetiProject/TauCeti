/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.FarguesFontaine.Window
public import TauCeti.AlgebraicGeometry.AdicSpace.ValuationSpectrum.Fractional.Exponent

import TauCeti.RingTheory.DeltaRing.WittVector

/-!
# The real radius on `𝒴`

At a point `v` of `𝒴 = D(p) ∩ D([ϖ]) ⊆ Spa(𝕎 R, 𝕎 R)` the *radius* is heuristically
`κ(v) = log v([ϖ]) / log v(p)`. The valuation of `v` may have higher rank, so this ratio is not
formed directly. Instead the radius is the fractional exponent
`TauCeti.ValuationSpectrum.fracPowExponent` of `[ϖ]` with respect to `p`: the supremum of the
rational lower bounds `TauCeti.FarguesFontaine.IsRadiusLowerBound`, that is, of the `q` with
`v([ϖ]) ≤ v(p) ^ q`.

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
* `TauCeti.FarguesFontaine.radius_pow` : replacing `ϖ` by `ϖ ^ n` multiplies the radius by `n`.
* `TauCeti.FarguesFontaine.radius_comap_frobenius` : Frobenius multiplies the radius by `p`,
  and `TauCeti.FarguesFontaine.radius_comap_frobenius_iterate` : its `d`-th iterate by `p ^ d`.

## References

* K. S. Kedlaya, *Sheaves, stacks, and shtukas*, lecture notes, Arizona Winter School 2017,
  §3.1.
* P. Scholze and J. Weinstein, *Berkeley lectures on p-adic geometry*, §12.2.
-/

public section

namespace TauCeti.FarguesFontaine

open TauCeti.ValuationSpectrum _root_.WittVector Topology

variable (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R]

/-- The **radius** `κ(v)` of a point `v` of `Spv (𝕎 R)`: the fractional exponent of `[ϖ]` with
respect to `p`, that is, the supremum in `ℝ` of the rational lower radius bounds of `v`. It has its
intended meaning on `𝒴`; elsewhere the supremum may be taken of an unbounded set and is then a junk
value. -/
noncomputable def radius (ϖ : R) (v : Spv (WittVector p R)) : ℝ :=
  fracPowExponent (teichmuller p ϖ) (p : WittVector p R) v

variable {p} {ϖ : R}

/-- The radius is the fractional exponent of `[ϖ]` with respect to `p`. The definition is not
exposed across the module boundary; this equation is how consumers unfold it. -/
theorem radius_eq_fracPowExponent (v : Spv (WittVector p R)) :
    radius p ϖ v = fracPowExponent (teichmuller p ϖ) (p : WittVector p R) v := (rfl)

/-- A rational number strictly below the radius is a lower radius bound. -/
theorem isRadiusLowerBound_of_lt_radius {v : Spv (WittVector p R)} {q : ℚ≥0}
    (h : (q : ℝ) < radius p ϖ v) : IsRadiusLowerBound p ϖ q v :=
  (isRadiusLowerBound_iff_mem_fracPowLE q v).mpr (mem_fracPowLE_of_lt_fracPowExponent h)

/-- A rational upper radius bound is at least the radius. -/
theorem IsRadiusUpperBound.radius_le {v : Spv (WittVector p R)} {q : ℚ≥0}
    (h : IsRadiusUpperBound p ϖ q v) : radius p ϖ v ≤ q :=
  fracPowExponent_le ((isRadiusUpperBound_iff_mem_fracPowGE q v).mp h)

section

variable [TopologicalSpace (WittVector p R)] {v : Spv (WittVector p R)} {q : ℚ≥0}

private theorem vle_one (hv : v ∈ spaY p ϖ) (x : WittVector p R) : v.toValuativeRel.vle x 1 :=
  ((mem_spa_iff _ v).mp ((mem_spaY_iff p ϖ v).mp hv).1).2 _ (Subring.mem_top _)

variable (hI : IsAdic (Ideal.span {(p : WittVector p R), teichmuller p ϖ})) (hv : v ∈ spaY p ϖ)
include hI hv

/-- On `𝒴`, some power of each of `[ϖ]` and `p` is strictly below the other. -/
private theorem exists_pow_vlt :
    (∃ b : ℕ, v.toValuativeRel.vlt (teichmuller p ϖ ^ b) (p : WittVector p R)) ∧
      ∃ b : ℕ, v.toValuativeRel.vlt ((p : WittVector p R) ^ b) (teichmuller p ϖ) := by
  simpa only [pow_one] using exists_pow_vlt_of_mem_spaY hI hv 1

/-- A rational lower radius bound of a point of `𝒴` is at most its radius. -/
theorem IsRadiusLowerBound.le_radius (h : IsRadiusLowerBound p ϖ q v) :
    (q : ℝ) ≤ radius p ϖ v :=
  le_fracPowExponent (vle_one hv _) (exists_pow_vlt hI hv).2
    ((isRadiusLowerBound_iff_mem_fracPowLE q v).mp h)

/-- The radius of a point of `𝒴` is positive. -/
theorem radius_pos : 0 < radius p ϖ v :=
  fracPowExponent_pos (vle_one hv _) (exists_pow_vlt hI hv).1
    (exists_pow_vlt hI hv).2

/-- A rational number strictly above the radius is an upper radius bound. -/
theorem isRadiusUpperBound_of_radius_lt (h : radius p ϖ v < q) : IsRadiusUpperBound p ϖ q v :=
  isRadiusUpperBound_of_not_isRadiusLowerBound fun hq ↦ (hq.le_radius hI hv).not_gt h

/-- A real number lies below the radius exactly when some larger rational is a lower radius
bound. -/
theorem lt_radius_iff {a : ℝ} :
    a < radius p ϖ v ↔ ∃ q : ℚ≥0, a < q ∧ IsRadiusLowerBound p ϖ q v := by
  simp only [isRadiusLowerBound_iff_mem_fracPowLE]
  exact lt_fracPowExponent_iff (vle_one hv _) (exists_pow_vlt hI hv).2

/-- A real number lies above the radius exactly when some smaller rational is an upper radius
bound. -/
theorem radius_lt_iff {b : ℝ} :
    radius p ϖ v < b ↔ ∃ q : ℚ≥0, (q : ℝ) < b ∧ IsRadiusUpperBound p ϖ q v := by
  simp only [isRadiusUpperBound_iff_mem_fracPowGE]
  exact fracPowExponent_lt_iff (exists_pow_vlt hI hv).2

end

variable [TopologicalSpace (WittVector p R)] in
/-- **The radius is continuous on `𝒴`.** -/
theorem continuous_radius (hI : IsAdic (Ideal.span {(p : WittVector p R), teichmuller p ϖ})) :
    Continuous fun v : spaY p ϖ ↦ radius p ϖ v.val :=
  (continuousOn_fracPowExponent _ _).comp_continuous continuous_subtypeVal fun v ↦
    (exists_pow_vlt hI v.prop).2

/-- The radius for `ϖ = 0` is `0`. -/
@[simp]
theorem radius_zero (v : Spv (WittVector p R)) : radius p 0 v = 0 := by
  rw [radius, teichmuller_zero, fracPowExponent_zero_left]

/-- The radius for `ϖ = 1` is `0`. -/
@[simp]
theorem radius_one (v : Spv (WittVector p R)) : radius p 1 v = 0 := by
  rw [radius, map_one, fracPowExponent_one_left]

/-- Replacing `ϖ` by `ϖ ^ n` multiplies the radius by `n`. -/
@[simp]
theorem radius_pow (ϖ : R) (v : Spv (WittVector p R)) (n : ℕ) :
    radius p (ϖ ^ n) v = n * radius p ϖ v := by
  rw [radius, map_pow, fracPowExponent_pow_left, radius]

/-- **Frobenius multiplies the radius by `p`**, over every commutative ring `R`. -/
@[simp]
theorem radius_comap_frobenius (v : Spv (WittVector p R)) :
    radius p ϖ (comap frobenius v) = p * radius p ϖ v := by
  have h : frobenius (teichmuller p ϖ) = teichmuller p ϖ ^ p := by
    rw [← frobenius_wittVector]
    exact DeltaRing.frobenius_apply_of_delta_eq_zero (delta_teichmuller_wittVector ϖ)
  rw [radius, fracPowExponent_comap, map_natCast, h, fracPowExponent_pow_left, radius]

/-- **The `d`-th iterate of Frobenius multiplies the radius by `p ^ d`.** -/
@[simp]
theorem radius_comap_frobenius_iterate (v : Spv (WittVector p R)) (d : ℕ) :
    radius p ϖ ((comap frobenius)^[d] v) = (p : ℝ) ^ d * radius p ϖ v := by
  induction d with
  | zero => simp
  | succ d ih => rw [Function.iterate_succ_apply', radius_comap_frobenius, ih, pow_succ', mul_assoc]

end TauCeti.FarguesFontaine
