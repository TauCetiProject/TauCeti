/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Ring.BerkovichSpectrum.ResidueField
public import TauCeti.Analysis.Normed.Ring.WeightedLaurent

import TauCeti.Analysis.Normed.Ring.BerkovichSpectrum.SpectralFormula

/-!
# The Berkovich spectrum of `A((T))_r`

Let `A` be a seminormed commutative ring and `r > 0`. This file studies the Berkovich spectrum of
the ring `A((T))_r = TauCeti.WeightedLaurentCompletion A r` of Laurent series with the weighted
sum norm `‖∑ₙ aₙ Tⁿ‖ = ∑ₙ ‖aₙ‖ rⁿ`.

Every point `y` of `M(A((T))_r)` takes the value `y(Tⁿ) = rⁿ` on the powers of the unit `T`
(`TauCeti.WeightedLaurentCompletion.spectrum_apply_T_zpow`): `y(Tⁿ) ≤ ‖Tⁿ‖ = ‖1‖ rⁿ` for all
`n : ℤ` bounds `y(Tⁿ)` by `rⁿ` after taking powers, and `y(Tⁿ) y(T⁻ⁿ) = 1` forces equality. No
normalization `‖1‖ = 1` is needed. Consequently, when `r ≠ 1`, the completed residue field `ℋ(y)` of
every point contains an element of norm different from `0` and `1`, so its norm is not the trivial
one (`TauCeti.WeightedLaurentCompletion.exists_one_lt_norm_residueField`). For `r = 1/2` this is
the statement that all completed residue fields of Scholze's ring `A((T))_{1/2}` are nondiscrete.

The restriction map `M(A((T))_r) → M(A)` along the structure map `A → A((T))_r` is surjective
(`TauCeti.WeightedLaurentCompletion.comap_C_surjective`). A point `x ∈ M(A)` is the norm of its
completed residue field `ℋ(x)` pulled back along the contractive evaluation `A → ℋ(x)`; this map
induces `A((T))_r → ℋ(x)((T))_r`, the ring `ℋ(x)((T))_r` has `‖1‖ = 1` and therefore a point by
Berkovich's nonemptiness theorem, and every point of `M(ℋ(x)((T))_r)` restricts to the only point
of `M(ℋ(x))`, the norm. Surjectivity on spectra is what makes the single map `A → A((T))_r` a
cover in Scholze's arc-topology on Banach rings, in which a family of maps out of `A` covers when
the spectra of finitely many of its targets jointly surject onto `M(A)`.

## Main results

* `TauCeti.WeightedLaurentCompletion.isBounded_C`,
  `TauCeti.WeightedLaurentCompletion.isBounded_map`: the structure map and the functoriality
  maps are bounded, so they induce continuous maps of Berkovich spectra.
* `TauCeti.WeightedLaurentCompletion.spectrum_apply_T_zpow`,
  `TauCeti.WeightedLaurentCompletion.spectrum_apply_T`: every point of `M(A((T))_r)` takes the
  value `rⁿ` at `Tⁿ`.
* `TauCeti.WeightedLaurentCompletion.exists_one_lt_norm_residueField`: for `r ≠ 1` the completed
  residue field at every point of `M(A((T))_r)` has an element of norm greater than `1`.
* `TauCeti.WeightedLaurentCompletion.comap_C_surjective`: every point of `M(A)` extends to a point
  of `M(A((T))_r)`.

## References

* P. Scholze, *Berkovich motives*, preprint, 2024, Definition 3.1 and Example 3.4,
  <https://people.mpim-bonn.mpg.de/scholze/BerkovichMotives.pdf>.
* V. G. Berkovich, *Spectral theory and analytic geometry over non-Archimedean fields*,
  Mathematical Surveys and Monographs 33, AMS, 1990, Theorem 1.2.1.
-/

public section

namespace TauCeti

namespace WeightedLaurentCompletion

variable {A : Type*} [SeminormedCommRing A] {r : ℝ} [Fact (0 < r)]

variable (A r) in
/-- The structure map `A → A((T))_r` is bounded; it is even an isometry
(`TauCeti.WeightedLaurentCompletion.norm_C`). -/
theorem isBounded_C : (C A r).IsBounded :=
  ⟨1, one_pos, fun a ↦ by simp⟩

/-- The map `A((T))_r → B((T))_r` induced by a contractive ring map `A → B` is bounded; it is even
contractive (`TauCeti.WeightedLaurentCompletion.norm_map_le`). -/
theorem isBounded_map {B : Type*} [SeminormedCommRing B] (g : A →+* B) (hg : ∀ a, ‖g a‖ ≤ ‖a‖) :
    (map (r := r) g hg).IsBounded :=
  ⟨1, one_pos, fun x ↦ by simpa using norm_map_le g hg x⟩

/-- **Values of Berkovich points at the powers of `T`.** Every point `y` of the Berkovich spectrum
of `A((T))_r` satisfies `y(Tⁿ) = rⁿ` for all `n : ℤ`. -/
@[simp]
theorem spectrum_apply_T_zpow (y : Spectrum (WeightedLaurentCompletion A r)) (n : ℤ) :
    y ((T A r ^ n : (WeightedLaurentCompletion A r)ˣ) : WeightedLaurentCompletion A r) = r ^ n := by
  have hr : 0 < r := Fact.out
  -- Upper bound: `y(Tᵐ)ᵏ = y(Tᵐᵏ) ≤ ‖1‖ (rᵐ)ᵏ` for all `k`, which forces `y(Tᵐ) ≤ rᵐ`.
  have hle (m : ℤ) :
      y ((T A r ^ m : (WeightedLaurentCompletion A r)ˣ) : WeightedLaurentCompletion A r) ≤
        r ^ m := by
    by_contra! hlt
    have hrm : 0 < r ^ m := zpow_pos hr m
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ‖(1 : A)‖ ((one_lt_div hrm).2 hlt)
    have hpow : y ((T A r ^ m : (WeightedLaurentCompletion A r)ˣ) :
        WeightedLaurentCompletion A r) ^ k ≤ ‖(1 : A)‖ * (r ^ m) ^ k := by
      rw [← map_pow, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul]
      refine (y.apply_le_norm _).trans_eq ?_
      rw [norm_T_zpow, zpow_mul, zpow_natCast]
    rw [div_pow, lt_div_iff₀ (pow_pos hrm k)] at hk
    exact hk.not_ge hpow
  -- Lower bound: `y(Tⁿ) y(T⁻ⁿ) = y(1) = 1` and `y(T⁻ⁿ) ≤ r⁻ⁿ`.
  have hprod : y ((T A r ^ n : (WeightedLaurentCompletion A r)ˣ) : WeightedLaurentCompletion A r) *
      y ((T A r ^ (-n) : (WeightedLaurentCompletion A r)ˣ) : WeightedLaurentCompletion A r) =
        1 := by
    rw [← map_mul, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one,
      map_one]
  refine (hle n).antisymm ?_
  have h : 1 ≤ y ((T A r ^ n : (WeightedLaurentCompletion A r)ˣ) :
      WeightedLaurentCompletion A r) * r ^ (-n) :=
    hprod ▸ mul_le_mul_of_nonneg_left (hle (-n)) (apply_nonneg y _)
  rwa [zpow_neg, ← div_eq_mul_inv, one_le_div (zpow_pos hr n)] at h

/-- Every point `y` of the Berkovich spectrum of `A((T))_r` satisfies `y(T) = r`. -/
@[simp]
theorem spectrum_apply_T (y : Spectrum (WeightedLaurentCompletion A r)) :
    y (T A r : WeightedLaurentCompletion A r) = r := by
  simpa using spectrum_apply_T_zpow y 1

/-- **The completed residue fields of `A((T))_r` are nondiscrete.** For `r ≠ 1`, the completed
residue field `ℋ(y)` at every point `y` of the Berkovich spectrum of `A((T))_r` contains an element
of norm greater than `1`: the image of `T⁻¹` if `r < 1`, and of `T` if `r > 1`. So its norm is not
the trivial norm, and it is a nontrivially normed field. -/
theorem exists_one_lt_norm_residueField (hr : r ≠ 1)
    (y : Spectrum (WeightedLaurentCompletion A r)) :
    ∃ z : y.toMulRingSeminorm.ResidueField, 1 < ‖z‖ := by
  have hr0 : 0 < r := Fact.out
  rcases hr.lt_or_gt with hr1 | hr1
  · refine ⟨y.toMulRingSeminorm.residueMap ((T A r)⁻¹ : (WeightedLaurentCompletion A r)ˣ), ?_⟩
    simpa using (one_lt_inv₀ hr0).2 hr1
  · refine ⟨y.toMulRingSeminorm.residueMap (T A r : WeightedLaurentCompletion A r), ?_⟩
    simpa using hr1

/-- **`A → A((T))_r` is surjective on Berkovich spectra.** Every point of `M(A)` is the
restriction of a point of `M(A((T))_r)` along the structure map `A → A((T))_r`. -/
theorem comap_C_surjective :
    Function.Surjective (Spectrum.comap (C A r) (isBounded_C A r)) := by
  intro x
  set K := x.toMulRingSeminorm.ResidueField
  set g : A →+* K := x.toMulRingSeminorm.residueMap
  have hg : ∀ a, ‖g a‖ ≤ ‖a‖ := x.norm_residueMap_le
  have h1 : ‖(1 : WeightedLaurentCompletion K r)‖ ≠ 0 := by
    rw [← map_one (C K r), norm_C, norm_one]
    exact one_ne_zero
  obtain ⟨z⟩ := Spectrum.nonempty_iff_norm_one_ne_zero.2 h1
  -- The restriction of `z` to `K` is the only point of `M(K)`, the norm of `K`.
  have hz : Spectrum.comap (C K r) (isBounded_C K r) z = Spectrum.normPoint :=
    Spectrum.eq_normPoint _
  refine ⟨Spectrum.comap (map g hg) (isBounded_map g hg) z, Spectrum.ext fun a ↦ ?_⟩
  have hza := congrArg (fun w : Spectrum K ↦ w (g a)) hz
  simp only [Spectrum.comap_apply, Spectrum.normPoint_apply] at hza
  rw [Spectrum.comap_apply, Spectrum.comap_apply, map_C, hza, MulRingSeminorm.norm_residueMap,
    Spectrum.coe_toMulRingSeminorm]

end WeightedLaurentCompletion

end TauCeti
