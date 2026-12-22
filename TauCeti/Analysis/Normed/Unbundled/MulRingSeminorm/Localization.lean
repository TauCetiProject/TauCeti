/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.RingTheory.Localization.Defs

/-!
# Extending a multiplicative seminorm to a localization

Let `p` be a multiplicative seminorm on a commutative ring `R` and `M` a submonoid of `R` on which
`p` does not vanish. Then `p` extends uniquely to a multiplicative seminorm
`MulRingSeminorm.localization p S hp` on the localization `S` of `R` at `M`, with value
`p a / p m` at `a / m`. Conversely, every multiplicative seminorm on `S` is nonzero on the image
of `M`, which consists of units.

Thus the multiplicative seminorms on `S` are exactly those on `R` that do not vanish on `M`. For
the localization `A_f` of the coordinate ring of an affine scheme at one element `f`, this is how
the analytification of the principal open subset `D(f)` sits inside that of `Spec A`.

The multiplicative extension uses Mathlib's `Submonoid.LocalizationMap.lift₀`, as does the
extension of an absolute value to a fraction field, `TauCeti.fractionRingAbsoluteValue`.

## Main definitions and results

* `MulRingSeminorm.localization`: the extension of `p` to the localization.
* `MulRingSeminorm.localization_algebraMap`, `MulRingSeminorm.localization_mk'`: its values.
* `MulRingSeminorm.eq_localization`: uniqueness of the extension.
* `MulRingSeminorm.apply_algebraMap_ne_zero_of_isLocalization`: a multiplicative seminorm on the
  localization does not vanish on the image of `M`.
-/

public section

namespace MulRingSeminorm

variable {R : Type*} [CommRing R] (p : MulRingSeminorm R) {M : Submonoid R}
  (S : Type*) [CommRing S] [Algebra R S] [IsLocalization M S]

/-- The multiplicative extension underlying `MulRingSeminorm.localization`. -/
private noncomputable def localizationHom (hp : ∀ m ∈ M, p m ≠ 0) : S →*₀ ℝ :=
  (IsLocalization.toLocalizationMap M S).lift₀ p.toMonoidWithZeroHom
    fun m ↦ isUnit_iff_ne_zero.mpr (hp m m.property)

private theorem localizationHom_algebraMap (hp : ∀ m ∈ M, p m ≠ 0) (a : R) :
    localizationHom p S hp (algebraMap R S a) = p a :=
  Submonoid.LocalizationMap.lift_eq _ _ a

private theorem localizationHom_mul_denominator (hp : ∀ m ∈ M, p m ≠ 0) {x : S} {a d : R}
    (h : x * algebraMap R S d = algebraMap R S a) :
    localizationHom p S hp x * p d = p a := by
  rw [← localizationHom_algebraMap p S hp d, ← map_mul, h, localizationHom_algebraMap]

/-- The extension of a multiplicative seminorm `p` on `R` that does not vanish on the submonoid
`M` to the localization `S` of `R` at `M`: the value at `a / m` is `p a / p m`
(`MulRingSeminorm.localization_mk'`). It is the only multiplicative seminorm on `S` restricting
to `p` (`MulRingSeminorm.eq_localization`). -/
noncomputable def localization (hp : ∀ m ∈ M, p m ≠ 0) : MulRingSeminorm S where
  toFun := localizationHom p S hp
  map_zero' := map_zero _
  add_le' x y := by
    obtain ⟨a, b, d, hx, hy⟩ := IsLocalization.surj₂ M S x y
    have hd : 0 < p d := (apply_nonneg p _).lt_of_ne' (hp d d.property)
    have hxy : (x + y) * algebraMap R S d = algebraMap R S (a + b) := by
      rw [add_mul, hx, hy, map_add]
    apply (mul_le_mul_iff_left₀ hd).mp
    rw [localizationHom_mul_denominator p S hp hxy, add_mul,
      localizationHom_mul_denominator p S hp hx, localizationHom_mul_denominator p S hp hy]
    exact map_add_le_add p a b
  neg' x := by
    obtain ⟨⟨a, d⟩, hx⟩ := IsLocalization.surj M x
    have hnx : -x * algebraMap R S d = algebraMap R S (-a) := by
      rw [neg_mul, hx, map_neg]
    apply mul_right_cancel₀ (hp d d.property)
    rw [localizationHom_mul_denominator p S hp hnx, localizationHom_mul_denominator p S hp hx,
      map_neg_eq_map]
  map_one' := map_one _
  map_mul' := map_mul _

/-- The extension of `p` to the localization restricts to `p`. -/
@[simp]
theorem localization_algebraMap (hp : ∀ m ∈ M, p m ≠ 0) (a : R) :
    p.localization S hp (algebraMap R S a) = p a :=
  localizationHom_algebraMap p S hp a

/-- The extension of `p` to the localization takes the value `p a / p m` at `a / m`. -/
@[simp]
theorem localization_mk' (hp : ∀ m ∈ M, p m ≠ 0) (a : R) (m : M) :
    p.localization S hp (IsLocalization.mk' S a m) = p a / p m := by
  rw [eq_div_iff (hp m m.property), ← localization_algebraMap p S hp m, ← map_mul,
    IsLocalization.mk'_spec, localization_algebraMap]

/-- A multiplicative seminorm on the localization is determined by its restriction to `R`: it is
the extension `MulRingSeminorm.localization` of that restriction. -/
theorem eq_localization (hp : ∀ m ∈ M, p m ≠ 0) {q : MulRingSeminorm S}
    (hq : ∀ a, q (algebraMap R S a) = p a) : q = p.localization S hp := by
  ext x
  obtain ⟨⟨a, m⟩, rfl⟩ := IsLocalization.mk'_surjective M x
  rw [localization_mk', eq_div_iff (hp m m.property), ← hq, ← hq, ← map_mul,
    IsLocalization.mk'_spec]

variable {S} in
/-- A multiplicative seminorm on the localization of `R` at `M` does not vanish on the image of
`M`, since that image consists of units. -/
theorem apply_algebraMap_ne_zero_of_isLocalization (q : MulRingSeminorm S) {m : R} (hm : m ∈ M) :
    q (algebraMap R S m) ≠ 0 :=
  ((IsLocalization.map_units S ⟨m, hm⟩).map q.toMonoidWithZeroHom).ne_zero

end MulRingSeminorm
