/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Unbundled.MulRingSeminorm
public import TauCeti.Analysis.Normed.Unbundled.RingSeminorm.Localization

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

The extension is that of the underlying ring seminorm, `RingSeminorm.localization`, for which it
suffices that multiplication by each element of `M` scales the seminorm. For the extension of an
absolute value to a fraction field see `TauCeti.fractionRingAbsoluteValue`.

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

private theorem exists_forall_map_mul_eq (hp : ∀ m ∈ M, p m ≠ 0) :
    ∀ m ∈ M, ∃ c : ℝ, 0 < c ∧ ∀ a, p.toRingSeminorm (m * a) = c * p.toRingSeminorm a :=
  fun m hm ↦ ⟨p m, (apply_nonneg p m).lt_of_ne' (hp m hm), by simp⟩

private theorem localization_toRingSeminorm_mk' (hp : ∀ m ∈ M, p m ≠ 0) (a : R) (m : M) :
    p.toRingSeminorm.localization S (p.exists_forall_map_mul_eq hp) (IsLocalization.mk' S a m) =
      p a / p m := by
  simpa using p.toRingSeminorm.localization_mk' (S := S) (p.exists_forall_map_mul_eq hp)
    (a := a) (m := m) (c := p m) (by simp)

private theorem localization_toRingSeminorm_mul (hp : ∀ m ∈ M, p m ≠ 0) (x y : S) :
    p.toRingSeminorm.localization S (p.exists_forall_map_mul_eq hp) (x * y) =
      p.toRingSeminorm.localization S (p.exists_forall_map_mul_eq hp) x *
        p.toRingSeminorm.localization S (p.exists_forall_map_mul_eq hp) y := by
  obtain ⟨a, m, rfl⟩ := IsLocalization.exists_mk'_eq M x
  obtain ⟨b, n, rfl⟩ := IsLocalization.exists_mk'_eq M y
  simp only [← IsLocalization.mk'_mul, localization_toRingSeminorm_mk' p S hp, Submonoid.coe_mul,
    map_mul, mul_div_mul_comm]

/-- The extension of a multiplicative seminorm `p` on `R` that does not vanish on the submonoid
`M` to the localization `S` of `R` at `M`: the value at `a / m` is `p a / p m`
(`MulRingSeminorm.localization_mk'`). It is the only multiplicative seminorm on `S` restricting
to `p` (`MulRingSeminorm.eq_localization`). -/
noncomputable def localization (hp : ∀ m ∈ M, p m ≠ 0) : MulRingSeminorm S where
  __ := p.toRingSeminorm.localization S (p.exists_forall_map_mul_eq hp)
  map_one' := by
    simpa using p.toRingSeminorm.localization_algebraMap (S := S) (p.exists_forall_map_mul_eq hp) 1
  map_mul' := localization_toRingSeminorm_mul p S hp

/-- The extension of `p` to the localization takes the value `p a / p m` at `a / m`. -/
@[simp]
theorem localization_mk' (hp : ∀ m ∈ M, p m ≠ 0) (a : R) (m : M) :
    p.localization S hp (IsLocalization.mk' S a m) = p a / p m :=
  localization_toRingSeminorm_mk' p S hp a m

/-- The extension of `p` to the localization restricts to `p`. -/
@[simp]
theorem localization_algebraMap (hp : ∀ m ∈ M, p m ≠ 0) (a : R) :
    p.localization S hp (algebraMap R S a) = p a := by
  rw [← IsLocalization.mk'_one (M := M) S, localization_mk']
  simp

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
