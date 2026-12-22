/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RingClass.Tower
public import TauCeti.NumberTheory.NumberField.Global.Orders.Quadratic.ConductorChange
import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Values
import TauCeti.NumberTheory.NumberField.Discriminant.RootDiscr
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic

/-!
# Degrees in the tower of ring class fields of a quadratic field

Let `K` be a quadratic field with quadratic character `χ_D`, and write `K[c]` for the ring class
field of the order `O_c = ℤ + c 𝓞 K`. For a prime `ℓ`, the order `O_{c ℓ}` lies in `O_c`, so
`K[c] ⊆ K[c ℓ]`, and the relative Galois group `Gal(K[c ℓ] / K[c])` is the kernel of extension
`Pic O_{c ℓ} → Pic O_c` (`kerMapPicArtinEquiv`). The order of that kernel is known
(`NumberFieldOrder.card_ker_mapPic_intAddMulOrder_mul_relIndex_of_not_dvd`), so with
`u = [O_cˣ : O_{c ℓ}ˣ]`

```text
[K[c ℓ] : K[c]] · u = ℓ - χ_D(ℓ)  if ℓ ∤ c,        [K[c ℓ] : K[c]] · u = ℓ  if ℓ ∣ c.
```

In an imaginary quadratic field the unit index `u` is `1` as soon as `c > 1`, or for every `c` when
`D ≠ -3, -4`. Then a new prime `ℓ` gives a layer of degree `ℓ + 1`, `ℓ - 1` or `ℓ` according as `ℓ`
is inert, split or ramified in `K`, and a repeated prime gives a layer of degree `ℓ`. These are the
degrees of the layers `K[n ℓ] / K[n]` of the tower of ring class fields over which Kolyvagin's
derivative operators are formed. When `D = -3` or `-4` the unit index cannot be dropped at `c = 1`:
in `ℚ(i)` the layer `K[3] / K[1]` has degree `2`, not `3 + 1 = 4`
(`finrank_ringClassField_intAddMulOrder_three_of_discr_eq_neg_four`).

## Main results

* `finrank_ringClassField_intAddMulOrder_mul_mul_relIndex_of_not_dvd` and
  `finrank_ringClassField_intAddMulOrder_mul_mul_relIndex_of_dvd`: the degree of `K[c ℓ] / K[c]`
  times the unit index, in any quadratic field.
* `finrank_ringClassField_intAddMulOrder_mul_of_not_dvd` and
  `finrank_ringClassField_intAddMulOrder_mul_of_dvd`: the degree of `K[c ℓ] / K[c]` in an imaginary
  quadratic field, when the unit index is `1`.

The relative degree formulas hold for any module structure of the upper field over the lower
one. In particular, the degrees do not depend on the choice of embedding.

## References

* D. A. Cox, *Primes of the Form x² + ny²*, §7, Theorem 7.24, and §9, Exercise 9.20.
* B. H. Gross, *Kolyvagin's work on modular elliptic curves*, §3.
-/

public noncomputable section

open NumberField TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.NumberFieldOrder
open TauCeti.Multiquadratic (fundamentalDiscriminantChar
  fundamentalDiscriminantChar_neg_four_three)
open NumberField.QuadraticField (isFundamentalDiscr_discr)

namespace TauCeti.ClassFieldTheory

variable {K : Type} [Field K] [NumberField K]

/-! ### Degrees times the unit index -/

/-- **The degree of a ring class field layer at a new prime.** For a quadratic field `K` with
quadratic character `χ_D`, a conductor `c ≥ 1` and a prime `ℓ ∤ c`,
`[K[c ℓ] : K[c]] · [O_cˣ : O_{c ℓ}ˣ] = ℓ - χ_D(ℓ)`. -/
theorem finrank_ringClassField_intAddMulOrder_mul_mul_relIndex_of_not_dvd
    (hK : Module.finrank ℚ K = 2) (c ℓ : ℕ) [NeZero c] [Fact ℓ.Prime] (hℓc : ¬ ℓ ∣ c)
    [Module (ringClassField (intAddMulOrder K c)) (ringClassField (intAddMulOrder K (c * ℓ)))] :
    (Module.finrank (ringClassField (intAddMulOrder K c))
        (ringClassField (intAddMulOrder K (c * ℓ))) : ℤ) *
        (Units.map ((intAddMulOrder K (c * ℓ)).toRingOfIntegers.val :
          (intAddMulOrder K (c * ℓ)).toRingOfIntegers →* 𝓞 K)).range.relIndex
          (Units.map ((intAddMulOrder K c).toRingOfIntegers.val :
            (intAddMulOrder K c).toRingOfIntegers →* 𝓞 K)).range =
      ℓ - fundamentalDiscriminantChar (NumberField.discr K)
        (@isFundamentalDiscr_discr K _ _ ⟨hK⟩) ℓ := by
  rw [finrank_ringClassField_ringClassField
    (intAddMulOrder_le_intAddMulOrder_of_dvd K (dvd_mul_right c ℓ))]
  exact card_ker_mapPic_intAddMulOrder_mul_relIndex_of_not_dvd hK c ℓ hℓc

/-- **The degree of a ring class field layer at a repeated prime.** For a quadratic field `K`, a
conductor `c ≥ 1` and a prime `ℓ ∣ c`, `[K[c ℓ] : K[c]] · [O_cˣ : O_{c ℓ}ˣ] = ℓ`. -/
theorem finrank_ringClassField_intAddMulOrder_mul_mul_relIndex_of_dvd
    (hK : Module.finrank ℚ K = 2) (c ℓ : ℕ) [NeZero c] [Fact ℓ.Prime] (hℓc : ℓ ∣ c)
    [Module (ringClassField (intAddMulOrder K c)) (ringClassField (intAddMulOrder K (c * ℓ)))] :
    Module.finrank (ringClassField (intAddMulOrder K c))
        (ringClassField (intAddMulOrder K (c * ℓ))) *
        (Units.map ((intAddMulOrder K (c * ℓ)).toRingOfIntegers.val :
          (intAddMulOrder K (c * ℓ)).toRingOfIntegers →* 𝓞 K)).range.relIndex
          (Units.map ((intAddMulOrder K c).toRingOfIntegers.val :
            (intAddMulOrder K c).toRingOfIntegers →* 𝓞 K)).range = ℓ := by
  rw [finrank_ringClassField_ringClassField
    (intAddMulOrder_le_intAddMulOrder_of_dvd K (dvd_mul_right c ℓ))]
  exact card_ker_mapPic_intAddMulOrder_mul_relIndex_of_dvd hK c ℓ hℓc

/-! ### Imaginary quadratic fields with trivial unit index -/

section ImaginaryQuadratic

variable [IsTotallyComplex K]

/-- In an imaginary quadratic field, the unit index `[O_cˣ : O_{c ℓ}ˣ]` is `1` when `c > 1` or
when the discriminant is neither `-4` nor `-3`. -/
private theorem relIndex_range_unitsMap_intAddMulOrder_mul_eq_one (hK : Module.finrank ℚ K = 2)
    (c ℓ : ℕ) [NeZero c] [Fact ℓ.Prime]
    (hu : 1 < c ∨ NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3) :
    (Units.map ((intAddMulOrder K (c * ℓ)).toRingOfIntegers.val :
        (intAddMulOrder K (c * ℓ)).toRingOfIntegers →* 𝓞 K)).range.relIndex
        (Units.map ((intAddMulOrder K c).toRingOfIntegers.val :
          (intAddMulOrder K c).toRingOfIntegers →* 𝓞 K)).range = 1 := by
  rw [relIndex_range_unitsMap_intAddMulOrder_mul hK c ℓ (Fact.out : ℓ.Prime).one_lt]
  rcases hu with hc | ⟨h4, h3⟩
  · simp [hc.ne']
  · simp [h4, h3]

/-- **The degree of a ring class field layer at a new prime, imaginary quadratic case.** For an
imaginary quadratic field `K` of discriminant `D` with quadratic character `χ_D`, a conductor `c`
with `c > 1` or `D ≠ -3, -4`, and a prime `ℓ ∤ c`, `[K[c ℓ] : K[c]] = ℓ - χ_D(ℓ)`: it is `ℓ + 1`,
`ℓ - 1` or `ℓ` according as `ℓ` is inert, split or ramified in `K`. In particular
`[K[ℓ] : K[1]] = ℓ + 1` for `ℓ` inert in `K` when `D ≠ -3, -4`. -/
theorem finrank_ringClassField_intAddMulOrder_mul_of_not_dvd
    (hK : Module.finrank ℚ K = 2) (c ℓ : ℕ) [NeZero c] [Fact ℓ.Prime]
    (hu : 1 < c ∨ NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3) (hℓc : ¬ ℓ ∣ c)
    [Module (ringClassField (intAddMulOrder K c)) (ringClassField (intAddMulOrder K (c * ℓ)))] :
    (Module.finrank (ringClassField (intAddMulOrder K c))
        (ringClassField (intAddMulOrder K (c * ℓ))) : ℤ) =
      ℓ - fundamentalDiscriminantChar (NumberField.discr K)
        (@isFundamentalDiscr_discr K _ _ ⟨hK⟩) ℓ := by
  have h := finrank_ringClassField_intAddMulOrder_mul_mul_relIndex_of_not_dvd hK c ℓ hℓc
  rwa [relIndex_range_unitsMap_intAddMulOrder_mul_eq_one hK c ℓ hu, Nat.cast_one, mul_one] at h

/-- **The degree of a ring class field layer at a repeated prime, imaginary quadratic case.** For
an imaginary quadratic field `K`, a conductor `c` and a prime `ℓ ∣ c`, `[K[c ℓ] : K[c]] = ℓ`. -/
theorem finrank_ringClassField_intAddMulOrder_mul_of_dvd (hK : Module.finrank ℚ K = 2)
    (c ℓ : ℕ) [NeZero c] [Fact ℓ.Prime] (hℓc : ℓ ∣ c)
    [Module (ringClassField (intAddMulOrder K c)) (ringClassField (intAddMulOrder K (c * ℓ)))] :
    Module.finrank (ringClassField (intAddMulOrder K c))
        (ringClassField (intAddMulOrder K (c * ℓ))) = ℓ := by
  have hc : 1 < c :=
    (Fact.out : ℓ.Prime).one_lt.trans_le (Nat.le_of_dvd (Nat.pos_of_neZero c) hℓc)
  have h := finrank_ringClassField_intAddMulOrder_mul_mul_relIndex_of_dvd hK c ℓ hℓc
  rwa [relIndex_range_unitsMap_intAddMulOrder_mul_eq_one hK c ℓ (.inl hc), mul_one] at h

end ImaginaryQuadratic

/-- **The unit index cannot be dropped at conductor one for `D = -4`.** In an imaginary quadratic
field of discriminant `-4`, such as `ℚ(i)`, the layer `K[3] / K[1]` has degree `2`: the prime `3`
is inert, but `[𝓞 Kˣ : O_3ˣ] = 2`, so the degree is `(3 + 1) / 2` rather than `3 + 1`. -/
theorem finrank_ringClassField_intAddMulOrder_three_of_discr_eq_neg_four
    (hD : NumberField.discr K = -4)
    [Module (ringClassField (intAddMulOrder K 1)) (ringClassField (intAddMulOrder K 3))] :
    Module.finrank (ringClassField (intAddMulOrder K 1))
      (ringClassField (intAddMulOrder K 3)) = 2 := by
  -- The discriminant bound forces degree at most two, and the sign forces a complex place.
  have hle : Module.finrank ℚ K ≤ 2 := by
    apply TauCeti.NumberField.finrank_le_two_of_rootDiscr_le_two
    refine (TauCeti.NumberField.rootDiscr_le_sqrt_abs_discr K).trans ?_
    rw [Real.sqrt_le_iff]
    norm_num [hD]
  have hneg : NumberField.discr K < 0 := by rw [hD]; decide
  have hK : Module.finrank ℚ K = 2 := by
    have := InfinitePlace.nrComplexPlaces_eq_one_of_discr_lt_zero hneg (by omega)
    have := InfinitePlace.card_add_two_mul_card_eq_rank K
    omega
  have := IsTotallyComplex.of_discr_lt_zero hneg hK
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h := finrank_ringClassField_intAddMulOrder_mul_mul_relIndex_of_not_dvd hK 1 3 (by norm_num)
  rw [relIndex_range_unitsMap_intAddMulOrder_mul hK 1 3 (by norm_num)] at h
  simp only [hD, ↓reduceIte, Nat.cast_ofNat] at h
  -- Replace `χ_{disc K}` by `χ_{-4}` to evaluate it at `3`.
  generalize @isFundamentalDiscr_discr K _ _ ⟨hK⟩ = hD' at h
  generalize NumberField.discr K = D at hD' hD h
  subst hD
  rw [fundamentalDiscriminantChar_neg_four_three] at h
  -- `h` is about the order of conductor `1 * 3`, which is the order of conductor `3` by
  -- evaluating `1 * 3`.
  have h' : (Module.finrank (ringClassField (intAddMulOrder K 1))
      (ringClassField (intAddMulOrder K 3)) : ℤ) * 2 = 4 := h.trans (by norm_num)
  omega

end TauCeti.ClassFieldTheory
