/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.SquareClassGroup.Height
public import TauCeti.LinearAlgebra.QuadraticForm.Witt.Discriminant
import TauCeti.FieldTheory.SquareClassGroup.Multiplicative
import TauCeti.RingTheory.DedekindDomain.ValuationOfNeZero

/-!
# The rank parity of the second residue

Let `R` be a Dedekind domain whose fraction field `K` has `2` invertible, and let `v` be a
height-one prime of `R`, with residue field `κ(v)`. The second residue
`∂_v : W(K) → W(κ(v))` is characterised on diagonal classes by `∂_v⟨π u⟩ = ⟨ū⟩` and
`∂_v⟨u⟩ = 0` for a uniformizer `π` and a `v`-adic unit `u`. So the rank of `∂_v⟨a₁, …, aₙ⟩` is the
number of `i` with `v(aᵢ)` odd, and its parity is the parity of `v(a₁ ⋯ aₙ)`. This file constructs
that parity directly on the Witt ring of `K`, as the additive map

`TauCeti.WittRing.residueParity v : W(K) →+ ZMod 2`, `x ↦ v(d±(x)) mod 2`,

the `v`-adic valuation modulo two of the signed discriminant. The signed discriminant is not
additive on `W(K)`, but its defect is a multiple of the square class of `-1`, which is a unit at
every prime; so the valuation parity of `d±` is additive, and it is invariant under scaling the
discriminant by squares.

This map is the rank parity of `∂_v`. When the residue field `κ(v)` is perfect of characteristic
two, as at the dyadic prime of `ℤ_2`, its symmetric Witt group is `ℤ/2`, detected by the rank
parity, so `residueParity v` is then the second residue itself, read in that coordinate. In odd
residue characteristic `W(κ(v))` has order four for a finite residue field, and `residueParity v`
only records the rank parity of `∂_v`.

## Main definitions

* `TauCeti.WittRing.residueParity v`: the valuation parity at `v` of the signed discriminant, as
  an additive map `W(K) →+ ZMod 2`.

## Main results

* `TauCeti.WittRing.residueParity_eq_one_iff` and `TauCeti.WittRing.residueParity_eq_zero_iff`:
  the value is `1` exactly when `v` lies in the odd support of `d±(x)`.
* `TauCeti.WittRing.residueParity_wittClass_mk_rankOne` and
  `TauCeti.WittRing.residueParity_oneFoldPfisterClass`: on `⟨a⟩` and on `⟨⟨a⟩⟩ = ⟨1, -a⟩` the value
  is `v(a)` modulo two.
* `TauCeti.WittRing.residueParity_wittClass_mk_rankOne_of_valuation_eq`: if `v(a) = n`, then `⟨a⟩`
  has residue parity `n` modulo two; so `v`-adic units (`n = 0`) have residue parity `0` and
  elements of odd valuation, such as `π u` (`n = -1`), have residue parity `1`.
* `TauCeti.WittRing.residueParity_surjective`: the residue parity at every prime is onto.
* `TauCeti.WittRing.finite_setOf_residueParity_ne_zero`: a Witt class has nonzero residue parity
  at only finitely many primes.

## References

* J. Milnor and D. Husemoller, *Symmetric Bilinear Forms* (1973), Chapter IV, §1, for the second
  residue homomorphism of a discretely valued field.
* T. Y. Lam, *Introduction to Quadratic Forms over Fields* (2005), Chapter VI, §1, for the second
  residue on diagonal classes.
* B. Calmès, E. Dotto, Y. Harpaz, F. Hebestreit, M. Land, K. Moi, D. Nardin, T. Nikolaus and
  W. Steimle, *Hermitian K-theory for stable ∞-categories III: Grothendieck–Witt groups of
  rings*, arXiv:2009.07225v4, Lemma 2.2.9.
-/

public section

open IsDedekindDomain

namespace TauCeti.WittRing

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] [Invertible (2 : K)]

omit [Invertible (2 : K)] in
/-- The `v`-adic valuation modulo two of a square class, read through Mathlib's
`valuationOfNeZeroMod v 2` on `Kˣ ⧸ (Kˣ)²`, is the valuation of a representative modulo two. -/
private theorem valuationOfNeZeroMod_two_squareClass (v : HeightOneSpectrum R) (u : Kˣ) :
    v.valuationOfNeZeroMod 2
        (quotientRangePowMonoidHomEquiv.symm (Multiplicative.ofAdd (squareClass u))) =
      Multiplicative.ofAdd ((Multiplicative.toAdd (v.valuationOfNeZero u) : ℤ) : ZMod 2) := by
  rw [(MulEquiv.symm_apply_eq _).mpr (quotientRangePowMonoidHomEquiv_mk u).symm,
    HeightOneSpectrum.valuationOfNeZeroMod_mk]

/-- **The rank parity of the second residue at `v`**: the `v`-adic valuation modulo two of the
signed discriminant of a Witt class, that is, Mathlib's `valuationOfNeZeroMod v 2` applied to
`d±(x)`. On a diagonal class `⟨a₁, …, aₙ⟩` it counts, modulo two, the coefficients of odd
valuation, which is the rank of the second residue `∂_v⟨a₁, …, aₙ⟩`. See
`TauCeti.WittRing.residueParity_wittClass_mk_rankOne` for its value on a rank-one class. -/
noncomputable def residueParity (v : HeightOneSpectrum R) : WittRing K →+ ZMod 2 where
  toFun x := Multiplicative.toAdd <| v.valuationOfNeZeroMod 2 <|
    quotientRangePowMonoidHomEquiv.symm (Multiplicative.ofAdd (signedDiscr x))
  map_zero' := by rw [signedDiscr_zero, ofAdd_zero, map_one, map_one, toAdd_one]
  map_add' x y := by
    -- The defect `(dim x * dim y) • [-1]` of `d±` has trivial valuation, since `-1` is a unit.
    have hdefect : v.valuationOfNeZeroMod 2 (quotientRangePowMonoidHomEquiv.symm
        (Multiplicative.ofAdd ((dimMod2 x * dimMod2 y) • squareClass (-1 : Kˣ)))) = 1 := by
      obtain h | h : dimMod2 x * dimMod2 y = 0 ∨ dimMod2 x * dimMod2 y = 1 := by
        generalize dimMod2 x * dimMod2 y = z; revert z; decide
      · rw [h, zero_smul, ofAdd_zero, map_one, map_one]
      · rw [h, one_smul, valuationOfNeZeroMod_two_squareClass,
          (v.valuationOfNeZero_eq_one_iff _).mpr (by simp), toAdd_one, Int.cast_zero, ofAdd_zero]
    simp only [signedDiscr_add, ofAdd_add, map_mul, hdefect, one_mul, toAdd_mul]

variable (v : HeightOneSpectrum R)

/-- The residue parity of a square class `[u]`: the `v`-adic valuation of `u` modulo two. -/
private theorem residueParity_of_signedDiscr_eq {x : WittRing K} {u : Kˣ}
    (h : signedDiscr x = squareClass u) :
    residueParity v x = ((Multiplicative.toAdd (v.valuationOfNeZero u) : ℤ) : ZMod 2) := by
  simp only [residueParity, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [h, valuationOfNeZeroMod_two_squareClass, toAdd_ofAdd]

/-- The residue parity of `x` is `1` exactly when `v` lies in the odd support of `d±(x)`. -/
theorem residueParity_eq_one_iff (x : WittRing K) :
    residueParity v x = 1 ↔ v ∈ (signedDiscr x).oddSupport R := by
  obtain ⟨u, hu⟩ : ∃ u : Kˣ, signedDiscr x = squareClass u :=
    ⟨_, (squareClass_toMul_out _).symm⟩
  rw [residueParity_of_signedDiscr_eq v hu, hu, SquareClassGroup.oddSupport_squareClass,
    mem_oddSupport, ZMod.intCast_eq_one_iff_odd]

/-- The residue parity of `x` is `0` exactly when `v` is outside the odd support of `d±(x)`. -/
theorem residueParity_eq_zero_iff (x : WittRing K) :
    residueParity v x = 0 ↔ v ∉ (signedDiscr x).oddSupport R := by
  obtain ⟨u, hu⟩ : ∃ u : Kˣ, signedDiscr x = squareClass u :=
    ⟨_, (squareClass_toMul_out _).symm⟩
  rw [residueParity_of_signedDiscr_eq v hu, hu, SquareClassGroup.oddSupport_squareClass,
    mem_oddSupport, ZMod.intCast_eq_zero_iff_even, Int.not_odd_iff_even]

/-- The unit class `⟨1⟩` has residue parity `0`. -/
@[simp]
theorem residueParity_one : residueParity v (1 : WittRing K) = 0 := by
  rw [residueParity_eq_zero_iff, signedDiscr_one, SquareClassGroup.oddSupport_zero]
  exact Set.notMem_empty v

/-- **The residue parity of a rank-one class**: `⟨a⟩` has residue parity `v(a)` modulo two. -/
@[simp]
theorem residueParity_wittClass_mk_rankOne (a : Kˣ) :
    residueParity v (wittClass (Quotient.mk (regularFormSetoid K) ⟨1, fun _ => a⟩)) =
      ((Multiplicative.toAdd (v.valuationOfNeZero a) : ℤ) : ZMod 2) :=
  residueParity_of_signedDiscr_eq v <| by
    rw [signedDiscr_wittClass, RegularFormClass.signedDiscr_mk_rankOne]

/-- **The residue parity of a one-fold Pfister class**: `⟨⟨a⟩⟩ = ⟨1, -a⟩` has residue parity
`v(a)` modulo two. -/
@[simp]
theorem residueParity_oneFoldPfisterClass (a : Kˣ) :
    residueParity v (oneFoldPfisterClass a) =
      ((Multiplicative.toAdd (v.valuationOfNeZero a) : ℤ) : ZMod 2) :=
  residueParity_of_signedDiscr_eq v (signedDiscr_oneFoldPfisterClass a)

/-- **The residue parity of `⟨a⟩` from the valuation of `a`**: if `v(a) = n`, then `⟨a⟩` has
residue parity `n` modulo two. With `n = 0` this is the vanishing on `v`-adic units, and with
`n = -1` the value `1` on a uniformizer times a unit. -/
theorem residueParity_wittClass_mk_rankOne_of_valuation_eq {a : Kˣ} {n : ℤ}
    (h : v.valuation K a = WithZero.exp n) :
    residueParity v (wittClass (Quotient.mk (regularFormSetoid K) ⟨1, fun _ => a⟩)) = n := by
  rw [residueParity_wittClass_mk_rankOne, (v.valuationOfNeZero_eq_iff a (.ofAdd n)).mpr h,
    toAdd_ofAdd]

/-- **The residue parity of `⟨⟨a⟩⟩` from the valuation of `a`**: if `v(a) = n`, then
`⟨⟨a⟩⟩ = ⟨1, -a⟩` has residue parity `n` modulo two. -/
theorem residueParity_oneFoldPfisterClass_of_valuation_eq {a : Kˣ} {n : ℤ}
    (h : v.valuation K a = WithZero.exp n) :
    residueParity v (oneFoldPfisterClass a) = n := by
  rw [residueParity_oneFoldPfisterClass, (v.valuationOfNeZero_eq_iff a (.ofAdd n)).mpr h,
    toAdd_ofAdd]

/-- **The residue parity is onto**: the line `⟨π⟩` on a uniformizer `π` at `v` has residue
parity `1`. -/
theorem residueParity_surjective : Function.Surjective (residueParity (K := K) v) := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer K
  have hπ0 : π ≠ 0 := (Valuation.ne_zero_iff _).mp (hπ ▸ WithZero.exp_ne_zero)
  have h1 := residueParity_wittClass_mk_rankOne_of_valuation_eq v
    (a := Units.mk0 π hπ0) (n := -1) hπ
  intro z
  obtain rfl | rfl : z = 0 ∨ z = 1 := by revert z; decide
  · exact ⟨0, map_zero _⟩
  · exact ⟨_, h1.trans (by decide)⟩

/-- **Finite support**: a Witt class has nonzero residue parity at only finitely many primes. -/
theorem finite_setOf_residueParity_ne_zero (x : WittRing K) :
    {v : HeightOneSpectrum R | residueParity v x ≠ 0}.Finite :=
  (SquareClassGroup.oddSupport_finite (signedDiscr x)).subset fun v hv ↦ by
    simpa [residueParity_eq_zero_iff] using hv

end TauCeti.WittRing
