/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.RingTheory.Localization.Away.Basic

import Mathlib.Algebra.GroupWithZero.Units.Lemmas
import TauCeti.Algebra.Algebra.Subalgebra.Basic
import TauCeti.RingTheory.Valuation.AdicSeparated

/-!
# Ring homomorphisms out of `ℤ_[p]` and its fraction field `ℚ_[p]`

`ℚ_[p]` is the fraction field of `ℤ_[p]`, and every nonzero `p`-adic integer is a unit times a
power of `p`. Hence a ring homomorphism `f : ℤ_[p] →+* A` to a commutative ring sends every
nonzero element to a unit as soon as `p` is a unit of `A`
(`PadicInt.isUnit_map_of_ne_zero`), and `IsLocalization.lift` then extends `f` uniquely to
`ℚ_[p]`. In particular every positive integer, and so every factorial, is a unit of a
`ℤ_[p]`-algebra in which `p` is a unit, for instance of the localization `A[1/p]` of a
`ℤ_[p]`-algebra `A`. The ring `ℤ_[p]` is an open subring of `ℚ_[p]`, so an additive map out of
`ℚ_[p]` is continuous exactly when its restriction to `ℤ_[p]` is
(`Padic.continuous_iff_continuous_comp_coe`);
in particular the extension of a continuous `f` is continuous (for instance when the target is
`J`-adic with `p ∈ J`, by `PadicInt.continuous_of_isAdic` in
`TauCeti.RingTheory.Huber.Padic.Basic`). Finally `ℤ` is dense in `ℤ_[p]` and `ℚ` is dense in
`ℚ_[p]`, so a Hausdorff ring receives at most one continuous ring homomorphism from each of them
(`PadicInt.ringHom_ext_of_continuous`, `Padic.ringHom_ext_of_continuous`).

Together these give a topological ring in which `p` is a unit, and which receives a continuous
ring homomorphism from `ℤ_p`, a `ℚ_p`-structure that is continuous and is the only continuous one.
The interval rings `B^I` of the period domain of the Fargues–Fontaine curve are of this kind.

## Main results

* `PadicInt.isLocalization_away_p`: `ℚ_[p]` is the localization `ℤ_[p][1/p]`.
* `PadicInt.isUnit_map_of_ne_zero`: a ring homomorphism out of `ℤ_[p]` inverting `p` inverts
  every nonzero element.
* `PadicInt.isUnit_natCast_of_isUnit`, `PadicInt.isUnit_factorial_of_isUnit`,
  `PadicInt.isUnit_factorial_localizationAway`: every positive integer, and so every factorial, is
  a unit in a `ℤ_[p]`-algebra in which `p` is a unit, such as `A[1/p]`.
* `Subalgebra.isSMulRegular_factorial_localizationAway`: multiplication by any factorial is
  injective on every `A`-subalgebra of `A[1/p]` for a `ℤ_[p]`-algebra `A`.
* `Padic.continuous_iff_continuous_comp_coe`: an additive map out of `ℚ_[p]` is continuous exactly
  when its restriction to `ℤ_[p]` is.
* `PadicInt.ringHom_ext_of_continuous`, `Padic.ringHom_ext_of_continuous`: continuous ring
  homomorphisms out of `ℤ_[p]`, respectively `ℚ_[p]`, into a Hausdorff ring are equal.
-/

public section

variable {p : ℕ} [Fact p.Prime] {A : Type*}

namespace PadicInt

/-- A ring homomorphism out of `ℤ_[p]` for which `p` becomes a unit sends every nonzero `p`-adic
integer to a unit, since it is a unit times a power of `p`. -/
theorem isUnit_map_of_ne_zero [Semiring A] (f : ℤ_[p] →+* A) (hp : IsUnit (p : A)) {x : ℤ_[p]}
    (hx : x ≠ 0) : IsUnit (f x) := by
  rw [unitCoeff_spec hx, map_mul, map_pow, map_natCast]
  exact ((unitCoeff hx).isUnit.map f).mul (hp.pow _)

/-- In a `ℤ_[p]`-algebra in which `p` is a unit, every positive integer is a unit: it is a nonzero
`p`-adic integer. -/
theorem isUnit_natCast_of_isUnit {R : Type*} [Semiring R] [Algebra ℤ_[p] R]
    (hp : IsUnit (p : R)) {m : ℕ} (hm : m ≠ 0) : IsUnit (m : R) := by
  simpa using isUnit_map_of_ne_zero (algebraMap ℤ_[p] R) hp (Nat.cast_ne_zero.mpr hm)

/-- In a `ℤ_[p]`-algebra in which `p` is a unit, every factorial is a unit. -/
theorem isUnit_factorial_of_isUnit {R : Type*} [Semiring R] [Algebra ℤ_[p] R]
    (hp : IsUnit (p : R)) (n : ℕ) : IsUnit (n.factorial : R) :=
  isUnit_natCast_of_isUnit hp n.factorial_ne_zero

variable (p) in
/-- **`ℚ_[p]` is the localization of `ℤ_[p]` away from `p`**: every nonzero `p`-adic integer is a
power of `p` times a unit, so inverting `p` already inverts every nonzero element. -/
instance isLocalization_away_p : IsLocalization.Away (p : ℤ_[p]) ℚ_[p] :=
  have : IsHausdorff (Ideal.span {(p : ℤ_[p])}) ℤ_[p] :=
    maximalIdeal_eq_span_p (p := p) ▸ inferInstance
  TauCeti.PreValuationRing.isLocalization_away_of_isFractionRing prime_p.ne_zero ℚ_[p]

variable (p A) in
/-- Every factorial is a unit of the localization `A[1/p]` of a `ℤ_[p]`-algebra `A`. -/
theorem isUnit_factorial_localizationAway [CommSemiring A] [Algebra ℤ_[p] A] (n : ℕ) :
    IsUnit (n.factorial : Localization.Away (p : A)) :=
  isUnit_factorial_of_isUnit
    (by simpa using IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (p : A)) (p : A))
    n

/-- **Continuous ring homomorphisms out of `ℤ_[p]` are unique**: they agree on the dense subring
`ℤ`, so two continuous ring homomorphisms into a Hausdorff ring are equal. -/
theorem ringHom_ext_of_continuous [NonAssocSemiring A] [TopologicalSpace A] [T2Space A]
    {f g : ℤ_[p] →+* A} (hf : Continuous f) (hg : Continuous g) : f = g :=
  RingHom.ext <| congrFun <| denseRange_intCast.equalizer hf hg <|
    congrArg DFunLike.coe
      (RingHom.ext_int (f.comp (Int.castRingHom ℤ_[p])) (g.comp (Int.castRingHom _)))

section PadicScalars

variable (p) (X : Type*) [CommSemiring X] [Algebra ℤ_[p] X]

local instance : IsLocalization (Algebra.algebraMapSubmonoid X (Submonoid.powers (p : ℤ_[p])))
    (Localization.Away (p : X)) :=
  Localization.isLocalization_algebraMapSubmonoid_powers_natCast p (algebraMap ℤ_[p] X)

/-- Extend integral scalars after inverting p. Kept explicit since X may already
have rational scalars, which also induce an algebra on its localization. -/
@[instance_reducible]
noncomputable def _root_.Localization.awayPadicAlgebra :
    Algebra ℚ_[p] (Localization.Away (p : X)) :=
  localizationAlgebra (Submonoid.powers (p : ℤ_[p])) X

theorem _root_.Localization.isScalarTower_awayPadicAlgebra :
    letI := Localization.awayPadicAlgebra p X
    IsScalarTower ℤ_[p] ℚ_[p] (Localization.Away (p : X)) :=
  isScalarTower_localizationAlgebra (Submonoid.powers (p : ℤ_[p])) X

/-- Localizing a map that preserves integral p-adic scalars preserves rational scalars. -/
theorem _root_.Localization.awayNatCastMap_algebraMap_padic
    {X Y : Type*} [CommSemiring X] [CommSemiring Y] [Algebra ℤ_[p] X] [Algebra ℤ_[p] Y]
    (f : X →+* Y) (hf : ∀ z, f (algebraMap ℤ_[p] X z) = algebraMap ℤ_[p] Y z) (q : ℚ_[p]) :
    letI := Localization.awayPadicAlgebra p X
    letI := Localization.awayPadicAlgebra p Y
    Localization.awayNatCastMap p f (algebraMap ℚ_[p] (Localization.Away (p : X)) q) =
      algebraMap ℚ_[p] (Localization.Away (p : Y)) q := by
  let := Localization.awayPadicAlgebra p X
  let := Localization.awayPadicAlgebra p Y
  let := Localization.isScalarTower_awayPadicAlgebra p X
  let := Localization.isScalarTower_awayPadicAlgebra p Y
  let g : Localization.Away (p : X) →ₐ[ℤ_[p]] Localization.Away (p : Y) :=
    { Localization.awayNatCastMap p f with
      commutes' := by
        intro z
        change Localization.awayNatCastMap p f (algebraMap ℤ_[p] _ z) = _
        rw [IsScalarTower.algebraMap_apply ℤ_[p] X, Localization.awayNatCastMap_algebraMap,
          hf, ← IsScalarTower.algebraMap_apply] }
  exact (g.extendScalarsOfIsLocalization ℚ_[p] (Submonoid.powers (p : ℤ_[p]))).commutes q

end PadicScalars

end PadicInt

/-- Maps out of a localized `ℤ_[p]`-algebra preserve the fractions `y ^ n / n!`. -/
theorem RingHom.map_inverse_factorial_mul_pow [CommSemiring A] [Algebra ℤ_[p] A]
    {B : Type*} [Semiring B]
    (F : Localization.Away (p : A) →+* B) (y : Localization.Away (p : A)) (n : ℕ) :
    F (Ring.inverse (n.factorial : Localization.Away (p : A)) * y ^ n) =
      Ring.inverse (n.factorial : B) * F y ^ n := by
  rw [map_mul, map_pow, (PadicInt.isUnit_factorial_localizationAway p A n).map_ringInverse F,
    map_natCast]

/-- Factorials act injectively on subalgebras of `A[1/p]` for a `ℤ_[p]`-algebra `A`. -/
theorem Subalgebra.isSMulRegular_factorial_localizationAway (p : ℕ) [Fact p.Prime]
    {A : Type*} [CommSemiring A] [Algebra ℤ_[p] A]
    (S : Subalgebra A (Localization.Away (p : A))) (n : ℕ) : IsSMulRegular S (n.factorial : S) :=
  Subalgebra.isSMulRegular_of_coe
    ((PadicInt.isUnit_factorial_localizationAway p A n).isSMulRegular _)

namespace Padic

/-- **An additive map out of `ℚ_[p]` is continuous exactly when its restriction to `ℤ_[p]` is**,
because `ℤ_[p]` is an open neighbourhood of `0` in `ℚ_[p]`. -/
theorem continuous_iff_continuous_comp_coe [AddGroup A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] {F : Type*} [FunLike F ℚ_[p] A] [AddMonoidHomClass F ℚ_[p] A]
    (g : F) : Continuous g ↔ Continuous (g ∘ ((↑) : ℤ_[p] → ℚ_[p])) := by
  refine ⟨fun h ↦ h.comp PadicInt.isOpenEmbedding_coe.continuous,
    fun h ↦ continuous_of_continuousAt_zero g ?_⟩
  simpa using PadicInt.isOpenEmbedding_coe.continuousAt_iff.mp (h.continuousAt (x := 0))

/-- **Continuous ring homomorphisms out of `ℚ_[p]` are unique**: they agree on the dense subfield
`ℚ`, so two continuous ring homomorphisms into a Hausdorff ring are equal. -/
theorem ringHom_ext_of_continuous [Semiring A] [TopologicalSpace A] [T2Space A]
    {f g : ℚ_[p] →+* A} (hf : Continuous f) (hg : Continuous g) : f = g :=
  RingHom.ext <| congrFun <| (denseRange_ratCast p).equalizer hf hg <|
    congrArg DFunLike.coe (RingHom.ext_rat (f.comp (Rat.castHom ℚ_[p])) (g.comp (Rat.castHom _)))

end Padic
