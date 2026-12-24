/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AddCircle
public import TauCeti.Algebra.CrossedProduct.TwoTorsion
public import TauCeti.Algebra.Module.Torsion.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.CentralSimple.BaseChange
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.CentralSimple.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Invariant

/-!
# The local invariant of central simple algebras

Let `K` be a nonarchimedean local field. The local invariant
`TauCeti.ClassFieldTheory.invMap K : Br K ≃+ ℚ/ℤ` of class field theory, read on Brauer classes
of central simple algebras through `TauCeti.ClassFieldTheory.brauerGroupEquivBr K`, identifies the
Brauer group `BrauerGroup K` of central simple algebras with `ℚ/ℤ`. So for every positive `n`
the `n`-torsion of `BrauerGroup K` has exactly `n` elements, being the `n`-torsion `(1/n)ℤ/ℤ` of
`ℚ/ℤ` (for `n = 0` the count holds only through the junk value `Nat.card = 0`). In particular
`Br(K)[2]` is the two-element group `(½ℤ)/ℤ`, and its nontrivial class has invariant `1/2`.

For a finite separable extension `L/K` of nonarchimedean local fields, extension of scalars
multiplies the invariant by `[L : K]`. So a finite
separable extension `L` of `K` splits a central simple `K`-algebra `A` exactly when
`[L : K]` kills the invariant of `A`.

## Main results

* `TauCeti.BrauerGroup.natCard_torsionBy`: the `n`-torsion of the Brauer group of a local field
  has `n` elements (for `n = 0`, only through the junk value `Nat.card = 0`).
* `TauCeti.BrauerGroup.natCard_twoTorsion`: `Br(K)[2]` has two elements.
* `TauCeti.BrauerGroup.invMap_brauerGroupEquivBr_eq_half_iff`: a class of `Br(K)[2]` has local
  invariant `1/2` exactly when it is nontrivial.
* `TauCeti.BrauerGroup.invMap_brauerGroupEquivBr_baseChange`: extension of scalars along a finite
  separable `L/K` multiplies the local invariant by `[L : K]`.
* `TauCeti.BrauerGroup.invMap_brauerGroupEquivBr_mk_baseChange`: the same for the class of a
  central simple `K`-algebra and its extension of scalars.
* `TauCeti.BrauerGroup.isSplittingField_iff_finrank_nsmul_invMap_eq_zero`: `L` splits `A` exactly
  when `[L : K]` times the invariant of `A` is zero.

## References

* J.-P. Serre, *Local Fields*, Chapter XIII, §3.
-/

public section

noncomputable section

namespace TauCeti.BrauerGroup

open ClassFieldTheory

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- A Brauer class is `2`-torsion exactly when its local invariant is killed by `2`. -/
private theorem mem_twoTorsion_iff_two_nsmul_invMap (x : BrauerGroup K) :
    x ∈ twoTorsion K ↔ 2 • invMap K (brauerGroupEquivBr K (Additive.ofMul x)) = 0 := by
  rw [← map_nsmul, ← map_nsmul, AddEquiv.map_eq_zero_iff, AddEquiv.map_eq_zero_iff,
    ← ofMul_pow, ofMul_eq_zero, mem_twoTorsion]

/-- **The `n`-torsion of the Brauer group of a local field has `n` elements**, because the local
invariant identifies it with the `n`-torsion `(1/n)ℤ/ℤ` of `ℚ/ℤ` (for positive `n`). For `n = 0`
the torsion is the whole infinite group, and the statement holds only through the junk value
`Nat.card = 0`. -/
theorem natCard_torsionBy {n : ℕ} :
    Nat.card (AddSubgroup.torsionBy (Additive (BrauerGroup K)) (n : ℤ)) = n :=
  (Nat.card_congr
    (AddEquiv.torsionByCongr ((brauerGroupEquivBr K).trans (invMap K)) n).toEquiv).trans
      (AddCircle.natCard_torsionBy (1 : ℚ))

/-- **The `2`-torsion of the Brauer group of a local field has two elements**: this is
`natCard_torsionBy` for `n = 2`. -/
theorem natCard_twoTorsion : Nat.card (twoTorsion K) = 2 := by
  rw [← natCard_torsionBy K (n := 2)]
  exact Nat.card_congr <| Additive.ofMul.subtypeEquiv fun x ↦ by
    rw [mem_twoTorsion, AddSubgroup.torsionBy.nsmul_iff, ← ofMul_pow, ofMul_eq_zero]

/-- **The nontrivial `2`-torsion Brauer class has local invariant `1/2`.** A class of `Br(K)[2]`
has invariant `1/2` exactly when it is nontrivial; the trivial class has invariant `0`. -/
theorem invMap_brauerGroupEquivBr_eq_half_iff {x : BrauerGroup K} (hx : x ∈ twoTorsion K) :
    invMap K (brauerGroupEquivBr K (Additive.ofMul x)) = ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) ↔
      x ≠ 1 := by
  have half : ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) ≠ 0 := by
    intro h
    have := AddCircle.addOrderOf_period_div_of_ne_zero (1 : ℚ) (n := 2) two_pos
    rw [Nat.cast_ofNat, h, addOrderOf_zero] at this
    exact absurd this (by norm_num)
  have hzero : invMap K (brauerGroupEquivBr K (Additive.ofMul x)) = 0 ↔ x = 1 := by
    rw [AddEquiv.map_eq_zero_iff, AddEquiv.map_eq_zero_iff, ofMul_eq_zero]
  have h2 : (2 : ℤ) • invMap K (brauerGroupEquivBr K (Additive.ofMul x)) = 0 := by
    rw [two_zsmul, ← two_nsmul]
    exact (mem_twoTorsion_iff_two_nsmul_invMap K x).1 hx
  rcases AddCircle.eq_zero_or_eq_coe_period_div_two (1 : ℚ) two_ne_zero h2 with h | h
  · rw [ne_eq, ← hzero, h]
    exact iff_of_false half.symm (not_not.2 rfl)
  · rw [ne_eq, ← hzero, h]
    exact iff_of_true rfl half

section BaseChange

variable (L : Type) [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [Algebra.IsSeparable K L]

/-- **Extension of scalars multiplies the local invariant by the degree**: for a finite separable
extension `L/K` of nonarchimedean local fields and a Brauer class `x` of `K`, the invariant of the
class of `x` over `L` is `[L : K]` times the invariant of `x`. -/
@[simp]
theorem invMap_brauerGroupEquivBr_baseChange (x : BrauerGroup K) :
    invMap L (brauerGroupEquivBr L (Additive.ofMul (baseChange K L x))) =
      Module.finrank K L • invMap K (brauerGroupEquivBr K (Additive.ofMul x)) := by
  have := finite_of_valuativeExtension K L
  let σ : L →ₐ[K] SeparableClosure K := IsSepClosed.lift
  rw [brauerGroupEquivBr_baseChange σ, invMap_brRes]

/-- Extension of scalars of a central simple `K`-algebra `A` along a finite separable extension
`L/K` multiplies its local invariant by `[L : K]`. This is the form of
`invMap_brauerGroupEquivBr_baseChange` for the class of an algebra. -/
@[simp]
theorem invMap_brauerGroupEquivBr_mk_baseChange (A : CSA.{0, 0} K) :
    invMap L (brauerGroupEquivBr L (Additive.ofMul (mk (CSA.baseChange L A)))) =
      Module.finrank K L • invMap K (brauerGroupEquivBr K (Additive.ofMul (mk A))) := by
  rw [← baseChange_mk, invMap_brauerGroupEquivBr_baseChange]

end BaseChange

/-- **The splitting criterion by the local invariant**: a finite separable extension `L` of a
nonarchimedean local field `K` splits a central simple `K`-algebra `A` exactly when `[L : K]` times
the local invariant of `A` is zero. -/
theorem isSplittingField_iff_finrank_nsmul_invMap_eq_zero (L : Type) [Field L] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] (A : CSA.{0, 0} K) :
    Algebra.IsSplittingField K A L ↔
      Module.finrank K L • invMap K (brauerGroupEquivBr K (Additive.ofMul (mk A))) = 0 := by
  -- `L` is a local field for the valuation and the topology of the spectral norm.
  let : ValuativeRel L := algebraicExtensionValuativeRel K L
  let : TopologicalSpace L := algebraicExtensionNormedFieldTopology K L
  have : IsNonarchimedeanLocalField L := finiteExtension_isNonarchimedeanLocalField K L
  have : ValuativeExtension K L := algebraicExtension_valuativeExtension K L
  rw [← brBaseChange_brauerGroupEquivBr_mk_eq_zero_iff, ← (invMap L).map_eq_zero_iff,
    brBaseChange_eq_brRes K L IsSepClosed.lift, invMap_brRes]

end TauCeti.BrauerGroup
