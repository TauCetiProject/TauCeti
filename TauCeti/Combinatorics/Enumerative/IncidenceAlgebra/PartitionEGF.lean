/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Equiv.Opposite
public import Mathlib.Algebra.Group.Units.Opposite
public import TauCeti.Combinatorics.Enumerative.ExponentialFormula.MultiplicativeSequence
public import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.LowerIntervalSum
public import TauCeti.RingTheory.PowerSeries.Coordinate.FormalSubstitution

/-!
# The exponential series as an isomorphism of monoids

Let `Π_n` be the lattice of set partitions of `Fin n`, ordered by refinement, and let `F = (F_n)` be
a sequence of incidence functions, one on each `Π_n`. Over a commutative `ℚ`-algebra `K`, its
exponential series `E_F = ∑_{n ≥ 1} F_n(⊥, ⊤) Xⁿ / n!`
(`TauCeti.PartitionIncidence.multiplicativeEGF`) turns the convolution of multiplicative sequences
into composition of power series, with the order of the factors reversed
(`TauCeti.PartitionIncidence.IsMultiplicative.multiplicativeEGF_mul`), and `F ↦ E_F` is a bijection
from the multiplicative sequences onto the power series with constant coefficient `0`
(`TauCeti.PartitionIncidence.bijOn_multiplicativeEGF`).

Together these say that `F ↦ E_F` is an isomorphism from the monoid of multiplicative sequences
onto the opposite of the monoid of power series with constant coefficient `0` under composition.
It restricts to an isomorphism from the group of units, the multiplicative sequences with `F_1`
invertible, onto the opposite of the group of formal coordinates. The lower-interval sums of a
multiplicative `F` are the entries of the Bell matrix `[1, E_F]`.

## Main definitions

* `TauCeti.PartitionIncidence.multiplicativeEGFEquiv K`: `F ↦ E_F` as an isomorphism from the
  submonoid of multiplicative sequences onto the opposite of the composition monoid
  `TauCeti.FormalSubstitution K`.
* `TauCeti.PartitionIncidence.unitsMultiplicativeEGFEquiv K`: its restriction to the units, onto
  the opposite of the group `TauCeti.FormalCoordinate K`.

## Main results

* `TauCeti.PartitionIncidence.IsMultiplicative.lowerIntervalSum_eq_expRiordanArray`: the
  lower-interval sums of a multiplicative `F` are the entries of the Bell matrix `[1, E_F]`.
* `TauCeti.PartitionIncidence.isMultiplicativeWith_multiplicativeEGFEquiv_symm`: the multiplicative
  sequence with exponential series `P` is multiplicative with `n ↦ n! [Xⁿ] P`.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Section 5.1, Theorem 5.1.11 and the
  discussion of multiplicative functions around it.
* P. Doubilet, G.-C. Rota and R. Stanley, *On the foundations of combinatorial theory VI. The idea
  of generating function*, Section 5.2.
-/

public section

open PowerSeries
open scoped Nat

namespace TauCeti

namespace PartitionIncidence

variable {K : Type*}

section CommSemiring

variable [CommSemiring K] [Algebra ℚ K] {F : PartitionIncidence K}

/-- **Bell matrices.** Over a `ℚ`-algebra, the lower-interval sums of a multiplicative sequence `F`
are the entries of the Bell matrix `[1, E_F]` of its exponential series. -/
theorem IsMultiplicative.lowerIntervalSum_eq_expRiordanArray (hF : F.IsMultiplicative) (n k : ℕ) :
    F.lowerIntervalSum n k = expRiordanArray 1 F.multiplicativeEGF n k := by
  obtain ⟨f, hf⟩ := isMultiplicative_iff.1 hF
  rw [hf.multiplicativeEGF_eq_egf]
  exact hf.lowerIntervalSum_eq_expRiordanArray n k

end CommSemiring

section CommRing

variable [CommRing K] [Algebra ℚ K]

variable (K) in
/-- **Theorem 5.1.11 as an isomorphism of monoids.** Over a `ℚ`-algebra, `F ↦ E_F` is an
isomorphism from the monoid of multiplicative sequences onto the opposite of the monoid of power
series with constant coefficient `0` under composition. -/
noncomputable def multiplicativeEGFEquiv :
    multiplicativeSubmonoid K ≃* (FormalSubstitution K)ᵐᵒᵖ :=
  MulEquiv.ofBijective
    (show multiplicativeSubmonoid K →* (FormalSubstitution K)ᵐᵒᵖ from
      { toFun F := .op ⟨(F : PartitionIncidence K).multiplicativeEGF,
          constantCoeff_multiplicativeEGF _⟩
        map_one' := MulOpposite.unop_injective <| FormalSubstitution.ext multiplicativeEGF_one
        map_mul' F G := MulOpposite.unop_injective <| FormalSubstitution.ext <|
          IsMultiplicative.multiplicativeEGF_mul (mem_multiplicativeSubmonoid.1 F.property)
            (mem_multiplicativeSubmonoid.1 G.property) })
    ⟨fun F G h ↦ Subtype.ext <| (IsMultiplicative.multiplicativeEGF_inj
        (mem_multiplicativeSubmonoid.1 F.property) (mem_multiplicativeSubmonoid.1 G.property)).1 <|
        congrArg (fun φ : (FormalSubstitution K)ᵐᵒᵖ ↦ φ.unop.toPowerSeries) h,
      fun φ ↦
        let ⟨F, hF, hFφ⟩ :=
          bijOn_multiplicativeEGF.surjOn φ.unop.constantCoeff_toPowerSeries
        ⟨⟨F, mem_multiplicativeSubmonoid.2 hF⟩,
          MulOpposite.unop_injective <| FormalSubstitution.ext hFφ⟩⟩

@[simp]
theorem toPowerSeries_unop_multiplicativeEGFEquiv (F : multiplicativeSubmonoid K) :
    (multiplicativeEGFEquiv K F).unop.toPowerSeries =
      (F : PartitionIncidence K).multiplicativeEGF :=
  (rfl)

@[simp]
theorem multiplicativeEGF_multiplicativeEGFEquiv_symm (φ : (FormalSubstitution K)ᵐᵒᵖ) :
    (((multiplicativeEGFEquiv K).symm φ : multiplicativeSubmonoid K) :
      PartitionIncidence K).multiplicativeEGF = φ.unop.toPowerSeries := by
  rw [← toPowerSeries_unop_multiplicativeEGFEquiv, MulEquiv.apply_symm_apply]

/-- The multiplicative sequence with the exponential series `P` is multiplicative with
`n ↦ n! [Xⁿ] P`. -/
theorem isMultiplicativeWith_multiplicativeEGFEquiv_symm (P : (FormalSubstitution K)ᵐᵒᵖ) :
    ((multiplicativeEGFEquiv K).symm P).val.IsMultiplicativeWith
      fun n ↦ (n ! : K) * coeff n P.unop.toPowerSeries := by
  simpa only [multiplicativeEGF_multiplicativeEGFEquiv_symm] using
    (mem_multiplicativeSubmonoid.1
      ((multiplicativeEGFEquiv K).symm P).property).isMultiplicativeWith_factorial_mul_coeff

variable (K) in
/-- **The group law.** Over a `ℚ`-algebra, `F ↦ E_F` restricts to an isomorphism from the group of
units of the monoid of multiplicative sequences, the sequences with `F_1(⊥, ⊤)` invertible, onto the
opposite of the group of formal coordinates, the power series with constant coefficient `0` and
invertible linear coefficient. -/
noncomputable def unitsMultiplicativeEGFEquiv :
    (multiplicativeSubmonoid K)ˣ ≃* (FormalCoordinate K)ᵐᵒᵖ :=
  (Units.mapEquiv (multiplicativeEGFEquiv K)).trans <|
    Units.opEquiv.trans (MulEquiv.op FormalCoordinate.equivUnitsFormalSubstitution.symm)

@[simp]
theorem toPowerSeries_unop_unitsMultiplicativeEGFEquiv (u : (multiplicativeSubmonoid K)ˣ) :
    (unitsMultiplicativeEGFEquiv K u).unop.toPowerSeries =
      ((u : multiplicativeSubmonoid K) : PartitionIncidence K).multiplicativeEGF := by
  simp [unitsMultiplicativeEGFEquiv]

/-- On invertible multiplicative sequences, `unitsMultiplicativeEGFEquiv` agrees with
`multiplicativeEGFEquiv`. -/
@[simp]
theorem toFormalSubstitution_unop_unitsMultiplicativeEGFEquiv (u : (multiplicativeSubmonoid K)ˣ) :
    (unitsMultiplicativeEGFEquiv K u).unop.toFormalSubstitution =
      (multiplicativeEGFEquiv K u.val).unop :=
  FormalSubstitution.ext <| by simp

@[simp]
theorem multiplicativeEGF_unitsMultiplicativeEGFEquiv_symm (u : (FormalCoordinate K)ᵐᵒᵖ) :
    ((((unitsMultiplicativeEGFEquiv K).symm u : (multiplicativeSubmonoid K)ˣ) :
      multiplicativeSubmonoid K) : PartitionIncidence K).multiplicativeEGF =
      u.unop.toPowerSeries := by
  rw [← toPowerSeries_unop_unitsMultiplicativeEGFEquiv, MulEquiv.apply_symm_apply]

end CommRing

end PartitionIncidence

end TauCeti
