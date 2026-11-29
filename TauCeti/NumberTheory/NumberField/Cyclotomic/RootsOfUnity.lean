/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity

/-!
# Roots of unity in the ring of integers of a cyclotomic field

If `K` is an `n`-th cyclotomic extension of `ℚ`, then its ring of integers `𝓞 K` contains the
primitive `n`-th root of unity `IsCyclotomicExtension.zeta n ℚ K`, and, being a domain, has a cyclic
group of `n`-th roots of unity. So `𝓞 K` satisfies `HasEnoughRootsOfUnity (𝓞 K) n`, the hypothesis
under which the `n`-th power residue symbol `Ideal.powerResidueSymbol` is defined.

This file also provides `IsPrimitiveRoot.toIntegerTorsion`, viewing a primitive `n`-th root of
unity in `K` as an element of `NumberField.Units.torsion K`.
-/

public section

open NumberField

namespace NumberField.RingOfIntegers

/-- The ring of integers of an `n`-th cyclotomic field over `ℚ` contains a primitive `n`-th root of
unity. -/
instance hasEnoughRootsOfUnity_of_isCyclotomicExtension {n : ℕ} [NeZero n] {K : Type*} [Field K]
    [CharZero K] [IsCyclotomicExtension {n} ℚ K] : HasEnoughRootsOfUnity (𝓞 K) n where
  prim := ⟨_, (IsCyclotomicExtension.zeta_spec n ℚ K).toInteger_isPrimitiveRoot⟩
  cyc := rootsOfUnity.isCyclic _ _

end NumberField.RingOfIntegers

namespace IsPrimitiveRoot

variable {K : Type*} [Field K] {ζ : K} {n : ℕ} [NeZero n]

/-- View a primitive `n`-th root of unity in `K` as a torsion unit in
`NumberField.Units.torsion K`. -/
noncomputable def toIntegerTorsion (hζ : IsPrimitiveRoot ζ n) : NumberField.Units.torsion K :=
  ⟨(hζ.toInteger_isPrimitiveRoot.isUnit (NeZero.ne n)).unit,
    show _ ∈ NumberField.Units.torsion K from (CommGroup.mem_torsion _).mpr
      ((hζ.toInteger_isPrimitiveRoot.isUnit_unit (NeZero.ne n)).isOfFinOrder (NeZero.ne n))⟩

/-- The underlying ring-of-integers element of `hζ.toIntegerTorsion` is `hζ.toInteger`. -/
@[simp]
theorem coe_toIntegerTorsion (hζ : IsPrimitiveRoot ζ n) :
    ((hζ.toIntegerTorsion : (𝓞 K)ˣ) : 𝓞 K) = hζ.toInteger := by
  rw [toIntegerTorsion]
  rfl

/-- The value in `K` of `hζ.toIntegerTorsion` is `ζ`. -/
theorem val_toIntegerTorsion (hζ : IsPrimitiveRoot ζ n) :
    ((hζ.toIntegerTorsion : (𝓞 K)ˣ) : K) = ζ := by
  rw [← NumberField.Units.coe_coe, hζ.coe_toIntegerTorsion, hζ.coe_toInteger]

/-- The order of `hζ.toIntegerTorsion` in `NumberField.Units.torsion K` is `n`. -/
@[simp]
theorem orderOf_toIntegerTorsion (hζ : IsPrimitiveRoot ζ n) :
    orderOf hζ.toIntegerTorsion = n := by
  rw [toIntegerTorsion, Subgroup.orderOf_mk]
  exact (hζ.toInteger_isPrimitiveRoot.isUnit_unit (NeZero.ne n)).eq_orderOf.symm

end IsPrimitiveRoot
