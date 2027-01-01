/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.ConstructionA.Real
public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Field.ZMod

import TauCeti.Algebra.Module.ZLattice.Covolume
import TauCeti.Algebra.Module.ZLattice.Scaling
import TauCeti.LinearAlgebra.FiniteDimensional.Fiber
import TauCeti.LinearAlgebra.IntegralLattice.ConstructionA.Discriminant

/-!
# The covolume of a Construction A lattice

For an additive code `C ≤ (ZMod m)^ι` there are two real realizations of Construction A: the
unscaled one, `ConstructionA.unscaledRealLattice m C`, consisting of the integer vectors whose
reductions lie in `C`, and the normalized one, `ConstructionA.realLattice m C`, which divides
those vectors by `√m`. This file computes the covolumes of both for every nonzero modulus: the
unscaled lattice has covolume equal to the index of `C` in `(ZMod m)^ι`, and the normalization
divides it by `(√m) ^ #ι`. No self-orthogonality is needed.

For a linear code `C` of dimension `k` and length `n` over the prime field `ZMod p`, the two
covolumes are `p ^ (n - k)` and `p ^ (n / 2 - k)`.

## References

* W. Ebeling, *Lattices and Codes*, §1.3.
-/

public section

noncomputable section

namespace TauCeti.ConstructionA

open Module

variable (m : ℕ) {ι : Type*} [Fintype ι]

/-- The unscaled carrier of the full code, the standard lattice `ℤ^ι`, has covolume `1`. -/
private theorem covolume_unscaledRealLattice_top :
    ZLattice.covolume (unscaledRealLattice m (⊤ : AddSubgroup (ι → ZMod m))) = 1 := by
  classical
  have hbox : Matrix.of ⇑(Pi.basisFun ℝ ι) = 1 := by
    ext i j
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  simp only [unscaledRealLattice_top]
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _ MeasureTheory.volume
    (ZSpan.isAddFundamentalDomain (Pi.basisFun ℝ ι) MeasureTheory.volume),
    ZSpan.volume_real_fundamentalDomain, hbox, Matrix.det_one, abs_one]

variable [NeZero m]

/-- **The covolume of the unscaled Construction A lattice** is the index of the code. -/
@[simp]
theorem covolume_unscaledRealLattice (C : AddSubgroup (ι → ZMod m)) :
    ZLattice.covolume (unscaledRealLattice m C) = C.index := by
  have hle : unscaledRealLattice m C ≤ unscaledRealLattice m (⊤ : AddSubgroup (ι → ZMod m)) :=
    (unscaledRealLattice_le_unscaledRealLattice_iff m).mpr le_top
  have hinj : Function.Injective
      (((Algebra.linearMap ℚ ℝ).compLeft ι).restrictScalars ℤ) :=
    Function.Injective.piMap fun _ ↦ Rat.cast_injective
  refine (ZLattice.covolume_eq_relIndex_mul_covolume hle).trans ?_
  rw [covolume_unscaledRealLattice_top, mul_one, unscaledRealLattice_eq_map,
    unscaledRealLattice_eq_map, Submodule.map_toAddSubgroup, Submodule.map_toAddSubgroup,
    AddSubgroup.relIndex_map_map_of_injective _ _ hinj, relIndex_lattice,
    AddSubgroup.relIndex_top_right]

/-- The covolume of the unscaled Construction A lattice times the number of codewords is
`m ^ #ι`. -/
theorem covolume_unscaledRealLattice_mul_natCard (C : AddSubgroup (ι → ZMod m)) :
    ZLattice.covolume (unscaledRealLattice m C) * Nat.card C = (m : ℝ) ^ Fintype.card ι := by
  rw [covolume_unscaledRealLattice, ← Nat.cast_mul, C.index_mul_card, Nat.card_fun,
    Nat.card_zmod, Nat.card_eq_fintype_card, Nat.cast_pow]

/-- **The covolume of the normalized Construction A lattice** is the index of the code divided
by `(√m) ^ #ι`. -/
@[simp]
theorem covolume_realLattice (C : AddSubgroup (ι → ZMod m)) :
    ZLattice.covolume (realLattice m C) = C.index / Real.sqrt (m : ℝ) ^ Fintype.card ι := by
  rw [realLattice_eq_inv_sqrt_smul,
    ZLattice.covolume_smul (unscaledRealLattice m C) MeasureTheory.volume,
    covolume_unscaledRealLattice, finrank_fintype_fun_eq_card, abs_inv,
    abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, inv_mul_eq_div]

section Prime

variable {p : ℕ} [Fact p.Prime]

/-- For a linear code of dimension `k` and length `n` over `ZMod p`, the unscaled Construction A
lattice has covolume `p ^ (n - k)`. -/
theorem covolume_unscaledRealLattice_of_prime (C : Submodule (ZMod p) (ι → ZMod p)) :
    ZLattice.covolume (unscaledRealLattice p C.toAddSubgroup) =
      (p : ℝ) ^ (Fintype.card ι - finrank (ZMod p) C) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [covolume_unscaledRealLattice, Submodule.toAddSubgroup_index_eq_pow_finrank_sub,
    finrank_fintype_fun_eq_card, Nat.card_zmod, Nat.cast_pow]

/-- For a linear code of dimension `k` and length `n` over `ZMod p`, the normalized
Construction A lattice has covolume `p ^ (n / 2 - k)`. -/
theorem covolume_realLattice_of_prime (C : Submodule (ZMod p) (ι → ZMod p)) :
    ZLattice.covolume (realLattice p C.toAddSubgroup) =
      (p : ℝ) ^ ((Fintype.card ι : ℝ) / 2 - finrank (ZMod p) C) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hle : finrank (ZMod p) C ≤ Fintype.card ι :=
    C.finrank_le.trans (finrank_fintype_fun_eq_card (ZMod p)).le
  rw [covolume_realLattice, Submodule.toAddSubgroup_index_eq_pow_finrank_sub,
    finrank_fintype_fun_eq_card, Nat.card_zmod, Nat.cast_pow, Real.sqrt_eq_rpow,
    ← Real.rpow_natCast (p : ℝ), ← Real.rpow_natCast ((p : ℝ) ^ (1 / 2 : ℝ)),
    ← Real.rpow_mul hp.le, ← Real.rpow_sub hp, Nat.cast_sub hle]
  congr 1
  ring

end Prime

end TauCeti.ConstructionA
