/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.KrullTopology
public import TauCeti.FieldTheory.Kummer.Degree
import TauCeti.FieldTheory.KrullTopology

/-!
# Continuity of Kummer characters

Let `K` be a field containing the `n`-th roots of unity and `y ≠ 0` an `n`-th root, in an
extension `F` of `K`, of an element of `K`. The kernel of the Kummer character `σ ↦ σ y / y` of
`Gal(F/K)` is the stabilizer of `y`, which is open for the Krull topology because `y` is integral
over `K`. The extension `F/K` need not be algebraic.

## Main results

* `TauCeti.isOpen_ker_kummerCharacterOfPowEq`: Kummer characters have open kernel.
-/

public section

namespace TauCeti

/-- **Kummer characters are continuous**: the Kummer character of a nonzero `n`-th root `y` of an
element of `K` has open kernel for the Krull topology, namely the stabilizer of `y`. -/
theorem isOpen_ker_kummerCharacterOfPowEq {K F : Type*} [Field K] [Field F] [Algebra K F]
    {n : ℕ} [NeZero n] [HasEnoughRootsOfUnity K n] {y : F} {a : K} (hy0 : y ≠ 0)
    (hy : y ^ n = algebraMap K F a) :
    IsOpen ((kummerCharacterOfPowEq hy0 hy).ker : Set (F ≃ₐ[K] F)) := by
  have hint : IsIntegral K y := .of_pow (NeZero.pos n) (hy ▸ isIntegral_algebraMap)
  convert hint.isLocallyConstant_apply.isOpen_fiber y using 1
  ext σ
  rw [SetLike.mem_coe, MonoidHom.mem_ker, Subtype.ext_iff, Units.ext_iff,
    coe_kummerCharacterOfPowEq_apply, OneMemClass.coe_one, Units.val_one, div_eq_one_iff_eq hy0,
    Set.mem_ofPred_eq]

end TauCeti
