/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection

/-!
# General linear groups of degree at least two and rings without zero divisors

* `MonoidHom.not_injective_generalLinearGroup_of_noZeroDivisors`: over a nontrivial
  ring, a general linear group of finite degree at least two does not embed multiplicatively
  in a ring without zero divisors. This distinguishes it from the units of a division algebra.

## References

* T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016), §1,
  for the application to pure inner forms.
-/

public section

namespace MonoidHom

/-- No monoid homomorphism from a general linear group of finite degree at least two over a
nontrivial ring to a ring without zero divisors is injective. -/
theorem not_injective_generalLinearGroup_of_noZeroDivisors {ι R D : Type*}
    [Fintype ι] [DecidableEq ι] [Nontrivial ι] [Ring R] [Nontrivial R]
    [Ring D] [NoZeroDivisors D]
    (f : Matrix.GeneralLinearGroup ι R →* D) : ¬ Function.Injective f := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  let s := TauCeti.permutationGL (k := R) (Equiv.swap i j)
  let t := TauCeti.transvectionUnit hij (1 : R)
  have hs : s ^ 2 = 1 := by simp [s, pow_two]
  have hsq : f s ^ 2 = 1 := by rw [← map_pow, hs, map_one]
  have hcomm : f (s * t) = f (t * s) := by
    rcases sq_eq_one_iff.mp hsq with h | h <;> simp [h]
  intro hf
  have he := congrArg (fun g : Matrix.GeneralLinearGroup ι R => (g : Matrix ι ι R) i i)
    (hf hcomm)
  have hswap : (s : Matrix ι ι R) = Matrix.swap R i j := by
    simp only [s, TauCeti.permutationGL_coe, Equiv.swap_inv, Matrix.swap]
  simp only [Units.val_mul, hswap] at he
  simp [t, hij, hij.symm] at he

end MonoidHom
