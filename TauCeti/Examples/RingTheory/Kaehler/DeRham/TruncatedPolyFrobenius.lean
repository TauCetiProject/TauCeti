/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.RingTheory.AdjoinRoot

/-!
# Non-smooth Frobenius counterexample on `𝔽_p[x]/(x^p)`

For any prime `p`, let `B = 𝔽_p[x]/(x^p)`. The Frobenius endomorphism `F : B →+* B` sends `x` to
`x^p = 0`, so `F` has nonzero kernel containing `x`. Viewing `B` as a `B`-module via `F`
(the affine pushforward `F_* B`), `F_* B` is nontrivial yet annihilated by the nonzero element `x`,
and therefore is not a free `B`-module. This contrasts with the injectivity of Frobenius on
smooth `𝔽_p`-algebras. This file does not prove that `B` is non-smooth or compute the kernel of
its Kähler differential.

## Main results

* `x_ne_zero`: the generator `x` of `B = 𝔽_p[x]/(x^p)` is nonzero.
* `frobenius_x`: `F(x) = 0`.
* `not_injective_frobenius`: `F : B →+* B` is not injective.
* `not_free_frobMod`: `F_* B` is not a free `B`-module.
-/

public section
namespace TauCeti.Examples.TruncatedPolyFrobenius
noncomputable section
variable (p : ℕ) [Fact p.Prime]

/-- The truncated polynomial ring `B = 𝔽_p[x]/(x^p)` over `ZMod p`. -/
abbrev B := AdjoinRoot (Polynomial.X ^ p : Polynomial (ZMod p))

/-- The generator `x` of `B = 𝔽_p[x]/(x^p)`. -/
def x : B p := AdjoinRoot.root (Polynomial.X ^ p : Polynomial (ZMod p))

private theorem of_injective :
    Function.Injective (AdjoinRoot.of (Polynomial.X ^ p : Polynomial (ZMod p))) :=
  AdjoinRoot.of.injective_of_degree_ne_zero (by
    rw [Polynomial.degree_X_pow]
    exact_mod_cast (Fact.out : p.Prime).ne_zero)

instance : Nontrivial (B p) := (of_injective p).nontrivial

instance : CharP (B p) p := charP_of_injective_ringHom (of_injective p) p

/-- The generator `x` of `𝔽_p[x]/(x^p)` is nonzero. -/
theorem x_ne_zero : x p ≠ 0 := by
  simpa only [x, AdjoinRoot.root] using
    (AdjoinRoot.mk_ne_zero_of_natDegree_lt (Polynomial.monic_X_pow p)
      (Polynomial.X_ne_zero : (Polynomial.X : Polynomial (ZMod p)) ≠ 0)
      (by simpa using (Fact.out : p.Prime).one_lt))

/-- The Frobenius endomorphism sends `x` to `x^p = 0`. -/
@[simp]
theorem frobenius_x : frobenius (B p) p (x p) = 0 := by
  rw [frobenius_def, x]
  simpa using AdjoinRoot.eval₂_root (Polynomial.X ^ p : Polynomial (ZMod p))

/-- The Frobenius endomorphism `F : 𝔽_p[x]/(x^p) →+* 𝔽_p[x]/(x^p)` is not injective. -/
theorem not_injective_frobenius : ¬Function.Injective (frobenius (B p) p) := fun hinj ↦
  x_ne_zero p (hinj (by rw [frobenius_x, map_zero]))

/-- `B` viewed as a `B`-module via `frobenius (B p) p` (the pushforward `F_* B`). -/
@[expose] def FrobMod : Type := B p
instance : AddCommGroup (FrobMod p) := inferInstanceAs (AddCommGroup (B p))
instance : Nontrivial (FrobMod p) := inferInstanceAs (Nontrivial (B p))
instance : Module (B p) (FrobMod p) := Module.compHom (B p) (frobenius (B p) p)

/-- The nonzero element `x` annihilates `F_* B`. -/
@[simp]
theorem x_smul_frobMod (m : FrobMod p) : x p • m = 0 := by
  let m' : B p := m
  change frobenius (B p) p (x p) * m' = 0
  rw [frobenius_x, zero_mul]

/-- The Frobenius pushforward `F_* B` is not a free `B`-module. -/
theorem not_free_frobMod : ¬Module.Free (B p) (FrobMod p) := by
  intro hfree
  let : Module.Free (B p) (FrobMod p) := hfree
  exact x_ne_zero p (FaithfulSMul.eq_of_smul_eq_smul (α := FrobMod p) fun m ↦ by
    rw [x_smul_frobMod, zero_smul])
end
end TauCeti.Examples.TruncatedPolyFrobenius
