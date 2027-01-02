/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.Algebra.Field.ZMod
public import TauCeti.RingTheory.Polynomial.Truncated.Basic
public import TauCeti.RingTheory.RingHom.Free
import TauCeti.Algebra.CharP.Frobenius.Flat
import TauCeti.RingTheory.AdjoinRoot.Basic

/-!
# Frobenius on `𝔽_p[x]/(x^p)` is neither injective nor free

For any prime `p`, let `B = 𝔽_p[x]/(x^p)`. The Frobenius endomorphism `F : B →+* B` sends the
nonzero class `x` to `x^p = 0`, so `F` is not injective. A free ring homomorphism is flat and a flat
Frobenius is injective (`TauCeti.injective_frobenius_of_flat`), so `B` is not free as a module over
itself through `F`; that is, the affine pushforward `F_* B` is not a free `B`-module. This contrasts
with smooth `𝔽_p`-algebras. This file does not prove that `B` is non-smooth or compute the kernel of
its Kähler differential.

## Main results

* `TauCeti.Examples.TruncatedPolyFrobenius.frobenius_x`: `F(x) = 0`.
* `TauCeti.Examples.TruncatedPolyFrobenius.not_injective_frobenius`: `F : B →+* B` is not injective.
* `TauCeti.Examples.TruncatedPolyFrobenius.not_free_frobenius`: `F : B →+* B` is not free.
-/

public section

open Polynomial

namespace TauCeti.Examples.TruncatedPolyFrobenius

variable (p : ℕ) [Fact p.Prime]

/-- The truncated polynomial ring `B = 𝔽_p[x]/(x^p)` over `ZMod p`. -/
abbrev B := AdjoinRoot (X ^ p : (ZMod p)[X])

/-- The generator `x` of `B = 𝔽_p[x]/(x^p)`. It is nonzero (`AdjoinRoot.root_X_pow_ne_zero`) and
satisfies `x ^ p = 0` (`AdjoinRoot.root_X_pow_pow_eq_zero`). -/
noncomputable abbrev x : B p := AdjoinRoot.root (X ^ p : (ZMod p)[X])

/-- The Frobenius endomorphism of `𝔽_p[x]/(x^p)` sends `x` to `x^p = 0`. -/
theorem frobenius_x : frobenius (B p) p (x p) = 0 := by
  rw [frobenius_def, AdjoinRoot.root_X_pow_pow_eq_zero]

/-- The Frobenius endomorphism of `𝔽_p[x]/(x^p)` is not injective. -/
theorem not_injective_frobenius : ¬Function.Injective (frobenius (B p) p) := fun hinj ↦
  AdjoinRoot.root_X_pow_ne_zero (Fact.out : p.Prime).one_lt
    (hinj (by rw [frobenius_x, map_zero]))

/-- The Frobenius endomorphism of `B = 𝔽_p[x]/(x^p)` is not free: the Frobenius pushforward `F_* B`
is not a free `B`-module. -/
theorem not_free_frobenius : ¬(frobenius (B p) p).Free := fun h ↦
  not_injective_frobenius p (TauCeti.injective_frobenius_of_flat p h.flat)

end TauCeti.Examples.TruncatedPolyFrobenius
