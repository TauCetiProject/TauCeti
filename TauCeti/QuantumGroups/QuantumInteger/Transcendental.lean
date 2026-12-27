/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import TauCeti.QuantumGroups.QuantumInteger.Basic

/-!
# Transcendental elements are generic quantum parameters

An element of a ring which is transcendental over a nontrivial commutative ring is not zero and not
a root of unity, so it is a generic quantum parameter. The example is the variable of a field of
rational functions, in any characteristic.

## Main results

* `Transcendental.isGenericQuantumParameter`: a transcendental element is a generic parameter.
* `TauCeti.isGenericQuantumParameter_ratFunc_X`: the variable of `k(X)` is a generic parameter.
-/

public section

/-- An element of a ring which is transcendental over some nontrivial commutative ring is a generic
quantum parameter: it is not zero and not a root of unity. -/
theorem Transcendental.isGenericQuantumParameter {k K : Type*} [CommRing k] [Nontrivial k] [Ring K]
    [Algebra k K] {q : K} (hq : Transcendental k q) : TauCeti.IsGenericQuantumParameter q :=
  TauCeti.isGenericQuantumParameter_iff.mpr
    ⟨hq.ne_zero, fun _ hn h => hq.pow hn (by rw [h]; exact isAlgebraic_one)⟩

/-- The variable of the field of rational functions over an integral domain is a generic quantum
parameter. For the field `𝔽_p` this is the parameter `t` of `𝔽_p(t)`. -/
theorem TauCeti.isGenericQuantumParameter_ratFunc_X (k : Type*) [CommRing k] [IsDomain k] :
    IsGenericQuantumParameter (RatFunc.X : RatFunc k) :=
  (RatFunc.transcendental_X (K := k)).isGenericQuantumParameter
