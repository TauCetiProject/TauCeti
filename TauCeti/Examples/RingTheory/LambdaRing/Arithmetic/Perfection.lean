/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.RingTheory.LambdaRing.Arithmetic.MvPolynomial
import TauCeti.RingTheory.LambdaRing.Arithmetic.Perfection

/-!
# Checks for arithmetic perfection

The Adams operations of `ℤ` are the identity, so `ℤ` is perfect and the canonical map
`ℤ → ℤ^perf` is bijective. This is not characteristic `p` perfection, which does not apply to `ℤ`
at all. The toric ring `ℤ[T]` is not perfect: `T` is not in the image of `ψ_2 : T ↦ T²`, as
evaluating at `T = 1` and `T = -1` shows. So `ℤ[T] → ℤ[T]^perf` is not bijective, although it is
injective, since every `ψ_n` of `ℤ[T]` is.
-/

open TauCeti ArithmeticLambdaStructure MvPolynomial MonoidHom

-- `ℤ` is perfect, and is its own arithmetic perfection.
example : int.IsPerfect :=
  isPerfect_iff.2 fun n ↦ by simpa using Function.bijective_id

example : Function.Bijective (PNatColimit.of int.adamsMonoidHom) :=
  Perfection.of_bijective_iff.2 <| isPerfect_iff.2 fun n ↦ by simpa using Function.bijective_id

-- `T` has no preimage under `ψ_2` on `ℤ[T]`: if `f(T²) = T`, then `f(1) = 1` and `f(1) = -1`.
example : ¬ (int.mvPolynomial Unit).IsPerfect := fun h ↦ by
  obtain ⟨f, hf⟩ := (h.bijective 2).2 (X ())
  have hev (x : ℤ) :
      eval (fun _ ↦ x) ((int.mvPolynomial Unit).adams 2 f) = eval (fun _ ↦ x ^ 2) f := by
    simp [mvPolynomial_adams_apply, Pi.pow_def]
  have h1 := hev 1
  have h2 := hev (-1)
  rw [hf] at h1 h2
  norm_num at h1 h2
  lia

-- The canonical map `ℤ[T] → ℤ[T]^perf` is injective, but not bijective.
example : Function.Injective (PNatColimit.of (int.mvPolynomial Unit).adamsMonoidHom) :=
  PNatColimit.of_injective_iff.2 fun n f g hfg ↦
    expand_injective n.pos (by simpa [mvPolynomial_adams_apply, MvPolynomial.map_id] using hfg)
