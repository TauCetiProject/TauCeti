/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Trace.Defs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Trace.Basic
import TauCeti.Algebra.Group.AddChar.Basic
import TauCeti.LinearAlgebra.Trace.RestrictScalars

/-!
# Additive characters composed with traces along a tower

For a tower `F ⊆ K ⊆ L` and an additive character `ψ` of `F`, the character `ψ ∘ Tr_{L/F}` of `L`
is obtained in two steps, as `(ψ ∘ Tr_{K/F}) ∘ Tr_{L/K}`. Over finite fields, with `ψ` a character
of the prime field, this says that the characters `ψ_k = ψ ∘ Tr_{k/𝔽_p}` used by the finite
Fourier transform are compatible with extension of the base field: `ψ_{k'} = ψ_k ∘ Tr_{k'/k}`.

A character of the form `ψ(x) = ζ ^ Tr(x)` of a finite field `F` of characteristic `p`, with `Tr`
the trace to `𝔽_p`, forces `ζ ^ p = 1`: the trace is surjective, so `ζ` is a value of `ψ`, and
`p` kills `F`.

## Main results

* `AddChar.compAddMonoidHom_trace_compAddMonoidHom_trace`: for a tower of free extensions
  `F ⊆ K ⊆ L`, the character `ψ ∘ Tr_{L/F}` is `(ψ ∘ Tr_{K/F}) ∘ Tr_{L/K}`.
* `AddChar.pow_eq_one_of_apply_eq_pow_trace`: if `ψ(x) = ζ ^ Tr(x)` for a character `ψ` of a
  finite field of characteristic `p`, then `ζ ^ p = 1`.
-/

public section

namespace AddChar

/-- **Transitivity of trace characters.** For a tower `F ⊆ K ⊆ L` of free extensions, the
character `ψ ∘ Tr_{L/F}` of `L` is `(ψ ∘ Tr_{K/F}) ∘ Tr_{L/K}`. -/
@[simp]
theorem compAddMonoidHom_trace_compAddMonoidHom_trace {F K L M : Type*} [CommRing F] [CommRing K]
    [CommRing L] [Algebra F K] [Algebra K L] [Algebra F L] [IsScalarTower F K L]
    [Module.Free F K] [Module.Free K L] [Monoid M] (ψ : AddChar F M) :
    (ψ.compAddMonoidHom (Algebra.trace F K).toAddMonoidHom).compAddMonoidHom
        (Algebra.trace K L).toAddMonoidHom =
      ψ.compAddMonoidHom (Algebra.trace F L).toAddMonoidHom := by
  ext x
  simp [TauCeti.Algebra.trace_trace_of_free]

/-- If an additive character `ψ` of a finite field `F` of characteristic `p` is `ψ(x) = ζ ^ Tr(x)`,
with `Tr` the trace to `𝔽_p`, then `ζ ^ p = 1`, since `ψ` takes the value `ζ` where the trace is
`1`. -/
theorem pow_eq_one_of_apply_eq_pow_trace {p : ℕ} [Fact p.Prime] {F M : Type*} [Field F]
    [Finite F] [Algebra (ZMod p) F] [Monoid M] {ψ : AddChar F M} {ζ : M}
    (hψ : ∀ x, ψ x = ζ ^ (Algebra.trace (ZMod p) F x).val) : ζ ^ p = 1 := by
  have : CharP F p := charP_of_injective_algebraMap' (ZMod p) p
  obtain ⟨x, hx⟩ := Algebra.trace_surjective (ZMod p) F 1
  -- `ζ = ψ x` for an `x` of trace `1`, and the values of `ψ` are `p`-th roots of unity.
  have h : ψ x = ζ := by simp [hψ, hx, ZMod.val_one]
  exact h ▸ ψ.pow_char_eq_one p x

end AddChar
