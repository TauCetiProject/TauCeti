/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.Algebra.CharP.Subring
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finiteness
import TauCeti.Algebra.CharP.LocalRing
import TauCeti.LinearAlgebra.ExteriorPower.Invertible
import TauCeti.NumberTheory.LocalField.Henselian
import TauCeti.RingTheory.DiscreteValuationRing.Frobenius
import TauCeti.RingTheory.Kaehler.PBasis
import TauCeti.RingTheory.Valuation.Basic

/-!
# Nonarchimedean local fields of characteristic `p`

Let `K` be a nonarchimedean local field of prime characteristic `p`. A uniformizer is a one-element
`p`-basis of `K` (`Irreducible.isPBasis_algebraMap`), so `[K : K ^ p] = p`, the absolute Kähler
differentials `Ω[K⁄ℤ]` are a line over `K`, and their exterior powers of degree at least two vanish.

## Main results

* `TauCeti.IsNonarchimedeanLocalField.finrank_fieldRange_frobenius`: `[K : K ^ p] = p`.
* `TauCeti.IsNonarchimedeanLocalField.exists_natCard_residueField_eq_pow`: if `K` contains a finite
  field `k`, the cardinality of the residue field is a positive power of `#k`.
* `TauCeti.IsNonarchimedeanLocalField.finrank_kaehlerDifferential_int_of_charP`,
  `TauCeti.IsNonarchimedeanLocalField.subsingleton_exteriorPower_kaehlerDifferential_int_of_charP`:
  `Ω[K⁄ℤ]` has dimension one, and `⋀ⁿ Ω[K⁄ℤ] = 0` for `n ≥ 2`.
-/

public section

open ValuativeRel KaehlerDifferential

namespace TauCeti

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] (p : ℕ)

namespace IsNonarchimedeanLocalField

/-- A nonarchimedean local field `K` of exponential characteristic `p` satisfies
`[K : K ^ p] = p`. -/
theorem finrank_fieldRange_frobenius [ExpChar K p] :
    Module.finrank (frobenius K p).fieldRange K = p := by
  have : PerfectRing 𝓀[K] p := by
    cases ‹ExpChar K p› with
    | zero => infer_instance
    | prime hp =>
      have : Fact p.Prime := ⟨hp⟩
      infer_instance
  exact finrank_fieldRange_frobenius_of_isDiscreteValuationRing 𝒪[K] K p

omit p in
/-- If a nonarchimedean local field `K` contains a finite field `k`, the cardinality of its residue
field is a positive power of the cardinality of `k`. -/
theorem exists_natCard_residueField_eq_pow (k : Type*) [Field k] [Finite k] [Algebra k K] :
    ∃ d ≠ 0, Nat.card 𝓀[K] = Nat.card k ^ d := by
  -- Nonzero elements of `k` are roots of unity, so `k` lies in the ring of integers.
  have h (x : k) : algebraMap k K x ∈ 𝒪[K] := by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · let := Fintype.ofFinite k
      refine (Valuation.mem_integer_iff _ _).2 (Valuation.map_eq_one_of_pow_eq_one _
        (Nat.sub_ne_zero_of_lt (Finite.one_lt_card (α := k))) ?_).le
      rw [← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card_sub_one_eq_one x hx, map_one]
  let := ((IsLocalRing.residue 𝒪[K]).comp ((algebraMap k K).codRestrict 𝒪[K] h)).toAlgebra
  exact ⟨_, Module.finrank_pos.ne', Module.natCard_eq_pow_finrank (K := k)⟩

variable [Fact p.Prime] [CharP K p]

include p

/-- The absolute Kähler differentials of a nonarchimedean local field of characteristic `p` are
one-dimensional. -/
theorem finrank_kaehlerDifferential_int_of_charP : Module.finrank K Ω[K⁄ℤ] = 1 := by
  rw [← log_finrank_fieldRange_frobenius_eq_finrank_kaehlerDifferential p ℤ K fun m ↦ by simp,
    finrank_fieldRange_frobenius]
  simpa using Nat.log_pow (Fact.out : p.Prime).one_lt 1

/-- The absolute Kähler differentials of degree `n ≥ 2` of a nonarchimedean local field of
characteristic `p` vanish. -/
theorem subsingleton_exteriorPower_kaehlerDifferential_int_of_charP {n : ℕ} (hn : 2 ≤ n) :
    Subsingleton (⋀[K]^n Ω[K⁄ℤ]) := by
  have h := finrank_kaehlerDifferential_int_of_charP K p
  have : Module.Finite K Ω[K⁄ℤ] := Module.finite_of_finrank_pos (by simp [h])
  exact exteriorPower.subsingleton_of_finrank_lt (by omega)

end IsNonarchimedeanLocalField

end TauCeti
