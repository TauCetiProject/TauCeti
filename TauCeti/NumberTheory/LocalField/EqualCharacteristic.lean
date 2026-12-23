/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.NumberTheory.LocalField.Basic
public import TauCeti.RingTheory.Kaehler.PBasis
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import TauCeti.Algebra.CharP.Lemmas
import TauCeti.FieldTheory.Frobenius.Range
import TauCeti.NumberTheory.LocalField.Henselian
import TauCeti.RingTheory.DiscreteValuationRing.Frobenius

/-!
# Nonarchimedean local fields of characteristic `p`

Let `K` be a nonarchimedean local field of prime characteristic `p`. Its residue field also has
characteristic `p`. A uniformizer `ϖ` is a one-element `p`-basis of `K`, so `[K : K ^ p] = p`, the
absolute Kähler differentials `Ω[K⁄ℤ]` are a line over `K`, spanned by `dϖ`, and their exterior
powers of degree at least two vanish.

## Main results

* `TauCeti.charP_residueField_of_charP`: the residue field of `K` has characteristic `p`.
* `TauCeti.isPBasis_of_irreducible`: a uniformizer is a `p`-basis of `K`.
* `TauCeti.finrank_fieldRange_frobenius`: `[K : K ^ p] = p`.
* `TauCeti.finrank_kaehlerDifferential_int`,
  `TauCeti.subsingleton_exteriorPower_kaehlerDifferential_int`: `Ω[K⁄ℤ]` has dimension one, and
  `⋀ⁿ Ω[K⁄ℤ] = 0` for `n ≥ 2`.
-/

public section

open ValuativeRel KaehlerDifferential

namespace TauCeti

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] (p : ℕ) [Fact p.Prime] [CharP K p]

/-- The residue field of a nonarchimedean local field of characteristic `p` has characteristic
`p`. -/
theorem charP_residueField_of_charP : CharP 𝓀[K] p :=
  have : CharP 𝒪[K] p := (algebraMap 𝒪[K] K).charP Subtype.val_injective p
  charP_of_ringHom_of_prime (IsLocalRing.residue 𝒪[K]) p

variable {K} in
/-- A natural number prime to the characteristic `p` of a nonarchimedean local field is invertible
in the residue field. -/
theorem natCast_residueField_ne_zero_of_coprime {m : ℕ} (hm : m.Coprime p) : (m : 𝓀[K]) ≠ 0 := by
  have := charP_residueField_of_charP K p
  exact (isUnit_natCast_of_coprime p hm).ne_zero

variable {K} in
/-- A uniformizer of a nonarchimedean local field `K` of characteristic `p` is a one-element
`p`-basis of `K`. -/
theorem isPBasis_of_irreducible {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ) :
    IsPBasis p fun _ : Unit ↦ (ϖ : K) := by
  have := charP_residueField_of_charP K p
  have : IsAdicComplete 𝓂[K] 𝒪[K] := by simpa using isAdicComplete_maximalIdeal_pow_succ K 0
  exact hϖ.isPBasis_algebraMap (K := K) p

omit [Fact p.Prime] [CharP K p] in
/-- A nonarchimedean local field `K` of exponential characteristic `p` satisfies
`[K : K ^ p] = p`. -/
theorem finrank_fieldRange_frobenius [ExpChar K p] :
    Module.finrank (frobenius K p).fieldRange K = p := by
  cases ‹ExpChar K p› with
  | zero => exact finrank_fieldRange_frobenius_one K
  | prime hp =>
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
    simpa using (isPBasis_of_irreducible p hϖ).finrank_fieldRange_frobenius

include p in
/-- The absolute Kähler differentials of a nonarchimedean local field of characteristic `p` are
one-dimensional. -/
theorem finrank_kaehlerDifferential_int : Module.finrank K Ω[K⁄ℤ] = 1 := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  rw [Module.finrank_eq_card_basis ((isPBasis_of_irreducible p hϖ).kaehlerBasis (R := ℤ)
    fun m ↦ by simp), Fintype.card_unit]

include p in
/-- The absolute Kähler differentials of degree `n ≥ 2` of a nonarchimedean local field of
characteristic `p` vanish. -/
theorem subsingleton_exteriorPower_kaehlerDifferential_int {n : ℕ} (hn : 2 ≤ n) :
    Subsingleton (⋀[K]^n Ω[K⁄ℤ]) := by
  have h := finrank_kaehlerDifferential_int K p
  have : Module.Finite K Ω[K⁄ℤ] := Module.finite_of_finrank_pos (by simp [h])
  exact Module.finrank_zero_iff.1 (by
    rw [exteriorPower.finrank_eq, h, Nat.choose_eq_zero_of_lt hn])

end TauCeti
