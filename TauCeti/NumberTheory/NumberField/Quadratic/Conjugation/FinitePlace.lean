/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.RamificationInertia.Inertia
public import Mathlib.RingTheory.RamificationInertia.Ramification
public import TauCeti.RingTheory.DedekindDomain.HeightOneSpectrumAction
import TauCeti.FieldTheory.Galois.Basic
import TauCeti.NumberTheory.NumberField.PrimeIdeal
import TauCeti.NumberTheory.RamificationInertia.Galois

/-!
# Conjugation and the finite places of a quadratic field

Let `L` be a quadratic number field and `τ` its nontrivial automorphism. The places of `L` above a
rational prime `p` are `v` and `τ • v`, for any one place `v` above `p`. They are different exactly
when `p` splits, that is, when `v` has ramification index and residue degree one.

## Main results

* `TauCeti.NumberField.ramificationIdx_mul_inertiaDeg_eq_ite`: `e(v) f(v)` is `2` if `τ • v = v`,
  and `1` otherwise.
* `TauCeti.NumberField.natCast_mem_asIdeal_iff_eq_or_eq_smul`: the places above `p` are `v` and
  `τ • v`.
-/

public section

open IsDedekindDomain NumberField
open scoped Pointwise

namespace TauCeti.NumberField

variable {L : Type*} [Field L] [NumberField L] {τ : L ≃ₐ[ℚ] L} (v : HeightOneSpectrum (𝓞 L))

open Classical in
/-- **Decomposition of a place of a quadratic field.** In a quadratic field with conjugation `τ`,
the product of the ramification index and the residue degree of a finite place `v` over `ℤ` is `2`
if `τ • v = v`, and `1` otherwise. -/
theorem ramificationIdx_mul_inertiaDeg_eq_ite (hL : Module.finrank ℚ L = 2) (hτ : τ ≠ 1) :
    v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ = if τ • v = v then 2 else 1 := by
  have : Algebra.IsQuadraticExtension ℚ L := ⟨hL⟩
  rw [← Ideal.card_stabilizer_eq_ramificationIdx_mul_inertiaDeg (R := ℤ) (G := L ≃ₐ[ℚ] L),
    ← HeightOneSpectrum.stabilizer_eq_stabilizer_asIdeal]
  split_ifs with h
  · rw [show MulAction.stabilizer (L ≃ₐ[ℚ] L) v = ⊤ from ?_, Subgroup.card_top,
      IsGalois.card_aut_eq_finrank, hL]
    refine eq_top_iff.mpr fun σ _ ↦ ?_
    rcases Algebra.IsQuadraticExtension.algEquiv_eq_one_or_eq ℚ L hτ σ with rfl | rfl
    · exact one_mem _
    · exact h
  · refine Subgroup.card_eq_one.mpr (eq_bot_iff.mpr fun σ hσ ↦ ?_)
    rcases Algebra.IsQuadraticExtension.algEquiv_eq_one_or_eq ℚ L hτ σ with rfl | rfl
    · exact one_mem _
    · exact absurd hσ h

/-- **The places above a prime in a quadratic field.** In a quadratic field with conjugation `τ`,
the places above `p` are `v` and `τ • v`, for any one place `v` above `p`. -/
theorem natCast_mem_asIdeal_iff_eq_or_eq_smul {p : ℕ} [Fact p.Prime]
    [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] (hL : Module.finrank ℚ L = 2) (hτ : τ ≠ 1)
    {v' : HeightOneSpectrum (𝓞 L)} : (p : 𝓞 L) ∈ v'.asIdeal ↔ v' = v ∨ v' = τ • v := by
  have : Algebra.IsQuadraticExtension ℚ L := ⟨hL⟩
  rw [← liesOver_span_natCast_iff v'.isPrime.ne_top, Ideal.liesOver_iff,
    Ideal.over_def v.asIdeal (Ideal.span {(p : ℤ)}), eq_comm,
    ← HeightOneSpectrum.mem_orbit_iff_under_asIdeal_eq (G := L ≃ₐ[ℚ] L)]
  constructor
  · rintro ⟨σ, rfl⟩
    rcases Algebra.IsQuadraticExtension.algEquiv_eq_one_or_eq ℚ L hτ σ with rfl | rfl
    · exact .inl (one_smul _ _)
    · exact .inr rfl
  · rintro (rfl | rfl)
    · exact MulAction.mem_orbit_self _
    · exact MulAction.mem_orbit _ _

end TauCeti.NumberField
