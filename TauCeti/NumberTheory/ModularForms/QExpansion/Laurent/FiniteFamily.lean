/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.QExpansion.Laurent

/-! # Common pole bounds for finite families of Laurent expansions

One exponent bounds the pole orders of finitely many cusp functions, so all their Laurent
coefficients below its negative vanish. This lets one clear the poles of every coordinate
of a vector-valued function by the same power of the cusp parameter.
-/

public noncomputable section
open UpperHalfPlane
namespace TauCeti.UpperHalfPlane

/-- The orders at zero of a finite family of cusp functions have a common lower bound. -/
theorem exists_forall_neg_le_meromorphicOrderAt_cuspFunction {ι : Type*} [Finite ι]
    (w : ℝ) (f : ι → ℍ → ℂ) :
    ∃ K : ℕ, ∀ i, ((-K : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (cuspFunction w (f i)) 0 := by
  classical
  let := Fintype.ofFinite ι
  choose k hk using fun i ↦ exists_neg_le_meromorphicOrderAt_cuspFunction w (f i)
  let K := Finset.univ.sup k
  refine ⟨K, fun i ↦ le_trans ?_ (hk i)⟩
  exact WithTop.coe_le_coe.mpr (by
    have hki : k i ≤ K := Finset.le_sup (Finset.mem_univ i)
    omega)

/-- The Laurent coefficients of a finite family vanish below a common lower bound. -/
theorem exists_forall_laurentQExpansion_coeff_eq_zero_of_lt_neg {ι : Type*} [Finite ι]
    (w : ℝ) (f : ι → ℍ → ℂ) :
    ∃ K : ℕ, ∀ i n, n < -(K : ℤ) → (laurentQExpansion w (f i)).coeff n = 0 := by
  obtain ⟨K, hK⟩ := exists_forall_neg_le_meromorphicOrderAt_cuspFunction w f
  exact ⟨K, fun i _ hn ↦ laurentQExpansion_coeff_eq_zero_of_lt_neg (hK i) hn⟩

end TauCeti.UpperHalfPlane
