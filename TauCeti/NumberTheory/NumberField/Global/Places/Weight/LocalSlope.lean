/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Places.LocalDegree

/-!
# Local slope sums above a place

For a Galois extension of number fields, the places above one place form an orbit.
If conjugation permutes a finite family of weights with their multiplicities, the sum of
their values divided by the local degree depends only on the place downstairs.
For rational global weights one takes the value of each weight at the chosen place.
Neither finite support nor the degree-zero condition enters this local assertion.
-/

public section

open NumberField IsDedekindDomain
open scoped Pointwise

namespace TauCeti.GlobalNumberFields.Place

variable {K L : Type*} [Field K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]

/-- Two places above the same place are conjugate, at finite and infinite places alike. -/
theorem exists_smul_eq_of_under_eq {v w : Place L} (h : under K v = under K w) :
    ∃ σ : L ≃ₐ[K] L, σ • v = w := by
  cases v <;> cases w <;> simp only [under_inl, under_inr] at h
  · have : CharZero K := (algebraMap K L).charZero
    have : NumberField K := NumberField.of_tower ℚ L K
    obtain ⟨σ, hσ⟩ := MulAction.mem_orbit_iff.mp
      ((HeightOneSpectrum.mem_orbit_iff_under_eq (G := L ≃ₐ[K] L)).mpr
        (Sum.inl.inj h).symm)
    exact ⟨σ, by rw [Sum.smul_inl, hσ]⟩
  · cases h
  · cases h
  · obtain ⟨σ, hσ⟩ := InfinitePlace.exists_smul_eq_of_comap_eq (Sum.inr.inj h)
    exact ⟨σ, by rw [Sum.smul_inr, hσ]⟩

/-- The sum of slopes with multiplicity is independent of the place over the base place.
Each automorphism need only admit a permutation preserving the weights and multiplicities.
The permutations need not define an action on the index type. -/
theorem sum_div_localDegree_eq_of_under_eq {ι R : Type*} [Fintype ι] [DivisionSemiring R]
    (a : ι → Place L → R) (m : ι → ℕ)
    (hinv : ∀ σ : L ≃ₐ[K] L, ∃ e : Equiv.Perm ι,
      (∀ i, m (e i) = m i) ∧ ∀ i v, a (e i) (σ • v) = a i v)
    {v w : Place L} (h : under K v = under K w) :
    ∑ i, m i • (a i v / localDegree K v) = ∑ i, m i • (a i w / localDegree K w) := by
  obtain ⟨σ, rfl⟩ := exists_smul_eq_of_under_eq h
  obtain ⟨e, hm, ha⟩ := hinv σ
  refine Fintype.sum_equiv e _ _ fun i ↦ ?_
  rw [hm, ha, localDegree_smul]

end TauCeti.GlobalNumberFields.Place
