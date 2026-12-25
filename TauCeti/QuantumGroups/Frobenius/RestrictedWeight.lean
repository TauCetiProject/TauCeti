/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.RestrictedWeight
public import TauCeti.QuantumGroups.Frobenius.ModifiedDatum

/-!
# Restricted weights and the modified weight lattice

Let `D` be a symmetrizable Cartan datum with weight lattice `X`, and let `L ≥ 1`. The quantum
Steinberg tensor product theorem uses the Frobenius orders `ℓᵢ` and the modified weight lattice
`X* = {λ' | ∀ i, ℓᵢ ∣ ⟨λ', hᵢ⟩}`. If every family of integers is the family `(⟨λ, hᵢ⟩)ᵢ` of exactly
one weight `λ`, as for a simply connected semisimple root datum, then every weight is `λ₀ + λ'` for
exactly one `λ₀` with `0 ≤ ⟨λ₀, hᵢ⟩ < ℓᵢ` for every `i` and one `λ' ∈ X*`. For `L` coprime to the
symmetrizers this is the decomposition `λ₀ + L λ₁`.

## Main results

* `TauCeti.CartanDatum.existsUnique_isRestricted_add_mem_modifiedWeightLattice`: for `L > 0`, the
  decomposition `λ = λ₀ + λ'` with `λ' ∈ X*` exists and is unique, if every family of integers is
  `(⟨λ, hᵢ⟩)ᵢ` for exactly one weight `λ`.

## References

* H. H. Andersen, K. X. Wen, *Representations of quantum algebras. The mixed case*, J. reine angew.
  Math. 427 (1992), 35--50, §1.10.
-/

public section

namespace TauCeti

namespace CartanDatum

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {D : CartanDatum ι X Y} {L : ℕ}

/-- **The decomposition `λ = λ₀ + λ'`** of a weight, with `0 ≤ ⟨λ₀, hᵢ⟩ < ℓᵢ` for every `i` and `λ'`
in the modified weight lattice, exists and is unique if `0 < L` and every family of integers is
`(⟨λ, hᵢ⟩)ᵢ` for exactly one weight `λ`. If `L` is coprime to the symmetrizers, then `ℓᵢ = L` and
`X* = L X` by `Nondivisible.mem_modifiedWeightLattice_iff_exists_nsmul`, and this is
`existsUnique_isRestricted_add_nsmul`. -/
theorem existsUnique_isRestricted_add_mem_modifiedWeightLattice (hL : 0 < L)
    (hD : Function.Bijective D.coweight) (lam : X) :
    ∃! p : X × X, D.IsRestricted (D.frobeniusOrder L) p.1 ∧ p.2 ∈ D.modifiedWeightLattice L ∧
      p.1 + p.2 = lam := by
  obtain ⟨lam₀, h, mu, hmu, heq⟩ := exists_isRestricted_add (D.frobeniusOrder_pos hL) hD.2 lam
  refine ⟨(lam₀, mu), ⟨h, ?_, heq⟩, fun p hp => ?_⟩
  · simp_rw [mem_modifiedWeightLattice_iff, ← coweight_def]
    exact hmu
  · have hp2 := hp.2.1
    simp_rw [mem_modifiedWeightLattice_iff, ← coweight_def] at hp2
    have h1 := hp.1.eq_and_eq_of_add_eq_add hD.1 h hp2 hmu (hp.2.2.trans heq.symm)
    exact Prod.ext h1.1 h1.2

end CartanDatum

end TauCeti
