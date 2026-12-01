/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.RingTheory.Artinian.Module
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Exists

/-!
# Joint eigenvectors from commuting families and eigenfunctionals

Let `φ : ι → Module.End K V` be a family of endomorphisms of a vector space `V` over a field `K`
that preserves a finite-dimensional subspace `S : Submodule K V` and commutes pairwise on `S`.

* `TauCeti.exists_ne_zero_forall_apply_eq_zero_of_isNilpotent`: over any field `K`, a pairwise-
  commuting family of nilpotent endomorphisms of a nontrivial finite-dimensional space has a
  nonzero common kernel vector, derived from `TauCeti.exists_jointEigenvector_of_pairwise_commute`.
* `TauCeti.exists_jointEigenvector_of_eigenfunctional`: over any field `K`, if a linear functional
  `ℓ : V →ₗ[K] K` does not vanish on `S` and satisfies `ℓ (φ i x) = η i * ℓ x` for all `i` and
  `x ∈ S`, then `S` contains a nonzero joint eigenvector with eigenvalues `η`.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026
Anthropic PBC), `src/Lib/General/LinearAlgebra/Eigenvalues.lean`
(`New.exists_eigenvector_of_functional`), generalised from algebraically closed fields to
arbitrary fields via Fitting's lemma.
-/

public section

namespace TauCeti

open Module Submodule

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A pairwise-commuting family of nilpotent endomorphisms of a nontrivial finite-dimensional vector
space over any field has a nonzero common kernel vector. -/
theorem exists_ne_zero_forall_apply_eq_zero_of_isNilpotent [Module.Finite K V] [Nontrivial V]
    (f : ι → End K V) (hcomm : Pairwise fun i j ↦ Commute (f i) (f j))
    (hnil : ∀ i : ι, IsNilpotent (f i)) :
    ∃ x : V, x ≠ 0 ∧ ∀ i : ι, f i x = 0 := by
  have htri (i : ι) : ⨆ μ : K, (f i).maxGenEigenspace μ = ⊤ := by
    refine eq_top_iff.mpr (le_iSup_of_le 0 fun x _ ↦ ?_)
    obtain ⟨k, hk⟩ := hnil i
    exact (End.mem_maxGenEigenspace _ _ _).mpr ⟨k, by simp [hk]⟩
  obtain ⟨χ, x, hx, hχ⟩ := exists_jointEigenvector_of_pairwise_commute f hcomm htri
  refine ⟨x, hx, fun i ↦ ?_⟩
  have hfix : f i x = χ i • x := End.mem_eigenspace_iff.mp (hχ i)
  obtain ⟨k, hk⟩ := hnil i
  have hpow (m : ℕ) : (f i ^ m) x = χ i ^ m • x := by
    induction m with
    | zero => simp
    | succ m ihm => rw [pow_succ', mul_apply_eq_comp, ihm, map_smul, hfix, smul_smul, pow_succ]
  have hχ0 : χ i = 0 := by
    have h0 : χ i ^ k • x = 0 := by rw [← hpow k, hk]; rfl
    exact eq_zero_of_pow_eq_zero ((smul_eq_zero.mp h0).resolve_right hx)
  rw [hfix, hχ0, zero_smul]

/-- Let `φ : ι → Module.End K V` preserve a finite-dimensional subspace `S` and commute pairwise on
`S`, over any field `K`. If a linear functional `ℓ : V →ₗ[K] K` does not vanish on `S` and
satisfies `ℓ (φ i x) = η i * ℓ x` for all `i` and `x ∈ S`, then `S` contains a nonzero joint
eigenvector of `φ` with eigenvalues `η`. -/
theorem exists_jointEigenvector_of_eigenfunctional (φ : ι → End K V)
    {S : Submodule K V} [Module.Finite K S] (hS : ∀ i : ι, ∀ x ∈ S, φ i x ∈ S)
    (hcomm : ∀ i j : ι, ∀ x ∈ S, φ i (φ j x) = φ j (φ i x)) {η : ι → K} (ℓ : V →ₗ[K] K)
    (hℓ_ne : ¬S ≤ LinearMap.ker ℓ) (hℓ : ∀ (i : ι), ∀ x ∈ S, ℓ (φ i x) = η i * ℓ x) :
    ∃ x ∈ S, x ≠ 0 ∧ ∀ i : ι, φ i x = η i • x := by
  generalize hdim : Module.finrank K S = n
  induction n using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    let f (i : ι) : End K S := (φ i).restrict (hS i) - η i • 1
    have hφ_comm (i j : ι) : Commute ((φ i).restrict (hS i)) ((φ j).restrict (hS j)) :=
      LinearMap.ext fun x ↦ Subtype.ext (hcomm i j x x.property)
    have hf_comm : Pairwise fun i j ↦ Commute (f i) (f j) := fun i j _ ↦
      ((hφ_comm i j).sub_right (Algebra.commute_algebraMap_right (η j) _)).sub_left
        ((Algebra.commute_algebraMap_left (η i) _).sub_right
          (Algebra.commute_algebraMap_left (η i) _))
    by_cases hnil : ∀ i : ι, IsNilpotent (f i)
    · have : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr fun h ↦ hℓ_ne (h ▸ bot_le)
      obtain ⟨x, hx, hx0⟩ := exists_ne_zero_forall_apply_eq_zero_of_isNilpotent f hf_comm hnil
      exact ⟨x, x.property, Submodule.coe_eq_zero.not.mpr hx,
        fun i ↦ sub_eq_zero.mp (congrArg Subtype.val (hx0 i))⟩
    · obtain ⟨i, hi⟩ : ∃ i, ¬IsNilpotent (f i) := by simpa using hnil
      obtain ⟨k, hk⟩ :=
        Filter.eventually_atTop.mp (LinearMap.eventually_isCompl_ker_pow_range_pow (f i))
      let Ksub : Submodule K S := LinearMap.ker (f i ^ (k + 1))
      let S' : Submodule K V := Ksub.map S.subtype
      have hS'_le : S' ≤ S := Submodule.map_subtype_le S Ksub
      have hS'_inv (j : ι) : ∀ x ∈ S', φ j x ∈ S' := by
        rintro _ ⟨x, hx, rfl⟩
        have hc : Commute (f i) ((φ j).restrict (hS j)) :=
          (hφ_comm i j).sub_left (Algebra.commute_algebraMap_left (η i) _)
        refine ⟨(φ j).restrict (hS j) x, ?_, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker] at hx ⊢
        rw [← mul_apply_eq_comp, (hc.pow_left (k + 1)).eq, mul_apply_eq_comp, hx, map_zero]
      have hℓ_ne' : ¬S' ≤ LinearMap.ker ℓ := fun hle ↦ hℓ_ne fun x hx ↦ by
        obtain ⟨u, hu, _, ⟨w, rfl⟩, huv⟩ := Submodule.mem_sup.mp
          (by rw [(hk (k + 1) (Nat.le_succ k)).sup_eq_top]; trivial :
            (⟨x, hx⟩ : S) ∈ Ksub ⊔ LinearMap.range (f i ^ (k + 1)))
        have hv0 : ℓ ((f i ^ (k + 1)) w) = 0 := by
          rw [pow_succ', mul_apply_eq_comp]
          simpa [f, map_sub, map_smul, smul_eq_mul, sub_eq_zero] using
            hℓ i ((f i ^ k) w) ((f i ^ k) w).property
        have hu0 : ℓ u = 0 := hle ⟨u, hu, rfl⟩
        simpa [hu0, hv0] using congrArg ℓ (congrArg Subtype.val huv).symm
      have hlt : Module.finrank K S' < n := by
        rw [← hdim, LinearEquiv.finrank_eq
          (Submodule.equivMapOfInjective S.subtype Subtype.val_injective Ksub).symm]
        exact Submodule.finrank_lt (fun h ↦ hi ⟨k + 1, LinearMap.ker_eq_top.mp h⟩)
      obtain ⟨x, hxS', hx0, hxeig⟩ := ih (Module.finrank K S') hlt hS'_inv
        (fun j l x hx ↦ hcomm j l x (hS'_le hx)) hℓ_ne' (fun j x hx ↦ hℓ j x (hS'_le hx)) rfl
      exact ⟨x, hS'_le hxS', hx0, hxeig⟩

end TauCeti
