/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Algebra.Lie.Weights.Linear
import Mathlib.RingTheory.Artinian.Module

/-!
# Joint eigenvectors from commuting families and eigenfunctionals

Let `φ : ι → Module.End K V` be a family of endomorphisms of a vector space `V` over a field `K`
that preserves a finite-dimensional subspace `S : Submodule K V` and commutes pairwise on `S`.

* `TauCeti.exists_jointEigenvector_and_not_le_of_commute`: when `K` is algebraically closed, for
  any proper submodule `U` of `S`, there is a character `χ : ι → K` whose joint maximal generalised
  eigenspace in `S` is not contained in `U` and which is realised by a nonzero common eigenvector
  in `S`.
* `TauCeti.exists_ne_zero_forall_apply_eq_zero_of_isNilpotent`: over any field `K`, a pairwise-
  commuting family of nilpotent endomorphisms of a nontrivial finite-dimensional space has a
  nonzero common kernel vector.
* `TauCeti.exists_jointEigenvector_of_eigenfunctional`: over any field `K`, if a linear functional
  `ℓ : V →ₗ[K] K` does not vanish on `S` and satisfies `ℓ (φ i x) = η i * ℓ x` for all `i` and
  `x ∈ S`, then `S` contains a nonzero joint eigenvector with eigenvalues `η`.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026
Anthropic PBC), `src/Lib/General/LinearAlgebra/Eigenvalues.lean`
(`New.exists_eigenvector_of_commute` and `New.exists_eigenvector_of_functional`), with
`exists_jointEigenvector_of_eigenfunctional` generalised from algebraically closed fields to
arbitrary fields via Fitting's lemma.
-/

public section

namespace TauCeti

open LieModule LieSubalgebra Module Submodule

variable {K V : Type*} {ι : Sort*} [Field K] [AddCommGroup V] [Module K V]

/-- Let `φ : ι → Module.End K V` preserve a finite-dimensional subspace `S` and commute pairwise on
`S`, over an algebraically closed field `K`. For every proper submodule `U : Submodule K S`, there
is a scalar family `χ : ι → K` whose joint maximal generalised eigenspace in `S` is not contained
in `U` and which is achieved by a nonzero common eigenvector in `S`. -/
theorem exists_jointEigenvector_and_not_le_of_commute [IsAlgClosed K] (φ : ι → End K V)
    {S : Submodule K V} [Module.Finite K S] (hS : ∀ i : ι, ∀ x ∈ S, φ i x ∈ S)
    (hcomm : ∀ i j : ι, ∀ x ∈ S, φ i (φ j x) = φ j (φ i x))
    {U : Submodule K S} (hU : U ≠ ⊤) :
    ∃ χ : ι → K,
      ¬(⨅ i : ι, End.maxGenEigenspace ((φ i).restrict (hS i)) (χ i) ≤ U) ∧
      ∃ x ∈ S, x ≠ 0 ∧ ∀ i : ι, φ i x = χ i • x := by
  let : LieRing (End K S) := LieRing.ofAssociativeRing
  let L : LieSubalgebra K (End K S) := lieSpan K _ (Set.range fun i ↦ (φ i).restrict (hS i))
  have : IsLieAbelian L := isLieAbelian_lieSpan_iff.mpr <| by
    rintro - ⟨i, rfl⟩ - ⟨j, rfl⟩
    exact sub_eq_zero.mpr (LinearMap.ext fun x ↦ Subtype.ext (hcomm i j x x.property))
  obtain ⟨χ, hχ⟩ :
      ∃ χ : Weight K L S, ¬⨅ a : L, (genWeightSpaceOf S (χ a) a : Submodule K S) ≤ U := by
    by_contra! hle
    refine hU (eq_top_iff.mpr ?_)
    rw [← LieSubmodule.top_toSubmodule (R := K) (L := L) (M := S),
      ← iSup_genWeightSpace_eq_top' K L S, LieSubmodule.iSup_toSubmodule]
    exact iSup_le fun χ ↦ by simpa [genWeightSpace] using hle χ
  let f (i : ι) : L := ⟨(φ i).restrict (hS i), subset_lieSpan ⟨i, rfl⟩⟩
  obtain ⟨x, hx, heig⟩ := exists_forall_lie_eq_smul K L S χ
  refine ⟨fun i ↦ χ (f i), fun hle ↦ hχ ((le_iInf_comp _ f).trans hle),
    x, x.property, by simpa using hx, fun i ↦ congrArg Subtype.val (heig (f i))⟩

/-- A pairwise-commuting family of nilpotent endomorphisms of a nontrivial finite-dimensional vector
space over any field has a nonzero common kernel vector. -/
theorem exists_ne_zero_forall_apply_eq_zero_of_isNilpotent [Module.Finite K V] [Nontrivial V]
    (f : ι → End K V) (hcomm : ∀ i j : ι, Commute (f i) (f j))
    (hnil : ∀ i : ι, IsNilpotent (f i)) :
    ∃ x : V, x ≠ 0 ∧ ∀ i : ι, f i x = 0 := by
  generalize hdim : Module.finrank K V = n
  induction n using Nat.strong_induction_on generalizing V with
  | ind n ih =>
    by_cases hzero : ∀ i : ι, f i = 0
    · obtain ⟨x, hx⟩ := exists_ne (0 : V)
      exact ⟨x, hx, fun i ↦ by simp [hzero i]⟩
    · push Not at hzero
      obtain ⟨i, hi⟩ := hzero
      let P : Submodule K V := LinearMap.ker (f i)
      have hP_bot : P ≠ ⊥ := by
        classical
        obtain ⟨k, hk⟩ := hnil i
        have hex : ∃ m : ℕ, f i ^ m = 0 := ⟨k, hk⟩
        have hm0 : Nat.find hex ≠ 0 := fun h0 ↦
          one_ne_zero (by simpa [h0] using Nat.find_spec hex : (1 : End K V) = 0)
        have hprev : f i ^ (Nat.find hex - 1) ≠ 0 :=
          Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hm0) Nat.one_pos)
        obtain ⟨y, hy⟩ : ∃ y : V, (f i ^ (Nat.find hex - 1)) y ≠ 0 := by
          by_contra! h; exact hprev (LinearMap.ext h)
        intro hbot
        have hmem : (f i ^ (Nat.find hex - 1)) y ∈ P := by
          rw [LinearMap.mem_ker, ← mul_apply_eq_comp, ← pow_succ',
            Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hm0)]
          simp [Nat.find_spec hex]
        rw [hbot, Submodule.mem_bot] at hmem
        exact hy hmem
      have hP_inv (j : ι) : ∀ x ∈ P, f j x ∈ P := fun x hx ↦ by
        rw [LinearMap.mem_ker] at hx ⊢
        rw [← mul_apply_eq_comp, (hcomm i j).eq, mul_apply_eq_comp, hx, map_zero]
      have : Nontrivial P := Submodule.nontrivial_iff_ne_bot.mpr hP_bot
      have hlt : Module.finrank K P < n :=
        hdim ▸ Submodule.finrank_lt (fun h ↦ hi (LinearMap.ker_eq_top.mp h))
      have hnil' (j : ι) : IsNilpotent ((f j).restrict (hP_inv j)) := by
        obtain ⟨k, hk⟩ := hnil j
        refine ⟨k, LinearMap.ext fun x ↦ Subtype.ext ?_⟩
        have hpow (m : ℕ) : (((f j).restrict (hP_inv j) ^ m) x : V) = (f j ^ m) x := by
          induction m with
          | zero => rfl
          | succ m ihm => simp [pow_succ', ihm]
        simp [hpow k, hk]
      obtain ⟨x, hx, hx0⟩ := ih (Module.finrank K P) hlt (fun j ↦ (f j).restrict (hP_inv j))
        (fun j l ↦ LinearMap.restrict_commute (hcomm j l) (hP_inv j) (hP_inv l)) hnil' rfl
      exact ⟨x, Submodule.coe_eq_zero.not.mpr hx, fun j ↦ congrArg Subtype.val (hx0 j)⟩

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
    have hf_comm (i j : ι) : Commute (f i) (f j) :=
      ((hφ_comm i j).sub_right (Algebra.commute_algebraMap_right (η j) _)).sub_left
        ((Algebra.commute_algebraMap_left (η i) _).sub_right
          (Algebra.commute_algebraMap_left (η i) _))
    by_cases hnil : ∀ i : ι, IsNilpotent (f i)
    · have : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr fun h ↦ hℓ_ne (h ▸ bot_le)
      obtain ⟨x, hx, hx0⟩ := exists_ne_zero_forall_apply_eq_zero_of_isNilpotent f hf_comm hnil
      exact ⟨x, x.property, Submodule.coe_eq_zero.not.mpr hx,
        fun i ↦ sub_eq_zero.mp (congrArg Subtype.val (hx0 i))⟩
    · push Not at hnil
      obtain ⟨i, hi⟩ := hnil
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
