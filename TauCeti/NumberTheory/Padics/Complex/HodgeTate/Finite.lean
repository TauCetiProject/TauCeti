/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Complex.HodgeTate.Jump

/-!
# Finiteness, total-multiplicity bounds, and jump multisets for Hodge–Tate maps

Building on `TauCeti.NumberTheory.Padics.Complex.HodgeTate.Jump`, we establish the
finite-dimensional jump theory for Hodge–Tate weight spaces `hodgeTateMaps j ρ γ u`. When
`Set.range j ∈ 𝓝 1` and `T →ₛₗ[γ] ℂ_[p]` is finite-dimensional over `ℂ_[p]`, choosing a
`PadicAlgCl p`-basis of each weight space and applying `linearIndependent_sigma_of_hodgeTateMaps`
yields a single finite `ℂ_[p]`-linearly independent family across all weights, from which
weightwise finiteness, the total-multiplicity bound, and finite support all follow:

* `PadicComplex.finite_hodgeTateMaps`: each weight space `hodgeTateMaps j ρ γ u` is
  finite-dimensional over `PadicAlgCl p` (so nonzero `hodgeTateJump j ρ γ u` detects every
  nontrivial weight space via `hodgeTateJump_eq_zero_iff`).
* `PadicComplex.sum_hodgeTateJump_le_finrank`: for any finite set of weights `s : Finset ℤ`,
  `∑ u ∈ s, hodgeTateJump j ρ γ u ≤ Module.finrank ℂ_[p] (T →ₛₗ[γ] ℂ_[p])`.
* `PadicComplex.finite_support_hodgeTateJump`: only finitely many weights `u : ℤ` have nonzero
  `hodgeTateJump j ρ γ u`.
* `PadicComplex.exists_bound_of_finite_support_hodgeTateJump` and
  `PadicComplex.exists_bound_of_hodgeTateJump_ne_zero`: all weights with nonzero jump lie in
  `[-a, a]` for some `a : ℕ`.
* `PadicComplex.exists_hasHodgeTateJumps`: existence of the Hodge–Tate jump multiset (which
  records every nontrivial weight space once `finite_hodgeTateMaps` holds).

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0,
Copyright 2026 Anthropic, PBC), files `src/Lib/PadicHodge/Crystalline/HodgeTateForms.lean`
(`New.Period.finite_hodgeTateMaps`) and `src/Lib/PadicHodge/Crystalline/HodgeTateJumps.lean`
(`New.Period.jump_eq_zero_iff`, `New.Period.exists_jump_bound`).
-/

public section

open Topology Module

namespace PadicComplex

variable {p : ℕ} [Fact p.Prime] {Γ R T : Type*} [Monoid Γ] [CommSemiring R] [AddCommMonoid T]
  [Module R T] {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)} {ρ : Representation R Γ T}
  {γ : R →+* ℂ_[p]}

/-- If `Set.range j ∈ 𝓝 1` and `T →ₛₗ[γ] ℂ_[p]` is finite-dimensional over `ℂ_[p]`, then each
Hodge–Tate weight space `hodgeTateMaps j ρ γ u` is finite-dimensional over `PadicAlgCl p`. -/
theorem finite_hodgeTateMaps (hj : Set.range j ∈ 𝓝 1) [Module.Finite ℂ_[p] (T →ₛₗ[γ] ℂ_[p])]
    (u : ℤ) : Module.Finite (PadicAlgCl p) (hodgeTateMaps j ρ γ u) := by
  let b (v : ℤ) := Module.Basis.ofVectorSpace (PadicAlgCl p) (hodgeTateMaps j ρ γ v)
  let ι (v : ℤ) := Module.Basis.ofVectorSpaceIndex (PadicAlgCl p) (hodgeTateMaps j ρ γ v)
  have hli := linearIndependent_sigma_of_hodgeTateMaps (j := j) (ρ := ρ) (γ := γ) hj
    (f := fun v (i : ι v) ↦ (b v i).val)
    (fun v i ↦ (b v i).property)
    (fun v ↦ (b v).linearIndependent.map' (hodgeTateMaps j ρ γ v).subtype
      (Submodule.ker_subtype _))
  have : Finite (Σ v : ℤ, ι v) := hli.finite
  have : Finite (ι u) := Finite.of_injective _ (sigma_mk_injective (β := fun v ↦ ↥(ι v)) (i := u))
  exact Module.Finite.of_basis (b u)

/-- If `Set.range j ∈ 𝓝 1` and `T →ₛₗ[γ] ℂ_[p]` is finite-dimensional over `ℂ_[p]`, then the sum
of Hodge–Tate jump multiplicities over any finite set of weights `s : Finset ℤ` is at most
`Module.finrank ℂ_[p] (T →ₛₗ[γ] ℂ_[p])`. -/
theorem sum_hodgeTateJump_le_finrank (hj : Set.range j ∈ 𝓝 1)
    [Module.Finite ℂ_[p] (T →ₛₗ[γ] ℂ_[p])] (s : Finset ℤ) :
    ∑ u ∈ s, hodgeTateJump j ρ γ u ≤ Module.finrank ℂ_[p] (T →ₛₗ[γ] ℂ_[p]) := by
  let b (u : ℤ) := Module.Basis.ofVectorSpace (PadicAlgCl p) (hodgeTateMaps j ρ γ u)
  let ι (u : ℤ) := Module.Basis.ofVectorSpaceIndex (PadicAlgCl p) (hodgeTateMaps j ρ γ u)
  have hli := linearIndependent_sigma_of_hodgeTateMaps (j := j) (ρ := ρ) (γ := γ) hj
    (f := fun u (i : ι u) ↦ (b u i).val)
    (fun u i ↦ (b u i).property)
    (fun u ↦ (b u).linearIndependent.map' (hodgeTateMaps j ρ γ u).subtype
      (Submodule.ker_subtype _))
  have : Finite (Σ u : ℤ, ι u) := hli.finite
  have (u : ℤ) : Finite (ι u) :=
    Finite.of_injective _ (sigma_mk_injective (β := fun v ↦ ↥(ι v)) (i := u))
  let _ (u : ℤ) : Fintype (ι u) := Fintype.ofFinite (ι u)
  let e : (Σ u : s, ι u.val) → Σ u : ℤ, ι u := Sigma.map Subtype.val fun _ ↦ id
  have he : Function.Injective e :=
    Function.Injective.sigma_map Subtype.val_injective fun _ ↦ Function.injective_id
  have hcard := (hli.comp e he).fintype_card_le_finrank
  rw [Fintype.card_sigma, Finset.sum_coe_sort s (fun u ↦ Fintype.card (ι u))] at hcard
  simpa [hodgeTateJump_def, Module.finrank_eq_card_basis (b _)] using hcard

/-- If `Set.range j ∈ 𝓝 1` and `T →ₛₗ[γ] ℂ_[p]` is finite-dimensional over `ℂ_[p]`, then only
finitely many weights `u : ℤ` have nonzero `hodgeTateJump j ρ γ u`. -/
theorem finite_support_hodgeTateJump (hj : Set.range j ∈ 𝓝 1)
    [Module.Finite ℂ_[p] (T →ₛₗ[γ] ℂ_[p])] :
    (Function.support (hodgeTateJump j ρ γ)).Finite := by
  let b (u : ℤ) := Module.Basis.ofVectorSpace (PadicAlgCl p) (hodgeTateMaps j ρ γ u)
  let ι (u : ℤ) := Module.Basis.ofVectorSpaceIndex (PadicAlgCl p) (hodgeTateMaps j ρ γ u)
  have hli := linearIndependent_sigma_of_hodgeTateMaps (j := j) (ρ := ρ) (γ := γ) hj
    (f := fun u (i : ι u) ↦ (b u i).val)
    (fun u i ↦ (b u i).property)
    (fun u ↦ (b u).linearIndependent.map' (hodgeTateMaps j ρ γ u).subtype
      (Submodule.ker_subtype _))
  have : Finite (Σ u : ℤ, ι u) := hli.finite
  refine (Set.finite_range (Sigma.fst : (Σ u : ℤ, ι u) → ℤ)).subset fun u hu ↦ ?_
  have hne : hodgeTateJump j ρ γ u ≠ 0 := Function.mem_support.mp hu
  have : Finite (ι u) := Finite.of_injective _ (sigma_mk_injective (β := fun v ↦ ↥(ι v)) (i := u))
  have : Fintype (ι u) := Fintype.ofFinite (ι u)
  have hpos : 0 < Fintype.card (ι u) := by
    rw [← Module.finrank_eq_card_basis (b u), ← hodgeTateJump_def]
    exact Nat.pos_of_ne_zero hne
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp hpos
  exact ⟨⟨u, i⟩, rfl⟩

/-- If `Function.support (hodgeTateJump j ρ γ)` is finite, then all weights `u : ℤ` with nonzero
`hodgeTateJump j ρ γ u` lie in `[-a, a]` for some `a : ℕ`. -/
theorem exists_bound_of_finite_support_hodgeTateJump
    (hfin : (Function.support (hodgeTateJump j ρ γ)).Finite) :
    ∃ a : ℕ, ∀ u : ℤ, hodgeTateJump j ρ γ u ≠ 0 → -(a : ℤ) ≤ u ∧ u ≤ (a : ℤ) := by
  classical
  let s : Finset ℤ := hfin.toFinset
  refine ⟨s.sup Int.natAbs, fun u hu ↦ ?_⟩
  have hus : u ∈ s := hfin.mem_toFinset.mpr (Function.mem_support.mpr hu)
  have hle : u.natAbs ≤ s.sup Int.natAbs := Finset.le_sup (f := Int.natAbs) hus
  omega

/-- If `Set.range j ∈ 𝓝 1` and `T →ₛₗ[γ] ℂ_[p]` is finite-dimensional over `ℂ_[p]`, then all
weights `u : ℤ` with nonzero `hodgeTateJump j ρ γ u` lie in `[-a, a]` for some `a : ℕ`. -/
theorem exists_bound_of_hodgeTateJump_ne_zero (hj : Set.range j ∈ 𝓝 1)
    [Module.Finite ℂ_[p] (T →ₛₗ[γ] ℂ_[p])] :
    ∃ a : ℕ, ∀ u : ℤ, hodgeTateJump j ρ γ u ≠ 0 → -(a : ℤ) ≤ u ∧ u ≤ (a : ℤ) :=
  exists_bound_of_finite_support_hodgeTateJump (finite_support_hodgeTateJump hj)

/-- Whenever `Set.range j ∈ 𝓝 1` and `T →ₛₗ[γ] ℂ_[p]` is finite-dimensional over `ℂ_[p]`, there
exists a multiset `J : Multiset ℤ` of Hodge–Tate jumps (`HasHodgeTateJumps j ρ γ J`). -/
theorem exists_hasHodgeTateJumps (hj : Set.range j ∈ 𝓝 1)
    [Module.Finite ℂ_[p] (T →ₛₗ[γ] ℂ_[p])] :
    ∃ J : Multiset ℤ, HasHodgeTateJumps j ρ γ J :=
  exists_hasHodgeTateJumps_iff.mpr (finite_support_hodgeTateJump hj)

end PadicComplex
