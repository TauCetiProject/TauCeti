/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Complex.HodgeTate.Jump

import TauCeti.Data.ENNReal.NatCastDiv

/-!
# Finiteness, total-multiplicity bounds, and jump multisets for Hodge–Tate maps

Building on `TauCeti.NumberTheory.Padics.Complex.HodgeTate.Jump`, we establish the
finite-dimensional jump theory for Hodge–Tate weight spaces `hodgeTateMaps j ρ γ u`:

* `PadicComplex.finite_hodgeTateMaps`: when `Set.range j ∈ 𝓝 1` and `T →ₛₗ[γ] ℂ_[p]` is
  finite-dimensional over `ℂ_[p]`, each weight space `hodgeTateMaps j ρ γ u` is
  finite-dimensional over `PadicAlgCl p`.
* `PadicComplex.hodgeTateJump_eq_zero_iff`: whenever `hodgeTateMaps j ρ γ u` is
  finite-dimensional over `PadicAlgCl p`, `hodgeTateJump j ρ γ u = 0 ↔ hodgeTateMaps j ρ γ u = ⊥`.
* `PadicComplex.sum_hodgeTateJump_le_finrank`: when `Set.range j ∈ 𝓝 1` and `T →ₛₗ[γ] ℂ_[p]` is
  finite-dimensional over `ℂ_[p]`, the sum of `hodgeTateJump j ρ γ u` over any finite set of
  weights is bounded by `Module.finrank ℂ_[p] (T →ₛₗ[γ] ℂ_[p])`.
* `PadicComplex.finite_support_hodgeTateJump`: under the same hypotheses, only finitely many
  weights `u : ℤ` have nonzero `hodgeTateJump j ρ γ u`.
* `PadicComplex.exists_bound_of_hodgeTateJump_ne_zero`: under the same hypotheses, all weights
  with nonzero jump lie in `[-a, a]` for some `a : ℕ`.
* `PadicComplex.exists_hasHodgeTateJumps_iff`: a multiset of Hodge–Tate jumps exists iff
  `Function.support (hodgeTateJump j ρ γ)` is finite.
* `PadicComplex.exists_hasHodgeTateJumps`: existence of the Hodge–Tate jump multiset when
  `Set.range j ∈ 𝓝 1` and `T →ₛₗ[γ] ℂ_[p]` is finite-dimensional over `ℂ_[p]`.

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
  obtain ⟨s, hs_sub, hspan, hli⟩ :=
    exists_linearIndependent ℂ_[p] (hodgeTateMaps j ρ γ u : Set (T →ₛₗ[γ] ℂ_[p]))
  have hs_fin : s.Finite := hli.finite
  have h_le : hodgeTateMaps j ρ γ u ≤ Submodule.span (PadicAlgCl p) s := fun φ hφ ↦ by
    have hmem := mem_span_image_of_mem_hodgeTateMaps hj (f := (Subtype.val : s → _))
      (k := fun _ ↦ u) (fun x ↦ hs_sub x.property) hφ
      (by simpa [Subtype.range_coe_subtype] using hspan.ge (Submodule.subset_span hφ))
    simpa [Subtype.range_coe_subtype] using hmem
  exact Module.Finite.of_fg ((Submodule.fg_span hs_fin).of_le h_le)

/-- Whenever the weight-`u` Hodge–Tate space is finite-dimensional over `PadicAlgCl p`,
`hodgeTateJump j ρ γ u = 0` iff the space is trivial. -/
theorem hodgeTateJump_eq_zero_iff (u : ℤ)
    [Module.Finite (PadicAlgCl p) (hodgeTateMaps j ρ γ u)] :
    hodgeTateJump j ρ γ u = 0 ↔ hodgeTateMaps j ρ γ u = ⊥ := by
  rw [hodgeTateJump_def, Submodule.finrank_eq_zero]

/-- If `Set.range j ∈ 𝓝 1` and `T →ₛₗ[γ] ℂ_[p]` is finite-dimensional over `ℂ_[p]`, then the sum
of Hodge–Tate jump multiplicities over any finite set of weights `s : Finset ℤ` is at most
`Module.finrank ℂ_[p] (T →ₛₗ[γ] ℂ_[p])`. -/
theorem sum_hodgeTateJump_le_finrank (hj : Set.range j ∈ 𝓝 1)
    [Module.Finite ℂ_[p] (T →ₛₗ[γ] ℂ_[p])] (s : Finset ℤ) :
    ∑ u ∈ s, hodgeTateJump j ρ γ u ≤ Module.finrank ℂ_[p] (T →ₛₗ[γ] ℂ_[p]) := by
  have (u : ℤ) : Module.Finite (PadicAlgCl p) (hodgeTateMaps j ρ γ u) :=
    finite_hodgeTateMaps hj u
  let b (u : ℤ) := Module.Basis.ofVectorSpace (PadicAlgCl p) (hodgeTateMaps j ρ γ u)
  let ι (u : ℤ) := Module.Basis.ofVectorSpaceIndex (PadicAlgCl p) (hodgeTateMaps j ρ γ u)
  have (u : ℤ) : Finite (ι u) := Module.Finite.finite_basis (b u)
  let _ (u : ℤ) : Fintype (ι u) := Fintype.ofFinite (ι u)
  have hli := linearIndependent_sigma_of_hodgeTateMaps (j := j) (ρ := ρ) (γ := γ) hj
    (f := fun u (i : ι u) ↦ (b u i).val)
    (fun u i ↦ (b u i).property)
    (fun u ↦ (b u).linearIndependent.map' (hodgeTateMaps j ρ γ u).subtype
      (Submodule.ker_subtype _))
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
  refine Set.finite_of_forall_finset_card_mul_le (δ := 1)
    (E := (Module.finrank ℂ_[p] (T →ₛₗ[γ] ℂ_[p]) : ENNReal)) one_ne_zero (ENNReal.natCast_ne_top _)
    fun s hs ↦ ?_
  rw [mul_one]
  exact_mod_cast (show s.card ≤ Module.finrank ℂ_[p] (T →ₛₗ[γ] ℂ_[p]) from
    calc s.card = ∑ _u ∈ s, 1 := by simp
      _ ≤ ∑ u ∈ s, hodgeTateJump j ρ γ u :=
        Finset.sum_le_sum fun u hu ↦ Nat.pos_of_ne_zero (hs hu)
      _ ≤ Module.finrank ℂ_[p] (T →ₛₗ[γ] ℂ_[p]) := sum_hodgeTateJump_le_finrank hj s)

/-- If `Set.range j ∈ 𝓝 1` and `T →ₛₗ[γ] ℂ_[p]` is finite-dimensional over `ℂ_[p]`, then all
weights `u : ℤ` with nonzero `hodgeTateJump j ρ γ u` lie in `[-a, a]` for some `a : ℕ`. -/
theorem exists_bound_of_hodgeTateJump_ne_zero (hj : Set.range j ∈ 𝓝 1)
    [Module.Finite ℂ_[p] (T →ₛₗ[γ] ℂ_[p])] :
    ∃ a : ℕ, ∀ u : ℤ, hodgeTateJump j ρ γ u ≠ 0 → -(a : ℤ) ≤ u ∧ u ≤ (a : ℤ) := by
  classical
  let s : Finset ℤ := (finite_support_hodgeTateJump (ρ := ρ) (γ := γ) hj).toFinset
  refine ⟨s.sup Int.natAbs, fun u hu ↦ ?_⟩
  have hus : u ∈ s := by simpa [s] using hu
  have hle : u.natAbs ≤ s.sup Int.natAbs := Finset.le_sup (f := Int.natAbs) hus
  omega

/-- A multiset `J : Multiset ℤ` of Hodge–Tate jumps exists iff the jump function
`hodgeTateJump j ρ γ` has finite support. -/
theorem exists_hasHodgeTateJumps_iff :
    (∃ J : Multiset ℤ, HasHodgeTateJumps j ρ γ J) ↔
      (Function.support (hodgeTateJump j ρ γ)).Finite := by
  classical
  refine ⟨fun ⟨J, hJ⟩ ↦ ?_, fun hfin ↦ ?_⟩
  · refine J.toFinset.finite_toSet.subset fun u hu ↦ ?_
    have hpos : 0 < J.count u := by
      rw [← (hasHodgeTateJumps_iff j ρ γ J).mp hJ u]
      exact Nat.pos_of_ne_zero hu
    simpa using Multiset.count_pos.mp hpos
  · exact ⟨(Finsupp.ofSupportFinite (hodgeTateJump j ρ γ) hfin).toMultiset,
      (hasHodgeTateJumps_iff j ρ γ _).mpr fun u ↦ by simp⟩

/-- Whenever `Set.range j ∈ 𝓝 1` and `T →ₛₗ[γ] ℂ_[p]` is finite-dimensional over `ℂ_[p]`, there
exists a multiset `J : Multiset ℤ` of Hodge–Tate jumps (`HasHodgeTateJumps j ρ γ J`). -/
theorem exists_hasHodgeTateJumps (hj : Set.range j ∈ 𝓝 1)
    [Module.Finite ℂ_[p] (T →ₛₗ[γ] ℂ_[p])] :
    ∃ J : Multiset ℤ, HasHodgeTateJumps j ρ γ J :=
  exists_hasHodgeTateJumps_iff.mpr (finite_support_hodgeTateJump hj)

end PadicComplex
