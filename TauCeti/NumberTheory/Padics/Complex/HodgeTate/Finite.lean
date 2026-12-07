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
* `PadicComplex.hodgeTateJump_eq_zero_of_span_range_eq_top`: when
  `hodgeTateMaps j ρL γ₀ k` is finite-dimensional over `PadicAlgCl p`, vanishing of
  `hodgeTateJump j ρL γ₀ k` forces vanishing of `hodgeTateJump j ρ γ k` for every compatible `γ`
  when the images of eventually equivariant semilinear maps from `L` span `V` over `K`.
* `PadicComplex.finite_setOf_exists_hodgeTateJump_ne_zero`: when `Set.range j ∈ 𝓝 1`, uniform
  finiteness of the union of Hodge–Tate jump supports across all `γ : K →ₐ[O] ℂ_[p]` when the
  images of eventually equivariant semilinear maps from a source `L` (whose space of semilinear maps
  `L →ₛₗ[algebraMap O ℂ_[p]] ℂ_[p]` is finite-dimensional over `ℂ_[p]`) span `V` over `K`.
* `PadicComplex.exists_bound_of_hodgeTateJump_ne_zero`: all weights with nonzero jump lie in
  `[-a, a]` for some `a : ℕ`.
* `PadicComplex.finite_setOf_exists_hodgeTateJump_ne_zero_family_of_finite`: finiteness of the
  combined Hodge–Tate jump support across `γ : R →ₐ[O] ℂ_[p]` of a family `ρ η i` when the index
  types `I` and `ι η` are finite and each `ρ η i` has finite jump support across
  `γ : R →ₐ[O] ℂ_[p]`.
* `PadicComplex.finite_setOf_exists_hodgeTateJump_ne_zero_family_of_hasHodgeTateJumps`: finiteness
  of the combined Hodge–Tate jump support across `γ : R →ₐ[O] ℂ_[p]` of a family `ρ η i` whose
  Hodge–Tate jump multisets all belong to a family `J : τ → Multiset ℤ` indexed by a finite type
  `τ`.
* `PadicComplex.exists_common_bound_of_hodgeTateJump_ne_zero`: common bound `d : ℕ` on `k.natAbs`
  across a representation `r` and a family `ρ η i` whose Hodge–Tate jump supports across
  `γ : R →ₐ[O] ℂ_[p]` are finite.
* `PadicComplex.exists_hasHodgeTateJumps`: existence of the Hodge–Tate jump multiset (which
  records every nontrivial weight space once `finite_hodgeTateMaps` holds).

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0,
Copyright 2026 Anthropic, PBC), files `src/Lib/PadicHodge/Crystalline/HodgeTateForms.lean`
(`New.Period.finite_hodgeTateMaps`), `src/Lib/PadicHodge/Crystalline/HodgeTateJumps.lean`
(`New.Period.exists_jump_bound`), and `src/Lib/PadicHodge/Limit/TraceLimit.lean` at commit
`72fead102f663d5c7a407964a13dc0cf9d977207` (`finite_setOf_jump_ne_zero`,
`IsTraceLimit.finite_setOf_jump_approx_ne_zero`).
-/

public section

open Filter Topology Module

namespace PadicComplex

variable {p : ℕ} [Fact p.Prime] {Γ R T : Type*} [Monoid Γ] [CommSemiring R] [AddCommMonoid T]
  [Module R T] {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)} {ρ : Representation R Γ T}
  {γ : R →+* ℂ_[p]}

private theorem linearIndependent_ofVectorSpace_hodgeTateMaps (hj : Set.range j ∈ 𝓝 1) :
    LinearIndependent ℂ_[p]
      (fun x : Σ u : ℤ, Basis.ofVectorSpaceIndex (PadicAlgCl p) (hodgeTateMaps j ρ γ u) ↦
        (Basis.ofVectorSpace (PadicAlgCl p) (hodgeTateMaps j ρ γ x.fst) x.snd).val) :=
  linearIndependent_sigma_of_hodgeTateMaps (j := j) (ρ := ρ) (γ := γ) hj
    (f := fun u (i : Basis.ofVectorSpaceIndex (PadicAlgCl p) (hodgeTateMaps j ρ γ u)) ↦
      (Basis.ofVectorSpace (PadicAlgCl p) (hodgeTateMaps j ρ γ u) i).val)
    (fun u i ↦ (Basis.ofVectorSpace (PadicAlgCl p) (hodgeTateMaps j ρ γ u) i).property)
    (fun u ↦ (Basis.ofVectorSpace (PadicAlgCl p) (hodgeTateMaps j ρ γ u)).linearIndependent.map'
      (hodgeTateMaps j ρ γ u).subtype (Submodule.ker_subtype _))

/-- If `Set.range j ∈ 𝓝 1` and `T →ₛₗ[γ] ℂ_[p]` is finite-dimensional over `ℂ_[p]`, then each
Hodge–Tate weight space `hodgeTateMaps j ρ γ u` is finite-dimensional over `PadicAlgCl p`. -/
theorem finite_hodgeTateMaps (hj : Set.range j ∈ 𝓝 1) [Module.Finite ℂ_[p] (T →ₛₗ[γ] ℂ_[p])]
    (u : ℤ) : Module.Finite (PadicAlgCl p) (hodgeTateMaps j ρ γ u) := by
  let ι (v : ℤ) := Basis.ofVectorSpaceIndex (PadicAlgCl p) (hodgeTateMaps j ρ γ v)
  have : Finite (Σ v : ℤ, ι v) :=
    (linearIndependent_ofVectorSpace_hodgeTateMaps (ρ := ρ) (γ := γ) hj).finite
  have : Finite (ι u) := Finite.of_injective _ (sigma_mk_injective (β := fun v ↦ ↥(ι v)) (i := u))
  exact Module.Finite.of_basis (Basis.ofVectorSpace (PadicAlgCl p) (hodgeTateMaps j ρ γ u))

/-- If `Set.range j ∈ 𝓝 1` and `T →ₛₗ[γ] ℂ_[p]` is finite-dimensional over `ℂ_[p]`, then the sum
of Hodge–Tate jump multiplicities over any finite set of weights `s : Finset ℤ` is at most
`Module.finrank ℂ_[p] (T →ₛₗ[γ] ℂ_[p])`. -/
theorem sum_hodgeTateJump_le_finrank (hj : Set.range j ∈ 𝓝 1)
    [Module.Finite ℂ_[p] (T →ₛₗ[γ] ℂ_[p])] (s : Finset ℤ) :
    ∑ u ∈ s, hodgeTateJump j ρ γ u ≤ Module.finrank ℂ_[p] (T →ₛₗ[γ] ℂ_[p]) := by
  let b (u : ℤ) := Basis.ofVectorSpace (PadicAlgCl p) (hodgeTateMaps j ρ γ u)
  let ι (u : ℤ) := Basis.ofVectorSpaceIndex (PadicAlgCl p) (hodgeTateMaps j ρ γ u)
  have (u : ℤ) : Module.Finite (PadicAlgCl p) (hodgeTateMaps j ρ γ u) :=
    finite_hodgeTateMaps hj u
  have (u : ℤ) : Finite (ι u) := Module.Finite.finite_basis (b u)
  let _ (u : ℤ) : Fintype (ι u) := Fintype.ofFinite (ι u)
  let e : (Σ u : s, ι u.val) → Σ u : ℤ, ι u := Sigma.map Subtype.val fun _ ↦ id
  have he : Function.Injective e :=
    Function.Injective.sigma_map Subtype.val_injective fun _ ↦ Function.injective_id
  have hcard :=
    ((linearIndependent_ofVectorSpace_hodgeTateMaps (ρ := ρ) (γ := γ) hj).comp e
      he).fintype_card_le_finrank
  rw [Fintype.card_sigma, Finset.sum_coe_sort s (fun u ↦ Fintype.card (ι u))] at hcard
  simpa [hodgeTateJump_def, Module.finrank_eq_card_basis (b _)] using hcard

/-- If `Set.range j ∈ 𝓝 1` and `T →ₛₗ[γ] ℂ_[p]` is finite-dimensional over `ℂ_[p]`, then only
finitely many weights `u : ℤ` have nonzero `hodgeTateJump j ρ γ u`. -/
theorem finite_support_hodgeTateJump (hj : Set.range j ∈ 𝓝 1)
    [Module.Finite ℂ_[p] (T →ₛₗ[γ] ℂ_[p])] :
    (Function.support (hodgeTateJump j ρ γ)).Finite := by
  let b (u : ℤ) := Basis.ofVectorSpace (PadicAlgCl p) (hodgeTateMaps j ρ γ u)
  let ι (u : ℤ) := Basis.ofVectorSpaceIndex (PadicAlgCl p) (hodgeTateMaps j ρ γ u)
  have : Finite (Σ u : ℤ, ι u) :=
    (linearIndependent_ofVectorSpace_hodgeTateMaps (ρ := ρ) (γ := γ) hj).finite
  refine (Set.finite_range (Sigma.fst : (Σ u : ℤ, ι u) → ℤ)).subset fun u hu ↦ ?_
  have : Module.Finite (PadicAlgCl p) (hodgeTateMaps j ρ γ u) := finite_hodgeTateMaps hj u
  have : Finite (ι u) := Module.Finite.finite_basis (b u)
  have : Fintype (ι u) := Fintype.ofFinite (ι u)
  have hpos : 0 < Fintype.card (ι u) := by
    rw [← Module.finrank_eq_card_basis (b u), ← hodgeTateJump_def]
    exact Nat.pos_of_ne_zero (Function.mem_support.mp hu)
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp hpos
  exact ⟨⟨u, i⟩, rfl⟩

section UniformJumpBounds

variable {O K L V : Type*} [CommSemiring O] [CommSemiring K]
  [AddCommMonoid L] [Module O L] [AddCommMonoid V] [Module K V]

/-- If `hodgeTateMaps j ρL γ₀ k` is finite-dimensional over `PadicAlgCl p`,
`γ : K →+* ℂ_[p]` is compatible with `γ₀ : O →+* ℂ_[p]` via `φ : O →+* K`, and the ranges of
eventually equivariant `φ`-semilinear maps from `L` span `V` over `K`, then
`hodgeTateJump j ρL γ₀ k = 0` forces `hodgeTateJump j ρ γ k = 0`. -/
theorem hodgeTateJump_eq_zero_of_span_range_eq_top {φ : O →+* K} {γ₀ : O →+* ℂ_[p]}
    {γ : K →+* ℂ_[p]} [RingHomCompTriple φ γ γ₀] {ρL : Representation O Γ L}
    {ρ : Representation K Γ V} {k : ℤ} [Module.Finite (PadicAlgCl p) (hodgeTateMaps j ρL γ₀ k)]
    (hspan : Submodule.span K
      (⋃ (u : L →ₛₗ[φ] V) (_ : ∀ y : L, ∀ᶠ g in comap j (𝓝 1), u (ρL g y) = ρ g (u y)),
        Set.range u) = ⊤)
    (hk : hodgeTateJump j ρL γ₀ k = 0) : hodgeTateJump j ρ γ k = 0 := by
  have hbotL : hodgeTateMaps j ρL γ₀ k = ⊥ := (hodgeTateJump_eq_zero_iff k).mp hk
  have hbotV : hodgeTateMaps j ρ γ k = ⊥ := eq_bot_iff.mpr fun f hf ↦ by
    have hker : Submodule.span K
        (⋃ (u : L →ₛₗ[φ] V) (_ : ∀ y : L, ∀ᶠ g in comap j (𝓝 1), u (ρL g y) = ρ g (u y)),
          Set.range u) ≤ LinearMap.ker f := by
      refine Submodule.span_le.mpr ?_
      rintro v hv
      simp only [Set.mem_iUnion, Set.mem_range] at hv
      obtain ⟨u, hu_eq, y, rfl⟩ := hv
      exact (hodgeTateMaps.pull_eq_zero_iff k u hu_eq ⟨f, hf⟩).mp
        (Subtype.ext <| by simpa [hbotL] using (hodgeTateMaps.pull k u hu_eq ⟨f, hf⟩).property) y
    rw [hspan, top_le_iff] at hker
    exact LinearMap.ker_eq_top.mp hker
  rw [hodgeTateJump_def, hbotV, finrank_bot]

/-- If `Set.range j ∈ 𝓝 1`, `L →ₛₗ[algebraMap O ℂ_[p]] ℂ_[p]` is finite-dimensional over `ℂ_[p]`,
and the ranges of eventually equivariant `algebraMap O K`-semilinear maps from `L` span `V` over
`K`, then the union of the Hodge–Tate jump supports of `ρ` across all `γ : K →ₐ[O] ℂ_[p]` is
finite. -/
theorem finite_setOf_exists_hodgeTateJump_ne_zero [Algebra O K] [Algebra O ℂ_[p]]
    {ρL : Representation O Γ L} {ρ : Representation K Γ V} (hj : Set.range j ∈ 𝓝 1)
    [Module.Finite ℂ_[p] (L →ₛₗ[algebraMap O ℂ_[p]] ℂ_[p])]
    (hspan : Submodule.span K
      (⋃ (u : L →ₛₗ[algebraMap O K] V)
        (_ : ∀ y : L, ∀ᶠ g in comap j (𝓝 1), u (ρL g y) = ρ g (u y)),
        Set.range u) = ⊤) :
    {k : ℤ | ∃ γ : K →ₐ[O] ℂ_[p], hodgeTateJump j ρ γ.toRingHom k ≠ 0}.Finite := by
  refine (finite_support_hodgeTateJump (ρ := ρL) (γ := algebraMap O ℂ_[p]) hj).subset ?_
  rintro k ⟨γ, hk⟩
  have : RingHomCompTriple (algebraMap O K) γ.toRingHom (algebraMap O ℂ_[p]) :=
    ⟨γ.comp_algebraMap_of_tower O⟩
  have : Module.Finite (PadicAlgCl p) (hodgeTateMaps j ρL (algebraMap O ℂ_[p]) k) :=
    finite_hodgeTateMaps hj k
  exact fun h0 ↦ hk (hodgeTateJump_eq_zero_of_span_range_eq_top hspan h0)

end UniformJumpBounds

/-- If `Set.range j ∈ 𝓝 1` and `T →ₛₗ[γ] ℂ_[p]` is finite-dimensional over `ℂ_[p]`, then all
weights `u : ℤ` with nonzero `hodgeTateJump j ρ γ u` lie in `[-a, a]` for some `a : ℕ`. -/
theorem exists_bound_of_hodgeTateJump_ne_zero (hj : Set.range j ∈ 𝓝 1)
    [Module.Finite ℂ_[p] (T →ₛₗ[γ] ℂ_[p])] :
    ∃ a : ℕ, ∀ u : ℤ, hodgeTateJump j ρ γ u ≠ 0 → -(a : ℤ) ≤ u ∧ u ≤ (a : ℤ) := by
  classical
  have hfin := finite_support_hodgeTateJump (ρ := ρ) (γ := γ) hj
  refine ⟨hfin.toFinset.sup Int.natAbs, fun u hu ↦ ?_⟩
  have hle : u.natAbs ≤ hfin.toFinset.sup Int.natAbs :=
    Finset.le_sup (f := Int.natAbs) (hfin.mem_toFinset.mpr (Function.mem_support.mpr hu))
  omega

/-- The union of the Hodge–Tate jump supports of a family `ρ η i` across all `η`, `i`, and
`γ : R →ₐ[O] ℂ_[p]` is finite when the index types `I` and `ι η` are finite and each `ρ η i`
has finite jump support across `γ : R →ₐ[O] ℂ_[p]`. -/
theorem finite_setOf_exists_hodgeTateJump_ne_zero_family_of_finite {O I : Type*} {ι : I → Type*}
    {W : (η : I) → ι η → Type*} [CommSemiring O] [Algebra O R] [Algebra O ℂ_[p]]
    [Finite I] [∀ η, Finite (ι η)]
    [∀ η i, AddCommMonoid (W η i)] [∀ η i, Module R (W η i)]
    {ρ : (η : I) → (i : ι η) → Representation R Γ (W η i)}
    (hfin : ∀ η i,
      {k : ℤ | ∃ γ : R →ₐ[O] ℂ_[p], hodgeTateJump j (ρ η i) γ.toRingHom k ≠ 0}.Finite) :
    {k : ℤ | ∃ (η : I) (i : ι η) (γ : R →ₐ[O] ℂ_[p]),
      hodgeTateJump j (ρ η i) γ.toRingHom k ≠ 0}.Finite := by
  refine (Set.finite_iUnion fun η ↦ Set.finite_iUnion fun i ↦ hfin η i).subset ?_
  rintro k ⟨η, i, γ, hk⟩
  exact Set.mem_iUnion₂.mpr ⟨η, i, γ, hk⟩

/-- The union of the Hodge–Tate jump supports of a family `ρ η i` across all `η`, `i`, and
`γ : R →ₐ[O] ℂ_[p]` is finite when there is a finite label type `τ` and a family of multisets
`J : τ → Multiset ℤ` such that every `ρ η i` at every `γ : R →ₐ[O] ℂ_[p]` has jumps `J t` for
some `t : τ`. -/
theorem finite_setOf_exists_hodgeTateJump_ne_zero_family_of_hasHodgeTateJumps
    {O I τ : Type*} {ι : I → Type*} {W : (η : I) → ι η → Type*}
    [CommSemiring O] [Algebra O R] [Algebra O ℂ_[p]] [Finite τ]
    [∀ η i, AddCommMonoid (W η i)] [∀ η i, Module R (W η i)]
    {ρ : (η : I) → (i : ι η) → Representation R Γ (W η i)}
    (J : τ → Multiset ℤ)
    (hJ : ∀ η i (γ : R →ₐ[O] ℂ_[p]),
      ∃ t : τ, HasHodgeTateJumps j (ρ η i) γ.toRingHom (J t)) :
    {k : ℤ | ∃ (η : I) (i : ι η) (γ : R →ₐ[O] ℂ_[p]),
      hodgeTateJump j (ρ η i) γ.toRingHom k ≠ 0}.Finite := by
  refine (Set.finite_iUnion fun t : τ ↦ (J t).finite_toSet).subset ?_
  rintro k ⟨η, i, γ, hk⟩
  obtain ⟨t, ht⟩ := hJ η i γ
  rw [hasHodgeTateJumps_iff] at ht
  exact Set.mem_iUnion.mpr ⟨t, Multiset.count_ne_zero.mp ((ht k).symm.trans_ne hk)⟩

/-- If `r` has finitely many Hodge–Tate jumps across `R →ₐ[O] ℂ_[p]` and a family `ρ η i` has
finite combined Hodge–Tate jump support across `η`, `i`, and `γ : R →ₐ[O] ℂ_[p]`, then there is a
common bound `d : ℕ` on `k.natAbs` for all jumps of `r` and all `ρ η i` across
`γ : R →ₐ[O] ℂ_[p]`. -/
theorem exists_common_bound_of_hodgeTateJump_ne_zero {O I : Type*} {ι : I → Type*}
    {W : (η : I) → ι η → Type*} [CommSemiring O] [Algebra O R] [Algebra O ℂ_[p]]
    [∀ η i, AddCommMonoid (W η i)] [∀ η i, Module R (W η i)]
    {r : Representation R Γ T} {ρ : (η : I) → (i : ι η) → Representation R Γ (W η i)}
    (hr : {k : ℤ | ∃ γ : R →ₐ[O] ℂ_[p], hodgeTateJump j r γ.toRingHom k ≠ 0}.Finite)
    (hfam : {k : ℤ | ∃ (η : I) (i : ι η) (γ : R →ₐ[O] ℂ_[p]),
      hodgeTateJump j (ρ η i) γ.toRingHom k ≠ 0}.Finite) :
    ∃ d : ℕ, (∀ (γ : R →ₐ[O] ℂ_[p]) (k : ℤ), hodgeTateJump j r γ.toRingHom k ≠ 0 → k.natAbs ≤ d) ∧
      (∀ η i (γ : R →ₐ[O] ℂ_[p]) (k : ℤ),
        hodgeTateJump j (ρ η i) γ.toRingHom k ≠ 0 → k.natAbs ≤ d) := by
  obtain ⟨d, hd⟩ := ((hr.union hfam).image Int.natAbs).bddAbove
  exact ⟨d, fun γ k hk ↦ hd ⟨k, Or.inl ⟨γ, hk⟩, rfl⟩,
    fun η i γ k hk ↦ hd ⟨k, Or.inr ⟨η, i, γ, hk⟩, rfl⟩⟩

/-- Whenever `Set.range j ∈ 𝓝 1` and `T →ₛₗ[γ] ℂ_[p]` is finite-dimensional over `ℂ_[p]`, there
exists a multiset `J : Multiset ℤ` of Hodge–Tate jumps (`HasHodgeTateJumps j ρ γ J`). -/
theorem exists_hasHodgeTateJumps (hj : Set.range j ∈ 𝓝 1)
    [Module.Finite ℂ_[p] (T →ₛₗ[γ] ℂ_[p])] :
    ∃ J : Multiset ℤ, HasHodgeTateJumps j ρ γ J :=
  exists_hasHodgeTateJumps_iff.mpr (finite_support_hodgeTateJump hj)

end PadicComplex
