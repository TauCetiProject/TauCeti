/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import TauCeti.NumberTheory.Padics.Complex.HodgeTate.Jump
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing

/-!
# Exact sequences and extensions for Hodge–Tate maps and jumps

Building on `TauCeti.NumberTheory.Padics.Complex.HodgeTate.Jump`, we study the behaviour of the
weight-`u` Hodge–Tate map spaces `PadicComplex.hodgeTateMaps j ρ γ u` and their dimensions
`PadicComplex.hodgeTateJump j ρ γ u` along exact sequences and extensions of representations.

Pulling back Hodge–Tate maps is contravariant and left exact:
* `PadicComplex.hodgeTateMaps.pull_injective_of_surjective`: pullback along a surjective
  eventually-equivariant semilinear map is injective, giving `hodgeTateJump_le_of_surjective`.
* `PadicComplex.hodgeTateMaps.exact_pull`: for an exact sequence `T₁ →[i] T₂ →[q] T₃` of
  representations with `q` surjective and `i`, `q` eventually equivariant near `1`, the pullback
  sequence `hodgeTateMaps j ρ₃ γ u → hodgeTateMaps j ρ₂ γ u → hodgeTateMaps j ρ₁ γ u` is exact.
* `PadicComplex.hodgeTateJump_le_add_of_exact`: Hodge–Tate jumps are subadditive on exact
  sequences when the outer weight spaces are finite-dimensional.
* `PadicComplex.hodgeTateMaps_trivial_eq_bot`, `PadicComplex.hodgeTateJump_trivial_of_ne_zero`:
  when `Set.range j ∈ 𝓝 1`, a trivial representation has no nonzero Hodge–Tate maps of weight
  `u ≠ 0` by Tate's theorem near `1`.
* `PadicComplex.hodgeTateMaps.pull_injective_of_trivial_quotient`,
  `PadicComplex.hodgeTateJump_le_of_trivial_quotient`: if `ρ₂ g y - y` eventually lies in
  `LinearMap.range i` near `1`, then pullback along `i` is injective in every nonzero weight
  `u ≠ 0`, bounding `hodgeTateJump j ρ₂ γ u ≤ hodgeTateJump j ρ₁ γ u`.

## References

* J.-M. Fontaine, *Représentations p-adiques semi-stables*, Astérisque **223** (1994).
* O. Brinon and B. Conrad, *CMI summer school notes on `p`-adic Hodge theory* (2009), §2.

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/PadicHodge/BlochKato.lean` (`New.Period.jump_extensionRep_le`).
-/

public section

open Topology Filter Module

namespace PadicComplex

section Surjective

variable {p : ℕ} [Fact p.Prime] {Γ R R' T T' : Type*} [Monoid Γ]
  [CommSemiring R] [AddCommMonoid T] [Module R T]
  [CommSemiring R'] [AddCommMonoid T'] [Module R' T']
  {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)}
  {ρ : Representation R Γ T} {σ : Representation R' Γ T'}
  {γ : R →+* ℂ_[p]} {γ' : R' →+* ℂ_[p]} {φ : R' →+* R}

/-- Pulling back Hodge–Tate maps along a surjective eventually-equivariant semilinear map is
injective. -/
theorem hodgeTateMaps.pull_injective_of_surjective [RingHomCompTriple φ γ γ'] (u : ℤ)
    {q : T' →ₛₗ[φ] T} (hq : ∀ x : T', ∀ᶠ g in comap j (𝓝 1), q (σ g x) = ρ g (q x))
    (hq_surj : Function.Surjective q) :
    Function.Injective
      (hodgeTateMaps.pull (j := j) (ρ := ρ) (σ := σ) (γ := γ) (γ' := γ') u q hq) := by
  intro f₁ f₂ hf
  ext y
  obtain ⟨x, rfl⟩ := hq_surj y
  simpa only [hodgeTateMaps.pull_apply, LinearMap.comp_apply] using
    LinearMap.congr_fun (congrArg Subtype.val hf) x

/-- A surjective eventually-equivariant semilinear map bounds the Hodge–Tate jump of the target
by that of the source. -/
theorem hodgeTateJump_le_of_surjective [RingHomCompTriple φ γ γ'] (u : ℤ)
    {q : T' →ₛₗ[φ] T} (hq : ∀ x : T', ∀ᶠ g in comap j (𝓝 1), q (σ g x) = ρ g (q x))
    (hq_surj : Function.Surjective q) [Module.Finite (PadicAlgCl p) (hodgeTateMaps j σ γ' u)] :
    hodgeTateJump j ρ γ u ≤ hodgeTateJump j σ γ' u := by
  rw [hodgeTateJump_def, hodgeTateJump_def]
  exact LinearMap.finrank_le_finrank_of_injective
    (hodgeTateMaps.pull_injective_of_surjective u hq hq_surj)

end Surjective

section Exact

variable {p : ℕ} [Fact p.Prime] {Γ R T₁ T₂ T₃ : Type*} [Monoid Γ] [CommSemiring R]
  [AddCommMonoid T₁] [Module R T₁] [AddCommGroup T₂] [Module R T₂]
  [AddCommGroup T₃] [Module R T₃]
  {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)}
  {ρ₁ : Representation R Γ T₁} {ρ₂ : Representation R Γ T₂} {ρ₃ : Representation R Γ T₃}
  {γ : R →+* ℂ_[p]}

/-- Left exactness of `hodgeTateMaps.pull`: if `T₁ →[i] T₂ →[q] T₃` is exact with `q` surjective
and `i`, `q` eventually equivariant near `1`, then pulling back weight-`u` Hodge–Tate maps gives
an exact sequence `hodgeTateMaps j ρ₃ γ u → hodgeTateMaps j ρ₂ γ u → hodgeTateMaps j ρ₁ γ u`. -/
theorem hodgeTateMaps.exact_pull (u : ℤ)
    {i : T₁ →ₗ[R] T₂} (hi : ∀ x : T₁, ∀ᶠ g in comap j (𝓝 1), i (ρ₁ g x) = ρ₂ g (i x))
    {q : T₂ →ₗ[R] T₃} (hq : ∀ x : T₂, ∀ᶠ g in comap j (𝓝 1), q (ρ₂ g x) = ρ₃ g (q x))
    (hex : Function.Exact i q) (hq_surj : Function.Surjective q) :
    Function.Exact
      (hodgeTateMaps.pull (j := j) (ρ := ρ₃) (σ := ρ₂) (γ := γ) (γ' := γ) u q hq)
      (hodgeTateMaps.pull (j := j) (ρ := ρ₂) (σ := ρ₁) (γ := γ) (γ' := γ) u i hi) := by
  intro f
  constructor
  · intro hf
    have hvan : ∀ t : T₁, f.val (i t) = 0 := fun t ↦ by
      simpa only [hodgeTateMaps.pull_apply, LinearMap.comp_apply, ZeroMemClass.coe_zero,
        LinearMap.zero_apply] using LinearMap.congr_fun (congrArg Subtype.val hf) t
    have hg_comp : ∀ x : T₂, f.val (Function.surjInv hq_surj (q x)) = f.val x := fun x ↦ by
      have hq_sub : q (Function.surjInv hq_surj (q x) - x) = 0 := by
        rw [map_sub, Function.surjInv_eq hq_surj, sub_self]
      obtain ⟨t, ht⟩ := (hex _).mp hq_sub
      exact sub_eq_zero.mp (by rw [← map_sub, ← ht, hvan t])
    let g : T₃ →ₛₗ[γ] ℂ_[p] :=
      { toFun := fun z ↦ f.val (Function.surjInv hq_surj z)
        map_add' := fun z₁ z₂ ↦ by
          obtain ⟨x₁, rfl⟩ := hq_surj z₁
          obtain ⟨x₂, rfl⟩ := hq_surj z₂
          rw [← map_add, hg_comp, map_add, hg_comp, hg_comp]
        map_smul' := fun r z ↦ by
          obtain ⟨x, rfl⟩ := hq_surj z
          rw [← q.map_smul, hg_comp, f.val.map_smulₛₗ, hg_comp] }
    have hg_mem : g ∈ hodgeTateMaps j ρ₃ γ u := mem_hodgeTateMaps.mpr fun z ↦ by
      obtain ⟨x, rfl⟩ := hq_surj z
      filter_upwards [hq x, (mem_hodgeTateMaps.mp f.prop) x] with g₀ hqg hfw
      simpa only [g, LinearMap.coe_mk, AddHom.coe_mk, ← hqg, hg_comp] using hfw
    exact ⟨⟨g, hg_mem⟩, Subtype.ext <| LinearMap.ext fun x ↦ by
      simpa only [hodgeTateMaps.pull_apply, LinearMap.comp_apply, g, LinearMap.coe_mk,
        AddHom.coe_mk] using hg_comp x⟩
  · rintro ⟨g, rfl⟩
    ext t
    simp only [hodgeTateMaps.pull_apply, LinearMap.comp_apply, ZeroMemClass.coe_zero,
      LinearMap.zero_apply, hex.apply_apply_eq_zero t, map_zero]

/-- Subadditivity of Hodge–Tate jumps on exact sequences: if `T₁ →[i] T₂ →[q] T₃` is exact with
`q` surjective and `i`, `q` eventually equivariant near `1`, and the outer weight-`u` Hodge–Tate
spaces are finite-dimensional, then `hodgeTateJump j ρ₂ γ u ≤ hodgeTateJump j ρ₁ γ u +
hodgeTateJump j ρ₃ γ u`. -/
theorem hodgeTateJump_le_add_of_exact (u : ℤ)
    {i : T₁ →ₗ[R] T₂} (hi : ∀ x : T₁, ∀ᶠ g in comap j (𝓝 1), i (ρ₁ g x) = ρ₂ g (i x))
    {q : T₂ →ₗ[R] T₃} (hq : ∀ x : T₂, ∀ᶠ g in comap j (𝓝 1), q (ρ₂ g x) = ρ₃ g (q x))
    (hex : Function.Exact i q) (hq_surj : Function.Surjective q)
    [Module.Finite (PadicAlgCl p) (hodgeTateMaps j ρ₁ γ u)]
    [Module.Finite (PadicAlgCl p) (hodgeTateMaps j ρ₃ γ u)] :
    hodgeTateJump j ρ₂ γ u ≤ hodgeTateJump j ρ₁ γ u + hodgeTateJump j ρ₃ γ u := by
  let pi := hodgeTateMaps.pull (j := j) (ρ := ρ₂) (σ := ρ₁) (γ := γ) (γ' := γ) u i hi
  let pq := hodgeTateMaps.pull (j := j) (ρ := ρ₃) (σ := ρ₂) (γ := γ) (γ' := γ) u q hq
  let R₁ : Submodule (PadicAlgCl p) (T₁ →ₛₗ[γ] ℂ_[p]) :=
    LinearMap.range ((hodgeTateMaps j ρ₁ γ u).subtype.comp pi)
  have hR₁_le : R₁ ≤ hodgeTateMaps j ρ₁ γ u := fun _ ⟨v, hv⟩ ↦ hv ▸ (pi v).prop
  let b₁ := Basis.ofVectorSpace (PadicAlgCl p) R₁
  let b₃ := Basis.ofVectorSpace (PadicAlgCl p) (hodgeTateMaps j ρ₃ γ u)
  let _ := @Fintype.ofFinite _ <| (b₁.linearIndependent.map_injOn (Submodule.inclusion hR₁_le)
      (Submodule.inclusion_injective hR₁_le).injOn).finite
  let _ := @Fintype.ofFinite _ (Module.Finite.finite_basis b₃)
  let lift : Basis.ofVectorSpaceIndex (PadicAlgCl p) R₁ → hodgeTateMaps j ρ₂ γ u :=
    fun k ↦ (b₁ k).prop.choose
  have hlift : ∀ k, (pi (lift k) : T₁ →ₛₗ[γ] ℂ_[p]) = (b₁ k).val := fun k ↦ (b₁ k).prop.choose_spec
  let Φ := Fintype.linearCombination (PadicAlgCl p) (Sum.elim lift (pq ∘ b₃))
  have hΦ_surj : Function.Surjective Φ := fun v ↦ by
    let c₁ := b₁.repr ⟨(pi v : T₁ →ₛₗ[γ] ℂ_[p]), ⟨v, rfl⟩⟩
    have hdiff : pi (v - ∑ k, c₁ k • lift k) = 0 := by
      have hsum : (pi (∑ k, c₁ k • lift k) : T₁ →ₛₗ[γ] ℂ_[p]) = (pi v : T₁ →ₛₗ[γ] ℂ_[p]) := by
        have h : (pi (∑ k, c₁ k • lift k) : T₁ →ₛₗ[γ] ℂ_[p]) =
            ((∑ k, c₁ k • b₁ k : R₁) : T₁ →ₛₗ[γ] ℂ_[p]) := by simp [map_sum, hlift]
        rw [h, b₁.sum_repr ⟨(pi v : T₁ →ₛₗ[γ] ℂ_[p]), ⟨v, rfl⟩⟩]
      refine Subtype.ext <| LinearMap.ext fun t ↦ ?_
      simpa only [pi, hodgeTateMaps.pull_apply, LinearMap.comp_apply, ZeroMemClass.coe_zero,
        LinearMap.zero_apply, AddSubgroupClass.coe_sub, LinearMap.sub_apply, sub_eq_zero] using
        (LinearMap.congr_fun hsum t).symm
    obtain ⟨w, hw⟩ := (hodgeTateMaps.exact_pull u hi hq hex hq_surj (v - ∑ k, c₁ k • lift k)).mp
      hdiff
    refine ⟨Sum.elim c₁ (b₃.repr w), ?_⟩
    simp only [Φ, pq, Fintype.linearCombination_apply, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr, Function.comp_apply, ← map_smul, ← map_sum, b₃.sum_repr, hw]
    abel
  refine (?_ : hodgeTateJump j ρ₂ γ u ≤ finrank (PadicAlgCl p) R₁ + hodgeTateJump j ρ₃ γ u).trans
    (Nat.add_le_add_right (by rw [hodgeTateJump_def]; exact Submodule.finrank_mono hR₁_le) _)
  rw [hodgeTateJump_def, hodgeTateJump_def, Module.finrank_eq_card_basis b₁,
    Module.finrank_eq_card_basis b₃]
  simpa [Module.finrank_pi, Fintype.card_sum] using
    LinearMap.finrank_le_finrank_of_surjective hΦ_surj

end Exact

section Trivial

variable {p : ℕ} [Fact p.Prime] {Γ R T : Type*} [Monoid Γ] [CommSemiring R]
  [AddCommMonoid T] [Module R T] {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)}
  {γ : R →+* ℂ_[p]}

/-- When `Set.range j ∈ 𝓝 1`, a trivial representation has no nonzero Hodge–Tate maps of nonzero
weight `u`. -/
theorem hodgeTateMaps_trivial_eq_bot (hj : Set.range j ∈ 𝓝 1) {u : ℤ} (hu : u ≠ 0) :
    hodgeTateMaps j (Representation.trivial R Γ T) γ u = ⊥ := by
  refine eq_bot_iff.mpr fun f hf ↦ LinearMap.ext fun x ↦ ?_
  refine eq_zero_of_eventually_twist_mul_smul_eq (neg_ne_zero.mpr hu) ?_
  filter_upwards [Filter.eventually_comap.mp ((mem_hodgeTateMaps.mp hf) x), hj] with σ hσ hmem
  obtain ⟨g, rfl⟩ := hmem
  simpa only [twist_zero, one_mul, Representation.trivial_apply] using (hσ g rfl).symm

/-- When `Set.range j ∈ 𝓝 1`, every nonzero-weight Hodge–Tate jump of a trivial representation is
zero. -/
theorem hodgeTateJump_trivial_of_ne_zero (hj : Set.range j ∈ 𝓝 1) {u : ℤ} (hu : u ≠ 0) :
    hodgeTateJump j (Representation.trivial R Γ T) γ u = 0 := by
  rw [hodgeTateJump_def, hodgeTateMaps_trivial_eq_bot hj hu, finrank_bot]

end Trivial

section TrivialQuotient

variable {p : ℕ} [Fact p.Prime] {Γ R T₁ T₂ : Type*} [Monoid Γ] [CommSemiring R]
  [AddCommMonoid T₁] [Module R T₁] [AddCommGroup T₂] [Module R T₂]
  {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)}
  {ρ₁ : Representation R Γ T₁} {ρ₂ : Representation R Γ T₂} {γ : R →+* ℂ_[p]}

/-- If `i : T₁ →ₗ[R] T₂` is eventually equivariant near `1` and `ρ₂` acts trivially modulo
`LinearMap.range i` near `1`, then pulling back Hodge–Tate maps along `i` is injective in every
nonzero weight `u`. -/
theorem hodgeTateMaps.pull_injective_of_trivial_quotient (hj : Set.range j ∈ 𝓝 1) {u : ℤ}
    (hu : u ≠ 0) {i : T₁ →ₗ[R] T₂}
    (hi : ∀ x : T₁, ∀ᶠ g in comap j (𝓝 1), i (ρ₁ g x) = ρ₂ g (i x))
    (hquot : ∀ y : T₂, ∀ᶠ g in comap j (𝓝 1), ρ₂ g y - y ∈ LinearMap.range i) :
    Function.Injective
      (hodgeTateMaps.pull (j := j) (ρ := ρ₂) (σ := ρ₁) (γ := γ) (γ' := γ) u i hi) := by
  refine (injective_iff_map_eq_zero _).mpr fun f hf ↦ Subtype.ext <| LinearMap.ext fun y ↦ ?_
  have hvan : ∀ t : T₁, f.val (i t) = 0 := fun t ↦ by
    simpa only [hodgeTateMaps.pull_apply, LinearMap.comp_apply, ZeroMemClass.coe_zero,
      LinearMap.zero_apply] using LinearMap.congr_fun (congrArg Subtype.val hf) t
  have hev : ∀ᶠ g in comap j (𝓝 1),
      twist (-u) (j g).toRingEquiv * j g • f.val y = twist 0 (j g).toRingEquiv * f.val y := by
    filter_upwards [(mem_hodgeTateMaps.mp f.prop) y, hquot y] with g hfw ⟨t, ht⟩
    have hfix : f.val (ρ₂ g y) = f.val y := sub_eq_zero.mp (by rw [← map_sub, ← ht, hvan t])
    simpa only [twist_zero, one_mul, hfix] using hfw.symm
  refine eq_zero_of_eventually_twist_mul_smul_eq (neg_ne_zero.mpr hu) ?_
  filter_upwards [Filter.eventually_comap.mp hev, hj] with σ hσ hmem
  obtain ⟨g, rfl⟩ := hmem
  exact hσ g rfl

/-- If `i : T₁ →ₗ[R] T₂` is eventually equivariant near `1` and `ρ₂` acts trivially modulo
`LinearMap.range i` near `1`, then every nonzero-weight Hodge–Tate jump of `ρ₂` is at most that
of `ρ₁`. -/
theorem hodgeTateJump_le_of_trivial_quotient (hj : Set.range j ∈ 𝓝 1) {u : ℤ} (hu : u ≠ 0)
    {i : T₁ →ₗ[R] T₂}
    (hi : ∀ x : T₁, ∀ᶠ g in comap j (𝓝 1), i (ρ₁ g x) = ρ₂ g (i x))
    (hquot : ∀ y : T₂, ∀ᶠ g in comap j (𝓝 1), ρ₂ g y - y ∈ LinearMap.range i)
    [Module.Finite (PadicAlgCl p) (hodgeTateMaps j ρ₁ γ u)] :
    hodgeTateJump j ρ₂ γ u ≤ hodgeTateJump j ρ₁ γ u := by
  rw [hodgeTateJump_def, hodgeTateJump_def]
  exact LinearMap.finrank_le_finrank_of_injective
    (hodgeTateMaps.pull_injective_of_trivial_quotient hj hu hi hquot)

end TrivialQuotient

end PadicComplex
