/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Complex.HodgeTate.Finite
public import TauCeti.NumberTheory.Padics.Complex.HodgeTate.Twist

/-!
# Hodge–Tate jump bounds and cyclotomic twists for trace limits

Local Hodge–Tate jump finiteness and cyclotomic-twist bounds used when passing to limits of
traces: uniform finiteness of jumps across all `γ : K →ₐ[O] ℂ_[p]` via semilinear maps from a
finite-dimensional source (`hodgeTateJump_eq_zero_of_lattice_factor`,
`finite_setOf_exists_hodgeTateJump_ne_zero`), and shifting jumps into `[0, 2d]` by a common
cyclotomic twist (`mem_Icc_of_hodgeTateJump_ne_zero_of_cyclotomic_twist`,
`exists_common_hodgeTateJump_bound`).

## References
* L. Berger, *Limites de représentations cristallines*, Compositio Math. **140** (2004), 1473–1498.
* Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
  `src/Lib/PadicHodge/Limit/TraceLimit.lean` (`finite_setOf_jump_ne_zero`,
  `isCrystallineUpTo_tateTwistHom`, `IsTraceLimit.finite_setOf_jump_approx_ne_zero`).
-/

public section
open Filter Topology
namespace PadicComplex

section UniformJumpBounds

variable {p : ℕ} [Fact p.Prime] {Γ O K L V : Type*} [Monoid Γ] [CommSemiring O] [CommSemiring K]
  [AddCommMonoid L] [Module O L] [AddCommMonoid V] [Module K V]
  {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)}

/-- If `L →ₛₗ[γ₀] ℂ_[p]` is finite-dimensional over `ℂ_[p]`, `γ : K →+* ℂ_[p]` is compatible with
`γ₀ : O →+* ℂ_[p]` via `φ : O →+* K`, and every vector of `V` lies in the image of an eventually
equivariant `φ`-semilinear map from `L`, then `hodgeTateJump j ρL γ₀ k = 0` forces
`hodgeTateJump j ρ γ k = 0`. -/
theorem hodgeTateJump_eq_zero_of_lattice_factor {φ : O →+* K} {γ₀ : O →+* ℂ_[p]} {γ : K →+* ℂ_[p]}
    [RingHomCompTriple φ γ γ₀] {ρL : Representation O Γ L} {ρ : Representation K Γ V}
    (hj : Set.range j ∈ 𝓝 1) [Module.Finite ℂ_[p] (L →ₛₗ[γ₀] ℂ_[p])]
    (hfac : ∀ v : V, ∃ u : L →ₛₗ[φ] V,
      (∀ y : L, ∀ᶠ g in comap j (𝓝 1), u (ρL g y) = ρ g (u y)) ∧ v ∈ Set.range u)
    {k : ℤ} (hk : hodgeTateJump j ρL γ₀ k = 0) : hodgeTateJump j ρ γ k = 0 := by
  have : Module.Finite (PadicAlgCl p) (hodgeTateMaps j ρL γ₀ k) := finite_hodgeTateMaps hj k
  have hbotL : hodgeTateMaps j ρL γ₀ k = ⊥ := (hodgeTateJump_eq_zero_iff k).mp hk
  have hbotV : hodgeTateMaps j ρ γ k = ⊥ := eq_bot_iff.mpr fun f hf ↦ LinearMap.ext fun v ↦ by
    obtain ⟨u, hu_eq, y, rfl⟩ := hfac v
    exact (hodgeTateMaps.pull_eq_zero_iff k u hu_eq ⟨f, hf⟩).mp
      (Subtype.ext <| by simpa [hbotL] using (hodgeTateMaps.pull k u hu_eq ⟨f, hf⟩).property) y
  rw [hodgeTateJump_def, hbotV, finrank_bot]

/-- If `L →ₛₗ[algebraMap O ℂ_[p]] ℂ_[p]` is finite-dimensional over `ℂ_[p]` and every vector of `V`
lies in the image of an eventually equivariant `algebraMap O K`-semilinear map from `L`, then the
union of the Hodge–Tate jump supports of `ρ` across all `γ : K →ₐ[O] ℂ_[p]` is finite. -/
theorem finite_setOf_exists_hodgeTateJump_ne_zero [Algebra O K] [Algebra O ℂ_[p]]
    {ρL : Representation O Γ L} {ρ : Representation K Γ V} (hj : Set.range j ∈ 𝓝 1)
    [Module.Finite ℂ_[p] (L →ₛₗ[algebraMap O ℂ_[p]] ℂ_[p])]
    (hfac : ∀ v : V, ∃ u : L →ₛₗ[algebraMap O K] V,
      (∀ y : L, ∀ᶠ g in comap j (𝓝 1), u (ρL g y) = ρ g (u y)) ∧ v ∈ Set.range u) :
    {k : ℤ | ∃ γ : K →ₐ[O] ℂ_[p], hodgeTateJump j ρ γ.toRingHom k ≠ 0}.Finite := by
  refine (finite_support_hodgeTateJump (ρ := ρL) (γ := algebraMap O ℂ_[p]) hj).subset ?_
  rintro k ⟨γ, hk⟩
  have : RingHomCompTriple (algebraMap O K) γ.toRingHom (algebraMap O ℂ_[p]) :=
    ⟨γ.comp_algebraMap_of_tower O⟩
  exact fun h0 ↦ hk (hodgeTateJump_eq_zero_of_lattice_factor hj hfac h0)

end UniformJumpBounds

section TwistRangeAndCommonBound

variable {p : ℕ} [Fact p.Prime] {Γ K V : Type*} [Monoid Γ] [CommSemiring K] [AddCommMonoid V]
  [Module K V] {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)}

/-- If `ρ'` is the twist of `ρ` by `a`, which matches `twist (-d)` near `1`, and every
Hodge–Tate jump of `ρ` has `k.natAbs ≤ d`, then every Hodge–Tate jump of `ρ'` lies in
`[0, 2d]`. -/
theorem mem_Icc_of_hodgeTateJump_ne_zero_of_cyclotomic_twist {ρ ρ' : Representation K Γ V}
    {γ : K →+* ℂ_[p]} {d : ℕ} (a : Γ → K)
    (h_char : ∀ᶠ g in comap j (𝓝 1), γ (a g) = twist (-d : ℤ) (j g).toRingEquiv)
    (h_twist : ∀ x : V, ∀ᶠ g in comap j (𝓝 1), ρ' g x = a g • ρ g x)
    (h_bound : ∀ k : ℤ, hodgeTateJump j ρ γ k ≠ 0 → k.natAbs ≤ d)
    {k : ℤ} (hk : hodgeTateJump j ρ' γ k ≠ 0) : k ∈ Set.Icc 0 (2 * (d : ℤ)) := by
  have h := hodgeTateJump_twist_of_cyclotomic (j := j) (ρ := ρ) (ρ' := ρ') (γ := γ)
    a (-d : ℤ) h_char h_twist (k - d)
  rw [sub_neg_eq_add, sub_add_cancel] at h
  have habs := h_bound (k - d) (h ▸ hk)
  exact ⟨by omega, by omega⟩

/-- If `r` has finitely many Hodge–Tate jumps across `K →ₐ[O] ℂ_[p]` and the union of the
Hodge–Tate jump supports of a family `ρ η i` across all `η`, `i`, and `γ : K →ₐ[O] ℂ_[p]` is
finite, then there is a common bound `d : ℕ` on `k.natAbs` for all jumps of `r` and all
`ρ η i`. -/
theorem exists_common_hodgeTateJump_bound {O I : Type*} {ι : I → Type*}
    {W : (η : I) → ι η → Type*} [CommSemiring O] [Algebra O K] [Algebra O ℂ_[p]]
    [∀ η i, AddCommMonoid (W η i)] [∀ η i, Module K (W η i)]
    {r : Representation K Γ V} {ρ : (η : I) → (i : ι η) → Representation K Γ (W η i)}
    (hr : {k : ℤ | ∃ γ : K →ₐ[O] ℂ_[p], hodgeTateJump j r γ.toRingHom k ≠ 0}.Finite)
    (hρ : {k : ℤ | ∃ (η : I) (i : ι η) (γ : K →ₐ[O] ℂ_[p]),
      hodgeTateJump j (ρ η i) γ.toRingHom k ≠ 0}.Finite) :
    ∃ d : ℕ, (∀ (γ : K →ₐ[O] ℂ_[p]) (k : ℤ), hodgeTateJump j r γ.toRingHom k ≠ 0 → k.natAbs ≤ d) ∧
      (∀ η i (γ : K →ₐ[O] ℂ_[p]) (k : ℤ),
        hodgeTateJump j (ρ η i) γ.toRingHom k ≠ 0 → k.natAbs ≤ d) := by
  obtain ⟨d, hd⟩ := ((hr.union hρ).image Int.natAbs).bddAbove
  exact ⟨d, fun γ k hk ↦ hd ⟨k, Or.inl ⟨γ, hk⟩, rfl⟩,
    fun η i γ k hk ↦ hd ⟨k, Or.inr ⟨η, i, γ, hk⟩, rfl⟩⟩

end TwistRangeAndCommonBound

end PadicComplex
