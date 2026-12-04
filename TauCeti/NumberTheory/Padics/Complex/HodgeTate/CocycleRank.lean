/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.NumberTheory.Padics.Complex.HodgeTate.Jump
public import TauCeti.RepresentationTheory.Coboundary
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import TauCeti.LinearAlgebra.Basis.Semilinear
import TauCeti.NumberTheory.Padics.Complex.HodgeTate.Finite

/-!
# Coboundary injectivity and cyclotomic vanishing for Hodge–Tate representations

This file establishes general reduction lemmas for coboundary injectivity and cyclotomic-twist
vanishing of submodules of `Γ → T` for Hodge–Tate representations without jump `0`, building on
`Representation.coboundary` and `Representation.exists_coboundary_eq_smul_of_finrank_eq`.

## Main results

* `PadicComplex.coboundary_injective_of_hodgeTateJump_eq_zero`: when `hodgeTateJump j ρ γ 0 = 0`,
  `ρ.coboundary` is injective (`T^Γ = 0`).
* `PadicComplex.coboundary_injective_of_eventually_twist`: when `Γ` acts on `T` near `1` via
  `twist (-a)` with `a ≠ 0`, `ρ.coboundary` is injective (`T^Γ = 0`).
* `PadicComplex.apply_eq_zero_of_eventually_twist_of_finrank_eq`: conditional vanishing for an
  arbitrary full-rank submodule `Z ≤ (Γ → T)` (`finrank R Z = finrank R T`) when `Γ` acts via
  `twist (-a)` near `1` with `a ≠ 0` (in the crystalline-cocycle application, this full-rank
  equality holds when `a > 0`, i.e., when there are no negative Hodge–Tate jumps).

## Provenance

Adapted and generalized from `grh-lean`
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC), file `src/Lib/PadicHodge/BlochKato.lean`
(`New.Period.IsPotentiallyCrystalline.exists_coboundary_eq_smul`,
`New.Period.crysCocycles.apply_eq_zero_of_cyclotomicGp`).
-/

public section

open Filter Module Submodule LinearMap Function
open scoped Topology

namespace PadicComplex

section HodgeTateCoboundary

variable {p : ℕ} [Fact p.Prime] {Γ R T : Type*} [Monoid Γ] [CommRing R]
  [AddCommGroup T] [Module R T]
  {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)} {ρ : Representation R Γ T} {γ : R →+* ℂ_[p]}

/-- If `Set.range j ∈ 𝓝 1`, `γ : R →+* ℂ_[p]` is injective, `T →ₛₗ[γ] ℂ_[p]` is spanned by
Hodge–Tate maps, and `hodgeTateJump j ρ γ 0 = 0`, then `ρ.coboundary` is injective (equivalently,
`T^Γ = 0`). -/
theorem coboundary_injective_of_hodgeTateJump_eq_zero [Module.Free R T] [Module.Finite R T]
    {m : Type*}
    (hj : Set.range j ∈ 𝓝 1) (hγ : Injective γ)
    {k : m → ℤ} {b : m → (T →ₛₗ[γ] ℂ_[p])} (hb : ∀ y, b y ∈ hodgeTateMaps j ρ γ (k y))
    (hb_span : ⊤ ≤ Submodule.span ℂ_[p] (Set.range b))
    (h0 : hodgeTateJump j ρ γ 0 = 0) :
    Injective ρ.coboundary := by
  classical
  let e := Module.Free.chooseBasis R T
  have : Module.Finite ℂ_[p] (T →ₛₗ[γ] ℂ_[p]) :=
    Module.Finite.equiv (e.semilinearMapEquivFun ℂ_[p] γ).symm
  have : Module.Finite (PadicAlgCl p) (hodgeTateMaps j ρ γ 0) :=
    finite_hodgeTateMaps (ρ := ρ) (γ := γ) hj 0
  have hbot : hodgeTateMaps j ρ γ 0 = ⊥ :=
    (hodgeTateJump_eq_zero_iff (j := j) (ρ := ρ) (γ := γ) 0).mp h0
  refine ρ.coboundary_injective_iff.mpr fun x hx_fix ↦ ?_
  have hb_zero : ∀ y : m, b y x = 0 := fun y ↦ by
    by_cases hky : k y = 0
    · have hmem : b y ∈ hodgeTateMaps j ρ γ 0 := hky ▸ hb y
      rw [hbot, Submodule.mem_bot] at hmem
      simp [hmem]
    · exact apply_eq_zero_of_mem_hodgeTateMaps_of_eventually_eq hj hky (hb y)
        (Eventually.of_forall fun g ↦ by rw [hx_fix g])
  have hall : ∀ f : T →ₛₗ[γ] ℂ_[p], f x = 0 := fun f ↦ by
    have hf : f ∈ Submodule.span ℂ_[p] (Set.range b) := hb_span trivial
    refine Submodule.span_induction (fun g hg ↦ ?_) (by simp)
      (fun g₁ g₂ _ _ h₁ h₂ ↦ by simp [h₁, h₂]) (fun c g _ h ↦ by simp [h]) hf
    obtain ⟨y, rfl⟩ := hg
    exact hb_zero y
  refine e.ext_elem fun i ↦ hγ ?_
  have hcoord := hall ((e.semilinearMapEquivFun ℂ_[p] γ).symm (Pi.single i 1))
  rw [Basis.semilinearMapEquivFun_symm_single_apply, smul_eq_mul, mul_one] at hcoord
  rw [hcoord, map_zero, Finsupp.zero_apply, map_zero]

/-- If `Set.range j ∈ 𝓝 1`, `γ : R →+* ℂ_[p]` is injective, `T` is torsion-free over `R`, and
`Γ` acts on `T` near `1` through a scalar `a_char : Γ → R` matching `twist (-a)` near `1` with
`a ≠ 0`, then `ρ.coboundary` is injective (equivalently, `T^Γ = 0`). -/
theorem coboundary_injective_of_eventually_twist [Module.IsTorsionFree R T]
    (hj : Set.range j ∈ 𝓝 1) (hγ : Injective γ)
    (a_char : Γ → R) {a : ℤ} (ha : a ≠ 0)
    (h_char : ∀ᶠ g in comap j (𝓝 1), γ (a_char g) = twist (-a) (j g).toRingEquiv)
    (h_act : ∀ x : T, ∀ᶠ g in comap j (𝓝 1), ρ g x = a_char g • x) :
    Injective ρ.coboundary := by
  have : IsDomain R := hγ.isDomain
  refine ρ.coboundary_injective_iff.mpr fun x hfix ↦ ?_
  by_contra hx_ne
  have htw_g : ∀ᶠ g in comap j (𝓝 1), twist (-a) (j g).toRingEquiv = 1 :=
    (h_char.and (h_act x)).mono fun g ⟨hg, hgx⟩ ↦ by
      have hsub : (a_char g - 1) • x = 0 := by
        rw [sub_smul, one_smul, ← hgx, hfix g, sub_self]
      have ha1 : a_char g = 1 := sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hx_ne)
      rw [← hg, ha1, map_one]
  have htw : ∀ᶠ σ in 𝓝 (1 : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p),
      twist (-a) σ.toRingEquiv * σ • (1 : ℂ_[p]) = twist 0 σ.toRingEquiv * 1 := by
    rw [← map_comap_of_mem hj, eventually_map]
    filter_upwards [htw_g] with g h1
    simp [h1]
  exact one_ne_zero (eq_zero_of_eventually_twist_mul_smul_eq (neg_ne_zero.mpr ha) htw)

/-- Conditional cyclotomic-twist vanishing (`a ≠ 0`): if `Γ` acts on `T` near `1` through a scalar
`a_char : Γ → R` matching `χ ^ (-a)` near `1` (`a ≠ 0`), and `Z ≤ (Γ → T)` is a finite
`R`-submodule containing all coboundaries with `finrank R Z = finrank R T`, then every `c ∈ Z`
vanishes at every `s : Γ` with `ρ s = 1`. In the crystalline-cocycle application, the full-rank
hypothesis `hrank` holds when there are no negative Hodge–Tate jumps (i.e. `a > 0`). -/
theorem apply_eq_zero_of_eventually_twist_of_finrank_eq [Module.IsTorsionFree R T]
    (hj : Set.range j ∈ 𝓝 1) (hγ : Injective γ)
    (a_char : Γ → R) {a : ℤ} (ha : a ≠ 0)
    (h_char : ∀ᶠ g in comap j (𝓝 1), γ (a_char g) = twist (-a) (j g).toRingEquiv)
    (h_act : ∀ x : T, ∀ᶠ g in comap j (𝓝 1), ρ g x = a_char g • x)
    {Z : Submodule R (Γ → T)} [Module.Finite R Z]
    (hcob : ∀ x : T, ρ.coboundary x ∈ Z)
    (hrank : Module.finrank R Z = Module.finrank R T)
    {c : Γ → T} (hc : c ∈ Z) {s : Γ} (hρs : ρ s = 1) :
    c s = 0 := by
  have : IsDomain R := hγ.isDomain
  have hinj := coboundary_injective_of_eventually_twist hj hγ a_char ha h_char h_act
  obtain ⟨t, ht, x, hx⟩ := ρ.exists_coboundary_eq_smul_of_finrank_eq hinj hcob hrank hc
  have hs : t • c s = 0 := by
    have := congrFun hx s
    simpa [hρs] using this.symm
  exact (smul_eq_zero.mp hs).resolve_left ht

end HodgeTateCoboundary

end PadicComplex
