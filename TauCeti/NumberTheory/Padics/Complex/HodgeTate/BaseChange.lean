/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.IsBaseChangeHom
public import TauCeti.NumberTheory.Padics.Complex.HodgeTate.Jump

/-!
# Extension of scalars for Hodge–Tate maps and jumps

Building on `TauCeti.NumberTheory.Padics.Complex.HodgeTate.Jump`, we prove that extension of
scalars preserves Hodge–Tate weight spaces `hodgeTateMaps j ρ γ u` and jumps
`hodgeTateJump j ρ γ u`:

* `PadicComplex.hodgeTateMaps.baseChangeEquiv`: if `h : T →ₗ[R] T'` is a base change of `T` to an
  `R`-algebra `R'` (`IsBaseChange R' h`), with compatible scalar maps
  `γ = γ'.comp (algebraMap R R')`
  (witnessed by `[RingHomCompTriple (algebraMap R R') γ' γ]`), eventually fixed scalars `γ' r`, and
  pointwise eventual equivariance `h (ρ g x) = ρ' g (h x)` near `1`, then pullback along `h` is a
  `PadicAlgCl p`-linear equivalence
  `hodgeTateMaps j ρ' γ' u ≃ₗ[PadicAlgCl p] hodgeTateMaps j ρ γ u`.
* `PadicComplex.hodgeTateMaps.baseChangeEquiv_apply` and `baseChangeEquiv_symm_apply`: forward
  evaluation and inverse restriction laws.
* `PadicComplex.hodgeTateJump_baseChange` and `PadicComplex.hasHodgeTateJumps_baseChange`:
  invariance of Hodge–Tate jumps and jump multisets under extension of scalars.

## References

* J.-M. Fontaine, *Représentations p-adiques semi-stables*, Astérisque **223** (1994).
* O. Brinon and B. Conrad, *CMI summer school notes on `p`-adic Hodge theory* (2009), §2.
* Adapted and generalized from `grh/src/Lib/PadicHodge/Crystalline/HodgeTateJumps.lean` in grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC):
  `New.Period.jump_baseChange`.
-/

public section

open Topology Filter Module

namespace PadicComplex

section BaseChange

variable {p : ℕ} [Fact p.Prime] {Γ R R' T T' : Type*} [Monoid Γ]
  [CommSemiring R] [CommSemiring R'] [Algebra R R']
  [AddCommMonoid T] [Module R T]
  [AddCommMonoid T'] [Module R T'] [Module R' T'] [IsScalarTower R R' T']
  {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)}
  {ρ : Representation R Γ T} {ρ' : Representation R' Γ T'}
  {γ : R →+* ℂ_[p]} {γ' : R' →+* ℂ_[p]}

/-- Extension of scalars for Hodge–Tate weight spaces: if `h : T →ₗ[R] T'` is a base change to
`R'` (`IsBaseChange R' h`), with compatible scalar maps `γ = γ'.comp (algebraMap R R')`
(`[RingHomCompTriple (algebraMap R R') γ' γ]`), eventually fixed scalars `γ' r`, and pointwise
eventual equivariance `h (ρ g x) = ρ' g (h x)` near `1`, then pullback along `h` (viewed as an
`algebraMap R R'`-semilinear map) is a `PadicAlgCl p`-linear equivalence from
`hodgeTateMaps j ρ' γ' u` to `hodgeTateMaps j ρ γ u`. -/
noncomputable def hodgeTateMaps.baseChangeEquiv [RingHomCompTriple (algebraMap R R') γ' γ] (u : ℤ)
    (h : T →ₗ[R] T') (hbc : IsBaseChange R' h)
    (hγ' : ∀ r : R', ∀ᶠ g in comap j (𝓝 1), j g • γ' r = γ' r)
    (hh : ∀ x : T, ∀ᶠ g in comap j (𝓝 1), h (ρ g x) = ρ' g (h x)) :
    hodgeTateMaps j ρ' γ' u ≃ₗ[PadicAlgCl p] hodgeTateMaps j ρ γ u :=
  let hₛ : T →ₛₗ[algebraMap R R'] T' :=
    { toFun := h, map_add' := h.map_add, map_smul' := fun r x ↦ by simp [algebraMap_smul] }
  let _ : Algebra R' ℂ_[p] := γ'.toAlgebra
  let _ : Algebra R ℂ_[p] := γ.toAlgebra
  have _ : IsScalarTower R R' ℂ_[p] :=
    ⟨fun r r' c ↦ by
      simp only [Algebra.smul_def, RingHom.algebraMap_toAlgebra, map_mul,
        RingHomCompTriple.comp_apply (σ₁₂ := algebraMap R R') (σ₂₃ := γ') (σ₁₃ := γ), mul_assoc]⟩
  let liftHT (f : hodgeTateMaps j ρ γ u) : hodgeTateMaps j ρ' γ' u :=
    let f₀ : T →ₗ[R] ℂ_[p] :=
      { toFun := f.val
        map_add' := f.val.map_add
        map_smul' := fun r x ↦ by simp [Algebra.smul_def, RingHom.algebraMap_toAlgebra] }
    let F₀ : T' →ₗ[R'] ℂ_[p] := hbc.lift f₀
    let F : T' →ₛₗ[γ'] ℂ_[p] :=
      { toFun := F₀
        map_add' := F₀.map_add
        map_smul' := fun r x ↦ by simp [Algebra.smul_def, RingHom.algebraMap_toAlgebra] }
    ⟨F, by
      have hspan : Submodule.span R' (Set.range h) = ⊤ := by
        rw [eq_top_iff]
        intro y _
        exact hbc.inductionOn y
          (fun x ↦ Submodule.subset_span ⟨x, rfl⟩)
          (fun r _ hz ↦ Submodule.smul_mem _ r hz)
          (fun _ _ h₁ h₂ ↦ Submodule.add_mem _ h₁ h₂)
      refine mem_hodgeTateMaps_of_span hspan hγ' ?_
      rintro _ ⟨x, rfl⟩
      filter_upwards [hh x, (mem_hodgeTateMaps.mp f.property) x] with g h_eq hw
      have hFx : F (h x) = f.val x := hbc.lift_eq f₀ x
      have hFrho : F (ρ' g (h x)) = f.val (ρ g x) := by
        rw [← h_eq]
        exact hbc.lift_eq f₀ (ρ g x)
      simpa only [hFx, hFrho] using hw⟩
  { __ := hodgeTateMaps.pull u hₛ hh
    invFun := liftHT
    left_inv := fun f ↦ Subtype.ext <| LinearMap.ext fun y ↦
      hbc.inductionOn y
        (fun x ↦ (hbc.lift_eq _ x).trans
          (congrArg (fun g : T →ₛₗ[γ] ℂ_[p] ↦ g x) (hodgeTateMaps.pull_apply u hₛ hh f)))
        (fun r z hz ↦ by rw [map_smulₛₗ, map_smulₛₗ, hz])
        (fun z₁ z₂ h₁ h₂ ↦ by rw [map_add, map_add, h₁, h₂])
    right_inv := fun f ↦ Subtype.ext <|
      (hodgeTateMaps.pull_apply u hₛ hh (liftHT f)).trans <|
        LinearMap.ext fun x ↦ hbc.lift_eq _ x }

@[simp]
theorem hodgeTateMaps.baseChangeEquiv_apply [RingHomCompTriple (algebraMap R R') γ' γ] (u : ℤ)
    (h : T →ₗ[R] T') (hbc : IsBaseChange R' h)
    (hγ' : ∀ r : R', ∀ᶠ g in comap j (𝓝 1), j g • γ' r = γ' r)
    (hh : ∀ x : T, ∀ᶠ g in comap j (𝓝 1), h (ρ g x) = ρ' g (h x))
    (f : hodgeTateMaps j ρ' γ' u) (x : T) :
    ((hodgeTateMaps.baseChangeEquiv u h hbc hγ' hh f : hodgeTateMaps j ρ γ u) :
      T →ₛₗ[γ] ℂ_[p]) x = f.val (h x) := by
  simp only [baseChangeEquiv, LinearEquiv.coe_mk, hodgeTateMaps.pull_apply,
    LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]

@[simp]
theorem hodgeTateMaps.baseChangeEquiv_symm_apply [RingHomCompTriple (algebraMap R R') γ' γ] (u : ℤ)
    (h : T →ₗ[R] T') (hbc : IsBaseChange R' h)
    (hγ' : ∀ r : R', ∀ᶠ g in comap j (𝓝 1), j g • γ' r = γ' r)
    (hh : ∀ x : T, ∀ᶠ g in comap j (𝓝 1), h (ρ g x) = ρ' g (h x))
    (f : hodgeTateMaps j ρ γ u) (x : T) :
    (((hodgeTateMaps.baseChangeEquiv u h hbc hγ' hh).symm f : hodgeTateMaps j ρ' γ' u) :
      T' →ₛₗ[γ'] ℂ_[p]) (h x) = f.val x := by
  have happly := hodgeTateMaps.baseChangeEquiv_apply u h hbc hγ' hh
    ((hodgeTateMaps.baseChangeEquiv u h hbc hγ' hh).symm f) x
  simpa only [LinearEquiv.apply_symm_apply] using happly.symm

/-- Extension of scalars preserves Hodge–Tate jumps: under the hypotheses of
`hodgeTateMaps.baseChangeEquiv`, `hodgeTateJump j ρ' γ' u = hodgeTateJump j ρ γ u`. -/
theorem hodgeTateJump_baseChange [RingHomCompTriple (algebraMap R R') γ' γ] (u : ℤ)
    (h : T →ₗ[R] T') (hbc : IsBaseChange R' h)
    (hγ' : ∀ r : R', ∀ᶠ g in comap j (𝓝 1), j g • γ' r = γ' r)
    (hh : ∀ x : T, ∀ᶠ g in comap j (𝓝 1), h (ρ g x) = ρ' g (h x)) :
    hodgeTateJump j ρ' γ' u = hodgeTateJump j ρ γ u := by
  rw [hodgeTateJump_def, hodgeTateJump_def]
  exact (hodgeTateMaps.baseChangeEquiv u h hbc hγ' hh).finrank_eq

/-- Extension of scalars preserves the Hodge–Tate jump multiset predicate `HasHodgeTateJumps`. -/
theorem hasHodgeTateJumps_baseChange [RingHomCompTriple (algebraMap R R') γ' γ]
    (h : T →ₗ[R] T') (hbc : IsBaseChange R' h)
    (hγ' : ∀ r : R', ∀ᶠ g in comap j (𝓝 1), j g • γ' r = γ' r)
    (hh : ∀ x : T, ∀ᶠ g in comap j (𝓝 1), h (ρ g x) = ρ' g (h x)) (J : Multiset ℤ) :
    HasHodgeTateJumps j ρ' γ' J ↔ HasHodgeTateJumps j ρ γ J := by
  simp only [hasHodgeTateJumps_iff, hodgeTateJump_baseChange _ h hbc hγ' hh]

end BaseChange

end PadicComplex
