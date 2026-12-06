/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Complex.HodgeTate.BaseChange
public import TauCeti.RepresentationTheory.BaseChange

import TauCeti.NumberTheory.Padics.Complex.FixedPoints

/-!
# Hodge–Tate jumps under algebraic scalar extension

Building on `TauCeti.NumberTheory.Padics.Complex.HodgeTate.BaseChange`, we establish invariance
of Hodge–Tate weight spaces and jumps under base change to an algebraic `ℚ_p`-algebra `R'` (such
as `PadicAlgCl p`), where every `ℚ_p`-algebra map `γ' : R' →ₐ[ℚ_p] ℂ_p` automatically has
eventually fixed values near `1` (`PadicComplex.eventually_smul_algHom_apply`).

## Main results

* `PadicComplex.hodgeTateMaps.baseChangeEquivOfIsAlgebraic` (`_apply`, `_symm_apply`),
  `PadicComplex.hodgeTateJump_baseChange_of_isAlgebraic`,
  `PadicComplex.hasHodgeTateJumps_baseChange_of_isAlgebraic`: for an algebraic `ℚ_p`-algebra `R'`
  over `R`, a `ℚ_p`-algebra map `γ' : R' →ₐ[ℚ_p] ℂ_p`, a compatible scalar map `γ : R →+* ℂ_p`,
  and an eventually equivariant base change `h : T →ₗ[R] T'` (`IsBaseChange R' h`), pullback along
  `h` induces a `PadicAlgCl p`-linear equivalence on `hodgeTateMaps` and preserves `hodgeTateJump`
  and `HasHodgeTateJumps` with no extra fixed-scalar hypothesis on `γ'`.
* `PadicComplex.hodgeTateMaps.baseChangeRepEquiv` (`_apply`, `_symm_apply`),
  `PadicComplex.hodgeTateJump_baseChangeRep`,
  `PadicComplex.hasHodgeTateJumps_baseChangeRep`: specialization to the canonical tensor-product
  extension `ρ.baseChange R'` on `R' ⊗[R] T`.

## Provenance

Original formalization with no external formal source; written directly in Tau Ceti's
`PadicComplex.hodgeTateMaps` and `Representation.baseChange` framework.

## References

* J.-M. Fontaine, *Représentations p-adiques semi-stables*, Astérisque **223** (1994).
* O. Brinon and B. Conrad, *CMI summer school notes on `p`-adic Hodge theory* (2009), §2.
-/

public section

open Topology Filter Module
open scoped TensorProduct

namespace PadicComplex

section AlgebraicBaseChange

variable {p : ℕ} [Fact p.Prime] {Γ R R' T T' : Type*} [Monoid Γ]
  [CommSemiring R] [CommRing R'] [Algebra R R']
  [Algebra ℚ_[p] R'] [Algebra.IsAlgebraic ℚ_[p] R']
  [AddCommMonoid T] [Module R T]
  [AddCommMonoid T'] [Module R T'] [Module R' T'] [IsScalarTower R R' T']
  {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)}
  {ρ : Representation R Γ T} {ρ' : Representation R' Γ T'} {γ : R →+* ℂ_[p]}

/-- Extension of scalars for Hodge–Tate weight spaces to an algebraic `ℚ_p`-algebra `R'` (such as
`PadicAlgCl p`): for any `γ' : R' →ₐ[ℚ_p] ℂ_p`, compatible `γ : R →+* ℂ_p`, and eventually
equivariant base change `h : T →ₗ[R] T'` (`IsBaseChange R' h`), pullback along `h` is a
`PadicAlgCl p`-linear equivalence on `hodgeTateMaps`, with no fixed-scalar hypothesis on `γ'`. -/
noncomputable def hodgeTateMaps.baseChangeEquivOfIsAlgebraic (u : ℤ) (γ' : R' →ₐ[ℚ_[p]] ℂ_[p])
    [RingHomCompTriple (algebraMap R R') (γ' : R' →+* ℂ_[p]) γ]
    (h : T →ₗ[R] T') (hbc : IsBaseChange R' h)
    (hh : ∀ x : T, ∀ᶠ g in comap j (𝓝 1), h (ρ g x) = ρ' g (h x)) :
    hodgeTateMaps j ρ' (γ' : R' →+* ℂ_[p]) u ≃ₗ[PadicAlgCl p] hodgeTateMaps j ρ γ u :=
  hodgeTateMaps.baseChangeEquiv u h hbc (fun r ↦ (eventually_smul_algHom_apply γ' r).comap j) hh

@[simp]
theorem hodgeTateMaps.baseChangeEquivOfIsAlgebraic_apply (u : ℤ) (γ' : R' →ₐ[ℚ_[p]] ℂ_[p])
    [RingHomCompTriple (algebraMap R R') (γ' : R' →+* ℂ_[p]) γ]
    (h : T →ₗ[R] T') (hbc : IsBaseChange R' h)
    (hh : ∀ x : T, ∀ᶠ g in comap j (𝓝 1), h (ρ g x) = ρ' g (h x))
    (f : hodgeTateMaps j ρ' (γ' : R' →+* ℂ_[p]) u) (x : T) :
    ((hodgeTateMaps.baseChangeEquivOfIsAlgebraic u γ' h hbc hh f : hodgeTateMaps j ρ γ u) :
      T →ₛₗ[γ] ℂ_[p]) x = f.val (h x) :=
  hodgeTateMaps.baseChangeEquiv_apply (γ' := (γ' : R' →+* ℂ_[p])) u h hbc
    (fun r ↦ (eventually_smul_algHom_apply γ' r).comap j) hh f x

@[simp]
theorem hodgeTateMaps.baseChangeEquivOfIsAlgebraic_symm_apply (u : ℤ) (γ' : R' →ₐ[ℚ_[p]] ℂ_[p])
    [RingHomCompTriple (algebraMap R R') (γ' : R' →+* ℂ_[p]) γ]
    (h : T →ₗ[R] T') (hbc : IsBaseChange R' h)
    (hh : ∀ x : T, ∀ᶠ g in comap j (𝓝 1), h (ρ g x) = ρ' g (h x))
    (f : hodgeTateMaps j ρ γ u) (x : T) :
    (((hodgeTateMaps.baseChangeEquivOfIsAlgebraic u γ' h hbc hh).symm f :
        hodgeTateMaps j ρ' (γ' : R' →+* ℂ_[p]) u) :
      T' →ₛₗ[(γ' : R' →+* ℂ_[p])] ℂ_[p]) (h x) = f.val x :=
  hodgeTateMaps.baseChangeEquiv_symm_apply (γ' := (γ' : R' →+* ℂ_[p])) u h hbc
    (fun r ↦ (eventually_smul_algHom_apply γ' r).comap j) hh f x

/-- Extension of scalars to an algebraic `ℚ_p`-algebra `R'` preserves Hodge–Tate jumps at every
`γ' : R' →ₐ[ℚ_p] ℂ_p`. -/
theorem hodgeTateJump_baseChange_of_isAlgebraic (u : ℤ) (γ' : R' →ₐ[ℚ_[p]] ℂ_[p])
    [RingHomCompTriple (algebraMap R R') (γ' : R' →+* ℂ_[p]) γ]
    (h : T →ₗ[R] T') (hbc : IsBaseChange R' h)
    (hh : ∀ x : T, ∀ᶠ g in comap j (𝓝 1), h (ρ g x) = ρ' g (h x)) :
    hodgeTateJump j ρ' (γ' : R' →+* ℂ_[p]) u = hodgeTateJump j ρ γ u := by
  rw [hodgeTateJump_def, hodgeTateJump_def]
  exact (hodgeTateMaps.baseChangeEquivOfIsAlgebraic u γ' h hbc hh).finrank_eq

/-- Extension of scalars to an algebraic `ℚ_p`-algebra `R'` preserves `HasHodgeTateJumps` at every
`γ' : R' →ₐ[ℚ_p] ℂ_p`. -/
theorem hasHodgeTateJumps_baseChange_of_isAlgebraic (γ' : R' →ₐ[ℚ_[p]] ℂ_[p])
    [RingHomCompTriple (algebraMap R R') (γ' : R' →+* ℂ_[p]) γ]
    (h : T →ₗ[R] T') (hbc : IsBaseChange R' h)
    (hh : ∀ x : T, ∀ᶠ g in comap j (𝓝 1), h (ρ g x) = ρ' g (h x)) (J : Multiset ℤ) :
    HasHodgeTateJumps j ρ' (γ' : R' →+* ℂ_[p]) J ↔ HasHodgeTateJumps j ρ γ J := by
  simp only [hasHodgeTateJumps_iff, hodgeTateJump_baseChange_of_isAlgebraic _ γ' h hbc hh]

end AlgebraicBaseChange

section BaseChangeRep

variable {p : ℕ} [Fact p.Prime] {Γ R R' T : Type*} [Monoid Γ]
  [CommSemiring R] [CommRing R'] [Algebra R R']
  [Algebra ℚ_[p] R'] [Algebra.IsAlgebraic ℚ_[p] R']
  [AddCommMonoid T] [Module R T]
  {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)} {ρ : Representation R Γ T}

local instance (γ' : R' →ₐ[ℚ_[p]] ℂ_[p]) :
    RingHomCompTriple (algebraMap R R') (γ' : R' →+* ℂ_[p])
      ((γ' : R' →+* ℂ_[p]).comp (algebraMap R R')) :=
  ⟨rfl⟩

/-- Extension of scalars of a representation `ρ` to an algebraic `ℚ_p`-algebra `R'` induces a
`PadicAlgCl p`-linear equivalence on Hodge–Tate weight spaces for every
`γ' : R' →ₐ[ℚ_p] ℂ_p`. -/
noncomputable def hodgeTateMaps.baseChangeRepEquiv (u : ℤ) (γ' : R' →ₐ[ℚ_[p]] ℂ_[p]) :
    hodgeTateMaps j (ρ.baseChange R') (γ' : R' →+* ℂ_[p]) u ≃ₗ[PadicAlgCl p]
      hodgeTateMaps j ρ ((γ' : R' →+* ℂ_[p]).comp (algebraMap R R')) u :=
  hodgeTateMaps.baseChangeEquivOfIsAlgebraic u γ' (TensorProduct.mk R R' T 1)
    (TensorProduct.isBaseChange R T R')
    (fun x ↦ Eventually.of_forall fun g ↦ by
      simp only [Representation.baseChange_apply, TensorProduct.mk_apply,
        LinearMap.baseChange_tmul])

@[simp]
theorem hodgeTateMaps.baseChangeRepEquiv_apply (u : ℤ) (γ' : R' →ₐ[ℚ_[p]] ℂ_[p])
    (f : hodgeTateMaps j (ρ.baseChange R') (γ' : R' →+* ℂ_[p]) u) (x : T) :
    ((hodgeTateMaps.baseChangeRepEquiv u γ' f :
        hodgeTateMaps j ρ ((γ' : R' →+* ℂ_[p]).comp (algebraMap R R')) u) :
      T →ₛₗ[(γ' : R' →+* ℂ_[p]).comp (algebraMap R R')] ℂ_[p]) x = f.val (1 ⊗ₜ[R] x) :=
  hodgeTateMaps.baseChangeEquivOfIsAlgebraic_apply u γ' (TensorProduct.mk R R' T 1)
    (TensorProduct.isBaseChange R T R') _ f x

@[simp]
theorem hodgeTateMaps.baseChangeRepEquiv_symm_apply (u : ℤ) (γ' : R' →ₐ[ℚ_[p]] ℂ_[p])
    (f : hodgeTateMaps j ρ ((γ' : R' →+* ℂ_[p]).comp (algebraMap R R')) u) (x : T) :
    (((hodgeTateMaps.baseChangeRepEquiv u γ').symm f :
        hodgeTateMaps j (ρ.baseChange R') (γ' : R' →+* ℂ_[p]) u) :
      R' ⊗[R] T →ₛₗ[(γ' : R' →+* ℂ_[p])] ℂ_[p]) (1 ⊗ₜ[R] x) = f.val x :=
  hodgeTateMaps.baseChangeEquivOfIsAlgebraic_symm_apply u γ' (TensorProduct.mk R R' T 1)
    (TensorProduct.isBaseChange R T R') _ f x

/-- Extension of scalars of a representation `ρ` to an algebraic `ℚ_p`-algebra `R'` preserves
Hodge–Tate jumps at every `γ' : R' →ₐ[ℚ_p] ℂ_p`. -/
theorem hodgeTateJump_baseChangeRep (u : ℤ) (γ' : R' →ₐ[ℚ_[p]] ℂ_[p]) :
    hodgeTateJump j (ρ.baseChange R') (γ' : R' →+* ℂ_[p]) u =
      hodgeTateJump j ρ ((γ' : R' →+* ℂ_[p]).comp (algebraMap R R')) u := by
  rw [hodgeTateJump_def, hodgeTateJump_def]
  exact (hodgeTateMaps.baseChangeRepEquiv u γ').finrank_eq

/-- Extension of scalars of a representation `ρ` to an algebraic `ℚ_p`-algebra `R'` preserves
`HasHodgeTateJumps` at every `γ' : R' →ₐ[ℚ_p] ℂ_p`. -/
theorem hasHodgeTateJumps_baseChangeRep (γ' : R' →ₐ[ℚ_[p]] ℂ_[p]) (J : Multiset ℤ) :
    HasHodgeTateJumps j (ρ.baseChange R') (γ' : R' →+* ℂ_[p]) J ↔
      HasHodgeTateJumps j ρ ((γ' : R' →+* ℂ_[p]).comp (algebraMap R R')) J := by
  simp only [hasHodgeTateJumps_iff, hodgeTateJump_baseChangeRep _ γ']

end BaseChangeRep

end PadicComplex
