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
# Hodge–Tate jumps under equivariant isomorphisms and algebraic coefficient descent

Building on `TauCeti.NumberTheory.Padics.Complex.HodgeTate.BaseChange`, we establish invariance
of Hodge–Tate weight spaces and jumps under eventually equivariant linear equivalences and under
base change to an algebraic `ℚ_p`-algebra `R'` (such as `PadicAlgCl p`), where every
`ℚ_p`-algebra map `γ' : R' →ₐ[ℚ_p] ℂ_p` automatically has eventually fixed values near `1`
(`PadicComplex.eventually_smul_algHom_apply`).

## Main results

* `PadicComplex.hodgeTateMaps.equivOfLinearEquiv`,
  `PadicComplex.hodgeTateJump_of_linearEquiv`,
  `PadicComplex.hasHodgeTateJumps_of_linearEquiv`: an eventually equivariant `R`-linear
  equivalence `e : T' ≃ₗ[R] T` induces a `PadicAlgCl p`-linear equivalence on `hodgeTateMaps`
  and preserves `hodgeTateJump` and `HasHodgeTateJumps`.
* `PadicComplex.hodgeTateMaps.baseChangeRepEquiv`,
  `PadicComplex.hodgeTateJump_baseChangeRep`,
  `PadicComplex.hasHodgeTateJumps_baseChangeRep`: for an algebraic `ℚ_p`-algebra `R'` over `R`,
  `γ' : R' →ₐ[ℚ_p] ℂ_p`, and `ρ : Representation R Γ T`, the Hodge–Tate maps and jumps of
  `ρ.baseChange R'` at `γ'` match those of `ρ` at `γ'.toRingHom.comp (algebraMap R R')`.
* `PadicComplex.hodgeTateMaps.descentEquiv`,
  `PadicComplex.hodgeTateJump_of_descent`,
  `PadicComplex.hasHodgeTateJumps_of_descent`: if an `R'`-representation `ρ'` descends along an
  eventually equivariant equivalence `e : T' ≃ₗ[R'] R' ⊗[R] T` to an `R`-representation `ρ`
  (in particular, `R' = PadicAlgCl p` descended to a finite extension `E ⊂ PadicAlgCl p`), then
  its Hodge–Tate weight spaces and jumps at `γ'` coincide with those of `ρ` at the restriction of
  `γ'` to `R`.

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

section Equiv

variable {p : ℕ} [Fact p.Prime] {Γ R T T' : Type*} [Monoid Γ] [CommSemiring R]
  [AddCommMonoid T] [Module R T] [AddCommMonoid T'] [Module R T']
  {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)}
  {ρ : Representation R Γ T} {ρ' : Representation R Γ T'} {γ : R →+* ℂ_[p]}

/-- Pullback along an eventually equivariant `R`-linear equivalence `e : T' ≃ₗ[R] T` is a
`PadicAlgCl p`-linear equivalence `hodgeTateMaps j ρ γ u ≃ₗ[PadicAlgCl p] hodgeTateMaps j ρ' γ u`.
-/
noncomputable def hodgeTateMaps.equivOfLinearEquiv (u : ℤ) (e : T' ≃ₗ[R] T)
    (he : ∀ x : T', ∀ᶠ g in comap j (𝓝 1), e (ρ' g x) = ρ g (e x)) :
    hodgeTateMaps j ρ γ u ≃ₗ[PadicAlgCl p] hodgeTateMaps j ρ' γ u :=
  have he_symm : ∀ y : T, ∀ᶠ g in comap j (𝓝 1), e.symm (ρ g y) = ρ' g (e.symm y) := fun y ↦ by
    filter_upwards [he (e.symm y)] with g hg
    simpa only [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply] using
      (congrArg e.symm hg).symm
  LinearEquiv.ofLinearMap
    (hodgeTateMaps.pull u e.toLinearMap he)
    (hodgeTateMaps.pull u e.symm.toLinearMap he_symm)
    (by
      ext f x
      simp only [LinearMap.comp_apply, LinearMap.id_apply, hodgeTateMaps.pull_apply,
        LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply])
    (by
      ext f x
      simp only [LinearMap.comp_apply, LinearMap.id_apply, hodgeTateMaps.pull_apply,
        LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply])

@[simp]
theorem hodgeTateMaps.equivOfLinearEquiv_apply (u : ℤ) (e : T' ≃ₗ[R] T)
    (he : ∀ x : T', ∀ᶠ g in comap j (𝓝 1), e (ρ' g x) = ρ g (e x))
    (f : hodgeTateMaps j ρ γ u) (x : T') :
    ((hodgeTateMaps.equivOfLinearEquiv u e he f : hodgeTateMaps j ρ' γ u) : T' →ₛₗ[γ] ℂ_[p]) x =
      f.val (e x) := by
  have h : hodgeTateMaps.equivOfLinearEquiv u e he f = hodgeTateMaps.pull u e.toLinearMap he f :=
    rfl
  rw [h]
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] using
    LinearMap.congr_fun (hodgeTateMaps.pull_apply u e.toLinearMap he f) x

@[simp]
theorem hodgeTateMaps.equivOfLinearEquiv_symm_apply (u : ℤ) (e : T' ≃ₗ[R] T)
    (he : ∀ x : T', ∀ᶠ g in comap j (𝓝 1), e (ρ' g x) = ρ g (e x))
    (f : hodgeTateMaps j ρ' γ u) (y : T) :
    (((hodgeTateMaps.equivOfLinearEquiv u e he).symm f : hodgeTateMaps j ρ γ u) :
      T →ₛₗ[γ] ℂ_[p]) y = f.val (e.symm y) := by
  have he_symm : ∀ z : T, ∀ᶠ g in comap j (𝓝 1), e.symm (ρ g z) = ρ' g (e.symm z) := fun z ↦ by
    filter_upwards [he (e.symm z)] with g hg
    simpa only [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply] using
      (congrArg e.symm hg).symm
  have h : (hodgeTateMaps.equivOfLinearEquiv u e he).symm f =
      hodgeTateMaps.pull u e.symm.toLinearMap he_symm f :=
    rfl
  rw [h]
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] using
    LinearMap.congr_fun (hodgeTateMaps.pull_apply u e.symm.toLinearMap he_symm f) y

/-- An eventually equivariant `R`-linear equivalence preserves Hodge–Tate jumps. -/
theorem hodgeTateJump_of_linearEquiv (u : ℤ) (e : T' ≃ₗ[R] T)
    (he : ∀ x : T', ∀ᶠ g in comap j (𝓝 1), e (ρ' g x) = ρ g (e x)) :
    hodgeTateJump j ρ' γ u = hodgeTateJump j ρ γ u := by
  rw [hodgeTateJump_def, hodgeTateJump_def]
  exact (hodgeTateMaps.equivOfLinearEquiv u e he).symm.finrank_eq

/-- An eventually equivariant `R`-linear equivalence preserves `HasHodgeTateJumps`. -/
theorem hasHodgeTateJumps_of_linearEquiv (e : T' ≃ₗ[R] T)
    (he : ∀ x : T', ∀ᶠ g in comap j (𝓝 1), e (ρ' g x) = ρ g (e x)) (J : Multiset ℤ) :
    HasHodgeTateJumps j ρ' γ J ↔ HasHodgeTateJumps j ρ γ J := by
  simp only [hasHodgeTateJumps_iff, hodgeTateJump_of_linearEquiv _ e he]

end Equiv

section AlgebraicBaseChange

variable {p : ℕ} [Fact p.Prime] {Γ R R' T T' : Type*} [Monoid Γ]
  [CommSemiring R] [CommRing R'] [Algebra R R']
  [Algebra ℚ_[p] R'] [Algebra.IsAlgebraic ℚ_[p] R']
  [AddCommMonoid T] [Module R T]
  [AddCommMonoid T'] [Module R' T']
  {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)}
  {ρ : Representation R Γ T} {ρ' : Representation R' Γ T'}

/-- Extension of scalars of a representation `ρ` to an algebraic `ℚ_p`-algebra `R'` induces a
`PadicAlgCl p`-linear equivalence on Hodge–Tate weight spaces for every
`γ' : R' →ₐ[ℚ_p] ℂ_p`, with no extra fixed-scalar hypothesis on `γ'`. -/
noncomputable def hodgeTateMaps.baseChangeRepEquiv (u : ℤ) (γ' : R' →ₐ[ℚ_[p]] ℂ_[p]) :
    hodgeTateMaps j (ρ.baseChange R') (γ' : R' →+* ℂ_[p]) u ≃ₗ[PadicAlgCl p]
      hodgeTateMaps j ρ ((γ' : R' →+* ℂ_[p]).comp (algebraMap R R')) u :=
  have : RingHomCompTriple (algebraMap R R') (γ' : R' →+* ℂ_[p])
      ((γ' : R' →+* ℂ_[p]).comp (algebraMap R R')) := ⟨rfl⟩
  hodgeTateMaps.baseChangeEquiv u (TensorProduct.mk R R' T 1) (TensorProduct.isBaseChange R T R')
    (fun r ↦ (eventually_smul_algHom_apply γ' r).comap j)
    (fun x ↦ Eventually.of_forall fun g ↦ by
      simp only [Representation.baseChange_apply, TensorProduct.mk_apply,
        LinearMap.baseChange_tmul])

@[simp]
theorem hodgeTateMaps.baseChangeRepEquiv_apply (u : ℤ) (γ' : R' →ₐ[ℚ_[p]] ℂ_[p])
    (f : hodgeTateMaps j (ρ.baseChange R') (γ' : R' →+* ℂ_[p]) u) (x : T) :
    ((hodgeTateMaps.baseChangeRepEquiv u γ' f :
        hodgeTateMaps j ρ ((γ' : R' →+* ℂ_[p]).comp (algebraMap R R')) u) :
      T →ₛₗ[(γ' : R' →+* ℂ_[p]).comp (algebraMap R R')] ℂ_[p]) x = f.val (1 ⊗ₜ[R] x) := by
  have : RingHomCompTriple (algebraMap R R') (γ' : R' →+* ℂ_[p])
      ((γ' : R' →+* ℂ_[p]).comp (algebraMap R R')) := ⟨rfl⟩
  simpa only [hodgeTateMaps.baseChangeRepEquiv, TensorProduct.mk_apply] using
    hodgeTateMaps.baseChangeEquiv_apply (j := j) (ρ := ρ) (ρ' := ρ.baseChange R')
      (γ' := (γ' : R' →+* ℂ_[p])) (γ := (γ' : R' →+* ℂ_[p]).comp (algebraMap R R')) u
      (TensorProduct.mk R R' T 1) (TensorProduct.isBaseChange R T R')
      (fun r ↦ (eventually_smul_algHom_apply γ' r).comap j)
      (fun x ↦ Eventually.of_forall fun g ↦ by
        simp only [Representation.baseChange_apply, TensorProduct.mk_apply,
          LinearMap.baseChange_tmul])
      f x

@[simp]
theorem hodgeTateMaps.baseChangeRepEquiv_symm_apply (u : ℤ) (γ' : R' →ₐ[ℚ_[p]] ℂ_[p])
    (f : hodgeTateMaps j ρ ((γ' : R' →+* ℂ_[p]).comp (algebraMap R R')) u) (x : T) :
    (((hodgeTateMaps.baseChangeRepEquiv u γ').symm f :
        hodgeTateMaps j (ρ.baseChange R') (γ' : R' →+* ℂ_[p]) u) :
      R' ⊗[R] T →ₛₗ[(γ' : R' →+* ℂ_[p])] ℂ_[p]) (1 ⊗ₜ[R] x) = f.val x := by
  have : RingHomCompTriple (algebraMap R R') (γ' : R' →+* ℂ_[p])
      ((γ' : R' →+* ℂ_[p]).comp (algebraMap R R')) := ⟨rfl⟩
  simpa only [hodgeTateMaps.baseChangeRepEquiv, TensorProduct.mk_apply] using
    hodgeTateMaps.baseChangeEquiv_symm_apply (j := j) (ρ := ρ) (ρ' := ρ.baseChange R')
      (γ' := (γ' : R' →+* ℂ_[p])) (γ := (γ' : R' →+* ℂ_[p]).comp (algebraMap R R')) u
      (TensorProduct.mk R R' T 1) (TensorProduct.isBaseChange R T R')
      (fun r ↦ (eventually_smul_algHom_apply γ' r).comap j)
      (fun x ↦ Eventually.of_forall fun g ↦ by
        simp only [Representation.baseChange_apply, TensorProduct.mk_apply,
          LinearMap.baseChange_tmul])
      f x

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

/-- If an `R'`-representation `ρ'` (over an algebraic `ℚ_p`-algebra `R'`, such as `PadicAlgCl p`)
descends to an `R`-representation `ρ` via an eventually equivariant `R'`-linear equivalence
`e : T' ≃ₗ[R'] R' ⊗[R] T`, then its Hodge–Tate maps at `γ' : R' →ₐ[ℚ_p] ℂ_p` are
`PadicAlgCl p`-linearly equivalent to those of `ρ` at `(γ' : R' →+* ℂ_p).comp (algebraMap R R')`. -/
noncomputable def hodgeTateMaps.descentEquiv (u : ℤ) (γ' : R' →ₐ[ℚ_[p]] ℂ_[p])
    (e : T' ≃ₗ[R'] R' ⊗[R] T)
    (he : ∀ x : T', ∀ᶠ g in comap j (𝓝 1), e (ρ' g x) = ρ.baseChange R' g (e x)) :
    hodgeTateMaps j ρ' (γ' : R' →+* ℂ_[p]) u ≃ₗ[PadicAlgCl p]
      hodgeTateMaps j ρ ((γ' : R' →+* ℂ_[p]).comp (algebraMap R R')) u :=
  (hodgeTateMaps.equivOfLinearEquiv u e he).symm.trans (hodgeTateMaps.baseChangeRepEquiv u γ')

@[simp]
theorem hodgeTateMaps.descentEquiv_apply (u : ℤ) (γ' : R' →ₐ[ℚ_[p]] ℂ_[p])
    (e : T' ≃ₗ[R'] R' ⊗[R] T)
    (he : ∀ x : T', ∀ᶠ g in comap j (𝓝 1), e (ρ' g x) = ρ.baseChange R' g (e x))
    (f : hodgeTateMaps j ρ' (γ' : R' →+* ℂ_[p]) u) (x : T) :
    ((hodgeTateMaps.descentEquiv u γ' e he f :
        hodgeTateMaps j ρ ((γ' : R' →+* ℂ_[p]).comp (algebraMap R R')) u) :
      T →ₛₗ[(γ' : R' →+* ℂ_[p]).comp (algebraMap R R')] ℂ_[p]) x = f.val (e.symm (1 ⊗ₜ[R] x)) := by
  simp only [hodgeTateMaps.descentEquiv, LinearEquiv.trans_apply,
    hodgeTateMaps.baseChangeRepEquiv_apply, hodgeTateMaps.equivOfLinearEquiv_symm_apply]

@[simp]
theorem hodgeTateMaps.descentEquiv_symm_apply (u : ℤ) (γ' : R' →ₐ[ℚ_[p]] ℂ_[p])
    (e : T' ≃ₗ[R'] R' ⊗[R] T)
    (he : ∀ x : T', ∀ᶠ g in comap j (𝓝 1), e (ρ' g x) = ρ.baseChange R' g (e x))
    (f : hodgeTateMaps j ρ ((γ' : R' →+* ℂ_[p]).comp (algebraMap R R')) u) (x : T) :
    (((hodgeTateMaps.descentEquiv u γ' e he).symm f : hodgeTateMaps j ρ' (γ' : R' →+* ℂ_[p]) u) :
      T' →ₛₗ[(γ' : R' →+* ℂ_[p])] ℂ_[p]) (e.symm (1 ⊗ₜ[R] x)) = f.val x := by
  simp only [hodgeTateMaps.descentEquiv, LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm,
    hodgeTateMaps.equivOfLinearEquiv_apply, LinearEquiv.apply_symm_apply,
    hodgeTateMaps.baseChangeRepEquiv_symm_apply]

/-- If an `R'`-representation `ρ'` (over an algebraic `ℚ_p`-algebra `R'`, such as `PadicAlgCl p`)
descends to an `R`-representation `ρ` via an eventually equivariant equivalence
`e : T' ≃ₗ[R'] R' ⊗[R] T`, then its Hodge–Tate jumps at `γ' : R' →ₐ[ℚ_p] ℂ_p` coincide with
those of `ρ` at `(γ' : R' →+* ℂ_p).comp (algebraMap R R')`. -/
theorem hodgeTateJump_of_descent (u : ℤ) (γ' : R' →ₐ[ℚ_[p]] ℂ_[p]) (e : T' ≃ₗ[R'] R' ⊗[R] T)
    (he : ∀ x : T', ∀ᶠ g in comap j (𝓝 1), e (ρ' g x) = ρ.baseChange R' g (e x)) :
    hodgeTateJump j ρ' (γ' : R' →+* ℂ_[p]) u =
      hodgeTateJump j ρ ((γ' : R' →+* ℂ_[p]).comp (algebraMap R R')) u := by
  rw [hodgeTateJump_def, hodgeTateJump_def]
  exact (hodgeTateMaps.descentEquiv u γ' e he).finrank_eq

/-- If an `R'`-representation `ρ'` (over an algebraic `ℚ_p`-algebra `R'`, such as `PadicAlgCl p`)
descends to an `R`-representation `ρ` via an eventually equivariant equivalence
`e : T' ≃ₗ[R'] R' ⊗[R] T`, then `HasHodgeTateJumps` at `γ' : R' →ₐ[ℚ_p] ℂ_p` coincides with
`HasHodgeTateJumps` for `ρ` at `(γ' : R' →+* ℂ_p).comp (algebraMap R R')`. -/
theorem hasHodgeTateJumps_of_descent (γ' : R' →ₐ[ℚ_[p]] ℂ_[p]) (e : T' ≃ₗ[R'] R' ⊗[R] T)
    (he : ∀ x : T', ∀ᶠ g in comap j (𝓝 1), e (ρ' g x) = ρ.baseChange R' g (e x)) (J : Multiset ℤ) :
    HasHodgeTateJumps j ρ' (γ' : R' →+* ℂ_[p]) J ↔
      HasHodgeTateJumps j ρ ((γ' : R' →+* ℂ_[p]).comp (algebraMap R R')) J := by
  simp only [hasHodgeTateJumps_iff, hodgeTateJump_of_descent _ γ' e he]

end AlgebraicBaseChange

end PadicComplex
