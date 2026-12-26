/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.Logic.Equiv.Fin.Basic
import TauCeti.LinearAlgebra.Basis.OfSMulTower

/-!
# Residue bases for Laurent monomials

For any set of variables and positive integer `p`, the Laurent polynomial algebra is
free over the endomorphism multiplying exponents by `p`. The representatives are finitely
supported vectors with entries in `Fin p`, even for negative input exponents.
-/

public noncomputable section

namespace Finsupp

variable {σ : Type*} (p : ℕ) [NeZero p]

private lemma divModEquiv_zero : Int.divModEquiv p 0 = (0, 0) := by
  rw [← Equiv.eq_symm_apply]
  simp

/-- Split a finitely supported integer vector into residues and integer quotients. -/
def intModDivEquiv : (σ →₀ ℤ) ≃ (σ →₀ Fin p) × (σ →₀ ℤ) where
  toFun x :=
    (x.mapRange (fun z ↦ (Int.divModEquiv p z).2) (by rw [divModEquiv_zero]),
     x.mapRange (fun z ↦ (Int.divModEquiv p z).1) (by rw [divModEquiv_zero]))
  invFun y := p • y.2 + y.1.mapRange (fun i ↦ (i.val : ℤ)) (by simp)
  left_inv x := by
    ext i
    have h := (Int.divModEquiv p).symm_apply_apply (x i)
    rw [Int.divModEquiv_symm_apply, mul_comm] at h
    simpa only [add_apply, smul_apply, mapRange_apply, nsmul_eq_mul] using h
  right_inv y := by
    have h (i : σ) := (Int.divModEquiv p).apply_symm_apply (y.2 i, y.1 i)
    simp only [Int.divModEquiv_symm_apply, mul_comm _ (p : ℤ)] at h
    ext i <;> simp only [mapRange_apply, add_apply, smul_apply, nsmul_eq_mul, h]

@[simp]
lemma intModDivEquiv_symm_apply (y : (σ →₀ Fin p) × (σ →₀ ℤ)) :
    (intModDivEquiv p).symm y = p • y.2 + y.1.mapRange (fun i ↦ (i.val : ℤ)) (by simp) :=
  by rfl

end Finsupp

namespace AddMonoidAlgebra

open scoped AddMonoidAlgebra

variable (k : Type*) [Semiring k] {M N I : Type*} [AddMonoid M] [AddMonoid N]

/-- If each exponent has a unique decomposition as `f m + r i`, the monomials at
the representatives `r i` are a basis for restriction of scalars along `f`. -/
def basisOfDecomposition (f : M →+ N) (r : I → N)
    (h : Function.Bijective fun a : I × M ↦ f a.2 + r a.1) :
    letI := (mapDomainRingHom k f).toModule
    Module.Basis I k[M] k[N] := by
  letI := (mapDomainRingHom k f).toModule
  letI : IsScalarTower k k[M] k[N] := ⟨fun c x y ↦ by
    change mapDomain f (c • x) * y = c • (mapDomain f x * y)
    simp [smul_mul_assoc]⟩
  let e := Equiv.ofBijective _ h
  refine (basis M k).ofSMulTower' ((basis N k).reindex e.symm) (fun i ↦ single (r i) 1) ?_
  intro i m
  rw [Module.Basis.reindex_apply, basis_apply, basis_apply, RingHom.toModule_smul,
    mapDomainRingHom_apply, mapDomain_single, single_mul_single, one_mul]
  rfl

@[simp]
lemma basisOfDecomposition_apply (f : M →+ N) (r : I → N)
    (h : Function.Bijective fun a : I × M ↦ f a.2 + r a.1) (i : I) :
    basisOfDecomposition k f r h i = single (r i) (1 : k) := by
  simp [basisOfDecomposition]

variable (σ : Type*) (p : ℕ) [NeZero p]

/-- The Laurent monomials with exponents in `[0,p)` form a basis over multiplication
by `p` on the lattice, for any set of generators. -/
def laurentBasis :
    @Module.Basis (σ →₀ Fin p) k[σ →₀ ℤ] k[σ →₀ ℤ] _ _
      (mapDomainRingHom k (nsmulAddMonoidHom p)).toModule :=
  basisOfDecomposition k (nsmulAddMonoidHom p)
    (fun a : σ →₀ Fin p ↦ a.mapRange (fun i ↦ (i.val : ℤ)) (by simp))
    (Finsupp.intModDivEquiv p).symm.bijective

@[simp]
lemma laurentBasis_apply (a : σ →₀ Fin p) :
    laurentBasis k σ p a = single (a.mapRange (fun i ↦ (i.val : ℤ)) (by simp)) (1 : k) := by
  simp [laurentBasis, basisOfDecomposition]

end AddMonoidAlgebra
