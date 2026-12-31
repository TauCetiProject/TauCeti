/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Equiv.AutCongr
public import TauCeti.LinearAlgebra.End.ScalarExtension
import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension

/-!
# Conjugation and change of value algebra for automorphisms of a scalar extension

Let `M` be a module over a commutative semiring `R` and `φ : A →ₐ[R] B` a homomorphism of
commutative `R`-algebras, with the induced map `φ_M : A ⊗[R] M → B ⊗[R] M`. A `B`-linear
automorphism `g'` of `B ⊗[R] M` *extends* an `A`-linear automorphism `g` of `A ⊗[R] M` when
`g' ∘ φ_M = φ_M ∘ g`. The extension is unique, since `M` spans `B ⊗[R] M` over `B`. This file
shows that extension is compatible with conjugation by the scalar extension of an equivalence of
modules `M ≃ N`, and with the canonical equivalences `A ⊗[K] (K ⊗[R] M) ≃ A ⊗[R] M` for `K`-algebras
`A`. These facts identify functors of points given by automorphisms of scalar extensions.

## Main results

* `LinearEquiv.eq_of_forall_apply_rTensor`: uniqueness of the extension.
* `LinearEquiv.prod_eq_of_forall_apply_rTensor`: uniqueness of the extension of a pair of an
  automorphism and a unit.
* `LinearEquiv.autCongr_baseChange_apply_rTensor`: conjugation by an equivalence of modules.
* `LinearEquiv.autCongr_cancelBaseChange_symm_apply_rTensor`: scalar extension in two steps.
-/

public section

open TensorProduct

namespace LinearEquiv

variable {R A B M N : Type*} [CommSemiring R] [CommSemiring B] [Algebra R B] [AddCommMonoid M]
  [Module R M] [AddCommMonoid N] [Module R N]

/-- **Uniqueness of the extension**: two automorphisms of `B ⊗[R] M` that extend the same
automorphism of `A ⊗[R] M` along `φ : A →ₐ[R] B` are equal. The algebra `A` need not be
commutative. -/
theorem eq_of_forall_apply_rTensor [Semiring A] [Algebra R A] {φ : A →ₐ[R] B}
    {g : (A ⊗[R] M) ≃ₗ[A] (A ⊗[R] M)}
    {g₁ g₂ : (B ⊗[R] M) ≃ₗ[B] (B ⊗[R] M)}
    (h₁ : ∀ x, g₁ (φ.toLinearMap.rTensor M x) = φ.toLinearMap.rTensor M (g x))
    (h₂ : ∀ x, g₂ (φ.toLinearMap.rTensor M x) = φ.toLinearMap.rTensor M (g x)) : g₁ = g₂ :=
  toLinearMap_injective <|
    (Module.End.eq_mapValue φ g.toLinearMap g₁.toLinearMap (LinearMap.ext h₁)).trans
      (Module.End.eq_mapValue φ g.toLinearMap g₂.toLinearMap (LinearMap.ext h₂)).symm

/-- **Uniqueness of the extension of a pair**: two pairs of an automorphism of `B ⊗[R] M` and a unit
of `B` that extend the same pair over `A` along `φ : A →ₐ[R] B` are equal. The algebra `A` need not
be commutative. -/
theorem prod_eq_of_forall_apply_rTensor [Semiring A] [Algebra R A] {φ : A →ₐ[R] B}
    {p : ((A ⊗[R] M) ≃ₗ[A] (A ⊗[R] M)) × Aˣ} {p₁ p₂ : ((B ⊗[R] M) ≃ₗ[B] (B ⊗[R] M)) × Bˣ}
    (h₁ : (∀ x, p₁.1 (φ.toLinearMap.rTensor M x) = φ.toLinearMap.rTensor M (p.1 x)) ∧
      p₁.2 = Units.map (φ : A →* B) p.2)
    (h₂ : (∀ x, p₂.1 (φ.toLinearMap.rTensor M x) = φ.toLinearMap.rTensor M (p.1 x)) ∧
      p₂.2 = Units.map (φ : A →* B) p.2) : p₁ = p₂ :=
  Prod.ext (eq_of_forall_apply_rTensor h₁.1 h₂.1) (h₁.2.trans h₂.2.symm)

variable [CommSemiring A] [Algebra R A]

/-- **Extension commutes with conjugation by an equivalence of modules**: if `g'` extends `g` along
`φ : A →ₐ[R] B`, then the conjugate of `g'` by the extension of `e : M ≃ N` to `B` extends the
conjugate of `g` by the extension of `e` to `A`. -/
theorem autCongr_baseChange_apply_rTensor (e : M ≃ₗ[R] N) {φ : A →ₐ[R] B}
    {g : (A ⊗[R] M) ≃ₗ[A] (A ⊗[R] M)} {g' : (B ⊗[R] M) ≃ₗ[B] (B ⊗[R] M)}
    (h : ∀ x, g' (φ.toLinearMap.rTensor M x) = φ.toLinearMap.rTensor M (g x)) (y : A ⊗[R] N) :
    autCongr (e.baseChange R B M N) g' (φ.toLinearMap.rTensor N y) =
      φ.toLinearMap.rTensor N (autCongr (e.baseChange R A M N) g y) := by
  have he (z : A ⊗[R] M) : e.baseChange R B M N (φ.toLinearMap.rTensor M z) =
      φ.toLinearMap.rTensor N (e.baseChange R A M N z) := by
    simpa only [← LinearEquiv.coe_baseChange, LinearEquiv.coe_toLinearMap] using
      (LinearMap.rTensor_baseChange φ z e.toLinearMap).symm
  obtain ⟨x, rfl⟩ := (e.baseChange R A M N).surjective y
  rw [← he, autCongr_apply_apply, autCongr_apply_apply, symm_apply_apply, symm_apply_apply, h, he]

/-- **Extension commutes with scalar extension in two steps**: for a homomorphism `φ : A →ₐ[K] B` of
`K`-algebras, if `g'` on `B ⊗[R] M` extends `g` on `A ⊗[R] M`, then the automorphism of
`B ⊗[K] (K ⊗[R] M)` corresponding to `g'` extends that of `A ⊗[K] (K ⊗[R] M)` corresponding to
`g`. -/
theorem autCongr_cancelBaseChange_symm_apply_rTensor {K : Type*} [CommSemiring K] [Algebra R K]
    [Algebra K A] [IsScalarTower R K A] [Algebra K B] [IsScalarTower R K B] {φ : A →ₐ[K] B}
    {g : (A ⊗[R] M) ≃ₗ[A] (A ⊗[R] M)} {g' : (B ⊗[R] M) ≃ₗ[B] (B ⊗[R] M)}
    (h : ∀ x, g' ((φ.restrictScalars R).toLinearMap.rTensor M x) =
      (φ.restrictScalars R).toLinearMap.rTensor M (g x)) (y : A ⊗[K] (K ⊗[R] M)) :
    autCongr (AlgebraTensorModule.cancelBaseChange R K B B M).symm g'
        (φ.toLinearMap.rTensor (K ⊗[R] M) y) =
      φ.toLinearMap.rTensor (K ⊗[R] M)
        (autCongr (AlgebraTensorModule.cancelBaseChange R K A A M).symm g y) := by
  have he (z : A ⊗[R] M) : (AlgebraTensorModule.cancelBaseChange R K B B M).symm
      ((φ.restrictScalars R).toLinearMap.rTensor M z) =
        φ.toLinearMap.rTensor (K ⊗[R] M)
          ((AlgebraTensorModule.cancelBaseChange R K A A M).symm z) := by
    obtain ⟨y, rfl⟩ := (AlgebraTensorModule.cancelBaseChange R K A A M).surjective z
    rw [LinearEquiv.symm_apply_eq, LinearEquiv.symm_apply_apply]
    -- `cancelBaseChange_rTensor` is about the `K`-linear equivalences, which by definition have the
    -- same underlying functions as the `A`-linear and `B`-linear ones here.
    exact (AlgebraTensorModule.cancelBaseChange_rTensor φ.toLinearMap y).symm
  obtain ⟨x, rfl⟩ := (AlgebraTensorModule.cancelBaseChange R K A A M).symm.surjective y
  rw [← he, autCongr_apply_apply, autCongr_apply_apply, symm_apply_apply, symm_apply_apply, h, he]

end LinearEquiv
