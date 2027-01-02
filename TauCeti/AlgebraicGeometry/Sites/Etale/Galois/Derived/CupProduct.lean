/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.Derived.CupProduct
public import TauCeti.AlgebraicGeometry.Sites.Etale.Galois.Derived

/-!
# The Galois action on derived étale cohomology preserves cup products

Let `X` be a scheme over a commutative ring `R`, `Ω` an `R`-algebra, `pr : X_Ω ⟶ X` the projection
of the scalar extension and `Λ` a commutative ring. For complexes `M` and `N` in `D(X_ét, Λ)`, the
action of the `R`-algebra automorphisms of `Ω` on the hypercohomology groups `Hⁿ(X_Ω, pr⁻¹ –)`
satisfies `σ (x ∪ y) = σ x ∪ σ y` for the cup product with values in `H^*(X_Ω, pr⁻¹ (M ⊗ᴸ N))`.
For a field `k` and `Ω = k^sep`, the same holds for the action of the absolute Galois group of `k`.

## Main declarations

* `TauCeti.smallEtaleDerivedGaloisAction_smallEtaleDerivedCoverCup`: compatibility with cup
  products.
* `TauCeti.smallEtaleDerivedAbsoluteGaloisAction_smallEtaleDerivedCoverCup`: the case of the
  absolute Galois group.
-/

public section

universe w₁ w₂ u

open CategoryTheory Limits DerivedCategory AlgebraicGeometry

namespace TauCeti

section General

variable (R Ω : Type u) [CommRing R] [CommRing Ω] [Algebra R Ω]
  {X : Scheme.{u}} (toBase : X ⟶ Spec (.of R)) (Λ : Type u) [CommRing Λ]
  [HasDerivedCategory.{w₁} (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₂}
    (Sheaf (genericFiber R Ω toBase).left.smallEtaleTopology (ModuleCat.{u} Λ))]
  {M N : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))} {i j n : ℤ}

/-- **The Galois action preserves cup products**: `σ (x ∪ y) = σ x ∪ σ y` for an `R`-algebra
automorphism `σ` of `Ω`. -/
theorem smallEtaleDerivedGaloisAction_smallEtaleDerivedCoverCup (σ : Ω ≃ₐ[R] Ω) (h : i + j = n)
    (x : ShiftedHom ((singleFunctor _ 0).obj
      ((constantSheaf (genericFiber R Ω toBase).left.smallEtaleTopology (ModuleCat.{u} Λ)).obj
        (ModuleCat.of Λ Λ)))
      (((genericFiberι R Ω toBase).smallEtaleDerivedPullback Λ).obj M) i)
    (y : ShiftedHom ((singleFunctor _ 0).obj
      ((constantSheaf (genericFiber R Ω toBase).left.smallEtaleTopology (ModuleCat.{u} Λ)).obj
        (ModuleCat.of Λ Λ)))
      (((genericFiberι R Ω toBase).smallEtaleDerivedPullback Λ).obj N) j) :
    smallEtaleDerivedGaloisAction R Ω toBase Λ _ n σ
        ((genericFiberι R Ω toBase).smallEtaleDerivedCoverCup Λ M N h x y) =
      (genericFiberι R Ω toBase).smallEtaleDerivedCoverCup Λ M N h
        (smallEtaleDerivedGaloisAction R Ω toBase Λ M i σ x)
        (smallEtaleDerivedGaloisAction R Ω toBase Λ N j σ y) := by
  simp only [smallEtaleDerivedGaloisAction_apply,
    Scheme.Hom.smallEtaleDerivedCoverAction_smallEtaleDerivedCoverCup]

end General

section AbsoluteGaloisGroup

variable (k : Type u) [Field k] {X : Scheme.{u}} (toBase : X ⟶ Spec (.of k)) (Λ : Type u)
  [CommRing Λ] [HasDerivedCategory.{w₁} (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₂}
    (Sheaf (genericFiber k (SeparableClosure k) toBase).left.smallEtaleTopology (ModuleCat.{u} Λ))]
  {M N : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))} {i j n : ℤ}

/-- **The action of the absolute Galois group preserves cup products**: `σ (x ∪ y) = σ x ∪ σ y` on
`H^*(X_{k^sep}, pr⁻¹ –)`. -/
theorem smallEtaleDerivedAbsoluteGaloisAction_smallEtaleDerivedCoverCup
    (σ : Field.absoluteGaloisGroup k) (h : i + j = n)
    (x : ShiftedHom ((singleFunctor _ 0).obj
      ((constantSheaf (genericFiber k (SeparableClosure k) toBase).left.smallEtaleTopology
        (ModuleCat.{u} Λ)).obj (ModuleCat.of Λ Λ)))
      (((genericFiberι k (SeparableClosure k) toBase).smallEtaleDerivedPullback Λ).obj M) i)
    (y : ShiftedHom ((singleFunctor _ 0).obj
      ((constantSheaf (genericFiber k (SeparableClosure k) toBase).left.smallEtaleTopology
        (ModuleCat.{u} Λ)).obj (ModuleCat.of Λ Λ)))
      (((genericFiberι k (SeparableClosure k) toBase).smallEtaleDerivedPullback Λ).obj N) j) :
    smallEtaleDerivedAbsoluteGaloisAction k toBase Λ _ n σ
        ((genericFiberι k (SeparableClosure k) toBase).smallEtaleDerivedCoverCup Λ M N h x y) =
      (genericFiberι k (SeparableClosure k) toBase).smallEtaleDerivedCoverCup Λ M N h
        (smallEtaleDerivedAbsoluteGaloisAction k toBase Λ M i σ x)
        (smallEtaleDerivedAbsoluteGaloisAction k toBase Λ N j σ y) := by
  simp only [smallEtaleDerivedAbsoluteGaloisAction_apply,
    smallEtaleDerivedGaloisAction_smallEtaleDerivedCoverCup]

end AbsoluteGaloisGroup

end TauCeti
