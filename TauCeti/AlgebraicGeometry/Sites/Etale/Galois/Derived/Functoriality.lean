/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.Cover.Derived.Map
public import TauCeti.AlgebraicGeometry.Sites.Etale.Galois.Derived

/-!
# Pullback along a morphism over the base is Galois-equivariant on derived étale cohomology

Let `f : X' ⟶ X` be a morphism of schemes over a commutative ring `R`, `Ω` an `R`-algebra and
`Λ` a ring. For a complex `M` in the derived category `D(X_ét, Λ)` of sheaves of `Λ`-modules on
the small étale site of `X`, the scalar extension `f_Ω = f × id : X'_Ω ⟶ X_Ω` induces the map of
covers `f_Ω^♯ : Hⁿ(X_Ω, pr⁻¹ M) →+ Hⁿ(X'_Ω, pr'⁻¹ f⁻¹ M)`
(`AlgebraicGeometry.Scheme.Hom.smallEtaleDerivedCoverMap`), the derived pullback along `f_Ω`
followed by the identification of coefficients. This file proves that it commutes with the
actions `ρ(σ) = (σ_X)^♮` of the `R`-algebra automorphisms `σ` of `Ω` on both sides
(`TauCeti.smallEtaleDerivedGaloisAction`), because `f_Ω ∘ σ_{X'} = σ_X ∘ f_Ω`. For a field `k`
and `Ω = k^sep`, the same holds for the action of the absolute Galois group `G_k`
(`TauCeti.smallEtaleDerivedAbsoluteGaloisAction`). This is the analogue for complexes of
`Λ`-modules of `TauCeti.smallEtaleGaloisAction_smallEtaleCoverMap_genericFiberMapOfHom`, which
concerns the cohomology of abelian sheaves.

## Main results

* `TauCeti.smallEtaleDerivedGaloisAction_smallEtaleDerivedCoverMap_genericFiberMapOfHom`:
  pullback along a morphism over `R` is equivariant for the action of `Aut_R(Ω)`.
* `TauCeti.smallEtaleDerivedAbsoluteGaloisAction_smallEtaleDerivedCoverMap_genericFiberMapOfHom`:
  pullback along a morphism of `k`-schemes is equivariant for the action of `G_k`.

## References

* A. J. de Jong and M. van der Put, *Étale cohomology of rigid analytic spaces*, Documenta Math.
  1 (1996), §3.6.
-/

public section

universe w₁ w₂ w₃ w₄ u

open CategoryTheory Limits DerivedCategory AlgebraicGeometry

namespace TauCeti

noncomputable section

section General

variable (R Ω : Type u) [CommRing R] [CommRing Ω] [Algebra R Ω]
variable {X X' : Scheme.{u}} {toBase : X ⟶ Spec (.of R)} {toBase' : X' ⟶ Spec (.of R)}
  (f : X' ⟶ X) (hf : f ≫ toBase = toBase') (Λ : Type u) [Ring Λ]
  [HasDerivedCategory.{w₁} (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₂} (Sheaf X'.smallEtaleTopology (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₃}
    (Sheaf (genericFiber R Ω toBase).left.smallEtaleTopology (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₄}
    (Sheaf (genericFiber R Ω toBase').left.smallEtaleTopology (ModuleCat.{u} Λ))]

/-- **Pullback along a morphism over `R` is Galois-equivariant on derived étale cohomology.** For
a morphism `f : X' ⟶ X` of schemes over `R`, a complex `M` in `D(X_ét, Λ)` and an `R`-algebra
automorphism `σ` of `Ω`, the pullback `Hⁿ(X_Ω, pr⁻¹ M) →+ Hⁿ(X'_Ω, pr'⁻¹ f⁻¹ M)` along the
scalar extension `f_Ω = f × id` commutes with the Galois actions `ρ(σ)` on both sides. -/
theorem smallEtaleDerivedGaloisAction_smallEtaleDerivedCoverMap_genericFiberMapOfHom
    (σ : Ω ≃ₐ[R] Ω) (M : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))) {n : ℤ}
    (x : ShiftedHom ((singleFunctor _ 0).obj
      ((constantSheaf (genericFiber R Ω toBase).left.smallEtaleTopology (ModuleCat.{u} Λ)).obj
        (ModuleCat.of Λ Λ)))
      (((genericFiberι R Ω toBase).smallEtalePullback (ModuleCat.{u} Λ)).mapDerivedCategory.obj
        M) n) :
    smallEtaleDerivedGaloisAction R Ω toBase' Λ ((f.smallEtaleDerivedPullback Λ).obj M) n σ
        ((genericFiberι R Ω toBase).smallEtaleDerivedCoverMap (genericFiberι R Ω toBase') f
          (genericFiberMapOfHom R Ω f hf) (genericFiberMapOfHom_genericFiberι R Ω f hf) Λ M n x) =
      (genericFiberι R Ω toBase).smallEtaleDerivedCoverMap (genericFiberι R Ω toBase') f
          (genericFiberMapOfHom R Ω f hf) (genericFiberMapOfHom_genericFiberι R Ω f hf) Λ M n
        (smallEtaleDerivedGaloisAction R Ω toBase Λ M n σ x) := by
  simp only [smallEtaleDerivedGaloisAction_apply]
  exact Scheme.Hom.smallEtaleDerivedCoverAction_smallEtaleDerivedCoverMap _ _ _ _ _ _ _ _ _ _
    (genericFiberMap_genericFiberMapOfHom R Ω f hf (σ : Ω →ₐ[R] Ω)) M x

end General

section AbsoluteGaloisGroup

variable (k : Type u) [Field k]
variable {X X' : Scheme.{u}} {toBase : X ⟶ Spec (.of k)} {toBase' : X' ⟶ Spec (.of k)}
  (f : X' ⟶ X) (hf : f ≫ toBase = toBase') (Λ : Type u) [Ring Λ]
  [HasDerivedCategory.{w₁} (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₂} (Sheaf X'.smallEtaleTopology (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₃}
    (Sheaf (genericFiber k (SeparableClosure k) toBase).left.smallEtaleTopology (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₄}
    (Sheaf (genericFiber k (SeparableClosure k) toBase').left.smallEtaleTopology
      (ModuleCat.{u} Λ))]

/-- **Pullback along a morphism of `k`-schemes is equivariant for the absolute Galois group.** For
a morphism `f : X' ⟶ X` of schemes over a field `k`, a complex `M` in `D(X_ét, Λ)` and
`σ ∈ G_k = Field.absoluteGaloisGroup k`, the pullback
`Hⁿ(X_{k^sep}, pr⁻¹ M) →+ Hⁿ(X'_{k^sep}, pr'⁻¹ f⁻¹ M)` along `f_{k^sep} = f × id` commutes with
`ρ(σ)` on both sides. -/
theorem smallEtaleDerivedAbsoluteGaloisAction_smallEtaleDerivedCoverMap_genericFiberMapOfHom
    (σ : Field.absoluteGaloisGroup k)
    (M : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))) {n : ℤ}
    (x : ShiftedHom ((singleFunctor _ 0).obj
      ((constantSheaf (genericFiber k (SeparableClosure k) toBase).left.smallEtaleTopology
        (ModuleCat.{u} Λ)).obj (ModuleCat.of Λ Λ)))
      (((genericFiberι k (SeparableClosure k) toBase).smallEtalePullback
        (ModuleCat.{u} Λ)).mapDerivedCategory.obj M) n) :
    smallEtaleDerivedAbsoluteGaloisAction k toBase' Λ ((f.smallEtaleDerivedPullback Λ).obj M) n σ
        ((genericFiberι k (SeparableClosure k) toBase).smallEtaleDerivedCoverMap
          (genericFiberι k (SeparableClosure k) toBase') f
          (genericFiberMapOfHom k (SeparableClosure k) f hf)
          (genericFiberMapOfHom_genericFiberι k (SeparableClosure k) f hf) Λ M n x) =
      (genericFiberι k (SeparableClosure k) toBase).smallEtaleDerivedCoverMap
          (genericFiberι k (SeparableClosure k) toBase') f
          (genericFiberMapOfHom k (SeparableClosure k) f hf)
          (genericFiberMapOfHom_genericFiberι k (SeparableClosure k) f hf) Λ M n
        (smallEtaleDerivedAbsoluteGaloisAction k toBase Λ M n σ x) := by
  simp only [smallEtaleDerivedAbsoluteGaloisAction_apply]
  exact smallEtaleDerivedGaloisAction_smallEtaleDerivedCoverMap_genericFiberMapOfHom k
    (SeparableClosure k) f hf Λ (absoluteGaloisGroupRestrictEquiv k σ) M x

end AbsoluteGaloisGroup

end

end TauCeti
