/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.Cover.Intertwine
public import TauCeti.AlgebraicGeometry.Sites.Etale.Galois.Cohomology

/-!
# Functoriality of the Galois action on the étale cohomology of a scalar extension

Let `X` be a scheme over a commutative ring `R` and `Ω` an `R`-algebra. The `R`-algebra
automorphisms of `Ω` act on `Hⁿ(X_Ω, pr⁻¹ F)` by `ρ(σ) = (σ_X)^♮`
(`TauCeti.smallEtaleGaloisAction`). This file proves that the maps on cohomology induced by the
natural morphisms between scalar extensions are equivariant. Each is the map of covers `h^♯` of
`AlgebraicGeometry.Scheme.Hom.smallEtaleCoverMap` for a morphism `h` of scalar extensions with
`h ∘ σ'_{X'} = σ_X ∘ h`, so each follows from the intertwining theorem
`AlgebraicGeometry.Scheme.Hom.smallEtaleCoverAction_smallEtaleCoverMap`.

* **Pullback along a morphism over `R`.** For `f : X' ⟶ X` over `R`, the pullback along
  `f_Ω = f × id : X'_Ω ⟶ X_Ω` from `Hⁿ(X_Ω, pr⁻¹ F)` to `Hⁿ(X'_Ω, pr'⁻¹ f⁻¹ F)` commutes with
  `ρ(σ)`.
* **Change of the algebra `Ω`.** For an `R`-algebra map `φ : Ω → Ω'` and automorphisms `σ` of `Ω`
  and `σ'` of `Ω'` with `σ' ∘ φ = φ ∘ σ`, the pullback along `X_{Ω'} ⟶ X_Ω` intertwines `ρ(σ)`
  with `ρ(σ')`. For an isomorphism `τ : Ω ≅ Ω'` this is the change of separable closure:
  the pullback intertwines `ρ(σ)` with `ρ(τ σ τ⁻¹)`. For a field `k` and the inclusion
  `k^sep ⊆ k^alg` it says that the pullback `Hⁿ(X_{k^sep}, pr⁻¹ F) → Hⁿ(X_{k^alg}, pr⁻¹ F)` is
  equivariant for the absolute Galois group `G_k`.
* **Change of the base ring.** For an `R`-algebra `R'`, an `R'`-algebra `Ω'` over `R` and an
  `R`-algebra map `φ : Ω → Ω'`, the pullback along `(X_{R'})_{Ω'} ≅ X_{Ω'} ⟶ X_Ω` intertwines
  `ρ(σ)` on the cohomology of `X_Ω` with `ρ(σ')` on that of `(X_{R'})_{Ω'}`, for an `R'`-algebra
  automorphism `σ'` of `Ω'` and an `R`-algebra automorphism `σ` of `Ω` with `σ' ∘ φ = φ ∘ σ`.
  For a field extension `k ⊆ k'` and compatible separable closures this is the equivariance of
  `Hⁿ(X_{k^sep}, pr⁻¹ F) → Hⁿ((X_{k'})_{k'^sep}, pr⁻¹ F)` along restriction `G_{k'} → G_k`.

## Main results

* `TauCeti.smallEtaleGaloisAction_smallEtaleCoverMap_genericFiberMapOfHom`: pullback along a
  morphism of schemes over `R` is equivariant.
* `TauCeti.smallEtaleGaloisAction_smallEtaleCoverMap_genericFiberMap`: pullback along the
  comparison map of an `R`-algebra map `Ω → Ω'` intertwines compatible automorphisms.
* `TauCeti.smallEtaleGaloisAction_autCongr_smallEtaleCoverMap_genericFiberMap`: the change of
  `Ω` along an isomorphism `τ` intertwines `ρ(σ)` with `ρ(τ σ τ⁻¹)`.
* `TauCeti.smallEtaleGaloisAction_smallEtaleCoverMap_separableClosure_val`: the pullback from the
  cohomology of `X_{k^sep}` to that of `X_{k^alg}` is `G_k`-equivariant.
* `TauCeti.smallEtaleGaloisAction_smallEtaleCoverMap_genericFiberTowerIso`: pullback along a change
  of the base ring intertwines compatible automorphisms.

## References

* A. J. de Jong and M. van der Put, *Étale cohomology of rigid analytic spaces*, Documenta Math.
  1 (1996), §3.6.
* J. S. Milne, *Lectures on Étale Cohomology*, Theorem 14.9 and Remark 14.10.
-/

public section

universe w u

open CategoryTheory AlgebraicGeometry

namespace TauCeti

noncomputable section

section OfHom

variable (R Ω : Type u) [CommRing R] [CommRing Ω] [Algebra R Ω]
variable {X X' : Scheme.{u}} {toBase : X ⟶ Spec (.of R)} {toBase' : X' ⟶ Spec (.of R)}
  (f : X' ⟶ X) (hf : f ≫ toBase = toBase')
variable [HasExt.{w} (Sheaf ((genericFiber R Ω toBase).left.smallEtaleTopology) AddCommGrpCat.{u})]
  [HasExt.{w} (Sheaf ((genericFiber R Ω toBase').left.smallEtaleTopology) AddCommGrpCat.{u})]

/-- **Pullback along a morphism over `R` is Galois-equivariant.** For a morphism `f : X' ⟶ X` of
schemes over `R` and an `R`-algebra automorphism `σ` of `Ω`, the pullback
`Hⁿ(X_Ω, pr⁻¹ F) →+ Hⁿ(X'_Ω, pr'⁻¹ f⁻¹ F)` along the scalar extension `f_Ω = f × id` commutes with
the Galois actions `ρ(σ)` on both sides. -/
theorem smallEtaleGaloisAction_smallEtaleCoverMap_genericFiberMapOfHom (σ : Ω ≃ₐ[R] Ω)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) {n : ℕ}
    (x : Sheaf.H (((genericFiberι R Ω toBase).smallEtalePullback AddCommGrpCat.{u}).obj F) n) :
    smallEtaleGaloisAction R Ω toBase' ((f.smallEtalePullback AddCommGrpCat.{u}).obj F) n σ
        ((genericFiberι R Ω toBase).smallEtaleCoverMap (genericFiberι R Ω toBase') f
          (genericFiberMapOfHom R Ω f hf) (genericFiberMapOfHom_genericFiberι R Ω f hf) F n x) =
      (genericFiberι R Ω toBase).smallEtaleCoverMap (genericFiberι R Ω toBase') f
          (genericFiberMapOfHom R Ω f hf) (genericFiberMapOfHom_genericFiberι R Ω f hf) F n
        (smallEtaleGaloisAction R Ω toBase F n σ x) := by
  simp only [smallEtaleGaloisAction_apply]
  exact Scheme.Hom.smallEtaleCoverAction_smallEtaleCoverMap _ _ _ _ _ _ _ _ _
    (genericFiberMap_genericFiberMapOfHom R Ω f hf (σ : Ω →ₐ[R] Ω)) F x

end OfHom

section ChangeOfAlgebra

variable (R : Type u) {Ω Ω' : Type u} [CommRing R] [CommRing Ω] [CommRing Ω'] [Algebra R Ω]
  [Algebra R Ω'] (φ : Ω →ₐ[R] Ω')
variable {X : Scheme.{u}} (toBase : X ⟶ Spec (.of R))
variable [HasExt.{w} (Sheaf ((genericFiber R Ω toBase).left.smallEtaleTopology) AddCommGrpCat.{u})]
  [HasExt.{w} (Sheaf ((genericFiber R Ω' toBase).left.smallEtaleTopology) AddCommGrpCat.{u})]

/-- **Change of the algebra intertwines compatible automorphisms.** For an `R`-algebra map
`φ : Ω → Ω'` and `R`-algebra automorphisms `σ` of `Ω` and `σ'` of `Ω'` with `σ' ∘ φ = φ ∘ σ`, the
pullback `Hⁿ(X_Ω, pr⁻¹ F) →+ Hⁿ(X_{Ω'}, pr'⁻¹ (𝟙 X)⁻¹ F)` along the comparison map
`X_{Ω'} ⟶ X_Ω` of `φ` intertwines `ρ(σ)` with `ρ(σ')`. -/
theorem smallEtaleGaloisAction_smallEtaleCoverMap_genericFiberMap (σ : Ω ≃ₐ[R] Ω)
    (σ' : Ω' ≃ₐ[R] Ω') (hσ : (σ' : Ω' →ₐ[R] Ω').comp φ = φ.comp σ)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) {n : ℕ}
    (x : Sheaf.H (((genericFiberι R Ω toBase).smallEtalePullback AddCommGrpCat.{u}).obj F) n) :
    smallEtaleGaloisAction R Ω' toBase
        (((𝟙 X : X ⟶ X).smallEtalePullback AddCommGrpCat.{u}).obj F) n σ'
        ((genericFiberι R Ω toBase).smallEtaleCoverMap (genericFiberι R Ω' toBase) (𝟙 X)
          (genericFiberMap R φ toBase) (by simp) F n x) =
      (genericFiberι R Ω toBase).smallEtaleCoverMap (genericFiberι R Ω' toBase) (𝟙 X)
          (genericFiberMap R φ toBase) (by simp) F n
        (smallEtaleGaloisAction R Ω toBase F n σ x) := by
  simp only [smallEtaleGaloisAction_apply]
  refine Scheme.Hom.smallEtaleCoverAction_smallEtaleCoverMap _ _ _ _ _ _ _ _ _ ?_ F x
  rw [← genericFiberMap_comp, ← genericFiberMap_comp, hσ]

/-- **Change of the algebra along an isomorphism.** For an `R`-algebra isomorphism
`τ : Ω ≃ Ω'`, the pullback `Hⁿ(X_Ω, pr⁻¹ F) →+ Hⁿ(X_{Ω'}, pr'⁻¹ (𝟙 X)⁻¹ F)` along the comparison
map of `τ` intertwines `ρ(σ)` with `ρ(τ σ τ⁻¹)`. For two separable closures of a field this
compares their Galois actions. -/
theorem smallEtaleGaloisAction_autCongr_smallEtaleCoverMap_genericFiberMap (τ : Ω ≃ₐ[R] Ω')
    (σ : Ω ≃ₐ[R] Ω) (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) {n : ℕ}
    (x : Sheaf.H (((genericFiberι R Ω toBase).smallEtalePullback AddCommGrpCat.{u}).obj F) n) :
    smallEtaleGaloisAction R Ω' toBase
        (((𝟙 X : X ⟶ X).smallEtalePullback AddCommGrpCat.{u}).obj F) n (AlgEquiv.autCongr τ σ)
        ((genericFiberι R Ω toBase).smallEtaleCoverMap (genericFiberι R Ω' toBase) (𝟙 X)
          (genericFiberMap R (τ : Ω →ₐ[R] Ω') toBase) (by simp) F n x) =
      (genericFiberι R Ω toBase).smallEtaleCoverMap (genericFiberι R Ω' toBase) (𝟙 X)
          (genericFiberMap R (τ : Ω →ₐ[R] Ω') toBase) (by simp) F n
        (smallEtaleGaloisAction R Ω toBase F n σ x) :=
  smallEtaleGaloisAction_smallEtaleCoverMap_genericFiberMap R (τ : Ω →ₐ[R] Ω') toBase σ _
    (AlgHom.ext fun y ↦ by simp [AlgEquiv.autCongr_apply]) F x

end ChangeOfAlgebra

section AlgebraicClosure

variable (k : Type u) [Field k] {X : Scheme.{u}} (toBase : X ⟶ Spec (.of k))
variable [HasExt.{w}
  (Sheaf ((genericFiber k (SeparableClosure k) toBase).left.smallEtaleTopology) AddCommGrpCat.{u})]
  [HasExt.{w}
  (Sheaf ((genericFiber k (AlgebraicClosure k) toBase).left.smallEtaleTopology) AddCommGrpCat.{u})]

/-- **The comparison of `X_{k^sep}` with `X_{k^alg}` is Galois-equivariant.** For a scheme `X`
over a field `k`, the pullback `Hⁿ(X_{k^sep}, pr⁻¹ F) →+ Hⁿ(X_{k^alg}, pr'⁻¹ (𝟙 X)⁻¹ F)` along the
projection `X_{k^alg} ⟶ X_{k^sep}` induced by the inclusion `k^sep ⊆ k^alg` intertwines the
action of `σ ∈ G_k` on `X_{k^sep}` through its restriction to `k^sep` with its action on
`X_{k^alg}`. -/
theorem smallEtaleGaloisAction_smallEtaleCoverMap_separableClosure_val
    (σ : Field.absoluteGaloisGroup k) (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) {n : ℕ}
    (x : Sheaf.H (((genericFiberι k (SeparableClosure k) toBase).smallEtalePullback
      AddCommGrpCat.{u}).obj F) n) :
    smallEtaleGaloisAction k (AlgebraicClosure k) toBase
        (((𝟙 X : X ⟶ X).smallEtalePullback AddCommGrpCat.{u}).obj F) n σ
        ((genericFiberι k (SeparableClosure k) toBase).smallEtaleCoverMap
          (genericFiberι k (AlgebraicClosure k) toBase) (𝟙 X)
          (genericFiberMap k (separableClosure k (AlgebraicClosure k)).val toBase) (by simp) F n
          x) =
      (genericFiberι k (SeparableClosure k) toBase).smallEtaleCoverMap
          (genericFiberι k (AlgebraicClosure k) toBase) (𝟙 X)
          (genericFiberMap k (separableClosure k (AlgebraicClosure k)).val toBase) (by simp) F n
        (smallEtaleAbsoluteGaloisAction k toBase F n σ x) := by
  rw [smallEtaleAbsoluteGaloisAction_apply]
  exact smallEtaleGaloisAction_smallEtaleCoverMap_genericFiberMap k
    (separableClosure k (AlgebraicClosure k)).val toBase (absoluteGaloisGroupRestrictEquiv k σ) σ
    (AlgHom.ext fun y ↦ (coe_absoluteGaloisGroupRestrictEquiv_apply k σ y).symm) F x

end AlgebraicClosure

section Tower

variable (R R' : Type u) {Ω Ω' : Type u} [CommRing R] [CommRing R'] [CommRing Ω] [CommRing Ω']
  [Algebra R R'] [Algebra R Ω] [Algebra R' Ω'] [Algebra R Ω'] [IsScalarTower R R' Ω']
  (φ : Ω →ₐ[R] Ω')
variable {X : Scheme.{u}} (toBase : X ⟶ Spec (.of R))
variable [HasExt.{w} (Sheaf ((genericFiber R Ω toBase).left.smallEtaleTopology) AddCommGrpCat.{u})]
  [HasExt.{w} (Sheaf ((genericFiber R' Ω' (genericFiber R R' toBase).hom).left.smallEtaleTopology)
    AddCommGrpCat.{u})]

/-- **Change of the base ring intertwines compatible automorphisms.** For an `R`-algebra `R'`, an
`R'`-algebra `Ω'` over `R`, an `R`-algebra map `φ : Ω → Ω'`, an `R`-algebra automorphism `σ` of
`Ω` and an `R'`-algebra automorphism `σ'` of `Ω'` with `σ' ∘ φ = φ ∘ σ`, the pullback
`Hⁿ(X_Ω, pr⁻¹ F) →+ Hⁿ((X_{R'})_{Ω'}, pr'⁻¹ pr_{R'}⁻¹ F)` along `(X_{R'})_{Ω'} ≅ X_{Ω'} ⟶ X_Ω`
intertwines `ρ(σ)` on `X_Ω` with `ρ(σ')` on the scheme `X_{R'}` over `R'`. For a field extension
`k ⊆ k'` and an embedding `φ : k^sep → k'^sep` over `k`, it applies to every `σ' ∈ Aut_{k'}(k'^sep)`
and its restriction `σ` along `φ`. -/
theorem smallEtaleGaloisAction_smallEtaleCoverMap_genericFiberTowerIso (σ : Ω ≃ₐ[R] Ω)
    (σ' : Ω' ≃ₐ[R'] Ω') (hσ : ((σ' : Ω' →ₐ[R'] Ω').restrictScalars R).comp φ = φ.comp σ)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) {n : ℕ}
    (x : Sheaf.H (((genericFiberι R Ω toBase).smallEtalePullback AddCommGrpCat.{u}).obj F) n) :
    smallEtaleGaloisAction R' Ω' (genericFiber R R' toBase).hom
        (((genericFiberι R R' toBase).smallEtalePullback AddCommGrpCat.{u}).obj F) n σ'
        ((genericFiberι R Ω toBase).smallEtaleCoverMap
          (genericFiberι R' Ω' (genericFiber R R' toBase).hom) (genericFiberι R R' toBase)
          ((genericFiberTowerIso R R' Ω' toBase).hom ≫ genericFiberMap R φ toBase)
          (by simp) F n x) =
      (genericFiberι R Ω toBase).smallEtaleCoverMap
          (genericFiberι R' Ω' (genericFiber R R' toBase).hom) (genericFiberι R R' toBase)
          ((genericFiberTowerIso R R' Ω' toBase).hom ≫ genericFiberMap R φ toBase)
          (by simp) F n
        (smallEtaleGaloisAction R Ω toBase F n σ x) := by
  simp only [smallEtaleGaloisAction_apply]
  refine Scheme.Hom.smallEtaleCoverAction_smallEtaleCoverMap _ _ _ _ _ _ _ _ _ ?_ F x
  rw [genericFiberMap_genericFiberTowerIso_hom_assoc, ← genericFiberMap_comp, hσ,
    genericFiberMap_comp, Category.assoc]

end Tower

end

end TauCeti
