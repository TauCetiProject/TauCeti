/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.Cover.Intertwine
public import TauCeti.AlgebraicGeometry.Sites.Etale.Cover.OverBase
public import TauCeti.AlgebraicGeometry.Sites.Etale.Galois.Cohomology

/-!
# Functoriality of the Galois action on the étale cohomology of a scalar extension

Let `X` be a scheme over a commutative ring `R` and `Ω` an `R`-algebra. The `R`-algebra
automorphisms of `Ω` act on `Hⁿ(X_Ω, pr⁻¹ F)` by `ρ(σ) = (σ_X)^♮`
(`TauCeti.smallEtaleGaloisAction`). This file proves that the maps on cohomology induced by the
natural morphisms between scalar extensions are equivariant. Each is the map of covers `h^♯` of
`AlgebraicGeometry.Scheme.Hom.smallEtaleCoverMap`, or the pullback `h^*` over a fixed base of
`AlgebraicGeometry.Scheme.Hom.smallEtaleCoverMapOver`, for a morphism `h` of scalar extensions with
`h ∘ σ'_{X'} = σ_X ∘ h`, so each follows from the intertwining theorem
`AlgebraicGeometry.Scheme.Hom.smallEtaleCoverAction_smallEtaleCoverMap` or
`AlgebraicGeometry.Scheme.Hom.smallEtaleCoverAction_smallEtaleCoverMapOver`.

* **Pullback along a morphism over `R`.** For `f : X' ⟶ X` over `R`, the pullback along
  `f_Ω = f × id : X'_Ω ⟶ X_Ω` from `Hⁿ(X_Ω, pr⁻¹ F)` to `Hⁿ(X'_Ω, pr'⁻¹ f⁻¹ F)` commutes with
  `ρ(σ)`.
* **Change of the algebra `Ω`.** For an `R`-algebra map `φ : Ω → Ω'` and automorphisms `σ` of `Ω`
  and `σ'` of `Ω'` with `σ' ∘ φ = φ ∘ σ`, the pullback along `X_{Ω'} ⟶ X_Ω` intertwines `ρ(σ)`
  with `ρ(σ')`. For an isomorphism `τ : Ω ≅ Ω'` this is the change of separable closure:
  the pullback intertwines `ρ(σ)` with `ρ(τ σ τ⁻¹)`.
* **Change of the base ring.** For an `R`-algebra `R'`, an `R'`-algebra `Ω'` over `R` and an
  `R`-algebra map `φ : Ω → Ω'`, the pullback along `(X_{R'})_{Ω'} ≅ X_{Ω'} ⟶ X_Ω` intertwines
  `ρ(σ)` on the cohomology of `X_Ω` with `ρ(σ')` on that of `(X_{R'})_{Ω'}`, for an `R'`-algebra
  automorphism `σ'` of `Ω'` and an `R`-algebra automorphism `σ` of `Ω` with `σ' ∘ φ = φ ∘ σ`.
  For a field extension `k ⊆ k'` and compatible separable closures this is the equivariance of
  `Hⁿ(X_{k^sep}, pr⁻¹ F) → Hⁿ((X_{k'})_{k'^sep}, pr⁻¹ F)` along restriction `G_{k'} → G_k`.

The file also records how these pullbacks compose and how `ρ` acts on them.

* **Functoriality of the pullbacks along comparison maps.** For `R`-algebra maps `φ : K → L` and
  `ψ : L → M`, the pullback along the comparison map `X_M ⟶ X_K` of `ψ ∘ φ` is the composite of
  the pullbacks along those of `φ` and `ψ`, and the identity algebra map gives the identity.
* **`ρ(σ)` as a pullback.** `ρ(σ)` is the pullback along the comparison map `σ_X` of `σ`, so for
  `φ : K → Ω` it sends the pullback `φ^* x` of `x ∈ Hⁿ(X_K, pr⁻¹ F)` to `(σ ∘ φ)^* x`. In
  particular `ρ(σ)` fixes `φ^* x` whenever `σ ∘ φ = φ`.

## Main results

* `TauCeti.smallEtaleGaloisAction_smallEtaleCoverMap_genericFiberMapOfHom`: pullback along a
  morphism of schemes over `R` is equivariant.
* `TauCeti.smallEtaleGaloisAction_smallEtaleCoverMapOver_genericFiberMap`: pullback along the
  comparison map of an `R`-algebra map `Ω → Ω'` intertwines compatible automorphisms.
* `TauCeti.smallEtaleGaloisAction_autCongr_smallEtaleCoverMapOver_genericFiberMap`: the change of
  `Ω` along an isomorphism `τ` intertwines `ρ(σ)` with `ρ(τ σ τ⁻¹)`.
* `TauCeti.smallEtaleGaloisAction_smallEtaleCoverMap_genericFiberTowerIso`: pullback along a change
  of the base ring intertwines compatible automorphisms.
* `TauCeti.smallEtaleCoverMapOver_genericFiberMap_comp`: pullbacks along comparison maps compose.
* `TauCeti.smallEtaleGaloisAction_smallEtaleCoverMapOver_genericFiberMap_eq_comp`: the rule
  `ρ(σ)(φ^* x) = (σ ∘ φ)^* x`.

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
pullback `Hⁿ(X_Ω, pr⁻¹ F) →+ Hⁿ(X_{Ω'}, pr⁻¹ F)` along the comparison map `X_{Ω'} ⟶ X_Ω` of `φ`
intertwines `ρ(σ)` with `ρ(σ')`. -/
theorem smallEtaleGaloisAction_smallEtaleCoverMapOver_genericFiberMap (σ : Ω ≃ₐ[R] Ω)
    (σ' : Ω' ≃ₐ[R] Ω') (hσ : (σ' : Ω' →ₐ[R] Ω').comp φ = φ.comp σ)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) {n : ℕ}
    (x : Sheaf.H (((genericFiberι R Ω toBase).smallEtalePullback AddCommGrpCat.{u}).obj F) n) :
    smallEtaleGaloisAction R Ω' toBase F n σ'
        ((genericFiberι R Ω toBase).smallEtaleCoverMapOver (genericFiberι R Ω' toBase)
          (genericFiberMap R φ toBase) (genericFiberMap_genericFiberι R φ toBase) F n x) =
      (genericFiberι R Ω toBase).smallEtaleCoverMapOver (genericFiberι R Ω' toBase)
          (genericFiberMap R φ toBase) (genericFiberMap_genericFiberι R φ toBase) F n
        (smallEtaleGaloisAction R Ω toBase F n σ x) := by
  simp only [smallEtaleGaloisAction_apply]
  refine Scheme.Hom.smallEtaleCoverAction_smallEtaleCoverMapOver _ _ _ _ _ _ _ _ ?_ F x
  rw [← genericFiberMap_comp, ← genericFiberMap_comp, hσ]

/-- **Change of the algebra along an isomorphism.** For an `R`-algebra isomorphism
`τ : Ω ≃ Ω'`, the pullback `Hⁿ(X_Ω, pr⁻¹ F) →+ Hⁿ(X_{Ω'}, pr⁻¹ F)` along the comparison map of `τ`
intertwines `ρ(σ)` with `ρ(τ σ τ⁻¹)`. For two separable closures of a field this compares their
Galois actions. -/
theorem smallEtaleGaloisAction_autCongr_smallEtaleCoverMapOver_genericFiberMap (τ : Ω ≃ₐ[R] Ω')
    (σ : Ω ≃ₐ[R] Ω) (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) {n : ℕ}
    (x : Sheaf.H (((genericFiberι R Ω toBase).smallEtalePullback AddCommGrpCat.{u}).obj F) n) :
    smallEtaleGaloisAction R Ω' toBase F n (AlgEquiv.autCongr τ σ)
        ((genericFiberι R Ω toBase).smallEtaleCoverMapOver (genericFiberι R Ω' toBase)
          (genericFiberMap R (τ : Ω →ₐ[R] Ω') toBase)
          (genericFiberMap_genericFiberι R _ toBase) F n x) =
      (genericFiberι R Ω toBase).smallEtaleCoverMapOver (genericFiberι R Ω' toBase)
          (genericFiberMap R (τ : Ω →ₐ[R] Ω') toBase)
          (genericFiberMap_genericFiberι R _ toBase) F n
        (smallEtaleGaloisAction R Ω toBase F n σ x) :=
  smallEtaleGaloisAction_smallEtaleCoverMapOver_genericFiberMap R (τ : Ω →ₐ[R] Ω') toBase σ _
    (AlgHom.ext fun y ↦ by simp [AlgEquiv.autCongr_apply]) F x

end ChangeOfAlgebra

section Comp

variable (R : Type u) {K L M : Type u} [CommRing R] [CommRing K] [CommRing L] [CommRing M]
  [Algebra R K] [Algebra R L] [Algebra R M]
variable {X : Scheme.{u}} (toBase : X ⟶ Spec (.of R))
variable [HasExt.{w} (Sheaf ((genericFiber R K toBase).left.smallEtaleTopology) AddCommGrpCat.{u})]
  [HasExt.{w} (Sheaf ((genericFiber R L toBase).left.smallEtaleTopology) AddCommGrpCat.{u})]

omit [HasExt.{w} (Sheaf ((genericFiber R L toBase).left.smallEtaleTopology) AddCommGrpCat.{u})] in
/-- The pullback along the comparison map of the identity algebra map is the identity. -/
theorem smallEtaleCoverMapOver_genericFiberMap_id
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (n : ℕ) :
    (genericFiberι R K toBase).smallEtaleCoverMapOver (genericFiberι R K toBase)
        (genericFiberMap R (AlgHom.id R K) toBase) (genericFiberMap_genericFiberι R _ toBase) F n =
      AddMonoidHom.id _ := by
  simp only [genericFiberMap_id, Scheme.Hom.smallEtaleCoverMapOver_id]

variable [HasExt.{w} (Sheaf ((genericFiber R M toBase).left.smallEtaleTopology) AddCommGrpCat.{u})]

/-- **Pullbacks along comparison maps compose.** For `R`-algebra maps `φ : K → L` and
`ψ : L → M`, the pullback `Hⁿ(X_K, pr⁻¹ F) →+ Hⁿ(X_M, pr⁻¹ F)` along the comparison map of
`ψ ∘ φ` is the pullback along that of `φ` followed by the pullback along that of `ψ`. -/
theorem smallEtaleCoverMapOver_genericFiberMap_comp (φ : K →ₐ[R] L) (ψ : L →ₐ[R] M)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) {n : ℕ}
    (x : Sheaf.H (((genericFiberι R K toBase).smallEtalePullback AddCommGrpCat.{u}).obj F) n) :
    (genericFiberι R K toBase).smallEtaleCoverMapOver (genericFiberι R M toBase)
        (genericFiberMap R (ψ.comp φ) toBase) (genericFiberMap_genericFiberι R _ toBase) F n x =
      (genericFiberι R L toBase).smallEtaleCoverMapOver (genericFiberι R M toBase)
        (genericFiberMap R ψ toBase) (genericFiberMap_genericFiberι R ψ toBase) F n
        ((genericFiberι R K toBase).smallEtaleCoverMapOver (genericFiberι R L toBase)
          (genericFiberMap R φ toBase) (genericFiberMap_genericFiberι R φ toBase) F n x) := by
  simp only [genericFiberMap_comp]
  exact Scheme.Hom.smallEtaleCoverMapOver_comp ..

end Comp

section Pullback

variable (R : Type u) {K Ω : Type u} [CommRing R] [CommRing K] [CommRing Ω] [Algebra R K]
  [Algebra R Ω]
variable {X : Scheme.{u}} (toBase : X ⟶ Spec (.of R))
variable [HasExt.{w} (Sheaf ((genericFiber R Ω toBase).left.smallEtaleTopology) AddCommGrpCat.{u})]

/-- **The Galois action is a pullback.** `ρ(σ)` is the pullback along the comparison map
`σ_X : X_Ω ⟶ X_Ω` of `σ`, over `X`. -/
theorem smallEtaleGaloisAction_apply_eq_smallEtaleCoverMapOver (σ : Ω ≃ₐ[R] Ω)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) {n : ℕ}
    (x : Sheaf.H (((genericFiberι R Ω toBase).smallEtalePullback AddCommGrpCat.{u}).obj F) n) :
    smallEtaleGaloisAction R Ω toBase F n σ x =
      (genericFiberι R Ω toBase).smallEtaleCoverMapOver (genericFiberι R Ω toBase)
        (genericFiberMap R (σ : Ω →ₐ[R] Ω) toBase) (genericFiberMap_genericFiberι R _ toBase) F n
        x := by
  rw [smallEtaleGaloisAction_apply, Scheme.Hom.smallEtaleCoverMapOver_eq_smallEtaleCoverAction]

variable [HasExt.{w} (Sheaf ((genericFiber R K toBase).left.smallEtaleTopology) AddCommGrpCat.{u})]

/-- **The Galois action on a pullback from `X_K`.** For an `R`-algebra map `φ : K → Ω` and an
`R`-algebra automorphism `σ` of `Ω`, `ρ(σ)` sends the pullback of `x ∈ Hⁿ(X_K, pr⁻¹ F)` along the
comparison map of `φ` to the pullback of `x` along the comparison map of `σ ∘ φ`. -/
theorem smallEtaleGaloisAction_smallEtaleCoverMapOver_genericFiberMap_eq_comp (φ : K →ₐ[R] Ω)
    (σ : Ω ≃ₐ[R] Ω) (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) {n : ℕ}
    (x : Sheaf.H (((genericFiberι R K toBase).smallEtalePullback AddCommGrpCat.{u}).obj F) n) :
    smallEtaleGaloisAction R Ω toBase F n σ
        ((genericFiberι R K toBase).smallEtaleCoverMapOver (genericFiberι R Ω toBase)
          (genericFiberMap R φ toBase) (genericFiberMap_genericFiberι R φ toBase) F n x) =
      (genericFiberι R K toBase).smallEtaleCoverMapOver (genericFiberι R Ω toBase)
        (genericFiberMap R ((σ : Ω →ₐ[R] Ω).comp φ) toBase)
        (genericFiberMap_genericFiberι R _ toBase) F n x := by
  rw [smallEtaleGaloisAction_apply_eq_smallEtaleCoverMapOver,
    smallEtaleCoverMapOver_genericFiberMap_comp]

/-- **Automorphisms fixing the image of `K` fix the classes pulled back from `X_K`.** If an
`R`-algebra automorphism `σ` of `Ω` satisfies `σ ∘ φ = φ` for `φ : K → Ω`, then `ρ(σ)` fixes the
pullback of every class of `Hⁿ(X_K, pr⁻¹ F)` along the comparison map of `φ`. -/
theorem smallEtaleGaloisAction_smallEtaleCoverMapOver_genericFiberMap_of_comp_eq
    (φ : K →ₐ[R] Ω) {σ : Ω ≃ₐ[R] Ω} (hσ : (σ : Ω →ₐ[R] Ω).comp φ = φ)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) {n : ℕ}
    (x : Sheaf.H (((genericFiberι R K toBase).smallEtalePullback AddCommGrpCat.{u}).obj F) n) :
    smallEtaleGaloisAction R Ω toBase F n σ
        ((genericFiberι R K toBase).smallEtaleCoverMapOver (genericFiberι R Ω toBase)
          (genericFiberMap R φ toBase) (genericFiberMap_genericFiberι R φ toBase) F n x) =
      (genericFiberι R K toBase).smallEtaleCoverMapOver (genericFiberι R Ω toBase)
        (genericFiberMap R φ toBase) (genericFiberMap_genericFiberι R φ toBase) F n x := by
  rw [smallEtaleGaloisAction_smallEtaleCoverMapOver_genericFiberMap_eq_comp]
  simp only [hσ]

end Pullback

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
