/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
public import TauCeti.Algebra.CrossedProduct.Cohomology
public import TauCeti.GroupTheory.GroupExtension.Cohomology
public import TauCeti.RepresentationTheory.Rep.OfMulDistribMulAction
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-!
# Crossed-product cocycles from factor sets

Let `α` be a factor set of a group `G` with values in an abelian group `M`. Let
`q : Aut_K(L) →* G` be a homomorphism, and let `f : M →* Lˣ` be equivariant along `q`. Then
`(σ, τ) ↦ f (α (q σ, q τ))` is a `2`-cocycle of `Aut_K(L)` with values in `Lˣ`, so it has a
crossed product. Its class is the image of the class of `α` under restriction along `q` and
pushforward along `f`.

For the Galois group `G` of an extension `L / F` with `F ⊆ K ⊆ L`, the map `q` can be the inclusion
of the Galois group over `K`. For a gerb with band `M = Hom(Λ, Lˣ)`, the map `f` can be the
evaluation at an element `λ : Λ` that is fixed by the Galois group over `K`.

## Main definitions

* `TauCeti.TwoCocycle.ofFactorSet`: the cocycle `(σ, τ) ↦ f (α (q σ, q τ))`.

## Main results

* `TauCeti.TwoCocycle.ofFactorSet_mul` and `TauCeti.TwoCocycle.ofFactorSet_trivial`: the
  construction respects products and sends the trivial factor set to the trivial cocycle.
* `TauCeti.TwoCocycle.cohomologyClass_ofFactorSet`: its class is the image of the class of `α`.
* `TauCeti.TwoCocycle.cohomologous_ofFactorSet`: factor sets with the same class give cohomologous
  cocycles.

## References

* J.-P. Serre, *Local Fields*, GTM 67 (1979), Chapters VII and X.
-/

public section

open groupCohomology

namespace TauCeti.TwoCocycle

section Basic

variable {K L G M : Type*} [CommSemiring K] [CommRing L] [Algebra K L] [Group G] [CommGroup M]
  [MulDistribMulAction G M]

/-- The crossed-product `2`-cocycle `(σ, τ) ↦ f (α (q σ, q τ))` of a factor set `α`, for a
homomorphism `q` to the group of `α` and a homomorphism `f` to `Lˣ` that is equivariant along
`q`. -/
def ofFactorSet (α : FactorSet G M) (q : (L ≃ₐ[K] L) →* G) (f : M →* Lˣ)
    (hf : ∀ σ m, f (q σ • m) = σ • f m) : TwoCocycle K L where
  toFun σ τ := f (α (q σ, q τ))
  isMulCocycle₂ σ τ ρ := by
    have h := congrArg f (α.isMulCocycle₂ (q σ) (q τ) (q ρ))
    simpa only [map_mul, hf] using h

/-- The values of the cocycle of a factor set. -/
@[simp]
theorem ofFactorSet_toFun (α : FactorSet G M) (q : (L ≃ₐ[K] L) →* G) (f : M →* Lˣ)
    (hf : ∀ σ m, f (q σ • m) = σ • f m) (σ τ : L ≃ₐ[K] L) :
    (ofFactorSet α q f hf).toFun σ τ = f (α (q σ, q τ)) :=
  (rfl)

/-- The cocycle of a product of factor sets is the product of their cocycles. -/
@[simp]
theorem ofFactorSet_mul (α β : FactorSet G M) (q : (L ≃ₐ[K] L) →* G) (f : M →* Lˣ)
    (hf : ∀ σ m, f (q σ • m) = σ • f m) :
    ofFactorSet (α * β) q f hf = ofFactorSet α q f hf * ofFactorSet β q f hf :=
  TwoCocycle.ext (funext₂ fun σ τ ↦ by simp)

/-- The cocycle of the trivial factor set is the trivial cocycle. -/
@[simp]
theorem ofFactorSet_trivial (q : (L ≃ₐ[K] L) →* G) (f : M →* Lˣ)
    (hf : ∀ σ m, f (q σ • m) = σ • f m) :
    ofFactorSet (FactorSet.trivial G M) q f hf = 1 :=
  TwoCocycle.ext (funext₂ fun σ τ ↦ by simp)

end Basic

section Cohomology

variable {K L G M : Type} [CommSemiring K] [CommRing L] [Algebra K L] [Group G] [CommGroup M]
  [MulDistribMulAction G M]

/-- **The class of the cocycle of a factor set** is the image of the class of the factor set under
the map `H²(G, M) → H²(Aut_K(L), Lˣ)` given by `q` and `f`. -/
theorem cohomologyClass_ofFactorSet (α : FactorSet G M) (q : (L ≃ₐ[K] L) →* G) (f : M →* Lˣ)
    (hf : ∀ σ m, f (q σ • m) = σ • f m) :
    (ofFactorSet α q f hf).cohomologyClass =
      groupCohomology.map q (Rep.mapOfMulDistribMulAction q f hf) 2 α.cohomologyClass := by
  rw [cohomologyClass_def, FactorSet.cohomologyClass_def, H2π_comp_map_apply]
  congr 1
  ext σ τ
  rw [TauCeti.groupCohomology.mapCocycles₂_apply, coe_toCocycles₂, FactorSet.coe_toCocycles₂]
  -- The morphism of representations sends `Additive.ofMul m` to `Additive.ofMul (f m)`.
  exact (congrArg Additive.ofMul (ofFactorSet_toFun α q f hf σ τ)).trans
    (Rep.mapOfMulDistribMulAction_hom_apply q f hf (Additive.ofMul (α (q σ, q τ)))).symm

/-- Factor sets with the same cohomology class give cohomologous cocycles. -/
theorem cohomologous_ofFactorSet {α β : FactorSet G M}
    (h : α.cohomologyClass = β.cohomologyClass) (q : (L ≃ₐ[K] L) →* G) (f : M →* Lˣ)
    (hf : ∀ σ m, f (q σ • m) = σ • f m) :
    (ofFactorSet α q f hf).Cohomologous (ofFactorSet β q f hf) := by
  rw [cohomologous_iff_cohomologyClass_eq, cohomologyClass_ofFactorSet,
    cohomologyClass_ofFactorSet, h]

end Cohomology

end TauCeti.TwoCocycle
