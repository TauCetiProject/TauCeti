/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.CrossedProduct.Cohomology
public import TauCeti.GroupTheory.GroupExtension.Cohomology.Map

/-!
# Crossed-product cocycles from factor sets

A factor set `α` of `Aut_K(L)` with values in `Lˣ` is a crossed-product `2`-cocycle, so it has a
crossed product. The two have the same cohomology class.

Such a factor set can come from a factor set `α` of a group `G` with values in an abelian group `M`,
by transport along a homomorphism `q : Aut_K(L) →* G` and a homomorphism `f : M →* Lˣ` that is
equivariant along `q` (`TauCeti.FactorSet.mapAlong`). Up to cohomology, the cocycle then depends
only on the class of `α`.

For the Galois group `G` of an extension `L / F` with `F ⊆ K ⊆ L`, the map `q` can be the inclusion
of the Galois group over `K`. For a gerb with band `M = Hom(Λ, Lˣ)`, the map `f` can be the
evaluation at an element `λ : Λ` that is fixed by the Galois group over `K`.

## Main definitions

* `TauCeti.TwoCocycle.ofFactorSet`: a factor set with values in `Lˣ` as a crossed-product cocycle.

## Main results

* `TauCeti.TwoCocycle.cohomologyClass_ofFactorSet`: the cocycle of a factor set has its class.
* `TauCeti.TwoCocycle.cohomologous_ofFactorSet_mapAlong`: factor sets with the same class give
  cohomologous cocycles after transport.

## References

* J.-P. Serre, *Local Fields*, GTM 67 (1979), Chapters VII and X.
-/

public section

namespace TauCeti

namespace TwoCocycle

section Basic

variable {K L : Type*} [CommSemiring K] [CommRing L] [Algebra K L]

/-- A factor set of `Aut_K(L)` with values in `Lˣ`, as a crossed-product `2`-cocycle. -/
def ofFactorSet (α : FactorSet (L ≃ₐ[K] L) Lˣ) : TwoCocycle K L where
  toFun σ τ := α (σ, τ)
  isMulCocycle₂ := α.isMulCocycle₂

/-- The values of the cocycle of a factor set. -/
@[simp]
theorem ofFactorSet_toFun (α : FactorSet (L ≃ₐ[K] L) Lˣ) (σ τ : L ≃ₐ[K] L) :
    (ofFactorSet α).toFun σ τ = α (σ, τ) :=
  (rfl)

/-- The cocycle of a product of factor sets is the product of their cocycles. -/
@[simp]
theorem ofFactorSet_mul (α β : FactorSet (L ≃ₐ[K] L) Lˣ) :
    ofFactorSet (α * β) = ofFactorSet α * ofFactorSet β :=
  TwoCocycle.ext (funext₂ fun σ τ ↦ by simp)

/-- The cocycle of the trivial factor set is the trivial cocycle. -/
@[simp]
theorem ofFactorSet_trivial : ofFactorSet (FactorSet.trivial (L ≃ₐ[K] L) Lˣ) = 1 :=
  TwoCocycle.ext (funext₂ fun σ τ ↦ by simp)

end Basic

section Cohomology

variable {K L : Type} [CommSemiring K] [CommRing L] [Algebra K L]

/-- The cocycle of a factor set has the cohomology class of the factor set. -/
@[simp]
theorem cohomologyClass_ofFactorSet (α : FactorSet (L ≃ₐ[K] L) Lˣ) :
    (ofFactorSet α).cohomologyClass = α.cohomologyClass := by
  rw [cohomologyClass_def, FactorSet.cohomologyClass_def]
  congr 1
  ext σ τ
  rw [coe_toCocycles₂, FactorSet.coe_toCocycles₂]
  exact congrArg Additive.ofMul (ofFactorSet_toFun α σ τ)

/-- Factor sets with the same cohomology class give cohomologous cocycles after transport along a
pair `(q, f)`. -/
theorem cohomologous_ofFactorSet_mapAlong {G M : Type} [Group G] [CommGroup M]
    [MulDistribMulAction G M] {α β : FactorSet G M}
    (h : α.cohomologyClass = β.cohomologyClass) (q : (L ≃ₐ[K] L) →* G) (f : M →* Lˣ)
    (hf : ∀ σ m, f (q σ • m) = σ • f m) :
    (ofFactorSet (α.mapAlong q f hf)).Cohomologous (ofFactorSet (β.mapAlong q f hf)) := by
  rw [cohomologous_iff_cohomologyClass_eq, cohomologyClass_ofFactorSet,
    cohomologyClass_ofFactorSet, FactorSet.cohomologyClass_mapAlong,
    FactorSet.cohomologyClass_mapAlong, h]

end Cohomology

end TwoCocycle

end TauCeti
