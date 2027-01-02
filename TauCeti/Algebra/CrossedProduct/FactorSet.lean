/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.CrossedProduct.Cohomology
public import TauCeti.GroupTheory.GroupExtension.Cohomology.Comap
public import TauCeti.GroupTheory.GroupExtension.Cohomology.Map

/-!
# Crossed-product cocycles from factor sets

A factor set `α` of `Aut_K(L)` with values in `Lˣ` is a crossed-product `2`-cocycle, so it has a
crossed product. The two have the same cohomology class.

To get such a factor set from a factor set `α` of a group `G` with values in an abelian group `M`,
take a homomorphism `q : G' →* G` and a homomorphism `f : M →* N` that is equivariant along `q`.
Then `(g, h) ↦ f (α (q g, q h))` is a factor set of `G'` with values in `N`. Its class is the image
of the class of `α` under restriction along `q` and pushforward along `f`.

For the Galois group `G` of an extension `L / F` with `F ⊆ K ⊆ L`, the map `q` can be the inclusion
of the Galois group over `K`. For a gerb with band `M = Hom(Λ, Lˣ)`, the map `f` can be the
evaluation at an element `λ : Λ` that is fixed by the Galois group over `K`.

## Main definitions

* `TauCeti.FactorSet.mapAlong`: the factor set `(g, h) ↦ f (α (q g, q h))`.
* `TauCeti.TwoCocycle.ofFactorSet`: a factor set with values in `Lˣ` as a crossed-product cocycle.

## Main results

* `TauCeti.FactorSet.cohomologyClass_mapAlong`: the class of `α.mapAlong q f hf` is the image of the
  class of `α`.
* `TauCeti.TwoCocycle.cohomologyClass_ofFactorSet`: the cocycle of a factor set has its class.
* `TauCeti.TwoCocycle.cohomologous_ofFactorSet_mapAlong`: factor sets with the same class give
  cohomologous cocycles after transport.

## References

* J.-P. Serre, *Local Fields*, GTM 67 (1979), Chapters VII and X.
-/

public section

open groupCohomology

namespace TauCeti

namespace FactorSet

section Basic

variable {G G' M N : Type*} [Group G] [Group G'] [CommGroup M] [CommGroup N]
  [MulDistribMulAction G M] [MulDistribMulAction G' N]

/-- The factor set `(g, h) ↦ f (α (q g, q h))`, for a homomorphism `q` to the group of `α` and a
homomorphism `f` on its values that is equivariant along `q`. -/
def mapAlong (α : FactorSet G M) (q : G' →* G) (f : M →* N)
    (hf : ∀ g m, f (q g • m) = g • f m) : FactorSet G' N where
  toFun p := f (α (q p.1, q p.2))
  isMulCocycle₂' g h j := by
    have e := congrArg f (α.isMulCocycle₂ (q g) (q h) (q j))
    simpa only [map_mul, hf] using e
  map_one_one' := by simp

/-- The values of the transported factor set. -/
@[simp]
theorem mapAlong_apply (α : FactorSet G M) (q : G' →* G) (f : M →* N)
    (hf : ∀ g m, f (q g • m) = g • f m) (p : G' × G') :
    α.mapAlong q f hf p = f (α (q p.1, q p.2)) :=
  (rfl)

/-- Transport takes a product of factor sets to the product of the transports. -/
@[simp]
theorem mapAlong_mul (α β : FactorSet G M) (q : G' →* G) (f : M →* N)
    (hf : ∀ g m, f (q g • m) = g • f m) :
    (α * β).mapAlong q f hf = α.mapAlong q f hf * β.mapAlong q f hf :=
  FactorSet.ext fun p ↦ by simp

/-- Transport takes the trivial factor set to the trivial factor set. -/
@[simp]
theorem mapAlong_trivial (q : G' →* G) (f : M →* N) (hf : ∀ g m, f (q g • m) = g • f m) :
    (FactorSet.trivial G M).mapAlong q f hf = FactorSet.trivial G' N :=
  FactorSet.ext fun p ↦ by simp

end Basic

variable {G G' M N : Type} [Group G] [Group G'] [CommGroup M] [CommGroup N]
  [MulDistribMulAction G M] [MulDistribMulAction G' N]

/-- **The class of the transport of a factor set** is the image of its class under the map
`H²(G, M) → H²(G', N)` given by `q` and `f`. -/
theorem cohomologyClass_mapAlong (α : FactorSet G M) (q : G' →* G) (f : M →* N)
    (hf : ∀ g m, f (q g • m) = g • f m) :
    (α.mapAlong q f hf).cohomologyClass =
      groupCohomology.map q (Rep.mapOfMulDistribMulAction q f hf) 2 α.cohomologyClass := by
  let : MulDistribMulAction G' M := MulDistribMulAction.compHom M q
  let f' : M →*[G'] N := { f with map_smul' := hf }
  have h : α.mapAlong q f hf = (α.comap q fun _ _ ↦ rfl).map f' :=
    FactorSet.ext fun p ↦ by
      rw [mapAlong_apply, map_apply, comap_apply]
      rfl
  rw [h, cohomologyClass_map, cohomologyClass_comap, ← ModuleCat.comp_apply,
    ← groupCohomology.map_comp]
  refine congrArg (fun φ ↦ (groupCohomology.map q φ 2).hom α.cohomologyClass) (Rep.hom_ext ?_)
  ext x
  refine Eq.trans ?_ (Rep.mapOfMulDistribMulAction_hom_apply q f hf x).symm
  change f'.toRepHom.hom ((Rep.resOfMulDistribMulActionHom q fun _ _ ↦ rfl).hom x) = _
  refine (congrArg (fun y ↦ f'.toRepHom.hom y)
    (Rep.resOfMulDistribMulActionHom_hom_apply q (fun _ _ ↦ rfl)
      (show Additive M from x))).trans ?_
  exact MulDistribMulActionHom.toRepHom_hom_apply f' (show Additive M from x)

end FactorSet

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
