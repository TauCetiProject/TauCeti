/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.Map
public import TauCeti.CategoryTheory.Groupoid.ActionCategory.TwistedConj

/-!
# Twisted conjugacy on the points of an affine group

Let `H` be a Hopf algebra over `R`, for instance the coordinate ring of an affine group `G`, and
let `σ` be an `R`-algebra endomorphism of a commutative `R`-algebra `A`. Post-composition with `σ`
is the endomorphism `AlgHom.mapValue σ` of the group `G(A) = WithConv (H →ₐ[R] A)` of `A`-valued
points. This file specializes twisted conjugacy to it. The set `AlgHom.TwistedConjClasses σ H` is
the quotient of `G(A)` by `b ∼ g * b * σ(g)⁻¹`, and `AlgHom.TwistedConjGroupoid σ H` is the
groupoid with the same objects `b` and with the elements `g` as arrows. Both are abbreviations, so
the general results in the namespaces `MonoidHom.TwistedConjClasses` and
`MonoidHom.TwistedConjGroupoid` apply to them.

For `A` the completed maximal unramified extension of a local field `R` and `σ` its Frobenius, the
set of classes is Kottwitz's set `B(G)`.

A morphism of affine groups `G' → G` over `R` is a bialgebra morphism `φ : H →ₐc[R] H'` of
coordinate rings. It acts on points by pre-composition, which commutes with `σ`, so it induces a
map on classes and a functor on groupoids, compatibly with identities and composites.

If `A' ⊆ A` is a subalgebra containing the elements of `A` which are periodic under `σ`, then
`G(A')` contains the periodic points of `G(A)` (`AlgHom.periodicPts_mapValue_subset`).

## Main definitions

* `AlgHom.TwistedConjClasses σ H`: the `σ`-conjugacy classes of the `A`-valued points.
* `AlgHom.TwistedConjGroupoid σ H`: the groupoid of `σ`-twisted conjugation of the points.
* `AlgHom.TwistedConjClasses.mapDomain σ φ`: the map on classes induced by `φ`.
* `AlgHom.TwistedConjGroupoid.mapDomain σ φ`: the functor on groupoids induced by `φ`.

## References

* R. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985).
* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  Definition III.2.1.
-/

public section

open CategoryTheory WithConv

namespace AlgHom

variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A] (σ : A →ₐ[R] A)
  {H H' H'' : Type*} [Semiring H] [HopfAlgebra R H] [Semiring H'] [HopfAlgebra R H']
  [Semiring H''] [HopfAlgebra R H'']

variable (H) in
/-- **The `σ`-conjugacy classes of the `A`-valued points** of a Hopf algebra `H` over `R`: the
quotient of the convolution group `WithConv (H →ₐ[R] A)` by the relation identifying `b` with
`g * b * (σ ∘ g)⁻¹`. -/
abbrev TwistedConjClasses : Type _ :=
  (mapValue (H := H) σ).TwistedConjClasses

variable (H) in
/-- **The groupoid of `σ`-twisted conjugation on the `A`-valued points** of a Hopf algebra `H`
over `R`. Its objects are the points, and an arrow `b ⟶ c` is a point `g` with
`g * b * (σ ∘ g)⁻¹ = c`. -/
abbrev TwistedConjGroupoid : Type _ :=
  (mapValue (H := H) σ).TwistedConjGroupoid

/-- Let `φ : A' →ₐ[R] A` be injective, and suppose that each periodic element of `A` under `σ` comes
from `A'`. Then each periodic `A`-valued point under `σ` comes from an `A'`-valued point. -/
theorem periodicPts_mapValue_subset {A' : Type*} [CommSemiring A'] [Algebra R A']
    {φ : A' →ₐ[R] A} (hφ : Function.Injective φ) (h : Function.periodicPts σ ⊆ Set.range φ) :
    Function.periodicPts (mapValue (H := H) σ) ⊆ Set.range (mapValue φ) := by
  rintro f ⟨n, hn, hf⟩
  have heval (x : H) : Function.Semiconj (fun g : WithConv (H →ₐ[R] A) ↦ g.ofConv x)
      (mapValue σ) σ := fun g ↦ by simp
  exact (mem_mrange_mapValue_iff hφ).mpr fun x ↦ h ⟨n, hn, hf.map (heval x)⟩

namespace TwistedConjClasses

/-- The `σ`-conjugacy classes of the points of a commutative affine group form a commutative group.
This is `MonoidHom.TwistedConjClasses.instCommGroup`, which is not found by unification over rings
with several paths to their ring structure, such as completions. -/
noncomputable instance [Coalgebra.IsCocomm R H] : CommGroup (σ.TwistedConjClasses H) :=
  inferInstance

/-- The map on `σ`-conjugacy classes of points induced by a morphism `φ : H →ₐc[R] H'` of
coordinate rings, that is, by a morphism of affine groups from that of `H'` to that of `H`. -/
noncomputable def mapDomain (φ : H →ₐc[R] H') :
    σ.TwistedConjClasses H' → σ.TwistedConjClasses H :=
  MonoidHom.TwistedConjClasses.map (BialgHom.mapDomain φ) (BialgHom.mapValue_mapDomain φ σ)

/-- The induced map sends the class of a point `b` to the class of `b ∘ φ`. -/
@[simp]
theorem mapDomain_mk (φ : H →ₐc[R] H') (b : WithConv (H' →ₐ[R] A)) :
    mapDomain σ φ (.mk _ b) = .mk (mapValue σ) (BialgHom.mapDomain φ b) :=
  MonoidHom.TwistedConjClasses.map_mk _ (BialgHom.mapValue_mapDomain φ σ) b

/-- The identity of the coordinate ring induces the identity on classes. -/
@[simp]
theorem mapDomain_id : mapDomain σ (BialgHom.id R H) = id := by
  refine (MonoidHom.TwistedConjClasses.mk_surjective _).injective_comp_right (funext fun b ↦ ?_)
  simp

/-- The map induced by a composite of morphisms of coordinate rings is the composite of the
induced maps, in the opposite order. -/
theorem mapDomain_comp (ψ : H' →ₐc[R] H'') (φ : H →ₐc[R] H') :
    mapDomain σ (ψ.comp φ) = mapDomain σ φ ∘ mapDomain σ ψ := by
  refine (MonoidHom.TwistedConjClasses.mk_surjective _).injective_comp_right (funext fun b ↦ ?_)
  simp only [Function.comp_apply, mapDomain_mk, BialgHom.mapDomain_comp, MonoidHom.comp_apply]

end TwistedConjClasses

namespace TwistedConjGroupoid

open MonoidHom.TwistedConjGroupoid

/-- The functor on the groupoids of `σ`-twisted conjugation of points induced by a morphism
`φ : H →ₐc[R] H'` of coordinate rings, that is, by a morphism of affine groups from that of `H'`
to that of `H`. -/
noncomputable def mapDomain (φ : H →ₐc[R] H') :
    σ.TwistedConjGroupoid H' ⥤ σ.TwistedConjGroupoid H :=
  map (BialgHom.mapDomain φ) (BialgHom.mapValue_mapDomain φ σ)

/-- The induced functor sends the object `b` to `b ∘ φ`. -/
@[simp]
theorem mapDomain_obj_objEquiv (φ : H →ₐc[R] H') (b : WithConv (H' →ₐ[R] A)) :
    (mapDomain σ φ).obj (objEquiv _ b) = objEquiv (mapValue σ) (BialgHom.mapDomain φ b) :=
  map_obj_objEquiv _ (BialgHom.mapValue_mapDomain φ σ) b

/-- The induced functor sends the conjugator `g` to `g ∘ φ`. -/
@[simp]
theorem conjugator_mapDomain (φ : H →ₐc[R] H') {a b : σ.TwistedConjGroupoid H'} (f : a ⟶ b) :
    conjugator ((mapDomain σ φ).map f) = BialgHom.mapDomain φ (conjugator f) :=
  conjugator_map _ (BialgHom.mapValue_mapDomain φ σ) f

/-- The identity of the coordinate ring induces the identity functor. -/
@[simp]
theorem mapDomain_id : mapDomain σ (BialgHom.id R H) = 𝟭 (σ.TwistedConjGroupoid H) :=
  (map_congr BialgHom.mapDomain_id _ (by simp)).trans (map_id _)

/-- The functor induced by a composite of morphisms of coordinate rings is the composite of the
induced functors, in the opposite order. -/
theorem mapDomain_comp (ψ : H' →ₐc[R] H'') (φ : H →ₐc[R] H') :
    mapDomain σ (ψ.comp φ) = mapDomain σ ψ ⋙ mapDomain σ φ :=
  (map_congr (BialgHom.mapDomain_comp ψ φ) (BialgHom.mapValue_mapDomain (ψ.comp φ) σ)
    (by rw [← BialgHom.mapDomain_comp, BialgHom.mapValue_mapDomain])).trans
    (map_comp _ _ _ _ _).symm

/-- A surjective morphism of coordinate rings, that is, the inclusion of a closed subgroup, induces
a faithful functor. -/
theorem faithful_mapDomain {φ : H →ₐc[R] H'} (hφ : Function.Surjective φ) :
    (mapDomain σ φ).Faithful :=
  faithful_map _ _ (BialgHom.mapDomain_injective_of_surjective φ hφ)

end TwistedConjGroupoid

end AlgHom
