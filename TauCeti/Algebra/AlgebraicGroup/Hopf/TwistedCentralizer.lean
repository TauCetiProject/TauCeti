/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import TauCeti.Algebra.AlgebraicGroup.Hopf.InnerTwist
public import TauCeti.Algebra.AlgebraicGroup.Hopf.Map
public import TauCeti.RingTheory.TensorProduct.Maps

/-!
# The twisted centralizer of a point of an affine group

Let `H` be a Hopf algebra over `R`, for instance the coordinate ring of an affine group `G`, let
`σ` be an `R`-algebra endomorphism of a commutative `R`-algebra `L`, and let `b` be an `L`-valued
point of `H`. The *twisted centralizer* of `b` is the subgroup of the points `g` of `G(L)` with
`g * b = b * σ(g)`. It is the fixed subgroup of the inner twist `g ↦ b * σ(g) * b⁻¹` of `σ`.

For an abstract group with a family of endomorphisms and a family of elements, this notion is
`TauCeti.twistedCentralizer`. The group here is its case of one endomorphism and one element, by
`MonoidHom.twistedCentralizer_const_eq_fixedSubgroup`. The form as a fixed subgroup is used because
the maps and conjugations below are `MonoidHom.fixedSubgroupMap` and
`MonoidHom.fixedSubgroupConjEquiv`.

It is the value at `R` of a functor. A commutative `R`-algebra `A` has the coefficient ring
`A ⊗[R] L`, on which the endomorphism acts as `id ⊗ σ`, and `b` gives a point of this ring through
the right tensor factor. The functor

```text
J_b : CommAlgCat R ⥤ GrpCat,    A ↦ {g ∈ G(A ⊗[R] L) | g * b = b * σ(g)}
```

is `AlgHom.twistedCentralizerFunctor σ b`. For `L` the completed maximal unramified extension of a
local field `R` and `σ` its Frobenius, this is the functor of points of the `σ`-centralizer `J_b`.
If `R` and `L` are fields and the elements fixed by `σ` lie in `R`, the functor is represented by an
affine group over `R` (`TauCeti.CommHopfAlgCat.twistedCentralizer`).

If `c = g * b * σ(g)⁻¹`, conjugation by the image of `g` in `G(A ⊗[R] L)` is an isomorphism from
`J_b` to `J_c`. These isomorphisms are compatible with products and inverses of the elements `g`.

The file `TauCeti.Algebra.AlgebraicGroup.Hopf.NormCentralizer` uses the groups
`AlgHom.twistedCentralizerBaseChange σ A b` when `L` is a finite étale torsor under a cyclic group
with generator `σ`. For an `L`-algebra `A`, the isomorphism
`TauCeti.HopfAlgebra.twistedCentralizerBaseChangeEquivCentralizer` identifies the group with the
centralizer in `G(A)` of the Frobenius norm of `b`.

## Main definitions

* `AlgHom.twistedCentralizer σ b`: the subgroup of the points `g` with `g * b = b * σ(g)`.
* `AlgHom.twistedCentralizerCongr`: conjugation by `g`, from the twisted centralizer of `b` to that
  of `g * b * σ(g)⁻¹`.
* `AlgHom.pointsEquivTwistedCentralizerOne`: if `A` is the ring of elements of `B` fixed by `σ`, the
  isomorphism of `G(A)` with the twisted centralizer of `1` in `G(B)`.
* `AlgHom.twistedCentralizerBaseChange σ A b`: the twisted centralizer of `b` with coefficients in
  `A`, a subgroup of the points with values in `A ⊗[R] L`.
* `AlgHom.twistedCentralizerFunctor σ b`: the group-valued functor `J_b`.
* `AlgHom.twistedCentralizerFunctorIso`: the isomorphism of functors for a change of `b`.
* `AlgHom.twistedCentralizerMapDomain`, `AlgHom.twistedCentralizerBaseChangeMapDomain` and
  `AlgHom.twistedCentralizerFunctorMapDomain`: the homomorphism from the twisted centralizer of `b`
  to that of `b'` for a homomorphism `G → G'` which maps `b` to `b'`, for a fixed value algebra,
  with coefficients in `A`, and as a morphism of functors `J_b → J_{b'}`.
* `AlgHom.twistedCentralizerBaseChangeSelfEquiv`: the value `J_b(R)` is the twisted centralizer
  of `b` in `G(L)`.

## Main results

* `AlgHom.twistedCentralizerBaseChange_eq_fixedSubgroup`: the twisted centralizer with coefficients
  in `A` is the fixed subgroup of the inner twist `AlgHom.innerTwist`, whose functoriality in the
  value algebra and in the coefficients is `AlgHom.mapValue_map_comp_innerTwist`.
* `AlgHom.twistedCentralizer_one`: for `b = 1` the twisted centralizer is the group of points fixed
  by `σ`.
* `AlgHom.twistedCentralizer_id`: for `σ = id` it is the centralizer of `b`, hence the whole group
  of points when also `b = 1` (`AlgHom.twistedCentralizer_id_one`).
* `AlgHom.mapDomain_mem_twistedCentralizer_iff`: if `G → G'` is injective on points, for instance a
  closed immersion, the twisted centralizer of `b` is the preimage of that of the image of `b`.
* `AlgHom.twistedCentralizerFunctor_naturality`: naturality of homomorphisms to the functor `J_b`
  can be checked on the underlying points.
* `AlgHom.twistedCentralizerFunctorIso_one` and `AlgHom.twistedCentralizerFunctorIso_mul`: the
  change of representative is compatible with the identity and with products.

## References

* R. Kottwitz, *Isocrystals with additional structure II*, Compositio Math. 109 (1997), §§3.3, 4.3.
* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, §III.4.
-/

public section

open CategoryTheory TauCeti WithConv
open scoped TensorProduct

namespace AlgHom

section Points

variable {R H A : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H]
  [CommSemiring A] [Algebra R A]

/-- The **twisted centralizer** of a point `b : H →ₐ[R] A` for an endomorphism `σ` of the value
algebra: the subgroup of the points `g` with `g * b = b * σ(g)`
(`AlgHom.mem_twistedCentralizer_iff`), that is, the fixed subgroup of the inner twist
`g ↦ b * σ(g) * b⁻¹`. By `MonoidHom.twistedCentralizer_const_eq_fixedSubgroup` it is the group
`TauCeti.twistedCentralizer` for the endomorphism `mapValue σ` and the element `b`.

The lemma `AlgHom.twistedCentralizer_eq_fixedSubgroup` gives access to the results on fixed
subgroups. -/
noncomputable def twistedCentralizer (σ : A →ₐ[R] A) (b : WithConv (H →ₐ[R] A)) :
    Subgroup (WithConv (H →ₐ[R] A)) :=
  fixedSubgroup ((MulAut.conj b : WithConv (H →ₐ[R] A) →* WithConv (H →ₐ[R] A)).comp
    (mapValue σ))

/-- The twisted centralizer of `b` is the fixed subgroup of the inner twist `g ↦ b * σ(g) * b⁻¹`. -/
theorem twistedCentralizer_eq_fixedSubgroup (σ : A →ₐ[R] A) (b : WithConv (H →ₐ[R] A)) :
    twistedCentralizer σ b =
      fixedSubgroup ((MulAut.conj b : WithConv (H →ₐ[R] A) →* WithConv (H →ₐ[R] A)).comp
        (mapValue σ)) :=
  (rfl)

/-- A point `g` lies in the twisted centralizer of `b` exactly when `g * b = b * σ(g)`. -/
@[simp]
theorem mem_twistedCentralizer_iff {σ : A →ₐ[R] A} {b g : WithConv (H →ₐ[R] A)} :
    g ∈ twistedCentralizer σ b ↔ g * b = b * mapValue σ g :=
  -- The group is given explicitly, for the reason stated in `twistedCentralizerCongr`.
  (MonoidHom.mem_fixedSubgroup_conj_comp_iff_mul_eq_mul (G := WithConv (H →ₐ[R] A))
    (mapValue σ) b g).trans eq_comm

/-- The twisted centralizer of the identity is the group of points fixed by `σ`. -/
theorem twistedCentralizer_one (σ : A →ₐ[R] A) :
    twistedCentralizer σ (1 : WithConv (H →ₐ[R] A)) = fixedSubgroup (mapValue σ) :=
  MonoidHom.fixedSubgroup_conj_one_comp (G := WithConv (H →ₐ[R] A)) (mapValue σ)

section FixedPoints

variable {B : Type*} [CommSemiring B] [Algebra R B] {φ : A →ₐ[R] B} {σ : B →ₐ[R] B}

/-- **Points of the fixed ring.** If an injective `φ : A → B` maps onto the elements of `B` fixed by
`σ`, then extension of scalars along `φ` is an isomorphism from `G(A)` to the twisted centralizer of
`1` in `G(B)`. -/
noncomputable def pointsEquivTwistedCentralizerOne (hφ : Function.Injective φ)
    (hσ : {x | σ x = x} = Set.range φ) :
    WithConv (H →ₐ[R] A) ≃* twistedCentralizer σ (1 : WithConv (H →ₐ[R] B)) :=
  (pointsEquivFixedSubgroup hφ hσ).trans (MulEquiv.subgroupCongr (twistedCentralizer_one σ).symm)

/-- The element of the twisted centralizer of `1` corresponding to a point of `G(A)` is its
extension of scalars. -/
@[simp]
theorem coe_pointsEquivTwistedCentralizerOne_apply (hφ : Function.Injective φ)
    (hσ : {x | σ x = x} = Set.range φ) (x : WithConv (H →ₐ[R] A)) :
    (pointsEquivTwistedCentralizerOne hφ hσ x : WithConv (H →ₐ[R] B)) = mapValue φ x := by
  rw [pointsEquivTwistedCentralizerOne, MulEquiv.trans_apply, MulEquiv.subgroupCongr_apply,
    coe_pointsEquivFixedSubgroup_apply]

/-- The point of `G(A)` corresponding to an element of the twisted centralizer of `1` extends to
that element. This is a `simp↓` lemma so that it fires before `simp` unfolds `mapValue` with
`mapValue_apply`. -/
@[simp↓]
theorem mapValue_pointsEquivTwistedCentralizerOne_symm (hφ : Function.Injective φ)
    (hσ : {x | σ x = x} = Set.range φ)
    (x : twistedCentralizer σ (1 : WithConv (H →ₐ[R] B))) :
    mapValue φ ((pointsEquivTwistedCentralizerOne hφ hσ).symm x) = x := by
  rw [← coe_pointsEquivTwistedCentralizerOne_apply hφ hσ, MulEquiv.apply_symm_apply]

end FixedPoints

/-- For the identity endomorphism, the twisted centralizer of `b` is the centralizer of `b`. -/
theorem twistedCentralizer_id (b : WithConv (H →ₐ[R] A)) :
    twistedCentralizer (AlgHom.id R A) b = Subgroup.centralizer {b} := by
  rw [twistedCentralizer_eq_fixedSubgroup, ← MonoidHom.fixedSubgroup_conj_comp_id b, ← mapValue_id]

/-- For the identity endomorphism, the twisted centralizer of the identity is the whole group of
points. -/
theorem twistedCentralizer_id_one :
    twistedCentralizer (AlgHom.id R A) (1 : WithConv (H →ₐ[R] A)) = ⊤ := by
  rw [twistedCentralizer_one, mapValue_id, fixedSubgroup_eq_top_iff]

section MapDomain

variable {H' : Type*} [Semiring H'] [HopfAlgebra R H'] (σ : A →ₐ[R] A)
  {b : WithConv (H →ₐ[R] A)}

/-- Let `f` be the morphism of coordinate rings of a homomorphism `G → G'` which is injective on
points with values in `A`. A point of `G` lies in the twisted centralizer of `b` if and only if its
image in `G'` lies in the twisted centralizer of the image of `b`. For a closed immersion the
hypothesis is `BialgHom.mapDomain_injective_of_surjective`. -/
theorem mapDomain_mem_twistedCentralizer_iff {f : H' →ₐc[R] H}
    (hf : Function.Injective (BialgHom.mapDomain (A := A) f)) {g : WithConv (H →ₐ[R] A)} :
    BialgHom.mapDomain f g ∈ twistedCentralizer σ (BialgHom.mapDomain f b) ↔
      g ∈ twistedCentralizer σ b := by
  simp only [mem_twistedCentralizer_iff, ← BialgHom.mapDomain_mapValue_apply, ← map_mul, hf.eq_iff]

variable {b' : WithConv (H' →ₐ[R] A)}

/-- **Functoriality of the twisted centralizer in the group.** Let `f` be the morphism of coordinate
rings of a homomorphism `G → G'` which maps `b` to `b'`. This is the induced homomorphism from the
twisted centralizer of `b` to that of `b'`. -/
noncomputable def twistedCentralizerMapDomain (f : H' →ₐc[R] H) (h : BialgHom.mapDomain f b = b') :
    twistedCentralizer σ b →* twistedCentralizer σ b' :=
  (BialgHom.mapDomain f).fixedSubgroupMap <| by
    subst h
    exact MonoidHom.comp_conj_comp_of_comp_eq _ (BialgHom.mapValue_mapDomain f σ) b

/-- The induced homomorphism of twisted centralizers is the restriction of the homomorphism of
points. -/
@[simp]
theorem coe_twistedCentralizerMapDomain_apply (f : H' →ₐc[R] H) (h : BialgHom.mapDomain f b = b')
    (g : twistedCentralizer σ b) :
    (twistedCentralizerMapDomain σ f h g : WithConv (H' →ₐ[R] A)) =
      BialgHom.mapDomain f (g : WithConv (H →ₐ[R] A)) :=
  MonoidHom.coe_fixedSubgroupMap_apply _ _ g

/-- A homomorphism `G → G'`, given by the morphism `f` of coordinate rings, maps the twisted
centralizer of `b` into that of the image of `b`. -/
theorem mapDomain_mem_twistedCentralizer (f : H' →ₐc[R] H) {g : WithConv (H →ₐ[R] A)}
    (hg : g ∈ twistedCentralizer σ b) :
    BialgHom.mapDomain f g ∈ twistedCentralizer σ (BialgHom.mapDomain f b) := by
  simpa only [coe_twistedCentralizerMapDomain_apply] using
    (twistedCentralizerMapDomain σ f rfl ⟨g, hg⟩).property

/-- The identity of `G` induces the identity of the twisted centralizer. -/
@[simp]
theorem twistedCentralizerMapDomain_id (h : BialgHom.mapDomain (.id R H) b = b) :
    twistedCentralizerMapDomain σ (.id R H) h = .id _ :=
  MonoidHom.ext fun g ↦ Subtype.ext <| by
    simp only [coe_twistedCentralizerMapDomain_apply, BialgHom.mapDomain_id, MonoidHom.id_apply]

/-- The homomorphism of twisted centralizers induced by a composite `G → G' → G''` is the composite
of the induced homomorphisms. -/
theorem twistedCentralizerMapDomain_comp {H'' : Type*} [Semiring H''] [HopfAlgebra R H'']
    (f : H' →ₐc[R] H) (f' : H'' →ₐc[R] H') {b'' : WithConv (H'' →ₐ[R] A)}
    (h : BialgHom.mapDomain f b = b') (h' : BialgHom.mapDomain f' b' = b'')
    (h'' : BialgHom.mapDomain (f.comp f') b = b'') :
    twistedCentralizerMapDomain σ (f.comp f') h'' =
      (twistedCentralizerMapDomain σ f' h').comp (twistedCentralizerMapDomain σ f h) :=
  MonoidHom.ext fun g ↦ Subtype.ext <| by
    simp only [MonoidHom.comp_apply, coe_twistedCentralizerMapDomain_apply,
      BialgHom.mapDomain_comp]

end MapDomain

/-- If `c = g * b * σ(g)⁻¹`, conjugation by `g` is an isomorphism from the twisted centralizer of
`b` to that of `c`. -/
noncomputable def twistedCentralizerCongr (σ : A →ₐ[R] A) {b c : WithConv (H →ₐ[R] A)}
    (g : WithConv (H →ₐ[R] A)) (h : g * b * (mapValue σ g)⁻¹ = c) :
    twistedCentralizer σ b ≃* twistedCentralizer σ c :=
  -- The group is given explicitly: `G` cannot be found quickly from the convolution structure of
  -- `mapValue σ`.
  (MulEquiv.subgroupCongr (twistedCentralizer_eq_fixedSubgroup σ b)).trans <|
    (MonoidHom.fixedSubgroupConjEquiv (G := WithConv (H →ₐ[R] A)) (mapValue σ) b g).trans <|
      MulEquiv.subgroupCongr <|
        (twistedCentralizer_eq_fixedSubgroup σ (g * b * (mapValue σ g)⁻¹)).symm.trans
          (congrArg (twistedCentralizer σ) h)

/-- The change of representative conjugates by `g`. -/
@[simp]
theorem coe_twistedCentralizerCongr_apply (σ : A →ₐ[R] A) {b c : WithConv (H →ₐ[R] A)}
    (g : WithConv (H →ₐ[R] A)) (h : g * b * (mapValue σ g)⁻¹ = c) (x : twistedCentralizer σ b) :
    (twistedCentralizerCongr σ g h x : WithConv (H →ₐ[R] A)) = g * x * g⁻¹ := by
  rw [twistedCentralizerCongr, MulEquiv.trans_apply, MulEquiv.trans_apply,
    MulEquiv.subgroupCongr_apply, MonoidHom.coe_fixedSubgroupConjEquiv_apply,
    MulEquiv.subgroupCongr_apply]

/-- The inverse change of representative conjugates by `g⁻¹`. -/
@[simp]
theorem coe_twistedCentralizerCongr_symm_apply (σ : A →ₐ[R] A) {b c : WithConv (H →ₐ[R] A)}
    (g : WithConv (H →ₐ[R] A)) (h : g * b * (mapValue σ g)⁻¹ = c) (x : twistedCentralizer σ c) :
    ((twistedCentralizerCongr σ g h).symm x : WithConv (H →ₐ[R] A)) = g⁻¹ * x * g := by
  rw [twistedCentralizerCongr, MulEquiv.symm_trans_apply, MulEquiv.symm_trans_apply,
    MulEquiv.subgroupCongr_symm_apply, MonoidHom.coe_fixedSubgroupConjEquiv_symm_apply,
    MulEquiv.subgroupCongr_symm_apply]

/-- The change of representative by `g' * g` is the change by `g` followed by the change by `g'`. -/
theorem twistedCentralizerCongr_mul_apply (σ : A →ₐ[R] A) {b c d : WithConv (H →ₐ[R] A)}
    (g g' : WithConv (H →ₐ[R] A)) (h : g * b * (mapValue σ g)⁻¹ = c)
    (h' : g' * c * (mapValue σ g')⁻¹ = d) (h'' : g' * g * b * (mapValue σ (g' * g))⁻¹ = d)
    (x : twistedCentralizer σ b) :
    twistedCentralizerCongr σ (g' * g) h'' x =
      twistedCentralizerCongr σ g' h' (twistedCentralizerCongr σ g h x) := by
  refine Subtype.ext ?_
  rw [coe_twistedCentralizerCongr_apply, coe_twistedCentralizerCongr_apply,
    coe_twistedCentralizerCongr_apply]
  have hx := MonoidHom.coe_fixedSubgroupConjEquiv_mul_apply (G := WithConv (H →ₐ[R] A))
    (mapValue σ) b g g' (MulEquiv.subgroupCongr (twistedCentralizer_eq_fixedSubgroup σ b) x)
  simpa only [MonoidHom.coe_fixedSubgroupConjEquiv_apply, MulEquiv.subgroupCongr_apply] using hx

end Points

section BaseChange

variable {R H L : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H] [CommSemiring L]
  [Algebra R L] (σ : L →ₐ[R] L)
  {A B C : Type*} [CommSemiring A] [Algebra R A] [CommSemiring B] [Algebra R B]
  [CommSemiring C] [Algebra R C]

/-- A map of the left tensor factor fixes the points that come from the right tensor factor. -/
private theorem mapValue_map_id_includeRight (φ : A →ₐ[R] B) (b : WithConv (H →ₐ[R] L)) :
    mapValue (Algebra.TensorProduct.map φ (AlgHom.id R L))
        (mapValue (Algebra.TensorProduct.includeRight : L →ₐ[R] A ⊗[R] L) b) =
      mapValue (Algebra.TensorProduct.includeRight : L →ₐ[R] B ⊗[R] L) b := by
  rw [mapValue_mapValue, Algebra.TensorProduct.map_comp_includeRight, AlgHom.comp_id]

variable (A) in
/-- The twisted centralizer of `b` with coefficients in `A`: the subgroup of the points `g` with
values in `A ⊗[R] L` such that `g * b = b * (id ⊗ σ)(g)`, where `b` is read in `A ⊗[R] L` through
the right tensor factor. -/
noncomputable def twistedCentralizerBaseChange (b : WithConv (H →ₐ[R] L)) :
    Subgroup (WithConv (H →ₐ[R] A ⊗[R] L)) :=
  twistedCentralizer (Algebra.TensorProduct.map (AlgHom.id R A) σ)
    (mapValue (Algebra.TensorProduct.includeRight : L →ₐ[R] A ⊗[R] L) b)

variable (A) in
/-- The twisted centralizer with coefficients in `A` is the twisted centralizer of the image of `b`
for the endomorphism `id ⊗ σ` of `A ⊗[R] L`. -/
theorem twistedCentralizerBaseChange_def (b : WithConv (H →ₐ[R] L)) :
    twistedCentralizerBaseChange σ A b =
      twistedCentralizer (Algebra.TensorProduct.map (AlgHom.id R A) σ)
        (mapValue (Algebra.TensorProduct.includeRight : L →ₐ[R] A ⊗[R] L) b) :=
  (rfl)

/-- Membership in the twisted centralizer with coefficients in `A` is `g * b = b * (id ⊗ σ)(g)`. -/
@[simp]
theorem mem_twistedCentralizerBaseChange_iff {b : WithConv (H →ₐ[R] L)}
    {g : WithConv (H →ₐ[R] A ⊗[R] L)} :
    g ∈ twistedCentralizerBaseChange σ A b ↔
      g * mapValue (Algebra.TensorProduct.includeRight : L →ₐ[R] A ⊗[R] L) b =
        mapValue (Algebra.TensorProduct.includeRight : L →ₐ[R] A ⊗[R] L) b *
          mapValue (Algebra.TensorProduct.map (AlgHom.id R A) σ) g :=
  mem_twistedCentralizer_iff

/-- For `σ = id`, the twisted centralizer with coefficients in `A` is the centralizer of the image
of `b` in the points with values in `A ⊗[R] L`. -/
theorem twistedCentralizerBaseChange_id (b : WithConv (H →ₐ[R] L)) :
    twistedCentralizerBaseChange (AlgHom.id R L) A b =
      Subgroup.centralizer
        {mapValue (Algebra.TensorProduct.includeRight : L →ₐ[R] A ⊗[R] L) b} := by
  rw [twistedCentralizerBaseChange, Algebra.TensorProduct.map_id, twistedCentralizer_id]

variable (H A) in
/-- For `b = 1`, the twisted centralizer with coefficients in `A` is the group of points fixed by
`id ⊗ σ`. -/
theorem twistedCentralizerBaseChange_one :
    twistedCentralizerBaseChange σ A (1 : WithConv (H →ₐ[R] L)) =
      fixedSubgroup (mapValue (H := H) (Algebra.TensorProduct.map (AlgHom.id R A) σ)) := by
  rw [twistedCentralizerBaseChange, map_one, twistedCentralizer_one]

variable (R H L A) in
/-- For `σ = id` and `b = 1`, the twisted centralizer with coefficients in `A` is the whole group
of points with values in `A ⊗[R] L`. -/
theorem twistedCentralizerBaseChange_id_one :
    twistedCentralizerBaseChange (AlgHom.id R L) A (1 : WithConv (H →ₐ[R] L)) = ⊤ := by
  rw [twistedCentralizerBaseChange_one, Algebra.TensorProduct.map_id, mapValue_id,
    fixedSubgroup_eq_top_iff]

/-- The twisted centralizer with coefficients in `A` is the fixed subgroup of the inner twist
`AlgHom.innerTwist` of `σ` by `b`. -/
theorem twistedCentralizerBaseChange_eq_fixedSubgroup (σ : L →ₐ[R] L)
    (b : WithConv (H →ₐ[R] L)) :
    twistedCentralizerBaseChange σ A b = fixedSubgroup (σ.innerTwist A b) := by
  rw [twistedCentralizerBaseChange_def, twistedCentralizer_eq_fixedSubgroup, innerTwist_def]

/-- If `ψ : L → L'` intertwines `σ` and `σ'`, then `φ ⊗ ψ` maps the twisted centralizer of `b`
into that of the image of `b`. -/
theorem mapValue_map_mem_twistedCentralizerBaseChange {L' : Type*} [CommSemiring L']
    [Algebra R L'] {σ' : L' →ₐ[R] L'} {ψ : L →ₐ[R] L'} (hψ : ψ.comp σ = σ'.comp ψ)
    (φ : A →ₐ[R] B) {b : WithConv (H →ₐ[R] L)} {g : WithConv (H →ₐ[R] A ⊗[R] L)}
    (hg : g ∈ twistedCentralizerBaseChange σ A b) :
    mapValue (Algebra.TensorProduct.map φ ψ) g ∈
      twistedCentralizerBaseChange σ' B (mapValue ψ b) := by
  rw [twistedCentralizerBaseChange_eq_fixedSubgroup] at hg ⊢
  simpa only [MonoidHom.coe_fixedSubgroupMap_apply] using
    (MonoidHom.fixedSubgroupMap _ (mapValue_map_comp_innerTwist φ hψ b) ⟨g, hg⟩).property

section MapDomain

variable {H' : Type*} [Semiring H'] [HopfAlgebra R H'] {b : WithConv (H →ₐ[R] L)}

/-- A homomorphism `G → G'`, given by the morphism `f` of coordinate rings, maps the twisted
centralizer of `b` with coefficients in `A` into that of the image of `b`. -/
theorem mapDomain_mem_twistedCentralizerBaseChange (f : H' →ₐc[R] H)
    {g : WithConv (H →ₐ[R] A ⊗[R] L)} (hg : g ∈ twistedCentralizerBaseChange σ A b) :
    BialgHom.mapDomain f g ∈ twistedCentralizerBaseChange σ A (BialgHom.mapDomain f b) := by
  rw [twistedCentralizerBaseChange_def] at hg ⊢
  rw [← BialgHom.mapDomain_mapValue_apply]
  exact mapDomain_mem_twistedCentralizer _ f hg

/-- Let `f` be the morphism of coordinate rings of a homomorphism `G → G'` which is injective on
points with values in `A ⊗[R] L`. A point of `G` lies in the twisted centralizer of `b` with
coefficients in `A` if and only if its image in `G'` lies in that of the image of `b`. For a closed
immersion the hypothesis is `BialgHom.mapDomain_injective_of_surjective`. -/
theorem mapDomain_mem_twistedCentralizerBaseChange_iff {f : H' →ₐc[R] H}
    (hf : Function.Injective (BialgHom.mapDomain (A := A ⊗[R] L) f))
    {g : WithConv (H →ₐ[R] A ⊗[R] L)} :
    BialgHom.mapDomain f g ∈ twistedCentralizerBaseChange σ A (BialgHom.mapDomain f b) ↔
      g ∈ twistedCentralizerBaseChange σ A b := by
  rw [twistedCentralizerBaseChange_def, twistedCentralizerBaseChange_def,
    ← BialgHom.mapDomain_mapValue_apply, mapDomain_mem_twistedCentralizer_iff _ hf]

variable {b' : WithConv (H' →ₐ[R] L)}

variable (A) in
/-- **Functoriality in the group, with coefficients in `A`.** This is the homomorphism
`AlgHom.twistedCentralizerMapDomain` for the twisted centralizers with coefficients in `A`. -/
noncomputable def twistedCentralizerBaseChangeMapDomain (f : H' →ₐc[R] H)
    (h : BialgHom.mapDomain f b = b') :
    twistedCentralizerBaseChange σ A b →* twistedCentralizerBaseChange σ A b' :=
  twistedCentralizerMapDomain _ f <| (BialgHom.mapDomain_mapValue_apply f _ b).trans (congrArg _ h)

/-- The induced homomorphism of twisted centralizers with coefficients in `A` is the restriction of
the homomorphism of points. -/
@[simp]
theorem coe_twistedCentralizerBaseChangeMapDomain_apply (f : H' →ₐc[R] H)
    (h : BialgHom.mapDomain f b = b') (g : twistedCentralizerBaseChange σ A b) :
    (twistedCentralizerBaseChangeMapDomain σ A f h g : WithConv (H' →ₐ[R] A ⊗[R] L)) =
      BialgHom.mapDomain f (g : WithConv (H →ₐ[R] A ⊗[R] L)) :=
  coe_twistedCentralizerMapDomain_apply _ f _ g

/-- The identity of `G` induces the identity of the twisted centralizer with coefficients in `A`. -/
@[simp]
theorem twistedCentralizerBaseChangeMapDomain_id (h : BialgHom.mapDomain (.id R H) b = b) :
    twistedCentralizerBaseChangeMapDomain σ A (.id R H) h = .id _ :=
  twistedCentralizerMapDomain_id _ _

/-- The homomorphism of twisted centralizers with coefficients in `A` induced by a composite
`G → G' → G''` is the composite of the induced homomorphisms. -/
theorem twistedCentralizerBaseChangeMapDomain_comp {H'' : Type*} [Semiring H''] [HopfAlgebra R H'']
    (f : H' →ₐc[R] H) (f' : H'' →ₐc[R] H') {b'' : WithConv (H'' →ₐ[R] L)}
    (h : BialgHom.mapDomain f b = b') (h' : BialgHom.mapDomain f' b' = b'')
    (h'' : BialgHom.mapDomain (f.comp f') b = b'') :
    twistedCentralizerBaseChangeMapDomain σ A (f.comp f') h'' =
      (twistedCentralizerBaseChangeMapDomain σ A f' h').comp
        (twistedCentralizerBaseChangeMapDomain σ A f h) :=
  twistedCentralizerMapDomain_comp _ f f' _ _ _

end MapDomain

/-- An algebra homomorphism `φ : A →ₐ[R] B` maps the twisted centralizer with coefficients in `A` to
that with coefficients in `B`, by post-composition with `φ ⊗ id`. -/
noncomputable def twistedCentralizerBaseChangeMap (b : WithConv (H →ₐ[R] L)) (φ : A →ₐ[R] B) :
    twistedCentralizerBaseChange σ A b →* twistedCentralizerBaseChange σ B b :=
  (mapValue (H := H) (Algebra.TensorProduct.map φ (AlgHom.id R L))).fixedSubgroupMap
    (by simpa only [innerTwist_def] using mapValue_map_id_comp_innerTwist φ σ b)

/-- The map of coefficients is post-composition with `φ ⊗ id`: it does not change the factor `L`. -/
@[simp]
theorem coe_twistedCentralizerBaseChangeMap_apply (b : WithConv (H →ₐ[R] L)) (φ : A →ₐ[R] B)
    (g : twistedCentralizerBaseChange σ A b) :
    (twistedCentralizerBaseChangeMap σ b φ g : WithConv (H →ₐ[R] B ⊗[R] L)) =
      mapValue (Algebra.TensorProduct.map φ (AlgHom.id R L)) g :=
  MonoidHom.coe_fixedSubgroupMap_apply
    (mapValue (H := H) (Algebra.TensorProduct.map φ (AlgHom.id R L)))
    (by simpa only [innerTwist_def] using mapValue_map_id_comp_innerTwist φ σ b) g

/-- The identity of the coefficients induces the identity. -/
@[simp]
theorem twistedCentralizerBaseChangeMap_id (b : WithConv (H →ₐ[R] L)) :
    twistedCentralizerBaseChangeMap σ b (AlgHom.id R A) = MonoidHom.id _ := by
  ext1 g
  refine Subtype.ext ?_
  rw [coe_twistedCentralizerBaseChangeMap_apply, Algebra.TensorProduct.map_id, mapValue_id,
    MonoidHom.id_apply, MonoidHom.id_apply]

/-- A composite of maps of coefficients induces the composite of the maps. -/
theorem twistedCentralizerBaseChangeMap_comp (b : WithConv (H →ₐ[R] L)) (ψ : B →ₐ[R] C)
    (φ : A →ₐ[R] B) :
    twistedCentralizerBaseChangeMap σ b (ψ.comp φ) =
      (twistedCentralizerBaseChangeMap σ b ψ).comp (twistedCentralizerBaseChangeMap σ b φ) := by
  have h : Algebra.TensorProduct.map (ψ.comp φ) (AlgHom.id R L) =
      (Algebra.TensorProduct.map ψ (AlgHom.id R L)).comp
        (Algebra.TensorProduct.map φ (AlgHom.id R L)) := by
    rw [← Algebra.TensorProduct.map_comp, AlgHom.id_comp]
  ext1 g
  refine Subtype.ext ?_
  rw [MonoidHom.comp_apply, coe_twistedCentralizerBaseChangeMap_apply,
    coe_twistedCentralizerBaseChangeMap_apply, coe_twistedCentralizerBaseChangeMap_apply,
    mapValue_mapValue, h]

variable (A) in
/-- The relation `c = g * b * σ(g)⁻¹` for the images in `A ⊗[R] L`. -/
private theorem includeRight_mul_mul_inv {b c g : WithConv (H →ₐ[R] L)}
    (h : g * b * (mapValue σ g)⁻¹ = c) :
    mapValue (Algebra.TensorProduct.includeRight : L →ₐ[R] A ⊗[R] L) g *
        mapValue (Algebra.TensorProduct.includeRight : L →ₐ[R] A ⊗[R] L) b *
        (mapValue (Algebra.TensorProduct.map (AlgHom.id R A) σ)
          (mapValue (Algebra.TensorProduct.includeRight : L →ₐ[R] A ⊗[R] L) g))⁻¹ =
      mapValue (Algebra.TensorProduct.includeRight : L →ₐ[R] A ⊗[R] L) c := by
  rw [← h, map_mul, map_mul, map_inv, mapValue_mapValue, mapValue_mapValue,
    Algebra.TensorProduct.map_comp_includeRight]

variable (A) in
/-- If `c = g * b * σ(g)⁻¹`, conjugation by the image of `g` is an isomorphism between the twisted
centralizers of `b` and `c` with coefficients in `A`. -/
noncomputable def twistedCentralizerBaseChangeCongr {b c : WithConv (H →ₐ[R] L)}
    (g : WithConv (H →ₐ[R] L)) (h : g * b * (mapValue σ g)⁻¹ = c) :
    twistedCentralizerBaseChange σ A b ≃* twistedCentralizerBaseChange σ A c :=
  twistedCentralizerCongr (Algebra.TensorProduct.map (AlgHom.id R A) σ)
    (mapValue (Algebra.TensorProduct.includeRight : L →ₐ[R] A ⊗[R] L) g)
    (includeRight_mul_mul_inv σ A h)

/-- The change of representative conjugates by the image of `g`, on both sides. -/
@[simp]
theorem coe_twistedCentralizerBaseChangeCongr_apply {b c : WithConv (H →ₐ[R] L)}
    (g : WithConv (H →ₐ[R] L)) (h : g * b * (mapValue σ g)⁻¹ = c)
    (x : twistedCentralizerBaseChange σ A b) :
    (twistedCentralizerBaseChangeCongr σ A g h x : WithConv (H →ₐ[R] A ⊗[R] L)) =
      mapValue (Algebra.TensorProduct.includeRight : L →ₐ[R] A ⊗[R] L) g *
        (x : WithConv (H →ₐ[R] A ⊗[R] L)) *
        (mapValue (Algebra.TensorProduct.includeRight : L →ₐ[R] A ⊗[R] L) g)⁻¹ :=
  coe_twistedCentralizerCongr_apply _ _ (includeRight_mul_mul_inv σ A h) x

/-- The inverse change of representative conjugates by the image of `g⁻¹`. -/
@[simp]
theorem coe_twistedCentralizerBaseChangeCongr_symm_apply {b c : WithConv (H →ₐ[R] L)}
    (g : WithConv (H →ₐ[R] L)) (h : g * b * (mapValue σ g)⁻¹ = c)
    (x : twistedCentralizerBaseChange σ A c) :
    ((twistedCentralizerBaseChangeCongr σ A g h).symm x : WithConv (H →ₐ[R] A ⊗[R] L)) =
      (mapValue (Algebra.TensorProduct.includeRight : L →ₐ[R] A ⊗[R] L) g)⁻¹ *
        (x : WithConv (H →ₐ[R] A ⊗[R] L)) *
        mapValue (Algebra.TensorProduct.includeRight : L →ₐ[R] A ⊗[R] L) g :=
  coe_twistedCentralizerCongr_symm_apply _ _ (includeRight_mul_mul_inv σ A h) x

/-- The change of representative by `1` is the identity. -/
theorem twistedCentralizerBaseChangeCongr_one_apply {b : WithConv (H →ₐ[R] L)}
    (h : 1 * b * (mapValue σ 1)⁻¹ = b) (x : twistedCentralizerBaseChange σ A b) :
    twistedCentralizerBaseChangeCongr σ A 1 h x = x := by
  refine Subtype.ext ?_
  refine (coe_twistedCentralizerBaseChangeCongr_apply σ 1 h x).trans ?_
  rw [map_one, one_mul, inv_one, mul_one]

/-- The inverse of the change of representative by `g` is the change by `g⁻¹`. -/
theorem twistedCentralizerBaseChangeCongr_symm_apply {b c : WithConv (H →ₐ[R] L)}
    (g : WithConv (H →ₐ[R] L)) (h : g * b * (mapValue σ g)⁻¹ = c)
    (h' : g⁻¹ * c * (mapValue σ g⁻¹)⁻¹ = b) (x : twistedCentralizerBaseChange σ A c) :
    (twistedCentralizerBaseChangeCongr σ A g h).symm x =
      twistedCentralizerBaseChangeCongr σ A g⁻¹ h' x := by
  refine Subtype.ext ?_
  refine (coe_twistedCentralizerBaseChangeCongr_symm_apply σ g h x).trans ?_
  refine Eq.trans ?_ (coe_twistedCentralizerBaseChangeCongr_apply σ g⁻¹ h' x).symm
  rw [map_inv, inv_inv]

/-- The change of representative by `g' * g` is the change by `g` followed by the change by `g'`. -/
theorem twistedCentralizerBaseChangeCongr_mul_apply {b c d : WithConv (H →ₐ[R] L)}
    (g g' : WithConv (H →ₐ[R] L)) (h : g * b * (mapValue σ g)⁻¹ = c)
    (h' : g' * c * (mapValue σ g')⁻¹ = d) (h'' : g' * g * b * (mapValue σ (g' * g))⁻¹ = d)
    (x : twistedCentralizerBaseChange σ A b) :
    twistedCentralizerBaseChangeCongr σ A (g' * g) h'' x =
      twistedCentralizerBaseChangeCongr σ A g' h'
        (twistedCentralizerBaseChangeCongr σ A g h x) := by
  have hmul := includeRight_mul_mul_inv σ A h''
  rw [map_mul] at hmul
  have hx : twistedCentralizerBaseChangeCongr σ A (g' * g) h'' x =
      twistedCentralizerCongr (Algebra.TensorProduct.map (AlgHom.id R A) σ) _ hmul x := by
    refine Subtype.ext ?_
    rw [coe_twistedCentralizerBaseChangeCongr_apply, map_mul]
    exact (coe_twistedCentralizerCongr_apply _ _ hmul x).symm
  exact hx.trans (twistedCentralizerCongr_mul_apply _ _ _ (includeRight_mul_mul_inv σ A h)
    (includeRight_mul_mul_inv σ A h') hmul x)

/-- The change of representative is natural in the coefficients. -/
theorem twistedCentralizerBaseChangeMap_twistedCentralizerBaseChangeCongr
    {b c : WithConv (H →ₐ[R] L)} (g : WithConv (H →ₐ[R] L)) (h : g * b * (mapValue σ g)⁻¹ = c)
    (φ : A →ₐ[R] B) (x : twistedCentralizerBaseChange σ A b) :
    twistedCentralizerBaseChangeMap σ c φ (twistedCentralizerBaseChangeCongr σ A g h x) =
      twistedCentralizerBaseChangeCongr σ B g h (twistedCentralizerBaseChangeMap σ b φ x) := by
  refine Subtype.ext ?_
  rw [coe_twistedCentralizerBaseChangeMap_apply, coe_twistedCentralizerBaseChangeCongr_apply,
    coe_twistedCentralizerBaseChangeCongr_apply, coe_twistedCentralizerBaseChangeMap_apply,
    map_mul, map_mul, map_inv, mapValue_map_id_includeRight]

/-- Reading a point through the right factor of `R ⊗[R] L ≃ L` does not change it. -/
private theorem mapValue_lid_includeRight (b : WithConv (H →ₐ[R] L)) :
    mapValue (Algebra.TensorProduct.lid R L : R ⊗[R] L →ₐ[R] L)
      (mapValue (Algebra.TensorProduct.includeRight : L →ₐ[R] R ⊗[R] L) b) = b := by
  have h : (Algebra.TensorProduct.lid R L : R ⊗[R] L →ₐ[R] L).comp
      (Algebra.TensorProduct.includeRight : L →ₐ[R] R ⊗[R] L) = AlgHom.id R L :=
    AlgHom.ext fun x ↦ by simp
  rw [mapValue_mapValue, h, mapValue_id, MonoidHom.id_apply]

/-- The map of points along `R ⊗[R] L ≃ L` intertwines the inner twists by the images of `b`. -/
private theorem mapValueMulEquiv_lid_comp (b : WithConv (H →ₐ[R] L)) :
    ((Algebra.TensorProduct.lid R L).mapValueMulEquiv (H := H) :
        WithConv (H →ₐ[R] R ⊗[R] L) →* WithConv (H →ₐ[R] L)).comp
      ((MulAut.conj (mapValue (Algebra.TensorProduct.includeRight : L →ₐ[R] R ⊗[R] L) b) :
        WithConv (H →ₐ[R] R ⊗[R] L) →* WithConv (H →ₐ[R] R ⊗[R] L)).comp
          (mapValue (Algebra.TensorProduct.map (AlgHom.id R R) σ))) =
      ((MulAut.conj b : WithConv (H →ₐ[R] L) →* WithConv (H →ₐ[R] L)).comp (mapValue σ)).comp
        ((Algebra.TensorProduct.lid R L).mapValueMulEquiv (H := H) :
          WithConv (H →ₐ[R] R ⊗[R] L) →* WithConv (H →ₐ[R] L)) := by
  have h : ((Algebra.TensorProduct.lid R L).mapValueMulEquiv (H := H) :
      WithConv (H →ₐ[R] R ⊗[R] L) →* WithConv (H →ₐ[R] L)) =
        mapValue (Algebra.TensorProduct.lid R L : R ⊗[R] L →ₐ[R] L) := MonoidHom.ext fun f ↦ by
    rw [MonoidHom.coe_ofClass, AlgEquiv.mapValueMulEquiv_apply]
  have h' : (mapValue (H := H) (Algebra.TensorProduct.lid R L : R ⊗[R] L →ₐ[R] L)).comp
        (mapValue (Algebra.TensorProduct.map (AlgHom.id R R) σ)) =
      (mapValue σ).comp (mapValue (Algebra.TensorProduct.lid R L : R ⊗[R] L →ₐ[R] L)) := by
    rw [← mapValue_comp, Algebra.TensorProduct.lid_comp_map_id, mapValue_comp]
  rw [h, MonoidHom.comp_conj_comp_of_comp_eq _ h', mapValue_lid_includeRight]

/-- The twisted centralizer with coefficients in the base ring `R` is the twisted centralizer of `b`
in the group of `L`-valued points, through `R ⊗[R] L ≃ L`. -/
noncomputable def twistedCentralizerBaseChangeSelfEquiv (b : WithConv (H →ₐ[R] L)) :
    twistedCentralizerBaseChange σ R b ≃* twistedCentralizer σ b :=
  fixedSubgroupCongr (Algebra.TensorProduct.lid R L).mapValueMulEquiv
    (mapValueMulEquiv_lid_comp σ b)

/-- The identification for coefficients in `R` is the map of points along `R ⊗[R] L ≃ L`. -/
@[simp]
theorem coe_twistedCentralizerBaseChangeSelfEquiv_apply (b : WithConv (H →ₐ[R] L))
    (g : twistedCentralizerBaseChange σ R b) :
    (twistedCentralizerBaseChangeSelfEquiv σ b g : WithConv (H →ₐ[R] L)) =
      mapValue (Algebra.TensorProduct.lid R L : R ⊗[R] L →ₐ[R] L) g :=
  (coe_fixedSubgroupCongr_apply _ (mapValueMulEquiv_lid_comp σ b) g).trans
    (AlgEquiv.mapValueMulEquiv_apply _ _)

/-- The inverse of the identification for coefficients in `R` reads a point in `R ⊗[R] L` through
the right tensor factor. -/
@[simp]
theorem coe_twistedCentralizerBaseChangeSelfEquiv_symm_apply (b : WithConv (H →ₐ[R] L))
    (g : twistedCentralizer σ b) :
    ((twistedCentralizerBaseChangeSelfEquiv σ b).symm g : WithConv (H →ₐ[R] R ⊗[R] L)) =
      mapValue (Algebra.TensorProduct.includeRight : L →ₐ[R] R ⊗[R] L) g := by
  have h : ((Algebra.TensorProduct.lid R L).symm : L →ₐ[R] R ⊗[R] L) =
      Algebra.TensorProduct.includeRight := AlgHom.ext fun x ↦ by simp
  rw [← h]
  exact (coe_fixedSubgroupCongr_symm_apply _ (mapValueMulEquiv_lid_comp σ b) g).trans
    (AlgEquiv.mapValueMulEquiv_symm_apply _ _)

end BaseChange

section Functor

universe u v w x

variable {R : Type u} {H : Type v} {L : Type x} [CommRing R] [Semiring H] [HopfAlgebra R H]
  [CommSemiring L] [Algebra R L] (σ : L →ₐ[R] L)

/-- **The twisted centralizer as a group-valued functor** on commutative `R`-algebras. Its value at
`A` is the group `AlgHom.twistedCentralizerBaseChange σ A b` of the points `g : H →ₐ[R] A ⊗[R] L`
with `g * b = b * (id ⊗ σ)(g)`. An algebra homomorphism `φ` acts by post-composition with `φ ⊗ id`.

The definition is exposed, as `TauCeti.HopfAlgebra.pointsFunctor` is, so that the elements of its
values are points. -/
@[expose] noncomputable def twistedCentralizerFunctor (b : WithConv (H →ₐ[R] L)) :
    CommAlgCat.{w} R ⥤ GrpCat.{max v w x} where
  obj A := GrpCat.of (twistedCentralizerBaseChange σ A b)
  map φ := GrpCat.ofHom (twistedCentralizerBaseChangeMap σ b φ.hom)
  map_id A := by
    rw [CommAlgCat.hom_id, twistedCentralizerBaseChangeMap_id, GrpCat.ofHom_id]
  map_comp φ ψ := by
    rw [CommAlgCat.hom_comp, twistedCentralizerBaseChangeMap_comp, GrpCat.ofHom_comp]

/-- The value of the twisted centralizer functor at `A` is the twisted centralizer of `b` with
coefficients in `A`. -/
@[simp]
theorem twistedCentralizerFunctor_obj (b : WithConv (H →ₐ[R] L)) (A : CommAlgCat.{w} R) :
    (twistedCentralizerFunctor σ b).obj A = GrpCat.of (twistedCentralizerBaseChange σ A b) :=
  rfl

/-- The twisted centralizer functor acts on morphisms by the map of coefficients. -/
@[simp]
theorem twistedCentralizerFunctor_map (b : WithConv (H →ₐ[R] L)) {A B : CommAlgCat.{w} R}
    (φ : A ⟶ B) :
    (twistedCentralizerFunctor σ b).map φ =
      GrpCat.ofHom (twistedCentralizerBaseChangeMap σ b φ.hom) :=
  rfl

/-- On points, the twisted centralizer functor acts by post-composition with `φ ⊗ id`.

This is not a `simp` lemma, because `AlgHom.twistedCentralizerFunctor_map` already rewrites its
left side. -/
theorem coe_twistedCentralizerFunctor_map_apply (b : WithConv (H →ₐ[R] L))
    {A B : CommAlgCat.{w} R} (φ : A ⟶ B) (x : twistedCentralizerBaseChange σ A b) :
    Subtype.val (p := fun y ↦ y ∈ twistedCentralizerBaseChange σ B b)
        ((twistedCentralizerFunctor σ b).map φ x) =
      mapValue (H := H) (Algebra.TensorProduct.map φ.hom (AlgHom.id R L)) x := by
  rw [twistedCentralizerFunctor_map]
  exact coe_twistedCentralizerBaseChangeMap_apply σ b φ.hom x

/-- **Naturality of homomorphisms to the twisted centralizer functor** can be checked on the
underlying points. Let `F` be a group-valued functor, `φ : A ⟶ B` a homomorphism, and let `f` and
`g` be homomorphisms from `F(A)` and `F(B)` to the twisted centralizers of `b` with coefficients in
`A` and `B`. The naturality square commutes if the point `g (F(φ) x)` is the image of `f x` under
`φ ⊗ id` for all `x`. -/
theorem twistedCentralizerFunctor_naturality {b : WithConv (H →ₐ[R] L)}
    {F : CommAlgCat.{w} R ⥤ GrpCat.{max v w x}} {A B : CommAlgCat.{w} R} (φ : A ⟶ B)
    (f : F.obj A →* twistedCentralizerBaseChange σ A b)
    (g : F.obj B →* twistedCentralizerBaseChange σ B b)
    (h : ∀ x, (g (F.map φ x) : WithConv (H →ₐ[R] B ⊗[R] L)) =
      mapValue (Algebra.TensorProduct.map φ.hom (AlgHom.id R L)) (f x)) :
    F.map φ ≫ GrpCat.ofHom g = GrpCat.ofHom f ≫ (twistedCentralizerFunctor σ b).map φ :=
  -- `GrpCat.comp_apply` does not rewrite here, because the value of the functor at `A` is
  -- `GrpCat.of` of the subgroup only after unfolding the functor. The term is checked by unfolding
  -- it.
  GrpCat.ext fun x ↦ Subtype.ext <|
    (h x).trans (coe_twistedCentralizerFunctor_map_apply σ b φ (f x)).symm

/-- **Change of representative.** If `c = g * b * σ(g)⁻¹`, the twisted centralizer functors of `b`
and `c` are isomorphic. The component at `A` is conjugation by the image of `g` in the points with
values in `A ⊗[R] L`. -/
noncomputable def twistedCentralizerFunctorIso {b c : WithConv (H →ₐ[R] L)}
    (g : WithConv (H →ₐ[R] L)) (h : g * b * (mapValue σ g)⁻¹ = c) :
    twistedCentralizerFunctor.{u, v, w} σ b ≅ twistedCentralizerFunctor.{u, v, w} σ c :=
  NatIso.ofComponents (fun A ↦ (twistedCentralizerBaseChangeCongr σ A g h).toGrpIso) <| by
    intro A B φ
    refine GrpCat.ext fun x ↦ ?_
    rw [twistedCentralizerFunctor_map, twistedCentralizerFunctor_map]
    -- `GrpCat.comp_apply` and `MulEquiv.toGrpIso_hom` do not rewrite here: the value of the functor
    -- at `A` is `GrpCat.of` of the subgroup only after unfolding the functor. `exact` unfolds it.
    exact (twistedCentralizerBaseChangeMap_twistedCentralizerBaseChangeCongr σ g h φ.hom x).symm

/-- The component of the change of representative at `A` is conjugation by the image of `g`. -/
@[simp]
theorem twistedCentralizerFunctorIso_hom_app {b c : WithConv (H →ₐ[R] L)}
    (g : WithConv (H →ₐ[R] L)) (h : g * b * (mapValue σ g)⁻¹ = c) (A : CommAlgCat.{w} R) :
    (twistedCentralizerFunctorIso σ g h).hom.app A =
      GrpCat.ofHom (twistedCentralizerBaseChangeCongr σ A g h).toMonoidHom :=
  (rfl)

/-- The component of the inverse change of representative at `A` is the inverse conjugation. -/
@[simp]
theorem twistedCentralizerFunctorIso_inv_app {b c : WithConv (H →ₐ[R] L)}
    (g : WithConv (H →ₐ[R] L)) (h : g * b * (mapValue σ g)⁻¹ = c) (A : CommAlgCat.{w} R) :
    (twistedCentralizerFunctorIso σ g h).inv.app A =
      GrpCat.ofHom (twistedCentralizerBaseChangeCongr σ A g h).symm.toMonoidHom :=
  (rfl)

/-- On points, the change of representative is conjugation by the image of `g`.

This is not a `simp` lemma, because `AlgHom.twistedCentralizerFunctorIso_hom_app` already rewrites
its left side. -/
theorem coe_twistedCentralizerFunctorIso_hom_app_apply {b c : WithConv (H →ₐ[R] L)}
    (g : WithConv (H →ₐ[R] L)) (h : g * b * (mapValue σ g)⁻¹ = c) (A : CommAlgCat.{w} R)
    (x : twistedCentralizerBaseChange σ A b) :
    Subtype.val (p := fun y ↦ y ∈ twistedCentralizerBaseChange σ A c)
        ((twistedCentralizerFunctorIso σ g h).hom.app A x) =
      mapValue (Algebra.TensorProduct.includeRight : L →ₐ[R] A ⊗[R] L) g *
        (x : WithConv (H →ₐ[R] A ⊗[R] L)) *
        (mapValue (Algebra.TensorProduct.includeRight : L →ₐ[R] A ⊗[R] L) g)⁻¹ := by
  rw [twistedCentralizerFunctorIso_hom_app]
  exact coe_twistedCentralizerBaseChangeCongr_apply σ g h x

/-- On points, the inverse change of representative is conjugation by the image of `g⁻¹`.

This is not a `simp` lemma, because `AlgHom.twistedCentralizerFunctorIso_inv_app` already rewrites
its left side. -/
theorem coe_twistedCentralizerFunctorIso_inv_app_apply {b c : WithConv (H →ₐ[R] L)}
    (g : WithConv (H →ₐ[R] L)) (h : g * b * (mapValue σ g)⁻¹ = c) (A : CommAlgCat.{w} R)
    (x : twistedCentralizerBaseChange σ A c) :
    Subtype.val (p := fun y ↦ y ∈ twistedCentralizerBaseChange σ A b)
        ((twistedCentralizerFunctorIso σ g h).inv.app A x) =
      (mapValue (Algebra.TensorProduct.includeRight : L →ₐ[R] A ⊗[R] L) g)⁻¹ *
        (x : WithConv (H →ₐ[R] A ⊗[R] L)) *
        mapValue (Algebra.TensorProduct.includeRight : L →ₐ[R] A ⊗[R] L) g := by
  rw [twistedCentralizerFunctorIso_inv_app]
  exact coe_twistedCentralizerBaseChangeCongr_symm_apply σ g h x

/-- The change of representative by `1` is the identity. -/
@[simp]
theorem twistedCentralizerFunctorIso_one {b : WithConv (H →ₐ[R] L)}
    (h : 1 * b * (mapValue σ 1)⁻¹ = b) :
    twistedCentralizerFunctorIso.{u, v, w} σ 1 h = Iso.refl _ := by
  refine Iso.ext (NatTrans.ext (funext fun A ↦ GrpCat.ext fun x ↦ ?_))
  rw [twistedCentralizerFunctorIso_hom_app, Iso.refl_hom, NatTrans.id_app, GrpCat.id_apply]
  exact twistedCentralizerBaseChangeCongr_one_apply σ h x

/-- The change of representative by `g' * g` is the change by `g` followed by the change by
`g'`. -/
theorem twistedCentralizerFunctorIso_mul {b c d : WithConv (H →ₐ[R] L)}
    (g g' : WithConv (H →ₐ[R] L)) (h : g * b * (mapValue σ g)⁻¹ = c)
    (h' : g' * c * (mapValue σ g')⁻¹ = d) (h'' : g' * g * b * (mapValue σ (g' * g))⁻¹ = d) :
    twistedCentralizerFunctorIso.{u, v, w} σ (g' * g) h'' =
      twistedCentralizerFunctorIso σ g h ≪≫ twistedCentralizerFunctorIso σ g' h' := by
  refine Iso.ext (NatTrans.ext (funext fun A ↦ GrpCat.ext fun x ↦ ?_))
  rw [Iso.trans_hom, NatTrans.comp_app, GrpCat.comp_apply, twistedCentralizerFunctorIso_hom_app,
    twistedCentralizerFunctorIso_hom_app, twistedCentralizerFunctorIso_hom_app]
  exact twistedCentralizerBaseChangeCongr_mul_apply σ g g' h h' h'' x

/-- The change of representative by `g⁻¹` is the inverse of the change by `g`. -/
theorem twistedCentralizerFunctorIso_symm {b c : WithConv (H →ₐ[R] L)}
    (g : WithConv (H →ₐ[R] L)) (h : g * b * (mapValue σ g)⁻¹ = c)
    (h' : g⁻¹ * c * (mapValue σ g⁻¹)⁻¹ = b) :
    (twistedCentralizerFunctorIso.{u, v, w} σ g h).symm =
      twistedCentralizerFunctorIso σ g⁻¹ h' := by
  refine Iso.ext (NatTrans.ext (funext fun A ↦ GrpCat.ext fun x ↦ ?_))
  rw [Iso.symm_hom, twistedCentralizerFunctorIso_inv_app, twistedCentralizerFunctorIso_hom_app]
  exact twistedCentralizerBaseChangeCongr_symm_apply σ g h h' x

/-- **Functoriality of `J_b` in the group.** A homomorphism `G → G'` which maps `b` to `b'`, given
by the morphism `f` of coordinate rings, induces a morphism of functors `J_b → J_{b'}`. -/
noncomputable def twistedCentralizerFunctorMapDomain {H' : Type v} [Semiring H'] [HopfAlgebra R H']
    (f : H' →ₐc[R] H) {b : WithConv (H →ₐ[R] L)} {b' : WithConv (H' →ₐ[R] L)}
    (h : BialgHom.mapDomain f b = b') :
    twistedCentralizerFunctor.{u, v, w} σ b ⟶ twistedCentralizerFunctor.{u, v, w} σ b' where
  app A := GrpCat.ofHom (twistedCentralizerBaseChangeMapDomain σ A f h)
  naturality A B φ :=
    -- The steps are composed as terms, because `rw` does not see the elements of the value of the
    -- functor at `A` as elements of the subgroup.
    twistedCentralizerFunctor_naturality σ (F := twistedCentralizerFunctor σ b) φ
      (twistedCentralizerBaseChangeMapDomain σ A f h)
      (twistedCentralizerBaseChangeMapDomain σ B f h) fun g ↦
        (coe_twistedCentralizerBaseChangeMapDomain_apply σ f h _).trans <|
          (congrArg _ (coe_twistedCentralizerFunctor_map_apply σ b φ g)).trans <|
            (BialgHom.mapDomain_mapValue_apply f _ _).trans <|
              congrArg _ (coe_twistedCentralizerBaseChangeMapDomain_apply σ f h g).symm

/-- The value at `A` of the morphism of functors `J_b → J_{b'}` is the homomorphism
`AlgHom.twistedCentralizerBaseChangeMapDomain` from `J_b(A)` to `J_{b'}(A)`. -/
@[simp]
theorem twistedCentralizerFunctorMapDomain_app {H' : Type v} [Semiring H'] [HopfAlgebra R H']
    (f : H' →ₐc[R] H) {b : WithConv (H →ₐ[R] L)} {b' : WithConv (H' →ₐ[R] L)}
    (h : BialgHom.mapDomain f b = b') (A : CommAlgCat.{w} R) :
    (twistedCentralizerFunctorMapDomain.{u, v, w} σ f h).app A =
      GrpCat.ofHom (twistedCentralizerBaseChangeMapDomain σ A f h) :=
  (rfl)

/-- The identity of `G` induces the identity of the functor `J_b`. -/
@[simp]
theorem twistedCentralizerFunctorMapDomain_id {b : WithConv (H →ₐ[R] L)}
    (h : BialgHom.mapDomain (.id R H) b = b) :
    twistedCentralizerFunctorMapDomain.{u, v, w} σ (.id R H) h = 𝟙 _ := by
  ext A : 2
  rw [twistedCentralizerFunctorMapDomain_app, twistedCentralizerBaseChangeMapDomain_id]
  -- Both sides are the identity of the group `J_b(A)`.
  rfl

/-- The morphism of functors `J_b → J_{b''}` for a composite `G → G' → G''` is the composite of
`J_b → J_{b'}` and `J_{b'} → J_{b''}`. -/
@[reassoc]
theorem twistedCentralizerFunctorMapDomain_comp {H' H'' : Type v} [Semiring H'] [HopfAlgebra R H']
    [Semiring H''] [HopfAlgebra R H''] (f : H' →ₐc[R] H) (f' : H'' →ₐc[R] H')
    {b : WithConv (H →ₐ[R] L)} {b' : WithConv (H' →ₐ[R] L)} {b'' : WithConv (H'' →ₐ[R] L)}
    (h : BialgHom.mapDomain f b = b') (h' : BialgHom.mapDomain f' b' = b'')
    (h'' : BialgHom.mapDomain (f.comp f') b = b'') :
    twistedCentralizerFunctorMapDomain.{u, v, w} σ (f.comp f') h'' =
      twistedCentralizerFunctorMapDomain σ f h ≫ twistedCentralizerFunctorMapDomain σ f' h' := by
  ext A : 2
  simp only [NatTrans.comp_app, twistedCentralizerFunctorMapDomain_app,
    twistedCentralizerBaseChangeMapDomain_comp σ f f' h h' h'', GrpCat.ofHom_comp]
  -- The two sides differ only in the form of the objects: values of the functors or bundled groups.
  rfl

end Functor

end AlgHom
