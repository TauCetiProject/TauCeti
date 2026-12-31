/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.BaseChangeSection
public import TauCeti.AlgebraicGeometry.Frobenius.Partial.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Iwahori.Pullback
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.Data.ZMod.Basic
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Graph
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.IdealSheaf.Section
import TauCeti.AlgebraicGeometry.Morphisms.Finite.Basic
import TauCeti.Data.ZMod.Periodic

/-!
# Families of divisors permuted by Frobenius

Let `k` be a finite field with `q` elements, `X` a scheme over `k` (in the applications a smooth
projective curve) and `S` a scheme over `k`. This file considers families of closed subschemes
`Dᵢ ⊂ S × X`, `i : σ`, flat over `S`, together with a map `ψ : σ → σ` such that

`(Frob_S × id_X)⁻¹ D_{ψ i} = Dᵢ`.

There are two kinds of examples. The inverse images `S × D` of closed subschemes `D` of `X` are
fixed, that is, `ψ = id`. If `y : S ⟶ X` is a point which is fixed by the `N`-th power of the
Frobenius of `S`, for instance a point which factors through a closed point of `X` of degree `N`,
then the graphs of `y`, `y ∘ Frob_S`, …, `y ∘ Frob_S^{N - 1}` are permuted cyclically. The sum of
these graphs is the inverse image of the closed point, and the graphs are the divisors at which
Yun and Zhang modify shtukas at a place at infinity.

The pullback along `Frob_S × id_X` of an Iwahori bundle `E` along the `Dᵢ` is again one along the
`Dᵢ`, the _Frobenius twist_ `τE`, with members `(τE)(d) = (Frob_S × id_X)^* E(ψ_* d)`.

## Main declarations

* `FrobeniusDivisors`: families of divisors permuted by Frobenius;
* `FrobeniusDivisors.ofDivisors`: the family of the inverse images of closed subschemes of `X`;
* `FrobeniusDivisors.ofPoints`, `FrobeniusDivisors.ofPeriodicPoint`: families of graphs of points;
* `FrobeniusDivisors.frobeniusTwist`: the Frobenius twist of Iwahori bundles;
* `FrobeniusDivisors.frobeniusTwistShiftIso`: the Frobenius twist and the fractional twists commute
  up to `ψ_*`, that is, `(τE)⟦v⟧ ≅ τ(E⟦ψ_* v⟧)`;
* `FrobeniusDivisors.finrank_divisor_index_subschemeι_comp_fst`: `Dᵢ` and `D_{ψ i}` have the
  same degree over `S`.

## References

* Z. Yun and W. Zhang, *Shtukas and the Taylor expansion of L-functions (II)*, Section 3.2.
-/

public section

open CategoryTheory Limits

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme

universe w u

noncomputable section

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] {a : ℕ}
  {X : Scheme.{u}}

/-- A family of closed subschemes `Dᵢ` of `S × X`, flat over `S`, which is *permuted by Frobenius*:
the inverse image of `D_{ψ i}` under `Frob_S × id_X` is `Dᵢ`, for a map `ψ` of the index set. The
map `ψ` need not be bijective, and the `Dᵢ` need not be distinct. Here `ha : Nat.card k = p ^ a`
records the number of elements of the finite field `k`. -/
structure FrobeniusDivisors (ha : Nat.card k = p ^ a) (f : X ⟶ Spec (.of k))
    (S : Over (Spec (.of k))) (σ : Type w) where
  /-- The ideal sheaves of the closed subschemes `Dᵢ` of `S × X`. -/
  divisor (i : σ) : (pullback S.hom f).IdealSheafData
  /-- The map `ψ` of the index set. -/
  index : σ → σ
  /-- The `Dᵢ` are flat over `S`. -/
  flat (i : σ) : Flat ((divisor i).subschemeι ≫ pullback.fst S.hom f)
  /-- The inverse image of `D_{ψ i}` under `Frob_S × id_X` is `Dᵢ`. -/
  comap_divisor (i : σ) : (divisor (index i)).comap
    (partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha) = divisor i

namespace FrobeniusDivisors

attribute [instance] flat

variable {ha : Nat.card k = p ^ a} {f : X ⟶ Spec (.of k)} {S : Over (Spec (.of k))} {σ : Type w}

variable (ha f S) in
/-- The family of the inverse images `S × Dᵢ` of closed subschemes `Dᵢ` of `X`. They are fixed by
Frobenius. -/
-- The body is exposed because the statements about `pullbackIwahoriBundle` below, whose values are
-- Iwahori bundles along these divisors, typecheck only by unfolding it.
@[expose, simps]
def ofDivisors (D : σ → X.IdealSheafData) : FrobeniusDivisors ha f S σ where
  divisor i := (D i).comap (pullback.snd S.hom f)
  index := id
  flat i := by
    exact (D i).flat_comap_subschemeι_comp_of_isPullback (IsPullback.of_hasPullback S.hom f).flip
  comap_divisor i := by
    rw [id, ← IdealSheafData.comap_comp, partialFrobenius_fst]

variable (ha) in
/-- The family of the graphs of points `y i : S ⟶ X` of a separated scheme `X` which are permuted by
the Frobenius of `S`: the composite of `Frob_S` with `y (ψ i)` is `y i`. -/
def ofPoints [IsSeparated f] (y : σ → (S ⟶ Over.mk f)) (ψ : σ → σ)
    (hy : ∀ i, qPowerFrobeniusOver k a ha S ≫ y (ψ i) = y i) : FrobeniusDivisors ha f S σ where
  divisor i := (graphSection (y i)).ker
  index := ψ
  flat i := by
    have : Flat (graphSection (y i) ≫ pullback.fst S.hom f) := by
      rw [graphSection_fst]
      infer_instance
    infer_instance
  comap_divisor i := by
    rw [partialFrobenius_eq_baseChangeMap, ← ker_graphSection_comp, hy]

/-- The divisors of `ofPoints` are the graphs of the points. -/
@[simp]
theorem ofPoints_divisor [IsSeparated f] (y : σ → (S ⟶ Over.mk f)) (ψ : σ → σ)
    (hy : ∀ i, qPowerFrobeniusOver k a ha S ≫ y (ψ i) = y i) (i : σ) :
    (ofPoints ha y ψ hy).divisor i = (graphSection (y i)).ker :=
  (rfl)

/-- Frobenius permutes the divisors of `ofPoints` by the given map `ψ`. -/
@[simp]
theorem ofPoints_index [IsSeparated f] (y : σ → (S ⟶ Over.mk f)) (ψ : σ → σ)
    (hy : ∀ i, qPowerFrobeniusOver k a ha S ≫ y (ψ i) = y i) (i : σ) :
    (ofPoints ha y ψ hy).index i = ψ i :=
  (rfl)

variable (ha) in
/-- The graphs of the points `Frob_S^i ≫ y`, for `i` modulo `N`, where `y : S ⟶ X` is a point with
`Frob_S^N ≫ y = y`. The map `ψ` is `i ↦ i - 1`. -/
def ofPeriodicPoint [IsSeparated f] (N : ℕ) [NeZero N] (y : S ⟶ Over.mk f)
    (hy : (End.of (qPowerFrobeniusOver k a ha S) ^ N).asHom ≫ y = y) :
    FrobeniusDivisors ha f S (ZMod N) :=
  ofPoints ha (fun i ↦ (End.of (qPowerFrobeniusOver k a ha S) ^ i.val).asHom ≫ y) (· - 1)
    fun i ↦ by
      have key (j : ℕ) : qPowerFrobeniusOver k a ha S ≫
          (End.of (qPowerFrobeniusOver k a ha S) ^ j).asHom ≫ y =
            (End.of (qPowerFrobeniusOver k a ha S) ^ (j + 1)).asHom ≫ y := by
        rw [pow_succ, End.mul_asHom, Category.assoc]
      rw [key, add_comm, ZMod.one_add_val_sub_one]
      split_ifs with hi
      · rw [hy, hi, ZMod.val_zero, pow_zero, End.one_asHom, Category.id_comp]
      · rfl

/-- The divisors of `ofPeriodicPoint` are the graphs of the points `Frob_S^i ≫ y`. -/
@[simp]
theorem ofPeriodicPoint_divisor [IsSeparated f] (N : ℕ) [NeZero N] (y : S ⟶ Over.mk f)
    (hy : (End.of (qPowerFrobeniusOver k a ha S) ^ N).asHom ≫ y = y) (i : ZMod N) :
    (ofPeriodicPoint ha N y hy).divisor i =
      (graphSection ((End.of (qPowerFrobeniusOver k a ha S) ^ i.val).asHom ≫ y)).ker :=
  (rfl)

/-- Frobenius permutes the divisors of `ofPeriodicPoint` cyclically. -/
@[simp]
theorem ofPeriodicPoint_index [IsSeparated f] (N : ℕ) [NeZero N] (y : S ⟶ Over.mk f)
    (hy : (End.of (qPowerFrobeniusOver k a ha S) ^ N).asHom ≫ y = y) (i : ZMod N) :
    (ofPeriodicPoint ha N y hy).index i = i - 1 :=
  (rfl)

/-- The graph of a point maps isomorphically to `S`. -/
instance isIso_ofPoints_divisor_subschemeι_comp_fst [IsSeparated f] (y : σ → (S ⟶ Over.mk f))
    (ψ : σ → σ) (hy : ∀ i, qPowerFrobeniusOver k a ha S ≫ y (ψ i) = y i) (i : σ) :
    IsIso (((ofPoints ha y ψ hy).divisor i).subschemeι ≫ pullback.fst S.hom f) :=
  have := (graphSection (y i)).isClosedImmersion_of_comp_eq_id (graphSection_fst (y i))
  (graphSection (y i)).isIso_ker_subschemeι_comp (graphSection_fst (y i))

/-- The graph of a point maps isomorphically to `S`. -/
instance isIso_ofPeriodicPoint_divisor_subschemeι_comp_fst [IsSeparated f] (N : ℕ) [NeZero N]
    (y : S ⟶ Over.mk f) (hy : (End.of (qPowerFrobeniusOver k a ha S) ^ N).asHom ≫ y = y)
    (i : ZMod N) :
    IsIso (((ofPeriodicPoint ha N y hy).divisor i).subschemeι ≫ pullback.fst S.hom f) :=
  isIso_ofPoints_divisor_subschemeι_comp_fst _ _ _ i

variable (𝔇 : FrobeniusDivisors ha f S σ) (n : ℕ)

/-- The **Frobenius twist** `τE` of an Iwahori bundle `E` along a family of divisors permuted by
Frobenius: its pullback along `Frob_S × id_X`, with `(τE)(d) = (Frob_S × id_X)^* E(ψ_* d)`. -/
-- The body is exposed because `frobeniusTwist_map_hom_app` and the statements about the Frobenius
-- isomorphism of a shtuka compare morphisms between members of `τE` with pullbacks of morphisms
-- between members of `E`.
@[expose]
def frobeniusTwist : IwahoriBundle 𝔇.divisor n ⥤ IwahoriBundle 𝔇.divisor n :=
  IwahoriBundle.pullback n (isPullback_partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha)
    𝔇.index 𝔇.comap_divisor

/-- The members of the Frobenius twist: `(τE)(d) = (Frob_S × id_X)^* E(ψ_* d)`. -/
@[simp]
theorem frobeniusTwist_obj_obj_obj (E : IwahoriBundle 𝔇.divisor n) (d : σ →₀ ℤ) :
    ((𝔇.frobeniusTwist n).obj E).obj.obj d =
      (Scheme.Modules.pullback (partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha)).obj
        (E.obj.obj (d.mapDomain 𝔇.index)) :=
  (rfl)

/-- The maps of the chain `τE` are the pullbacks of the maps of the chain `E`. -/
theorem frobeniusTwist_obj_obj_map (E : IwahoriBundle 𝔇.divisor n) {d d' : σ →₀ ℤ} (g : d ⟶ d')
    (g' : d.mapDomain 𝔇.index ⟶ d'.mapDomain 𝔇.index) :
    ((𝔇.frobeniusTwist n).obj E).obj.map g =
      (Scheme.Modules.pullback (partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha)).map
        (E.obj.map g') :=
  IwahoriBundle.pullback_obj_obj_map _ _ _ E g g'

/-- The components of the Frobenius twist of a morphism are the pullbacks of its components. -/
@[simp]
theorem frobeniusTwist_map_hom_app {E F : IwahoriBundle 𝔇.divisor n} (φ : E ⟶ F) (d : σ →₀ ℤ) :
    ((𝔇.frobeniusTwist n).map φ).hom.app d =
      (Scheme.Modules.pullback (partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha)).map
        (φ.hom.app (d.mapDomain 𝔇.index)) :=
  (rfl)

/-- The vector bundle `(τE)(d)` is the pullback along `Frob_S × id_X` of the vector bundle
`E(ψ_* d)`. -/
def frobeniusTwistCompToFixedRank (d : σ →₀ ℤ) :
    𝔇.frobeniusTwist n ⋙ IwahoriBundle.toFixedRank 𝔇.divisor n d ≅
      IwahoriBundle.toFixedRank 𝔇.divisor n (d.mapDomain 𝔇.index) ⋙
        FiniteLocallyFreeSheaf.FixedRank.pullback
          (partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha) :=
  IwahoriBundle.pullbackCompToFixedRank _ _ _ d

/-- On the underlying modules, `frobeniusTwistCompToFixedRank` is the comparison of the pullbacks of
modules and of vector bundles. -/
@[simp]
theorem frobeniusTwistCompToFixedRank_hom_app_hom_hom (d : σ →₀ ℤ) (E : IwahoriBundle 𝔇.divisor n) :
    ((𝔇.frobeniusTwistCompToFixedRank n d).hom.app E).hom.hom =
      (FiniteLocallyFreeSheaf.pullbackCompιIso
        (partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha)).inv.app
          ((IwahoriBundle.toFixedRank 𝔇.divisor n (d.mapDomain 𝔇.index)).obj E).obj :=
  IwahoriBundle.pullbackCompToFixedRank_hom_app_hom_hom _ _ _ d E

/-- On the underlying modules, the inverse of `frobeniusTwistCompToFixedRank` is the comparison of
the pullbacks of vector bundles and of modules. -/
@[simp]
theorem frobeniusTwistCompToFixedRank_inv_app_hom_hom (d : σ →₀ ℤ) (E : IwahoriBundle 𝔇.divisor n) :
    ((𝔇.frobeniusTwistCompToFixedRank n d).inv.app E).hom.hom =
      (FiniteLocallyFreeSheaf.pullbackCompιIso
        (partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha)).hom.app
          ((IwahoriBundle.toFixedRank 𝔇.divisor n (d.mapDomain 𝔇.index)).obj E).obj :=
  IwahoriBundle.pullbackCompToFixedRank_inv_app_hom_hom _ _ _ d E

/-- **The Frobenius twist and the fractional twists** commute up to the map `ψ` of the index set:
`(τE)⟦v⟧ ≅ τ(E⟦ψ_* v⟧)`. -/
def frobeniusTwistShiftIso (v : σ →₀ ℤ) :
    𝔇.frobeniusTwist n ⋙ shiftFunctor (IwahoriBundle 𝔇.divisor n) v ≅
      shiftFunctor (IwahoriBundle 𝔇.divisor n) (v.mapDomain 𝔇.index) ⋙ 𝔇.frobeniusTwist n :=
  IwahoriBundle.pullbackShiftIso _ _ _ v

/-- The members of the comparison `(τE)⟦v⟧ ≅ τ(E⟦ψ_* v⟧)` are pullbacks of maps of `E`, which
identify the indices. -/
theorem frobeniusTwistShiftIso_hom_app_hom_app (E : IwahoriBundle 𝔇.divisor n) {v d : σ →₀ ℤ}
    (g : (d + v).mapDomain 𝔇.index ⟶ d.mapDomain 𝔇.index + v.mapDomain 𝔇.index) :
    ((𝔇.frobeniusTwistShiftIso n v).hom.app E).hom.app d =
      (Scheme.Modules.pullback (partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha)).map
        (E.obj.map g) :=
  IwahoriBundle.pullbackShiftIso_hom_app_hom_app _ _ _ E g

/-- The members of the comparison `τ(E⟦ψ_* v⟧) ≅ (τE)⟦v⟧` are pullbacks of maps of `E`, which
identify the indices. -/
theorem frobeniusTwistShiftIso_inv_app_hom_app (E : IwahoriBundle 𝔇.divisor n) {v d : σ →₀ ℤ}
    (g : d.mapDomain 𝔇.index + v.mapDomain 𝔇.index ⟶ (d + v).mapDomain 𝔇.index) :
    ((𝔇.frobeniusTwistShiftIso n v).inv.app E).hom.app d =
      (Scheme.Modules.pullback (partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha)).map
        (E.obj.map g) :=
  IwahoriBundle.pullbackShiftIso_inv_app_hom_app _ _ _ E g

section OfDivisors

variable (ha f S) (D : σ → X.IdealSheafData)

/-- The pullback along the projection `S × X ⟶ X` of an Iwahori bundle on `X` along closed
subschemes `Dᵢ`. It is an Iwahori bundle along the `S × Dᵢ`. -/
-- The body is exposed because `pullbackIwahoriBundle_obj_obj_map`,
-- `pullbackIwahoriBundle_map_hom_app` and the lemmas on `pullbackIwahoriBundleCompFrobeniusTwist`
-- compare morphisms between members of the pullback with pullbacks of morphisms between members of
-- `E`; without it these statements are not type-correct.
@[expose]
def pullbackIwahoriBundle : IwahoriBundle D n ⥤ IwahoriBundle (ofDivisors ha f S D).divisor n :=
  IwahoriBundle.pullback n (IsPullback.of_hasPullback S.hom f).flip id fun _ ↦ rfl

variable {D} in
/-- The members of the pullback to `S × X` of an Iwahori bundle on `X` are the pullbacks of its
members. The index is `d`, written as the image of `d` under the identity of the index set. -/
@[simp]
theorem pullbackIwahoriBundle_obj_obj_obj (E : IwahoriBundle D n) (d : σ →₀ ℤ) :
    ((pullbackIwahoriBundle ha f S n D).obj E).obj.obj d =
      (Scheme.Modules.pullback (pullback.snd S.hom f)).obj (E.obj.obj (d.mapDomain id)) :=
  (rfl)

variable {D} in
/-- The maps of the chain of the pullback to `S × X` of an Iwahori bundle on `X` are the pullbacks
of its maps. -/
theorem pullbackIwahoriBundle_obj_obj_map (E : IwahoriBundle D n) {d d' : σ →₀ ℤ} (g : d ⟶ d')
    (g' : d.mapDomain id ⟶ d'.mapDomain id) :
    ((pullbackIwahoriBundle ha f S n D).obj E).obj.map g =
      (Scheme.Modules.pullback (pullback.snd S.hom f)).map (E.obj.map g') :=
  IwahoriBundle.pullback_obj_obj_map _ _ _ E g g'

variable {D} in
/-- The components of the pullback to `S × X` of a morphism are the pullbacks of its components. -/
@[simp]
theorem pullbackIwahoriBundle_map_hom_app {E F : IwahoriBundle D n} (φ : E ⟶ F) (d : σ →₀ ℤ) :
    ((pullbackIwahoriBundle ha f S n D).map φ).hom.app d =
      (Scheme.Modules.pullback (pullback.snd S.hom f)).map (φ.hom.app (d.mapDomain id)) :=
  (rfl)

/-- An Iwahori bundle pulled back from `X` is isomorphic to its Frobenius twist, since the
projection `S × X ⟶ X` does not change under composition with `Frob_S × id_X`. -/
def pullbackIwahoriBundleCompFrobeniusTwist :
    pullbackIwahoriBundle ha f S n D ⋙ (ofDivisors ha f S D).frobeniusTwist n ≅
      pullbackIwahoriBundle ha f S n D :=
  IwahoriBundle.pullbackCompIsoOfEq _ _ _ _ _ _ (partialFrobenius_fst _ ha) rfl

/-- The members of the isomorphism of an Iwahori bundle pulled back from `X` with its Frobenius
twist are the comparisons of pullbacks of modules, followed by the identification of the indices. -/
theorem pullbackIwahoriBundleCompFrobeniusTwist_hom_app_hom_app (E : IwahoriBundle D n) {d : σ →₀ ℤ}
    (g : (d.mapDomain id).mapDomain id ⟶ d.mapDomain id) :
    ((pullbackIwahoriBundleCompFrobeniusTwist ha f S n D).hom.app E).hom.app d =
      (Scheme.Modules.pullbackCompIsoOfEq (partialFrobenius_fst
        (IsPullback.of_hasPullback S.hom f).flip ha)).hom.app _ ≫
          (Scheme.Modules.pullback (pullback.snd S.hom f)).map (E.obj.map g) :=
  IwahoriBundle.pullbackCompIsoOfEq_hom_app_hom_app _ _ _ _ _ _ _ _ E g

/-- The members of the inverse isomorphism, from an Iwahori bundle pulled back from `X` to its
Frobenius twist. -/
theorem pullbackIwahoriBundleCompFrobeniusTwist_inv_app_hom_app (E : IwahoriBundle D n) {d : σ →₀ ℤ}
    (g : d.mapDomain id ⟶ (d.mapDomain id).mapDomain id) :
    ((pullbackIwahoriBundleCompFrobeniusTwist ha f S n D).inv.app E).hom.app d =
      (Scheme.Modules.pullback (pullback.snd S.hom f)).map (E.obj.map g) ≫
        (Scheme.Modules.pullbackCompIsoOfEq (partialFrobenius_fst
          (IsPullback.of_hasPullback S.hom f).flip ha)).inv.app _ :=
  IwahoriBundle.pullbackCompIsoOfEq_inv_app_hom_app _ _ _ _ _ _ _ _ E g

end OfDivisors

/-- **Divisors permuted by Frobenius have the same degree.** If `D_{ψ i}` is finite over `S`, then
`D_{ψ i}` and `Dᵢ` have the same degree over every point of `S`, since `Frob_S` fixes the points of
`S`. -/
theorem finrank_divisor_index_subschemeι_comp_fst (i : σ)
    [IsFinite ((𝔇.divisor (𝔇.index i)).subschemeι ≫ pullback.fst S.hom f)] (s : S.left) :
    ((𝔇.divisor (𝔇.index i)).subschemeι ≫ pullback.fst S.hom f).finrank s =
      ((𝔇.divisor i).subschemeι ≫ pullback.fst S.hom f).finrank s := by
  have h := (𝔇.divisor (𝔇.index i)).finrank_comap_of_isPullback _ _ _ _
    (isPullback_partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha) s
  rwa [𝔇.comap_divisor, qPowerFrobenius_eq_iterated, iterateFrobenius_apply, eq_comm] at h

end FrobeniusDivisors

end

end TauCeti.AlgebraicGeometry
