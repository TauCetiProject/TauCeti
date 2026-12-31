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
* `FrobeniusDivisors.finrank_divisor_index`: `Dᵢ` and `D_{ψ i}` have the same degree over `S`.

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
@[expose, simps]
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

variable (ha) in
/-- The graphs of the points `Frob_S^i ≫ y`, for `i` modulo `N`, where `y : S ⟶ X` is a point with
`Frob_S^N ≫ y = y`. The map `ψ` is `i ↦ i - 1`. -/
-- The body is exposed so that instances about `ofPoints` apply.
@[expose]
def ofPeriodicPoint [IsSeparated f] (N : ℕ) [NeZero N] (y : S ⟶ Over.mk f)
    (hy : (End.of (qPowerFrobeniusOver k a ha S) ^ N).asHom ≫ y = y) :
    FrobeniusDivisors ha f S (ZMod N) :=
  ofPoints ha (fun i ↦ (End.of (qPowerFrobeniusOver k a ha S) ^ i.val).asHom ≫ y) (· - 1)
    fun i ↦ by
      have key (j : ℕ) : qPowerFrobeniusOver k a ha S ≫
          (End.of (qPowerFrobeniusOver k a ha S) ^ j).asHom ≫ y =
            (End.of (qPowerFrobeniusOver k a ha S) ^ (j + 1)).asHom ≫ y := by
        rw [pow_succ, End.mul_asHom, Category.assoc]
      rw [key]
      obtain rfl | hi := eq_or_ne i 0
      · obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
        rw [zero_sub, ZMod.val_neg_one, hy, ZMod.val_zero, pow_zero]
        exact (Category.id_comp y).symm
      · have h : 1 ≤ i.val := Nat.one_le_iff_ne_zero.mpr ((ZMod.val_ne_zero i).mpr hi)
        have hc : i - 1 = ((i.val - 1 : ℕ) : ZMod N) := by simp [Nat.cast_sub h]
        rw [hc, ZMod.val_natCast_of_lt ((Nat.sub_le _ _).trans_lt i.val_lt), Nat.sub_add_cancel h]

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
instance isIso_ofPoints_divisor [IsSeparated f] (y : σ → (S ⟶ Over.mk f)) (ψ : σ → σ)
    (hy : ∀ i, qPowerFrobeniusOver k a ha S ≫ y (ψ i) = y i) (i : σ) :
    IsIso (((ofPoints ha y ψ hy).divisor i).subschemeι ≫ pullback.fst S.hom f) :=
  have := (graphSection (y i)).isClosedImmersion_of_comp_eq_id (graphSection_fst (y i))
  (graphSection (y i)).isIso_ker_subschemeι_comp (graphSection_fst (y i))

/-- The graph of a point maps isomorphically to `S`. -/
instance isIso_ofPeriodicPoint_divisor [IsSeparated f] (N : ℕ) [NeZero N] (y : S ⟶ Over.mk f)
    (hy : (End.of (qPowerFrobeniusOver k a ha S) ^ N).asHom ≫ y = y) (i : ZMod N) :
    IsIso (((ofPeriodicPoint ha N y hy).divisor i).subschemeι ≫ pullback.fst S.hom f) :=
  isIso_ofPoints_divisor _ _ _ i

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

section OfDivisors

variable (ha f S) (D : σ → X.IdealSheafData)

/-- The pullback along the projection `S × X ⟶ X` of an Iwahori bundle on `X` along closed
subschemes `Dᵢ`. It is an Iwahori bundle along the `S × Dᵢ`. -/
-- The body is exposed so that the lemmas on `IwahoriBundle.pullback` apply.
@[expose]
def pullbackOfDivisors : IwahoriBundle D n ⥤ IwahoriBundle (ofDivisors ha f S D).divisor n :=
  IwahoriBundle.pullback n (IsPullback.of_hasPullback S.hom f).flip id fun _ ↦ rfl

/-- An Iwahori bundle pulled back from `X` is isomorphic to its Frobenius twist, since the
projection `S × X ⟶ X` does not change under composition with `Frob_S × id_X`. -/
def pullbackOfDivisorsCompFrobeniusTwist :
    pullbackOfDivisors ha f S n D ⋙ (ofDivisors ha f S D).frobeniusTwist n ≅
      pullbackOfDivisors ha f S n D :=
  IwahoriBundle.pullbackIsoOfCompEq _ _ _ _ _ _ (partialFrobenius_fst _ ha) rfl

/-- The members of the isomorphism of an Iwahori bundle pulled back from `X` with its Frobenius
twist are the comparisons of pullbacks of modules, followed by the identification of the indices. -/
theorem pullbackOfDivisorsCompFrobeniusTwist_hom_app_hom_app (E : IwahoriBundle D n) {d : σ →₀ ℤ}
    (g : (d.mapDomain id).mapDomain id ⟶ d.mapDomain id) :
    ((pullbackOfDivisorsCompFrobeniusTwist ha f S n D).hom.app E).hom.app d =
      (Scheme.Modules.pullbackCompIsoOfEq (partialFrobenius_fst
        (IsPullback.of_hasPullback S.hom f).flip ha)).hom.app _ ≫
          (Scheme.Modules.pullback (pullback.snd S.hom f)).map (E.obj.map g) :=
  IwahoriBundle.pullbackIsoOfCompEq_hom_app_hom_app _ _ _ _ _ _ _ _ E g

end OfDivisors

/-- **Divisors permuted by Frobenius have the same degree.** If the `Dᵢ` are finite over `S`, then
`D_{ψ i}` and `Dᵢ` have the same degree over every point of `S`, since `Frob_S` fixes the points of
`S`. -/
theorem finrank_divisor_index [∀ i, IsFinite ((𝔇.divisor i).subschemeι ≫ pullback.fst S.hom f)]
    (i : σ) (s : S.left) :
    ((𝔇.divisor (𝔇.index i)).subschemeι ≫ pullback.fst S.hom f).finrank s =
      ((𝔇.divisor i).subschemeι ≫ pullback.fst S.hom f).finrank s := by
  have h := (𝔇.divisor (𝔇.index i)).finrank_comap_of_isPullback _ _ _ _
    (isPullback_partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha) s
  rwa [𝔇.comap_divisor, qPowerFrobenius_eq_iterated, iterateFrobenius_apply, eq_comm] at h

end FrobeniusDivisors

end

end TauCeti.AlgebraicGeometry
