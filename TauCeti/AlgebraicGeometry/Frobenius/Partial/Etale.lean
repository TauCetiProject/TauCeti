/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import TauCeti.AlgebraicGeometry.Frobenius.Partial.Basic
import TauCeti.AlgebraicGeometry.Frobenius.Etale

/-!
# Partial Frobenius maps of étale schemes over a product

Let `k` be a finite field with `q` elements, `P = X ×_k Y` a product of `k`-schemes and `T` étale
over `P`. An endomorphism `F` of `T` over the partial Frobenius `id × Frob_Y` of `P` need not form a
cartesian square with it. This file proves that it does if `F` is a factor of the `q`-power
Frobenius of `T`, that is, if it commutes with an endomorphism `G` of `T` such that `F ≫ G` is this
Frobenius.

## Main results

* `AlgebraicGeometry.Scheme.isPullback_partialFrobenius_of_comp_eq_qPowerFrobenius`: the square
  formed by `F` and the partial Frobenius of `P` is cartesian.
* `AlgebraicGeometry.Scheme.isPullback_partialFrobenius_of_etale`: the square formed by the partial
  Frobenius maps of two products is cartesian for an étale product of morphisms.

## References

* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), 719–891, §8.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] {P X Y : Scheme.{u}}
  {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Spec (.of k)} {g : Y ⟶ Spec (.of k)}
  (h : IsPullback fst snd f g) {a : ℕ} (ha : Nat.card k = p ^ a)

/-- **Covers with commuting partial Frobenius maps.** Let `T` be étale over a product `X ×_k Y` over
a finite field, and `F` an endomorphism of `T` over the partial Frobenius `id × Frob_Y`. If `F`
commutes with an endomorphism `G`, for instance one over `Frob_X × id`, and `F ≫ G` is the `q`-power
Frobenius of `T`, then the square formed by `F` and `id × Frob_Y` is cartesian. -/
theorem isPullback_partialFrobenius_of_comp_eq_qPowerFrobenius {T : Scheme.{u}} (π : T ⟶ P)
    [Etale π] {F G : T ⟶ T} (hF : F ≫ π = π ≫ partialFrobenius h ha)
    (hcomm : F ≫ G = G ≫ F) (hFG : F ≫ G = qPowerFrobenius k (π ≫ fst ≫ f) a ha) :
    IsPullback F π π (partialFrobenius h ha) :=
  π.isPullback_of_comp_eq_iterateFrobenius π
    ((partialFrobenius_comp_partialFrobenius_flip h ha).trans (qPowerFrobenius_eq_iterated ..))
    hF (hFG.trans (qPowerFrobenius_eq_iterated ..))
    (hcomm.symm.trans (hFG.trans (qPowerFrobenius_eq_iterated ..)))

/-- **Partial Frobenius maps of étale products.** Let `π : X' ×_k Y' ⟶ X ×_k Y` be an étale morphism
of products over a finite field which lies over morphisms `X' ⟶ X` and `Y' ⟶ Y`. The square formed
by `π` and the partial Frobenius maps `id × Frob` of the two products is cartesian. -/
theorem isPullback_partialFrobenius_of_etale {P' X' Y' : Scheme.{u}} {fst' : P' ⟶ X'}
    {snd' : P' ⟶ Y'} {f' : X' ⟶ Spec (.of k)} {g' : Y' ⟶ Spec (.of k)}
    (h' : IsPullback fst' snd' f' g') {π : P' ⟶ P} [Etale π] {u : X' ⟶ X} {v : Y' ⟶ Y}
    (hu : π ≫ fst = fst' ≫ u) (hv : π ≫ snd = snd' ≫ v) :
    IsPullback (partialFrobenius h' ha) π π (partialFrobenius h ha) := by
  refine isPullback_partialFrobenius_of_comp_eq_qPowerFrobenius h ha π
    (partialFrobenius_naturality h ha h' hu hv) (partialFrobenius_comm h' ha) ?_
  rw [partialFrobenius_comp_partialFrobenius_flip, qPowerFrobenius_eq_iterated,
    qPowerFrobenius_eq_iterated]

end AlgebraicGeometry.Scheme
