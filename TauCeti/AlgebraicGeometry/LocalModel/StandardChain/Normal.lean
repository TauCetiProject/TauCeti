/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import TauCeti.AlgebraicGeometry.LocalModel.StandardChain.Basic
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import TauCeti.AlgebraicGeometry.LocalModel.StandardChain.GenericFiber
import TauCeti.AlgebraicGeometry.LocalModel.StandardChain.Rank.One
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Normal
import TauCeti.AlgebraicGeometry.Schubert.AffineFlag.Forget
import TauCeti.AlgebraicGeometry.SpecialFiber.Normal

/-!
# Normality of the standard chain incidence scheme in quotient rank one

Let `O` be a commutative ring, `π ∈ O`, and let `a : Fin r → Fin h` be strictly increasing. This
file proves that the base change of the incidence scheme
`TauCeti.AlgebraicGeometry.standardChainScheme O π 1 a` to a discrete valuation ring `S` over `O`
in which `π` is not zero is normal. In particular the Drinfeld case of the Iwahori local model of
`GL_h`, over a discrete valuation ring `O` with uniformizer `π`, stays normal after every extension
of discrete valuation rings. If the extension is ramified, regularity is usually lost: a node
`c_0 c_1 = π` becomes `c_0 c_1 = u ϖ ^ e` with `u` a unit, `ϖ` a uniformizer and `e ≥ 2`.

The base change is flat over `S`, its generic fibre is a Grassmannian, and its special fibre is
reduced, so the criterion for normality over a discrete valuation ring applies.

## Main results

* `TauCeti.AlgebraicGeometry.isNormalScheme_pullback_standardChainScheme_one_hom`: the base change
  to a discrete valuation ring in which `π` is not zero is normal.
* `TauCeti.AlgebraicGeometry.isNormalScheme_standardChainScheme_one_left`: over a discrete valuation
  ring in which `π` is not zero, the incidence scheme is normal.

## References

* M. Rapoport, Th. Zink, *On the Drinfeld moduli problem of p-divisible groups*, Camb. J. Math. 5
  (2017), Corollary 5.6 of [arXiv:1408.4071v2](https://arxiv.org/abs/1408.4071v2), for the normality
  of the Drinfeld model. The proof there, from flatness, normality of the generic fibre and
  reducedness of the special fibre, is the one used here over `S`.
-/

public section

universe u

open CategoryTheory Limits _root_.AlgebraicGeometry IsLocalRing

namespace TauCeti.AlgebraicGeometry

variable {h r : ℕ} {O : Type u} [CommRing O] {π : O} {a : Fin r → Fin h}

/-- **Normality in quotient rank one, after base change.** The base change of the incidence scheme
of a standard periodic lattice chain in quotient rank one to a discrete valuation ring `S` is
normal if `π` is not zero in `S`. The ring `O` is arbitrary, and `S` may be ramified over it. -/
theorem isNormalScheme_pullback_standardChainScheme_one_hom (ha : StrictMono a)
    (S : Type u) [CommRing S] [IsDomain S] [IsDiscreteValuationRing S] [Algebra O S]
    (hπ : algebraMap O S π ≠ 0) :
    IsNormalScheme (pullback (standardChainScheme O π 1 a).hom
      (Spec.map (CommRingCat.ofHom (algebraMap O S)))) := by
  let X := (standardChainScheme O π 1 a).hom
  let L := FractionRing S
  have := flat_standardChainScheme_one_hom π ha
  have : IsLocallyNoetherian (genericFiber O S X).left :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd X _)
  have : Flat (genericFiber O S X).hom := inferInstanceAs (Flat (pullback.snd X _))
  have hL : IsUnit (algebraMap O L π) := by
    rw [IsScalarTower.algebraMap_apply O S L, isUnit_iff_ne_zero]
    exact (map_ne_zero_iff _ (IsFractionRing.injective S L)).2 hπ
  have := smooth_pullback_snd_standardChainScheme_hom π a hL 1
  have : IsNormalScheme (genericFiber O L X).left := .of_smooth (pullback.snd X _)
  have : IsNormalScheme (genericFiber S L (genericFiber O S X).hom).left :=
    .of_isOpenImmersion (genericFiberTowerIso O S L X).hom
  have : IsReduced (genericFiber O (ResidueField S) X).left :=
    isReduced_pullback_standardChainScheme_one_hom (ResidueField S) π ha
  have : IsReduced (specialFiber S (genericFiber O S X).hom).left :=
    isReduced_of_isOpenImmersion (genericFiberTowerIso O S (ResidueField S) X).hom
  exact Scheme.Hom.isNormalScheme_of_isNormalScheme_genericFiber_of_isReduced_specialFiber
    (genericFiber O S X).hom L

/-- Over a discrete valuation ring in which `π` is not zero, the incidence scheme of a standard
periodic lattice chain in quotient rank one is normal. Here `π` need not be a uniformizer. -/
theorem isNormalScheme_standardChainScheme_one_left [IsDomain O] [IsDiscreteValuationRing O]
    (ha : StrictMono a) (hπ : π ≠ 0) : IsNormalScheme (standardChainScheme O π 1 a).left := by
  have := isNormalScheme_pullback_standardChainScheme_one_hom (π := π) ha O (by simpa)
  exact .of_isOpenImmersion (inv (pullback.fst (standardChainScheme O π 1 a).hom
    (Spec.map (CommRingCat.ofHom (algebraMap O O)))))

end TauCeti.AlgebraicGeometry
