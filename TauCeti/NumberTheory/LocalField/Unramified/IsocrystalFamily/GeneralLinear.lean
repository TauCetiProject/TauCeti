/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Torsor
public import TauCeti.NumberTheory.LocalField.Unramified.IsocrystalFamily

/-!
# Families of `GLₙ`-isocrystals over the geometric point

Let `E` be a nonarchimedean local field with uniformizer `π`, and let `R` be the residue field of
`Breve E`, so that `L_R = Breve E`. A family of `G`-isocrystals over `R` is a `G`-torsor over
`Breve E` with a Frobenius. It has a class in Kottwitz's set `B(G)` as soon as its torsor has a
section (`TauCeti.MaxUnramifiedCompletion.kottwitzClass`).

For `G = GLₙ` every torsor over the field `Breve E` has a section, by Hilbert's Theorem 90
(`TauCeti.GeneralLinear.nonempty_algHom_of_isTorsor`). So every family of `GLₙ`-isocrystals over `R`
has a class in `B(GLₙ)`, and the functor `TauCeti.MaxUnramifiedCompletion.kottwitzFunctor` from the
groupoid of `B(GLₙ)` to these families is essentially surjective. Since it is fully faithful, it is
an equivalence: the families of `GLₙ`-isocrystals over `R` are classified by `B(GLₙ)`.

## Main results

* `TauCeti.MaxUnramifiedCompletion.nonempty_algHom_carrier_of_generalLinear`: the torsor of a family
  of `GLₙ`-isocrystals over `R` has a section.
* `TauCeti.MaxUnramifiedCompletion.essSurj_kottwitzFunctor_generalLinear`: every family of
  `GLₙ`-isocrystals over `R` is isomorphic to the isocrystal of a point of `GLₙ(Breve E)`.
* `TauCeti.MaxUnramifiedCompletion.isEquivalence_kottwitzFunctor_generalLinear`: the functor
  `kottwitzFunctor π` is an equivalence for `GLₙ`.

## References

* R. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), §3.
* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, §III.2.
-/

public section

open CategoryTheory ValuativeRel

namespace TauCeti.MaxUnramifiedCompletion

universe u

variable {E : Type u} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] (π : 𝒪[E]) [Fact (𝓂[E] = Ideal.span {π})]
  [Fact (π ∈ nonZeroDivisors 𝒪[E])] {n : ℕ}

/-- **The torsor of a family of `GLₙ`-isocrystals over the geometric point has a section**, by
Hilbert's Theorem 90 over the field `L_R ≃ Breve E`. So every such family has a class in
`B(GLₙ)` (`TauCeti.MaxUnramifiedCompletion.kottwitzClass`). -/
theorem nonempty_algHom_carrier_of_generalLinear
    (P : FrobeniusTorsor (GeneralLinear.coordinateHopfAlgebra E n)
      ((coefficientFrobenius.{u, u} π).app (geometricPoint E)).hom) :
    Nonempty (P.carrier →ₐ[(coefficientFunctor.{u, u} π).obj (geometricPoint E)]
      (coefficientFunctor.{u, u} π).obj (geometricPoint E)) :=
  GeneralLinear.nonempty_algHom_of_isTorsor P.isTorsor

/-- **Every family of `GLₙ`-isocrystals over the geometric point comes from `B(GLₙ)`**: it is
isomorphic to the trivial torsor with Frobenius `b σ` for a point `b` of `GLₙ(Breve E)`. Together
with full faithfulness, the functor `kottwitzFunctor π` is an equivalence for `GLₙ`
(`TauCeti.MaxUnramifiedCompletion.isEquivalence_kottwitzFunctor_generalLinear`). -/
instance essSurj_kottwitzFunctor_generalLinear :
    (kottwitzFunctor (H := GeneralLinear.coordinateHopfAlgebra E n) π).EssSurj :=
  ⟨fun P ↦ (essImage_kottwitzFunctor_iff π).2 (nonempty_algHom_carrier_of_generalLinear π P)⟩

/-- **The families of `GLₙ`-isocrystals over the geometric point are classified by `B(GLₙ)`**: the
functor `kottwitzFunctor π` is an equivalence for `GLₙ`, since it is fully faithful and
essentially surjective. -/
instance isEquivalence_kottwitzFunctor_generalLinear :
    (kottwitzFunctor (H := GeneralLinear.coordinateHopfAlgebra E n) π).IsEquivalence where

end TauCeti.MaxUnramifiedCompletion
