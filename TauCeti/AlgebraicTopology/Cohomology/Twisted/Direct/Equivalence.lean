/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Functoriality
public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.HomotopyInvariance

/-!
# Relative cohomology with values in a local system and homotopy equivalences of pairs

A map of topological pairs `f : (X, A) ⟶ (Y, B)` whose ambient and subspace components are
homotopy equivalences induces a quasi-isomorphism of relative singular cochains with values in a
local system `L` on `Y` (`TopPair.quasiIso_directCochainComplexMap_of_homotopyEquiv`), hence
isomorphisms `Hⁿ(Y, B; L) ≅ Hⁿ(X, A; f*L)` on relative cohomology in every degree
(`TopPair.isIso_directCohomologyMap_of_homotopyEquiv`). The two homotopy inverses need not commute
with the inclusions. In particular a homotopy inverse in the category of pairs suffices
(`TopPair.isIso_directCohomologyMap_of_homotopyInverse`), and an isomorphism of pairs induces
isomorphisms on relative cohomology (`TopPair.isIso_directCohomologyMap_of_isIso_hom`). Neither
pair needs to be a cofibration or to have the homotopy type of a CW pair, and no hypothesis is
made on the fibres of `L`.

The proof is the five lemma for relative cochains
(`TopPair.quasiIso_directCochainComplexMap_of_quasiIso`), whose two inputs are absolute homotopy
invariance (`ContinuousMap.HomotopyEquiv.isIso_cohomologyPullback`) for the ambient spaces, with
values in `L`, and for the subspaces, with values in the restriction `L|B`. This is the
cohomological counterpart of `TauCeti.LocalCoefficientSystem.isIso_relativeTwistedHomologyMap`,
with values in `L` itself rather than in its dual.

It is one of the two inputs, with excision, of the comparison of the cellular cochain groups
`Hⁿ(Xⁿ, Xⁿ⁻¹; L)` (`TauCeti.directCellularCochainGroup`) with the cohomology of the disks of the
cells: a skeletal pair is first thickened, and the thickening is a homotopy equivalence of pairs
(`TauCeti.isIso_directCohomologyMap_skeletonPairToNeighborhood`).

## Main results

In the namespace `TopPair`:

* `quasiIso_directCochainComplexMap_of_homotopyEquiv`: a map of pairs whose components are homotopy
  equivalences induces a quasi-isomorphism of relative cochains with values in a local system.
* `isIso_directCohomologyMap_of_homotopyEquiv`: the same on relative cohomology.
* `isIso_directCohomologyMap_of_homotopyInverse`: a homotopy inverse in the category of pairs
  suffices.
* `isIso_directCohomologyMap_of_isIso_hom`: an isomorphism of pairs induces isomorphisms on
  relative cohomology.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.H.
* G. W. Whitehead, *Elements of Homotopy Theory*, GTM 61, Springer, 1978, Chapter VI.
-/

public section

noncomputable section

open CategoryTheory TauCeti TauCeti.LocalCoefficientSystem

universe u v w

namespace TopPair

variable {R : Type u} [Ring R] {P Q : TopPair.{v}} (f : P ⟶ Q)
  (L : LocalCoefficientSystem.{u, v, max v w} R Q.fst)

/-- **Relative cochains with values in a local system are invariant under homotopy equivalences
of pairs.** A map of pairs whose ambient and subspace components are homotopy equivalences induces
a quasi-isomorphism of relative cochains with values in `L`. No compatibility of the homotopy
inverses with the inclusions is needed. -/
theorem quasiIso_directCochainComplexMap_of_homotopyEquiv
    (e : ContinuousMap.HomotopyEquiv P.fst Q.fst) (eSub : ContinuousMap.HomotopyEquiv P.snd Q.snd)
    (he : e.toFun = (Hom.fst f).hom) (heSub : eSub.toFun = (Hom.snd f).hom) :
    QuasiIso (directCochainComplexMap f L) := by
  have : QuasiIso (cochainComplexPullback (Hom.fst f) L) :=
    (quasiIso_iff _).2 fun n ↦ (quasiIsoAt_iff_isIso_homologyMap _ n).2 (by
      have h := e.isIso_cohomologyPullback L n
      rwa [he, TopCat.ofHom_hom, cohomologyPullback_eq] at h)
  have : QuasiIso (cochainComplexPullback (Hom.snd f) (Q.subspaceSystem L)) :=
    (quasiIso_iff _).2 fun n ↦ (quasiIsoAt_iff_isIso_homologyMap _ n).2 (by
      have h := eSub.isIso_cohomologyPullback (Q.subspaceSystem L) n
      rwa [heSub, TopCat.ofHom_hom, cohomologyPullback_eq] at h)
  exact quasiIso_directCochainComplexMap_of_quasiIso f L

/-- **Relative cohomology with values in a local system is invariant under homotopy equivalences
of pairs.** A map of pairs `f : (X, A) ⟶ (Y, B)` whose ambient and subspace components are homotopy
equivalences induces isomorphisms `Hⁿ(Y, B; L) ≅ Hⁿ(X, A; f*L)` in every degree. -/
theorem isIso_directCohomologyMap_of_homotopyEquiv
    (e : ContinuousMap.HomotopyEquiv P.fst Q.fst) (eSub : ContinuousMap.HomotopyEquiv P.snd Q.snd)
    (he : e.toFun = (Hom.fst f).hom) (heSub : eSub.toFun = (Hom.snd f).hom) (n : ℕ) :
    IsIso (directCohomologyMap f L n) := by
  have := quasiIso_directCochainComplexMap_of_homotopyEquiv f L e eSub he heSub
  exact (quasiIsoAt_iff_isIso_homologyMap _ n).1 inferInstance

/-- A homotopy inverse of a map of pairs `f : (X, A) ⟶ (Y, B)` makes the induced map
`Hⁿ(Y, B; L) ⟶ Hⁿ(X, A; f*L)` on relative cohomology with values in a local system an
isomorphism. -/
theorem isIso_directCohomologyMap_of_homotopyInverse (g : Q ⟶ P)
    (H : TopPair.Homotopic (f ≫ g) (𝟙 P)) (K : TopPair.Homotopic (g ≫ f) (𝟙 Q)) (n : ℕ) :
    IsIso (directCohomologyMap f L n) :=
  isIso_directCohomologyMap_of_homotopyEquiv f L
    { toFun := (Hom.fst f).hom
      invFun := (Hom.fst g).hom
      left_inv := ⟨H.some.fst⟩
      right_inv := ⟨K.some.fst⟩ }
    { toFun := (Hom.snd f).hom
      invFun := (Hom.snd g).hom
      left_inv := ⟨H.some.snd⟩
      right_inv := ⟨K.some.snd⟩ } rfl rfl n

/-- An isomorphism of pairs induces isomorphisms on relative cohomology with values in a local
system, with the source system pulled back along its ambient component. -/
instance isIso_directCohomologyMap_of_isIso_hom [IsIso f] (n : ℕ) :
    IsIso (directCohomologyMap f L n) :=
  isIso_directCohomologyMap_of_homotopyInverse f L (inv f)
    ⟨IsIso.hom_inv_id f ▸ TopPair.Homotopy.refl _⟩ ⟨IsIso.inv_hom_id f ▸ TopPair.Homotopy.refl _⟩ n

end TopPair
