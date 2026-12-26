/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FiniteEtale.EtaleLocallySplit
public import TauCeti.AlgebraicGeometry.FiniteEtale.Sheaf.Pullback
public import TauCeti.AlgebraicGeometry.Sites.Etale.LocallyConstant.Basic

/-!
# Sheaves of sections of finite étale covers are finite locally constant

Let `X` be a finite étale scheme over a scheme `S`. Its étale sheaf of sections
`TauCeti.FiniteEtaleScheme.toSheaf S X`, `U ↦ Hom_S(U, X)`, is locally constant with finite values
on the small étale site of `S` (`TauCeti.FiniteEtaleScheme.isLocallyConstantIn_toSheaf`).

Indeed, every point of `S` has an affine étale neighbourhood `g : U ⟶ S` over which `X` becomes a
trivial cover with a finite set `M` of sheets
(`TauCeti.FiniteEtaleScheme.exists_pullback_iso_trivialCover`). Pulling the sheaf of sections back
along `g` gives the sheaf of sections of the base change
(`AlgebraicGeometry.Scheme.Hom.toSheafCompSmallEtalePullbackIso`), and the sheaf of sections of the
trivial cover is the constant sheaf with value `M`
(`TauCeti.FiniteEtaleScheme.toSheafTrivialCoverIso`). No hypothesis on `S` is needed.

This is one half of the description of finite locally constant étale sheaves of sets as the sheaves
of sections of finite étale covers (SGA 4, Exposé IX, Proposition 2.2; Stacks, Lemma 03RV), which
together with the full faithfulness of `toSheaf` identifies finite étale covers with finite
locally constant sheaves.

## Main results

* `TauCeti.FiniteEtaleScheme.isLocallyConstantIn_toSheaf`: the sheaf of sections of a finite
  étale scheme is locally constant with finite values.

## References

* M. Artin, A. Grothendieck, J.-L. Verdier, *SGA 4*, Exposé IX, Proposition 2.2.
* The Stacks Project, [Tag 03RV](https://stacks.math.columbia.edu/tag/03RV).
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace TauCeti.FiniteEtaleScheme

/-- **Finite étale covers are finite locally constant sheaves.** The étale sheaf of sections of a
finite étale `S`-scheme `X` is locally constant with finite values: every point of `S` lies in the
image of an étale `U ⟶ S` over which the sheaf of sections of `X` is the constant sheaf on a finite
set. -/
@[stacks 03RV]
theorem isLocallyConstantIn_toSheaf {S : Scheme.{u}} (X : FiniteEtaleScheme S) :
    ((toSheaf S).obj X).IsLocallyConstantIn (Scheme.smallEtaleTopology S)
      fun M : Type u ↦ Finite M := by
  choose A g hg a ha M hM e using exists_pullback_iso_trivialCover X
  have : ∀ s, Etale (g s) := hg
  refine Sheaf.IsLocallyConstantIn.of_etaleCover_constantSheaf g
    (Set.eq_univ_of_forall fun s ↦ Set.mem_iUnion.mpr ⟨s, a s, ha s⟩) fun s ↦
      ⟨M s, hM s, ⟨(Scheme.Hom.toSheafCompSmallEtalePullbackIso (g s)).app X ≪≫
        (toSheaf _).mapIso (e s).some ≪≫ toSheafTrivialCoverIso _ _⟩⟩

end TauCeti.FiniteEtaleScheme
