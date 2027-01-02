/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Fibration.BaseRow

/-!
# Naturality of the row `t = 0` in terms of the cohomology of the base

For a Serre fibration `p : E ⟶ B` with path-connected fibres over a CW complex, the row `t = 0` of
the second page of the cohomological Serre spectral sequence is the singular cohomology of the
base, `E₂^{s,0} ≅ H^s(B; M)`
(`TauCeti.TopCat.serreCohomologySpectralSequenceSecondPageXIsoSingularCohomology`). A map `f` over
`B` between two such fibrations therefore acts on this row as the identity of `H^s(B; M)`. The
identification is the inverse of the projection from the spectral sequence of the skeletal
filtration of `B`, and pulling back along `p'` and then along `f` is pulling back along `p`
(`TauCeti.TopCat.serreCohomologySpectralSequenceProj_comp_mapOver`). In particular `f` induces an
isomorphism on this row whatever it does on the cohomology of the fibres.

## Main results

In the namespace `TauCeti.TopCat`:

* `serreCohomologySpectralSequenceProj_comp_mapOver`: the projections onto the base commute with
  the morphisms induced by maps over the base.
* `serreCohomologySpectralSequenceSecondPageXIsoSingularCohomology_hom_naturality_over`: a map over
  the base acts on the row `E₂^{s,0} ≅ H^s(B; M)` as the identity.

## References

* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  425–505, Chapter II.
* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge University Press, 2001,
  Section 5.1.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits Set Topology Topology.RelCWComplex

namespace TauCeti

namespace TopCat

variable {E E' B : _root_.TopCat.{u}} {p : E ⟶ B} {p' : E' ⟶ B} {f : E ⟶ E'} [T2Space B]
  (R : Type u) [Ring R] (k : Type*) [Ring k] [Linear k (ModuleCat.{u} R)] (M : ModuleCat.{u} R)

/-- **The projections onto the base commute with maps over the base.** For `f` over `B`, the
projection from the spectral sequence of the skeletal filtration of the base to that of `p'`,
followed by the morphism induced by `f`, is the projection to that of `p`: pulling back along `p'`
and then along `f` is pulling back along `p`. -/
@[reassoc (attr := simp)]
lemma serreCohomologySpectralSequenceProj_comp_mapOver (C : Set B) {D : Set B} [RelCWComplex C D]
    (hf : f ≫ p' = p) :
    serreCohomologySpectralSequenceProj p' R k M C ≫
        serreCohomologySpectralSequenceMapOver C R k M hf =
      serreCohomologySpectralSequenceProj p R k M C := by
  subst hf
  rw [serreCohomologySpectralSequenceProj_def, serreCohomologySpectralSequenceProj_def]
  exact (filteredSpaceCohomologySpectralSequenceMap_comp _ _ _ _ _ _ _ _ _ _ _).symm

/-- **A map over the base acts on the row `t = 0` of the second page as the identity.** Let `p` and
`p'` be Serre fibrations with path-connected fibres over a CW complex `B`, and `f` a map from `p` to
`p'` over `B`. Under the identifications `E₂^{s,0} ≅ H^s(B; M)` of
`TauCeti.TopCat.serreCohomologySpectralSequenceSecondPageXIsoSingularCohomology`, the morphism of
cohomological Serre spectral sequences induced by `f` is the identity of `H^s(B; M)`. -/
@[reassoc]
theorem serreCohomologySpectralSequenceSecondPageXIsoSingularCohomology_hom_naturality_over
    [CWComplex (univ : Set B)] (hp : serreFibrations p)
    (hconn : ∀ b, PathConnectedSpace (p.fiber b)) (hp' : serreFibrations p')
    (hconn' : ∀ b, PathConnectedSpace (p'.fiber b)) (hf : f ≫ p' = p) (s : ℕ) (st : ℤ × ℤ)
    (hs : st.1 = s) (ht : st.2 = 0) :
    ((serreCohomologySpectralSequenceMapOver univ R k M hf).hom 2).f st ≫
        (serreCohomologySpectralSequenceSecondPageXIsoSingularCohomology R k M hp hconn s st hs
          ht).hom =
      (serreCohomologySpectralSequenceSecondPageXIsoSingularCohomology R k M hp' hconn' s st hs
        ht).hom := by
  rw [← Iso.eq_comp_inv, ← Iso.inv_comp_eq,
    serreCohomologySpectralSequenceSecondPageXIsoSingularCohomology_inv,
    serreCohomologySpectralSequenceSecondPageXIsoSingularCohomology_inv,
    ← serreCohomologySpectralSequenceProj_comp_mapOver R k M univ hf]
  simp [-serreCohomologySpectralSequenceProj_comp_mapOver]

end TopCat

end TauCeti
