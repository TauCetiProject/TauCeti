/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.LocalCoefficients.Relative.Basic
public import TauCeti.AlgebraicTopology.Singular.Cubical.Naturality
public import TauCeti.AlgebraicTopology.Singular.Fibration.Cubical.Serre
public import TauCeti.AlgebraicTopology.Singular.Fibration.FiberComponents.Naturality

/-!
# Maps of cubical Serre spectral sequences

A map over a cellular map of bases acts on the cubical Serre spectral sequence by the actual
map of normalized cubical chains on total spaces. Over a fixed base, we compute this action on
`E¹` as the sum of the maps on fibre homology over the centres of cells. On the bottom row of
`E²` we identify it with change of coefficients on **cubical** homology of the base pair. The
coefficients are the local system of zeroth homology of the fibres, not necessarily constant:
a map can permute or identify components even when it acts over the identity of the base.

These are the cubical counterparts of `TauCeti.TopCat.serreSpectralSequenceMap`,
`TauCeti.TopCat.serreSpectralSequenceFirstPageXIsoSigma_hom_naturality` and
`TauCeti.TopCat.serreSpectralSequenceSecondPageXRowZeroIsoTwistedHomology_hom_naturality`.
The comparison lets one track maps of total spaces in the fibration theorem with DG coefficients.

## References

* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Chapter II.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Chapter 7.
-/

public section

noncomputable section

universe u

open CategoryTheory Set Topology Topology.RelCWComplex

namespace TauCeti.TopCat

variable {E E' B : _root_.TopCat.{u}} [T2Space B] (C : Set B) {D : Set B} [RelCWComplex C D]
  {p : E ⟶ B} {f : E ⟶ E'}

section Cellular

variable {B' : _root_.TopCat.{u}} [T2Space B'] (C' : Set B') {D' : Set B'} [RelCWComplex C' D']
  {p' : E' ⟶ B'} {g : B ⟶ B'} (R : Type u) [Ring R]

/-- The map of cubical Serre spectral sequences induced by a map over a cellular map `g`,
using the preimages of the skeleta as filtrations. No fibration hypothesis is needed. -/
abbrev cubicalSerreSpectralSequenceMap (hfg : f ≫ p' = p ≫ g)
    (hg : ∀ n : ℕ, MapsTo g (skeletonLT C n) (skeletonLT C' n)) :
    cubicalSerreSpectralSequence C p R ⟶ cubicalSerreSpectralSequence C' p' R :=
  cubicalFilteredSpaceSpectralSequenceMap R (monotone_preimageSkeleton p)
    (monotone_preimageSkeleton p') f
    (mapsTo_preimageSkeleton_of_mapsTo_skeletonLT
      (by rw [← TopCat.coe_comp, hfg, TopCat.coe_comp]) hg)

end Cellular

variable {p' : E' ⟶ B} (hp : serreFibrations p) (hp' : serreFibrations p') (R : Type u) [Ring R]

/-- A map of total spaces over the same base induces a map of cubical Serre spectral sequences. -/
abbrev cubicalSerreSpectralSequenceMapOver (hf : f ≫ p' = p) :
    cubicalSerreSpectralSequence C p R ⟶ cubicalSerreSpectralSequence C p' R :=
  cubicalSerreSpectralSequenceMap C C R (g := 𝟙 B) (hf.trans (Category.comp_id p).symm)
    fun _ ↦ by rw [TopCat.coe_id]; exact mapsTo_id _

variable {C}

include hp hp' in
/-- A map of Serre fibrations inducing homology isomorphisms on the fibres over the centres of
all relative cells induces an isomorphism of cubical Serre spectral sequences from the first page
on. -/
theorem isIso_cubicalSerreSpectralSequenceMapOver (hf : f ≫ p' = p)
    (hfib : ∀ k (j : cell C k) (q : ℕ), IsIso (((AlgebraicTopology.singularHomologyFunctor
      (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).map (f.preimageMap hf {map k j 0}))) :
    IsIso (cubicalSerreSpectralSequenceMapOver C R hf) :=
  (isIso_cubicalFilteredSpaceSpectralSequenceMap_iff _ _ _ _ _).2
    (isIso_serreSpectralSequenceMapOver hp hp' R hf hfib)

include hp hp' in
/-- On `E¹_{k,q}` a map over the base acts by the maps on `Hq` of the fibres over the centres
of the `k`-cells. -/
@[reassoc]
theorem cubicalSerreSpectralSequenceFirstPageXIsoSigma_hom_naturality (hf : f ≫ p' = p)
    (k q : ℕ) (pq : ℤ × ℤ) (hb : pq.2 = k - 1) (ha : pq.1 + pq.2 = -(q + k : ℕ)) :
    ((cubicalSerreSpectralSequenceMapOver C R hf).hom 2 le_rfl).f pq ≫
        (cubicalSerreSpectralSequenceFirstPageXIsoSigma C R hp' k q pq hb ha).hom =
      (cubicalSerreSpectralSequenceFirstPageXIsoSigma C R hp k q pq hb ha).hom ≫
        Limits.Sigma.map fun j ↦ ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R)
          q).obj (ModuleCat.of R R)).map (f.preimageMap hf {map k j 0}) := by
  simp only [cubicalSerreSpectralSequenceFirstPageXIsoSigma_hom, Category.assoc,
    cubicalSerreSpectralSequenceMapOver, cubicalSerreSpectralSequenceMap,
    singularCubicalSpectralSequencePageXIso_inv_naturality_assoc]
  exact congrArg (_ ≫ ·) (serreSpectralSequenceFirstPageXIsoSigma_hom_naturality hp hp' R hf
    k q pq hb ha)

variable (C)

/-- **The bottom row of the cubical Serre spectral sequence.** The object `E²_{n,0}` (page `3`)
is relative cubical homology of `(C, D)` with the path-transport system `H₀(F; R)`. -/
def cubicalSerreSpectralSequenceSecondPageXRowZeroIsoTwistedCubicalHomology (n : ℕ)
    (pq : ℤ × ℤ) (hb : pq.2 = n - 1) (ha : pq.1 + pq.2 = -n) :
    ((cubicalSerreSpectralSequence C p R).page 3).X pq ≅
      (complexBasePair C).twistedCubicalHomology (serreFiberLocalSystemOn C R hp 0) n :=
  (singularCubicalSpectralSequencePageXIso R (monotone_preimageSkeleton (C := C) p) 3
    (by decide) pq).symm ≪≫
    serreSpectralSequenceSecondPageXRowZeroIsoTwistedHomology C hp R n pq hb ha ≪≫
    ((complexBasePair C).twistedCubicalSingularHomologyIso
      (serreFiberLocalSystemOn C R hp 0) n).symm

/-- The bottom-row identification uses the inverse page comparison on the total space and the
inverse relative comparison with local coefficients on the base. -/
lemma cubicalSerreSpectralSequenceSecondPageXRowZeroIsoTwistedCubicalHomology_hom (n : ℕ)
    (pq : ℤ × ℤ) (hb : pq.2 = n - 1) (ha : pq.1 + pq.2 = -n) :
    (cubicalSerreSpectralSequenceSecondPageXRowZeroIsoTwistedCubicalHomology C hp R n pq hb
        ha).hom =
      (singularCubicalSpectralSequencePageXIso R (monotone_preimageSkeleton (C := C) p) 3
        (by decide) pq).inv ≫
      (serreSpectralSequenceSecondPageXRowZeroIsoTwistedHomology C hp R n pq hb ha).hom ≫
      ((complexBasePair C).twistedCubicalSingularHomologyIso
        (serreFiberLocalSystemOn C R hp 0) n).inv :=
  (rfl)

/-- On the bottom row of `E²` the cubical map over `B` is change of coefficients by the induced
map on fibre components. -/
@[reassoc]
theorem cubicalSerreSpectralSequenceSecondPageXRowZeroIsoTwistedCubicalHomology_hom_naturality
    (hf : f ≫ p' = p) (n : ℕ) (pq : ℤ × ℤ) (hb : pq.2 = n - 1) (ha : pq.1 + pq.2 = -n) :
    ((cubicalSerreSpectralSequenceMapOver C R hf).hom 3).f pq ≫
        (cubicalSerreSpectralSequenceSecondPageXRowZeroIsoTwistedCubicalHomology C hp' R n pq hb
          ha).hom =
      (cubicalSerreSpectralSequenceSecondPageXRowZeroIsoTwistedCubicalHomology C hp R n pq hb
          ha).hom ≫
        HomologicalComplex.homologyMap ((complexBasePair C).twistedCubicalChainComplexCoefficientMap
          (serreFiberLocalSystemOnMap C R hp hp' hf 0)) n := by
  rw [← cancel_mono ((complexBasePair C).twistedCubicalSingularHomologyIso
    (serreFiberLocalSystemOn C R hp' 0) n).hom]
  simp only [cubicalSerreSpectralSequenceSecondPageXRowZeroIsoTwistedCubicalHomology_hom,
    cubicalSerreSpectralSequenceMapOver, cubicalSerreSpectralSequenceMap, Category.assoc,
    TopPair.twistedCubicalSingularHomologyIso_hom_naturality, Iso.inv_hom_id,
    Category.comp_id, Iso.inv_hom_id_assoc,
    singularCubicalSpectralSequencePageXIso_inv_naturality_assoc]
  exact congrArg (_ ≫ ·)
    (serreSpectralSequenceSecondPageXRowZeroIsoTwistedHomology_hom_naturality C hp hp' R hf
      n pq hb ha)

end TauCeti.TopCat
