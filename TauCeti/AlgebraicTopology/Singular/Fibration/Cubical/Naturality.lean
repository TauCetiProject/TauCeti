/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Fibration.Cubical.Serre
public import TauCeti.AlgebraicTopology.Singular.Fibration.Naturality

/-!
# Naturality of the first page of the cubical Serre spectral sequence

Over a fixed base, a map of Serre fibrations acts on `E¹` by the sum of the maps on fibre
homology over the centres of cells. If these maps are isomorphisms, so is the induced map of
cubical Serre spectral sequences from the first page on.

These are the cubical counterparts of
`TauCeti.TopCat.serreSpectralSequenceFirstPageXIsoSigma_hom_naturality` and
`TauCeti.TopCat.isIso_serreSpectralSequenceMapOver`.
The comparison lets one track maps of total spaces in the fibration theorem with DG coefficients.

## References

* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Chapter II.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Chapter 7.
-/

public section

noncomputable section

universe u

open CategoryTheory Topology Topology.RelCWComplex

namespace TauCeti.TopCat

variable {E E' B : _root_.TopCat.{u}} [T2Space B] {C D : Set B} [RelCWComplex C D]
  {p : E ⟶ B} {f : E ⟶ E'} {p' : E' ⟶ B} (hp : serreFibrations p) (hp' : serreFibrations p')
  (R : Type u) [Ring R]

include hp hp' in
/-- A map of Serre fibrations inducing homology isomorphisms on the fibres over the centres of
all relative cells induces an isomorphism of cubical Serre spectral sequences from the first page
on. -/
theorem isIso_cubicalSerreSpectralSequenceMapOver (hf : f ≫ p' = p)
    (hfib : ∀ k (j : cell C k) (q : ℕ), IsIso (((AlgebraicTopology.singularHomologyFunctor
      (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).map (f.preimageMap hf {map k j 0}))) :
    IsIso (cubicalSerreSpectralSequenceMapOver C R hf) :=
  (isIso_cubicalFilteredSpaceSpectralSequenceMap_iff _ _ _ _ _).2
    (isIso_serreSpectralSequenceMapOver hp hp' (ModuleCat.of R R) hf hfib)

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
  exact congrArg (_ ≫ ·) (serreSpectralSequenceFirstPageXIsoSigma_hom_naturality hp hp'
    (ModuleCat.of R R) hf
    k q pq hb ha)

end TauCeti.TopCat
