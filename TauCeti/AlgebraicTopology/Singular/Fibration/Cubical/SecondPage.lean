/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.LocalCoefficients.Relative.Basic
public import TauCeti.AlgebraicTopology.Singular.Fibration.Cubical.Serre
public import TauCeti.AlgebraicTopology.Singular.Fibration.FiberComponents.Naturality

/-!
# The bottom row of the cubical Serre spectral sequence

On the bottom row of `E²` we identify the map over a fixed base with change of coefficients
on relative cubical homology of the base pair. The coefficients are the local system of zeroth
homology of the fibres, not necessarily constant: a map can permute or identify components
even when it acts over the identity of the base.

This is the cubical counterpart of
`TauCeti.TopCat.serreSpectralSequenceSecondPageXRowZeroIsoTwistedHomology_hom_naturality`.

## References

* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Chapter II.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Chapter 7.
-/

public section

noncomputable section

universe u

open CategoryTheory Topology

namespace TauCeti.TopCat

variable {E E' B : _root_.TopCat.{u}} [T2Space B] (C : Set B) {D : Set B} [RelCWComplex C D]
  {p : E ⟶ B} {f : E ⟶ E'} {p' : E' ⟶ B} (hp : serreFibrations p) (hp' : serreFibrations p')
  (R : Type u) [Ring R]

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
