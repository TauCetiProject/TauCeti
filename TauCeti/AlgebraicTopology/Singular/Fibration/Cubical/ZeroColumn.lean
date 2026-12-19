/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.LocalCoefficients.Relative.Basic
public import TauCeti.AlgebraicTopology.Singular.Fibration.Cubical.Serre
public import TauCeti.AlgebraicTopology.Singular.Fibration.ZeroColumn.Naturality

/-!
# The zero column of the cubical Serre second page

For every fibre degree, the cubical comparison carries the map over a relative CW base to
change of coefficients in relative cubical homology of the base. This complements the bottom
row calculation in `TauCeti.AlgebraicTopology.Singular.Fibration.Cubical.SecondPage`.
The coefficients retain the full path transport, even for disconnected fibres.

See Serre, *Homologie singulière des espaces fibrés. Applications*, Chapter II.
-/

public section

noncomputable section

universe u

open CategoryTheory Topology

namespace TauCeti.TopCat

variable {E E' B : _root_.TopCat.{u}} [T2Space B] (C : Set B) {D : Set B} [RelCWComplex C D]
  {p : E ⟶ B} {f : E ⟶ E'} {p' : E' ⟶ B} (R : Type u) [Ring R]
  (hp : serreFibrations p) (hp' : serreFibrations p') (hf : f ≫ p' = p)

/-- The zero column `E²_{0,q}` (page `3`) is relative cubical homology in degree zero
with coefficients in the path-transport system of degree-`q` fibre homology. -/
def cubicalSerreSpectralSequenceSecondPageXZeroIsoTwistedCubicalHomology
    (q : ℕ) (pq : ℤ × ℤ) (hb : pq.2 = -1) (ha : pq.1 + pq.2 = -q) :
    ((cubicalSerreSpectralSequence C p R).page 3).X pq ≅
      (complexBasePair C).twistedCubicalHomology (serreFiberLocalSystemOn C R hp q) 0 :=
  (singularCubicalSpectralSequencePageXIso R (monotone_preimageSkeleton (C := C) p) 3
    (by decide) pq).symm ≪≫
    serreSpectralSequenceSecondPageXZeroIsoTwistedHomology C R hp q pq hb ha ≪≫
    ((complexBasePair C).twistedCubicalSingularHomologyIso
      (serreFiberLocalSystemOn C R hp q) 0).symm

/-- The comparison goes from cubical to singular chains on the total space and back to
cubical chains with local coefficients on the base pair. -/
lemma cubicalSerreSpectralSequenceSecondPageXZeroIsoTwistedCubicalHomology_hom
    (q : ℕ) (pq : ℤ × ℤ) (hb : pq.2 = -1) (ha : pq.1 + pq.2 = -q) :
    (cubicalSerreSpectralSequenceSecondPageXZeroIsoTwistedCubicalHomology C R hp q pq hb ha).hom =
      (singularCubicalSpectralSequencePageXIso R (monotone_preimageSkeleton (C := C) p) 3
        (by decide) pq).inv ≫
      (serreSpectralSequenceSecondPageXZeroIsoTwistedHomology C R hp q pq hb ha).hom ≫
      ((complexBasePair C).twistedCubicalSingularHomologyIso
        (serreFiberLocalSystemOn C R hp q) 0).inv :=
  (rfl)

/-- A map of Serre fibrations over the base acts on the cubical zero column by the induced
map of local systems on fibre homology. -/
@[reassoc]
theorem cubicalSerreSpectralSequenceSecondPageXZeroIsoTwistedCubicalHomology_hom_naturality
    (q : ℕ) (pq : ℤ × ℤ) (hb : pq.2 = -1) (ha : pq.1 + pq.2 = -q) :
    ((cubicalSerreSpectralSequenceMapOver C R hf).hom 3).f pq ≫
        (cubicalSerreSpectralSequenceSecondPageXZeroIsoTwistedCubicalHomology C R hp' q pq hb
          ha).hom =
      (cubicalSerreSpectralSequenceSecondPageXZeroIsoTwistedCubicalHomology C R hp q pq hb
          ha).hom ≫
        HomologicalComplex.homologyMap ((complexBasePair C).twistedCubicalChainComplexCoefficientMap
          (serreFiberLocalSystemOnMap C R hp hp' hf q)) 0 := by
  simp only [cubicalSerreSpectralSequenceSecondPageXZeroIsoTwistedCubicalHomology_hom,
    cubicalSerreSpectralSequenceMapOver, cubicalSerreSpectralSequenceMap, Category.assoc,
    singularCubicalSpectralSequencePageXIso_inv_naturality_assoc]
  congr 1
  rw [← Category.assoc, Iso.comp_inv_eq, Category.assoc, Category.assoc,
    TopPair.twistedCubicalSingularHomologyIso_hom_naturality, Iso.inv_hom_id_assoc]
  exact serreSpectralSequenceSecondPageXZeroIsoTwistedHomology_hom_naturality C R hp hp' hf
    q pq hb ha

end TauCeti.TopCat
