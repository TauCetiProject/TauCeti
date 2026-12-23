/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Ample
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Basic

/-!
# Ample classes from projective maps

If the projective map of sections `s i` of an invertible sheaf `L` without common zero is affine,
for instance a closed immersion, and the scheme is quasi-compact, then the class of `L` is ample:
the nonvanishing locus of `s i` is the preimage of the affine coordinate open `D₊(X i)`.

## Main results

* `TauCeti.AlgebraicGeometry.InvertibleSheaf.isAmple_mk_of_isAffineHom`.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

universe u

variable {X : Scheme.{u}} {R : Type u} [CommRing R] (L : InvertibleSheaf X) {I : Type u}
  {s : I → Γ(L.obj, ⊤)}

/-- **Sections with an affine projective map give an ample class.** On a quasi-compact scheme, if
the projective map of sections `s i` without common zero is affine, for instance a closed
immersion, the class of `L` is ample: each nonvanishing locus is the preimage of an affine
coordinate open. -/
theorem isAmple_mk_of_isAffineHom [CompactSpace X] (c : R →+* Γ(X, ⊤))
    (hcover : ⨆ i, L.obj.nonvanishingLocus (s i) = ⊤) [IsAffineHom (L.projectiveMap s c hcover)] :
    (LineBundleClass.mk L).IsAmple where
  compactSpace := ‹_›
  exists_isAffineOpen_nonvanishingLocus x := by
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 (hcover.ge (Set.mem_univ x))
    refine ⟨1, one_pos, L, (pow_one _).symm, s i, hi, ?_⟩
    rw [← L.projectiveMap_preimage_basicOpen s c hcover i]
    exact (Proj.isAffineOpen_basicOpen_X R i).preimage _

end TauCeti.AlgebraicGeometry.InvertibleSheaf
