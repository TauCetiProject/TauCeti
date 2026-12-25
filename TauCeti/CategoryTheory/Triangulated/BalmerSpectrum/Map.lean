/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Triangulated.BalmerSpectrum.Spectral
public import TauCeti.Topology.Spectral.SpectralMap

/-!
# Functoriality of the Balmer spectrum

The inverse image of a prime thick tensor ideal along a monoidal triangle functor `F : C ⥤ D` is a
prime thick tensor ideal. This gives a map `Spc D → Spc C`, for which the preimage of the support of
an object `X` is the support of `F.obj X`. It is a spectral map, and it is contravariantly
functorial in `F`. If `F` is essentially surjective, it is a topological embedding.

## Main declarations

* `TauCeti.Spc.comap`: the map of spectra given by a monoidal triangle functor;
* `TauCeti.Spc.isSpectralMap_comap`: this map is spectral;
* `TauCeti.Spc.isEmbedding_comap`: this map is an embedding if the functor is essentially
  surjective.

## References

* P. Balmer, *The spectrum of prime ideals in tensor triangulated categories*,
  J. Reine Angew. Math. 588 (2005), Proposition 3.6.
-/

public section

namespace TauCeti.Spc

open CategoryTheory Limits MonoidalCategory ObjectProperty Pretriangulated Set
  Topology TopologicalSpace

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [HasZeroObject C] [HasZeroObject D] [HasZeroObject E]
  [Preadditive C] [Preadditive D] [Preadditive E] [HasShift C ℤ] [HasShift D ℤ] [HasShift E ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [∀ n : ℤ, (shiftFunctor E n).Additive]
  [Pretriangulated C] [Pretriangulated D] [Pretriangulated E]
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
  (F : C ⥤ D) [F.Monoidal] [F.CommShift ℤ] [F.IsTriangulated]
  (G : D ⥤ E) [G.Monoidal] [G.CommShift ℤ] [G.IsTriangulated]

/-- The map of Balmer spectra given by a monoidal triangle functor `F`: it takes a prime to its
inverse image along `F`. -/
def comap (P : Spc D) : Spc C where
  asIdeal := P.asIdeal.inverseImage F
  isPrime := inferInstance

@[simp]
lemma comap_asIdeal (P : Spc D) : (comap F P).asIdeal = P.asIdeal.inverseImage F := (rfl)

/-- The preimage of the support of `X` is the support of the image of `X`. -/
@[simp]
lemma preimage_comap_supp (X : C) : comap F ⁻¹' supp X = supp (F.obj X) := by
  ext P
  simp

@[simp]
lemma comap_id : comap (𝟭 C) = id := (rfl)

lemma comap_comp : comap (F ⋙ G) = comap F ∘ comap G := (rfl)

/-- Isomorphic functors induce the same map of spectra. -/
lemma comap_congr {F F' : C ⥤ D} [F.Monoidal] [F.CommShift ℤ] [F.IsTriangulated] [F'.Monoidal]
    [F'.CommShift ℤ] [F'.IsTriangulated] (e : F ≅ F') : comap F = comap F' := by
  ext P X
  exact P.asIdeal.prop_iff_of_iso (e.app X)

lemma continuous_comap : Continuous (comap F) :=
  isTopologicalBasis_compl_supp.continuous_iff.mpr <| by
    rintro _ ⟨X, rfl⟩
    simpa using isOpen_compl_supp (F.obj X)

/-- The map of Balmer spectra given by a monoidal triangle functor is spectral. -/
theorem isSpectralMap_comap : IsSpectralMap (comap F) :=
  isSpectralMap_of_isTopologicalBasis isTopologicalBasis_compl_supp (continuous_comap F) <| by
    rintro _ ⟨X, rfl⟩
    simpa using isCompact_compl_supp (F.obj X)

/-- The map of Balmer spectra given by an essentially surjective monoidal triangle functor is a
topological embedding. -/
theorem isEmbedding_comap [F.EssSurj] : IsEmbedding (comap F) := by
  have hF (P : Spc D) (Y : D) : P.asIdeal Y ↔ (comap F P).asIdeal (F.objPreimage Y) :=
    (P.asIdeal.prop_iff_of_iso (F.objObjPreimageIso Y)).symm
  refine ⟨⟨le_antisymm (continuous_comap F).le_induced ?_⟩, fun P Q h ↦ ?_⟩
  · refine le_of_le_of_eq (le_generateFrom ?_) topologicalSpace_eq_generateFrom.symm
    rintro _ ⟨Y, rfl⟩
    refine ⟨(supp (F.objPreimage Y))ᶜ, isOpen_compl_supp _, ?_⟩
    rw [preimage_compl, preimage_comap_supp, supp_congr (F.objObjPreimageIso Y)]
  · ext Y
    rw [hF, hF, h]

end TauCeti.Spc
