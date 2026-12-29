/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import TauCeti.CategoryTheory.Monoidal.InvertibleObject
public import TauCeti.CategoryTheory.Triangulated.BalmerSpectrum.Map
public import TauCeti.CategoryTheory.Triangulated.ThickTensor.Scalar
public import TauCeti.Topology.LocalSpace
import TauCeti.CategoryTheory.Triangulated.ThickTensor.InvertibleCone

/-!
# The comparison map from the Balmer spectrum to the spectrum of the central ring

Let `C` be a tensor triangulated category. The endomorphisms of its tensor unit form a commutative
ring `End (𝟙_ C)`, the central ring of `C`. For a prime thick tensor ideal `P` of `C`, the
endomorphisms of the unit whose cone does not lie in `P` form a prime ideal of the central ring.
This defines the comparison map from the Balmer spectrum of `C` to the prime spectrum of its central
ring.

The preimage of the vanishing locus of a scalar `r` is the support of the cone of `r`, so the
comparison map is continuous, and it is spectral. It is natural for monoidal triangle functors.
It detects units: a scalar is invertible exactly when it lies in none of the primes in the image.
Hence, if the Balmer spectrum is a local space, that is, if it has a point to which all points
specialize, then the central ring is a local ring, and the comparison map takes this point to the
closed point.

The comparison map preserves specialization, as every continuous map does. As the closure of a point
of the Balmer spectrum consists of smaller primes, it reverses inclusions.

## Main declarations

* `TauCeti.Spc.comparisonMap`: the comparison map;
* `TauCeti.Spc.mem_comparisonMap_iff_of_distTriang`: membership in terms of a cone;
* `TauCeti.Spc.preimage_comparisonMap_zeroLocus_singleton`: preimages of vanishing loci are
  supports;
* `TauCeti.Spc.continuous_comparisonMap` and `TauCeti.Spc.isSpectralMap_comparisonMap`;
* `TauCeti.Spc.comparisonMap_comap`: naturality;
* `TauCeti.Spc.isIso_iff_forall_trW`: detection of isomorphisms from the unit to an invertible
  object;
* `TauCeti.Spc.isUnit_iff_forall_notMem_comparisonMap`: detection of units;
* `TauCeti.Spc.isLocalRing_end_tensorUnit` and `TauCeti.Spc.comparisonMap_eq_closedPoint`: the case
  of a local Balmer spectrum.

## References

* P. Balmer, *Spectra, spectra, spectra – tensor triangular spectra versus Zariski spectra of
  endomorphism rings*, Algebr. Geom. Topol. 10 (2010), Theorem 4.5, Definition 5.1, Theorem 5.3 and
  Corollary 5.6.
-/

public section

namespace TauCeti.Spc

open CategoryTheory Limits MonoidalCategory ObjectProperty Pretriangulated Set

variable {C : Type*} [Category* C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]
  [BraidedCategory C] [(curriedTensor C).CommShift₂Int] [∀ X : C, (tensorLeft X).IsTriangulated]

/-- **The comparison map** (Balmer 2010, Definition 5.1) from the Balmer spectrum to the prime
spectrum of the central ring. It takes a prime `P` to the ideal of the endomorphisms of the unit
whose cone does not lie in `P`. -/
def comparisonMap (P : Spc C) : PrimeSpectrum (End (𝟙_ C)) where
  asIdeal :=
    { carrier := {r | ¬ P.asIdeal.trW r.asHom}
      zero_mem' := fun h ↦ P.asIdeal.not_prop_unit <|
        P.asIdeal.prop_of_trW_of_isNilpotent (f := 0) h .zero
      add_mem' := fun {r t} hr ht h ↦
        (trW_or_trW_of_trW_add (End.add_asHom _ r t ▸ h)).elim hr ht
      smul_mem' := fun s r hr h ↦ hr (trW_mul_iff.1 (smul_eq_mul s r ▸ h)).2 }
  isPrime := Ideal.isPrime_iff.2
    ⟨(Ideal.ne_top_iff_one _).2 fun h ↦ h (End.one_asHom (𝟙_ C) ▸ P.asIdeal.trW.id_mem _),
      fun h ↦ not_and_or.1 (mt trW_mul_iff.2 h)⟩

/-- A scalar lies in the image of a prime under the comparison map exactly when its cone does not
lie in the prime. -/
@[simp]
lemma mem_comparisonMap_iff {P : Spc C} {r : End (𝟙_ C)} :
    r ∈ (comparisonMap P).asIdeal ↔ ¬ P.asIdeal.trW r.asHom := Iff.rfl

/-- A scalar lies in the image of a prime under the comparison map exactly when the third object of
a distinguished triangle on the scalar does not lie in the prime. -/
lemma mem_comparisonMap_iff_of_distTriang {P : Spc C} {r : End (𝟙_ C)} {Z : C} {g : 𝟙_ C ⟶ Z}
    {h : Z ⟶ (𝟙_ C)⟦(1 : ℤ)⟧} (hT : Triangle.mk r.asHom g h ∈ distTriang C) :
    r ∈ (comparisonMap P).asIdeal ↔ ¬ P.asIdeal Z :=
  not_congr (trW_iff_of_distinguished _ _ hT)

/-! ### Continuity -/

/-- The preimage of the vanishing locus of a scalar is the support of its cone. -/
lemma preimage_comparisonMap_zeroLocus_singleton {r : End (𝟙_ C)} {Z : C} {g : 𝟙_ C ⟶ Z}
    {h : Z ⟶ (𝟙_ C)⟦(1 : ℤ)⟧} (hT : Triangle.mk r.asHom g h ∈ distTriang C) :
    comparisonMap ⁻¹' PrimeSpectrum.zeroLocus {r} = supp Z := by
  ext P
  simpa using mem_comparisonMap_iff_of_distTriang hT

/-- The preimage of the basic open set of a scalar is the complement of the support of its cone
(Balmer 2010, Theorem 5.3(b)). -/
lemma preimage_comparisonMap_basicOpen {r : End (𝟙_ C)} {Z : C} {g : 𝟙_ C ⟶ Z}
    {h : Z ⟶ (𝟙_ C)⟦(1 : ℤ)⟧} (hT : Triangle.mk r.asHom g h ∈ distTriang C) :
    comparisonMap ⁻¹' (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum (End (𝟙_ C)))) =
      (supp Z)ᶜ := by
  rw [PrimeSpectrum.basicOpen_eq_zeroLocus_compl, preimage_compl,
    preimage_comparisonMap_zeroLocus_singleton hT]

/-- **The comparison map is continuous** (Balmer 2010, Corollary 5.6). -/
theorem continuous_comparisonMap : Continuous (comparisonMap (C := C)) :=
  PrimeSpectrum.isTopologicalBasis_basic_opens.continuous_iff.2 <| by
    rintro _ ⟨r, rfl⟩
    obtain ⟨Z, g, h, hT⟩ := distinguished_cocone_triangle r.asHom
    exact preimage_comparisonMap_basicOpen hT ▸ isOpen_compl_supp Z

/-- The comparison map is spectral. -/
theorem isSpectralMap_comparisonMap : IsSpectralMap (comparisonMap (C := C)) :=
  isSpectralMap_of_isTopologicalBasis PrimeSpectrum.isTopologicalBasis_basic_opens
    continuous_comparisonMap <| by
      rintro _ ⟨r, rfl⟩
      obtain ⟨Z, g, h, hT⟩ := distinguished_cocone_triangle r.asHom
      exact preimage_comparisonMap_basicOpen hT ▸ isCompact_compl_supp Z

/-- The comparison map reverses inclusions. -/
lemma comparisonMap_le_comparisonMap {P Q : Spc C} (h : P.asIdeal ≤ Q.asIdeal) :
    comparisonMap Q ≤ comparisonMap P :=
  (PrimeSpectrum.le_iff_specializes _ _).2
    ((specializes_iff.2 h).map continuous_comparisonMap)

/-! ### Naturality -/

section Naturality

variable {D : Type*} [Category* D] [HasZeroObject D] [Preadditive D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [MonoidalCategory D]
  [BraidedCategory D] [(curriedTensor D).CommShift₂Int] [∀ X : D, (tensorLeft X).IsTriangulated]

/-- **Naturality of the comparison map** (Balmer 2010, Theorem 5.3(c)). For a monoidal triangle
functor `F : C ⥤ D`, the comparison maps commute with the maps of spectra induced by `F` and by
the ring homomorphism `F.mapEndTensorUnitRingHom` between the central rings. -/
theorem comparisonMap_comap (F : C ⥤ D) [F.Monoidal] [F.CommShift ℤ] [F.IsTriangulated]
    (P : Spc D) :
    comparisonMap (comap F P) =
      PrimeSpectrum.comap F.mapEndTensorUnitRingHom (comparisonMap P) := by
  ext r
  simp [inverseImage_trW_iff, MorphismProperty.cancel_left_of_respectsIso,
    MorphismProperty.cancel_right_of_respectsIso]

end Naturality

/-! ### Units and local spectra -/

/-- A morphism from the unit to an invertible object is an isomorphism exactly when every prime
contains its cone. -/
theorem isIso_iff_forall_trW {U : C} [IsInvertible U] {f : 𝟙_ C ⟶ U} :
    IsIso f ↔ ∀ P : Spc C, P.asIdeal.trW f := by
  obtain ⟨Z, g, h, hT⟩ := distinguished_cocone_triangle f
  simp only [isIso_iff_exists_isZero_tensorPow hT, ← supp_eq_empty_iff, eq_empty_iff_forall_notMem,
    mem_supp_iff, not_not]
  exact forall_congr' fun P ↦ (trW_iff_of_distinguished _ _ hT).symm

/-- A scalar is invertible exactly when it lies in none of the primes in the image of the
comparison map. -/
theorem isUnit_iff_forall_notMem_comparisonMap {r : End (𝟙_ C)} :
    IsUnit r ↔ ∀ P : Spc C, r ∉ (comparisonMap P).asIdeal := by
  simp only [isUnit_iff_isIso, isIso_iff_forall_trW, mem_comparisonMap_iff, not_not]

/-- If all points of the Balmer spectrum specialize to `M`, the image of `M` under the comparison
map consists of the scalars that are not invertible. -/
theorem mem_comparisonMap_iff_not_isUnit {M : Spc C} (hM : ∀ P : Spc C, P ⤳ M)
    {r : End (𝟙_ C)} : r ∈ (comparisonMap M).asIdeal ↔ ¬ IsUnit r := by
  rw [isUnit_iff_forall_notMem_comparisonMap, not_forall_not]
  exact ⟨fun h ↦ ⟨M, h⟩,
    fun ⟨P, hP⟩ ↦ comparisonMap_le_comparisonMap (specializes_iff.1 (hM P)) hP⟩

/-- **The central ring of a local category is local** (Balmer 2010, Theorem 4.5). If the Balmer
spectrum is a local space, the endomorphism ring of the tensor unit is a local ring. -/
theorem isLocalRing_end_tensorUnit [IsLocalSpace (Spc C)] : IsLocalRing (End (𝟙_ C)) :=
  have ⟨M, hM⟩ := IsLocalSpace.exists_forall_specializes (X := Spc C)
  have := PrimeSpectrum.nonempty_iff_nontrivial.1 ⟨comparisonMap M⟩
  .of_nonunits_add fun a b ha hb ↦ by
    rw [mem_nonunits_iff, ← mem_comparisonMap_iff_not_isUnit hM] at ha hb ⊢
    exact add_mem ha hb

/-- If all points of the Balmer spectrum specialize to `M`, the comparison map takes `M` to the
closed point of the spectrum of the central ring. -/
theorem comparisonMap_eq_closedPoint [IsLocalRing (End (𝟙_ C))] {M : Spc C}
    (hM : ∀ P : Spc C, P ⤳ M) : comparisonMap M = IsLocalRing.closedPoint (End (𝟙_ C)) := by
  ext r
  rw [mem_comparisonMap_iff_not_isUnit hM, IsLocalRing.closedPoint, IsLocalRing.mem_maximalIdeal,
    mem_nonunits_iff]

end TauCeti.Spc
