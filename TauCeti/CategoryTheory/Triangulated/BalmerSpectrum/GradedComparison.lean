/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Triangulated.BalmerSpectrum.Comparison
public import TauCeti.CategoryTheory.Triangulated.ThickTensor.GradedCentralRing
public import TauCeti.RingTheory.Spectrum.Homogeneous.DegreeZero
import TauCeti.CategoryTheory.Monoidal.GradedCentralRing.Commutativity
import TauCeti.CategoryTheory.Triangulated.ThickTensor.InvertibleCone

/-!
# The comparison map from the Balmer spectrum to a homogeneous spectrum

Let `C` be a tensor triangulated category and `φ : Discrete M ⥤ C` a monoidal functor with
invertible values, that is, a family of invertible objects `φ m` with `φ m ⊗ φ n ≅ φ (m + n)`. The
morphisms `𝟙_ C ⟶ φ m`, for all `m`, are the homogeneous elements of the graded central ring of `φ`.
For a prime thick tensor ideal `P` of `C`, the homogeneous elements whose cone does not lie in `P`
are the homogeneous elements of a point of the homogeneous spectrum of this ring. This defines the
graded comparison map from the Balmer spectrum of `C`.

For the powers of one invertible object `u` this is Balmer's comparison map `ρ^•_u`, and for the
shifts of the unit its target is the homogeneous spectrum of the graded endomorphism ring of the
unit. Families with more parameters, such as shifts together with twists by several invertible
objects, give the multi-graded comparison maps of Balmer and Gallauer. The degree-zero part of the
graded comparison map is the comparison map `TauCeti.Spc.comparisonMap` to the prime spectrum of the
central ring `End (𝟙_ C)`. For an integer grading with a homogeneous unit of nonzero degree,
periodicity makes the graded map a homeomorphism exactly when the ordinary map is.

The preimage of the zero locus of a homogeneous element `f` is the support of the cone of `f`, so
the graded comparison map is continuous and spectral. It is natural for monoidal triangle functors.
A homogeneous element is an isomorphism in `C` exactly when it lies in none of the points in the
image. It can then fail to be a unit of the graded central ring, if its degree is not invertible in
`M`.

The braiding of `C` does not have to be symmetric, and `M` does not have to be commutative. The
points in the image are two-sided ideals.

## Main declarations

* `TauCeti.Spc.gradedComparisonMap φ`: the graded comparison map;
* `TauCeti.Spc.mem_gradedComparisonMap_iff`: membership in terms of the components;
* `TauCeti.Spc.of_mem_gradedComparisonMap_iff_of_distTriang`: membership in terms of a cone;
* `TauCeti.Spc.preimage_gradedComparisonMap_zeroLocus_singleton`: preimages of zero loci are
  supports;
* `TauCeti.Spc.continuous_gradedComparisonMap` and `TauCeti.Spc.isSpectralMap_gradedComparisonMap`;
* `TauCeti.Spc.gradedComparisonMap_comap`: naturality;
* `TauCeti.Spc.comap_comapZero_gradedComparisonMap`: the part of degree zero;
* `TauCeti.Spc.isHomeomorph_gradedComparisonMap_iff`: comparison when restriction to degree zero
  is a homeomorphism;
* `TauCeti.Spc.isHomeomorph_gradedComparisonMap_iff_of_periodic`: the criterion for an abelian
  group grading with periods in every supported direction;
* `TauCeti.Spc.isHomeomorph_gradedComparisonMap_iff_of_unit`: for integer gradings a single
  homogeneous unit of nonzero degree suffices;
* `TauCeti.Spc.isIso_iff_forall_notMem_gradedComparisonMap`: detection of isomorphisms.

## References

* P. Balmer, *Spectra, spectra, spectra – tensor triangular spectra versus Zariski spectra of
  endomorphism rings*, Algebr. Geom. Topol. 10 (2010), Definition 5.1, Theorem 5.3 and
  Corollary 5.6.
* P. Balmer, M. Gallauer, *The geometry of permutation modules*, Invent. Math. 241 (2025),
  Proposition 13.4.
* I. Dell'Ambrogio, G. Stevenson, *Even more spectra: tensor triangular comparison maps via graded
  commutative 2-rings*, Appl. Categ. Structures 22 (2014), Theorem 3.10.
-/

public section

namespace TauCeti.Spc

open CategoryTheory Limits MonoidalCategory ObjectProperty Pretriangulated Set GradedCentralRing
open scoped IsMulCommutative

variable {C : Type*} [Category* C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]
  [BraidedCategory C] [(curriedTensor C).CommShift₂Int] [∀ X : C, (tensorLeft X).IsTriangulated]
  {M : Type*} [AddMonoid M] [DecidableEq M] (φ : Discrete M ⥤ C) [φ.Monoidal]
  [∀ m : M, IsInvertible (φ.obj ⟨m⟩)]

/-- The morphisms `𝟙_ C ⟶ φ m` whose cone does not lie in a prime `P`. -/
private def gradedComparisonComponent (P : Spc C) (m : M) : AddSubgroup (𝟙_ C ⟶ φ.obj ⟨m⟩) where
  carrier := {f | ¬ P.asIdeal.trW f}
  zero_mem' h := P.asIdeal.not_prop_unit <|
    (P.asIdeal.factorsThrough_iff_of_trW h).1 (.zero _ _ _)
  add_mem' hf hg h := (trW_or_trW_of_trW_add h).elim hf hg
  neg_mem' {f} hf h := hf <| (P.asIdeal.smul_mem_trW_iff f (-1)).1 (by simpa using h)

omit [AddMonoid M] [DecidableEq M] [φ.Monoidal] in
private lemma mem_gradedComparisonComponent_iff {P : Spc C} {m : M} {f : 𝟙_ C ⟶ φ.obj ⟨m⟩} :
    f ∈ gradedComparisonComponent φ P m ↔ ¬ P.asIdeal.trW f := Iff.rfl

/-- **The graded comparison map** (Balmer 2010, Definition 5.1) from the Balmer spectrum to the
homogeneous spectrum of the graded central ring of a family `φ` of invertible objects. It takes a
prime `P` to the ideal whose homogeneous elements are the morphisms `𝟙_ C ⟶ φ m` whose cone does not
lie in `P`. -/
def gradedComparisonMap (P : Spc C) : HomogeneousSpectrum (grading φ) where
  asHomogeneousIdeal := DirectSum.homogeneousIdealOfComponents ℤ (gradedComparisonComponent φ P)
    fun _ _ f g hg ↦ by
      rw [mem_gradedComparisonComponent_iff] at hg ⊢
      rw [gMul_def, trW_homMul_iff]
      exact fun h ↦ hg h.2
  isTwoSided := DirectSum.isTwoSided_homogeneousIdealOfComponents fun _ _ f hf g ↦ by
    rw [mem_gradedComparisonComponent_iff] at hf ⊢
    rw [gMul_def, trW_homMul_iff]
    exact fun h ↦ hf h.1
  ne_top h := by
    rw [← HomogeneousIdeal.toIdeal_eq_top, Ideal.eq_top_iff_one, HomogeneousIdeal.mem_iff,
      one_def, DirectSum.of_mem_homogeneousIdealOfComponents_iff,
      mem_gradedComparisonComponent_iff] at h
    exact h (P.asIdeal.trW_of_isIso _)
  mem_or_mem {x y} hx hy hxy := by
    obtain ⟨m, hx⟩ := hx
    obtain ⟨n, hy⟩ := hy
    obtain ⟨f, rfl⟩ := DirectSum.mem_summand.1 hx
    obtain ⟨g, rfl⟩ := DirectSum.mem_summand.1 hy
    simpa only [of_mul_of' φ rfl, DirectSum.of_mem_homogeneousIdealOfComponents_iff,
      mem_gradedComparisonComponent_iff, trW_homMul_iff, not_and_or] using hxy

variable {φ} {m : M} {f : 𝟙_ C ⟶ φ.obj ⟨m⟩}

/-- An element lies in the image of a prime under the graded comparison map exactly when the cones
of its components do not lie in the prime. -/
lemma mem_gradedComparisonMap_iff {P : Spc C} {x : GradedCentralRing φ} :
    x ∈ (gradedComparisonMap φ P).asHomogeneousIdeal ↔ ∀ m, ¬ P.asIdeal.trW (x m) :=
  DirectSum.mem_homogeneousIdealOfComponents_iff.trans <|
    forall_congr' fun _ ↦ mem_gradedComparisonComponent_iff φ

/-- A homogeneous element lies in the image of a prime under the graded comparison map exactly when
its cone does not lie in the prime. -/
@[simp]
lemma of_mem_gradedComparisonMap_iff {P : Spc C} :
    of φ m f ∈ (gradedComparisonMap φ P).asHomogeneousIdeal ↔ ¬ P.asIdeal.trW f :=
  DirectSum.of_mem_homogeneousIdealOfComponents_iff.trans (mem_gradedComparisonComponent_iff φ)

/-- A homogeneous element lies in the image of a prime under the graded comparison map exactly when
the third object of a distinguished triangle on the element does not lie in the prime. -/
lemma of_mem_gradedComparisonMap_iff_of_distTriang {P : Spc C} {Z : C} {g : φ.obj ⟨m⟩ ⟶ Z}
    {h : Z ⟶ (𝟙_ C)⟦(1 : ℤ)⟧} (hT : Triangle.mk f g h ∈ distTriang C) :
    of φ m f ∈ (gradedComparisonMap φ P).asHomogeneousIdeal ↔ ¬ P.asIdeal Z :=
  of_mem_gradedComparisonMap_iff.trans (not_congr (trW_iff_of_distinguished _ _ hT))

/-! ### Continuity -/

/-- The preimage of the zero locus of a homogeneous element is the support of its cone. -/
lemma preimage_gradedComparisonMap_zeroLocus_singleton {Z : C} {g : φ.obj ⟨m⟩ ⟶ Z}
    {h : Z ⟶ (𝟙_ C)⟦(1 : ℤ)⟧} (hT : Triangle.mk f g h ∈ distTriang C) :
    gradedComparisonMap φ ⁻¹' HomogeneousSpectrum.zeroLocus (grading φ) {of φ m f} = supp Z := by
  ext P
  simpa using of_mem_gradedComparisonMap_iff_of_distTriang hT

/-- The preimage of the basic open set of a homogeneous element is the complement of the support of
its cone (Balmer 2010, Theorem 5.3(b)). -/
lemma preimage_gradedComparisonMap_basicOpen {Z : C} {g : φ.obj ⟨m⟩ ⟶ Z}
    {h : Z ⟶ (𝟙_ C)⟦(1 : ℤ)⟧} (hT : Triangle.mk f g h ∈ distTriang C) :
    gradedComparisonMap φ ⁻¹' (HomogeneousSpectrum.basicOpen (grading φ) (of φ m f)) =
      (supp Z)ᶜ := by
  rw [HomogeneousSpectrum.basicOpen_eq_zeroLocus_compl, preimage_compl,
    preimage_gradedComparisonMap_zeroLocus_singleton hT]

variable (φ)

/-- **The graded comparison map is spectral** (Balmer 2010, Theorem 5.3 and Remark 5.7). -/
theorem isSpectralMap_gradedComparisonMap : IsSpectralMap (gradedComparisonMap φ) := by
  have key {x} (hx : SetLike.IsHomogeneousElem (grading φ) x) :
      ∃ Z : C, gradedComparisonMap φ ⁻¹' (HomogeneousSpectrum.basicOpen (grading φ) x) =
        (supp Z)ᶜ := by
    obtain ⟨m, hx⟩ := hx
    obtain ⟨f, rfl⟩ := DirectSum.mem_summand.1 hx
    obtain ⟨Z, g, h, hT⟩ := distinguished_cocone_triangle f
    exact ⟨Z, preimage_gradedComparisonMap_basicOpen hT⟩
  refine isSpectralMap_of_isTopologicalBasis
    (HomogeneousSpectrum.isTopologicalBasis_basicOpen (grading φ))
    ((HomogeneousSpectrum.isTopologicalBasis_basicOpen (grading φ)).continuous_iff.2 ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨Z, hZ⟩ := key hx
    exact hZ ▸ isOpen_compl_supp Z
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨Z, hZ⟩ := key hx
    exact hZ ▸ isCompact_compl_supp Z

/-- **The graded comparison map is continuous** (Balmer 2010, Theorem 5.3). -/
theorem continuous_gradedComparisonMap : Continuous (gradedComparisonMap φ) :=
  (isSpectralMap_gradedComparisonMap φ).continuous

/-- The graded comparison map reverses inclusions. -/
lemma gradedComparisonMap_le_gradedComparisonMap {P Q : Spc C} (h : P.asIdeal ≤ Q.asIdeal) :
    gradedComparisonMap φ Q ≤ gradedComparisonMap φ P :=
  HomogeneousSpectrum.specializes_iff_le.1
    ((specializes_iff.2 h).map (continuous_gradedComparisonMap φ))

/-! ### Naturality -/

section Naturality

variable {D : Type*} [Category* D] [HasZeroObject D] [Preadditive D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [MonoidalCategory D]
  [BraidedCategory D] [(curriedTensor D).CommShift₂Int] [∀ X : D, (tensorLeft X).IsTriangulated]

/-- **Naturality of the graded comparison map** (Balmer 2010, Theorem 5.3(c)). For a monoidal
triangle functor `F : C ⥤ D`, the graded comparison maps of the families `φ` and `φ ⋙ F` commute
with the maps of spectra induced by `F` and by the homomorphism `TauCeti.GradedCentralRing.map F φ`
between the graded central rings. -/
theorem gradedComparisonMap_comap (F : C ⥤ D) [F.Monoidal] [F.CommShift ℤ] [F.IsTriangulated]
    (P : Spc D) :
    gradedComparisonMap φ (comap F P) =
      HomogeneousSpectrum.comap (GradedCentralRing.map F φ) (gradedComparisonMap (φ ⋙ F) P) := by
  refine le_antisymm (HomogeneousSpectrum.le_iff_forall_homogeneous.2 ?_)
    (HomogeneousSpectrum.le_iff_forall_homogeneous.2 ?_) <;>
  · rintro x ⟨m, hx⟩
    obtain ⟨f, rfl⟩ := DirectSum.mem_summand.1 hx
    have key : of (φ ⋙ F) m (Functor.LaxMonoidal.ε F ≫ F.map f) ∈
        (gradedComparisonMap (φ ⋙ F) P).asHomogeneousIdeal ↔ ¬ P.asIdeal.trW (F.map f) :=
      of_mem_gradedComparisonMap_iff.trans
        (not_congr (MorphismProperty.cancel_left_of_respectsIso _ _ _))
    simp [inverseImage_trW_iff, key]

end Naturality

/-! ### The part of degree zero -/

/-- **The degree-zero part of the graded comparison map** (Balmer 2010, Corollary 5.6(b)). The
comparison map to the prime spectrum of the central ring is the graded comparison map followed by
the intersection with the degree-zero part of the graded central ring, which is identified with the
central ring by `TauCeti.GradedCentralRing.gradeZeroRingEquiv`. -/
theorem comap_comapZero_gradedComparisonMap (P : Spc C) :
    PrimeSpectrum.comap (gradeZeroRingEquiv φ : End (𝟙_ C) →+* grading φ 0)
      (gradedComparisonMap φ P).comapZero = comparisonMap P := by
  ext r
  simp [scalarRingHom_apply, MorphismProperty.cancel_right_of_respectsIso]

/-- If restriction to degree zero is a homeomorphism on the homogeneous spectrum, the graded
comparison map is a homeomorphism exactly when the ordinary comparison map is. -/
theorem isHomeomorph_gradedComparisonMap_iff
    (h₀ : IsHomeomorph (HomogeneousSpectrum.comapZero (𝒜 := grading φ))) :
    IsHomeomorph (gradedComparisonMap φ) ↔ IsHomeomorph (comparisonMap (C := C)) := by
  have h := (PrimeSpectrum.isHomeomorph_comap_of_bijective
    (f := (gradeZeroRingEquiv φ : End (𝟙_ C) →+* grading φ 0))
    (gradeZeroRingEquiv φ).bijective).comp h₀
  let e := h.homeomorph
  have he : e ∘ gradedComparisonMap φ = comparisonMap :=
    funext (comap_comapZero_gradedComparisonMap φ)
  rw [← he]
  refine ⟨fun hg ↦ e.isHomeomorph.comp hg, fun hc ↦ ?_⟩
  simpa only [← Function.comp_assoc, Homeomorph.symm_comp_self, Function.id_comp] using
    e.symm.isHomeomorph.comp hc

/-- For an abelian group grading, suppose every degree with a nonzero component has a
positive multiple supporting a unit. Then the graded comparison map is a homeomorphism
exactly when the ordinary comparison map is. -/
theorem isHomeomorph_gradedComparisonMap_iff_of_periodic
    {G : Type*} [AddCommGroup G] [DecidableEq G] (ψ : Discrete G ⥤ C) [ψ.Monoidal]
    (h : ∀ i, (∀ x ∈ grading ψ i, x = 0) ∨
      ∃ n : ℕ, n ≠ 0 ∧ n • i ∈ homogeneousUnitDegrees (grading ψ)) :
    IsHomeomorph (gradedComparisonMap ψ) ↔ IsHomeomorph (comparisonMap (C := C)) :=
  isHomeomorph_gradedComparisonMap_iff ψ (HomogeneousSpectrum.isHomeomorph_comapZero h)

/-- For an integer-graded central ring with a homogeneous unit of nonzero degree, the
graded comparison map is a homeomorphism exactly when the ordinary comparison map is.
For shifts of the tensor unit, the forward implication generalizes the two-periodic case of
Barthel–Castellana–Heard–Naumann–Pol, *Quillen stratification in equivariant homotopy theory*,
Remark 2.6 (arXiv:2301.02212). Here the odd components need not vanish. -/
theorem isHomeomorph_gradedComparisonMap_iff_of_unit
    {ψ : Discrete ℤ ⥤ C} [ψ.Monoidal]
    {d : ℤ} (hd : d ≠ 0) (β : (GradedCentralRing ψ)ˣ)
    (hβ : (β : GradedCentralRing ψ) ∈ grading ψ d) :
    IsHomeomorph (gradedComparisonMap ψ) ↔ IsHomeomorph (comparisonMap (C := C)) :=
  isHomeomorph_gradedComparisonMap_iff ψ
    (HomogeneousSpectrum.isHomeomorph_comapZero_of_unit hd β hβ)

/-! ### Detection of isomorphisms -/

variable {φ}

/-- A homogeneous element is an isomorphism in `C` exactly when it lies in none of the points in the
image of the graded comparison map. -/
theorem isIso_iff_forall_notMem_gradedComparisonMap :
    IsIso f ↔ ∀ P : Spc C, of φ m f ∉ (gradedComparisonMap φ P).asHomogeneousIdeal := by
  simp only [isIso_iff_forall_trW, of_mem_gradedComparisonMap_iff, not_not]

/-- If all points of the Balmer spectrum specialize to `N`, the homogeneous elements in the image of
`N` under the graded comparison map are the morphisms `𝟙_ C ⟶ φ m` that are not isomorphisms. -/
theorem of_mem_gradedComparisonMap_iff_not_isIso {N : Spc C} (hN : ∀ P : Spc C, P ⤳ N) :
    of φ m f ∈ (gradedComparisonMap φ N).asHomogeneousIdeal ↔ ¬ IsIso f := by
  rw [isIso_iff_forall_notMem_gradedComparisonMap, not_forall_not]
  exact ⟨fun h ↦ ⟨N, h⟩, fun ⟨P, hP⟩ ↦
    gradedComparisonMap_le_gradedComparisonMap φ (specializes_iff.1 (hN P)) hP⟩

end TauCeti.Spc
