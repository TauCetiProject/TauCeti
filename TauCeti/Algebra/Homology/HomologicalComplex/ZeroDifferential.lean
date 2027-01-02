/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.Additive
import TauCeti.Algebra.Homology.Homotopy

/-!
# Complexes with zero differentials

A family of objects `E i` forms a homological complex `HomologicalComplex.graded c E` with zero
differentials, functorial in degreewise families of morphisms via `HomologicalComplex.gradedMap`. It
has homology in every degree, and each of its terms consists of cycles
(Mathlib's `HomologicalComplex.iCyclesIso`). Hence a family of morphisms `e i : E i ⟶ K.cycles i`
into the cycles of a complex `K` defines a morphism of complexes `K.fromGraded e` (natural in both
arguments via `HomologicalComplex.gradedMap_fromGraded`), which induces `e i` on cycles
(`HomologicalComplex.iCyclesIso_inv_cyclesMap_fromGraded`) and `e i ≫ K.homologyπ i` on homology
(`HomologicalComplex.XIsoHomologyOfDEqZero_hom_homologyMap_fromGraded`). It induces epimorphisms on
homology when every `e i` is an epimorphism (`HomologicalComplex.epi_homologyMap_fromGraded`), and
a quasi-isomorphism when every `e i ≫ K.homologyπ i` is an isomorphism
(`HomologicalComplex.quasiIso_fromGraded`). Such morphisms are the first step in the
construction of resolutions by attaching cells.

More generally, the homology of any complex in a degree where both differentials vanish is the
term in that degree (`HomologicalComplex.XIsoHomologyOfDEqZero`), so it is projective when that
term is (`HomologicalComplex.projective_homology_of_d_eq_zero`).  These identifications are
natural (`HomologicalComplex.XIsoHomologyOfDEqZero_hom_naturality`), so a quasi-isomorphism
between complexes with zero differentials is an isomorphism
(`HomologicalComplex.isIso_of_quasiIso_of_d_eq_zero`). In a preadditive category, homotopy
equivalences between such complexes are likewise isomorphisms
(`HomologicalComplex.homotopyEquivalences_iff_isIso_f_of_d_eq_zero`).
-/

public section

noncomputable section

open CategoryTheory Limits

namespace HomologicalComplex

variable {C ι : Type*} [Category* C] [HasZeroMorphisms C] (c : ComplexShape ι)

/-- The homological complex with terms `E i` and zero differentials. -/
@[simps]
abbrev graded (E : ι → C) : HomologicalComplex C c where
  X := E
  d _ _ := 0

variable {c} in
/-- A zero-preserving functor maps a complex with zero differentials degreewise. This is an
equality of complexes whose differentials agree only propositionally, so it is not a simp lemma. -/
lemma _root_.CategoryTheory.Functor.mapHomologicalComplex_obj_graded
    {D : Type*} [Category* D] [HasZeroMorphisms D] (F : C ⥤ D) [F.PreservesZeroMorphisms]
    (E : ι → C) :
    (F.mapHomologicalComplex c).obj (graded c E) = graded c (fun i ↦ F.obj (E i)) := by
  apply HomologicalComplex.ext
    (C₁ := (F.mapHomologicalComplex c).obj (graded c E))
    (C₂ := graded c (fun i ↦ F.obj (E i))) rfl
  intro i j
  simp

/-- The morphism between complexes with zero differentials induced degreewise by a family of
morphisms. -/
def gradedMap {E₁ E₂ : ι → C} (α : ∀ i, E₁ i ⟶ E₂ i) :
    graded c E₁ ⟶ graded c E₂ where
  f := α
  comm' _ _ _ := by simp

@[simp]
lemma gradedMap_f {E₁ E₂ : ι → C} (α : ∀ i, E₁ i ⟶ E₂ i) (i : ι) :
    (gradedMap c α).f i = α i := by
  rfl

/-- Applying `gradedMap c` to identity morphisms gives the identity morphism of `graded c E`. -/
@[simp]
lemma gradedMap_id (E : ι → C) :
    gradedMap c (fun i ↦ 𝟙 (E i)) = 𝟙 (graded c E) := by
  ext
  simp

/-- `gradedMap c` commutes with degreewise composition of morphisms. -/
@[reassoc (attr := simp)]
lemma gradedMap_comp {E₁ E₂ E₃ : ι → C} (α : ∀ i, E₁ i ⟶ E₂ i) (β : ∀ i, E₂ i ⟶ E₃ i) :
    gradedMap c α ≫ gradedMap c β = gradedMap c fun i ↦ α i ≫ β i := by
  ext
  simp

/-- A complex with zero differentials has homology in every degree. -/
instance hasHomology_graded (E : ι → C) (i : ι) : (graded c E).HasHomology i :=
  ShortComplex.hasHomology_of_zeros _ _ _

variable {c}

/-- If the differentials into and out of degree `i` vanish, the term in degree `i` is isomorphic
to the homology in degree `i`: every element is a cycle, and none but zero is a boundary. -/
def XIsoHomologyOfDEqZero (K : HomologicalComplex C c) (i : ι) [K.HasHomology i]
    (h₁ : K.d (c.prev i) i = 0) (h₂ : K.d i (c.next i) = 0) : K.X i ≅ K.homology i :=
  (K.iCyclesIso i (c.next i) rfl h₂).symm ≪≫ K.isoHomologyπ (c.prev i) i rfl h₁

/-- The isomorphism `K.XIsoHomologyOfDEqZero i h₁ h₂` sends a term to the class of the
corresponding cycle. -/
@[reassoc, simp]
lemma XIsoHomologyOfDEqZero_hom (K : HomologicalComplex C c) (i : ι) [K.HasHomology i]
    (h₁ : K.d (c.prev i) i = 0) (h₂ : K.d i (c.next i) = 0) :
    (K.XIsoHomologyOfDEqZero i h₁ h₂).hom = (K.iCyclesIso i (c.next i) rfl h₂).inv ≫
      K.homologyπ i := by
  simp [XIsoHomologyOfDEqZero]

/-- The isomorphism `K.XIsoHomologyOfDEqZero i h₁ h₂` sends a cycle to its homology class. -/
@[reassoc]
lemma iCycles_XIsoHomologyOfDEqZero_hom (K : HomologicalComplex C c) (i : ι) [K.HasHomology i]
    (h₁ : K.d (c.prev i) i = 0) (h₂ : K.d i (c.next i) = 0) :
    K.iCycles i ≫ (K.XIsoHomologyOfDEqZero i h₁ h₂).hom = K.homologyπ i := by
  simp [XIsoHomologyOfDEqZero]

/-- The inverse of `K.XIsoHomologyOfDEqZero i h₁ h₂` sends a homology class to its unique
representing cycle, viewed as a term. -/
@[reassoc, simp]
lemma XIsoHomologyOfDEqZero_inv (K : HomologicalComplex C c) (i : ι) [K.HasHomology i]
    (h₁ : K.d (c.prev i) i = 0) (h₂ : K.d i (c.next i) = 0) :
    (K.XIsoHomologyOfDEqZero i h₁ h₂).inv = (K.isoHomologyπ (c.prev i) i rfl h₁).inv ≫
      K.iCycles i := by
  simp [XIsoHomologyOfDEqZero]

/-- `𝟙 (K.X i)` is definitionally `𝟙 (K.sc i).X₂` since `K.X i` is definitionally `(K.sc i).X₂`.
-/
private lemma id_X_eq_id_sc_X₂ (K : HomologicalComplex C c) (i : ι) :
    𝟙 (K.X i) = 𝟙 (K.sc i).X₂ := rfl

/-- `K.iCycles i` is definitionally `(K.sc i).iCycles`. -/
private lemma iCycles_eq_sc (K : HomologicalComplex C c) (i : ι) [K.HasHomology i] :
    K.iCycles i = (K.sc i).iCycles := rfl

/-- `K.homologyπ i` is definitionally `(K.sc i).homologyπ`. -/
private lemma homologyπ_eq_sc (K : HomologicalComplex C c) (i : ι) [K.HasHomology i] :
    K.homologyπ i = (K.sc i).homologyπ := rfl

/-- `K.XIsoHomologyOfDEqZero i h₁ h₂` agrees with `(cyclesIsoX₂ _).symm ≪≫ asIsoHomologyπ _` on
`K.sc i`. -/
lemma XIsoHomologyOfDEqZero_eq_shortComplex (K : HomologicalComplex C c) (i : ι)
    [K.HasHomology i] (h₁ : K.d (c.prev i) i = 0) (h₂ : K.d i (c.next i) = 0) :
    K.XIsoHomologyOfDEqZero i h₁ h₂ =
      ((K.sc i).cyclesIsoX₂ h₂).symm ≪≫ (K.sc i).asIsoHomologyπ h₁ := by
  ext
  have hinj : (K.iCyclesIso i (c.next i) rfl h₂).inv = ((K.sc i).cyclesIsoX₂ h₂).inv := by
    rw [← cancel_mono (K.sc i).iCycles, ShortComplex.cyclesIsoX₂_inv_hom_id,
      ← iCycles_eq_sc, K.iCyclesIso_inv_hom_id, id_X_eq_id_sc_X₂]
  rw [XIsoHomologyOfDEqZero_hom, Iso.trans_hom, Iso.symm_hom, ShortComplex.asIsoHomologyπ_hom,
    hinj, homologyπ_eq_sc]

/-- If the differentials into and out of degree `i` vanish, the homology in degree `i` is the
term in degree `i`, so it is projective when that term is. -/
lemma projective_homology_of_d_eq_zero (K : HomologicalComplex C c) (i : ι) [K.HasHomology i]
    [Projective (K.X i)] (h₁ : K.d (c.prev i) i = 0) (h₂ : K.d i (c.next i) = 0) :
    Projective (K.homology i) :=
  Projective.of_iso (K.XIsoHomologyOfDEqZero i h₁ h₂) inferInstance

/-- The isomorphisms `XIsoHomologyOfDEqZero` are natural: in a degree where the differentials of
both complexes vanish, a morphism of complexes is its induced map on homology. -/
@[reassoc]
lemma XIsoHomologyOfDEqZero_hom_naturality {K L : HomologicalComplex C c} (f : K ⟶ L) (i : ι)
    [K.HasHomology i] [L.HasHomology i] (hK₁ : K.d (c.prev i) i = 0)
    (hK₂ : K.d i (c.next i) = 0) (hL₁ : L.d (c.prev i) i = 0) (hL₂ : L.d i (c.next i) = 0) :
    f.f i ≫ (L.XIsoHomologyOfDEqZero i hL₁ hL₂).hom =
      (K.XIsoHomologyOfDEqZero i hK₁ hK₂).hom ≫ homologyMap f i := by
  have : f.f i ≫ (L.iCyclesIso i (c.next i) rfl hL₂).inv =
      (K.iCyclesIso i (c.next i) rfl hK₂).inv ≫ cyclesMap f i := by
    simp [← cancel_mono (L.iCycles i)]
  simp [reassoc_of% this]

/-- A quasi-isomorphism between complexes with zero differentials is an isomorphism, since each
of its components is the induced map on homology. -/
lemma isIso_of_quasiIso_of_d_eq_zero {K L : HomologicalComplex C c} (f : K ⟶ L)
    [∀ i, K.HasHomology i] [∀ i, L.HasHomology i] [QuasiIso f] (hK : ∀ i j, K.d i j = 0)
    (hL : ∀ i j, L.d i j = 0) : IsIso f := by
  have (i : ι) : IsIso (f.f i) := by
    have h := XIsoHomologyOfDEqZero_hom_naturality f i (hK _ _) (hK _ _) (hL _ _) (hL _ _)
    rw [← Iso.eq_comp_inv] at h
    rw [h]
    infer_instance
  exact Hom.isIso_of_components f

/-- A morphism between complexes with zero differentials is a homotopy equivalence if and only if
each of its components is an isomorphism: homotopic morphisms between such complexes are equal. -/
lemma homotopyEquivalences_iff_isIso_f_of_d_eq_zero {C : Type*} [Category* C] [Preadditive C]
    {K L : HomologicalComplex C c} (f : K ⟶ L) (hK : ∀ i j, K.d i j = 0)
    (hL : ∀ i j, L.d i j = 0) : homotopyEquivalences C c f ↔ ∀ i, IsIso (f.f i) := by
  refine ⟨?_, fun _ ↦ ?_⟩
  · rintro ⟨e, rfl⟩ i
    exact ⟨e.inv.f i, by simpa using
        e.homotopyHomInvId.f_eq_of_dFrom_eq_zero_of_dTo_eq_zero (hK _ _) (hK _ _),
      by simpa using e.homotopyInvHomId.f_eq_of_dFrom_eq_zero_of_dTo_eq_zero (hL _ _) (hL _ _)⟩
  · have := Hom.isIso_of_components f
    exact homotopyEquivalences.of_isIso f

section

variable (K : HomologicalComplex C c) [∀ i, K.HasHomology i] {E : ι → C}
  (e : ∀ i, E i ⟶ K.cycles i)

/-- The morphism to `K` from the complex with zero differentials on a family of objects mapping
to the cycles of `K`. -/
@[simps]
abbrev fromGraded : graded c E ⟶ K where
  f i := e i ≫ K.iCycles i
  comm' _ _ _ := by simp

/-- On cycles, the morphism `K.fromGraded e` is given by `e`. -/
@[reassoc]
lemma iCyclesIso_inv_cyclesMap_fromGraded (i : ι) :
    ((graded c E).iCyclesIso i (c.next i) rfl rfl).inv ≫ cyclesMap (K.fromGraded e) i = e i := by
  simp [← cancel_mono (K.iCycles i)]

/-- On homology, the morphism `K.fromGraded e` is given by `e i ≫ K.homologyπ i`, once the homology
of `graded c E` in degree `i` is identified with its term `E i`. -/
@[reassoc]
lemma XIsoHomologyOfDEqZero_hom_homologyMap_fromGraded (i : ι) :
    ((graded c E).XIsoHomologyOfDEqZero i (by simp) (by simp)).hom ≫
      homologyMap (K.fromGraded e) i = e i ≫ K.homologyπ i := by
  rw [XIsoHomologyOfDEqZero_hom, Category.assoc, homologyπ_naturality,
    iCyclesIso_inv_cyclesMap_fromGraded_assoc]

/-- If every `e i` is an epimorphism, then `K.fromGraded e` induces epimorphisms on homology. -/
lemma epi_homologyMap_fromGraded [∀ i, Epi (e i)] (i : ι) :
    Epi (homologyMap (K.fromGraded e) i) := by
  rw [← epi_comp_iff_of_epi ((graded c E).XIsoHomologyOfDEqZero i (by simp) (by simp)).hom,
    XIsoHomologyOfDEqZero_hom_homologyMap_fromGraded]
  infer_instance

/-- The map out of the graded complex is a quasi-isomorphism at `i` exactly when
the map to homology at `i` is invertible. -/
lemma quasiIsoAt_fromGraded_iff (i : ι) :
    QuasiIsoAt (K.fromGraded e) i ↔ IsIso (e i ≫ K.homologyπ i) := by
  rw [quasiIsoAt_iff_isIso_homologyMap,
    ← isIso_comp_left_iff ((graded c E).XIsoHomologyOfDEqZero i (by simp) (by simp)).hom _,
    XIsoHomologyOfDEqZero_hom_homologyMap_fromGraded]

/-- If every `e i ≫ K.homologyπ i` is an isomorphism, for instance when each `e i` is a section
of `K.homologyπ i`, then `K.fromGraded e` is a quasi-isomorphism. -/
lemma quasiIso_fromGraded (he : ∀ i, IsIso (e i ≫ K.homologyπ i)) :
    QuasiIso (K.fromGraded e) where
  quasiIsoAt i := (K.quasiIsoAt_fromGraded_iff e i).2 (he i)

end

/-- Compatibility of `gradedMap` and `fromGraded`: if `α i ≫ e₂ i = e₁ i ≫ cyclesMap g i` in every
degree `i`, then `gradedMap c α ≫ L.fromGraded e₂ = K.fromGraded e₁ ≫ g`. -/
@[reassoc]
lemma gradedMap_fromGraded {K L : HomologicalComplex C c}
    [∀ i, K.HasHomology i] [∀ i, L.HasHomology i]
    {E₁ E₂ : ι → C} (α : ∀ i, E₁ i ⟶ E₂ i)
    (e₁ : ∀ i, E₁ i ⟶ K.cycles i) (e₂ : ∀ i, E₂ i ⟶ L.cycles i) (g : K ⟶ L)
    (h : ∀ i, α i ≫ e₂ i = e₁ i ≫ cyclesMap g i) :
    gradedMap c α ≫ L.fromGraded e₂ = K.fromGraded e₁ ≫ g := by
  ext i
  simp only [comp_f, gradedMap_f, reassoc_of% (h i), cyclesMap_i, Category.assoc]

end HomologicalComplex
