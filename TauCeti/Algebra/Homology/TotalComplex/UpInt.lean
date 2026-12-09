/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import TauCeti.Algebra.Homology.TotalComplex.MappingCone
import TauCeti.Algebra.Homology.ComplexShape.Signs
import TauCeti.Algebra.Homology.TotalComplex.AcyclicAssembly
import TauCeti.Algebra.Homology.TotalComplex.Basic

/-!
# Coaugmentations of integer-indexed total complexes

A coaugmentation of column zero induces a map to the total complex with its native differential
`d₁ + (-1)^p d₂`. Exact coaugmented rows make this map a quasi-isomorphism whenever each
antidiagonal has only finitely many nonzero terms. In particular this applies when the horizontal
index is nonnegative and the vertical complexes have a common lower bound, of any integer value.
The construction is the integer-indexed analogue of `HomologicalComplex₂.totalCoaugmentation`
from `TauCeti.Algebra.Homology.TotalComplex.UpNat`, with the same native total differential.
For a bicomplex with just column zero, `HomologicalComplex₂.isIso_totalCoaugmentationUpInt_single`
identifies the total complex with that column.
-/

public section

noncomputable section

open CategoryTheory Limits HomologicalComplex

namespace HomologicalComplex₂

variable {C : Type*} [Category* C] [Preadditive C]
  (K : HomologicalComplex₂ C (ComplexShape.up ℤ) (ComplexShape.up ℤ))
  [K.HasTotal (ComplexShape.up ℤ)] {E : CochainComplex C ℤ}
  (η : E ⟶ K.X 0) (hη : η ≫ K.d 0 1 = 0)

/-- The coaugmentation of the total complex induced by a coaugmentation of column zero. -/
def totalCoaugmentationUpInt : E ⟶ K.total (ComplexShape.up ℤ) where
  f n := η.f n ≫ K.ιTotal (ComplexShape.up ℤ) 0 n n (by simp)
  comm' := by
    rintro n _ rfl
    rw [Category.assoc, total_d, Preadditive.comp_add, ι_D₁, ι_D₂,
      d₁_eq K _ (ComplexShape.up_mk 0 1 rfl) n (n + 1) (by simp [add_comm]),
      d₂_eq K _ 0 (ComplexShape.up_mk n (n + 1) rfl) (n + 1) (by simp)]
    have h₁ : η.f n ≫ (K.d 0 1).f n = 0 := by
      rw [← HomologicalComplex.comp_f, hη, HomologicalComplex.zero_f]
    simp [reassoc_of% h₁]

/-- The total coaugmentation is the given column coaugmentation followed by the inclusion of
bidegree `(0,n)`. -/
@[simp]
lemma totalCoaugmentationUpInt_f (n : ℤ) :
    (K.totalCoaugmentationUpInt η hη).f n =
      η.f n ≫ K.ιTotal (ComplexShape.up ℤ) 0 n n (by simp) := by rfl

/-- Precomposing the coaugmentation of the total complex with a cochain map `g` gives the
coaugmentation induced by `g ≫ η`. -/
lemma comp_totalCoaugmentationUpInt {E' : CochainComplex C ℤ} (g : E' ⟶ E) :
    g ≫ K.totalCoaugmentationUpInt η hη =
      K.totalCoaugmentationUpInt (g ≫ η) (by rw [Category.assoc, hη, comp_zero]) := by
  ext n
  simp

/-- The total coaugmentation commutes with a morphism of bicomplexes. -/
@[reassoc (attr := simp)]
lemma totalCoaugmentationUpInt_total_map
    {L : HomologicalComplex₂ C (ComplexShape.up ℤ) (ComplexShape.up ℤ)}
    [L.HasTotal (ComplexShape.up ℤ)] (φ : K ⟶ L) :
    K.totalCoaugmentationUpInt η hη ≫ total.map φ (ComplexShape.up ℤ) =
      L.totalCoaugmentationUpInt (η ≫ φ.f 0)
        (by rw [Category.assoc, φ.comm, ← Category.assoc, hη, zero_comp]) := by
  ext n
  simp

section Row

variable [HasZeroObject C]

omit [K.HasTotal (ComplexShape.up ℤ)] in
/-- The coaugmentation of a horizontal row, from the single complex in degree zero. -/
def rowCoaugmentationUpInt (q : ℤ) :
    (HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj (E.X q) ⟶ K.flip.X q :=
  HomologicalComplex.mkHomFromSingle (η.f q) fun k hk ↦ by
    obtain rfl : k = 1 := by simpa using hk.symm
    simpa using HomologicalComplex.congr_hom hη q

omit [K.HasTotal (ComplexShape.up ℤ)] in
/-- In degree zero, the row coaugmentation is the component of the column coaugmentation. -/
@[reassoc (attr := simp)]
lemma rowCoaugmentationUpInt_f_zero (q : ℤ) :
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (E.X q)).inv ≫
      (K.rowCoaugmentationUpInt η hη q).f 0 = η.f q := by
  simp [rowCoaugmentationUpInt, HomologicalComplex.mkHomFromSingle_f]

end Row

/-- The identity coaugmentation of a bicomplex with only column zero is an isomorphism from
that column to the total complex. -/
lemma isIso_totalCoaugmentationUpInt_single [HasZeroObject C] (E : CochainComplex C ℤ)
    [HasTotal ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj E) (ComplexShape.up ℤ)] :
    IsIso (totalCoaugmentationUpInt ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj E)
      (HomologicalComplex.singleObjXSelf _ 0 E).inv (by
        rw [HomologicalComplex.single_obj_d, comp_zero])) := by
  let S : HomologicalComplex₂ C (ComplexShape.up ℤ) (ComplexShape.up ℤ) :=
    (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj E
  have (n : ℤ) : IsIso (S.ιTotal (ComplexShape.up ℤ) 0 n n (by simp)) :=
    S.isIso_ιTotal_of_isZero (ComplexShape.up ℤ) 0 (fun p hp ↦
      HomologicalComplex.isZero_single_obj_X _ _ _ _ hp)
      (fun _ _ h ↦ by simpa only [ComplexShape.π_def, add_right_inj] using h) (by simp)
  have (n : ℤ) : IsIso ((totalCoaugmentationUpInt S
      (HomologicalComplex.singleObjXSelf _ 0 E).inv (by
        rw [HomologicalComplex.single_obj_d, comp_zero])).f n) := by
    rw [totalCoaugmentationUpInt_f]
    infer_instance
  exact HomologicalComplex.Hom.isIso_of_components _

end HomologicalComplex₂

namespace HomologicalComplex₂

variable {C : Type*} [Category* C] [Abelian C]
  (K : HomologicalComplex₂ C (ComplexShape.up ℤ) (ComplexShape.up ℤ))
  [K.HasTotal (ComplexShape.up ℤ)] {E : CochainComplex C ℤ}

/-- Let `φ` be a morphism of bicomplexes to `K` from the bicomplex with just column zero, the
complex `E`. If `φ` is a quasi-isomorphism on every row and every antidiagonal of `K` has finitely
many nonzero terms, then the coaugmentation `E ⟶ Tot K` induced by the column zero of `φ` is a
quasi-isomorphism. -/
theorem quasiIso_totalCoaugmentationUpInt_of_rows
    (φ : (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj E ⟶ K)
    (hfin : ∀ n : ℤ, {p : ℤ | ¬ IsZero ((K.X p).X (n - p))}.Finite)
    (hφ : ∀ q, QuasiIso (((eval C _ q).mapHomologicalComplex _).map φ)) :
    QuasiIso (K.totalCoaugmentationUpInt
      ((HomologicalComplex.singleObjXSelf _ 0 E).inv ≫ φ.f 0) (by
        rw [Category.assoc, φ.comm, HomologicalComplex.single_obj_d, zero_comp, comp_zero])) := by
  let S : HomologicalComplex₂ C (ComplexShape.up ℤ) (ComplexShape.up ℤ) :=
    (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj E
  have hS (n : ℤ) : {p : ℤ | ¬ IsZero ((S.X p).X (n - p))}.Finite := by
    refine (Set.finite_singleton 0).subset fun p hp ↦ ?_
    by_contra hp'
    exact hp ((HomologicalComplex.eval C _ _).map_isZero
      (HomologicalComplex.isZero_single_obj_X _ _ _ _ hp'))
  have := hasTotal_of_finite_antidiagonals S hS
  have := quasiIso_total_map_of_finite_antidiagonals φ hS hfin
    (.inr fun q ↦ (quasiIso_flipFunctor_map_f_iff φ q).2 (hφ q))
  have := isIso_totalCoaugmentationUpInt_single E
  rw [← totalCoaugmentationUpInt_total_map S (HomologicalComplex.singleObjXSelf _ 0 E).inv
    (by rw [HomologicalComplex.single_obj_d, comp_zero])]
  infer_instance

/-- Let `φ` be a morphism of bicomplexes to `K` from the bicomplex with just column zero, the
complex `E`, which is a quasi-isomorphism of complexes of columns. If every antidiagonal of `K`
has finitely many nonzero terms, then the coaugmentation `E ⟶ Tot K` induced by the column zero
of `φ` is a quasi-isomorphism. -/
theorem quasiIso_totalCoaugmentationUpInt_of_quasiIso
    (φ : (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj E ⟶ K) [QuasiIso φ]
    (hfin : ∀ n : ℤ, {p : ℤ | ¬ IsZero ((K.X p).X (n - p))}.Finite) :
    QuasiIso (K.totalCoaugmentationUpInt
      ((HomologicalComplex.singleObjXSelf _ 0 E).inv ≫ φ.f 0) (by
        rw [Category.assoc, φ.comm, HomologicalComplex.single_obj_d, zero_comp, comp_zero])) :=
  -- the rows of `φ` are its images under the evaluations, which preserve homology
  K.quasiIso_totalCoaugmentationUpInt_of_rows φ hfin fun _ ↦ inferInstance

variable (η : E ⟶ K.X 0) (hη : η ≫ K.d 0 1 = 0)

/-- Exact coaugmented rows make the coaugmentation into a total complex a quasi-isomorphism
when every antidiagonal has finitely many nonzero terms. -/
theorem quasiIso_totalCoaugmentationUpInt
    (hfin : ∀ n : ℤ, {p : ℤ | ¬ IsZero ((K.X p).X (n - p))}.Finite)
    (hrows : ∀ q, QuasiIso (K.rowCoaugmentationUpInt η hη q)) :
    QuasiIso (K.totalCoaugmentationUpInt η hη) := by
  let φ : (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj E ⟶ K :=
    HomologicalComplex.mkHomFromSingle η fun k hk ↦ by
      obtain rfl : k = 1 := by simpa using hk.symm
      exact hη
  have hφ : (HomologicalComplex.singleObjXSelf _ 0 E).inv ≫ φ.f 0 = η := by
    simp [φ, HomologicalComplex.mkHomFromSingle_f]
  have hφrows (q : ℤ) : QuasiIso (((eval C _ q).mapHomologicalComplex _).map φ) := by
    let e := (HomologicalComplex.singleMapHomologicalComplex (eval C (ComplexShape.up ℤ) q)
      (ComplexShape.up ℤ) 0).app E
    have he : K.rowCoaugmentationUpInt η hη q =
        e.inv ≫ ((eval C _ q).mapHomologicalComplex _).map φ := by
      refine HomologicalComplex.from_single_hom_ext ?_
      suffices η.f q = (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 E).inv.f q ≫
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 E).hom.f q ≫ η.f q by
        simpa [rowCoaugmentationUpInt, e, φ, HomologicalComplex.mkHomFromSingle_f] using this
      rw [← Category.assoc, ← HomologicalComplex.comp_f, Iso.inv_hom_id,
        HomologicalComplex.id_f, Category.id_comp]
    have := hrows q
    rw [he] at this
    exact (quasiIso_iff_comp_left e.inv _).1 this
  have := K.quasiIso_totalCoaugmentationUpInt_of_rows φ hfin hφrows
  -- the column zero of `φ` is `η`
  convert this using 2
  exact hφ.symm

end HomologicalComplex₂
