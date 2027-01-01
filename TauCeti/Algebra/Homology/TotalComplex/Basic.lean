/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Embedding.HomEquiv
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.TotalComplexSymmetry
public import Mathlib.CategoryTheory.GradedObject.Monoidal
public import TauCeti.Algebra.Homology.ComplexShape.Signs
public import TauCeti.Algebra.Homology.Embedding.Add
public import TauCeti.Algebra.Homology.Embedding.ExtendHomology.Basic
public import TauCeti.Algebra.Homology.HomologySequenceLemmas

/-!
# Total complexes of first-quadrant bicomplexes

A bicomplex indexed by `ℕ × ℕ` with homological differentials has only finitely many terms
`(K.X p).X q` with `p + q = n`, so its total complex exists in any preadditive category with finite
coproducts. Its differential is `d₁ + (-1)ᵖ d₂` on the summand `(K.X p).X q`, by Mathlib's sign
convention `TotalComplexShape (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ)`.
The symmetry between the total complexes of a bicomplex and its flip is given by the instance
`HomologicalComplex₂.totalComplexShapeSymmetryDownNat` from
`TauCeti.Algebra.Homology.ComplexShape.Signs`.

An augmentation `ε : K.X 0 ⟶ E` of the column `0` by a chain complex `E`, that is a chain map
vanishing on the image of the horizontal differential `K.d 1 0`, induces a chain map
`HomologicalComplex₂.totalAugmentation` from the total complex to `E`. For the bicomplex whose
only column is `E`, in degree `0`, this map is an isomorphism.

When `C` is abelian, a map of first-quadrant bicomplexes which is a quasi-isomorphism on every row
`⋯ ⟶ (K.X 1).X q ⟶ (K.X 0).X q` induces a quasi-isomorphism of total complexes. Applied to a map
to the bicomplex with the single column `E`, this says that exactness of the augmented rows
`⋯ ⟶ (K.X 1).X q ⟶ (K.X 0).X q ⟶ E.X q ⟶ 0` makes the augmentation of the total complex a
quasi-isomorphism, as for the Čech complex of a cover or an acyclic resolution. The converse fails
in general. The proof filters the total complex by rows: row `0` is a subcomplex, the quotient is
the total complex of the remaining rows placed one degree higher, and an induction on the degree
compares the homology sequences of these short exact sequences.

## Main definitions and results

* `HomologicalComplex₂.verticalHomology`: the complex of vertical homology objects.
* `HomologicalComplex₂.flipXIso`: the row `q` of a bicomplex as the evaluation in degree `q` of its
  columns.
* `HomologicalComplex₂.mono_ιTotal`: the inclusion of a summand into a total complex is a
  monomorphism.
* `HomologicalComplex₂.ιTotal_total_d_of_rel`: the differential of a total complex on a summand,
  for bicomplexes of any shape, and `HomologicalComplex₂.ιTotal_total_d_down` for those of chain
  complexes indexed by `ℤ`.
* `HomologicalComplex₂.total.hom_ext_of_isZero`: morphisms out of a total complex are determined on
  the summands in a family of columns outside which the bicomplex vanishes.
* `HomologicalComplex₂.hasTotal_of_hasFiniteCoproducts`: bicomplexes with finitely many
  bidegrees of each total degree, such as first-quadrant bicomplexes, have total complexes.
* `HomologicalComplex₂.totalAugmentation`: the chain map from the total complex induced by an
  augmentation of the column `0`.
* `HomologicalComplex₂.total_map_totalAugmentation`: naturality of the augmentation under maps
  of bicomplexes.
* `HomologicalComplex₂.isIso_totalAugmentation_single`: the total complex of a bicomplex with a
  single column is that column.
* `HomologicalComplex₂.isIso_totalAugmentation_of_isZero`: the same for any bicomplex whose
  columns `p + 1` vanish, augmented by an isomorphism.
* `HomologicalComplex₂.rowZeroShortComplex`: the degreewise split short exact sequence
  `row 0 ⟶ Tot K ⟶ Tot (rowsSucc K)[1]`, where `HomologicalComplex₂.rowsSucc K` is the bicomplex
  of the rows `≥ 1` of `K`, a functor of `K` (`HomologicalComplex₂.rowsSuccFunctor`); the
  inclusion `HomologicalComplex₂.rowZeroι` and the projection `HomologicalComplex₂.dropRowZero`
  are natural (`HomologicalComplex₂.rowZeroι_naturality`,
  `HomologicalComplex₂.dropRowZero_naturality`) along the morphisms
  `HomologicalComplex₂.rowsSuccMap` of the bicomplexes of rows `≥ 1`.
* `HomologicalComplex₂.columnZeroι`: the inclusion of the column `0` into the total complex;
  followed by the augmentation induced by `ε` it is `ε`
  (`HomologicalComplex₂.columnZeroι_totalAugmentation`). It is the inclusion of the row `0` of the
  flipped bicomplex (`HomologicalComplex₂.flipXIso_inv_rowZeroι_totalFlipIso_hom`).
* `HomologicalComplex₂.ιTotal_total_d_succ_succ`: the differential of the total complex on a
  summand of positive bidegree.
* `HomologicalComplex₂.total_map_flip_totalFlipIso_hom`,
  `HomologicalComplex₂.total_map_totalFlipIso_inv`: naturality of the signed isomorphism
  between the total complexes of a bicomplex and of its flip, for any total complex shape with a
  symmetry.
* `HomologicalComplex₂.quasiIso_total_map_flip_iff`: a map of bicomplexes induces a
  quasi-isomorphism of total complexes if and only if its flip does.
* `HomologicalComplex₂.quasiIso_flipFunctor_map_f_iff`,
  `HomologicalComplex₂.quasiIso_flipFunctor_map_flipFunctor_map_f_iff`: the rows of the flip of a
  map of bicomplexes are, by definition, its images under the evaluations of the columns, and the
  rows of the flip of its flip are its columns.
* `HomologicalComplex₂.quasiIso_total_map_of_rows`: a map of bicomplexes which is a
  quasi-isomorphism on every row induces a quasi-isomorphism of total complexes.
* `HomologicalComplex₂.exactAt_total_of_rows`: rows exact along the diagonal `p + q = n` make the
  total complex exact in degree `n`.
* `HomologicalComplex₂.quasiIso_totalAugmentation_of_rows`: exact augmented rows make the
  augmentation of the total complex a quasi-isomorphism, and so does any augmentation through
  which such an augmentation factors by a quasi-isomorphism
  (`HomologicalComplex₂.quasiIso_totalAugmentation_of_rows_of_quasiIso`).
* `HomologicalComplex₂.quasiIso_totalAugmentation_of_quasiIso_rows`: the same statement for an
  augmentation `ε : K.X 0 ⟶ E` of the column `0`, asking that each row `q` resolve `E.X q` through
  `ε.f q`; `HomologicalComplex₂.map_eval_toSingle₀Equiv_symm` identifies the rows of the induced
  map to the single column `E`.

## References

* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994,
  Section 2.7, for the acyclic assembly lemma, of which the statement on rows is the relative form.
-/

public section

noncomputable section

open CategoryTheory Limits

universe v u

namespace HomologicalComplex₂

/-- The complex `i ↦ H_q(K.X i)` of the vertical homology objects of a bicomplex, with the
differential induced by the horizontal differential. -/
noncomputable abbrev verticalHomology {C : Type*} [Category* C] [Limits.HasZeroMorphisms C]
    [CategoryWithHomology C] {ι₁ ι₂ : Type*} {c₁ : ComplexShape ι₁} {c₂ : ComplexShape ι₂}
    (K : HomologicalComplex₂ C c₁ c₂) (q : ι₂) : HomologicalComplex C c₁ :=
  ((HomologicalComplex.homologyFunctor C c₂ q).mapHomologicalComplex c₁).obj K

/-- Taking vertical homology sends a horizontal differential to its induced homology map. -/
lemma verticalHomology_d {C : Type*} [Category* C] [Limits.HasZeroMorphisms C]
    [CategoryWithHomology C] {ι₁ ι₂ : Type*} {c₁ : ComplexShape ι₁} {c₂ : ComplexShape ι₂}
    (K : HomologicalComplex₂ C c₁ c₂) (q : ι₂) (i j : ι₁) :
    (K.verticalHomology q).d i j = HomologicalComplex.homologyMap (K.d i j) q := rfl

/-! ### The rows of a bicomplex

The row `q` of `K` is the term `K.flip.X q` of the flipped bicomplex. It is also the complex
obtained by applying the evaluation functor in degree `q` to the columns of `K`, and in this form
it is compatible with functorial constructions. -/

section Rows

variable {C : Type*} [Category* C] [HasZeroMorphisms C] {I₁ I₂ : Type*}
  {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂} (K L : HomologicalComplex₂ C c₁ c₂)

/-- The complex of the terms of degree `q` of the columns of `K` is the row `q` of `K`.
Applied to `K.flip`, it identifies the rows of `K.flip` with the columns `K.flip.flip.X p`, that is
`K.X p`, of `K`. -/
def flipXIso (q : I₂) :
    ((HomologicalComplex.eval C c₂ q).mapHomologicalComplex c₁).obj K ≅ K.flip.X q :=
  Iso.refl _

/-- The components of `flipXIso` are identities. -/
@[simp]
lemma flipXIso_hom_f (q : I₂) (p : I₁) : (K.flipXIso q).hom.f p = 𝟙 ((K.X p).X q) := (rfl)

/-- The components of the inverse of `flipXIso` are identities. -/
@[simp]
lemma flipXIso_inv_f (q : I₂) (p : I₁) : (K.flipXIso q).inv.f p = 𝟙 ((K.X p).X q) := (rfl)

/-- The differential between the rows of `K` is the vertical differential of its columns. -/
@[reassoc]
lemma flipXIso_hom_comp_flip_d (q q' : I₂) :
    (K.flipXIso q).hom ≫ K.flip.d q q' =
      (NatTrans.mapHomologicalComplex (HomologicalComplex.dNatTrans C c₂ q q') c₁).app K ≫
        (K.flipXIso q').hom := by
  ext p
  simp

/-- Under the identifications `flipXIso`, the components of the differential between the rows of `K`
are the vertical differentials of its columns. -/
lemma flipXIso_hom_d_flipXIso_inv_f (q q' : I₂) (p : I₁) :
    ((K.flipXIso q).hom ≫ K.flip.d q q' ≫ (K.flipXIso q').inv).f p = (K.X p).d q q' := by
  rw [flipXIso_hom_comp_flip_d_assoc, Iso.hom_inv_id, Category.comp_id]
  simp

variable {K L} in
/-- `flipXIso` is natural in the bicomplex. -/
@[reassoc]
lemma flipXIso_hom_naturality (φ : K ⟶ L) (q : I₂) :
    (K.flipXIso q).hom ≫ ((flipFunctor C c₁ c₂).map φ).f q =
      ((HomologicalComplex.eval C c₂ q).mapHomologicalComplex c₁).map φ ≫ (L.flipXIso q).hom := by
  ext p
  simp

end Rows

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- The inclusion of a summand into a total complex is a monomorphism, split by the coproduct
projection onto that summand. -/
instance mono_ιTotal {I₁ I₂ I₁₂ : Type*} {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂}
    (K : HomologicalComplex₂ C c₁ c₂) (c₁₂ : ComplexShape I₁₂) [TotalComplexShape c₁ c₂ c₁₂]
    [DecidableEq I₁₂] [K.HasTotal c₁₂] (i₁ : I₁) (i₂ : I₂) (i₁₂ : I₁₂)
    (h : ComplexShape.π c₁ c₂ c₁₂ (i₁, i₂) = i₁₂) : Mono (K.ιTotal c₁₂ i₁ i₂ i₁₂ h) := by
  classical
  exact SplitMono.mono ⟨Sigma.π (K.toGradedObject.mapObjFun (ComplexShape.π c₁ c₂ c₁₂) i₁₂)
    ⟨(i₁, i₂), h⟩, Sigma.ι_π_eq_id _ _⟩

/-- If all columns of a bicomplex outside the family `e` vanish, then morphisms out of a term of its
total complex agree as soon as they agree on the summands in the columns `e i`. -/
lemma total.hom_ext_of_isZero {ι I₁ I₂ I₁₂ : Type*} {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂}
    {K : HomologicalComplex₂ C c₁ c₂} {c₁₂ : ComplexShape I₁₂} [TotalComplexShape c₁ c₂ c₁₂]
    [DecidableEq I₁₂] [K.HasTotal c₁₂] (e : ι → I₁)
    (hK : ∀ i₁, (∀ i, e i ≠ i₁) → IsZero (K.X i₁)) {A : C} {i₁₂ : I₁₂}
    {f g : (K.total c₁₂).X i₁₂ ⟶ A}
    (h : ∀ (i : ι) (i₂ : I₂) (hi : ComplexShape.π c₁ c₂ c₁₂ (e i, i₂) = i₁₂),
      K.ιTotal c₁₂ (e i) i₂ i₁₂ hi ≫ f = K.ιTotal c₁₂ (e i) i₂ i₁₂ hi ≫ g) : f = g := by
  refine total.hom_ext _ fun i₁ i₂ hi ↦ ?_
  by_cases he : ∃ i, e i = i₁
  · obtain ⟨i, rfl⟩ := he
    exact h i i₂ hi
  · exact ((HomologicalComplex.eval C _ i₂).map_isZero (hK i₁ (not_exists.1 he))).eq_of_src _ _

/-- The differential of the total complex on the summand of bidegree `(i₁, i₂)`, for bidegrees out
of which both the horizontal and the vertical differential go. -/
@[reassoc]
lemma ιTotal_total_d_of_rel {I₁ I₂ I₁₂ : Type*} {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂}
    (K : HomologicalComplex₂ C c₁ c₂) (c₁₂ : ComplexShape I₁₂) [TotalComplexShape c₁ c₂ c₁₂]
    [DecidableEq I₁₂] [K.HasTotal c₁₂] {i₁ i₁' : I₁} (h₁ : c₁.Rel i₁ i₁') {i₂ i₂' : I₂}
    (h₂ : c₂.Rel i₂ i₂') {i₁₂ i₁₂' : I₁₂} (h : ComplexShape.π c₁ c₂ c₁₂ (i₁, i₂) = i₁₂)
    (h' : ComplexShape.π c₁ c₂ c₁₂ (i₁', i₂) = i₁₂') :
    K.ιTotal c₁₂ i₁ i₂ i₁₂ h ≫ (K.total c₁₂).d i₁₂ i₁₂' =
      ComplexShape.ε₁ c₁ c₂ c₁₂ (i₁, i₂) • ((K.d i₁ i₁').f i₂ ≫ K.ιTotal c₁₂ i₁' i₂ i₁₂' h') +
        ComplexShape.ε₂ c₁ c₂ c₁₂ (i₁, i₂) • ((K.X i₁).d i₂ i₂' ≫
          K.ιTotal c₁₂ i₁ i₂' i₁₂' ((c₁₂.π_eq_of_rel h₁ h₂).symm.trans h')) := by
  rw [total_d, Preadditive.comp_add, ι_D₁, ι_D₂, d₁_eq K c₁₂ h₁ i₂ i₁₂' h',
    d₂_eq K c₁₂ i₁ h₂ i₁₂' ((c₁₂.π_eq_of_rel h₁ h₂).symm.trans h')]

/-- For a bicomplex of chain complexes indexed by `ℤ`, the differential of the total complex is
`d₁ + (-1)^p d₂` on the summand of bidegree `(p, q)`. -/
@[reassoc]
lemma ιTotal_total_d_down (K : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ))
    [K.HasTotal (ComplexShape.down ℤ)] (p q n p' q' n' : ℤ) (h : p + q = n) (hp : p' + 1 = p)
    (hq : q' + 1 = q) (hn : n' + 1 = n) :
    K.ιTotal (ComplexShape.down ℤ) p q n h ≫ (K.total (ComplexShape.down ℤ)).d n n' =
      (K.d p p').f q ≫ K.ιTotal (ComplexShape.down ℤ) p' q n' (by simp; omega) +
        p.negOnePow • ((K.X p).d q q' ≫
          K.ιTotal (ComplexShape.down ℤ) p q' n' (by simp; omega)) := by
  rw [K.ιTotal_total_d_of_rel _ (ComplexShape.down_mk p p' hp) (ComplexShape.down_mk q q' hq) h
    (by simp; omega)]
  simp

/-- A bicomplex with finitely many bidegrees of each total degree has a total complex in a category
with finite coproducts. This applies to bicomplexes indexed by a monoid with finite antidiagonals
(`ComplexShape.finite_π_preimage_singleton`), such as first-quadrant bicomplexes, with homological
or cohomological differentials. -/
instance hasTotal_of_hasFiniteCoproducts [HasFiniteCoproducts C] {I₁ I₂ I₁₂ : Type*}
    {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂} (K : HomologicalComplex₂ C c₁ c₂)
    (c₁₂ : ComplexShape I₁₂) [TotalComplexShape c₁ c₂ c₁₂]
    [∀ n, Finite (ComplexShape.π c₁ c₂ c₁₂ ⁻¹' {n})] : K.HasTotal c₁₂ :=
  fun _ ↦ inferInstance

variable (K : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ))
  [K.HasTotal (ComplexShape.down ℕ)] {E : ChainComplex C ℕ} (ε : K.X 0 ⟶ E) (hε : K.d 1 0 ≫ ε = 0)

/-- The inclusion of column `0` into the total complex. -/
def columnZeroι : K.X 0 ⟶ K.total (ComplexShape.down ℕ) where
  f n := K.ιTotal (ComplexShape.down ℕ) 0 n n (by simp)
  comm' := by
    rintro _ n rfl
    rw [total_d, Preadditive.comp_add, ι_D₁, ι_D₂, d₁_eq_zero _ _ _ _ _ (by simp), zero_add,
      d₂_eq K _ 0 (ComplexShape.down_mk _ _ rfl) n (by simp)]
    simp

/-- The inclusion of column `0` sends `(K.X 0).X n` into the total complex in degree `n`. -/
@[simp]
lemma columnZeroι_f (n : ℕ) :
    (columnZeroι K).f n = K.ιTotal (ComplexShape.down ℕ) 0 n n (by simp) :=
  (rfl)

/-- The inclusion of column `0` in the total complex is natural. -/
@[reassoc]
lemma columnZeroι_naturality
    {L : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ)}
    [L.HasTotal (ComplexShape.down ℕ)] (φ : K ⟶ L) :
    φ.f 0 ≫ columnZeroι L = columnZeroι K ≫ total.map φ (ComplexShape.down ℕ) := by
  ext n
  simp

/-- The differential of the total complex on the summand of bidegree `(p + 1, q + 1)`: the
horizontal differential plus `(-1)ᵖ⁺¹` times the vertical one. -/
@[reassoc]
lemma ιTotal_total_d_succ_succ (p q n : ℕ) (h : p + q = n) :
    K.ιTotal (ComplexShape.down ℕ) (p + 1) (q + 1) (n + 2) (by simp; omega) ≫
        (K.total (ComplexShape.down ℕ)).d (n + 2) (n + 1) =
      (K.d (p + 1) p).f (q + 1) ≫
          K.ιTotal (ComplexShape.down ℕ) p (q + 1) (n + 1) (by simp; omega) +
        (-1 : ℤ) ^ (p + 1) • (K.X (p + 1)).d (q + 1) q ≫
          K.ιTotal (ComplexShape.down ℕ) (p + 1) q (n + 1) (by simp; omega) := by
  rw [K.ιTotal_total_d_of_rel _ (ComplexShape.down_mk _ _ rfl) (ComplexShape.down_mk _ _ rfl) _
    (by simp; omega)]
  simp [Units.smul_def]

/-- The components of `totalAugmentation`: `ε` on the column `0` and zero on the other columns. -/
private def totalAugmentationAux (n p q : ℕ)
    (h : ComplexShape.π (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ)
      (p, q) = n) :
    (K.X p).X q ⟶ E.X n :=
  match p, h with
  | 0, h => ε.f q ≫ (E.XIsoOfEq (by simpa using h)).hom
  | _ + 1, _ => 0

/-- The chain map from the total complex of a first-quadrant bicomplex `K` to a chain complex `E`
induced by an augmentation `ε : K.X 0 ⟶ E` of the column `0` vanishing on the image of the
horizontal differential: it is `ε` on the summands `(K.X 0).X q` and zero on the other columns. -/
def totalAugmentation : K.total (ComplexShape.down ℕ) ⟶ E where
  f n := K.totalDesc (totalAugmentationAux K ε n)
  comm' := by
    rintro _ n rfl
    refine total.hom_ext _ fun p q h ↦ ?_
    rw [ι_totalDesc_assoc, total_d, Preadditive.add_comp, Preadditive.comp_add, ι_D₁_assoc,
      ι_D₂_assoc]
    -- On the column `0` this is the commutation of `ε` with the vertical differentials, and on
    -- the column `1` it is `K.d 1 0 ≫ ε = 0`; the other terms land in columns `p ≥ 1`.
    rcases p with _ | p
    · obtain rfl : q = n + 1 := by simpa using h
      rw [d₁_eq_zero _ _ _ _ _ (by simp), zero_comp, zero_add,
        d₂_eq K _ 0 (ComplexShape.down_mk _ _ rfl) n (by simp)]
      simp [totalAugmentationAux]
    · have h' : ComplexShape.π (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ)
          (p, q) = n := by
        simp at h ⊢
        omega
      rw [d₁_eq K _ (ComplexShape.down_mk _ _ rfl) q n h']
      have h₂ : K.d₂ (ComplexShape.down ℕ) (p + 1) q n ≫
          K.totalDesc (K.totalAugmentationAux ε n) = 0 := by
        rcases q with _ | q
        · rw [d₂_eq_zero _ _ _ _ _ (by simp), zero_comp]
        · rw [d₂_eq K _ (p + 1) (ComplexShape.down_mk _ _ rfl) n
            (by simp at h ⊢; omega)]
          simp [totalAugmentationAux]
      rw [h₂, add_zero]
      rcases p with _ | p
      · simp [totalAugmentationAux, ← HomologicalComplex.comp_f_assoc, hε]
      · simp [totalAugmentationAux]

/-- On the summand `(K.X 0).X q`, the augmentation of the total complex is the component of `ε` in
degree `q`. -/
@[reassoc (attr := simp)]
lemma ιTotal_totalAugmentation_f_zero (q : ℕ) :
    K.ιTotal (ComplexShape.down ℕ) 0 q q (zero_add q) ≫ (K.totalAugmentation ε hε).f q =
      ε.f q := by
  simp [totalAugmentation, totalAugmentationAux]

/-- The augmentation of the total complex vanishes on the columns `p + 1`. -/
@[reassoc (attr := simp)]
lemma ιTotal_totalAugmentation_f_succ (p q n : ℕ)
    (h : ComplexShape.π (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ)
      (p + 1, q) = n) :
    K.ιTotal (ComplexShape.down ℕ) (p + 1) q n h ≫ (K.totalAugmentation ε hε).f n = 0 := by
  simp [totalAugmentation, totalAugmentationAux]

/-- On column `0`, the augmentation of the total complex induced by `ε` is `ε`. -/
@[reassoc (attr := simp)]
lemma columnZeroι_totalAugmentation : columnZeroι K ≫ K.totalAugmentation ε hε = ε := by
  ext n
  simp

/-- Composing the augmentation of the total complex with a chain map `g` gives the augmentation
induced by `ε ≫ g`. -/
lemma totalAugmentation_comp {E' : ChainComplex C ℕ} (g : E ⟶ E') :
    K.totalAugmentation ε hε ≫ g =
      K.totalAugmentation (ε ≫ g) (by rw [← Category.assoc, hε, zero_comp]) := by
  ext n p q h
  rcases p with _ | p
  · obtain rfl : q = n := by simpa using h
    simp
  · simp

/-- Taking total complexes commutes with pulling back an augmentation along a bicomplex map. -/
@[reassoc (attr := simp)]
lemma total_map_totalAugmentation
    {L : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ)}
    [L.HasTotal (ComplexShape.down ℕ)] (φ : K ⟶ L) (η : L.X 0 ⟶ E)
    (hη : L.d 1 0 ≫ η = 0) :
    total.map φ (ComplexShape.down ℕ) ≫ L.totalAugmentation η hη =
      K.totalAugmentation (φ.f 0 ≫ η)
        (by rw [← Category.assoc, ← φ.comm, Category.assoc, hη, comp_zero]) := by
  ext n p q h
  rcases p with _ | p
  · obtain rfl : q = n := by simpa using h
    simp
  · simp

/-- **A bicomplex concentrated in the column `0` has that column as its total complex.** If every
column `p + 1` of `K` vanishes, the augmentation of the total complex by an isomorphism
`ε : K.X 0 ≅ E` is an isomorphism. -/
lemma isIso_totalAugmentation_of_isZero (hK : ∀ p q, IsZero ((K.X (p + 1)).X q)) [IsIso ε] :
    IsIso (K.totalAugmentation ε hε) := by
  -- The inverse is `ε⁻¹` followed by the inclusion of the column `0`.
  refine ⟨inv ε ≫ columnZeroι K, ?_, by simp⟩
  ext n p q h
  rcases p with _ | p
  · obtain rfl : q = n := by simpa using h
    simp
  · exact (hK p q).eq_of_src _ _

section Single

variable [HasZeroObject C] (E : ChainComplex C ℕ)

/-- The identity of `E` is an augmentation of the bicomplex with the single column `E`. -/
lemma single_d_comp_singleObjXSelf_hom :
    ((HomologicalComplex.single _ (ComplexShape.down ℕ) 0).obj E).d 1 0 ≫
      (HomologicalComplex.singleObjXSelf _ 0 E).hom = 0 := by
  rw [HomologicalComplex.single_obj_d, zero_comp]

variable [HasTotal ((HomologicalComplex.single _ (ComplexShape.down ℕ) 0).obj E)
  (ComplexShape.down ℕ)]

/-- The total complex of the bicomplex with the single column `E` in degree `0` is `E`: its
augmentation by the identity of `E` is an isomorphism. -/
lemma isIso_totalAugmentation_single :
    IsIso (totalAugmentation ((HomologicalComplex.single _ (ComplexShape.down ℕ) 0).obj E)
      (HomologicalComplex.singleObjXSelf _ 0 E).hom (single_d_comp_singleObjXSelf_hom E)) :=
  isIso_totalAugmentation_of_isZero _ _ _ fun p q ↦ (HomologicalComplex.eval C _ q).map_isZero
    (HomologicalComplex.isZero_single_obj_X _ _ _ _ (by simp))

variable {E}

omit [K.HasTotal (ComplexShape.down ℕ)]
  [HasTotal ((HomologicalComplex.single _ (ComplexShape.down ℕ) 0).obj E)
    (ComplexShape.down ℕ)] in
/-- The column `0` of a map `φ` from `K` to the bicomplex with the single column `E` is an
augmentation of `K`: it vanishes on the image of the horizontal differential `K.d 1 0`. -/
lemma d_comp_f_zero_singleObjXSelf_hom
    (φ : K ⟶ (HomologicalComplex.single _ (ComplexShape.down ℕ) 0).obj E) :
    K.d 1 0 ≫ φ.f 0 ≫ (HomologicalComplex.singleObjXSelf _ 0 E).hom = 0 := by
  rw [← Category.assoc, ← φ.comm, HomologicalComplex.single_obj_d, comp_zero, zero_comp]

end Single

section Flip

variable {I₁ I₂ J : Type*} {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂}
  {K L : HomologicalComplex₂ C c₁ c₂} (φ : K ⟶ L) (c : ComplexShape J)
  [TotalComplexShape c₁ c₂ c] [TotalComplexShape c₂ c₁ c] [TotalComplexShapeSymmetry c₁ c₂ c]
  [DecidableEq J] [K.HasTotal c] [L.HasTotal c]

/-- The flip of a bicomplex with a total complex has a total complex, also when the flip is
written as the image of the bicomplex under `HomologicalComplex₂.flipFunctor`. -/
instance : ((flipFunctor C c₁ c₂).obj K).HasTotal c := inferInstanceAs (K.flip.HasTotal c)

/-- The signed isomorphism `HomologicalComplex₂.totalFlipIso` between the total complexes of the
flip and of a bicomplex is natural. -/
@[reassoc]
lemma total_map_flip_totalFlipIso_hom :
    total.map ((flipFunctor C c₁ c₂).map φ) c ≫ (L.totalFlipIso c).hom =
      (K.totalFlipIso c).hom ≫ total.map φ c := by
  ext j i₂ i₁ h
  simp [ιTotal_totalFlipIso_f_hom_assoc]

/-- The inverse of the signed isomorphism `HomologicalComplex₂.totalFlipIso` is natural. -/
@[reassoc]
lemma total_map_totalFlipIso_inv :
    total.map φ c ≫ (L.totalFlipIso c).inv =
      (K.totalFlipIso c).inv ≫ total.map ((flipFunctor C c₁ c₂).map φ) c := by
  rw [Iso.comp_inv_eq, Category.assoc, total_map_flip_totalFlipIso_hom, Iso.inv_hom_id_assoc]

/-- A morphism of bicomplexes induces a quasi-isomorphism of total complexes if and only if its
flip does. -/
lemma quasiIso_total_map_flip_iff [CategoryWithHomology C] :
    QuasiIso (total.map ((flipFunctor C c₁ c₂).map φ) c) ↔ QuasiIso (total.map φ c) := by
  rw [← quasiIso_iff_comp_right _ (L.totalFlipIso c).hom, total_map_flip_totalFlipIso_hom,
    quasiIso_iff_comp_left]

/-- The row `i₂` of a morphism `φ` of bicomplexes, the component
`((flipFunctor C c₁ c₂).map φ).f i₂` of its flip, is by definition the image of `φ` under the
evaluation at `i₂` of the columns; so one is a quasi-isomorphism exactly when the other is. -/
lemma quasiIso_flipFunctor_map_f_iff [CategoryWithHomology C] (i₂ : I₂) :
    QuasiIso (((flipFunctor C c₁ c₂).map φ).f i₂) ↔
      QuasiIso (((HomologicalComplex.eval C c₂ i₂).mapHomologicalComplex c₁).map φ) :=
  Iff.rfl

/-- The row `i₁` of the flip of a morphism `φ` of bicomplexes is by definition the column
`φ.f i₁`; so one is a quasi-isomorphism exactly when the other is. -/
lemma quasiIso_flipFunctor_map_flipFunctor_map_f_iff [CategoryWithHomology C] (i₁ : I₁) :
    QuasiIso (((flipFunctor C c₂ c₁).map ((flipFunctor C c₁ c₂).map φ)).f i₁) ↔
      QuasiIso (φ.f i₁) :=
  Iff.rfl

end Flip

end HomologicalComplex₂

/-! ### Rows and quasi-isomorphisms

Let `φ : K ⟶ L` be a map of first-quadrant bicomplexes in an abelian category which is a
quasi-isomorphism on every row. Row `0` is a subcomplex of the total complex, and the quotient is
the total complex of the rows `≥ 1`, reindexed and placed one degree higher. The short exact
sequence `row 0 ⟶ Tot K ⟶ Tot K⁺[1]` is split in each degree and natural in `φ`, and the
reindexed bicomplex `K⁺` again satisfies the hypothesis. Comparing the homology sequences shows,
by induction on `Q`, that `Tot φ` is an isomorphism in homology below `Q` and an epimorphism in
degree `Q`: the epimorphism in degree `Q + 1` on the quotient term is what the five lemma needs
in degree `Q`. -/

namespace HomologicalComplex₂

open HomologicalComplex
open ComplexShape (embeddingDownAdd embeddingDownAdd_f)

section AugmentationRows

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
  (K : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ))
  {E : ChainComplex C ℕ} (ε : K.X 0 ⟶ E)

/-- In each degree `q`, an augmentation `ε : K.X 0 ⟶ E` of the column `0` restricts to an
augmentation `ε.f q : (K.X 0).X q ⟶ E.X q` of the row `q`. -/
lemma row_d_comp_f_eq_zero (hε : K.d 1 0 ≫ ε = 0) (q : ℕ) :
    (((eval C _ q).mapHomologicalComplex _).obj K).d 1 0 ≫ ε.f q = 0 := by
  rw [Functor.mapHomologicalComplex_obj_d, eval_map, ← comp_f, hε, zero_f]

/-- The row `q` of the map from `K` to the bicomplex with the single column `E` given by an
augmentation `ε` is, up to the identification of the row `q` of that single column with
`E.X q` in degree `0`, the augmentation `ε.f q` of the row `q`. -/
lemma map_eval_toSingle₀Equiv_symm [HasZeroObject C] (hε : K.d 1 0 ≫ ε = 0) (q : ℕ) :
    ((eval C _ q).mapHomologicalComplex _).map ((ChainComplex.toSingle₀Equiv K E).symm ⟨ε, hε⟩) ≫
        (singleMapHomologicalComplex (eval C _ q) _ 0).hom.app E =
      (ChainComplex.toSingle₀Equiv (((eval C _ q).mapHomologicalComplex _).obj K) (E.X q)).symm
        ⟨ε.f q, row_d_comp_f_eq_zero K ε hε q⟩ := by
  refine to_single_hom_ext ?_
  rw [comp_f, Functor.mapHomologicalComplex_map_f, singleMapHomologicalComplex_hom_app_self,
    ChainComplex.toSingle₀Equiv_symm_apply_f_zero, eval_map,
    ChainComplex.toSingle₀Equiv_symm_apply_f_zero]
  simp

end AugmentationRows

section Preadditive

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteCoproducts C]

variable (K : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ))

omit [HasFiniteCoproducts C] in
/-- The rows `≥ 1` of `K`, reindexed so that row `q + 1` of `K` is row `q`. The summands are
`(K.X p).X (q + 1)` up to reducible unfolding, which lets rewriting identify them with those of
`K`. -/
abbrev rowsSucc : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ) where
  X p :=
    { X q := (K.X p).X (q + 1)
      d q q' := (K.X p).d (q + 1) (q' + 1)
      shape q q' h := (K.X p).shape _ _ (by simp at h ⊢; omega) }
  d p p' := { f q := (K.d p p').f (q + 1) }
  shape p p' h := by ext q; exact HomologicalComplex.congr_hom (K.shape _ _ h) (q + 1)
  d_comp_d' p p' p'' _ _ := by
    ext q; exact HomologicalComplex.congr_hom (K.d_comp_d p p' p'') (q + 1)

/-- The inclusion of row `0` into the total complex. -/
noncomputable def rowZeroι :
    ((eval C (ComplexShape.down ℕ) 0).mapHomologicalComplex (ComplexShape.down ℕ)).obj K ⟶
      K.total (ComplexShape.down ℕ) where
  f n := K.ιTotal (ComplexShape.down ℕ) n 0 n (by simp)
  comm' := by
    rintro _ n rfl
    rw [total_d, Preadditive.comp_add, ι_D₁, ι_D₂, d₂_eq_zero _ _ _ _ _ (by simp), add_zero,
      d₁_eq K _ (ComplexShape.down_mk _ _ rfl) 0 n (by simp)]
    simp

/-- The inclusion of row `0` sends the summand `(K.X n).X 0` into the total complex in degree
`n`. -/
@[simp]
lemma rowZeroι_f (n : ℕ) :
    (rowZeroι K).f n = K.ιTotal (ComplexShape.down ℕ) n 0 n (by simp) :=
  (rfl)

/-- The inclusion `HomologicalComplex₂.columnZeroι` of the column `0` into the total complex is the
inclusion of the row `0` of `K.flip`, under the identification `HomologicalComplex₂.flipXIso` of
that row with the column and the comparison `HomologicalComplex₂.totalFlipIso` of the total
complexes of `K.flip` and `K`. -/
@[reassoc]
lemma flipXIso_inv_rowZeroι_totalFlipIso_hom :
    (K.flip.flipXIso 0).inv ≫ K.flip.rowZeroι ≫ (K.totalFlipIso (ComplexShape.down ℕ)).hom =
      K.columnZeroι := by
  ext n
  simp [ιTotal_totalFlipIso_f_hom]

/-- The projection of the total complex in degree `n + 1` onto the total complex of `rowsSucc K`
in degree `n`, killing row `0`. -/
private noncomputable def dropRowZeroX (n : ℕ) :
    (K.total (ComplexShape.down ℕ)).X (n + 1) ⟶ ((rowsSucc K).total (ComplexShape.down ℕ)).X n :=
  K.totalDesc fun p q h ↦ match q, h with
    | 0, _ => 0
    | q + 1, h => (rowsSucc K).ιTotal (ComplexShape.down ℕ) p q n (by simp at h ⊢; omega)

@[reassoc (attr := simp)]
private lemma ιTotal_dropRowZeroX_zero (p n : ℕ) (h) :
    K.ιTotal (ComplexShape.down ℕ) p 0 (n + 1) h ≫ dropRowZeroX K n = 0 := by
  simp [dropRowZeroX]

@[reassoc (attr := simp)]
private lemma ιTotal_dropRowZeroX_succ (p q n : ℕ) (h) :
    K.ιTotal (ComplexShape.down ℕ) p (q + 1) (n + 1) h ≫ dropRowZeroX K n =
      (rowsSucc K).ιTotal (ComplexShape.down ℕ) p q n (by simp at h ⊢; omega) := by
  simp only [dropRowZeroX, ι_totalDesc]

private lemma ιTotalOrZero_dropRowZeroX_succ (p q n : ℕ) :
    K.ιTotalOrZero (ComplexShape.down ℕ) p (q + 1) (n + 1) ≫ dropRowZeroX K n =
      (rowsSucc K).ιTotalOrZero (ComplexShape.down ℕ) p q n := by
  by_cases h : p + q = n
  · rw [K.ιTotalOrZero_eq _ _ _ _ (by simp; omega), ιTotal_dropRowZeroX_succ,
      ιTotalOrZero_eq _ _ _ _ _ (by simpa using h)]
  · rw [K.ιTotalOrZero_eq_zero _ _ _ _ (by simp; omega), zero_comp,
      ιTotalOrZero_eq_zero _ _ _ _ _ (by simpa using h)]

private lemma ιTotalOrZero_dropRowZeroX_zero (p n : ℕ) :
    K.ιTotalOrZero (ComplexShape.down ℕ) p 0 (n + 1) ≫ dropRowZeroX K n = 0 := by
  by_cases h : p = n + 1
  · rw [K.ιTotalOrZero_eq _ _ _ _ (by simpa using h), ιTotal_dropRowZeroX_zero]
  · rw [K.ιTotalOrZero_eq_zero _ _ _ _ (by simpa using h), zero_comp]

private lemma d₁_dropRowZeroX_succ (p q n : ℕ) :
    K.d₁ (ComplexShape.down ℕ) p (q + 1) (n + 1) ≫ dropRowZeroX K n =
      (rowsSucc K).d₁ (ComplexShape.down ℕ) p q n := by
  rcases p with _ | p
  · rw [d₁_eq_zero _ _ _ _ _ (by simp), d₁_eq_zero _ _ _ _ _ (by simp), zero_comp]
  · rw [d₁_eq' K _ (ComplexShape.down_mk _ _ rfl), d₁_eq' _ _ (ComplexShape.down_mk _ _ rfl),
      Linear.units_smul_comp, Category.assoc, ιTotalOrZero_dropRowZeroX_succ]
    -- Both signs `ε₁` are `1`, and the horizontal differentials of `rowsSucc K` are those of `K`
    -- by definition.
    rfl

private lemma d₁_dropRowZeroX_zero (p n : ℕ) :
    K.d₁ (ComplexShape.down ℕ) p 0 (n + 1) ≫ dropRowZeroX K n = 0 := by
  rcases p with _ | p
  · rw [d₁_eq_zero _ _ _ _ _ (by simp), zero_comp]
  · rw [d₁_eq' K _ (ComplexShape.down_mk _ _ rfl), Linear.units_smul_comp, Category.assoc,
      ιTotalOrZero_dropRowZeroX_zero, comp_zero, smul_zero]

private lemma d₂_dropRowZeroX_succ (p q n : ℕ) :
    K.d₂ (ComplexShape.down ℕ) p (q + 1) (n + 1) ≫ dropRowZeroX K n =
      (rowsSucc K).d₂ (ComplexShape.down ℕ) p q n := by
  rcases q with _ | q
  · rw [d₂_eq_zero (rowsSucc K) _ _ _ _ (by simp), d₂_eq' K _ _ (ComplexShape.down_mk _ _ rfl),
      Linear.units_smul_comp, Category.assoc, ιTotalOrZero_dropRowZeroX_zero, comp_zero,
      smul_zero]
  · rw [d₂_eq' K _ _ (ComplexShape.down_mk _ _ rfl), d₂_eq' _ _ _ (ComplexShape.down_mk _ _ rfl),
      Linear.units_smul_comp, Category.assoc, ιTotalOrZero_dropRowZeroX_succ]
    simp

/-- The projection killing row `0`, as a chain map out of the total complex restricted to the
degrees `≥ 1`. -/
private noncomputable def dropRowZeroAux :
    (K.total (ComplexShape.down ℕ)).restriction (embeddingDownAdd 1) ⟶
      (rowsSucc K).total (ComplexShape.down ℕ) where
  f n := ((K.total (ComplexShape.down ℕ)).restrictionXIso (embeddingDownAdd 1)
    (embeddingDownAdd_f 1 n)).hom ≫ dropRowZeroX K n
  comm' := by
    rintro _ n rfl
    -- The differential of the restriction is that of the total complex in the shifted degrees.
    rw [restriction_d_eq _ _ (embeddingDownAdd_f 1 (n + 1)) (embeddingDownAdd_f 1 n)]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    congr 1
    refine total.hom_ext _ fun p q h ↦ ?_
    rcases q with _ | q
    · simp only [ιTotal_dropRowZeroX_zero_assoc, zero_comp, total_d, Preadditive.add_comp,
        Preadditive.comp_add, ι_D₁_assoc, ι_D₂_assoc, d₁_dropRowZeroX_zero,
        d₂_eq_zero _ _ _ _ _ (by simp : ¬ (ComplexShape.down ℕ).Rel 0 _), add_zero]
    · simp only [ιTotal_dropRowZeroX_succ_assoc, total_d, Preadditive.add_comp,
        Preadditive.comp_add, ι_D₁_assoc, ι_D₂_assoc, ι_D₁, ι_D₂, d₁_dropRowZeroX_succ,
        d₂_dropRowZeroX_succ]

/-- The retraction of the total complex onto row `0` in degree `n`. -/
private noncomputable def rowZeroπX (n : ℕ) : (K.total (ComplexShape.down ℕ)).X n ⟶ (K.X n).X 0 :=
  K.totalDesc fun p q h ↦ match q, h with
    | 0, h => (K.XXIsoOfEq _ _ _ (by simpa using h) rfl).hom
    | _ + 1, _ => 0

@[reassoc (attr := simp)]
private lemma ιTotal_rowZeroπX_zero (p n : ℕ) (h) :
    K.ιTotal (ComplexShape.down ℕ) p 0 n h ≫ rowZeroπX K n =
      (K.XXIsoOfEq _ _ _ (by simpa using h) rfl).hom := by
  simp [rowZeroπX]

@[reassoc (attr := simp)]
private lemma ιTotal_rowZeroπX_succ (p q n : ℕ) (h) :
    K.ιTotal (ComplexShape.down ℕ) p (q + 1) n h ≫ rowZeroπX K n = 0 := by
  simp [rowZeroπX]

/-- The section of `dropRowZeroX K n`. -/
private noncomputable def dropRowZeroSectionX (n : ℕ) :
    ((rowsSucc K).total (ComplexShape.down ℕ)).X n ⟶ (K.total (ComplexShape.down ℕ)).X (n + 1) :=
  (rowsSucc K).totalDesc fun p q h ↦ K.ιTotal (ComplexShape.down ℕ) p (q + 1) (n + 1)
    (by simp at h ⊢; omega)

@[reassoc (attr := simp)]
private lemma ιTotal_dropRowZeroSectionX (p q n : ℕ) (h) :
    (rowsSucc K).ιTotal (ComplexShape.down ℕ) p q n h ≫ dropRowZeroSectionX K n =
      K.ιTotal (ComplexShape.down ℕ) p (q + 1) (n + 1) (by simp at h ⊢; omega) := by
  simp [dropRowZeroSectionX]

@[reassoc (attr := simp)]
private lemma dropRowZeroSectionX_dropRowZeroX (n : ℕ) :
    dropRowZeroSectionX K n ≫ dropRowZeroX K n = 𝟙 _ := by
  ext p q h
  simp

section HasZeroObject

variable [HasZeroObject C]

/-- The projection of the total complex onto the total complex of the rows `≥ 1`, placed one
degree higher. -/
noncomputable def dropRowZero :
    K.total (ComplexShape.down ℕ) ⟶
      ((rowsSucc K).total (ComplexShape.down ℕ)).extend (embeddingDownAdd 1) :=
  (embeddingDownAdd 1).liftExtend (dropRowZeroAux K)
    (ComplexShape.Embedding.hasLift_of_isTruncLE _ _)

private lemma dropRowZero_f_succ (n : ℕ) :
    (dropRowZero K).f (n + 1) =
      dropRowZeroX K n ≫ (((rowsSucc K).total (ComplexShape.down ℕ)).extendXIso
        (embeddingDownAdd 1) (embeddingDownAdd_f 1 n)).inv := by
  rw [dropRowZero, (embeddingDownAdd 1).liftExtend_f _ _ (embeddingDownAdd_f 1 n)]
  simp [dropRowZeroAux]

/-- The projection killing row `0` vanishes on the summands of row `0`. -/
@[reassoc (attr := simp)]
lemma ιTotal_dropRowZero_f_zero (p n : ℕ) (h) :
    K.ιTotal (ComplexShape.down ℕ) p 0 n h ≫ (dropRowZero K).f n = 0 := by
  rcases n with _ | n
  · exact (isZero_extend_embeddingDownAdd_X _ (by simp)).eq_of_tgt _ _
  · simp [dropRowZero_f_succ]

/-- The projection killing row `0` sends the summand `(K.X p).X (q + 1)` of the total complex in
degree `n + 1` to the same summand of the total complex of `rowsSucc K` in degree `n`. -/
@[reassoc (attr := simp)]
lemma ιTotal_dropRowZero_f_succ (p q n : ℕ) (h) :
    K.ιTotal (ComplexShape.down ℕ) p (q + 1) (n + 1) h ≫ (dropRowZero K).f (n + 1) =
      (rowsSucc K).ιTotal (ComplexShape.down ℕ) p q n (by simp at h ⊢; omega) ≫
        (((rowsSucc K).total (ComplexShape.down ℕ)).extendXIso (embeddingDownAdd 1)
          (embeddingDownAdd_f 1 n)).inv := by
  simp [dropRowZero_f_succ]

@[reassoc (attr := simp)]
lemma rowZeroι_dropRowZero : rowZeroι K ≫ dropRowZero K = 0 := by
  ext (_ | n)
  · exact (isZero_extend_embeddingDownAdd_X _ (by simp)).eq_of_tgt _ _
  · simp [dropRowZero_f_succ]

/-- The short complex `row 0 ⟶ Tot K ⟶ Tot (rowsSucc K)[1]`. It is an abbreviation so that its
objects are reducibly those of `K`. -/
noncomputable abbrev rowZeroShortComplex :
    ShortComplex (HomologicalComplex C (ComplexShape.down ℕ)) :=
  ShortComplex.mk (rowZeroι K) (dropRowZero K) (rowZeroι_dropRowZero K)

/-- The short complex `rowZeroShortComplex K` in degree `n`, as a short complex in `C`. -/
private noncomputable abbrev rowZeroShortComplexX (n : ℕ) : ShortComplex C :=
  ShortComplex.mk ((rowZeroι K).f n) ((dropRowZero K).f n)
    (by rw [← HomologicalComplex.comp_f, rowZeroι_dropRowZero, HomologicalComplex.zero_f])

/-- The splitting of `rowZeroShortComplex K` in degree `n`: the retraction onto row `0` and, in
positive degrees, the inclusion of the rows `≥ 1`. -/
private noncomputable def rowZeroShortComplexXSplitting (n : ℕ) :
    (rowZeroShortComplexX K n).Splitting :=
  match n with
  | 0 =>
    { r := rowZeroπX K 0
      s := 0
      f_r := by simp
      s_g := (isZero_extend_embeddingDownAdd_X _ (by simp)).eq_of_src _ _
      id := by
        refine total.hom_ext _ fun p q h ↦ ?_
        obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by simp at h; omega
        simp }
  | n + 1 =>
    { r := rowZeroπX K (n + 1)
      s := (((rowsSucc K).total (ComplexShape.down ℕ)).extendXIso (embeddingDownAdd 1)
        (embeddingDownAdd_f 1 n)).hom ≫
        dropRowZeroSectionX K n
      f_r := by simp
      s_g := by simp [dropRowZero_f_succ]
      id := by
        refine total.hom_ext _ fun p q h ↦ ?_
        rcases q with _ | q
        · obtain rfl : p = n + 1 := by simpa using h
          simp [dropRowZero_f_succ]
        · simp [dropRowZero_f_succ] }

/-- If row zero vanishes, the degreewise splitting identifies the total with the
shifted total of the remaining rows. -/
lemma isIso_dropRowZero (h : ∀ p, IsZero ((K.X p).X 0)) : IsIso (dropRowZero K) := by
  apply +allowSynthFailures HomologicalComplex.Hom.isIso_of_components
  intro n
  let s := rowZeroShortComplexXSplitting K n
  refine ⟨s.s, ?_, s.s_g⟩
  have hr : s.r = 0 := (h n).eq_of_tgt _ _
  simpa only [hr, zero_comp, zero_add] using s.id

end HasZeroObject

variable {K} {L : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ)} (φ : K ⟶ L)

omit [HasFiniteCoproducts C] in
/-- The map of the bicomplexes of rows `≥ 1` induced by `φ`. It is an abbreviation so that its
components are reducibly those of `φ`. -/
abbrev rowsSuccMap : rowsSucc K ⟶ rowsSucc L where
  f p := { f q := (φ.f p).f (q + 1) }

omit [HasFiniteCoproducts C] in
/-- The components of the map of the bicomplexes of rows `≥ 1` are those of `φ`, one row up. -/
@[simp]
lemma rowsSuccMap_f_f (p q : ℕ) : ((rowsSuccMap φ).f p).f q = (φ.f p).f (q + 1) := (rfl)

omit [HasFiniteCoproducts C] in
@[simp]
lemma rowsSuccMap_id : rowsSuccMap (𝟙 K) = 𝟙 _ := (rfl)

omit [HasFiniteCoproducts C] in
@[simp]
lemma rowsSuccMap_comp {M : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ)}
    (ψ : L ⟶ M) : rowsSuccMap (φ ≫ ψ) = rowsSuccMap φ ≫ rowsSuccMap ψ := (rfl)

omit [HasFiniteCoproducts C] in
variable (C) in
/-- The bicomplex of the rows `≥ 1` of a first-quadrant bicomplex, reindexed so that row `q + 1`
becomes row `q`, as a functor of the bicomplex. -/
-- The body is exposed so that its values and maps are reducibly `rowsSucc` and `rowsSuccMap`,
-- whose terms are those of the bicomplex one row up.
@[expose, simps! obj map]
def rowsSuccFunctor :
    HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ) ⥤
      HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ) where
  obj := rowsSucc
  map := rowsSuccMap

/-- The inclusion of the row `0` in the total complex is natural. -/
@[reassoc]
lemma rowZeroι_naturality :
    ((eval C (ComplexShape.down ℕ) 0).mapHomologicalComplex _).map φ ≫ rowZeroι L =
      rowZeroι K ≫ total.map φ (ComplexShape.down ℕ) := by
  ext n
  simp

@[reassoc]
private lemma dropRowZeroX_naturality (n : ℕ) :
    dropRowZeroX K n ≫ (total.map (rowsSuccMap φ) (ComplexShape.down ℕ)).f n =
      (total.map φ (ComplexShape.down ℕ)).f (n + 1) ≫ dropRowZeroX L n := by
  refine total.hom_ext _ fun p q h ↦ ?_
  rcases q with _ | q
  · simp
  · simp only [ιTotal_dropRowZeroX_succ_assoc, ιTotal_map, ιTotal_map_assoc,
      ιTotal_dropRowZeroX_succ]

variable [HasZeroObject C] in
/-- The map of short complexes induced by `φ`. -/
private noncomputable def rowZeroShortComplexMap :
    rowZeroShortComplex K ⟶ rowZeroShortComplex L where
  τ₁ := ((eval C (ComplexShape.down ℕ) 0).mapHomologicalComplex _).map φ
  τ₂ := total.map φ (ComplexShape.down ℕ)
  τ₃ := extendMap (total.map (rowsSuccMap φ) (ComplexShape.down ℕ)) (embeddingDownAdd 1)
  comm₁₂ := rowZeroι_naturality φ
  comm₂₃ := by
    refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
    rcases n with _ | n
    · exact (isZero_extend_embeddingDownAdd_X _ (by simp)).eq_of_tgt _ _
    · simp only [HomologicalComplex.comp_f, dropRowZero_f_succ,
        extendMap_f _ (embeddingDownAdd 1) (embeddingDownAdd_f 1 n), Category.assoc,
        Iso.inv_hom_id_assoc]
      rw [dropRowZeroX_naturality_assoc]

variable [HasZeroObject C] in
/-- The projection killing row `0` is natural. -/
@[reassoc]
lemma dropRowZero_naturality :
    total.map φ (ComplexShape.down ℕ) ≫ dropRowZero L =
      dropRowZero K ≫
        extendMap (total.map (rowsSuccMap φ) (ComplexShape.down ℕ)) (embeddingDownAdd 1) :=
  (rowZeroShortComplexMap φ).comm₂₃

end Preadditive

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The short complex `row 0 ⟶ Tot K ⟶ Tot (rowsSucc K)[1]` is short exact; it is split in each
degree. -/
lemma rowZeroShortComplex_shortExact
    (K : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ)) :
    (rowZeroShortComplex K).ShortExact :=
  shortExact_of_degreewise_shortExact _ fun n ↦ (rowZeroShortComplexXSplitting K n).shortExact

variable {K L : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ)} (φ : K ⟶ L)

open HomologySequence in
/-- If `φ` is a quasi-isomorphism on every row, then `Tot φ` is an isomorphism in homology below
`Q` and an epimorphism in degree `Q`. -/
private lemma total_map_aux (Q : ℕ) :
    ∀ {K L : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ)} (φ : K ⟶ L),
      (∀ q, QuasiIso (((eval C _ q).mapHomologicalComplex _).map φ)) →
        (∀ m < Q, IsIso (homologyMap (total.map φ (ComplexShape.down ℕ)) m)) ∧
          Epi (homologyMap (total.map φ (ComplexShape.down ℕ)) Q) := by
  induction Q with
  | zero =>
    intro K L φ hφ
    have : QuasiIso (rowZeroShortComplexMap φ).τ₁ := hφ 0
    refine ⟨fun m hm ↦ (Nat.not_lt_zero m hm).elim, ?_⟩
    exact epi_homologyMap_τ₂ (rowZeroShortComplexMap φ) (rowZeroShortComplex_shortExact K)
      (rowZeroShortComplex_shortExact L) 0 inferInstance
      ((extend_exactAt _ _ 0 fun _ ↦ by simp).isZero_homology.epi _) (fun k hk ↦ by simp at hk)
  | succ Q ih =>
    intro K L φ hφ
    have : QuasiIso (rowZeroShortComplexMap φ).τ₁ := hφ 0
    -- The rows of `rowsSucc K` are the rows `≥ 1` of `K`.
    obtain ⟨ih₁, ih₂⟩ := ih (rowsSuccMap φ) fun q ↦ hφ (q + 1)
    have hepi (m : ℕ) (hm : m ≤ Q) :
        Epi (homologyMap (total.map (rowsSuccMap φ) (ComplexShape.down ℕ)) m) := by
      rcases hm.lt_or_eq with hm | rfl
      · have := ih₁ m hm
        infer_instance
      · exact ih₂
    refine ⟨fun m hm ↦ ?_, ?_⟩
    · refine isIso_homologyMap_τ₂ (rowZeroShortComplexMap φ) (rowZeroShortComplex_shortExact K)
        (rowZeroShortComplex_shortExact L) m ?_ inferInstance ?_ fun _ _ ↦ inferInstance
      · rintro i rfl
        exact (epi_homologyMap_extendMap_iff _ (embeddingDownAdd_f 1 m)).2 (hepi m (by omega))
      · rcases m with _ | m
        · exact isIso_homologyMap_extendMap_of_forall_ne _ fun _ ↦ by simp
        · have := ih₁ m (by omega)
          rw [← quasiIsoAt_iff_isIso_homologyMap] at this ⊢
          exact (quasiIsoAt_extendMap_iff _ (embeddingDownAdd 1)
            (embeddingDownAdd_f 1 m)).2 this
    · exact epi_homologyMap_τ₂ (rowZeroShortComplexMap φ) (rowZeroShortComplex_shortExact K)
        (rowZeroShortComplex_shortExact L) (Q + 1) inferInstance
        ((epi_homologyMap_extendMap_iff _ (embeddingDownAdd_f 1 Q)).2 ih₂)
        fun _ _ ↦ inferInstance

/-- **A map of first-quadrant bicomplexes which is a quasi-isomorphism on every row induces a
quasi-isomorphism of total complexes.** Here the row `q` of a bicomplex `K` is the complex
`⋯ ⟶ (K.X 1).X q ⟶ (K.X 0).X q` formed by the horizontal differentials. -/
theorem quasiIso_total_map_of_rows
    (hφ : ∀ q, QuasiIso (((eval C _ q).mapHomologicalComplex _).map φ)) :
    QuasiIso (total.map φ (ComplexShape.down ℕ)) := by
  rw [quasiIso_iff]
  intro m
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact (total_map_aux (m + 1) φ hφ).1 m (Nat.lt_succ_self m)

/-- **Rows exact along a diagonal give a total complex exact in that degree.** If the row `q` of a
first-quadrant bicomplex `K`, the complex `⋯ ⟶ (K.X 1).X q ⟶ (K.X 0).X q`, is exact in degree `p`
whenever `p + q = n`, then the total complex of `K` is exact in degree `n`. In the spectral
sequence of the row filtration, the first page then vanishes on the diagonal of total degree `n`,
and so does the abutment. -/
theorem exactAt_total_of_rows
    (K : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ)) (n : ℕ)
    (hK : ∀ p q, p + q = n → (((eval C _ q).mapHomologicalComplex _).obj K).ExactAt p) :
    (K.total (ComplexShape.down ℕ)).ExactAt n := by
  induction n generalizing K with
  | zero =>
    -- In degree `0` the total complex is row `0`, the rows `≥ 1` starting in degree `1`.
    refine exactAt_iff_isZero_homology _ _ |>.2 <|
      ((rowZeroShortComplex_shortExact K).homology_exact₂ 0).isZero_X₂
        ((hK 0 0 rfl).isZero_homology.eq_of_src _ _) ?_
    exact (extend_exactAt _ _ 0 fun _ ↦ by simp).isZero_homology.eq_of_tgt _ _
  | succ m ih =>
    -- The rows of `rowsSucc K` are the rows `≥ 1` of `K`, placed one degree lower.
    have h := ih (rowsSucc K) fun p q h ↦ hK p (q + 1) (by omega)
    refine exactAt_iff_isZero_homology _ _ |>.2 <|
      ((rowZeroShortComplex_shortExact K).homology_exact₂ (m + 1)).isZero_X₂
        ((hK (m + 1) 0 rfl).isZero_homology.eq_of_src _ _) ?_
    exact ((extend_exactAt_iff _ _ (embeddingDownAdd_f 1 m)).2 h).isZero_homology.eq_of_tgt _ _

variable {E : ChainComplex C ℕ}

/-- **Exact augmented rows give a quasi-isomorphism from the total complex.** Let `φ` be a map
from a first-quadrant bicomplex `K` to the bicomplex with the single column `E`, that is an
augmentation `K.X 0 ⟶ E` vanishing on the image of `K.d 1 0`. If on every row `q` the map
`⋯ ⟶ (K.X 1).X q ⟶ (K.X 0).X q` to `E.X q` is a quasi-isomorphism, equivalently the augmented
row `⋯ ⟶ (K.X 0).X q ⟶ E.X q ⟶ 0` is exact, then the induced augmentation of the total complex
is a quasi-isomorphism. -/
theorem quasiIso_totalAugmentation_of_rows
    (φ : K ⟶ (HomologicalComplex.single _ (ComplexShape.down ℕ) 0).obj E)
    (hφ : ∀ q, QuasiIso (((eval C _ q).mapHomologicalComplex _).map φ)) :
    QuasiIso (K.totalAugmentation (φ.f 0 ≫ (HomologicalComplex.singleObjXSelf _ 0 E).hom)
      (d_comp_f_zero_singleObjXSelf_hom K φ)) := by
  have := quasiIso_total_map_of_rows φ hφ
  have := isIso_totalAugmentation_single E
  rw [← total_map_totalAugmentation K φ _ (single_d_comp_singleObjXSelf_hom E)]
  infer_instance

/-- **Exact augmented rows followed by a quasi-isomorphism.** If the augmented rows of a map `φ`
from `K` to the bicomplex with the single column `E` are exact, and an augmentation `ε` of `K`
factors as the column `0` of `φ` followed by a quasi-isomorphism `g : E ⟶ E'`, then the induced
augmentation of the total complex is a quasi-isomorphism. -/
theorem quasiIso_totalAugmentation_of_rows_of_quasiIso
    (φ : K ⟶ (HomologicalComplex.single _ (ComplexShape.down ℕ) 0).obj E)
    (hφ : ∀ q, QuasiIso (((eval C _ q).mapHomologicalComplex _).map φ)) {E' : ChainComplex C ℕ}
    (g : E ⟶ E') [QuasiIso g] {ε : K.X 0 ⟶ E'} (hε : K.d 1 0 ≫ ε = 0)
    (h : (φ.f 0 ≫ (HomologicalComplex.singleObjXSelf _ 0 E).hom) ≫ g = ε) :
    QuasiIso (K.totalAugmentation ε hε) := by
  subst h
  have := quasiIso_totalAugmentation_of_rows φ hφ
  rw [← totalAugmentation_comp _ _ (d_comp_f_zero_singleObjXSelf_hom K φ)]
  infer_instance

variable (K) (ε : K.X 0 ⟶ E)

/-- **Exact augmented rows, stated through the augmentation.** If for every `q` the augmented row
`⋯ ⟶ (K.X 1).X q ⟶ (K.X 0).X q ⟶ E.X q ⟶ 0` is exact, that is the map of the row `q` to `E.X q`
in degree `0` induced by `ε.f q` is a quasi-isomorphism, then the augmentation of the total complex
induced by `ε` is a quasi-isomorphism. -/
theorem quasiIso_totalAugmentation_of_quasiIso_rows (hε : K.d 1 0 ≫ ε = 0)
    (h : ∀ q, QuasiIso ((ChainComplex.toSingle₀Equiv
      (((eval C _ q).mapHomologicalComplex _).obj K) (E.X q)).symm
      ⟨ε.f q, row_d_comp_f_eq_zero K ε hε q⟩)) :
    QuasiIso (K.totalAugmentation ε hε) := by
  let φ := (ChainComplex.toSingle₀Equiv K E).symm ⟨ε, hε⟩
  refine quasiIso_totalAugmentation_of_rows_of_quasiIso φ (fun q ↦ ?_) (𝟙 E) hε ?_
  · rw [← quasiIso_iff_comp_right _ ((singleMapHomologicalComplex (eval C _ q) _ 0).hom.app E),
      map_eval_toSingle₀Equiv_symm]
    exact h q
  · simp [φ, ChainComplex.toSingle₀Equiv_symm_apply_f_zero]

end HomologicalComplex₂
