/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.Retract
public import Mathlib.CategoryTheory.Preadditive.Mat
public import Mathlib.CategoryTheory.Preadditive.Opposite
public import TauCeti.CategoryTheory.Preadditive.AdditiveFunctor.Restriction
import TauCeti.Algebra.BigOperators.Pi
import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Basic

/-!
# Monomial isomorphisms and additive functors on the matrix category

An object of `Mat_ C` is a finite family `M.X : M.ι → C` of objects of a preadditive category
`C`, and a morphism is a matrix of morphisms of `C`. Given an equivalence `e : M.ι ≃ N.ι` of index
types and isomorphisms `φ i : M.X i ≅ N.X (e i)`, the matrix whose only nonzero entries are the
`φ i`, placed at the positions `(i, e i)`, is an isomorphism `M ≅ N`: a *monomial* matrix, the
categorical form of a permutation matrix with invertible entries. These isomorphisms relabel the
summands of an object, and they compose and invert like their index equivalences.

The structure isomorphisms of the monoidal structure on `Mat_ C`
(`CategoryTheory.Mat_.instMonoidalCategory`) are monomial: the associator lies over
`Equiv.prodAssoc` and the unitors over `Equiv.punitProd` and `Equiv.prodPUnit`.

Composing a matrix with a monomial isomorphism on the side where the equivalence is applied only
permutes and rescales its entries: `Mat_.isoOfEquiv_hom_comp_apply` and
`Mat_.comp_isoOfEquiv_inv_apply` compute these composites without any `eqToHom`.

An additive functor into a category with finite biproducts extends to matrices by taking
biproducts of the images of the entries of each finite family. The source and target may have
independent object and morphism universes. Restriction along the one-term embedding is an
equivalence on additive functors to such a category. Categorical transposition gives the
corresponding equivalence for contravariant additive functors.

## Main declarations

* The instance `HasBinaryBiproducts (Mat_ C)`, from finite biproducts.
* `CategoryTheory.Mat_.singleObjHomEquiv`: a morphism of `Mat_ (SingleObj R)` corresponds to a
  matrix over `R` in the column-vector convention, with composition corresponding to matrix
  multiplication in function-composition order (`CategoryTheory.Mat_.singleObjHomEquiv_comp`).
* `CategoryTheory.Mat_.single i j f`: the matrix unit whose only nonzero entry is
  `f : M.X i ⟶ N.X j`, in position `(i, j)`; a matrix is a matrix unit exactly when its entries
  outside row `i` and column `j` vanish (`CategoryTheory.Mat_.eq_single_iff`). Matrix units
  compose like their entries
  (`CategoryTheory.Mat_.single_comp_single`), every matrix is the sum of the matrix units of its
  entries (`CategoryTheory.Mat_.sum_single`), and cutting `f : M ⟶ N` down by the diagonal matrix
  units with identity entries at `i` and `j` leaves `single i j (f i j)`
  (`CategoryTheory.Mat_.single_id_comp_comp_single_id`), so the `(i, j)` corner of `M ⟶ N` is the
  Hom space `M.X i ⟶ N.X j`.
* `CategoryTheory.Mat_.isoOfEquiv e φ`: the monomial isomorphism `M ≅ N` determined by
  `e : M.ι ≃ N.ι` and `φ i : M.X i ≅ N.X (e i)`.
* `CategoryTheory.Mat_.isoOfEquiv_refl`, `CategoryTheory.Mat_.isoOfEquiv_trans`,
  `CategoryTheory.Mat_.isoOfEquiv_symm`: monomial isomorphisms over the identity, a composite and
  an inverse equivalence.
* `CategoryTheory.Functor.mapMatrix`: the entrywise action of an additive functor on matrices, for
  categories with independent morphism universes.
* `CategoryTheory.Functor.liftToBiproducts`: the extension of an additive functor to matrices.
* `CategoryTheory.Functor.embeddingLiftToBiproductsIso`: the restriction of the extension to
  one-term families recovers the original functor.
* `CategoryTheory.Functor.FullyFaithful.liftToBiproducts`: the extension of a fully faithful
  additive functor is fully faithful.
* `CategoryTheory.Functor.FullyFaithful.isIso_biproductMatrix_iff`: a matrix is invertible exactly
  when the morphism between biproducts with the images of its entries as components is.
* `CategoryTheory.Functor.liftToBiproductsUnique`: comparison with any additive extension
  equipped with a restriction isomorphism.
* `CategoryTheory.Functor.retractClosure_essImage_liftToBiproducts_eq_top`: if every object of
  `C` is a retract of a finite sum of objects `F.obj (Y i)`, then every object of `Mat_ C` is a
  retract of an object in the essential image of the extension of `F ⋙ Mat_.embedding C`.
* `CategoryTheory.Mat_.objIsoBiproductEmbedding`: the biproduct decomposition of the image
  of a matrix object under an additive functor.
* `CategoryTheory.Mat_.opFunctor`: transposition gives an equivalence from the opposite
  matrix category to the matrix category of the opposite.

The file also records the entries of the zero matrix (`Mat_.zero_apply`), of differences
(`Mat_.sub_apply`) and finite sums (`Mat_.sum_apply`) of matrices, and of the one-by-one matrices
`(Mat_.embedding C).map f` (`Mat_.embedding_map_apply`), with the indices typed as those of the
one-term families `(Mat_.embedding C).obj X`, whose index types are singletons.

`CategoryTheory.Mat_.ext_hom_app` gives the components of the isomorphism `Mat_.ext α` of
additive functors out of `Mat_ C`.

## References

* B. Mitchell, *Rings with several objects*, Adv. Math. 8 (1972), §1, pp. 10–12
  (the matrix category and restriction along the one-term embedding).
-/

public section

open CategoryTheory

noncomputable section

namespace CategoryTheory.Mat_

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C]

@[simp]
theorem zero_apply {M N : Mat_ C} (i : M.ι) (j : N.ι) : (0 : M ⟶ N) i j = 0 := rfl

/-- The entries of a difference of matrices are the differences of the entries. -/
@[simp]
theorem sub_apply {M N : Mat_ C} (f g : M ⟶ N) (i : M.ι) (j : N.ι) :
    (f - g) i j = f i j - g i j := rfl

/-- A one-term family is indexed by a singleton. -/
instance (X : C) : Unique ((embedding C).obj X).ι := inferInstanceAs (Unique PUnit)

/-- `Mat_ C` has binary biproducts, as it has finite biproducts. -/
instance hasBinaryBiproducts : Limits.HasBinaryBiproducts (Mat_ C) :=
  Limits.hasBinaryBiproducts_of_finite_biproducts _

/-- The entry of a one-by-one matrix, with the indices typed as those of the one-term families.
Mathlib's `Mat_.embedding_map` types the indices by the unfolded structure instead, so `simp` does
not apply it to indices of type `((embedding C).obj X).ι`. -/
@[simp]
theorem embedding_map_apply {X Y : C} (f : X ⟶ Y) (i : ((embedding C).obj X).ι)
    (j : ((embedding C).obj Y).ι) : (embedding C).map f i j = f :=
  rfl

/-- The entries of a finite sum of matrices are the sums of the entries. -/
@[simp]
theorem sum_apply {M N : Mat_ C} {κ : Type*} (s : Finset κ) (f : κ → (M ⟶ N)) (i : M.ι)
    (j : N.ι) : (∑ k ∈ s, f k) i j = ∑ k ∈ s, f k i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih => simp [Finset.sum_insert hk, ih]

section Single

variable {M N P : Mat_ C} [DecidableEq M.ι] [DecidableEq N.ι] [DecidableEq P.ι]

/-- The matrix unit `Mat_.single i j f : M ⟶ N` whose only nonzero entry is `f : M.X i ⟶ N.X j`,
in position `(i, j)`. -/
def single (i : M.ι) (j : N.ι) (f : M.X i ⟶ N.X j) : M ⟶ N :=
  (Pi.single i (Pi.single j f) : ∀ i' j', M.X i' ⟶ N.X j')

/-- The nonzero entry of a matrix unit. -/
@[simp]
theorem single_apply_same (i : M.ι) (j : N.ι) (f : M.X i ⟶ N.X j) : single i j f i j = f := by
  simp [single]

/-- The entries of a matrix unit outside its row vanish. -/
theorem single_apply_of_row_ne {i i' : M.ι} (h : i' ≠ i) (j : N.ι) (f : M.X i ⟶ N.X j)
    (j' : N.ι) : single i j f i' j' = 0 := by
  simp [single, Pi.single_eq_of_ne h]

/-- The entries of a matrix unit outside its column vanish. -/
theorem single_apply_of_col_ne {i : M.ι} (i' : M.ι) {j j' : N.ι} (h : j' ≠ j)
    (f : M.X i ⟶ N.X j) : single i j f i' j' = 0 := by
  by_cases hi : i' = i
  · subst hi
    simp [single, Pi.single_eq_of_ne h]
  · exact single_apply_of_row_ne hi j f j'

/-- A matrix is the matrix unit `single i j f` exactly when its `(i, j)` entry is `f` and its
entries outside row `i` and outside column `j` vanish. -/
theorem eq_single_iff {g : M ⟶ N} {i : M.ι} {j : N.ι} {f : M.X i ⟶ N.X j} :
    g = single i j f ↔
      g i j = f ∧ (∀ i' ≠ i, ∀ j', g i' j' = 0) ∧ ∀ i', ∀ j' ≠ j, g i' j' = 0 := by
  refine ⟨?_, fun ⟨h, hrow, hcol⟩ => ?_⟩
  · rintro rfl
    exact ⟨single_apply_same i j f, fun i' hi j' => single_apply_of_row_ne hi j f j',
      fun i' j' hj => single_apply_of_col_ne i' hj f⟩
  ext i' j'
  by_cases hi : i' = i
  · subst hi
    by_cases hj : j' = j
    · subst hj
      rw [h, single_apply_same]
    · rw [hcol _ _ hj, single_apply_of_col_ne _ hj]
  · rw [hrow _ hi, single_apply_of_row_ne hi]

/-- The matrix unit with zero entry is zero. -/
@[simp]
theorem single_zero (i : M.ι) (j : N.ι) : single i j (0 : M.X i ⟶ N.X j) = 0 := by
  -- The additive structure on `M ⟶ N` is the pointwise one of `DMatrix`, so after the `Pi.single`
  -- lemmas the two sides agree by `rfl`.
  simp only [single, Pi.single_zero]; rfl

/-- Matrix units are additive in their entry. -/
@[simp]
theorem single_add (i : M.ι) (j : N.ι) (f g : M.X i ⟶ N.X j) :
    single i j (f + g) = single i j f + single i j g := by
  simp only [single, Pi.single_add]; rfl

/-- Matrix units commute with negation of their entry. -/
@[simp]
theorem single_neg (i : M.ι) (j : N.ι) (f : M.X i ⟶ N.X j) :
    single i j (-f) = -single i j f := by
  simp only [single, Pi.single_neg]; rfl

/-- Matrix units commute with subtraction of their entries. -/
@[simp]
theorem single_sub (i : M.ι) (j : N.ι) (f g : M.X i ⟶ N.X j) :
    single i j (f - g) = single i j f - single i j g := by
  simp only [single, Pi.single_sub]; rfl

/-- Matrix units compose like the entries they carry. -/
@[simp]
theorem single_comp_single (i : M.ι) (j : N.ι) (k : P.ι) (f : M.X i ⟶ N.X j)
    (g : N.X j ⟶ P.X k) : single i j f ≫ single j k g = single i k (f ≫ g) := by
  refine eq_single_iff.2 ⟨?_, fun i' hi k' => ?_, fun i' k' hk => ?_⟩
  · rw [comp_apply, Finset.sum_eq_single j (fun j' _ hj' => by
      rw [single_apply_of_col_ne _ hj', Limits.zero_comp]) (by simp)]
    simp
  · exact Finset.sum_eq_zero fun j' _ => by rw [single_apply_of_row_ne hi, Limits.zero_comp]
  · exact Finset.sum_eq_zero fun j' _ => by rw [single_apply_of_col_ne _ hk, Limits.comp_zero]

/-- Matrix units in mismatched positions compose to zero. -/
theorem single_comp_single_of_ne (i : M.ι) {j j' : N.ι} (h : j ≠ j') (k : P.ι)
    (f : M.X i ⟶ N.X j) (g : N.X j' ⟶ P.X k) : single i j f ≫ single j' k g = 0 := by
  ext i' k'
  refine Finset.sum_eq_zero fun j'' _ => ?_
  by_cases hj : j'' = j
  · subst hj
    rw [single_apply_of_row_ne h, Limits.comp_zero]
  · rw [single_apply_of_col_ne _ hj, Limits.zero_comp]

/-- A matrix is the sum of the matrix units carrying its entries. -/
theorem sum_single (f : M ⟶ N) : ∑ i, ∑ j, single i j (f i j) = f :=
  Finset.univ_sum_single_single (M := fun i j => M.X i ⟶ N.X j) f

/-- Cutting a matrix down by the diagonal matrix units with identity entries at `i` and `j`
leaves its `(i, j)` entry as a matrix unit: the `(i, j)` corner of `M ⟶ N` is the Hom space
`M.X i ⟶ N.X j`. -/
theorem single_id_comp_comp_single_id (f : M ⟶ N) (i : M.ι) (j : N.ι) :
    single i i (𝟙 (M.X i)) ≫ f ≫ single j j (𝟙 (N.X j)) = single i j (f i j) := by
  conv_lhs => rw [← sum_single f]
  simp only [Preadditive.comp_sum, Preadditive.sum_comp]
  rw [Finset.sum_eq_single i (fun k _ hk => Finset.sum_eq_zero fun l _ => by
    rw [← Category.assoc, single_comp_single_of_ne _ (Ne.symm hk), Limits.zero_comp]) (by simp)]
  rw [Finset.sum_eq_single j (fun l _ hl => by
    rw [single_comp_single_of_ne _ hl, Limits.comp_zero]) (by simp)]
  simp

end Single

open scoped Classical in
/-- The matrix of `Mat_.isoOfEquiv e φ`. -/
private def homOfEquiv {M N : Mat_ C} (e : M.ι ≃ N.ι) (φ : ∀ i, M.X i ≅ N.X (e i)) : M ⟶ N :=
  fun i j ↦ if h : e i = j then (φ i).hom ≫ eqToHom (congrArg N.X h) else 0

open scoped Classical in
/-- The matrix of the inverse of `Mat_.isoOfEquiv e φ`. -/
private def invOfEquiv {M N : Mat_ C} (e : M.ι ≃ N.ι) (φ : ∀ i, M.X i ≅ N.X (e i)) : N ⟶ M :=
  fun j i ↦ if h : e i = j then eqToHom (congrArg N.X h.symm) ≫ (φ i).inv else 0

/-- The **monomial isomorphism** `M ≅ N` determined by an equivalence `e : M.ι ≃ N.ι` of index types
and isomorphisms `φ i : M.X i ≅ N.X (e i)`: its matrix has the entry `φ i` at the position
`(i, e i)` and zeros elsewhere. -/
def isoOfEquiv {M N : Mat_ C} (e : M.ι ≃ N.ι) (φ : ∀ i, M.X i ≅ N.X (e i)) : M ≅ N where
  hom := homOfEquiv e φ
  inv := invOfEquiv e φ
  hom_inv_id := by
    ext i i'
    rw [Mat_.comp_apply,
      Finset.sum_eq_single (e i) (fun j _ hj ↦ by simp [homOfEquiv, Ne.symm hj]) (by simp)]
    by_cases h : i = i'
    · subst h
      simp [homOfEquiv, invOfEquiv]
    · simp [homOfEquiv, invOfEquiv, h, Ne.symm h]
  inv_hom_id := by
    ext j j'
    rw [Mat_.comp_apply, Finset.sum_eq_single (e.symm j) (fun i _ hi ↦ by
      simp [invOfEquiv, show e i ≠ j from fun h ↦ hi (by simp [← h])]) (by simp)]
    by_cases h : j = j'
    · subst h
      simp [homOfEquiv, invOfEquiv]
    · simp [homOfEquiv, invOfEquiv, h]

variable {M N P : Mat_ C}

open scoped Classical in
theorem isoOfEquiv_hom_apply (e : M.ι ≃ N.ι) (φ : ∀ i, M.X i ≅ N.X (e i)) (i : M.ι) (j : N.ι) :
    (isoOfEquiv e φ).hom i j = if h : e i = j then (φ i).hom ≫ eqToHom (congrArg N.X h) else 0 :=
  (rfl)

open scoped Classical in
theorem isoOfEquiv_inv_apply (e : M.ι ≃ N.ι) (φ : ∀ i, M.X i ≅ N.X (e i)) (j : N.ι) (i : M.ι) :
    (isoOfEquiv e φ).inv j i =
      if h : e i = j then eqToHom (congrArg N.X h.symm) ≫ (φ i).inv else 0 :=
  (rfl)

@[simp]
theorem isoOfEquiv_hom_apply_self (e : M.ι ≃ N.ι) (φ : ∀ i, M.X i ≅ N.X (e i)) (i : M.ι) :
    (isoOfEquiv e φ).hom i (e i) = (φ i).hom := by
  simp [isoOfEquiv_hom_apply]

@[simp]
theorem isoOfEquiv_inv_apply_self (e : M.ι ≃ N.ι) (φ : ∀ i, M.X i ≅ N.X (e i)) (i : M.ι) :
    (isoOfEquiv e φ).inv (e i) i = (φ i).inv := by
  simp [isoOfEquiv_inv_apply]

/-- Precomposing with a monomial isomorphism moves the rows along the equivalence and multiplies
them by the entries. -/
theorem isoOfEquiv_hom_comp_apply (e : M.ι ≃ N.ι) (φ : ∀ i, M.X i ≅ N.X (e i)) (g : N ⟶ P)
    (i : M.ι) (k : P.ι) : ((isoOfEquiv e φ).hom ≫ g) i k = (φ i).hom ≫ g (e i) k := by
  rw [comp_apply, Finset.sum_eq_single (e i)]
  · simp
  · intro j _ hj
    simp [isoOfEquiv_hom_apply, Ne.symm hj]
  · simp

/-- Precomposing with the inverse of a monomial isomorphism moves the rows back along the
equivalence and multiplies them by the inverse entries. -/
theorem isoOfEquiv_inv_comp_apply (e : M.ι ≃ N.ι) (φ : ∀ i, M.X i ≅ N.X (e i)) (g : M ⟶ P)
    (i : M.ι) (k : P.ι) : ((isoOfEquiv e φ).inv ≫ g) (e i) k = (φ i).inv ≫ g i k := by
  rw [Iso.eq_inv_comp, ← isoOfEquiv_hom_comp_apply, Iso.hom_inv_id_assoc]

/-- Postcomposing with the inverse of a monomial isomorphism moves the columns along the
equivalence and multiplies them by the inverse entries. -/
theorem comp_isoOfEquiv_inv_apply (e : M.ι ≃ N.ι) (φ : ∀ i, M.X i ≅ N.X (e i)) (f : P ⟶ N)
    (k : P.ι) (i : M.ι) : (f ≫ (isoOfEquiv e φ).inv) k i = f k (e i) ≫ (φ i).inv := by
  rw [comp_apply, Finset.sum_eq_single (e i)]
  · simp
  · intro j _ hj
    simp [isoOfEquiv_inv_apply, Ne.symm hj]
  · simp

/-- The monomial isomorphism over the identity equivalence with identity entries is the identity
isomorphism. -/
@[simp]
theorem isoOfEquiv_refl (M : Mat_ C) : isoOfEquiv (Equiv.refl M.ι) (fun _ ↦ Iso.refl _) =
    Iso.refl M := by
  ext i j
  rw [isoOfEquiv_hom_apply (Equiv.refl _) (fun _ ↦ Iso.refl _)]
  by_cases h : i = j
  · subst h
    simp
  · simp [h]

/-- Monomial isomorphisms compose along the composite equivalence, with composite entries. -/
theorem isoOfEquiv_trans (e : M.ι ≃ N.ι) (φ : ∀ i, M.X i ≅ N.X (e i)) (e' : N.ι ≃ P.ι)
    (ψ : ∀ j, N.X j ≅ P.X (e' j)) :
    isoOfEquiv e φ ≪≫ isoOfEquiv e' ψ = isoOfEquiv (e.trans e') fun i ↦ φ i ≪≫ ψ (e i) := by
  ext i k
  rw [Iso.trans_hom, isoOfEquiv_hom_comp_apply, isoOfEquiv_hom_apply, isoOfEquiv_hom_apply]
  by_cases h : e' (e i) = k
  · subst h
    simp
  · simp [h]

/-- The inverse of a monomial isomorphism is monomial over the inverse equivalence. -/
theorem isoOfEquiv_symm (e : M.ι ≃ N.ι) (φ : ∀ i, M.X i ≅ N.X (e i)) :
    (isoOfEquiv e φ).symm =
      isoOfEquiv e.symm fun j ↦ eqToIso (congrArg N.X (e.apply_symm_apply j).symm) ≪≫
        (φ (e.symm j)).symm := by
  ext j i
  by_cases h : e i = j
  · subst h
    simp [isoOfEquiv_hom_apply, isoOfEquiv_inv_apply]
  · simp [isoOfEquiv_hom_apply, isoOfEquiv_inv_apply, h, e.symm_apply_eq, Ne.symm h]

section Ext

open Limits

variable {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]

/-- The components of `Mat_.ext α`: on `M`, decompose `G M` as the biproduct of the `G` of the
entries of `M`, apply `α` entrywise, and reassemble. -/
theorem ext_hom_app {G G' : Mat_ C ⥤ E} [G.Additive] [G'.Additive]
    (α : embedding C ⋙ G ≅ embedding C ⋙ G') (M : Mat_ C) :
    (ext α).hom.app M = (additiveObjIsoBiproduct G M).hom ≫
      biproduct.map (fun i ↦ α.hom.app (M.X i)) ≫ (additiveObjIsoBiproduct G' M).inv := by
  simp only [ext, liftUnique, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    NatIso.ofComponents_hom_app, NatIso.ofComponents_inv_app, Iso.trans_inv, Iso.symm_inv,
    Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, Iso.cancel_iso_hom_left]
  simp only [biproduct.mapIso_hom, biproduct.mapIso_inv, Iso.app_hom, Iso.app_inv, Iso.refl_inv,
    NatTrans.id_app]
  -- The remaining middle factor is the biproduct of identities.
  congr 1
  conv_rhs => rw [← Category.id_comp (additiveObjIsoBiproduct G' M).inv]
  congr 1
  ext j
  simp

end Ext

section Biproduct

open Limits

open scoped Classical in
/-- The projection to a summand of a matrix object is the column supported at that summand. -/
theorem isoBiproductEmbedding_hom_π (Y : Mat_ C) (j : Y.ι) :
    Y.isoBiproductEmbedding.hom ≫ biproduct.π _ j =
      (fun k _ ↦ if h : k = j then eqToHom (congrArg Y.X h) else 0) := by
  let π (s : Y.ι) : Y ⟶ (embedding C).obj (Y.X s) :=
    fun k _ ↦ if h : k = s then eqToHom (congrArg Y.X h) else 0
  exact biproduct.lift_π π j

open scoped Classical in
/-- The inclusion of a summand into a matrix object is the row supported at that summand. -/
theorem ι_isoBiproductEmbedding_inv (X : Mat_ C) (i : X.ι) :
    biproduct.ι _ i ≫ X.isoBiproductEmbedding.inv =
      (fun _ k ↦ if h : i = k then eqToHom (congrArg X.X h) else 0) := by
  let ι (s : X.ι) : (embedding C).obj (X.X s) ⟶ X :=
    fun _ k ↦ if h : s = k then eqToHom (congrArg X.X h) else 0
  exact biproduct.ι_desc ι i

/-- An entry of a matrix morphism is obtained by composing with its summand inclusion and
projection, viewing the result as a morphism between one-term families. -/
theorem ι_isoBiproductEmbedding_inv_comp_hom_π {X Y : Mat_ C} (f : X ⟶ Y)
    (i : X.ι) (j : Y.ι) :
    (biproduct.ι _ i ≫ X.isoBiproductEmbedding.inv) ≫ f ≫
      Y.isoBiproductEmbedding.hom ≫ biproduct.π _ j = (embedding C).map (f i j) := by
  classical
  rw [ι_isoBiproductEmbedding_inv, isoBiproductEmbedding_hom_π]
  apply Mat_.hom_ext
  intro a b
  -- The singleton embedding hides the dependent row and column types from `comp_apply`.
  -- Expose the two sums so the conditional terms simplify entrywise.
  change (∑ k, (if h : i = k then eqToHom (congrArg X.X h) else 0) ≫
    ∑ l, f k l ≫ (if h : l = j then eqToHom (congrArg Y.X h) else 0)) = f i j
  simp [dite_comp, comp_dite]

variable {E : Type*} [Category* E] [Preadditive E]

/-- An additive functor sends a matrix object to the biproduct of the images of its summands.
This version of `Mat_.additiveObjIsoBiproduct` allows independent source and target universes. -/
def objIsoBiproductEmbedding (X : Mat_ C) (L : Mat_ C ⥤ E) [L.Additive] :
    L.obj X ≅ ⨁ fun i ↦ L.obj ((embedding C).obj (X.X i)) :=
  L.mapIso X.isoBiproductEmbedding ≪≫ L.mapBiproduct _

/-- The biproduct comparison carries the projections to the images of the summand projections. -/
@[reassoc (attr := simp)]
theorem objIsoBiproductEmbedding_hom_π (X : Mat_ C) (L : Mat_ C ⥤ E) [L.Additive] (i : X.ι) :
    (X.objIsoBiproductEmbedding L).hom ≫ biproduct.π _ i =
      L.map (X.isoBiproductEmbedding.hom ≫ biproduct.π _ i) := by
  rw [objIsoBiproductEmbedding, Iso.trans_hom, Functor.mapIso_hom, Functor.mapBiproduct_hom,
    Category.assoc, biproduct.lift_π, L.map_comp]

/-- The inverse biproduct comparison sends the inclusions to the images of the summand
inclusions. -/
@[reassoc (attr := simp)]
theorem ι_objIsoBiproductEmbedding_inv (X : Mat_ C) (L : Mat_ C ⥤ E) [L.Additive] (i : X.ι) :
    biproduct.ι _ i ≫ (X.objIsoBiproductEmbedding L).inv =
      L.map (biproduct.ι _ i ≫ X.isoBiproductEmbedding.inv) := by
  rw [objIsoBiproductEmbedding, Iso.trans_inv, Functor.mapIso_inv, Functor.mapBiproduct_inv,
    ← Category.assoc, biproduct.ι_desc, L.map_comp]

/-- Under the biproduct comparisons an additive functor acts entrywise on matrix morphisms. -/
@[reassoc]
theorem objIsoBiproductEmbedding_naturality [HasFiniteBiproducts E]
    (L : Mat_ C ⥤ E) [L.Additive] {X Y : Mat_ C}
    (f : X ⟶ Y) :
    L.map f ≫ (Y.objIsoBiproductEmbedding L).hom =
      (X.objIsoBiproductEmbedding L).hom ≫
        biproduct.matrix (fun i j ↦ L.map ((embedding C).map (f i j))) := by
  apply (cancel_epi (X.objIsoBiproductEmbedding L).inv).1
  simp only [Iso.inv_hom_id_assoc]
  refine biproduct.hom_ext _ _ (fun j ↦ biproduct.hom_ext' _ _ fun i ↦ ?_)
  simp only [Category.assoc, ι_objIsoBiproductEmbedding_inv_assoc, objIsoBiproductEmbedding_hom_π,
    biproduct.ι_matrix_assoc, biproduct.lift_π, ← L.map_comp]
  exact congrArg L.map (by
    simpa only [Category.assoc] using ι_isoBiproductEmbedding_inv_comp_hom_π f i j)

/-- Natural transformations out of an additive functor on matrices are determined by their
components on the one-term families. -/
theorem natTrans_ext_on_embedding {L G : Mat_ C ⥤ E} [L.Additive] {α β : L ⟶ G}
    (h : ∀ X : C, α.app ((embedding C).obj X) = β.app ((embedding C).obj X)) : α = β := by
  ext X
  apply (cancel_epi (X.objIsoBiproductEmbedding L).inv).1
  apply biproduct.hom_ext'
  intro i
  simp only [ι_objIsoBiproductEmbedding_inv_assoc, α.naturality, β.naturality, h]

/-- The projection from a one-term matrix to its sole summand is the identity. -/
@[reassoc]
theorem isoBiproductEmbedding_hom_π_default (X : C) :
    ((embedding C).obj X).isoBiproductEmbedding.hom ≫ biproduct.π _ default =
      𝟙 ((embedding C).obj X) := by
  rw [isoBiproductEmbedding_hom_π]
  apply Mat_.hom_ext
  intro i j
  obtain rfl : i = default := Subsingleton.elim _ _
  obtain rfl : j = default := Subsingleton.elim _ _
  simp only [dite_eq_left rfl, eqToHom_refl]
  exact (id_apply_self ((embedding C).obj X) default).symm

/-- An additive functor sends the projection onto the sole summand to the identity. -/
@[reassoc]
theorem objIsoBiproductEmbedding_hom_π_default (X : C) (L : Mat_ C ⥤ E) [L.Additive] :
    (((embedding C).obj X).objIsoBiproductEmbedding L).hom ≫ biproduct.π _ default =
      𝟙 (L.obj ((embedding C).obj X)) := by
  rw [objIsoBiproductEmbedding_hom_π, isoBiproductEmbedding_hom_π_default]
  exact L.map_id _

end Biproduct

end CategoryTheory.Mat_

namespace CategoryTheory.Functor

section MapMatrix

variable {C D : Type*} [Category* C] [Preadditive C] [Category* D] [Preadditive D]

/-- The functor between matrix categories which applies an additive functor to each entry. This
version of `CategoryTheory.Functor.mapMat_` allows the source and target to have independent
morphism universes. -/
@[expose]
def mapMatrix (F : C ⥤ D) [F.Additive] : Mat_ C ⥤ Mat_ D where
  obj X := ⟨X.ι, fun i ↦ F.obj (X.X i)⟩
  map f i j := F.map (f i j)
  map_id X := by
    refine Mat_.hom_ext _ _ fun i j ↦ ?_
    by_cases h : i = j
    · subst h
      exact (congrArg F.map (Mat_.id_apply_self X i)).trans <|
        (F.map_id _).trans (Mat_.id_apply_self (⟨X.ι, fun i ↦ F.obj (X.X i)⟩ : Mat_ D) i).symm
    · exact (congrArg F.map (Mat_.id_apply_of_ne X i j h)).trans <| (F.map_zero _ _).trans
        (Mat_.id_apply_of_ne (⟨X.ι, fun i ↦ F.obj (X.X i)⟩ : Mat_ D) i j h).symm
  map_comp f g := by
    refine Mat_.hom_ext _ _ fun i k ↦ ?_
    rw [Mat_.comp_apply, F.map_sum]
    exact (Finset.sum_congr rfl fun j _ ↦ F.map_comp (f i j) (g j k)).trans
      (Mat_.comp_apply (M := ⟨_, fun i ↦ F.obj _⟩) (N := ⟨_, fun j ↦ F.obj _⟩)
        (K := ⟨_, fun k ↦ F.obj _⟩) (fun i j ↦ F.map (f i j)) (fun j k ↦ F.map (g j k)) i k).symm

@[simp]
theorem mapMatrix_obj_X (F : C ⥤ D) [F.Additive] (X : Mat_ C) (i : X.ι) :
    (F.mapMatrix.obj X).X i = F.obj (X.X i) := rfl

/-- The entries of the image of a matrix are the images of its entries. -/
@[simp]
theorem mapMatrix_map_apply (F : C ⥤ D) [F.Additive] {X Y : Mat_ C} (f : X ⟶ Y) (i : X.ι)
    (j : Y.ι) : F.mapMatrix.map f i j = F.map (f i j) := rfl

instance (F : C ⥤ D) [F.Additive] : F.mapMatrix.Additive where
  map_add {_ _ f g} := Mat_.hom_ext _ _ fun i j ↦ F.map_add (f := f i j) (g := g i j)

/-- The identity functor acts on matrices as the identity. -/
@[simp]
theorem mapMatrix_id_map {X Y : Mat_ C} (f : X ⟶ Y) : (𝟭 C).mapMatrix.map f = f := rfl

/-- A composite of additive functors acts on matrices by the composite of the actions. -/
@[simp]
theorem mapMatrix_comp_map {E : Type*} [Category* E] [Preadditive E] (F : C ⥤ D) [F.Additive]
    (G : D ⥤ E) [G.Additive] {X Y : Mat_ C} (f : X ⟶ Y) :
    (F ⋙ G).mapMatrix.map f = G.mapMatrix.map (F.mapMatrix.map f) := rfl

/-- The entrywise images of two matrices compose to the identity exactly when the functor kills
every entry of the difference between their composite and the identity. -/
theorem mapMatrix_map_comp_map_eq_id_iff (F : C ⥤ D) [F.Additive] {X Y : Mat_ C} (f : X ⟶ Y)
    (g : Y ⟶ X) : F.mapMatrix.map f ≫ F.mapMatrix.map g = 𝟙 (F.mapMatrix.obj X) ↔
      ∀ i i', F.map ((f ≫ g) i i' - (𝟙 X : X ⟶ X) i i') = 0 := by
  rw [← F.mapMatrix.map_comp, ← F.mapMatrix.map_id, Mat_.hom_ext_iff]
  refine forall₂_congr fun (i i' : X.ι) ↦ ?_
  -- The entries of both sides are images under `F`, by `mapMatrix_map_apply`.
  rw [F.map_sub, sub_eq_zero]
  exact Iff.rfl

end MapMatrix

open Limits

variable {C E : Type*} [Category* C] [Preadditive C]
  [Category* E] [Preadditive E] [HasFiniteBiproducts E]

/-- Extend an additive functor to matrices by taking biproducts. This version of `Mat_.lift`
allows the source and target to have independent object and morphism universes. -/
@[expose] def liftToBiproducts (F : C ⥤ E) [F.Additive] : Mat_ C ⥤ E where
  obj X := ⨁ fun i ↦ F.obj (X.X i)
  map f := biproduct.matrix fun i j ↦ F.map (f i j)
  map_id X := by
    ext i j : 2
    by_cases h : i = j
    · subst j
      simp
    · simp [Mat_.id_apply_of_ne _ _ _ (Ne.symm h), biproduct.ι_π_ne _ (Ne.symm h)]
  map_comp f g := by
    ext i j : 2
    simp [biproduct.lift_desc, ← Functor.map_comp]

/-- The image of a matrix object is canonically the biproduct of the images of its summands. -/
@[expose] def liftToBiproductsObjIso (F : C ⥤ E) [F.Additive] (X : Mat_ C) :
    F.liftToBiproducts.obj X ≅ ⨁ fun i ↦ F.obj (X.X i) :=
  Iso.refl _

/-- After identifying the source and target with their biproducts via `liftToBiproductsObjIso`,
the lifted morphism is the biproduct matrix obtained by applying `F.map` entrywise. -/
@[reassoc (attr := simp)]
theorem liftToBiproducts_map (F : C ⥤ E) [F.Additive] {X Y : Mat_ C} (f : X ⟶ Y) :
    (F.liftToBiproductsObjIso X).inv ≫ F.liftToBiproducts.map f ≫
      (F.liftToBiproductsObjIso Y).hom = biproduct.matrix (fun i j ↦ F.map (f i j)) := by
  simp [liftToBiproductsObjIso, liftToBiproducts]

instance (F : C ⥤ E) [F.Additive] : F.liftToBiproducts.Additive where
  map_add {X Y f g} := by
    apply (cancel_epi (F.liftToBiproductsObjIso X).inv).1
    apply (cancel_mono (F.liftToBiproductsObjIso Y).hom).1
    simp only [Category.assoc, Preadditive.add_comp, Preadditive.comp_add,
      liftToBiproducts_map, Mat_.add_apply, Functor.map_add]
    ext i j : 2
    simp [Preadditive.add_comp, Preadditive.comp_add]

/-- Restricting the biproduct extension along the embedding as one-term families recovers
the original additive functor. -/
def embeddingLiftToBiproductsIso (F : C ⥤ E) [F.Additive] :
    Mat_.embedding C ⋙ F.liftToBiproducts ≅ F := by
  let e (X : C) := F.liftToBiproductsObjIso ((Mat_.embedding C).obj X)
  refine NatIso.ofComponents (fun X ↦ e X ≪≫ biproductUniqueIso _) ?_
  intro X Y f
  rw [Functor.comp_map]
  apply (cancel_epi (e X).inv).1
  -- The singleton biproduct lands in the image of the default entry of `embedding.obj`.
  -- Give the composites explicitly so rewriting sees that entry as the target object.
  change (e X).inv ≫ (F.liftToBiproducts.map ((Mat_.embedding C).map f) ≫
      (e Y).hom ≫ (biproductUniqueIso _).hom) =
    (e X).inv ≫ ((e X).hom ≫ (biproductUniqueIso _).hom) ≫ F.map f
  simp only [e, Category.assoc, liftToBiproducts_map_assoc, Iso.inv_hom_id_assoc,
    biproductUniqueIso_hom_eq_π, biproduct.matrix_π]
  apply biproduct.hom_ext'
  intro i
  obtain rfl : i = default := Subsingleton.elim _ _
  simp only [biproduct.ι_desc, Mat_.embedding_map_apply]
  let A := fun j : ((Mat_.embedding C).obj X).ι ↦ F.obj (((Mat_.embedding C).obj X).X j)
  exact (biproduct.ι_π_self_assoc A default (F.map f)).symm

@[simp]
theorem embeddingLiftToBiproductsIso_hom_app (F : C ⥤ E) [F.Additive] (X : C) :
    (F.embeddingLiftToBiproductsIso).hom.app X =
      (F.liftToBiproductsObjIso ((Mat_.embedding C).obj X)).hom ≫ biproduct.π _ default := by
  simp only [embeddingLiftToBiproductsIso, NatIso.ofComponents_hom_app]
  let M := (Mat_.embedding C).obj X
  let A := fun i : M.ι ↦ F.obj (M.X i)
  -- Present the target as the default summand so the biproduct formula can rewrite.
  change (F.liftToBiproductsObjIso M ≪≫ biproductUniqueIso A).hom =
    (F.liftToBiproductsObjIso M).hom ≫ biproduct.π A default
  rw [Iso.trans_hom, biproductUniqueIso_hom_eq_π]

@[simp]
theorem embeddingLiftToBiproductsIso_inv_app (F : C ⥤ E) [F.Additive] (X : C) :
    (F.embeddingLiftToBiproductsIso).inv.app X =
      biproduct.ι _ default ≫ (F.liftToBiproductsObjIso ((Mat_.embedding C).obj X)).inv := by
  simp only [embeddingLiftToBiproductsIso, NatIso.ofComponents_inv_app]
  let M := (Mat_.embedding C).obj X
  let A := fun i : M.ι ↦ F.obj (M.X i)
  -- Present the source as the default summand so the biproduct formula can rewrite.
  change (F.liftToBiproductsObjIso M ≪≫ biproductUniqueIso A).inv =
    biproduct.ι A default ≫ (F.liftToBiproductsObjIso M).inv
  rw [Iso.trans_inv, biproductUniqueIso_inv_eq_ι]

/-- The extension of a fully faithful additive functor to matrices is fully faithful.
The preimage takes the preimage of each transported matrix component. -/
def FullyFaithful.liftToBiproducts {F : C ⥤ E} [F.Additive] (hF : F.FullyFaithful) :
    F.liftToBiproducts.FullyFaithful where
  preimage {X Y} f i j := hF.preimage (biproduct.components
    ((F.liftToBiproductsObjIso X).inv ≫ f ≫ (F.liftToBiproductsObjIso Y).hom) i j)
  map_preimage {X Y} f := by
    apply (cancel_epi (F.liftToBiproductsObjIso X).inv).1
    apply (cancel_mono (F.liftToBiproductsObjIso Y).hom).1
    let p : X ⟶ Y := fun i j ↦ hF.preimage (biproduct.components
      ((F.liftToBiproductsObjIso X).inv ≫ f ≫ (F.liftToBiproductsObjIso Y).hom) i j)
    -- The goal contains the preimage field applied to `f`. Name that matrix explicitly
    -- so the map formula can be applied before simplifying its entries.
    change (_ ≫ F.liftToBiproducts.map p) ≫ _ = _
    rw [Category.assoc, liftToBiproducts_map, Category.assoc]
    simpa only [p, hF.map_preimage] using! biproduct.components_matrix
      ((F.liftToBiproductsObjIso X).inv ≫ f ≫ (F.liftToBiproductsObjIso Y).hom)
  preimage_map f := by
    funext i j
    simp only [liftToBiproducts_map, biproduct.matrix_components, hF.preimage_map]

@[simp]
theorem FullyFaithful.liftToBiproducts_preimage_apply {F : C ⥤ E} [F.Additive]
    (hF : F.FullyFaithful) {X Y : Mat_ C} (f : F.liftToBiproducts.obj X ⟶ F.liftToBiproducts.obj Y)
    (i : X.ι) (j : Y.ι) :
    hF.liftToBiproducts.preimage f i j = hF.preimage (biproduct.components
      ((F.liftToBiproductsObjIso X).inv ≫ f ≫ (F.liftToBiproductsObjIso Y).hom) i j) := (rfl)

/-- For a fully faithful additive functor `F` to a category with finite biproducts, a matrix is
invertible exactly when the morphism between biproducts with the images of its entries as components
is invertible. -/
theorem FullyFaithful.isIso_biproductMatrix_iff {F : C ⥤ E} [F.Additive] (hF : F.FullyFaithful)
    {X Y : Mat_ C} (f : X ⟶ Y) :
    IsIso (biproduct.matrix fun i j ↦ F.map (f i j)) ↔ IsIso f := by
  have := hF.liftToBiproducts.full
  have := hF.liftToBiproducts.faithful
  rw [← F.liftToBiproducts_map f, isIso_comp_left_iff, isIso_comp_right_iff,
    isIso_iff_of_reflects_iso]

/-- A transformation from the restriction of an additive functor induces a transformation
to the biproduct lift by applying its components to each summand. -/
def liftToBiproductsNatTrans (F : C ⥤ E) [F.Additive] (L : Mat_ C ⥤ E) [L.Additive]
    (α : Mat_.embedding C ⋙ L ⟶ F) : L ⟶ F.liftToBiproducts where
  app X := (X.objIsoBiproductEmbedding L).hom ≫
    biproduct.map (fun i ↦ α.app (X.X i)) ≫ (F.liftToBiproductsObjIso X).inv
  naturality X Y f := by
    apply (cancel_mono (F.liftToBiproductsObjIso Y).hom).1
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, liftToBiproducts_map,
      Mat_.objIsoBiproductEmbedding_naturality_assoc, biproduct.matrix_map, biproduct.map_matrix]
    congr 2
    funext i j
    exact α.naturality (f i j)

/-- The transformation to the biproduct lift applies the given transformation to each summand. -/
@[simp]
theorem liftToBiproductsNatTrans_app (F : C ⥤ E) [F.Additive] (L : Mat_ C ⥤ E) [L.Additive]
    (α : Mat_.embedding C ⋙ L ⟶ F) (X : Mat_ C) :
    (F.liftToBiproductsNatTrans L α).app X = (X.objIsoBiproductEmbedding L).hom ≫
      biproduct.map (fun i ↦ α.app (X.X i)) ≫ (F.liftToBiproductsObjIso X).inv :=
  (rfl)

/-- Restriction of the transformation to the biproduct lift recovers the given transformation. -/
@[simp↓, reassoc (attr := simp↓)]
theorem liftToBiproductsNatTrans_app_embedding (F : C ⥤ E) [F.Additive] (L : Mat_ C ⥤ E)
    [L.Additive] (α : Mat_.embedding C ⋙ L ⟶ F) (X : C) :
    (F.liftToBiproductsNatTrans L α).app ((Mat_.embedding C).obj X) ≫
      F.embeddingLiftToBiproductsIso.hom.app X = α.app X := by
  simp only [liftToBiproductsNatTrans_app, embeddingLiftToBiproductsIso_hom_app]
  let M := (Mat_.embedding C).obj X
  let a (i : M.ι) : L.obj ((Mat_.embedding C).obj (M.X i)) ⟶ F.obj (M.X i) := α.app (M.X i)
  -- View both endpoints as the default summands so the projection lemmas apply.
  change (((M.objIsoBiproductEmbedding L).hom ≫ biproduct.map a ≫
    (F.liftToBiproductsObjIso M).inv) ≫ (F.liftToBiproductsObjIso M).hom ≫
      biproduct.π (fun i : M.ι ↦ F.obj (M.X i)) default) = a default
  simp only [Category.assoc, Iso.inv_hom_id_assoc, biproduct.map_π]
  have h : (M.objIsoBiproductEmbedding L).hom ≫
      biproduct.π (fun i : M.ι ↦ L.obj ((Mat_.embedding C).obj (M.X i))) default = 𝟙 (L.obj M) :=
    Mat_.objIsoBiproductEmbedding_hom_π_default X L
  rw [← Category.assoc, h]
  exact Category.id_comp _

/-- Compare an additive extension with the biproduct lift using its given restriction
isomorphism. This is the universe-polymorphic form of `Mat_.liftUnique`. -/
def liftToBiproductsUnique (F : C ⥤ E) [F.Additive] (L : Mat_ C ⥤ E) [L.Additive]
    (α : Mat_.embedding C ⋙ L ≅ F) : L ≅ F.liftToBiproducts :=
  NatIso.ofComponents
    (fun X ↦ X.objIsoBiproductEmbedding L ≪≫ biproduct.mapIso (fun i ↦ α.app (X.X i)) ≪≫
      (F.liftToBiproductsObjIso X).symm)
    (fun f ↦ by
      simpa only [Iso.trans_hom, Iso.symm_hom, biproduct.mapIso_hom, Iso.app_hom,
        liftToBiproductsNatTrans_app] using (F.liftToBiproductsNatTrans L α.hom).naturality f)

/-- The comparison of extensions applies the given isomorphism to each summand. -/
@[simp]
theorem liftToBiproductsUnique_hom_app (F : C ⥤ E) [F.Additive] (L : Mat_ C ⥤ E)
    [L.Additive] (α : Mat_.embedding C ⋙ L ≅ F) (X : Mat_ C) :
    (F.liftToBiproductsUnique L α).hom.app X = (X.objIsoBiproductEmbedding L).hom ≫
      biproduct.map (fun i ↦ α.hom.app (X.X i)) ≫ (F.liftToBiproductsObjIso X).inv := by
  simp only [liftToBiproductsUnique, NatIso.ofComponents_hom_app, Iso.trans_hom,
    biproduct.mapIso_hom, Iso.app_hom, Iso.symm_hom]

/-- The inverse comparison of extensions applies the inverse of the given isomorphism to
each summand. -/
@[simp]
theorem liftToBiproductsUnique_inv_app (F : C ⥤ E) [F.Additive] (L : Mat_ C ⥤ E)
    [L.Additive] (α : Mat_.embedding C ⋙ L ≅ F) (X : Mat_ C) :
    (F.liftToBiproductsUnique L α).inv.app X = (F.liftToBiproductsObjIso X).hom ≫
      biproduct.map (fun i ↦ α.inv.app (X.X i)) ≫ (X.objIsoBiproductEmbedding L).inv := by
  simp only [liftToBiproductsUnique, NatIso.ofComponents_inv_app, Iso.trans_inv,
    biproduct.mapIso_inv, Iso.app_inv, Iso.symm_inv, Category.assoc]
  rfl

/-- The comparison of extensions recovers the given isomorphism on one-term families. -/
@[simp]
theorem liftToBiproductsUnique_restrict (F : C ⥤ E) [F.Additive] (L : Mat_ C ⥤ E) [L.Additive]
    (α : Mat_.embedding C ⋙ L ≅ F) :
    isoWhiskerLeft (Mat_.embedding C) (F.liftToBiproductsUnique L α) ≪≫
      F.embeddingLiftToBiproductsIso = α := by
  apply Iso.ext
  ext X
  exact F.liftToBiproductsNatTrans_app_embedding L α.hom X

/-- The comparison of extensions is uniquely determined by the given restriction isomorphism. -/
theorem eq_liftToBiproductsUnique (F : C ⥤ E) [F.Additive] (L : Mat_ C ⥤ E) [L.Additive]
    (α : Mat_.embedding C ⋙ L ≅ F) (e : L ≅ F.liftToBiproducts)
    (h : isoWhiskerLeft (Mat_.embedding C) e ≪≫ F.embeddingLiftToBiproductsIso = α) :
    e = F.liftToBiproductsUnique L α := by
  apply Iso.ext
  apply Mat_.natTrans_ext_on_embedding
  intro X
  apply (cancel_mono (F.embeddingLiftToBiproductsIso.hom.app X)).1
  simpa only [Iso.trans_hom, NatTrans.comp_app, isoWhiskerLeft_hom, whiskerLeft_app] using
    congrArg (fun e ↦ e.hom.app X) (h.trans (F.liftToBiproductsUnique_restrict L α).symm)

section Retract

variable {D : Type*} [Category* D] [Preadditive D] {F : D ⥤ C} [F.Additive]

/-- If every object `X` of `C` is a retract of a finite sum of objects `F.obj (Y i)`, then every
object of `Mat_ C` is a retract of an object in the essential image of the extension of
`F ⋙ Mat_.embedding C` to matrix categories. -/
theorem retractClosure_essImage_liftToBiproducts_eq_top
    (h : ∀ X : C, ∃ (ι : Type) (_ : Fintype ι) (Y : ι → D) (p : ∀ i, X ⟶ F.obj (Y i))
      (q : ∀ i, F.obj (Y i) ⟶ X), ∑ i, p i ≫ q i = 𝟙 X) :
    (F ⋙ Mat_.embedding C).liftToBiproducts.essImage.retractClosure = ⊤ := by
  choose ι _ Y p q hpq using h
  refine top_le_iff.1 fun X _ ↦ ?_
  let G := F ⋙ Mat_.embedding C
  let A (a : X.ι) := (Mat_.embedding C).obj (X.X a)
  let e : X ≅ ⨁ A := Mat_.isoBiproductEmbedding X
  -- Write `X` as the biproduct of its summands `X.X a`, and each summand as a retract of the
  -- finite sum of the `F.obj (Y (X.X a) i)`; together `X` is a retract of the image of `Z`.
  let Z : Mat_ D := ⟨Σ a, ι (X.X a), fun s ↦ Y (X.X s.1) s.2⟩
  let P (s : Z.ι) : X ⟶ G.obj (Z.X s) :=
    e.hom ≫ biproduct.π A s.1 ≫ (Mat_.embedding C).map (p (X.X s.1) s.2)
  let Q (s : Z.ι) : G.obj (Z.X s) ⟶ X :=
    (Mat_.embedding C).map (q (X.X s.1) s.2) ≫ biproduct.ι A s.1 ≫ e.inv
  have hsum (a : X.ι) : ∑ i, (Mat_.embedding C).map (p (X.X a) i) ≫
      (Mat_.embedding C).map (q (X.X a) i) = 𝟙 (A a) := by
    simp_rw [← Functor.map_comp, ← Functor.map_sum, hpq, Functor.map_id]
    rfl
  refine ⟨_, ⟨Z, ⟨G.liftToBiproductsObjIso Z⟩⟩,
    ⟨Retract.mk (biproduct.lift P) (biproduct.desc Q) ?_⟩⟩
  rw [biproduct.lift_desc, Fintype.sum_sigma]
  calc ∑ a, ∑ i, P ⟨a, i⟩ ≫ Q ⟨a, i⟩
      = e.hom ≫ (∑ a, biproduct.π A a ≫ (∑ i, (Mat_.embedding C).map (p (X.X a) i) ≫
          (Mat_.embedding C).map (q (X.X a) i)) ≫ biproduct.ι A a) ≫ e.inv := by
        simp only [P, Q, Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
    _ = 𝟙 X := by simp only [hsum, Category.id_comp, biproduct.total, Iso.hom_inv_id]

end Retract

end CategoryTheory.Functor

namespace CategoryTheory.Mat_

open Limits

universe v u

variable {C D : Type u} [Category.{v} C] [Preadditive C]
  [Category.{v} D] [Preadditive D] [HasFiniteBiproducts D]

/-- The original matrix lift and the universe-polymorphic biproduct lift are canonically
isomorphic. Both constructions have the same object and morphism formulas; this named comparison
lets later structure be transported without specializing the additive functor. -/
@[expose] def liftComparison (F : C ⥤ D) [F.Additive] : Mat_.lift F ≅ F.liftToBiproducts :=
  Iso.refl _

/-- On one-term families, the generic comparison recovers the original restriction
isomorphism. -/
@[simp]
theorem liftComparison_restrict (F : C ⥤ D) [F.Additive] :
    Functor.isoWhiskerLeft (Mat_.embedding C) (liftComparison F) ≪≫
      F.embeddingLiftToBiproductsIso = Mat_.embeddingLiftIso F := by
  apply Iso.ext
  ext X
  simp only [Functor.comp_obj, Iso.trans_hom, Functor.isoWhiskerLeft_hom,
    NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.embeddingLiftToBiproductsIso_hom_app, embeddingLiftIso_hom_app]
  apply biproduct.hom_ext'
  rintro ⟨⟩
  have h : (PUnit.unit : ((embedding C).obj X).ι) = default := Subsingleton.elim _ _
  rw [h]
  let A := fun i : ((embedding C).obj X).ι ↦ F.obj (((embedding C).obj X).X i)
  -- Both restrictions are maps from the one-term biproduct. Exposing that wrapper reduces the
  -- comparison to its unique inclusion--projection component.
  change biproduct.ι A default ≫ 𝟙 _ ≫ 𝟙 _ ≫ biproduct.π A default =
    biproduct.ι A default ≫ biproduct.desc fun _ ↦ 𝟙 (F.obj X)
  repeat' erw [Category.id_comp]
  erw [biproduct.ι_π, biproduct.ι_desc]
  simp only [↓reduceDIte, eqToHom_refl]
  -- Both sides are the identity of `F.obj X`, written through the one-term family's entry.
  rfl

end CategoryTheory.Mat_

namespace CategoryTheory.Mat_

open Limits Opposite

variable {C : Type*} [Category* C] [Preadditive C]

private abbrev opObj (X : Mat_ C) : Mat_ Cᵒᵖ := ⟨X.ι, fun i ↦ op (X.X i)⟩

private abbrev transposeOp {X Y : Mat_ C} (f : X ⟶ Y) : opObj Y ⟶ opObj X :=
  fun i j ↦ (f j i).op

/-- Transpose a matrix of morphisms and take the opposite of each entry. -/
-- The object formula is exposed so the row and column types reduce to those of the input.
@[expose]
def opFunctor : (Mat_ C)ᵒᵖ ⥤ Mat_ Cᵒᵖ where
  obj X := ⟨X.unop.ι, fun i ↦ op (X.unop.X i)⟩
  map f i j := (f.unop j i).op
  map_id X := by
    apply hom_ext
    intro i j
    -- Compare entries of the transposed identity and the identity of the opposite family.
    change ((𝟙 X.unop) j i).op = (𝟙 (opObj X.unop)) i j
    by_cases h : i = j
    · subst j
      simp
    · simp [h, Ne.symm h]
  map_comp f g := by
    apply hom_ext
    intro i j
    -- Composition in the source opposite reverses the order of the two matrices.
    change ((g.unop ≫ f.unop) j i).op = (transposeOp f.unop ≫ transposeOp g.unop) i j
    simp only [comp_apply, op_sum, op_comp]

/-- The opposite matrix family is obtained by taking the opposite of each object. -/
@[simp]
theorem opFunctor_obj_X (X : (Mat_ C)ᵒᵖ) (i : X.unop.ι) :
    (opFunctor.obj X).X i = op (X.unop.X i) :=
  (rfl)

/-- Each entry of the transposed morphism is the opposite of the exchanged entry. -/
@[simp]
theorem opFunctor_map_apply {X Y : (Mat_ C)ᵒᵖ} (f : X ⟶ Y) (i : X.unop.ι) (j : Y.unop.ι) :
    opFunctor.map f i j = (f.unop j i).op :=
  (rfl)

/-- Transposition preserves addition of matrices. -/
instance : (opFunctor (C := C)).Additive where
  map_add := by
    intro X Y f g
    apply hom_ext
    intro i j
    -- Use the original row and column types to write the transposed entries explicitly.
    change ((f + g).unop j i).op = (f.unop j i).op + (g.unop j i).op
    rw [unop_add]
    exact op_add C (f.unop j i) (g.unop j i)

/-- Transposition is an equivalence. A matrix in the target lifts by transposing and taking
the original morphism at each entry. -/
instance : (opFunctor (C := C)).IsEquivalence where
  full := ⟨by
    intro X Y f
    let g : Y.unop ⟶ X.unop := fun i j ↦ (f j i).unop
    exact ⟨Quiver.Hom.op g, hom_ext _ _ fun i j ↦ by
      -- Compare the entries directly, using the row and column types of the original matrices.
      change (((Quiver.Hom.op g).unop) j i).op = f i j
      rw [Quiver.Hom.unop_op]
      exact Quiver.Hom.op_unop (f i j)⟩⟩
  faithful := ⟨by
    intro X Y f g h
    apply Quiver.Hom.unop_inj
    exact hom_ext _ _ fun i j ↦ Quiver.Hom.op_inj (congrFun (congrFun h j) i)⟩
  essSurj := ⟨fun X ↦ ⟨op (⟨X.ι, fun i ↦ (X.X i).unop⟩ : Mat_ C),
    ⟨isoOfEquiv (Equiv.refl X.ι) (fun _ ↦ Iso.refl _)⟩⟩⟩

/-- Transposition commutes with embedding as a one-term family. -/
def embeddingOpCompOpFunctorIso :
    (embedding C).op ⋙ opFunctor ≅ embedding Cᵒᵖ :=
  NatIso.ofComponents (fun X ↦ Iso.refl ((embedding Cᵒᵖ).obj X)) (by
    intro X Y f
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    apply hom_ext
    intro i j
    -- Both matrices have one entry, namely the original arrow in the opposite category.
    change (((embedding C).map f.unop) j i).op = (embedding Cᵒᵖ).map f i j
    exact (congrArg Quiver.Hom.op (embedding_map_apply f.unop j i)).trans
      ((Quiver.Hom.op_unop f).trans (embedding_map_apply f i j).symm))

/-- Transposition acts as the identity comparison on a one-term family. -/
@[simp]
theorem embeddingOpCompOpFunctorIso_hom_app (X : Cᵒᵖ) :
    (embeddingOpCompOpFunctorIso (C := C)).hom.app X = 𝟙 ((embedding Cᵒᵖ).obj X) :=
  (rfl)

/-- The inverse transposition comparison is also the identity on a one-term family. -/
@[simp]
theorem embeddingOpCompOpFunctorIso_inv_app (X : Cᵒᵖ) :
    (embeddingOpCompOpFunctorIso (C := C)).inv.app X = 𝟙 ((embedding Cᵒᵖ).obj X) :=
  (rfl)

variable {E : Type*} [Category* E] [Preadditive E]

/-- Extend a natural transformation between the restrictions of two additive functors
from one-term families to all matrix objects. -/
def natTransOfEmbedding {F G : Mat_ C ⥤ E} [F.Additive] [G.Additive]
    (α : embedding C ⋙ F ⟶ embedding C ⋙ G) : F ⟶ G where
  app X := (X.objIsoBiproductEmbedding F).hom ≫
    biproduct.map (f := fun i ↦ F.obj ((embedding C).obj (X.X i)))
      (g := fun i ↦ G.obj ((embedding C).obj (X.X i)))
      (fun i ↦ α.app (X.X i)) ≫ (X.objIsoBiproductEmbedding G).inv
  naturality X Y f := by
    apply (cancel_epi (X.objIsoBiproductEmbedding F).inv).1
    apply (cancel_mono (Y.objIsoBiproductEmbedding G).hom).1
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Iso.inv_hom_id_assoc]
    refine biproduct.hom_ext _ _ (fun j ↦ biproduct.hom_ext' _ _ fun i ↦ ?_)
    simp only [Category.assoc, biproduct.map_π, biproduct.ι_map_assoc,
      ι_objIsoBiproductEmbedding_inv_assoc, objIsoBiproductEmbedding_hom_π_assoc,
      objIsoBiproductEmbedding_hom_π]
    simp only [← F.map_comp_assoc, ← G.map_comp]
    rw [ι_isoBiproductEmbedding_inv_comp_hom_π]
    exact α.naturality (f i j)

/-- The extended natural transformation agrees with the given one on one-term families. -/
@[simp]
theorem natTransOfEmbedding_app_embedding {F G : Mat_ C ⥤ E} [F.Additive] [G.Additive]
    (α : embedding C ⋙ F ⟶ embedding C ⋙ G) (X : C) :
    (natTransOfEmbedding α).app ((embedding C).obj X) = α.app X := by
  dsimp only [natTransOfEmbedding]
  rw [Iso.inv_ext (objIsoBiproductEmbedding_hom_π_default X G)]
  -- The default entry of the one-term family is definitionally X.
  erw [biproduct.map_π]
  erw [← Category.assoc (((embedding C).obj X).objIsoBiproductEmbedding F).hom
      (biproduct.π _ default) (α.app X),
    objIsoBiproductEmbedding_hom_π_default X F, Category.id_comp]

universe v' u'

/-- Extending an isomorphism between restrictions and evaluating it on a one-term family
recovers the original component. -/
@[simp]
theorem ext_hom_app_embedding {C' : Type u'} [Category.{v'} C'] [Preadditive C']
    {E' : Type u'} [Category.{v'} E'] [Preadditive E'] [HasFiniteBiproducts E']
    {F G : Mat_ C' ⥤ E'} [F.Additive] [G.Additive]
    (α : embedding C' ⋙ F ≅ embedding C' ⋙ G) (X : C') :
    (Mat_.ext (F := F) (G := G) α).hom.app ((embedding C').obj X) = α.hom.app X := by
  rw [ext_hom_app]
  convert natTransOfEmbedding_app_embedding (E := E') α.hom X using 1
  -- `Mat_.ext` uses Mathlib's same-universe `additiveObjIsoBiproduct`, and `natTransOfEmbedding`
  -- its universe-polymorphic copy `objIsoBiproductEmbedding`; both unfold to
  -- `L.mapIso M.isoBiproductEmbedding ≪≫ L.mapBiproduct _`, so the components coincide.
  simp only [natTransOfEmbedding, additiveObjIsoBiproduct, objIsoBiproductEmbedding]
  rfl

/-- Extend an isomorphism between restrictions of additive functors to all finite families. -/
def natIsoOfEmbedding {F G : Mat_ C ⥤ E} [F.Additive] [G.Additive]
    (α : embedding C ⋙ F ≅ embedding C ⋙ G) : F ≅ G :=
  NatIso.ofComponents
    (fun X ↦ X.objIsoBiproductEmbedding F ≪≫
      biproduct.mapIso (f := fun i ↦ F.obj ((embedding C).obj (X.X i)))
        (g := fun i ↦ G.obj ((embedding C).obj (X.X i)))
        (fun i ↦ α.app (X.X i)) ≪≫ (X.objIsoBiproductEmbedding G).symm)
    (fun f ↦ by
      simpa only [NatIso.ofComponents_hom_app, Iso.trans_hom, Iso.symm_hom,
        biproduct.mapIso_hom, Iso.app_hom, natTransOfEmbedding]
        using (natTransOfEmbedding α.hom).naturality f)

@[simp]
theorem natIsoOfEmbedding_hom_app_embedding {F G : Mat_ C ⥤ E} [F.Additive] [G.Additive]
    (α : embedding C ⋙ F ≅ embedding C ⋙ G) (X : C) :
    (natIsoOfEmbedding α).hom.app ((embedding C).obj X) = α.hom.app X :=
  by
    simpa only [natIsoOfEmbedding, NatIso.ofComponents_hom_app, Iso.trans_hom,
      Iso.symm_hom, biproduct.mapIso_hom, Iso.app_hom, natTransOfEmbedding]
      using natTransOfEmbedding_app_embedding α.hom X

/-- The inverse extension agrees with its prescribed component on one-term families. -/
@[simp]
theorem natIsoOfEmbedding_inv_app_embedding {F G : Mat_ C ⥤ E} [F.Additive] [G.Additive]
    (α : embedding C ⋙ F ≅ embedding C ⋙ G) (X : C) :
    (natIsoOfEmbedding α).inv.app ((embedding C).obj X) = α.inv.app X :=
  by
    simpa only [natIsoOfEmbedding, NatIso.ofComponents_inv_app, Iso.trans_inv,
      Iso.symm_inv, biproduct.mapIso_inv, Iso.app_inv, natTransOfEmbedding, Category.assoc]
      using natTransOfEmbedding_app_embedding α.inv X

section Bifunctor

variable {D : Type*} [Category* D] [Preadditive D]

/-- Extend a separately additive bifunctor isomorphism from pairs of one-term families.
The resulting comparison is natural in arbitrary matrix morphisms in both variables. -/
def natIsoOfEmbeddingBifunctor {F G : Mat_ C ⥤ Mat_ D ⥤ E}
    [F.Additive] [G.Additive] [∀ X, (F.obj ((embedding C).obj X)).Additive]
    [∀ X, (G.obj ((embedding C).obj X)).Additive]
    (α : embedding C ⋙ F ⋙ (Functor.whiskeringLeft D (Mat_ D) E).obj (embedding D) ≅
      embedding C ⋙ G ⋙ (Functor.whiskeringLeft D (Mat_ D) E).obj (embedding D)) :
    F ≅ G := by
  have (X : C) : ((embedding C ⋙ F).obj X).Additive := by
    dsimp only [Functor.comp_obj]
    infer_instance
  have (X : C) : ((embedding C ⋙ G).obj X).Additive := by
    dsimp only [Functor.comp_obj]
    infer_instance
  refine natIsoOfEmbedding (NatIso.ofComponents
    (fun X ↦ natIsoOfEmbedding (α.app X)) ?_)
  intro X Y f
  apply natTrans_ext_on_embedding
  intro Z
  simpa only [NatTrans.comp_app, natIsoOfEmbedding_hom_app_embedding, Iso.app_hom,
    Functor.comp_map, Functor.whiskeringLeft_obj_map, Functor.whiskerLeft_app] using
    congrArg (fun t ↦ t.app Z) (α.hom.naturality f)

@[simp]
theorem natIsoOfEmbeddingBifunctor_hom_app_embedding_embedding
    {F G : Mat_ C ⥤ Mat_ D ⥤ E}
    [F.Additive] [G.Additive] [∀ X, (F.obj ((embedding C).obj X)).Additive]
    [∀ X, (G.obj ((embedding C).obj X)).Additive]
    (α : embedding C ⋙ F ⋙ (Functor.whiskeringLeft D (Mat_ D) E).obj (embedding D) ≅
      embedding C ⋙ G ⋙ (Functor.whiskeringLeft D (Mat_ D) E).obj (embedding D))
    (X : C) (Y : D) :
    ((natIsoOfEmbeddingBifunctor α).hom.app ((embedding C).obj X)).app
      ((embedding D).obj Y) = (α.hom.app X).app Y := by
  simp only [natIsoOfEmbeddingBifunctor, natIsoOfEmbedding_hom_app_embedding,
    NatIso.ofComponents_hom_app, Iso.app_hom]

/-- The inverse bifunctor extension agrees with its prescribed one-term components. -/
@[simp]
theorem natIsoOfEmbeddingBifunctor_inv_app_embedding_embedding
    {F G : Mat_ C ⥤ Mat_ D ⥤ E}
    [F.Additive] [G.Additive] [∀ X, (F.obj ((embedding C).obj X)).Additive]
    [∀ X, (G.obj ((embedding C).obj X)).Additive]
    (α : embedding C ⋙ F ⋙ (Functor.whiskeringLeft D (Mat_ D) E).obj (embedding D) ≅
      embedding C ⋙ G ⋙ (Functor.whiskeringLeft D (Mat_ D) E).obj (embedding D))
    (X : C) (Y : D) :
    ((natIsoOfEmbeddingBifunctor α).inv.app ((embedding C).obj X)).app
      ((embedding D).obj Y) = (α.inv.app X).app Y := by
  simp only [natIsoOfEmbeddingBifunctor, natIsoOfEmbedding_inv_app_embedding,
    NatIso.ofComponents_inv_app, Iso.app_inv]

end Bifunctor

variable [HasFiniteBiproducts E]

/-- An additive functor on the matrix category is determined by its restriction to the one-term
families, and every additive functor into a category with finite biproducts extends. -/
instance : ((embedding C).additiveWhiskeringLeft E).IsEquivalence where
  full := ⟨by
    intro F G α
    let β := natTransOfEmbedding (F := F.obj) (G := G.obj) α.hom
    refine ⟨ObjectProperty.homMk β, ?_⟩
    ext X
    exact natTransOfEmbedding_app_embedding (F := F.obj) (G := G.obj) α.hom X⟩
  faithful := ⟨fun {F G} α β h ↦ by
    apply ObjectProperty.hom_ext
    exact natTrans_ext_on_embedding (L := F.obj) (G := G.obj)
      (fun X ↦ congrArg (fun α ↦ α.hom.app X) h)⟩
  essSurj := ⟨fun F ↦
    ⟨⟨F.obj.liftToBiproducts, (additiveFunctor_iff _).2 inferInstance⟩, ⟨(additiveFunctor C E).isoMk
      F.obj.embeddingLiftToBiproductsIso⟩⟩⟩

/-- Restriction from the opposite of the matrix category is an equivalence on additive functors
to a preadditive category with finite biproducts. -/
instance : ((embedding C).op.additiveWhiskeringLeft E).IsEquivalence := by
  let J := (embedding C).op
  have h : ((J ⋙ opFunctor).additiveWhiskeringLeft E).IsEquivalence :=
    (Functor.isEquivalence_iff_of_iso
      (NatIso.additiveWhiskeringLeft (E := E) embeddingOpCompOpFunctorIso)).2 inferInstance
  rw [Functor.additiveWhiskeringLeft_comp] at h
  exact Functor.isEquivalence_of_comp_left (opFunctor.additiveWhiskeringLeft E)
    (J.additiveWhiskeringLeft E)

end CategoryTheory.Mat_

namespace CategoryTheory.Mat_

section SingleObj

variable {R : Type*} [Ring R]

/-- A morphism `f : X ⟶ Y` of `Mat_ (SingleObj R)` corresponds to the matrix over `R` with
`(j, i)`-entry `f i j`. With this column-vector convention, composition in `Mat_ (SingleObj R)`
corresponds to matrix multiplication in function-composition order
(`CategoryTheory.Mat_.singleObjHomEquiv_comp`). -/
def singleObjHomEquiv {X Y : Mat_ (SingleObj R)} : (X ⟶ Y) ≃+ Matrix Y.ι X.ι R where
  toFun f j i := f i j
  invFun x i j := x j i
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

@[simp]
theorem singleObjHomEquiv_apply {X Y : Mat_ (SingleObj R)} (f : X ⟶ Y) (j : Y.ι) (i : X.ι) :
    singleObjHomEquiv f j i = f i j :=
  (rfl)

@[simp]
theorem singleObjHomEquiv_symm_apply {X Y : Mat_ (SingleObj R)} (x : Matrix Y.ι X.ι R)
    (i : X.ι) (j : Y.ι) : singleObjHomEquiv.symm x i j = x j i :=
  (rfl)

/-- The identity of `Mat_ (SingleObj R)` is the identity matrix. -/
@[simp]
theorem singleObjHomEquiv_id (X : Mat_ (SingleObj R)) [DecidableEq X.ι] :
    singleObjHomEquiv (𝟙 X) = 1 := by
  ext j i
  rw [singleObjHomEquiv_apply, Matrix.one_apply]
  by_cases h : j = i
  · subst h
    rw [id_apply_self, ite_eq_left rfl]
    exact SingleObj.id_as_one R _
  · rw [id_apply_of_ne _ _ _ (Ne.symm h), ite_eq_right h]

/-- The inverse of `singleObjHomEquiv` sends the identity matrix to the identity morphism. -/
@[simp]
theorem singleObjHomEquiv_symm_one {X : Mat_ (SingleObj R)} [DecidableEq X.ι] :
    singleObjHomEquiv.symm (1 : Matrix X.ι X.ι R) = 𝟙 X :=
  singleObjHomEquiv.injective (by simp)

/-- Composition in `Mat_ (SingleObj R)` is matrix multiplication in function-composition order. -/
@[simp]
theorem singleObjHomEquiv_comp {X Y Z : Mat_ (SingleObj R)} (f : X ⟶ Y) (g : Y ⟶ Z) :
    singleObjHomEquiv (f ≫ g) = singleObjHomEquiv g * singleObjHomEquiv f := by
  ext k i
  simp [Matrix.mul_apply, SingleObj.comp_as_mul]

/-- The inverse of `singleObjHomEquiv` sends a matrix product to the composite in
function-composition order. -/
@[simp]
theorem singleObjHomEquiv_symm_mul {X Y Z : Mat_ (SingleObj R)} (x : Matrix Z.ι Y.ι R)
    (y : Matrix Y.ι X.ι R) :
    singleObjHomEquiv.symm (x * y) = singleObjHomEquiv.symm y ≫ singleObjHomEquiv.symm x :=
  singleObjHomEquiv.injective (by simp)

end SingleObj

end CategoryTheory.Mat_
