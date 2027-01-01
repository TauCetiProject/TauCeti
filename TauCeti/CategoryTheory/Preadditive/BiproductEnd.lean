/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.CategoryTheory.Preadditive.HomOrthogonal
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.BigOperators.Fin
public import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Iso
public import TauCeti.CategoryTheory.Preadditive.Endomorphism
import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Basic

/-!
# Endomorphisms of biproducts

An additive functor and a biproduct decomposition of its value induce a ring map on
endomorphisms at any summand admitting no nonzero maps to the other summands
(`CategoryTheory.Limits.biproduct.endRingHom`, `CategoryTheory.Functor.biproductEndProj`).

When there are no nonzero morphisms between distinct summands in either direction, every
endomorphism of a biproduct is the diagonal matrix of its components, and matrix multiplication
is componentwise. The endomorphism ring of the biproduct is then the product of the endomorphism
rings of the summands (`CategoryTheory.Limits.Bicone.IsBilimit.endRingEquivPi`, for a family of
summands satisfying `CategoryTheory.HomOrthogonal`, and
`CategoryTheory.Limits.BinaryBicone.IsBilimit.endRingEquivProd` for two summands with only zero
morphisms between them in either direction). In an `R`-linear category this is an isomorphism of
`R`-algebras (`CategoryTheory.Limits.Bicone.IsBilimit.endAlgEquivPi` and
`CategoryTheory.Limits.BinaryBicone.IsBilimit.endAlgEquivProd`).

Without a condition on the summands, `CategoryTheory.Limits.BinaryBicone.IsBilimit.endProdRingHom`
is the diagonal action of pairs of endomorphisms on a biproduct of two objects.

In the opposite case, where all summands are copies of one object `M`, the endomorphism ring of the
biproduct is the matrix ring over `End M`
(`CategoryTheory.Limits.Bicone.IsBilimit.endRingEquivMatrix`, and
`CategoryTheory.Limits.Bicone.IsBilimit.endAlgEquivMatrix` as `R`-algebras). It is compatible with
additive functors and with sums of copies of a morphism `M ⟶ N`. If the only nonzero entry in
the column `q` of a matrix is in the row `p`, the endomorphism maps the `q`-th summand to the
`p`-th one by that entry
(`CategoryTheory.Limits.Bicone.IsBilimit.ι_endRingEquivMatrix_symm_asHom_of_forall_ne`), and it
induces the submatrix without this row and column on the complementary summands
(`CategoryTheory.Limits.Bicone.IsBilimit.endRingEquivMatrix_symm_asHom_comp_sum_succAbove`).
Automorphisms of the copies give an automorphism with diagonal matrix
(`CategoryTheory.Limits.Bicone.IsBilimit.mapIso_hom_eq_endRingEquivMatrix_symm_diagonal`).

The isomorphism with a product is the step in the description of the endomorphism algebra of a
semisimple object that separates its isotypic components: the summands collecting the copies of
pairwise non-isomorphic simple objects have no nonzero morphisms between them. The statements are
for an arbitrary bilimit bicone rather than the chosen biproduct, so that they apply to an
explicitly constructed biproduct.

Mathlib's `CategoryTheory.HomOrthogonal.matrixDecomposition` treats the more general morphisms
between biproducts of copies of the summands, as block-diagonal matrices. It is stated for the
chosen biproducts of a category with finite biproducts and indexing types in `Type`, and its
blocks are indexed by the fibres of the multiplicity maps. In the case of a single copy of each
summand its blocks are `1 × 1` matrices, and the results here are the corresponding ring and
algebra isomorphisms for an arbitrary bilimit bicone, without these assumptions.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits.biproduct

/-- Restrict endomorphisms to a summand left orthogonal to the other summands. -/
def endRingHom {D : Type*} [Category* D] [Preadditive D]
    {ι : Type*} (L : ι → D) [HasBiproduct L]
    (i₀ : ι) (horth : ∀ i, i ≠ i₀ → Subsingleton (L i₀ ⟶ L i)) :
    End (⨁ L) →+* End (L i₀) where
  toFun f := End.of (biproduct.ι L i₀ ≫ f.asHom ≫ biproduct.π L i₀)
  map_one' := End.ext <| by simp
  map_zero' := End.ext <| by simp
  map_add' f g := End.ext <| by simp [Preadditive.add_comp, Preadditive.comp_add]
  map_mul' f g := End.ext <| by
    simp only [End.mul_asHom, Category.assoc]
    rw [← Category.assoc, ← comp_π_comp_ι_of_subsingleton i₀ horth (biproduct.ι L i₀ ≫ g.asHom)]
    simp only [Category.assoc]

@[simp] theorem endRingHom_apply_asHom {D : Type*} [Category* D] [Preadditive D]
    {ι : Type*} (L : ι → D) [HasBiproduct L] (i₀ : ι)
    (horth : ∀ i, i ≠ i₀ → Subsingleton (L i₀ ⟶ L i)) (f : End (⨁ L)) :
    (endRingHom L i₀ horth f).asHom = biproduct.ι L i₀ ≫ f.asHom ≫ biproduct.π L i₀ := (rfl)

/-- The inclusion intertwines the restricted endomorphism with the original endomorphism. -/
@[reassoc]
theorem endRingHom_apply_asHom_comp_ι {D : Type*} [Category* D] [Preadditive D]
    {ι : Type*} (L : ι → D) [HasBiproduct L] (i₀ : ι)
    (horth : ∀ i, i ≠ i₀ → Subsingleton (L i₀ ⟶ L i)) (f : End (⨁ L)) :
    (endRingHom L i₀ horth f).asHom ≫ biproduct.ι L i₀ = biproduct.ι L i₀ ≫ f.asHom := by
  rw [endRingHom_apply_asHom]
  simpa only [Category.assoc] using
    comp_π_comp_ι_of_subsingleton i₀ horth (biproduct.ι L i₀ ≫ f.asHom)

end CategoryTheory.Limits.biproduct

namespace CategoryTheory.Functor

/-- Project endomorphisms to a summand left orthogonal to the other summands. -/
def biproductEndProj {C D : Type*} [Category* C] [Preadditive C]
    [Category* D] [Preadditive D]
    (F : C ⥤ D) [F.Additive] {X : C} {ι : Type*} (L : ι → D) [HasBiproduct L] (e : F.obj X ≅ ⨁ L)
    (i₀ : ι) (horth : ∀ i, i ≠ i₀ → Subsingleton (L i₀ ⟶ L i)) :
    End X →+* End (L i₀) :=
  (biproduct.endRingHom L i₀ horth).comp
    (e.endRingEquiv.toRingHom.comp (F.mapEndRingHom X))

@[simp] theorem biproductEndProj_apply_asHom {C D : Type*} [Category* C] [Preadditive C]
    [Category* D] [Preadditive D]
    (F : C ⥤ D) [F.Additive] {X : C} {ι : Type*} (L : ι → D) [HasBiproduct L] (e : F.obj X ≅ ⨁ L)
    (i₀ : ι) (horth : ∀ i, i ≠ i₀ → Subsingleton (L i₀ ⟶ L i)) (f : End X) :
    (biproductEndProj F L e i₀ horth f).asHom =
      biproduct.ι L i₀ ≫ e.inv ≫ F.map f.asHom ≫ e.hom ≫ biproduct.π L i₀ := by
  simp only [biproductEndProj, RingHom.comp_apply, biproduct.endRingHom_apply_asHom,
    RingEquiv.coe_toRingHom, Iso.endRingEquiv_apply_asHom,
    mapEndRingHom_apply_asHom, Category.assoc]

/-- The transported inclusion intertwines the projected endomorphism with the functor's image. -/
@[reassoc]
theorem biproductEndProj_apply_asHom_comp_ι_inv {C D : Type*} [Category* C] [Preadditive C]
    [Category* D] [Preadditive D]
    (F : C ⥤ D) [F.Additive] {X : C} {ι : Type*} (L : ι → D) [HasBiproduct L] (e : F.obj X ≅ ⨁ L)
    (i₀ : ι) (horth : ∀ i, i ≠ i₀ → Subsingleton (L i₀ ⟶ L i)) (f : End X) :
    (biproductEndProj F L e i₀ horth f).asHom ≫ (biproduct.ι L i₀ ≫ e.inv) =
      (biproduct.ι L i₀ ≫ e.inv) ≫ F.map f.asHom := by
  simp only [biproductEndProj, RingHom.comp_apply, RingEquiv.coe_toRingHom]
  rw [biproduct.endRingHom_apply_asHom_comp_ι_assoc, Iso.endRingEquiv_apply_asHom,
    mapEndRingHom_apply_asHom]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

end CategoryTheory.Functor

namespace CategoryTheory.Limits

open Preadditive

variable {C : Type*} [Category C] [Preadditive C]

/-! ### Finite families of summands -/

section Bicone

variable {J : Type*} [Fintype J] {f : J → C} {b : Bicone f}

/-- An endomorphism of the cone point of a bilimit bicone whose summands admit no nonzero
morphisms between distinct summands is the sum of its diagonal components. -/
lemma Bicone.IsBilimit.eq_sum_diagonal (hb : b.IsBilimit)
    (o : HomOrthogonal f) (φ : b.pt ⟶ b.pt) :
    φ = ∑ j, b.π j ≫ (b.ι j ≫ φ ≫ b.π j) ≫ b.ι j := by
  conv_lhs => rw [← Category.id_comp φ, ← Category.comp_id φ, ← IsBilimit.total hb]
  simp only [sum_comp, comp_sum, Category.assoc]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_eq_single i (fun j _ hji ↦ ?_) (by simp)
  simp [reassoc_of% o.eq_zero hji (b.ι j ≫ φ ≫ b.π i)]

/-- The endomorphism ring of the cone point of a bilimit bicone is the product of the
endomorphism rings of the summands, provided the summands are `CategoryTheory.HomOrthogonal`:
there are no nonzero morphisms between distinct summands. An endomorphism `φ` corresponds to its
diagonal components `b.ι j ≫ φ ≫ b.π j`. -/
noncomputable def Bicone.IsBilimit.endRingEquivPi (hb : b.IsBilimit)
    (o : HomOrthogonal f) : End b.pt ≃+* ∀ j, End (f j) where
  toFun φ j := .of (b.ι j ≫ φ.asHom ≫ b.π j)
  invFun ψ := .of (∑ j, b.π j ≫ (ψ j).asHom ≫ b.ι j)
  left_inv φ := by
    ext
    exact (hb.eq_sum_diagonal o φ.asHom).symm
  right_inv ψ := by
    classical
    funext j
    ext
    simp only [sum_comp, comp_sum, Category.assoc]
    rw [Finset.sum_eq_single j (fun i _ hij ↦ ?_) (by simp)]
    · simp
    · rw [← Category.assoc, bicone_ι_π_ne b hij.symm, zero_comp]
  map_mul' φ ψ := by
    classical
    funext j
    ext
    simp only [End.mul_asHom, Pi.mul_apply, Category.assoc]
    conv_lhs => rw [← Category.id_comp (φ.asHom ≫ b.π j), ← IsBilimit.total hb]
    simp only [sum_comp, comp_sum, Category.assoc]
    rw [Finset.sum_eq_single j (fun i _ hij ↦ ?_) (by simp)]
    simp [reassoc_of% o.eq_zero hij.symm (b.ι j ≫ ψ.asHom ≫ b.π i)]
  map_add' φ ψ := by
    funext j
    ext
    simp

/-- The component at `j` of the image of an endomorphism under
`CategoryTheory.Limits.Bicone.IsBilimit.endRingEquivPi` is its diagonal component at `j`. -/
@[simp]
lemma Bicone.IsBilimit.endRingEquivPi_apply_asHom (hb : b.IsBilimit)
    (o : HomOrthogonal f) (φ : End b.pt) (j : J) :
    (hb.endRingEquivPi o φ j).asHom = b.ι j ≫ φ.asHom ≫ b.π j :=
  (rfl)

/-- The endomorphism of the cone point with given diagonal components `ψ j` is the sum of the
composites of the projections, the components and the inclusions. -/
@[simp]
lemma Bicone.IsBilimit.endRingEquivPi_symm_apply_asHom (hb : b.IsBilimit)
    (o : HomOrthogonal f) (ψ : ∀ j, End (f j)) :
    ((hb.endRingEquivPi o).symm ψ).asHom = ∑ j, b.π j ≫ (ψ j).asHom ≫ b.ι j :=
  (rfl)

/-- In an `R`-linear category, the endomorphism algebra of the cone point of a bilimit bicone is
the product of the endomorphism algebras of the summands, provided there are no nonzero morphisms
between distinct summands. -/
noncomputable def Bicone.IsBilimit.endAlgEquivPi (R : Type*) [CommSemiring R] [Linear R C]
    (hb : b.IsBilimit) (o : HomOrthogonal f) :
    End b.pt ≃ₐ[R] (∀ j, End (f j)) :=
  AlgEquiv.ofCommutes (hb.endRingEquivPi o) fun r ↦ by
    funext j
    ext
    simp [Algebra.algebraMap_eq_smul_one]

/-- The algebra isomorphism `CategoryTheory.Limits.Bicone.IsBilimit.endAlgEquivPi` has the
underlying function of the ring isomorphism
`CategoryTheory.Limits.Bicone.IsBilimit.endRingEquivPi`. -/
@[simp]
lemma Bicone.IsBilimit.endAlgEquivPi_apply (R : Type*) [CommSemiring R] [Linear R C]
    (hb : b.IsBilimit) (o : HomOrthogonal f) (φ : End b.pt) :
    hb.endAlgEquivPi R o φ = hb.endRingEquivPi o φ :=
  (rfl)

/-- The inverse of the algebra isomorphism `CategoryTheory.Limits.Bicone.IsBilimit.endAlgEquivPi`
is the inverse of the ring isomorphism `CategoryTheory.Limits.Bicone.IsBilimit.endRingEquivPi`. -/
@[simp]
lemma Bicone.IsBilimit.endAlgEquivPi_symm_apply (R : Type*) [CommSemiring R] [Linear R C]
    (hb : b.IsBilimit) (o : HomOrthogonal f) (ψ : ∀ j, End (f j)) :
    (hb.endAlgEquivPi R o).symm ψ = (hb.endRingEquivPi o).symm ψ :=
  (rfl)

end Bicone

/-! ### Copies of one object -/

section Copies

variable {J : Type*} [Fintype J] {M : C} {b : Bicone fun _ : J ↦ M}

/-- **The endomorphism ring of a finite biproduct of copies of `M` is the matrix ring over
`End M`.** An endomorphism `φ` corresponds to the matrix with entry `b.ι j ≫ φ ≫ b.π i` in row `i`
and column `j`; multiplication in `End M` is composition in the reverse order. -/
noncomputable def Bicone.IsBilimit.endRingEquivMatrix (hb : b.IsBilimit) :
    End b.pt ≃+* Matrix J J (End M) where
  toFun φ := .of fun i j ↦ .of (b.ι j ≫ φ.asHom ≫ b.π i)
  invFun A := .of (∑ i, ∑ j, b.π j ≫ (A i j).asHom ≫ b.ι i)
  left_inv φ := by
    ext
    conv_rhs => rw [← Category.id_comp φ.asHom, ← Category.comp_id φ.asHom, ← IsBilimit.total hb]
    simp only [sum_comp, comp_sum, Category.assoc, Matrix.of_apply]
  right_inv A := by
    classical
    ext i j
    simp only [Matrix.of_apply, sum_comp, comp_sum, Category.assoc]
    rw [Finset.sum_eq_single i (fun k _ hk ↦ ?_) (by simp),
      Finset.sum_eq_single j (fun k _ hk ↦ ?_) (by simp)]
    · simp
    · rw [← Category.assoc, bicone_ι_π_ne b hk.symm, zero_comp]
    · simp [bicone_ι_π_ne b hk]
  map_mul' φ ψ := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, End.mul_asHom, End.sum_asHom, Category.assoc]
    conv_lhs => rw [← Category.id_comp (φ.asHom ≫ b.π i), ← IsBilimit.total hb]
    simp only [sum_comp, comp_sum, Category.assoc]
  map_add' φ ψ := by
    ext i j
    simp

/-- The entry at `(i, j)` of the matrix of an endomorphism is its component from the `j`-th to the
`i`-th copy. -/
@[simp]
lemma Bicone.IsBilimit.endRingEquivMatrix_apply_asHom (hb : b.IsBilimit) (φ : End b.pt)
    (i j : J) : (hb.endRingEquivMatrix φ i j).asHom = b.ι j ≫ φ.asHom ≫ b.π i :=
  (rfl)

/-- The endomorphism with a given matrix is the sum of the composites of the projections, the
entries and the inclusions. -/
@[simp]
lemma Bicone.IsBilimit.endRingEquivMatrix_symm_apply_asHom (hb : b.IsBilimit)
    (A : Matrix J J (End M)) :
    (hb.endRingEquivMatrix.symm A).asHom = ∑ i, ∑ j, b.π j ≫ (A i j).asHom ≫ b.ι i :=
  (rfl)

/-- The component at `i` of the endomorphism with matrix `A` is the sum over `j` of the projections
to the `j`-th copy followed by the entries `A i j`. -/
@[reassoc]
lemma Bicone.IsBilimit.endRingEquivMatrix_symm_apply_asHom_π (hb : b.IsBilimit)
    (A : Matrix J J (End M)) (i : J) :
    (hb.endRingEquivMatrix.symm A).asHom ≫ b.π i = ∑ j, b.π j ≫ (A i j).asHom := by
  classical simp [sum_comp, b.ι_π, comp_ite]

/-- The restriction to the `j`-th copy of the endomorphism with matrix `A` is the sum over `i` of
the entries `A i j` followed by the inclusions of the `i`-th copy. -/
@[reassoc]
lemma Bicone.IsBilimit.ι_endRingEquivMatrix_symm_apply_asHom (hb : b.IsBilimit)
    (A : Matrix J J (End M)) (j : J) :
    b.ι j ≫ (hb.endRingEquivMatrix.symm A).asHom = ∑ i, (A i j).asHom ≫ b.ι i := by
  classical simp [comp_sum, b.ι_π_assoc, ite_comp]

/-- The endomorphism whose matrix has the single entry `f` in row `i` and column `j` is the
projection to the `j`-th copy, followed by `f` and the inclusion of the `i`-th copy. -/
lemma Bicone.IsBilimit.endRingEquivMatrix_symm_single_asHom [DecidableEq J] (hb : b.IsBilimit)
    (i j : J) (f : End M) :
    (hb.endRingEquivMatrix.symm (.single i j f)).asHom = b.π j ≫ f.asHom ≫ b.ι i := by
  rw [endRingEquivMatrix_symm_apply_asHom, Finset.sum_eq_single i, Finset.sum_eq_single j,
    Matrix.single_apply_same]
  · intro l _ hl
    simp [Matrix.single_apply_of_col_ne i i hl.symm]
  · simp
  · intro k _ hk
    simp [Matrix.single_apply_of_row_ne hk.symm]
  · simp

/-- In an `R`-linear category, the endomorphism algebra of a finite biproduct of copies of `M` is
the matrix algebra over `End M`. -/
noncomputable def Bicone.IsBilimit.endAlgEquivMatrix (R : Type*) [CommSemiring R] [Linear R C]
    [DecidableEq J] (hb : b.IsBilimit) : End b.pt ≃ₐ[R] Matrix J J (End M) :=
  AlgEquiv.ofCommutes hb.endRingEquivMatrix fun r ↦ by
    ext i j
    obtain rfl | h := eq_or_ne i j
    · simp [Matrix.algebraMap_matrix_apply, Algebra.algebraMap_eq_smul_one]
    · simp [Matrix.algebraMap_matrix_apply, Algebra.algebraMap_eq_smul_one, h,
        bicone_ι_π_ne b h.symm]

/-- The algebra isomorphism `CategoryTheory.Limits.Bicone.IsBilimit.endAlgEquivMatrix` has the
underlying function of the ring isomorphism
`CategoryTheory.Limits.Bicone.IsBilimit.endRingEquivMatrix`. -/
@[simp]
lemma Bicone.IsBilimit.endAlgEquivMatrix_apply (R : Type*) [CommSemiring R] [Linear R C]
    [DecidableEq J] (hb : b.IsBilimit) (φ : End b.pt) :
    hb.endAlgEquivMatrix R φ = hb.endRingEquivMatrix φ :=
  (rfl)

/-- The inverse of the algebra isomorphism
`CategoryTheory.Limits.Bicone.IsBilimit.endAlgEquivMatrix` is the inverse of the ring isomorphism
`CategoryTheory.Limits.Bicone.IsBilimit.endRingEquivMatrix`. -/
@[simp]
lemma Bicone.IsBilimit.endAlgEquivMatrix_symm_apply (R : Type*) [CommSemiring R] [Linear R C]
    [DecidableEq J] (hb : b.IsBilimit) (A : Matrix J J (End M)) :
    (hb.endAlgEquivMatrix R).symm A = hb.endRingEquivMatrix.symm A :=
  (rfl)

/-- An additive functor maps the matrix of an endomorphism entrywise. -/
lemma Bicone.IsBilimit.endRingEquivMatrix_mapEndRingHom {D : Type*} [Category D] [Preadditive D]
    (F : C ⥤ D) [F.Additive] (hb : b.IsBilimit) (hFb : (F.mapBicone b).IsBilimit) (φ : End b.pt) :
    hFb.endRingEquivMatrix (F.mapEndRingHom b.pt φ) =
      (hb.endRingEquivMatrix φ).map (F.mapEndRingHom M) := by
  ext i j
  -- The summands of `F.mapBicone b` are `F.obj M` only by unfolding a composite with a constant
  -- function, so the formula for the entries is applied by unification.
  refine (endRingEquivMatrix_apply_asHom hFb _ i j).trans (Eq.symm ?_)
  simp only [Matrix.map_apply, Functor.mapEndRingHom_apply_asHom, endRingEquivMatrix_apply_asHom]
  exact (F.map_comp _ _).trans (congrArg _ (F.map_comp _ _))

/-- **Matrices and intertwiners.** Let `G` be the sum of copies of `g : M ⟶ N`, from a biproduct of
copies of `M` to a biproduct of copies of `N`. If `g` intertwines the entries of two matrices, then
`G` intertwines the endomorphisms with these matrices. -/
lemma Bicone.IsBilimit.endRingEquivMatrix_symm_asHom_comp {N : C} {b' : Bicone fun _ : J ↦ N}
    (hb : b.IsBilimit) (hb' : b'.IsBilimit) {g : M ⟶ N} {G : b.pt ⟶ b'.pt}
    (hG : ∀ i, b.ι i ≫ G = g ≫ b'.ι i) {A : Matrix J J (End M)} {A' : Matrix J J (End N)}
    (hA : ∀ i j, (A i j).asHom ≫ g = g ≫ (A' i j).asHom) :
    (hb.endRingEquivMatrix.symm A).asHom ≫ G = G ≫ (hb'.endRingEquivMatrix.symm A').asHom := by
  refine hb.isColimit.hom_ext fun ⟨j⟩ ↦ ?_
  simp only [Bicone.toCocone_ι_app, ι_endRingEquivMatrix_symm_apply_asHom_assoc, reassoc_of% hG,
    ι_endRingEquivMatrix_symm_apply_asHom, sum_comp, comp_sum, Category.assoc, hG, reassoc_of% hA]

/-- If the only nonzero entry in the column `q` of `A` is in the row `p`, then the endomorphism with
matrix `A` maps the `q`-th copy of `M` to the `p`-th one, by that entry. -/
@[reassoc]
lemma Bicone.IsBilimit.ι_endRingEquivMatrix_symm_asHom_of_forall_ne (hb : b.IsBilimit)
    {A : Matrix J J (End M)} {p q : J} (hA : ∀ i ≠ p, A i q = 0) :
    b.ι q ≫ (hb.endRingEquivMatrix.symm A).asHom = (A p q).asHom ≫ b.ι p := by
  rw [ι_endRingEquivMatrix_symm_apply_asHom]
  exact Fintype.sum_eq_single p fun i hi ↦ by simp [hA i hi]

/-- If the only nonzero entry in the column `q` of `A` is in the row `p`, then the endomorphism with
matrix `A` induces, on the sums of the copies of `M` other than the `q`-th and the `p`-th one, the
endomorphism whose matrix is `A` without the row `p` and the column `q`. -/
@[reassoc]
lemma Bicone.IsBilimit.endRingEquivMatrix_symm_asHom_comp_sum_succAbove {n : ℕ}
    {b : Bicone fun _ : Fin (n + 1) ↦ M} {b' : Bicone fun _ : Fin n ↦ M} (hb : b.IsBilimit)
    (hb' : b'.IsBilimit) {A : Matrix (Fin (n + 1)) (Fin (n + 1)) (End M)} {p q : Fin (n + 1)}
    (hA : ∀ i, A (p.succAbove i) q = 0) :
    (hb.endRingEquivMatrix.symm A).asHom ≫ (∑ i, b.π (p.succAbove i) ≫ b'.ι i) =
      (∑ i, b.π (q.succAbove i) ≫ b'.ι i) ≫
        (hb'.endRingEquivMatrix.symm (A.submatrix p.succAbove q.succAbove)).asHom := by
  simp only [comp_sum, endRingEquivMatrix_symm_apply_asHom_π_assoc, sum_comp, Category.assoc,
    ι_endRingEquivMatrix_symm_apply_asHom, Fin.sum_univ_succAbove _ q, hA]
  simpa [sum_comp] using Finset.sum_comm

/-- An isomorphism that acts on each copy of `M` by an automorphism `φ i` has the diagonal matrix
with entries `φ i`. -/
lemma Bicone.IsBilimit.mapIso_hom_eq_endRingEquivMatrix_symm_diagonal [DecidableEq J]
    (hb : b.IsBilimit) (φ : J → (M ≅ M)) :
    (hb.mapIso hb φ).hom =
      (hb.endRingEquivMatrix.symm (.diagonal fun i ↦ .of (φ i).hom)).asHom := by
  refine hb.isLimit.hom_ext fun ⟨i⟩ ↦ ?_
  rw [Bicone.toCone_π_app, mapIso_hom_π, endRingEquivMatrix_symm_apply_asHom_π,
    Finset.sum_eq_single i (fun j _ hj ↦ by simp [Matrix.diagonal_apply_ne' _ hj]) (by simp)]
  simp

end Copies

/-! ### Two summands -/

section BinaryBicone

variable {X Y : C} {b : BinaryBicone X Y}

/-- An endomorphism of the cone point of a bilimit binary bicone whose two summands admit only
zero morphisms between them, in either direction, is the sum of its diagonal components. -/
lemma BinaryBicone.IsBilimit.eq_add_diagonal (hb : b.IsBilimit)
    (hXY : Subsingleton (X ⟶ Y)) (hYX : Subsingleton (Y ⟶ X)) (φ : b.pt ⟶ b.pt) :
    φ = b.fst ≫ (b.inl ≫ φ ≫ b.fst) ≫ b.inl + b.snd ≫ (b.inr ≫ φ ≫ b.snd) ≫ b.inr := by
  conv_lhs => rw [← Category.id_comp φ, ← Category.comp_id φ, ← IsBilimit.binary_total hb]
  simp [reassoc_of% Subsingleton.elim (b.inl ≫ φ ≫ b.snd) 0,
    reassoc_of% Subsingleton.elim (b.inr ≫ φ ≫ b.fst) 0]

/-- The diagonal action on a biproduct: a pair of endomorphisms of the two summands gives the
endomorphism of the cone point which acts by them on the summands. -/
noncomputable def BinaryBicone.IsBilimit.endProdRingHom (hb : b.IsBilimit) :
    End X × End Y →+* End b.pt where
  toFun ψ := .of (b.fst ≫ ψ.1.asHom ≫ b.inl + b.snd ≫ ψ.2.asHom ≫ b.inr)
  map_one' := End.ext <| by simpa using IsBilimit.binary_total hb
  map_mul' φ ψ := End.ext <| by simp [add_comp, comp_add]
  map_zero' := End.ext <| by simp
  map_add' φ ψ := End.ext <| by simp [add_comp, comp_add, add_add_add_comm]

lemma BinaryBicone.IsBilimit.endProdRingHom_apply_asHom (hb : b.IsBilimit) (ψ : End X × End Y) :
    (hb.endProdRingHom ψ).asHom = b.fst ≫ ψ.1.asHom ≫ b.inl + b.snd ≫ ψ.2.asHom ≫ b.inr :=
  (rfl)

/-- The diagonal action acts on the first component by the first endomorphism. -/
@[reassoc (attr := simp)]
lemma BinaryBicone.IsBilimit.endProdRingHom_apply_asHom_fst (hb : b.IsBilimit)
    (ψ : End X × End Y) : (hb.endProdRingHom ψ).asHom ≫ b.fst = b.fst ≫ ψ.1.asHom := by
  simp [endProdRingHom_apply_asHom, add_comp]

/-- The diagonal action acts on the second component by the second endomorphism. -/
@[reassoc (attr := simp)]
lemma BinaryBicone.IsBilimit.endProdRingHom_apply_asHom_snd (hb : b.IsBilimit)
    (ψ : End X × End Y) : (hb.endProdRingHom ψ).asHom ≫ b.snd = b.snd ≫ ψ.2.asHom := by
  simp [endProdRingHom_apply_asHom, add_comp]

/-- The endomorphism ring of the cone point of a bilimit binary bicone is the product of the
endomorphism rings of the two summands, provided every morphism between the two summands, in
either direction, is zero: the hom-sets `X ⟶ Y` and `Y ⟶ X` are subsingletons, which is
`CategoryTheory.HomOrthogonal` for the pair of summands. An endomorphism `φ` corresponds to its
diagonal components `b.inl ≫ φ ≫ b.fst` and `b.inr ≫ φ ≫ b.snd`. -/
noncomputable def BinaryBicone.IsBilimit.endRingEquivProd (hb : b.IsBilimit)
    (hXY : Subsingleton (X ⟶ Y)) (hYX : Subsingleton (Y ⟶ X)) :
    End b.pt ≃+* End X × End Y where
  toFun φ := (.of (b.inl ≫ φ.asHom ≫ b.fst), .of (b.inr ≫ φ.asHom ≫ b.snd))
  invFun ψ := .of (b.fst ≫ ψ.1.asHom ≫ b.inl + b.snd ≫ ψ.2.asHom ≫ b.inr)
  left_inv φ := by
    ext
    exact (hb.eq_add_diagonal hXY hYX φ.asHom).symm
  right_inv ψ := by
    ext <;> simp
  map_mul' φ ψ := by
    ext
    · simp only [End.mul_asHom, Prod.fst_mul, Category.assoc]
      conv_lhs => rw [← Category.id_comp (φ.asHom ≫ b.fst), ← IsBilimit.binary_total hb]
      simp [reassoc_of% Subsingleton.elim (b.inl ≫ ψ.asHom ≫ b.snd) 0]
    · simp only [End.mul_asHom, Prod.snd_mul, Category.assoc]
      conv_lhs => rw [← Category.id_comp (φ.asHom ≫ b.snd), ← IsBilimit.binary_total hb]
      simp [reassoc_of% Subsingleton.elim (b.inr ≫ ψ.asHom ≫ b.fst) 0]
  map_add' φ ψ := by
    ext <;> simp

/-- The first component of the image of an endomorphism under
`CategoryTheory.Limits.BinaryBicone.IsBilimit.endRingEquivProd` is its diagonal component at the
first summand. -/
@[simp]
lemma BinaryBicone.IsBilimit.endRingEquivProd_apply_fst_asHom (hb : b.IsBilimit)
    (hXY : Subsingleton (X ⟶ Y)) (hYX : Subsingleton (Y ⟶ X)) (φ : End b.pt) :
    (hb.endRingEquivProd hXY hYX φ).1.asHom = b.inl ≫ φ.asHom ≫ b.fst :=
  (rfl)

/-- The second component of the image of an endomorphism under
`CategoryTheory.Limits.BinaryBicone.IsBilimit.endRingEquivProd` is its diagonal component at the
second summand. -/
@[simp]
lemma BinaryBicone.IsBilimit.endRingEquivProd_apply_snd_asHom (hb : b.IsBilimit)
    (hXY : Subsingleton (X ⟶ Y)) (hYX : Subsingleton (Y ⟶ X)) (φ : End b.pt) :
    (hb.endRingEquivProd hXY hYX φ).2.asHom = b.inr ≫ φ.asHom ≫ b.snd :=
  (rfl)

/-- The endomorphism of the cone point with given diagonal components is the sum of the composites
of the projections, the components and the inclusions. -/
@[simp]
lemma BinaryBicone.IsBilimit.endRingEquivProd_symm_apply_asHom (hb : b.IsBilimit)
    (hXY : Subsingleton (X ⟶ Y)) (hYX : Subsingleton (Y ⟶ X)) (ψ : End X × End Y) :
    ((hb.endRingEquivProd hXY hYX).symm ψ).asHom =
      b.fst ≫ ψ.1.asHom ≫ b.inl + b.snd ≫ ψ.2.asHom ≫ b.inr :=
  (rfl)

/-- In an `R`-linear category, the endomorphism algebra of the cone point of a bilimit binary
bicone is the product of the endomorphism algebras of the two summands, provided the hom-sets
between the two summands, in either direction, are subsingletons. -/
noncomputable def BinaryBicone.IsBilimit.endAlgEquivProd (R : Type*) [CommSemiring R]
    [Linear R C] (hb : b.IsBilimit) (hXY : Subsingleton (X ⟶ Y)) (hYX : Subsingleton (Y ⟶ X)) :
    End b.pt ≃ₐ[R] End X × End Y :=
  AlgEquiv.ofCommutes (hb.endRingEquivProd hXY hYX) fun r ↦ by
    ext <;> simp [Algebra.algebraMap_eq_smul_one]

/-- The algebra isomorphism `CategoryTheory.Limits.BinaryBicone.IsBilimit.endAlgEquivProd` has
the underlying function of the ring isomorphism
`CategoryTheory.Limits.BinaryBicone.IsBilimit.endRingEquivProd`. -/
@[simp]
lemma BinaryBicone.IsBilimit.endAlgEquivProd_apply (R : Type*) [CommSemiring R] [Linear R C]
    (hb : b.IsBilimit) (hXY : Subsingleton (X ⟶ Y)) (hYX : Subsingleton (Y ⟶ X)) (φ : End b.pt) :
    hb.endAlgEquivProd R hXY hYX φ = hb.endRingEquivProd hXY hYX φ :=
  (rfl)

/-- The inverse of the algebra isomorphism
`CategoryTheory.Limits.BinaryBicone.IsBilimit.endAlgEquivProd` is the inverse of the ring
isomorphism `CategoryTheory.Limits.BinaryBicone.IsBilimit.endRingEquivProd`. -/
@[simp]
lemma BinaryBicone.IsBilimit.endAlgEquivProd_symm_apply (R : Type*) [CommSemiring R]
    [Linear R C] (hb : b.IsBilimit) (hXY : Subsingleton (X ⟶ Y)) (hYX : Subsingleton (Y ⟶ X))
    (ψ : End X × End Y) :
    (hb.endAlgEquivProd R hXY hYX).symm ψ = (hb.endRingEquivProd hXY hYX).symm ψ :=
  (rfl)

end BinaryBicone

end CategoryTheory.Limits
