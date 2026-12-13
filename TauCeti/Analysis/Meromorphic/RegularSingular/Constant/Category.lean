/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Transfer
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.Data.Matrix.PEquiv
public import TauCeti.Analysis.Meromorphic.ConstantSystem
public import TauCeti.Analysis.Meromorphic.RegularSingular.Category
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Ring.Finite
import TauCeti.Analysis.Meromorphic.RegularSingular.Constant.Reduction

/-!
# The category of constant q-difference systems

For a complex unit `q`, constant `q`-difference systems `C ∈ GLₙ(ℂ)` form a preadditive category
`ConstantDifferenceSystem q` whose morphisms are finitely supported Laurent matrix families
`F : ℤ →₀ Matrix m n ℂ` satisfying `q ^ k • (F k * C) = D * F k` in every degree `k : ℤ`,
composed by Laurent convolution.

Evaluating Laurent sums embeds `ConstantDifferenceSystem q` additively and faithfully into
regular singular `q`-difference modules `(isRegularSingular q).FullSubcategory`. For infinite-order
`q` (in particular whenever `‖q‖ < 1`) this functor is full by Laurent coefficient comparison
(`TauCeti.meromorphicGerms.horizontalLaurentEquiv`), and for `‖q‖ < 1` it is essentially
surjective by constant reduction, giving an equivalence of categories. Transferring along this
equivalence endows `ConstantDifferenceSystem q` with an abelian structure and an exact
equivalence (while the symmetric monoidal structure via Kronecker products is developed in
`TauCeti.Analysis.Meromorphic.RegularSingular.Constant.Monoidal`).

## Main declarations

* `TauCeti.ConstantDifferenceSystem`: constant `q`-difference systems with finite-Laurent
  intertwiners as morphisms.
* `TauCeti.ConstantDifferenceSystem.toRegularSingular`: the realization functor into regular
  singular `q`-difference modules, additive, faithful, full for infinite-order `q`, and
  an equivalence for `‖q‖ < 1`.
* `TauCeti.ConstantDifferenceSystem.equivalence`, `TauCeti.ConstantDifferenceSystem.abelian`:
  the transferred equivalence and abelian structure for `‖q‖ < 1`.

## References

* J. Sauloy, *Galois theory of fuchsian q-difference equations*, Ann. Sci. Éc. Norm. Sup.
  **36** (2003), 925–968, Proposition 2.1.2.2 (the category of constant systems with Laurent
  polynomial morphisms and its equivalence with regular singular modules) and Lemma 2.1.3.2
  (Laurent coefficient comparison of horizontal morphisms).
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Module Matrix
open TauCeti.FrobeniusModuleCat
open scoped ModuleCat.Algebra

namespace TauCeti

open holomorphicStructureSheaf meromorphicGerms

/-- A constant `q`-difference system `C ∈ GLₙ(ℂ)` as an object of the constant category. -/
@[ext] structure ConstantDifferenceSystem (q : ℂˣ) where
  /-- The dimension of the constant system. -/
  size : ℕ
  /-- The invertible constant coefficient matrix. -/
  matrix : GL (Fin size) ℂ

namespace ConstantDifferenceSystem

section Category

variable {q : ℂˣ}

/-- Morphisms between constant `q`-difference systems are finitely supported Laurent families of
matrices satisfying `q ^ k • (F k * A) = B * F k` in every degree `k : ℤ`. -/
abbrev Hom (A B : ConstantDifferenceSystem q) :=
  ↥(horizontalLaurentSubmodule q A.matrix.val B.matrix.val)

instance : Category (ConstantDifferenceSystem q) where
  Hom := Hom
  id A := ⟨Finsupp.single 0 1, by
    rw [mem_horizontalLaurentSubmodule]
    intro k
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · simp [hk]⟩
  comp f g :=
    ⟨g.val.laurentMul f.val, laurentMul_mem_horizontalLaurentSubmodule g.property f.property⟩
  id_comp f := Subtype.ext (Finsupp.laurentMul_single_zero_one f.val)
  comp_id f := Subtype.ext (Finsupp.single_zero_one_laurentMul f.val)
  assoc _ _ _ := Subtype.ext (Finsupp.laurentMul_assoc _ _ _).symm

/-- Construct a morphism of constant systems from a finitely supported Laurent family. -/
def homMk {A B : ConstantDifferenceSystem q}
    (F : ℤ →₀ Matrix (Fin B.size) (Fin A.size) ℂ)
    (hF : ∀ k : ℤ, (q : ℂ) ^ k • (F k * A.matrix.val) = B.matrix.val * F k) : A ⟶ B :=
  ⟨F, (mem_horizontalLaurentSubmodule q A.matrix.val B.matrix.val F).mpr hF⟩

@[simp] theorem homMk_val {A B : ConstantDifferenceSystem q}
    (F : ℤ →₀ Matrix (Fin B.size) (Fin A.size) ℂ) (hF) :
    (homMk (A := A) (B := B) F hF).val = F := (rfl)

/-- Two morphisms of constant systems agree if their underlying Laurent families agree. -/
@[ext] theorem hom_ext {A B : ConstantDifferenceSystem q} {f g : A ⟶ B}
    (h : f.val = g.val) : f = g := Subtype.ext h

@[simp] theorem id_val (A : ConstantDifferenceSystem q) :
    (𝟙 A : A ⟶ A).val = Finsupp.single 0 1 := (rfl)

@[simp] theorem comp_val_apply {A B C : ConstantDifferenceSystem q} (f : A ⟶ B) (g : B ⟶ C)
    (k : ℤ) : (f ≫ g).val k = ∑ i ∈ g.val.support, g.val i * f.val (k - i) :=
  Finsupp.laurentMul_apply g.val f.val k

/-- The Laurent sum of the identity morphism is the identity matrix. -/
theorem matrixOfLaurentCoeffs_id (A : ConstantDifferenceSystem q) :
    matrixOfLaurentCoeffs (𝟙 A : A ⟶ A).val = 1 := by
  simp [matrixOfLaurentCoeffs_single, Matrix.map_one _ (map_zero _) (map_one _)]

/-- The Laurent sum of a composite is the product of the Laurent sums in reverse order. -/
theorem matrixOfLaurentCoeffs_comp {A B C : ConstantDifferenceSystem q}
    (f : A ⟶ B) (g : B ⟶ C) :
    matrixOfLaurentCoeffs (f ≫ g).val =
      matrixOfLaurentCoeffs g.val * matrixOfLaurentCoeffs f.val :=
  matrixOfLaurentCoeffs_laurentMul g.val f.val

instance : Preadditive (ConstantDifferenceSystem q) where
  homGroup P Q := inferInstanceAs (AddCommGroup (Hom P Q))
  add_comp _ _ _ f g h := hom_ext (Finsupp.laurentMul_add h.val f.val g.val)
  comp_add _ _ _ f g h := hom_ext (Finsupp.add_laurentMul g.val h.val f.val)

@[simp] theorem zero_val (A B : ConstantDifferenceSystem q) : (0 : A ⟶ B).val = 0 := by
  exact Submodule.coe_zero

@[simp] theorem add_val {A B : ConstantDifferenceSystem q} (f g : A ⟶ B) :
    (f + g).val = f.val + g.val := by
  exact Submodule.coe_add f g

@[simp] theorem neg_val {A B : ConstantDifferenceSystem q} (f : A ⟶ B) :
    (-f).val = -f.val := by
  exact Submodule.coe_neg (horizontalLaurentSubmodule q A.matrix.val B.matrix.val) f

/-- Lift a constant intertwining matrix `X * A = B * X` to a degree-`0` morphism. -/
def ofConstantHom {A B : ConstantDifferenceSystem q}
    (X : Matrix (Fin B.size) (Fin A.size) ℂ) (hX : X * A.matrix.val = B.matrix.val * X) :
    A ⟶ B :=
  homMk (Finsupp.single 0 X) fun k ↦ by
    rcases eq_or_ne k 0 with rfl | hk
    · simp [hX]
    · simp [hk]

@[simp] theorem ofConstantHom_val {A B : ConstantDifferenceSystem q}
    (X : Matrix (Fin B.size) (Fin A.size) ℂ) (hX : X * A.matrix.val = B.matrix.val * X) :
    (ofConstantHom X hX).val = Finsupp.single 0 X := (rfl)

@[simp] theorem ofConstantHom_id (A : ConstantDifferenceSystem q) :
    ofConstantHom (1 : Matrix (Fin A.size) (Fin A.size) ℂ) (by simp) = 𝟙 A :=
  hom_ext rfl

@[simp] theorem ofConstantHom_comp {A B C : ConstantDifferenceSystem q}
    (X : Matrix (Fin B.size) (Fin A.size) ℂ) (hX : X * A.matrix.val = B.matrix.val * X)
    (Y : Matrix (Fin C.size) (Fin B.size) ℂ) (hY : Y * B.matrix.val = C.matrix.val * Y) :
    ofConstantHom X hX ≫ ofConstantHom Y hY =
      ofConstantHom (Y * X)
        (by rw [Matrix.mul_assoc, hX, ← Matrix.mul_assoc, hY, Matrix.mul_assoc]) := by
  apply hom_ext
  apply matrixOfLaurentCoeffs_injective
  rw [matrixOfLaurentCoeffs_comp]
  simp [ofConstantHom, matrixOfLaurentCoeffs_single, Matrix.map_mul]

/-- An equivalence of index sets reindexing `A` into `B` induces a degree-`0` isomorphism `A ≅ B`
whose coefficient is the permutation matrix `e.symm.toPEquiv.toMatrix`. -/
def reindexIso {A B : ConstantDifferenceSystem q} (e : Fin A.size ≃ Fin B.size)
    (h : B.matrix.val = A.matrix.val.reindex e e) : A ≅ B where
  hom := ofConstantHom e.symm.toPEquiv.toMatrix (by
    rw [h, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv, reindex_apply,
      submatrix_submatrix]
    simp)
  inv := ofConstantHom e.toPEquiv.toMatrix (by
    rw [h, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv, reindex_apply,
      submatrix_submatrix]
    simp)
  hom_inv_id := by
    rw [ofConstantHom_comp, ← ofConstantHom_id]
    congr 1
    rw [← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_trans, Equiv.self_trans_symm,
      Equiv.toPEquiv_refl, PEquiv.toMatrix_refl]
  inv_hom_id := by
    rw [ofConstantHom_comp, ← ofConstantHom_id]
    congr 1
    rw [← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_trans, Equiv.symm_trans_self,
      Equiv.toPEquiv_refl, PEquiv.toMatrix_refl]

/-- The underlying Laurent family of `(reindexIso e h).hom` is concentrated in degree `0` with
coefficient the permutation matrix `e.symm.toPEquiv.toMatrix`. -/
@[simp] theorem reindexIso_hom_val {A B : ConstantDifferenceSystem q}
    (e : Fin A.size ≃ Fin B.size) (h : B.matrix.val = A.matrix.val.reindex e e) :
    (reindexIso e h).hom.val = Finsupp.single 0 e.symm.toPEquiv.toMatrix := (rfl)

/-- The underlying Laurent family of `(reindexIso e h).inv` is concentrated in degree `0` with
coefficient the inverse permutation matrix `e.toPEquiv.toMatrix`. -/
@[simp] theorem reindexIso_inv_val {A B : ConstantDifferenceSystem q}
    (e : Fin A.size ≃ Fin B.size) (h : B.matrix.val = A.matrix.val.reindex e e) :
    (reindexIso e h).inv.val = Finsupp.single 0 e.toPEquiv.toMatrix := (rfl)

end Category

section ToRegularSingular

/-- Realize a morphism of constant systems as a morphism of the associated matrix difference
systems. -/
noncomputable def toMatrixSystemHom {q : ℂˣ} {A B : ConstantDifferenceSystem q}
    (f : A ⟶ B) :
    MatrixDifferenceSystem.ofConstant q A.matrix ⟶
      MatrixDifferenceSystem.ofConstant q B.matrix :=
  -- The sizes of `ofConstant q A.matrix` and `ofConstant q B.matrix` are `A.size` and `B.size`
  -- by definition (`ofConstant_size`), so the Laurent sum is a matrix between their index types.
  MatrixDifferenceSystem.homMk (matrixOfLaurentCoeffs f.val) <|
    (horizontal_iff_forall_meromorphicLaurentCoeff q A.matrix.val B.matrix.val
      (matrixOfLaurentCoeffs f.val)).mpr fun k ↦ by
        rw [meromorphicLaurentCoeff_matrixOfLaurentCoeffs]
        exact (mem_horizontalLaurentSubmodule q A.matrix.val B.matrix.val f.val).mp f.property k

/-- The matrix of `toMatrixSystemHom f` is the Laurent sum of the family of `f`. -/
@[simp] theorem toMatrixSystemHom_val {q : ℂˣ} {A B : ConstantDifferenceSystem q} (f : A ⟶ B) :
    (toMatrixSystemHom f).val = matrixOfLaurentCoeffs f.val := by
  dsimp only [toMatrixSystemHom]
  exact MatrixDifferenceSystem.homMk_val _ _

/-- Realization of morphisms preserves identities. -/
@[simp] theorem toMatrixSystemHom_id {q : ℂˣ} (A : ConstantDifferenceSystem q) :
    toMatrixSystemHom (𝟙 A) = 𝟙 _ := by
  apply MatrixDifferenceSystem.hom_ext
  rw [toMatrixSystemHom_val, MatrixDifferenceSystem.id_val]
  exact matrixOfLaurentCoeffs_id A

/-- Realization of morphisms preserves composition. -/
@[simp] theorem toMatrixSystemHom_comp {q : ℂˣ} {A B C : ConstantDifferenceSystem q}
    (f : A ⟶ B) (g : B ⟶ C) :
    toMatrixSystemHom (f ≫ g) = toMatrixSystemHom f ≫ toMatrixSystemHom g := by
  apply MatrixDifferenceSystem.hom_ext
  rw [MatrixDifferenceSystem.comp_val, toMatrixSystemHom_val, toMatrixSystemHom_val,
    toMatrixSystemHom_val]
  exact matrixOfLaurentCoeffs_comp f g

/-- Realize a constant `q`-difference system as a regular singular `q`-difference module.
The body is exposed so that the carrier of `((toRegularSingular q).obj A).obj` is
definitionally `Fin A.size → meromorphicGerms ℂ 0`, as used by `toRegularSingular_map_apply`
and the monoidal comparison lemmas. -/
@[expose] def toRegularSingular (q : ℂˣ) :
    ConstantDifferenceSystem q ⥤ (isRegularSingular q).FullSubcategory where
  obj A := ⟨(MatrixDifferenceSystem.ofConstant q A.matrix).toFrobeniusModule,
    isRegularSingular_iff.mpr (MatrixDifferenceSystem.isRegularSingular_ofConstant q A.matrix)⟩
  map {A B} f :=
    ObjectProperty.homMk ((MatrixDifferenceSystem.realization _).map (toMatrixSystemHom f))
  map_id A := by
    apply ObjectProperty.hom_ext
    rw [toMatrixSystemHom_id]
    exact (MatrixDifferenceSystem.realization _).map_id _
  map_comp f g := by
    apply ObjectProperty.hom_ext
    rw [toMatrixSystemHom_comp]
    exact (MatrixDifferenceSystem.realization _).map_comp _ _

/-- The underlying regular singular `q`-difference module of `(toRegularSingular q).obj A` is
the realization of the constant matrix system `ofConstant q A.matrix`. -/
@[simp] theorem toRegularSingular_obj_obj (q : ℂˣ) (A : ConstantDifferenceSystem q) :
    ((toRegularSingular q).obj A).obj =
      (MatrixDifferenceSystem.ofConstant q A.matrix).toFrobeniusModule := (rfl)

/-- The underlying morphism in `FrobeniusModuleCat` of `(toRegularSingular q).map f` is the
realization of `toMatrixSystemHom f`. -/
@[simp] theorem toRegularSingular_map_hom {q : ℂˣ} {A B : ConstantDifferenceSystem q}
    (f : A ⟶ B) :
    ((toRegularSingular q).map f).hom =
      (MatrixDifferenceSystem.realization
        (meromorphicGerms.rescale q).toRingEquiv.toRingHom).map (toMatrixSystemHom f) :=
  (rfl)

/-- Evaluating the realization of a morphism `u : A ⟶ B` on a vector `v` gives multiplication by
`matrixOfLaurentCoeffs u.val`. -/
theorem toRegularSingular_map_apply {q : ℂˣ} {A B : ConstantDifferenceSystem q}
    (u : A ⟶ B) (v : Fin A.size → meromorphicGerms ℂ 0) (i : Fin B.size) :
    (((toRegularSingular q).map u).hom.hom.f.hom v : Fin B.size → meromorphicGerms ℂ 0) i =
      ((matrixOfLaurentCoeffs u.val).mulVec v) i := by
  have h1 : (((toRegularSingular q).map u).hom.hom.f.hom v : Fin B.size → meromorphicGerms ℂ 0) i =
      ((toMatrixSystemHom u).val.mulVec v) i := by
    have h0 : ((toRegularSingular q).map u).hom.hom.f.hom v =
        ((MatrixDifferenceSystem.realization _).map (toMatrixSystemHom u)).hom.f.hom v :=
      congrArg (fun φ ↦ φ.hom.f.hom v) (toRegularSingular_map_hom u)
    rw [congrFun h0 i, MatrixDifferenceSystem.realization_map_hom_f_hom]
    exact congrFun (Matrix.mulVecLin_apply (toMatrixSystemHom u).val v) i
  rw [h1]
  have hv : (toMatrixSystemHom u).val = matrixOfLaurentCoeffs u.val := toMatrixSystemHom_val u
  exact congrFun (congrArg (fun M : Matrix (Fin B.size) (Fin A.size) (meromorphicGerms ℂ 0) ↦
    M.mulVec v) hv) i

instance (q : ℂˣ) : (toRegularSingular q).Additive where
  map_add {A B f g} := by
    apply ObjectProperty.hom_ext
    apply FrobeniusModuleCat.hom_ext
    apply ModuleCat.hom_injective
    refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
    let v' : Fin A.size → meromorphicGerms ℂ 0 := v
    let i' : Fin B.size := i
    have hv : matrixOfLaurentCoeffs (f + g).val =
        matrixOfLaurentCoeffs f.val + matrixOfLaurentCoeffs g.val :=
      map_add _ _ _
    -- The carriers of realized constant systems are `Fin _ → ℂ({z})`, and the sum of morphisms
    -- of `FrobeniusModuleCat` evaluates pointwise; `change` states the goal in these terms.
    change (((toRegularSingular q).map (f + g)).hom.hom.f.hom v' :
        Fin B.size → meromorphicGerms ℂ 0) i' =
      (((toRegularSingular q).map f).hom.hom.f.hom v' :
          Fin B.size → meromorphicGerms ℂ 0) i' +
        (((toRegularSingular q).map g).hom.hom.f.hom v' :
          Fin B.size → meromorphicGerms ℂ 0) i'
    rw [toRegularSingular_map_apply (f + g) v' i', toRegularSingular_map_apply f v' i',
      toRegularSingular_map_apply g v' i', hv, Matrix.add_mulVec, Pi.add_apply]

instance (q : ℂˣ) : (toRegularSingular q).Faithful where
  map_injective {A B f g} h := by
    apply hom_ext
    apply matrixOfLaurentCoeffs_injective
    have h' := congrArg (fun x ↦ x.hom) h
    have h'' := (MatrixDifferenceSystem.realization
      (meromorphicGerms.rescale q).toRingEquiv.toRingHom).map_injective h'
    exact (toMatrixSystemHom_val f).symm.trans ((congrArg Subtype.val h'').trans
      (toMatrixSystemHom_val g))

/-- For an infinite-order dilation `q`, `toRegularSingular q` is full. -/
theorem full_toRegularSingular {q : ℂˣ} (hq : ¬ IsOfFinOrder q) :
    (toRegularSingular q).Full where
  map_surjective {A B} f := by
    let R := MatrixDifferenceSystem.realization
      (meromorphicGerms.rescale q).toRingEquiv.toRingHom
    let g := R.preimage f.hom
    have hg : R.map g = f.hom := R.map_preimage f.hom
    let H : horizontalSubmodule q A.matrix.val B.matrix.val :=
      ⟨g.val, (mem_horizontalSubmodule q A.matrix.val B.matrix.val g.val).mpr g.property⟩
    let F := (horizontalLaurentEquiv q hq A.matrix.val A.matrix.isUnit B.matrix.val) H
    refine ⟨F, ?_⟩
    apply ObjectProperty.hom_ext
    have hmat : matrixOfLaurentCoeffs F.val = g.val := by
      rw [← horizontalLaurentEquiv_symm_val q hq A.matrix.val A.matrix.isUnit B.matrix.val F]
      exact congrArg Subtype.val
        ((horizontalLaurentEquiv q hq A.matrix.val A.matrix.isUnit B.matrix.val).left_inv H)
    have hsys : toMatrixSystemHom F = g :=
      MatrixDifferenceSystem.hom_ext ((toMatrixSystemHom_val F).trans hmat)
    exact (congrArg R.map hsys).trans hg

/-- For `‖q‖ < 1`, `toRegularSingular q` is essentially surjective. -/
theorem essSurj_toRegularSingular {q : ℂˣ} (hq : ‖(q : ℂ)‖ < 1) :
    (toRegularSingular q).EssSurj where
  mem_essImage M := by
    obtain ⟨n, C, -, ⟨e⟩⟩ := FrobeniusModuleCat.exists_iso_ofConstant_of_isRegularSingular hq
      (isRegularSingular_iff.mp M.property)
    exact ⟨⟨n, C⟩, ⟨ObjectProperty.isoMk _ e.symm⟩⟩

end ToRegularSingular

section Equivalence

/-- For `‖q‖ < 1`, realization of constant `q`-difference systems is an equivalence with regular
singular `q`-difference modules. -/
theorem isEquivalence_toRegularSingular {q : ℂˣ} (hq : ‖(q : ℂ)‖ < 1) :
    (toRegularSingular q).IsEquivalence :=
  @Functor.IsEquivalence.mk _ _ _ _ (toRegularSingular q)
    inferInstance
    (full_toRegularSingular fun h ↦ hq.ne (Units.isOfFinOrder_val.mpr h).norm_eq_one)
    (essSurj_toRegularSingular hq)

/-- The equivalence between constant `q`-difference systems and regular singular `q`-difference
modules when `‖q‖ < 1`. -/
def equivalence {q : ℂˣ} (hq : ‖(q : ℂ)‖ < 1) :
    ConstantDifferenceSystem q ≌ (isRegularSingular q).FullSubcategory :=
  letI := isEquivalence_toRegularSingular hq
  (toRegularSingular q).asEquivalence

/-- The forward functor of the equivalence realizes constant `q`-difference systems. -/
@[simp] theorem equivalence_functor {q : ℂˣ} (hq : ‖(q : ℂ)‖ < 1) :
    (equivalence hq).functor = toRegularSingular q := (rfl)

/-- The abelian category structure on `ConstantDifferenceSystem q` transferred from regular
singular `q`-difference modules when `‖q‖ < 1`. -/
@[expose, instance_reducible]
def abelian {q : ℂˣ} (hq : ‖(q : ℂ)‖ < 1) : Abelian (ConstantDifferenceSystem q) :=
  letI := isEquivalence_toRegularSingular hq
  letI : HasFiniteProducts (ConstantDifferenceSystem q) :=
    ⟨fun _ ↦ Adjunction.hasLimitsOfShape_of_equivalence (toRegularSingular q)⟩
  abelianOfEquivalence (toRegularSingular q)

/-- A short complex of constant `q`-difference systems is short exact precisely when its image in
regular singular `q`-difference modules is short exact. -/
theorem shortExact_map_toRegularSingular_iff {q : ℂˣ} (hq : ‖(q : ℂ)‖ < 1)
    (S : ShortComplex (ConstantDifferenceSystem q)) :
    letI := abelian hq
    (S.map (toRegularSingular q)).ShortExact ↔ S.ShortExact :=
  letI := abelian hq
  letI := isEquivalence_toRegularSingular hq
  ShortExact.shortExact_map_iff (toRegularSingular q)

/-- A short complex of regular singular `q`-difference modules is short exact precisely when its
image under the quasi-inverse to constant systems is short exact. -/
theorem shortExact_map_equivalence_inverse_iff {q : ℂˣ} (hq : ‖(q : ℂ)‖ < 1)
    (S : ShortComplex (isRegularSingular q).FullSubcategory) :
    letI := abelian hq
    (S.map (equivalence hq).inverse).ShortExact ↔ S.ShortExact :=
  letI := abelian hq
  letI := isEquivalence_toRegularSingular hq
  ShortExact.shortExact_map_iff (equivalence hq).inverse

end Equivalence

end ConstantDifferenceSystem

end TauCeti
