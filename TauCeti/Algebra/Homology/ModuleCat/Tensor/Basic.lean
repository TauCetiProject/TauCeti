/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided
public import Mathlib.RingTheory.Regular.IsSMulRegular
public import TauCeti.Algebra.Category.ModuleCat.Monoidal.Unit
public import TauCeti.Algebra.Homology.Monoidal.Summand
public import TauCeti.Algebra.Homology.Monoidal.Tensor.Differential
public import TauCeti.Algebra.Homology.Monoidal.Tensor.Symmetry
import TauCeti.Algebra.Homology.ModuleCat.Single

/-!
# Morphisms of complexes of modules on pure tensors

For homological complexes of modules over a commutative ring, this file computes the structure
maps of the tensor product on a pure tensor `x ⊗ₜ y` in a homogeneous summand `K.X p ⊗ L.X q`. They
are the elementwise forms of the summand lemmas of
`TauCeti/Algebra/Homology/Monoidal/Summand.lean`, `TauCeti/Algebra/Homology/Monoidal/Tensor/`
`Differential.lean` and `TauCeti/Algebra/Homology/Monoidal/Tensor/Symmetry.lean`, which hold in any
preadditive monoidal category. The tensor product of two morphisms and the whiskerings send a pure
tensor to the pure tensor of the images. The differential satisfies the Leibniz rule with the tensor
signs of the complex shape. The signed interchange sends `x ⊗ y` to `σ p q • y ⊗ x`. On the summands
`R ⊗ K.X j` of `𝟙_ _ ⊗ K` and `K.X j ⊗ R` of `K ⊗ 𝟙_ _`, the left and right unitors are the scalar
multiplication, and the associator
regroups `(x ⊗ y) ⊗ z` as `x ⊗ (y ⊗ z)` with no sign. Morphisms out of a term of the tensor product
are determined by their values on such pure tensors.

## Main results

* `TauCeti.tensorRight_mapHomologicalComplex_map_f_tmul` and
  `TauCeti.mapHomologicalComplex_tensorRight_app_f_tmul`: termwise tensoring of a complex
  with a module acts on the first and second factors respectively.

* `HomologicalComplex.ι_tensorHom_apply`: the tensor product of two morphisms of complexes of
  modules on a pure tensor in a homogeneous summand.
* `HomologicalComplex.d_ιTensorObj_tmul`: the Leibniz rule for the differential of the tensor
  product on pure tensors.
* `HomologicalComplex.d_ιTensorObj_tmul_of_d_left_eq_zero` and
  `HomologicalComplex.d_ιTensorObj_tmul_of_d_right_eq_zero`: the Leibniz rule when one factor is a
  cycle, with no condition on its degree.
* `HomologicalComplex.tensorObj_X_hom_ext`: morphisms out of a term of the tensor product agree
  once they agree on pure tensors in every homogeneous summand.
* `HomologicalComplex.tensorBraiding_hom_f_ιTensorObj_tmul` and
  `HomologicalComplex.tensorBraiding_inv_f_ιTensorObj_tmul`: the signed interchange and its
  inverse on pure tensors.
* `HomologicalComplex.leftUnitor_hom_f_ιTensorObj_tmul`: on the summand `R ⊗ K.X j` of
  `𝟙_ _ ⊗ K`, the left unitor `𝟙_ _ ⊗ K ≅ K` is the scalar multiplication, and
  `HomologicalComplex.leftUnitor_inv_f_apply`: its inverse sends `x` to `1 ⊗ x`.
* `HomologicalComplex.rightUnitor_hom_f_ιTensorObj_tmul` and
  `HomologicalComplex.rightUnitor_inv_f_apply`: the same for the right unitor `K ⊗ 𝟙_ _ ≅ K`.
* `HomologicalComplex.eq_smul_singleObjXSelf_inv_one`: an element of the degree-`0` term of the
  unit complex is a multiple of the element corresponding to `1`.
* `HomologicalComplex.tensorUnit_hom_ext`: morphisms out of the tensor unit agree once they agree
  on `1` in degree zero.
* `HomologicalComplex.whiskerRight_f_ιTensorObj_tmul` and
  `HomologicalComplex.whiskerLeft_f_ιTensorObj_tmul`: the whiskerings on pure tensors.
* `HomologicalComplex.associator_hom_f_ιTensorObj_tmul` and
  `HomologicalComplex.associator_inv_f_ιTensorObj_tmul`: the associator and its inverse on pure
  tensors.
* `HomologicalComplex.tensor_tensor_X_hom_ext`: morphisms out of a term of `(K ⊗ L) ⊗ M` agree
  once they agree on the elements `(x ⊗ y) ⊗ z`.
* `HomologicalComplex.isSMulRegular_tensorObj_X`: multiplication by `f` is injective on the terms
  of `K ⊗ L` if it is injective on every `Kᵖ ⊗ L^q`, in particular if it is on the terms of one
  complex and the terms of the other are flat.
* `HomologicalComplex.isSMulRegular_tensorUnit_X`: the same for the terms of the unit complex.
-/
public section

open CategoryTheory MonoidalCategory

universe v

namespace TauCeti

open scoped TensorProduct

variable {R : Type v} [CommRing R] {N : ModuleCat.{v} R} {ι : Type*} {c : ComplexShape ι}

/-- Tensoring a morphism of complexes on the right acts on the first factor in each degree. -/
lemma tensorRight_mapHomologicalComplex_map_f_tmul {K L : HomologicalComplex (ModuleCat.{v} R) c}
    (N : ModuleCat.{v} R) (f : K ⟶ L) (n : ι) (x : K.X n) (y : N) :
    ((((tensorRight N).mapHomologicalComplex c).map f).f n).hom (x ⊗ₜ[R] y) =
      (f.f n).hom x ⊗ₜ[R] y :=
  ModuleCat.MonoidalCategory.whiskerRight_apply _ _ _ _

/-- A map of coefficient modules acts on the second factor in each degree. -/
lemma mapHomologicalComplex_tensorRight_app_f_tmul {N' : ModuleCat.{v} R} (ψ : N ⟶ N')
    (K : HomologicalComplex (ModuleCat.{v} R) c) (n : ι) (x : K.X n) (y : N) :
    (((NatTrans.mapHomologicalComplex ((curriedTensor _).flip.map ψ) c).app K).f n).hom
        (x ⊗ₜ[R] y) = x ⊗ₜ[R] ψ.hom y :=
  ModuleCat.MonoidalCategory.whiskerLeft_apply _ _ _ _

end TauCeti

namespace HomologicalComplex

variable {R : Type v} [CommRing R]
variable {I : Type*} [AddMonoid I] {c : ComplexShape I} [c.TensorSigns] [DecidableEq I]

/-- The tensor product of two morphisms of homological complexes of modules on a pure tensor in a
homogeneous summand: the tensor product of the components. -/
lemma ι_tensorHom_apply {K₁ K₂ L₁ L₂ : HomologicalComplex (ModuleCat.{v} R) c} (f₁ : K₁ ⟶ L₁)
    (f₂ : K₂ ⟶ L₂) [HasTensor K₁ K₂] [HasTensor L₁ L₂] (i₁ i₂ j : I) (h : i₁ + i₂ = j)
    (a : K₁.X i₁) (b : K₂.X i₂) :
    (tensorHom f₁ f₂).f j ((ιTensorObj K₁ K₂ i₁ i₂ j h).hom (a ⊗ₜ[R] b)) =
      (ιTensorObj L₁ L₂ i₁ i₂ j h).hom (f₁.f i₁ a ⊗ₜ[R] f₂.f i₂ b) :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (ι_tensorHom f₁ f₂ i₁ i₂ j h)) (a ⊗ₜ[R] b)

/-- **The Leibniz rule on pure tensors.** The differential of the tensor product of two complexes
of modules sends `x ⊗ y`, for `x` in `K.X p` and `y` in `L.X q`, to `d x ⊗ y + ε p • x ⊗ d y`,
where `ε` are the tensor signs of the complex shape; for cochain complexes indexed by `ℤ`,
`ε p = (-1)^p`. This is the elementwise form of `HomologicalComplex.ιTensorObj_d_of_rel`. -/
lemma d_ιTensorObj_tmul (K L : HomologicalComplex (ModuleCat.{v} R) c) [HasTensor K L]
    {p q j p' q' j' : I} (hpq : p + q = j) (hp : c.Rel p p') (hq : c.Rel q q')
    (hp' : p' + q = j') (hq' : p + q' = j') (x : K.X p) (y : L.X q) :
    ((tensorObj K L).d j j').hom ((ιTensorObj K L p q j hpq).hom (x ⊗ₜ[R] y)) =
      (ιTensorObj K L p' q j' hp').hom ((K.d p p').hom x ⊗ₜ[R] y) +
        c.ε p • (ιTensorObj K L p q' j' hq').hom (x ⊗ₜ[R] (L.d q q').hom y) := by
  have h := congrArg (fun f => f.hom (x ⊗ₜ[R] y)) (ιTensorObj_d_of_rel K L hpq hp hq hp')
  simpa [ModuleCat.MonoidalCategory.whiskerRight_apply,
    ModuleCat.MonoidalCategory.whiskerLeft_apply] using h

/-- The Leibniz rule when the first factor is a cycle: `d (x ⊗ y) = ε p • x ⊗ d y` if `d x = 0`.
Unlike `HomologicalComplex.d_ιTensorObj_tmul`, this does not require `p` to have a successor. -/
lemma d_ιTensorObj_tmul_of_d_left_eq_zero (K L : HomologicalComplex (ModuleCat.{v} R) c)
    [HasTensor K L] {p q j q' j' : I} (hpq : p + q = j) (hq : c.Rel q q') (hq' : p + q' = j')
    {x : K.X p} (hx : (K.d p (c.next p)).hom x = 0) (y : L.X q) :
    ((tensorObj K L).d j j').hom ((ιTensorObj K L p q j hpq).hom (x ⊗ₜ[R] y)) =
      c.ε p • (ιTensorObj K L p q' j' hq').hom (x ⊗ₜ[R] (L.d q q').hom y) := by
  by_cases hp : c.Rel p (c.next p)
  · have hp' : c.next p + q = j' :=
      (c.next_eq (c.rel_add hp q) (c.add_rel p hq)).trans hq'
    rw [d_ιTensorObj_tmul K L hpq hp hq hp' hq', hx, TensorProduct.zero_tmul, map_zero, zero_add]
  · have h := congrArg (fun f => f.hom (x ⊗ₜ[R] y))
      (ιTensorObj_d_of_not_rel_left K L hpq hp hq hq')
    simpa [ModuleCat.MonoidalCategory.whiskerLeft_apply] using h

/-- The Leibniz rule when the second factor is a cycle: `d (x ⊗ y) = d x ⊗ y` if `d y = 0`.
Unlike `HomologicalComplex.d_ιTensorObj_tmul`, this does not require `q` to have a successor. -/
lemma d_ιTensorObj_tmul_of_d_right_eq_zero (K L : HomologicalComplex (ModuleCat.{v} R) c)
    [HasTensor K L] {p q j p' j' : I} (hpq : p + q = j) (hp : c.Rel p p') (hp' : p' + q = j')
    (x : K.X p) {y : L.X q} (hy : (L.d q (c.next q)).hom y = 0) :
    ((tensorObj K L).d j j').hom ((ιTensorObj K L p q j hpq).hom (x ⊗ₜ[R] y)) =
      (ιTensorObj K L p' q j' hp').hom ((K.d p p').hom x ⊗ₜ[R] y) := by
  by_cases hq : c.Rel q (c.next q)
  · have hq' : p + c.next q = j' :=
      (c.next_eq (c.add_rel p hq) (c.rel_add hp q)).trans hp'
    rw [d_ιTensorObj_tmul K L hpq hp hq hp' hq', hy, TensorProduct.tmul_zero, map_zero, smul_zero,
      add_zero]
  · have h := congrArg (fun f => f.hom (x ⊗ₜ[R] y))
      (ιTensorObj_d_of_not_rel_right K L hpq hp hq hp')
    simpa [ModuleCat.MonoidalCategory.whiskerRight_apply] using h

/-- Morphisms out of the tensor product of two complexes of modules in degree `j` agree once they
agree on the pure tensors `a ⊗ b` of every homogeneous summand `K.X i₁ ⊗ L.X i₂` with
`i₁ + i₂ = j`. -/
lemma tensorObj_X_hom_ext {K L : HomologicalComplex (ModuleCat.{v} R) c} [HasTensor K L] {j : I}
    {Z : ModuleCat.{v} R} {φ ψ : (tensorObj K L).X j ⟶ Z}
    (h : ∀ (i₁ i₂ : I) (hj : i₁ + i₂ = j) (a : K.X i₁) (b : L.X i₂),
      φ.hom ((ιTensorObj K L i₁ i₂ j hj).hom (a ⊗ₜ[R] b)) =
        ψ.hom ((ιTensorObj K L i₁ i₂ j hj).hom (a ⊗ₜ[R] b))) :
    φ = ψ :=
  mapBifunctor.hom_ext fun i₁ i₂ hj ↦ ModuleCat.hom_ext <|
    TensorProduct.ext' fun a b ↦ h i₁ i₂ hj a b

section Braiding

variable [TotalComplexShapeSymmetry c c c]

/-- The signed interchange of homological complexes of modules on a pure tensor in a homogeneous
summand: `x ⊗ y ↦ σ p q • y ⊗ x`, where `σ` is the sign of the `TotalComplexShapeSymmetry`; for
cochain complexes indexed by `ℤ`, `σ p q = (-1)^(p q)`. This is the elementwise form of
`HomologicalComplex.ιTensorObj_tensorBraiding_hom_f`. -/
@[simp]
lemma tensorBraiding_hom_f_ιTensorObj_tmul (K L : HomologicalComplex (ModuleCat.{v} R) c)
    [HasTensor K L] [HasTensor L K] (p q j : I) (h : p + q = j) (x : K.X p) (y : L.X q) :
    ((tensorBraiding K L).hom.f j).hom ((ιTensorObj K L p q j h).hom (x ⊗ₜ y)) =
      c.σ c c p q • (ιTensorObj L K q p j
        (by rw [← h]; exact ComplexShape.π_symm c c c p q)).hom (y ⊗ₜ x) := by
  have hβ := congrArg (fun f => f.hom (x ⊗ₜ y)) (ιTensorObj_tensorBraiding_hom_f K L p q j h)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, Units.smul_def, ModuleCat.hom_zsmul,
    LinearMap.smul_apply, ModuleCat.MonoidalCategory.braiding_hom_apply] at hβ
  rw [hβ, Units.smul_def]

/-- The inverse of the signed interchange of homological complexes of modules on a pure tensor in
a homogeneous summand: `y ⊗ x ↦ σ p q • x ⊗ y`. This is the elementwise form of
`HomologicalComplex.ιTensorObj_tensorBraiding_inv_f`. -/
@[simp]
lemma tensorBraiding_inv_f_ιTensorObj_tmul (K L : HomologicalComplex (ModuleCat.{v} R) c)
    [HasTensor K L] [HasTensor L K] (p q j : I) (h : q + p = j) (x : K.X p) (y : L.X q) :
    ((tensorBraiding K L).inv.f j).hom ((ιTensorObj L K q p j h).hom (y ⊗ₜ x)) =
      c.σ c c p q • (ιTensorObj K L p q j
        (by rw [← h]; exact (ComplexShape.π_symm c c c p q).symm)).hom (x ⊗ₜ y) := by
  have hβ := congrArg (fun f => f.hom (y ⊗ₜ x)) (ιTensorObj_tensorBraiding_inv_f K L p q j h)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, Units.smul_def, ModuleCat.hom_zsmul,
    LinearMap.smul_apply, ModuleCat.MonoidalCategory.braiding_inv_apply] at hβ
  rw [hβ, Units.smul_def]

end Braiding

section Unitor

variable [∀ (X₁ X₂ : GradedObject I (ModuleCat.{v} R)), GradedObject.HasTensor X₁ X₂]
  [∀ (X₁ X₂ X₃ : GradedObject I (ModuleCat.{v} R)), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject I (ModuleCat.{v} R)), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]

open scoped TensorProduct

/-- Every element `u` of the degree-`0` term of the unit complex is `u` times the element
corresponding to `1`, after identifying that term with `R`. -/
lemma eq_smul_singleObjXSelf_inv_one (u : (𝟙_ (HomologicalComplex (ModuleCat.{v} R) c)).X 0) :
    u = (singleObjXSelf c 0 (𝟙_ (ModuleCat.{v} R))).hom.hom u •
      (singleObjXSelf c 0 (𝟙_ (ModuleCat.{v} R))).inv.hom 1 := by
  rw [← map_smul, smul_eq_mul, mul_one]
  exact (Iso.hom_inv_id_apply (singleObjXSelf c 0 (𝟙_ (ModuleCat.{v} R))) u).symm

/-- The inverse of the left unitor of homological complexes of modules sends `x` in `K.X j` to
`1 ⊗ x` in the summand `R ⊗ K.X j` of `𝟙_ _ ⊗ K`, after identifying the degree-`0` term of the unit
complex with `R`. -/
lemma leftUnitor_inv_f_apply (K : HomologicalComplex (ModuleCat.{v} R) c) (j : I) (x : K.X j) :
    ((λ_ K).inv.f j).hom x =
      (ιTensorObj (𝟙_ (HomologicalComplex (ModuleCat.{v} R) c)) K 0 j j (zero_add j)).hom
        ((singleObjXSelf c 0 (𝟙_ (ModuleCat.{v} R))).inv.hom 1 ⊗ₜ x) := by
  rw [leftUnitor_inv_f]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.MonoidalCategory.leftUnitor_inv_apply,
    ModuleCat.MonoidalCategory.whiskerRight_apply]

/-- On the summand `R ⊗ K.X j` of `𝟙_ _ ⊗ K` in degree `j`, the left unitor of homological
complexes of modules is the scalar multiplication, after identifying the degree-`0` term of the
unit complex with `R`. -/
lemma leftUnitor_hom_f_ιTensorObj_tmul (K : HomologicalComplex (ModuleCat.{v} R) c) (j : I)
    (u : (𝟙_ (HomologicalComplex (ModuleCat.{v} R) c)).X 0) (x : K.X j) :
    ((λ_ K).hom.f j).hom
        ((ιTensorObj (𝟙_ (HomologicalComplex (ModuleCat.{v} R) c)) K 0 j j (zero_add j)).hom
          (u ⊗ₜ x)) =
      (singleObjXSelf c 0 (𝟙_ (ModuleCat.{v} R))).hom.hom u • x := by
  conv_lhs => rw [eq_smul_singleObjXSelf_inv_one u, ← TensorProduct.smul_tmul', map_smul,
    map_smul, ← leftUnitor_inv_f_apply]
  exact congrArg _ <| Iso.inv_hom_id_apply (Hom.isoApp (λ_ K) j) x

/-- The inverse of the right unitor of homological complexes of modules sends `x` in `K.X j` to
`x ⊗ 1` in the summand `K.X j ⊗ R` of `K ⊗ 𝟙_ _`, after identifying the degree-`0` term of the unit
complex with `R`. -/
lemma rightUnitor_inv_f_apply (K : HomologicalComplex (ModuleCat.{v} R) c) (j : I) (x : K.X j) :
    ((ρ_ K).inv.f j).hom x =
      (ιTensorObj K (𝟙_ (HomologicalComplex (ModuleCat.{v} R) c)) j 0 j (add_zero j)).hom
        (x ⊗ₜ (singleObjXSelf c 0 (𝟙_ (ModuleCat.{v} R))).inv.hom 1) := by
  rw [rightUnitor_inv_f]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.MonoidalCategory.rightUnitor_inv_apply,
    ModuleCat.MonoidalCategory.whiskerLeft_apply]

/-- On the summand `K.X j ⊗ R` of `K ⊗ 𝟙_ _` in degree `j`, the right unitor of homological
complexes of modules is the scalar multiplication, after identifying the degree-`0` term of the
unit complex with `R`. -/
lemma rightUnitor_hom_f_ιTensorObj_tmul (K : HomologicalComplex (ModuleCat.{v} R) c) (j : I)
    (x : K.X j) (u : (𝟙_ (HomologicalComplex (ModuleCat.{v} R) c)).X 0) :
    ((ρ_ K).hom.f j).hom
        ((ιTensorObj K (𝟙_ (HomologicalComplex (ModuleCat.{v} R) c)) j 0 j (add_zero j)).hom
          (x ⊗ₜ u)) =
      (singleObjXSelf c 0 (𝟙_ (ModuleCat.{v} R))).hom.hom u • x := by
  conv_lhs => rw [eq_smul_singleObjXSelf_inv_one u, TensorProduct.tmul_smul, map_smul,
    map_smul, ← rightUnitor_inv_f_apply]
  exact congrArg _ <| Iso.inv_hom_id_apply (Hom.isoApp (ρ_ K) j) x

/-- Two morphisms out of the tensor unit `R[0]` of homological complexes of modules agree once they
agree on `1` in degree zero. -/
lemma tensorUnit_hom_ext {K : HomologicalComplex (ModuleCat.{v} R) c}
    {f g : 𝟙_ (HomologicalComplex (ModuleCat.{v} R) c) ⟶ K}
    (h : (f.f 0).hom ((singleObjXSelf c 0 (𝟙_ (ModuleCat.{v} R))).inv.hom 1) =
      (g.f 0).hom ((singleObjXSelf c 0 (𝟙_ (ModuleCat.{v} R))).inv.hom 1)) :
    f = g :=
  from_single_hom_ext (ModuleCat.hom_ext_of_iso_tensorUnit (singleObjXSelf c 0 _) h)

/-- Right whiskering of homological complexes of modules on a pure tensor in a homogeneous summand:
`x ⊗ z ↦ f x ⊗ z`. This is the elementwise form of `HomologicalComplex.ι_whiskerRight`. -/
@[simp]
lemma whiskerRight_f_ιTensorObj_tmul {X Y : HomologicalComplex (ModuleCat.{v} R) c} (f : X ⟶ Y)
    (Z : HomologicalComplex (ModuleCat.{v} R) c) (p q j : I) (h : p + q = j) (x : X.X p)
    (z : Z.X q) :
    ((f ▷ Z).f j).hom ((ιTensorObj X Z p q j h).hom (x ⊗ₜ z)) =
      (ιTensorObj Y Z p q j h).hom ((f.f p).hom x ⊗ₜ z) := by
  have hf := congrArg (fun g => g.hom (x ⊗ₜ z)) (ι_whiskerRight f Z p q j h)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.MonoidalCategory.whiskerRight_apply] at hf
  exact hf

/-- Left whiskering of homological complexes of modules on a pure tensor in a homogeneous summand:
`x ⊗ y ↦ x ⊗ g y`. This is the elementwise form of `HomologicalComplex.ι_whiskerLeft`. -/
@[simp]
lemma whiskerLeft_f_ιTensorObj_tmul (X : HomologicalComplex (ModuleCat.{v} R) c)
    {Y Z : HomologicalComplex (ModuleCat.{v} R) c} (g : Y ⟶ Z) (p q j : I) (h : p + q = j)
    (x : X.X p) (y : Y.X q) :
    ((X ◁ g).f j).hom ((ιTensorObj X Y p q j h).hom (x ⊗ₜ y)) =
      (ιTensorObj X Z p q j h).hom (x ⊗ₜ (g.f q).hom y) := by
  have hg := congrArg (fun f => f.hom (x ⊗ₜ y)) (ι_whiskerLeft X g p q j h)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.MonoidalCategory.whiskerLeft_apply] at hg
  exact hg

/-- The associator of homological complexes of modules on pure tensors in homogeneous summands:
`(x ⊗ y) ⊗ z ↦ x ⊗ (y ⊗ z)`, with no sign. This is the elementwise form of
`HomologicalComplex.ι_ι_associator_hom`. -/
lemma associator_hom_f_ιTensorObj_tmul (X Y Z : HomologicalComplex (ModuleCat.{v} R) c)
    (p q r pq qr j : I) (hpq : p + q = pq) (hqr : q + r = qr) (h : pq + r = j) (h' : p + qr = j)
    (x : X.X p) (y : Y.X q) (z : Z.X r) :
    ((α_ X Y Z).hom.f j).hom
        ((ιTensorObj (X ⊗ Y) Z pq r j h).hom ((ιTensorObj X Y p q pq hpq).hom (x ⊗ₜ y) ⊗ₜ z)) =
      (ιTensorObj X (Y ⊗ Z) p qr j h').hom (x ⊗ₜ (ιTensorObj Y Z q r qr hqr).hom (y ⊗ₜ z)) := by
  have hα := congrArg (fun f => f.hom ((x ⊗ₜ y) ⊗ₜ z))
    (ι_ι_associator_hom X Y Z p q r pq qr j hpq hqr h h')
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.MonoidalCategory.whiskerRight_apply,
    ModuleCat.MonoidalCategory.associator_hom_apply] at hα
  exact hα

/-- The inverse associator of homological complexes of modules on pure tensors in homogeneous
summands: `x ⊗ (y ⊗ z) ↦ (x ⊗ y) ⊗ z`, with no sign. This is the elementwise form of
`HomologicalComplex.ι_ι_associator_inv`. -/
lemma associator_inv_f_ιTensorObj_tmul (X Y Z : HomologicalComplex (ModuleCat.{v} R) c)
    (p q r pq qr j : I) (hpq : p + q = pq) (hqr : q + r = qr) (h : pq + r = j) (h' : p + qr = j)
    (x : X.X p) (y : Y.X q) (z : Z.X r) :
    ((α_ X Y Z).inv.f j).hom
        ((ιTensorObj X (Y ⊗ Z) p qr j h').hom (x ⊗ₜ (ιTensorObj Y Z q r qr hqr).hom (y ⊗ₜ z))) =
      (ιTensorObj (X ⊗ Y) Z pq r j h).hom ((ιTensorObj X Y p q pq hpq).hom (x ⊗ₜ y) ⊗ₜ z) := by
  have hα := congrArg (fun f => f.hom (x ⊗ₜ (y ⊗ₜ z)))
    (ι_ι_associator_inv X Y Z p q r pq qr j hpq hqr h h')
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.MonoidalCategory.whiskerLeft_apply,
    ModuleCat.MonoidalCategory.associator_inv_apply] at hα
  exact hα

/-- Two morphisms out of a term of `(K ⊗ L) ⊗ M` agree once they agree on the elements
`(x ⊗ y) ⊗ z`. -/
lemma tensor_tensor_X_hom_ext {K L M : HomologicalComplex (ModuleCat.{v} R) c} {n : I}
    {Z : ModuleCat.{v} R} {φ ψ : ((K ⊗ L) ⊗ M).X n ⟶ Z}
    (h : ∀ (p q r : I) (hn : p + q + r = n) (x : K.X p) (y : L.X q) (z : M.X r),
      φ.hom ((ιTensorObj (K ⊗ L) M (p + q) r n hn).hom
          ((ιTensorObj K L p q (p + q) rfl).hom (x ⊗ₜ[R] y) ⊗ₜ[R] z)) =
        ψ.hom ((ιTensorObj (K ⊗ L) M (p + q) r n hn).hom
          ((ιTensorObj K L p q (p + q) rfl).hom (x ⊗ₜ[R] y) ⊗ₜ[R] z))) : φ = ψ := by
  refine mapBifunctor₁₂.hom_ext fun p q r hn ↦ ?_
  rw [mapBifunctor₁₂.ι_eq_whiskerRight K L M p q r (p + q) n rfl hn]
  exact ModuleCat.hom_ext (TensorProduct.ext_threefold fun x y z ↦ h p q r hn x y z)

end Unitor

end HomologicalComplex

namespace HomologicalComplex

section Regular

variable {R : Type v} [CommRing R] {f : R}
variable {I : Type} [AddMonoid I] {c : ComplexShape I} [c.TensorSigns] [DecidableEq I]
variable {K L : HomologicalComplex (ModuleCat.{v} R) c}

/-- Multiplication by `f` is injective on the terms of `K ⊗ L` if it is injective on every
`Kᵖ ⊗ L^q`. -/
lemma isSMulRegular_tensorObj_X (h : ∀ p q, IsSMulRegular (K.X p ⊗ L.X q : ModuleCat R) f)
    (n : I) : IsSMulRegular ((K ⊗ L).X n) f := by
  -- The term of degree `n` is by definition the coproduct of the `Kᵖ ⊗ L^q` with `p + q = n`.
  let e := (ModuleCat.coprodIsoDirectSum
    fun i : (fun i : I × I ↦ i.fst + i.snd) ⁻¹' {n} ↦
      K.X i.val.fst ⊗ L.X i.val.snd).toLinearEquiv
  have h' : IsSMulRegular (DirectSum _
      fun i : (fun i : I × I ↦ i.fst + i.snd) ⁻¹' {n} ↦
        (K.X i.val.fst ⊗ L.X i.val.snd : ModuleCat R)) f :=
    fun x y hxy ↦ DFinsupp.ext fun i ↦ h _ _ (DFunLike.congr_fun hxy i)
  exact h'.of_injective e.toLinearMap e.injective

/-- Multiplication by `f` is injective on the terms of `K ⊗ L` if it is so on the terms of `K` and
the terms of `L` are flat. -/
lemma isSMulRegular_tensorObj_X_of_flat_right (hK : ∀ n, IsSMulRegular (K.X n) f)
    [∀ n, Module.Flat R (L.X n)] (n : I) : IsSMulRegular ((K ⊗ L).X n) f :=
  isSMulRegular_tensorObj_X (fun p q ↦ (hK p).rTensor (L.X q)) n

/-- Multiplication by `f` is injective on the terms of `K ⊗ L` if it is so on the terms of `L` and
the terms of `K` are flat. -/
lemma isSMulRegular_tensorObj_X_of_flat_left (hL : ∀ n, IsSMulRegular (L.X n) f)
    [∀ n, Module.Flat R (K.X n)] (n : I) : IsSMulRegular ((K ⊗ L).X n) f :=
  isSMulRegular_tensorObj_X (fun p q ↦ (hL q).lTensor (K.X p)) n

variable (c) in
/-- If `f` is a nonzerodivisor of `R`, multiplication by `f` is injective on the terms of the unit
complex. -/
lemma isSMulRegular_tensorUnit_X (hf : IsSMulRegular R f) (n : I) :
    IsSMulRegular ((𝟙_ (HomologicalComplex (ModuleCat.{v} R) c)).X n) f :=
  isSMulRegular_single_obj_X c (N := 𝟙_ (ModuleCat.{v} R)) hf 0 n

end Regular

end HomologicalComplex
