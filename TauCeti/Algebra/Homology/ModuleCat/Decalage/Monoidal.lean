/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided
public import Mathlib.RingTheory.Regular.IsSMulRegular
public import TauCeti.Algebra.Homology.ModuleCat.Decalage.Basic
public import TauCeti.Algebra.Homology.Monoidal.Braiding
import Mathlib.Algebra.Category.ModuleCat.Products
import TauCeti.Algebra.Homology.ModuleCat.Tensor

/-!
# The product on principal décalage

Let `R` be a commutative ring, `f ∈ R`, and `C`, `D` cochain complexes of `R`-modules such that
multiplication by `f` is injective on the terms of `C`, `D` and `C ⊗ D`. If `x ∈ E_f(C)ᵖ` and
`y ∈ E_f(D)^q`, the Leibniz rule `d (x ⊗ y) = d x ⊗ y + (-1)ᵖ x ⊗ d y` shows that `x ⊗ y` lies in
`E_f(C ⊗ D)ᵖ⁺ᑫ`, and that the divided differentials satisfy the same rule. So `x ⊗ y ↦ x ⊗ y` is a
cochain map `E_f(C) ⊗ E_f(D) ⟶ E_f(C ⊗ D)`. Together with the unit `R ⟶ E_f(R)` it satisfies the
axioms of a lax symmetric monoidal functor, for the Koszul braiding of cochain complexes. It is
the product on the level of complexes from which the product on the derived décalage `Lη_f` comes.
Its source is the tensor product of complexes and not a derived tensor product.

## Main definitions

* `CochainComplex.principalDecalageμ`: the product `E_f(C) ⊗ E_f(D) ⟶ E_f(C ⊗ D)`, when
  multiplication by `f` is injective on the terms of `C`, `D` and `C ⊗ D`.
* `CochainComplex.principalDecalageε`: the unit `𝟙_ ⟶ E_f(𝟙_)`, when multiplication by `f` is
  injective on the terms of `𝟙_`.

## Main results

Each result assumes that multiplication by `f` is injective on the terms of every complex whose
décalage occurs in it.

* `CochainComplex.principalDecalageμ_f_ι_tmul_val`: the product sends `x ⊗ y` to `x ⊗ y`.
* `CochainComplex.principalDecalageμ_naturality`: the product is natural in both complexes.
* `CochainComplex.principalDecalageμ_associativity`,
  `CochainComplex.principalDecalageμ_left_unitality`,
  `CochainComplex.principalDecalageμ_right_unitality`: associativity and unitality.
* `CochainComplex.principalDecalageμ_braided`: compatibility with the Koszul braiding, the signed
  interchange `x ⊗ y ↦ (-1)^(p * q) y ⊗ x`.
* `CochainComplex.isSMulRegular_tensorObj_X_of_flat_right`: multiplication by `f` is injective on
  the terms of `C ⊗ D` if it is so on the terms of `C` and the terms of `D` are flat.

## References

* B. Bhatt, M. Morrow, P. Scholze, *Integral p-adic Hodge theory*, Proposition 6.7.
-/

public section

open CategoryTheory MonoidalCategory HomologicalComplex

universe u

namespace CochainComplex

variable {R : Type u} [CommRing R] {f : R}

section Regular

variable {C D : CochainComplex (ModuleCat.{u} R) ℤ}

/-- Multiplication by `f` is injective on the terms of `C ⊗ D` if it is injective on every
`Cᵖ ⊗ D^q`. -/
lemma isSMulRegular_tensorObj_X (h : ∀ p q, IsSMulRegular (C.X p ⊗ D.X q : ModuleCat R) f)
    (n : ℤ) : IsSMulRegular ((C ⊗ D).X n) f := by
  -- The term of degree `n` is by definition the coproduct of the `Cᵖ ⊗ D^q` with `p + q = n`.
  let e := (ModuleCat.coprodIsoDirectSum
    fun i : (fun i : ℤ × ℤ ↦ i.fst + i.snd) ⁻¹' {n} ↦
      C.X i.val.fst ⊗ D.X i.val.snd).toLinearEquiv
  have h' : IsSMulRegular (DirectSum _
      fun i : (fun i : ℤ × ℤ ↦ i.fst + i.snd) ⁻¹' {n} ↦
        (C.X i.val.fst ⊗ D.X i.val.snd : ModuleCat R)) f :=
    fun x y hxy ↦ DFinsupp.ext fun i ↦ h _ _ (DFunLike.congr_fun hxy i)
  exact h'.of_injective e.toLinearMap e.injective

/-- Multiplication by `f` is injective on the terms of `C ⊗ D` if it is so on the terms of `C` and
the terms of `D` are flat. -/
lemma isSMulRegular_tensorObj_X_of_flat_right (hC : ∀ n, IsSMulRegular (C.X n) f)
    [∀ n, Module.Flat R (D.X n)] (n : ℤ) : IsSMulRegular ((C ⊗ D).X n) f :=
  isSMulRegular_tensorObj_X (fun p q ↦ (hC p).rTensor (D.X q)) n

/-- Multiplication by `f` is injective on the terms of `C ⊗ D` if it is so on the terms of `D` and
the terms of `C` are flat. -/
lemma isSMulRegular_tensorObj_X_of_flat_left (hD : ∀ n, IsSMulRegular (D.X n) f)
    [∀ n, Module.Flat R (C.X n)] (n : ℤ) : IsSMulRegular ((C ⊗ D).X n) f :=
  isSMulRegular_tensorObj_X (fun p q ↦ (hD q).lTensor (C.X p)) n

/-- If `f` is a nonzerodivisor of `R`, multiplication by `f` is injective on the terms of the unit
complex. -/
lemma isSMulRegular_tensorUnit_X (hf : IsSMulRegular R f) (n : ℤ) :
    IsSMulRegular ((𝟙_ (CochainComplex (ModuleCat.{u} R) ℤ)).X n) f := by
  obtain rfl | hn := eq_or_ne n 0
  · let e := (singleObjXSelf (.up ℤ) 0 (𝟙_ (ModuleCat.{u} R))).toLinearEquiv
    exact IsSMulRegular.of_injective (M := R) e.toLinearMap e.injective hf
  · have := ModuleCat.isZero_iff_subsingleton.1
      (isZero_single_obj_X (.up ℤ) 0 (𝟙_ (ModuleCat.{u} R)) n hn)
    exact fun _ _ _ ↦ Subsingleton.elim (α := ((single _ _ 0).obj (𝟙_ (ModuleCat.{u} R))).X n) _ _

end Regular

/-- `HomologicalComplex.tensorObj_X_hom_ext` for the monoidal tensor product `K ⊗ L`. With the
statement for `HomologicalComplex.tensorObj K L`, `simp` does not find the lemmas on `K ⊗ L`. -/
private lemma tensor_X_hom_ext {K L : CochainComplex (ModuleCat.{u} R) ℤ} {n : ℤ}
    {Z : ModuleCat.{u} R} {φ ψ : (K ⊗ L).X n ⟶ Z}
    (h : ∀ (p q : ℤ) (hn : p + q = n) (x : K.X p) (y : L.X q),
      φ.hom ((ιTensorObj K L p q n hn).hom (x ⊗ₜ[R] y)) =
        ψ.hom ((ιTensorObj K L p q n hn).hom (x ⊗ₜ[R] y))) : φ = ψ :=
  tensorObj_X_hom_ext h

/-- Two morphisms out of a term of `(K ⊗ L) ⊗ M` agree once they agree on the elements
`(x ⊗ y) ⊗ z`. -/
private lemma tensor_tensor_X_hom_ext {K L M : CochainComplex (ModuleCat.{u} R) ℤ} {n : ℤ}
    {Z : ModuleCat.{u} R} {φ ψ : ((K ⊗ L) ⊗ M).X n ⟶ Z}
    (h : ∀ (p q r : ℤ) (hn : p + q + r = n) (x : K.X p) (y : L.X q) (z : M.X r),
      φ.hom ((ιTensorObj (K ⊗ L) M (p + q) r n hn).hom
          ((ιTensorObj K L p q (p + q) rfl).hom (x ⊗ₜ[R] y) ⊗ₜ[R] z)) =
        ψ.hom ((ιTensorObj (K ⊗ L) M (p + q) r n hn).hom
          ((ιTensorObj K L p q (p + q) rfl).hom (x ⊗ₜ[R] y) ⊗ₜ[R] z))) : φ = ψ := by
  refine mapBifunctor₁₂.hom_ext fun p q r hn ↦ ?_
  rw [mapBifunctor₁₂.ι_eq_whiskerRight K L M p q r (p + q) n rfl hn]
  exact ModuleCat.hom_ext (TensorProduct.ext_threefold fun x y z ↦ h p q r hn x y z)

/-- `HomologicalComplex.associator_hom_f_ιTensorObj_tmul` for cochain complexes, on the elements of
`tensor_tensor_X_hom_ext`. In this form `rw` finds it. -/
private lemma associator_tmul {K L M : CochainComplex (ModuleCat.{u} R) ℤ} (p q r n : ℤ)
    (h : p + q + r = n) (h' : p + (q + r) = n) (x : K.X p) (y : L.X q) (z : M.X r) :
    ((α_ K L M).hom.f n).hom ((ιTensorObj (K ⊗ L) M (p + q) r n h).hom
        ((ιTensorObj K L p q (p + q) rfl).hom (x ⊗ₜ[R] y) ⊗ₜ[R] z)) =
      (ιTensorObj K (L ⊗ M) p (q + r) n h').hom
        (x ⊗ₜ[R] (ιTensorObj L M q r (q + r) rfl).hom (y ⊗ₜ[R] z)) :=
  associator_hom_f_ιTensorObj_tmul K L M p q r (p + q) (q + r) n rfl rfl h h' x y z

section TensorMap

variable {C D K L : CochainComplex (ModuleCat.{u} R) ℤ}
  (a : ∀ n, K.X n ⟶ C.X n) (b : ∀ n, L.X n ⟶ D.X n)

/-- The tensor product of two families of maps between the terms of complexes, in degree `n`. -/
private noncomputable def tensorMap (n : ℤ) :
    (HomologicalComplex.tensorObj K L).X n ⟶ (HomologicalComplex.tensorObj C D).X n :=
  GradedObject.Monoidal.tensorHom (I := ℤ) a b n

private lemma tensorMap_tmul (p q n : ℤ) (h : p + q = n) (x : K.X p) (y : L.X q) :
    (tensorMap a b n).hom ((ιTensorObj K L p q n h).hom (x ⊗ₜ[R] y)) =
      (ιTensorObj C D p q n h).hom ((a p).hom x ⊗ₜ[R] (b q).hom y) :=
  ConcreteCategory.congr_hom (GradedObject.Monoidal.ι_tensorHom (I := ℤ) a b p q n h) (x ⊗ₜ[R] y)

/-- By the Leibniz rule, the tensor product of two families that commute with the differentials up
to the factor `f` has the same property. -/
private lemma smul_d_comp_tensorMap
    (ha : ∀ n, f • (K.d n (n + 1) ≫ a (n + 1)) = a n ≫ C.d n (n + 1))
    (hb : ∀ n, f • (L.d n (n + 1) ≫ b (n + 1)) = b n ≫ D.d n (n + 1)) (n : ℤ) :
    f • ((HomologicalComplex.tensorObj K L).d n (n + 1) ≫ tensorMap a b (n + 1)) =
      tensorMap a b n ≫ (HomologicalComplex.tensorObj C D).d n (n + 1) := by
  refine tensorObj_X_hom_ext fun p q h x y ↦ ?_
  have ha' : f • (a (p + 1)).hom ((K.d p (p + 1)).hom x) = (C.d p (p + 1)).hom ((a p).hom x) :=
    ConcreteCategory.congr_hom (ha p) x
  have hb' : f • (b (q + 1)).hom ((L.d q (q + 1)).hom y) = (D.d q (q + 1)).hom ((b q).hom y) :=
    ConcreteCategory.congr_hom (hb q) y
  have hp : (ComplexShape.up ℤ).Rel p (p + 1) := rfl
  have hq : (ComplexShape.up ℤ).Rel q (q + 1) := rfl
  simp only [ModuleCat.hom_smul, ModuleCat.hom_comp, LinearMap.smul_apply, LinearMap.comp_apply,
    tensorMap_tmul]
  rw [d_ιTensorObj_tmul K L h hp hq (by omega) (by omega),
    d_ιTensorObj_tmul C D h hp hq (by omega) (by omega), ← ha', ← hb']
  simp only [map_add, Units.smul_def, map_zsmul, tensorMap_tmul, smul_add, smul_comm f,
    ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_smul]

end TensorMap

variable {C D : CochainComplex (ModuleCat.{u} R) ℤ}
  (hC : ∀ n, IsSMulRegular (C.X n) f) (hD : ∀ n, IsSMulRegular (D.X n) f)

private lemma ι_map_apply (φ : C ⟶ D) (n : ℤ) (x : (C.principalDecalage f hC).X n) :
    (D.principalDecalageι f hD n).hom (((principalDecalageMap hC hD φ).f n).hom x) =
      (φ.f n).hom ((C.principalDecalageι f hC n).hom x) :=
  ConcreteCategory.congr_hom (principalDecalageMap_f_comp_principalDecalageι hC hD φ n) x

section Product

variable (hCD : ∀ n, IsSMulRegular ((C ⊗ D).X n) f)

/-- The product `E_f(C) ⊗ E_f(D) ⟶ E_f(C ⊗ D)`, `x ⊗ y ↦ x ⊗ y`. -/
noncomputable def principalDecalageμ :
    C.principalDecalage f hC ⊗ D.principalDecalage f hD ⟶ (C ⊗ D).principalDecalage f hCD :=
  principalDecalageLift hCD
    (tensorMap (C.principalDecalageι f hC) (D.principalDecalageι f hD))
    (smul_d_comp_tensorMap _ _
      (fun n ↦ smul_principalDecalage_d_comp_principalDecalageι hC n (n + 1))
      (fun n ↦ smul_principalDecalage_d_comp_principalDecalageι hD n (n + 1)))

private lemma ι_μ_tmul (p q n : ℤ) (h : p + q = n) (x : (C.principalDecalage f hC).X p)
    (y : (D.principalDecalage f hD).X q) :
    ((C ⊗ D).principalDecalageι f hCD n).hom (((principalDecalageμ hC hD hCD).f n).hom
      ((ιTensorObj (C.principalDecalage f hC) (D.principalDecalage f hD) p q n h).hom
        (x ⊗ₜ[R] y))) =
      (ιTensorObj C D p q n h).hom ((C.principalDecalageι f hC p).hom x ⊗ₜ[R]
        (D.principalDecalageι f hD q).hom y) :=
  (ConcreteCategory.congr_hom (principalDecalageLift_f_comp_principalDecalageι ..) _).trans
    (tensorMap_tmul ..)

/-- The product sends `x ⊗ y` to `x ⊗ y`. -/
@[simp]
lemma principalDecalageμ_f_ι_tmul_val (p q n : ℤ) (h : p + q = n) (x : C.decalageSubmodule f p)
    (y : D.decalageSubmodule f q) :
    Subtype.val ((principalDecalageμ hC hD hCD).f n
      (ιTensorObj (C.principalDecalage f hC) (D.principalDecalage f hD) p q n h
        (x ⊗ₜ[R] y))) = ιTensorObj C D p q n h (x.val ⊗ₜ[R] y.val) :=
  (principalDecalageι_apply hCD n _).symm.trans <| (ι_μ_tmul hC hD hCD p q n h x y).trans <|
    congrArg₂ (fun x y ↦ ιTensorObj C D p q n h (x ⊗ₜ[R] y))
      (principalDecalageι_apply hC p x) (principalDecalageι_apply hD q y)

/-- The product is natural in both complexes. -/
@[reassoc]
lemma principalDecalageμ_naturality {C' D' : CochainComplex (ModuleCat.{u} R) ℤ}
    (hC' : ∀ n, IsSMulRegular (C'.X n) f) (hD' : ∀ n, IsSMulRegular (D'.X n) f)
    (hCD' : ∀ n, IsSMulRegular ((C' ⊗ D').X n) f) (φ : C ⟶ C') (ψ : D ⟶ D') :
    (principalDecalageMap hC hC' φ ⊗ₘ principalDecalageMap hD hD' ψ) ≫
        principalDecalageμ hC' hD' hCD' =
      principalDecalageμ hC hD hCD ≫ principalDecalageMap hCD hCD' (φ ⊗ₘ ψ) := by
  refine principalDecalage_hom_ext hCD' fun n ↦ tensor_X_hom_ext fun p q h x y ↦ ?_
  simp only [MonoidalCategory.tensorHom_def, comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
  -- Here and below, `simp only` with these lemmas makes no progress on the terms of `E_f(C)`.
  rw [whiskerRight_f_ιTensorObj_tmul, whiskerLeft_f_ιTensorObj_tmul, ι_μ_tmul, ι_map_apply,
    ι_map_apply, ι_map_apply, ι_μ_tmul, comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    whiskerRight_f_ιTensorObj_tmul, whiskerLeft_f_ιTensorObj_tmul]

/-- The product is compatible with the signed interchange of the two factors. -/
@[reassoc]
lemma principalDecalageμ_braided (hDC : ∀ n, IsSMulRegular ((D ⊗ C).X n) f) :
    principalDecalageμ hC hD hCD ≫ principalDecalageMap hCD hDC (β_ C D).hom =
      (β_ (C.principalDecalage f hC) (D.principalDecalage f hD)).hom ≫
        principalDecalageμ hD hC hDC := by
  refine principalDecalage_hom_ext hDC fun n ↦ tensor_X_hom_ext fun p q h x y ↦ ?_
  simp only [comp_f, ModuleCat.hom_comp, LinearMap.comp_apply, TauCeti.braiding_eq_tensorBraiding]
  rw [ι_map_apply, ι_μ_tmul, tensorBraiding_hom_f_ιTensorObj_tmul,
    tensorBraiding_hom_f_ιTensorObj_tmul, Units.smul_def, Units.smul_def, map_zsmul, map_zsmul,
    ι_μ_tmul]

end Product

section Associativity

variable {K : CochainComplex (ModuleCat.{u} R) ℤ} (hK : ∀ n, IsSMulRegular (K.X n) f)

/-- The product is associative. -/
@[reassoc]
lemma principalDecalageμ_associativity
    (hCD : ∀ n, IsSMulRegular ((C ⊗ D).X n) f) (hDK : ∀ n, IsSMulRegular ((D ⊗ K).X n) f)
    (hCDK : ∀ n, IsSMulRegular (((C ⊗ D) ⊗ K).X n) f)
    (hCDK' : ∀ n, IsSMulRegular ((C ⊗ D ⊗ K).X n) f) :
    principalDecalageμ hC hD hCD ▷ K.principalDecalage f hK ≫ principalDecalageμ hCD hK hCDK ≫
        principalDecalageMap hCDK hCDK' (α_ C D K).hom =
      (α_ _ _ _).hom ≫ C.principalDecalage f hC ◁ principalDecalageμ hD hK hDK ≫
        principalDecalageμ hC hDK hCDK' := by
  refine principalDecalage_hom_ext hCDK' fun n ↦
    tensor_tensor_X_hom_ext fun p q r h x y z ↦ ?_
  have h' : p + (q + r) = n := (add_assoc p q r).symm.trans h
  simp only [comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [whiskerRight_f_ιTensorObj_tmul, ι_map_apply, ι_μ_tmul, ι_μ_tmul,
    associator_tmul p q r n h h', associator_tmul p q r n h h',
    whiskerLeft_f_ιTensorObj_tmul, ι_μ_tmul, ι_μ_tmul]

end Associativity

section Unit

variable (h₁ : ∀ n, IsSMulRegular ((𝟙_ (CochainComplex (ModuleCat.{u} R) ℤ)).X n) f)

/-- The unit `𝟙_ ⟶ E_f(𝟙_)`: the identity on elements, all of which are cocycles. -/
noncomputable def principalDecalageε :
    𝟙_ (CochainComplex (ModuleCat.{u} R) ℤ) ⟶ principalDecalage (𝟙_ _) f h₁ :=
  principalDecalageLift h₁ (fun n ↦ 𝟙 _) fun n ↦ by
    have h : (𝟙_ (CochainComplex (ModuleCat.{u} R) ℤ)).d n (n + 1) = 0 := single_obj_d ..
    simp [h]

@[reassoc (attr := simp)]
lemma principalDecalageε_f_comp_principalDecalageι (n : ℤ) :
    (principalDecalageε h₁).f n ≫ principalDecalageι _ f h₁ n = 𝟙 _ :=
  principalDecalageLift_f_comp_principalDecalageι ..

@[simp]
lemma principalDecalageε_f_apply (n : ℤ)
    (x : (𝟙_ (CochainComplex (ModuleCat.{u} R) ℤ)).X n) :
    Subtype.val ((principalDecalageε h₁).f n x) = x :=
  principalDecalageLift_f_apply ..

private lemma ι_ε_apply (n : ℤ) (x : (𝟙_ (CochainComplex (ModuleCat.{u} R) ℤ)).X n) :
    (principalDecalageι _ f h₁ n).hom (((principalDecalageε h₁).f n).hom x) = x :=
  ConcreteCategory.congr_hom (principalDecalageε_f_comp_principalDecalageι h₁ n) x

private lemma singleObjXSelf_hom_inv_one :
    (singleObjXSelf (.up ℤ) 0 (𝟙_ (ModuleCat.{u} R))).hom.hom
      ((singleObjXSelf (.up ℤ) 0 (𝟙_ (ModuleCat.{u} R))).inv.hom 1) = 1 :=
  Iso.inv_hom_id_apply (singleObjXSelf (.up ℤ) 0 (𝟙_ (ModuleCat.{u} R))) 1

/-- The unit is a left unit for the product. -/
lemma principalDecalageμ_left_unitality (h : ∀ n, IsSMulRegular ((𝟙_ _ ⊗ C).X n) f) :
    (λ_ (C.principalDecalage f hC)).hom =
      principalDecalageε h₁ ▷ C.principalDecalage f hC ≫ principalDecalageμ h₁ hC h ≫
        principalDecalageMap h hC (λ_ C).hom := by
  rw [← cancel_epi (λ_ _).inv, Iso.inv_hom_id]
  refine principalDecalage_hom_ext hC fun n ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
  simp only [comp_f, id_f, ModuleCat.hom_comp, ModuleCat.hom_id, LinearMap.comp_apply,
    LinearMap.id_apply]
  rw [leftUnitor_inv_f_apply, whiskerRight_f_ιTensorObj_tmul, ι_map_apply, ι_μ_tmul, ι_ε_apply,
    leftUnitor_hom_f_ιTensorObj_tmul, singleObjXSelf_hom_inv_one]
  exact (one_smul R ((C.principalDecalageι f hC n).hom x)).symm

/-- The unit is a right unit for the product. -/
lemma principalDecalageμ_right_unitality (h : ∀ n, IsSMulRegular ((C ⊗ 𝟙_ _).X n) f) :
    (ρ_ (C.principalDecalage f hC)).hom =
      C.principalDecalage f hC ◁ principalDecalageε h₁ ≫ principalDecalageμ hC h₁ h ≫
        principalDecalageMap h hC (ρ_ C).hom := by
  rw [← cancel_epi (ρ_ _).inv, Iso.inv_hom_id]
  refine principalDecalage_hom_ext hC fun n ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
  simp only [comp_f, id_f, ModuleCat.hom_comp, ModuleCat.hom_id, LinearMap.comp_apply,
    LinearMap.id_apply]
  rw [rightUnitor_inv_f_apply, whiskerLeft_f_ιTensorObj_tmul, ι_map_apply, ι_μ_tmul, ι_ε_apply,
    rightUnitor_hom_f_ιTensorObj_tmul, singleObjXSelf_hom_inv_one]
  exact (one_smul R ((C.principalDecalageι f hC n).hom x)).symm

end Unit

end CochainComplex
