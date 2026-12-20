/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.LinearHomComplex.Sewing
public import TauCeti.CategoryTheory.Monoidal.Rigid.Braided

/-!
# Evaluating the bidual and the dual of a tensor product

Let `A`, `B` and `K` be cochain complexes of modules over a commutative ring `R`, with dual
complexes `A∨ = Hom(A, R[0])`. This file compares three ways of pairing duals with complexes, and
reads them as evaluations of tensor product pairings.

* **The bidual map.** The chain-compatible bidual map `j : K ⟶ K∨∨`
  (`CochainComplex.bidualHom`), followed by the evaluation `K∨∨ ⊗ K∨ ⟶ R[0]` of the dual, is the
  right evaluation `K ⊗ K∨ ⟶ R[0]` of `K`
  (`TauCeti.bidualHom_whiskerRight_comp_linearHomComplexEvaluation`). On `x ⊗ φ` with `x` in
  `Kᵖ`, both are `(-1)^p φ(x)`: the sign of `j` in degree `p` is the Koszul sign of the
  interchange.
* **The dual of a tensor product.** The comparison `B∨ ⊗ A∨ ⟶ (A ⊗ B)∨`,
  `(g ⊗ f)(a ⊗ b) = f(a) g(b)` (`TauCeti.linearHomComplexDualDistrib`), followed by the
  evaluation of `A ⊗ B`, is the evaluation of the tensor product pairing: contract `A∨ ⊗ A`, then
  `B∨ ⊗ B`, with no sign
  (`TauCeti.linearHomComplexDualDistrib_whiskerRight_comp_linearHomComplexEvaluation`). This is the
  evaluation of Mathlib's `CategoryTheory.ExactPairing.tensor` of the pairings `(A, A∨)` and
  `(B, B∨)`, written out as a composite (`CategoryTheory.ExactPairing.tensor_evaluation_eq_comp`).
* **Both at once, with right evaluations.** For `m = U ⊗ L∨`, the right evaluation of `m` against
  the image of `L ⊗ U∨` under `j ⊗ U∨` followed by the comparison `L∨∨ ⊗ U∨ ⟶ m∨` is the nested
  contraction of `L∨ ⊗ L` by the evaluation and of `U ⊗ U∨` by the right evaluation
  (`TauCeti.whiskerLeft_bidualHom_dualDistrib_comp_linearHomComplexRightEvaluation`). It is the
  braided form of the previous two, through `TauCeti.braiding_comp_tensor_evaluation` in the
  symmetric category of complexes.

The last identity is the one used to read an operator `O ⟶ U ⊗ L∨` through a pairing of
`U ⊗ L∨` with `L ⊗ U∨`, as when the functional of a positive plane of Floer theory is sewn with
that of a negative plane along the Morse complex `U ⊗ L∨`.

## Main results

* `TauCeti.bidualHom_whiskerRight_comp_linearHomComplexEvaluation`: the bidual map followed by the
  evaluation of the dual is the right evaluation.
* `TauCeti.linearDualXEquiv_dualDistrib_ιTensorObj_tmul`: the form `(g ⊗ f)(x ⊗ y) = f(x) g(y)` on a
  pure tensor of matching degrees.
* `TauCeti.linearHomComplexDualDistrib_whiskerRight_comp_linearHomComplexEvaluation`: the dual of a
  tensor product evaluates as the tensor product pairing.
* `TauCeti.whiskerLeft_bidualHom_dualDistrib_comp_linearHomComplexRightEvaluation`: the right
  evaluation of `U ⊗ L∨` against `L ⊗ U∨` is the nested contraction.

## References

* C. A. Weibel, *An introduction to homological algebra*, Section 2.7, on the Hom and tensor
  complexes and their sign conventions.
* P. Etingof, S. Gelaki, D. Nikshych and V. Ostrik, *Tensor categories*, Mathematical Surveys and
  Monographs 205, AMS, 2015, Sections 2.10 and 8.9, on exact pairings of tensor products and the
  braiding.
-/

public section

open CategoryTheory Limits MonoidalCategory BraidedCategory CochainComplex
  CochainComplex.HomComplex
open scoped TensorProduct

namespace TauCeti

universe v

variable {R : Type v} [CommRing R]

/-- The evaluation on `φ ⊗ a`, for `φ` of degree `q` and `a` of degree `p` with `q + p = 0`. -/
private lemma singleObjXSelf_hom_linearHomComplexEvaluation_f_apply_of_add_eq_zero
    (A : CochainComplex (ModuleCat.{v} R) ℤ) {p q : ℤ} (h : q + p = 0)
    (φ : (linearDual R A).X q) (a : A.X p) :
    (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (𝟙_ (ModuleCat.{v} R))).hom.hom
        (((linearHomComplexEvaluation R A).f 0).hom
          ((HomologicalComplex.ιTensorObj (linearDual R A) A q p 0 h).hom (φ ⊗ₜ a))) =
      linearDualXEquiv A (by omega) φ a := by
  obtain rfl : q = -p := by omega
  exact singleObjXSelf_hom_linearHomComplexEvaluation_f_apply A φ a

/-- The same evaluation, with the dual complex written as the Hom complex into the tensor unit, as
in the type of `TauCeti.linearHomComplexEvaluation`. -/
private lemma singleObjXSelf_hom_linearHomComplexEvaluation_f_apply_of_add_eq_zero'
    (A : CochainComplex (ModuleCat.{v} R) ℤ) {p q : ℤ} (h : q + p = 0)
    (φ : (linearHomComplex R A (𝟙_ (CochainComplex (ModuleCat.{v} R) ℤ))).X q) (a : A.X p) :
    (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (𝟙_ (ModuleCat.{v} R))).hom.hom
        (((linearHomComplexEvaluation R A).f 0).hom
          ((HomologicalComplex.ιTensorObj (linearHomComplex R A (𝟙_ _)) A q p 0 h).hom
            (φ ⊗ₜ a))) =
      linearDualXEquiv A (by omega) φ a := by
  obtain rfl : q = -p := by omega
  exact singleObjXSelf_hom_linearHomComplexEvaluation_f_apply A φ a

/-- The right evaluation on `a ⊗ φ`, for `a` of degree `p` and `φ` of degree `q` with
`p + q = 0`. -/
private lemma singleObjXSelf_hom_linearHomComplexRightEvaluation_f_apply_of_add_eq_zero
    (A : CochainComplex (ModuleCat.{v} R) ℤ) {p q : ℤ} (h : p + q = 0)
    (a : A.X p) (φ : (linearDual R A).X q) :
    (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (𝟙_ (ModuleCat.{v} R))).hom.hom
        (((linearHomComplexRightEvaluation R A).f 0).hom
          ((HomologicalComplex.ιTensorObj A (linearDual R A) p q 0 h).hom (a ⊗ₜ φ))) =
      p.negOnePow • linearDualXEquiv A h φ a := by
  obtain rfl : q = -p := by omega
  exact singleObjXSelf_hom_linearHomComplexRightEvaluation_f_apply A a φ

/-- Elements of the degree-zero term of the tensor unit agree once their scalars agree. -/
private lemma eq_of_singleObjXSelf_hom_eq {u w : (𝟙_ (CochainComplex (ModuleCat.{v} R) ℤ)).X 0}
    (h : (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (𝟙_ (ModuleCat.{v} R))).hom.hom u =
      (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (𝟙_ (ModuleCat.{v} R))).hom.hom w) : u = w := by
  simpa using
    congrArg (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (𝟙_ (ModuleCat.{v} R))).inv.hom h

/-- **The bidual map identifies the evaluation of the dual with the right evaluation.** The
chain-compatible bidual map `j : K ⟶ K∨∨` followed by the evaluation `K∨∨ ⊗ K∨ ⟶ R[0]` is the
right evaluation `K ⊗ K∨ ⟶ R[0]`: on `x ⊗ φ` with `x` of degree `p`, both are `(-1)^p φ(x)`. -/
theorem bidualHom_whiskerRight_comp_linearHomComplexEvaluation
    (K : CochainComplex (ModuleCat.{v} R) ℤ) :
    bidualHom K ▷ linearDual R K ≫ linearHomComplexEvaluation R (linearDual R K) =
      linearHomComplexRightEvaluation R K := by
  ext j : 1
  refine HomologicalComplex.mapBifunctor.hom_ext fun p q hpq => ?_
  replace hpq : p + q = j := hpq
  -- Both sides lie in the degree-`j` term of `R[0]`, which vanishes unless `j = 0`.
  by_cases hj : j = 0
  swap
  · exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ hj).eq_of_tgt _ _
  subst hj
  refine (cancel_mono (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (𝟙_ (ModuleCat.{v} R))).hom).1 ?_
  refine ModuleCat.MonoidalCategory.tensor_ext fun x φ => ?_
  have hw := HomologicalComplex.whiskerRight_f_ιTensorObj_tmul (bidualHom K) (linearDual R K)
    p q 0 hpq x φ
  simp only [Category.assoc, ModuleCat.hom_comp, LinearMap.comp_apply, HomologicalComplex.comp_f]
  rw [← HomologicalComplex.ιTensorObj, hw,
    singleObjXSelf_hom_linearHomComplexEvaluation_f_apply_of_add_eq_zero,
    linearDualXEquiv_bidualHom_f_apply,
    singleObjXSelf_hom_linearHomComplexRightEvaluation_f_apply_of_add_eq_zero]

/-- **The pairing of two forms with a tensor product.** For forms `f` on `Aᵃ` and `g` on `Bᵇ`, the
form `(g ⊗ f)(x ⊗ y) = f(x) g(y)` of `Cochain.dualDistrib` takes the value `f(x) g(y)` on `x ⊗ y`,
with no sign. -/
theorem linearDualXEquiv_dualDistrib_ιTensorObj_tmul {A B : CochainComplex (ModuleCat.{v} R) ℤ}
    {a b n : ℤ} (g : Cochain B (𝟙_ _) (-b)) (f : Cochain A (𝟙_ _) (-a)) (hn : -b + -a = n)
    (h : a + b + n = 0) (x : A.X a) (y : B.X b) :
    linearDualXEquiv (A ⊗ B) h (g.dualDistrib f n hn)
        ((HomologicalComplex.ιTensorObj A B a b (a + b) rfl).hom (x ⊗ₜ y)) =
      linearDualXEquiv A (add_neg_cancel a) f x * linearDualXEquiv B (add_neg_cancel b) g y := by
  have hv := congrArg (fun φ => φ.hom (x ⊗ₜ y))
    (Cochain.ιTensorObj_dualDistrib_v g f hn a b (a + b) 0 0 0 rfl h (by omega) (by omega))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul]
    at hv
  rw [linearDualXEquiv_apply, Cochain.toSingleEquiv_apply, ModuleCat.hom_comp,
    LinearMap.comp_apply, hv, HomologicalComplex.leftUnitor_hom_f_ιTensorObj_tmul, map_smul,
    smul_eq_mul, linearDualXEquiv_apply, linearDualXEquiv_apply, Cochain.toSingleEquiv_apply,
    Cochain.toSingleEquiv_apply]
  -- The two sides differ only in the presentation `𝟙_ (ModuleCat R)` or `ModuleCat.of R R` of the
  -- tensor unit of modules.
  rfl

/-- The pairing of a form `f` of degree `s` with an element `x` of degree `a`, for `a + s ≠ 0`,
vanishes, and so does the form `(g ⊗ f)(x ⊗ y)`. -/
private lemma linearDualXEquiv_dualDistrib_ιTensorObj_tmul_eq_zero
    {A B : CochainComplex (ModuleCat.{v} R) ℤ} {r s a b i n : ℤ} (g : Cochain B (𝟙_ _) r)
    (f : Cochain A (𝟙_ _) s) (hn : r + s = n) (hab : a + b = i) (h : i + n = 0)
    (hsa : a + s ≠ 0) (x : A.X a) (y : B.X b) :
    linearDualXEquiv (A ⊗ B) h (g.dualDistrib f n hn)
        ((HomologicalComplex.ιTensorObj A B a b i hab).hom (x ⊗ₜ y)) = 0 := by
  have hz : IsZero ((𝟙_ (CochainComplex (ModuleCat.{v} R) ℤ)).X (a + s)) :=
    HomologicalComplex.isZero_single_obj_X _ _ _ _ hsa
  have hv := congrArg (fun φ => φ.hom (x ⊗ₜ y))
    (Cochain.ιTensorObj_dualDistrib_v g f hn a b i 0 (a + s) (b + r) hab h rfl rfl)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
    (ModuleCat.subsingleton_of_isZero hz).elim ((f.v a (a + s) rfl).hom x) 0,
    TensorProduct.zero_tmul, map_zero] at hv
  rw [linearDualXEquiv_apply, Cochain.toSingleEquiv_apply, ModuleCat.hom_comp,
    LinearMap.comp_apply, hv]
  simp

/-- Two maps `(X ⊗ Y) ⊗ (Z ⊗ W) ⟶ R[0]` agree as soon as they agree on the pure tensors
`(x ⊗ y) ⊗ (z ⊗ w)` of total degree zero. -/
private lemma tensorObj_tensorObj_hom_ext {X Y Z W : CochainComplex (ModuleCat.{v} R) ℤ}
    {φ ψ : (X ⊗ Y) ⊗ (Z ⊗ W) ⟶ 𝟙_ _}
    (h : ∀ (r s a b : ℤ) (h : r + s + (a + b) = 0) (x : X.X r) (y : Y.X s) (z : Z.X a)
      (w : W.X b),
      (φ.f 0).hom ((HomologicalComplex.ιTensorObj (X ⊗ Y) (Z ⊗ W) (r + s) (a + b) 0 h).hom
          ((HomologicalComplex.ιTensorObj X Y r s (r + s) rfl).hom (x ⊗ₜ y) ⊗ₜ
            (HomologicalComplex.ιTensorObj Z W a b (a + b) rfl).hom (z ⊗ₜ w))) =
        (ψ.f 0).hom ((HomologicalComplex.ιTensorObj (X ⊗ Y) (Z ⊗ W) (r + s) (a + b) 0 h).hom
          ((HomologicalComplex.ιTensorObj X Y r s (r + s) rfl).hom (x ⊗ₜ y) ⊗ₜ
            (HomologicalComplex.ιTensorObj Z W a b (a + b) rfl).hom (z ⊗ₜ w)))) :
    φ = ψ := by
  -- Compare the curried maps `X ⊗ Y ⟶ (Z ⊗ W)∨` on `x ⊗ y` and then on `z ⊗ w`.
  apply (linearHomComplexHomEquiv _ _ _).injective
  ext p : 1
  refine HomologicalComplex.mapBifunctor.hom_ext fun r s hrs' =>
    ModuleCat.MonoidalCategory.tensor_ext fun x y => ?_
  have hrs : r + s = p := hrs'
  refine Cochain.ext_tensorObj fun a b i j hab hij => ?_
  refine ModuleCat.MonoidalCategory.tensor_ext fun z w => ?_
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  erw [linearHomComplexHomEquiv_f_hom_apply_v_hom_apply,
    linearHomComplexHomEquiv_f_hom_apply_v_hom_apply]
  -- Both sides lie in the degree-`j` term of `R[0]`, which vanishes unless `j = 0`.
  by_cases hj : j = 0
  swap
  · exact (ModuleCat.subsingleton_of_isZero
      (HomologicalComplex.isZero_single_obj_X _ _ _ _ hj)).elim _ _
  subst hj hrs hab
  exact h r s a b (by omega) x y z w

/-- **The dual of a tensor product evaluates as the tensor product pairing.** The comparison
`B∨ ⊗ A∨ ⟶ (A ⊗ B)∨`, `(g ⊗ f)(a ⊗ b) = f(a) g(b)`, followed by the evaluation of `A ⊗ B`, first
contracts `A∨ ⊗ A` and then `B∨ ⊗ B` by the evaluations of `A` and `B`, with no sign. -/
theorem linearHomComplexDualDistrib_whiskerRight_comp_linearHomComplexEvaluation
    (A B : CochainComplex (ModuleCat.{v} R) ℤ) :
    linearHomComplexDualDistrib R A B ▷ (A ⊗ B) ≫ linearHomComplexEvaluation R (A ⊗ B) =
      (α_ _ _ _).hom ≫ _ ◁ (α_ _ _ _).inv ≫ _ ◁ linearHomComplexEvaluation R A ▷ B ≫
        _ ◁ (λ_ B).hom ≫ linearHomComplexEvaluation R B := by
  refine tensorObj_tensorObj_hom_ext fun r s a b h g f x y => eq_of_singleObjXSelf_hom_eq ?_
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [HomologicalComplex.whiskerRight_f_ιTensorObj_tmul,
    singleObjXSelf_hom_linearHomComplexEvaluation_f_apply_of_add_eq_zero' (A ⊗ B) h]
  have hD := ι_linearHomComplexDualDistrib_tmul R A B r s (r + s) rfl g f
  rw [← HomologicalComplex.ιTensorObj] at hD
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hD
  rw [hD]
  by_cases hsa : a + s = 0
  · -- The forms have the degrees of `x` and `y`: both sides are `f(x) g(y)`.
    obtain rfl : s = -a := by omega
    obtain rfl : r = -b := by omega
    rw [linearDualXEquiv_dualDistrib_ιTensorObj_tmul,
      HomologicalComplex.associator_hom_f_ιTensorObj_tmul (linearHomComplex R B (𝟙_ _))
        (linearHomComplex R A (𝟙_ _)) (A ⊗ B) (-b) (-a) (a + b) (-b + -a) b 0
        rfl (by omega) (by omega) (by omega), HomologicalComplex.whiskerLeft_f_ιTensorObj_tmul,
      HomologicalComplex.associator_inv_f_ιTensorObj_tmul (linearHomComplex R A (𝟙_ _)) A B
        (-a) a b 0 (a + b) b (by omega) rfl (by omega) (by omega)]
    simp only [HomologicalComplex.whiskerLeft_f_ιTensorObj_tmul,
      HomologicalComplex.whiskerRight_f_ιTensorObj_tmul,
      HomologicalComplex.leftUnitor_hom_f_ιTensorObj_tmul, TensorProduct.tmul_smul, map_smul]
    rw [singleObjXSelf_hom_linearHomComplexEvaluation_f_apply_of_add_eq_zero' B (neg_add_cancel b),
      singleObjXSelf_hom_linearHomComplexEvaluation_f_apply_of_add_eq_zero' A (neg_add_cancel a),
      smul_eq_mul]
  · -- Otherwise `f(x)` lies in a nonzero degree of `R[0]`, and both sides vanish.
    have hz : IsZero ((𝟙_ (CochainComplex (ModuleCat.{v} R) ℤ)).X (s + a)) :=
      HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega)
    rw [linearDualXEquiv_dualDistrib_ιTensorObj_tmul_eq_zero g f rfl rfl (by omega) hsa,
      HomologicalComplex.associator_hom_f_ιTensorObj_tmul (linearHomComplex R B (𝟙_ _))
        (linearHomComplex R A (𝟙_ _)) (A ⊗ B) r s (a + b) (r + s) (s + (a + b)) 0 rfl rfl
        (by omega) (by omega), HomologicalComplex.whiskerLeft_f_ιTensorObj_tmul,
      HomologicalComplex.associator_inv_f_ιTensorObj_tmul (linearHomComplex R A (𝟙_ _)) A B
        s a b (s + a) (a + b) (s + (a + b)) rfl rfl (by omega) rfl,
      HomologicalComplex.whiskerLeft_f_ιTensorObj_tmul,
      HomologicalComplex.whiskerRight_f_ιTensorObj_tmul,
      (ModuleCat.subsingleton_of_isZero hz).elim (((linearHomComplexEvaluation R A).f _).hom _) 0]
    simp

/-- The unbraided form of
`TauCeti.whiskerLeft_bidualHom_dualDistrib_comp_linearHomComplexRightEvaluation`: the image of
`L ⊗ U∨` in the dual of `U ⊗ L∨`, evaluated, is the nested contraction of `U∨ ⊗ U` by the
evaluation and of `L ⊗ L∨` by the right evaluation. -/
private lemma bidualHom_dualDistrib_whiskerRight_comp_linearHomComplexEvaluation
    (U L : CochainComplex (ModuleCat.{v} R) ℤ) :
    (bidualHom L ▷ linearDual R U ≫ linearHomComplexDualDistrib R U (linearDual R L)) ▷
        (U ⊗ linearDual R L) ≫ linearHomComplexEvaluation R (U ⊗ linearDual R L) =
      (α_ _ _ _).hom ≫ L ◁ (α_ _ _ _).inv ≫ L ◁ linearHomComplexEvaluation R U ▷ _ ≫
        L ◁ (λ_ _).hom ≫ linearHomComplexRightEvaluation R L := by
  rw [comp_whiskerRight, Category.assoc,
    linearHomComplexDualDistrib_whiskerRight_comp_linearHomComplexEvaluation,
    ← bidualHom_whiskerRight_comp_linearHomComplexEvaluation]
  -- Move the bidual map past the contraction of `U∨ ⊗ U`; the two presentations of `L∨∨` are
  -- definitionally equal.
  erw [associator_naturality_left_assoc]
  simp only [whisker_exchange_assoc]
  rfl

/-- **The right evaluation of `U ⊗ L∨` against `L ⊗ U∨`.** Map `L ⊗ U∨` to the dual of
`m = U ⊗ L∨` by the bidual map of `L` and the comparison `L∨∨ ⊗ U∨ ⟶ (U ⊗ L∨)∨`. Then the right
evaluation of `m` against it is the nested contraction: `L∨ ⊗ L` by the evaluation of `L`, then
`U ⊗ U∨` by the right evaluation of `U`. -/
theorem whiskerLeft_bidualHom_dualDistrib_comp_linearHomComplexRightEvaluation
    (U L : CochainComplex (ModuleCat.{v} R) ℤ) [IsIso (linearHomComplexDualTensor R U U)]
    [IsIso (linearHomComplexDualTensor R L L)] :
    (U ⊗ linearDual R L) ◁
        (bidualHom L ▷ linearDual R U ≫ linearHomComplexDualDistrib R U (linearDual R L)) ≫
          linearHomComplexRightEvaluation R (U ⊗ linearDual R L) =
      (α_ _ _ _).hom ≫ U ◁ (α_ _ _ _).inv ≫ U ◁ linearHomComplexEvaluation R L ▷ _ ≫
        U ◁ (λ_ _).hom ≫ linearHomComplexRightEvaluation R U := by
  let := exactPairingLinearHomComplex U
  let := exactPairingLinearHomComplex L
  let := exactPairing_swap L (linearDual R L)
  -- The braided evaluation of the tensor product of the pairings `(U, U∨)` and `(L∨, L)`.
  have h := braiding_comp_tensor_evaluation U (linearDual R U) (linearDual R L) L
  rw [ExactPairing.tensor_evaluation_eq_comp, exactPairing_swap_evaluation] at h
  erw [exactPairing_evaluation_eq_linearHomComplexEvaluation U,
    exactPairing_evaluation_eq_linearHomComplexEvaluation L] at h
  rw [← linearHomComplexRightEvaluation_def, ← linearHomComplexRightEvaluation_def] at h
  -- Unbraid the right evaluation of `U ⊗ L∨`, evaluate the dual of the tensor product as the
  -- tensor product pairing, and trade the bidual map for the right evaluation of `L`.
  rw [linearHomComplexRightEvaluation_def (U ⊗ linearDual R L)]
  erw [braiding_naturality_right_assoc]
  rw [bidualHom_dualDistrib_whiskerRight_comp_linearHomComplexEvaluation]
  refine h.trans ?_
  -- In the symmetric category of complexes the double braidings are identities.
  rw [linearHomComplexRightEvaluation_def L, ← SymmetricCategory.braiding_swap_eq_inv_braiding]
  simp only [Iso.hom_inv_id, SymmetricCategory.symmetry_assoc, whiskerLeft_id]
  monoidal

end TauCeti
