/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight
public import TauCeti.Algebra.Coalgebra.Comodule.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight.Exact
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.BaseChange

/-!
# Base change of the weight filtration of a cocharacter

Let `l` be a cocharacter of an affine group `G = Spec H` over `R`, let `V` be a representation of
`G` and let `S` be a commutative `R`-algebra. The base-changed cocharacter
(`BialgHom.baseChangeCocharacter`) grades and filters the representation `S ⊗[R] V` of the
base-changed group (`TauCeti.Comodule.baseChange`). This grading and filtration are the scalar
extensions of those of `V`:

* the projection of `S ⊗[R] V` onto weight `a` is `id ⊗ pₐ`
  (`BialgHom.cocharacterWeightProj_baseChange`);
* the weight space of weight `a` is the image of `S ⊗[R] Vₐ`
  (`BialgHom.cocharacterWeightSpace_baseChange`);
* the filtration step at `a` is the image of `S ⊗[R] Fᵃ V`
  (`BialgHom.weightFiltration_baseChange`). It consists of the elements whose components of
  weights below `a` vanish (`BialgHom.mem_baseChange_weightFiltration_iff`). Each element of it is
  the sum of its component of weight `a` and an element of the next step
  (`BialgHom.exists_eq_baseChange_cocharacterWeightProj_add`).

A cocharacter `l` of the base-changed group is a point of `G` with values in `S[T;T⁻¹]`. The weights
of `S ⊗[R] V` for `l` are read off from the action of this point on `S[T;T⁻¹] ⊗[R] V`
(`BialgHom.mem_cocharacterWeightSpace_baseChange_iff_endOfPoint`).

The base change of a cocharacter of the base-changed group along `S → T` is a cocharacter over `T`.
Its filtration of `T ⊗[R] V = T ⊗[S] (S ⊗[R] V)` is the scalar extension of the filtration of
`S ⊗[R] V` (`BialgHom.cancelBaseChange_mem_weightFiltration_iff`).

An automorphism `σ` of `S` over `R` carries the weight projections of `S ⊗[R] V` for a cocharacter
of the base-changed group to those for its transport by `σ`
(`BialgHom.smul_cocharacterWeightProj`).

If `S` is a ring, two elements of the filtration step at `a` in `S ⊗[R] V` agree modulo the next
step exactly when `id ⊗ pₐ` takes the same value on them
(`BialgHom.sub_mem_baseChange_weightFiltration_iff`).

The base may be a commutative semiring. Neither flatness of `S` over `R` nor finiteness of
`V` is needed.

## References

* P. Ziegler, *Graded and filtered fiber functors on Tannakian categories*, arXiv:1111.1981v4,
  §4.1 and Definition 4.4(iv), for the pullback of filtered sheaves and filtered fibre functors.
-/

public section

open TauCeti TauCeti.DiagonalizableGroup
open scoped TensorProduct

namespace BialgHom

variable {R H : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H]
  (l : H →ₐc[R] LaurentPolynomial R) (S : Type*) [CommSemiring S] [Algebra R S]
  (V : Type*) [AddCommMonoid V] [Module R V] [Comodule R H V]

/-- **Weight projections commute with base change.** The projection of `S ⊗[R] V` onto weight `a`
for the base-changed cocharacter is the scalar extension of the projection of `V` onto weight
`a`. -/
@[simp]
theorem cocharacterWeightProj_baseChange (a : ℤ) :
    letI := Comodule.baseChange (R := R) (H := H) (M := V) S
    (l.baseChangeCocharacter S).cocharacterWeightProj (S ⊗[R] V) a =
      (l.cocharacterWeightProj V a).baseChange S := by
  let _ := Comodule.baseChange (R := R) (H := H) (M := V) S
  rw [cocharacterWeightProj_def, cocharacterWeightProj_def]
  exact convolutionAction_convPrecomp_monoidCoeff_baseChange V _ _
    (l.coeff_toMultiplicativeBialgEquiv_baseChangeCocharacter_one_tmul S) _

/-- **Weight spaces commute with base change.** The weight space of weight `a` in `S ⊗[R] V` for
the base-changed cocharacter is the scalar extension of the weight space of weight `a` in `V`. -/
@[simp]
theorem cocharacterWeightSpace_baseChange (a : ℤ) :
    letI := Comodule.baseChange (R := R) (H := H) (M := V) S
    (l.baseChangeCocharacter S).cocharacterWeightSpace (S ⊗[R] V) a =
      (l.cocharacterWeightSpace V a).baseChange S := by
  let _ := Comodule.baseChange (R := R) (H := H) (M := V) S
  rw [cocharacterWeightSpace_def, cocharacterWeightSpace_def]
  exact weightSpace_baseChange V _ _
    (l.coeff_toMultiplicativeBialgEquiv_baseChangeCocharacter_one_tmul S) _

/-- **The weight filtration commutes with base change.** The filtration step at `a` in
`S ⊗[R] V` for the base-changed cocharacter is the scalar extension of the filtration step at `a`
in `V`. -/
@[simp]
theorem weightFiltration_baseChange (a : ℤ) :
    letI := Comodule.baseChange (R := R) (H := H) (M := V) S
    (l.baseChangeCocharacter S).weightFiltration (S ⊗[R] V) a =
      (l.weightFiltration V a).baseChange S := by
  let _ := Comodule.baseChange (R := R) (H := H) (M := V) S
  simp only [weightFiltration_def, Submodule.baseChange_iSup, cocharacterWeightSpace_baseChange]

variable {S V} in
/-- **Weights of a scalar extension in terms of the original representation.** Let `l` be a
cocharacter over `S` of the base-changed group. It is a point of the original group with values in
`S[T;T⁻¹]`, and a vector of `S ⊗[R] V` has weight `n` exactly when this point multiplies its image
in `S[T;T⁻¹] ⊗[R] V` by `Tⁿ`. -/
theorem mem_cocharacterWeightSpace_baseChange_iff_endOfPoint
    (l : S ⊗[R] H →ₐc[S] LaurentPolynomial S) {n : ℤ} {u : S ⊗[R] V} :
    letI := Comodule.baseChange (R := R) (H := H) (M := V) S
    u ∈ l.cocharacterWeightSpace (S ⊗[R] V) n ↔
      Comodule.endOfPoint V
          ((AlgHom.liftEquiv R S H (LaurentPolynomial S)).symm l.toAlgHom)
          ((IsScalarTower.toAlgHom R S (LaurentPolynomial S)).toLinearMap.rTensor V u) =
        (LaurentPolynomial.T n : LaurentPolynomial S) •
          (IsScalarTower.toAlgHom R S (LaurentPolynomial S)).toLinearMap.rTensor V u := by
  let _ := Comodule.baseChange (R := R) (H := H) (M := V) S
  rw [mem_cocharacterWeightSpace_iff_endOfPoint,
    ← Comodule.endOfPoint_liftEquiv_one_tmul_eq_tmul_iff, Equiv.apply_symm_apply]

variable {S V} in
/-- **The weight filtration in a tower of scalar extensions.** Let `l` be a cocharacter over `S` of
the base-changed group and let `T` be an `S`-algebra. For the base change of `l` to `T`, an element
of `T ⊗[S] (S ⊗[R] V) = T ⊗[R] V` lies in the filtration step at `a` exactly when it lies in the
scalar extension of the filtration step at `a` of `S ⊗[R] V` for `l`. -/
theorem cancelBaseChange_mem_weightFiltration_iff {T : Type*} [CommSemiring T] [Algebra R T]
    [Algebra S T] [IsScalarTower R S T] (l : S ⊗[R] H →ₐc[S] LaurentPolynomial S) {a : ℤ}
    {x : T ⊗[S] (S ⊗[R] V)} :
    letI := Comodule.baseChange (R := R) (H := H) (M := V) S
    letI := Comodule.baseChange (R := R) (H := H) (M := V) T
    TensorProduct.AlgebraTensorModule.cancelBaseChange R S T T V x ∈
        ((l.baseChangeCocharacter T).comp (Bialgebra.TensorProduct.baseChangeTowerBialgEquiv
          R S H T).symm.toBialgHom).weightFiltration (T ⊗[R] V) a ↔
      x ∈ (l.weightFiltration (S ⊗[R] V) a).baseChange T := by
  let _ := Comodule.baseChange (R := R) (H := H) (M := V) S
  let _ := Comodule.baseChange (R := R) (H := H) (M := V) T
  let _ := Comodule.baseChange (R := S) (H := S ⊗[R] H) (M := S ⊗[R] V) T
  let e := Bialgebra.TensorProduct.baseChangeTowerBialgEquiv R S H T
  let c := TensorProduct.AlgebraTensorModule.cancelBaseChange R S T T V
  let l' := (l.baseChangeCocharacter T).comp e.symm.toBialgHom
  have hl : l'.comp e.toBialgHom = l.baseChangeCocharacter T := by
    ext x
    simp [l']
  have hT := l'.weightFiltration_corestrict (M := T ⊗[S] (S ⊗[R] V)) e.toBialgHom a
  rw [hl, l.weightFiltration_baseChange] at hT
  have he : e.toBialgHom.toCoalgHom.toLinearMap =
      (TensorProduct.AlgebraTensorModule.cancelBaseChange R S T T H).toLinearMap := by
    ext
    simp [e]
  -- over `T ⊗[R] H`, the isomorphism `c` is a morphism of comodules
  let I : Comodule T (T ⊗[R] H) (T ⊗[S] (S ⊗[R] V)) :=
    Comodule.Corestrict e.toBialgHom.toCoalgHom
  let f : Comodule.Hom T (T ⊗[R] H) (T ⊗[S] (S ⊗[R] V)) (T ⊗[R] V) :=
    { toLinearMap := c.toLinearMap
      map_coact := LinearMap.ext fun x ↦ by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          Comodule.coact_cancelBaseChange, Comodule.corestrict_coact_apply, he,
          ← LinearMap.comp_apply (TensorProduct.map _ _), ← TensorProduct.map_comp,
          LinearMap.comp_id, LinearMap.id_comp] }
  have hf (y) : f y = c y := rfl -- by definition of `f`
  rw [← hT, l'.weightFiltration_eq_comap_of_injective f c.injective a, Submodule.mem_comap,
    Comodule.Hom.coe_toLinearMap, hf]

variable {S V} in
/-- An element of `S ⊗[R] V` belongs to the scalar extension of the filtration step at `a` exactly
when its components of weights below `a` vanish. -/
theorem mem_baseChange_weightFiltration_iff {a : ℤ} {x : S ⊗[R] V} :
    x ∈ (l.weightFiltration V a).baseChange S ↔
      ∀ i < a, (l.cocharacterWeightProj V i).baseChange S x = 0 := by
  let _ := Comodule.baseChange (R := R) (H := H) (M := V) S
  rw [← weightFiltration_baseChange, mem_weightFiltration_iff]
  simp only [cocharacterWeightProj_baseChange]

variable {S V} in
/-- The component of weight `a` lies in the scalar extension of the weight space of weight `a`. -/
theorem baseChange_cocharacterWeightProj_mem (a : ℤ) (x : S ⊗[R] V) :
    (l.cocharacterWeightProj V a).baseChange S x ∈ (l.cocharacterWeightSpace V a).baseChange S := by
  let _ := Comodule.baseChange (R := R) (H := H) (M := V) S
  rw [← l.cocharacterWeightProj_baseChange, ← l.cocharacterWeightSpace_baseChange]
  exact cocharacterWeightProj_mem _ a x

variable {S V} in
/-- The projection onto weight `a` fixes the scalar extension of the weight space of weight `a`. -/
theorem baseChange_cocharacterWeightProj_of_mem {a : ℤ} {x : S ⊗[R] V}
    (hx : x ∈ (l.cocharacterWeightSpace V a).baseChange S) :
    (l.cocharacterWeightProj V a).baseChange S x = x := by
  let _ := Comodule.baseChange (R := R) (H := H) (M := V) S
  rw [← l.cocharacterWeightSpace_baseChange] at hx
  rw [← l.cocharacterWeightProj_baseChange, cocharacterWeightProj_of_mem _ hx]

variable {S V} in
/-- The projection onto weight `a` vanishes on the scalar extension of each other weight space. -/
theorem baseChange_cocharacterWeightProj_of_mem_of_ne {a b : ℤ} (h : a ≠ b) {x : S ⊗[R] V}
    (hx : x ∈ (l.cocharacterWeightSpace V b).baseChange S) :
    (l.cocharacterWeightProj V a).baseChange S x = 0 := by
  let _ := Comodule.baseChange (R := R) (H := H) (M := V) S
  rw [← l.cocharacterWeightSpace_baseChange] at hx
  rw [← l.cocharacterWeightProj_baseChange, cocharacterWeightProj_of_mem_of_ne _ h hx]

variable {S V} in
/-- An element of the filtration step at `a` in `S ⊗[R] V` is the sum of its component of weight `a`
and an element of the next step. -/
theorem exists_eq_baseChange_cocharacterWeightProj_add {a : ℤ} {x : S ⊗[R] V}
    (hx : x ∈ (l.weightFiltration V a).baseChange S) :
    ∃ y ∈ (l.weightFiltration V (a + 1)).baseChange S,
      x = (l.cocharacterWeightProj V a).baseChange S x + y := by
  let _ := Comodule.baseChange (R := R) (H := H) (M := V) S
  simp only [← l.weightFiltration_baseChange, ← l.cocharacterWeightProj_baseChange] at hx ⊢
  exact exists_eq_cocharacterWeightProj_add _ hx

variable {V} in
/-- Two elements of the filtration step at `a` in `S ⊗[R] V` agree modulo the next step exactly
when they have the same component of weight `a`. -/
theorem sub_mem_baseChange_weightFiltration_iff {S : Type*} [CommRing S] [Algebra R S] {a : ℤ}
    {x y : S ⊗[R] V} (hx : x ∈ (l.weightFiltration V a).baseChange S)
    (hy : y ∈ (l.weightFiltration V a).baseChange S) :
    x - y ∈ (l.weightFiltration V (a + 1)).baseChange S ↔
      (l.cocharacterWeightProj V a).baseChange S x =
        (l.cocharacterWeightProj V a).baseChange S y := by
  let _ := Comodule.baseChange (R := R) (H := H) (M := V) S
  have hxy := Submodule.sub_mem _ hx hy
  rw [← l.weightFiltration_baseChange] at hxy ⊢
  rw [← cocharacterWeightProj_eq_zero_iff_of_mem_weightFiltration _ hxy,
    l.cocharacterWeightProj_baseChange, map_sub, sub_eq_zero]

variable {S} in
/-- **Weight projections and scalar automorphisms.** On the scalar extension `S ⊗ V` of a
representation `V`, an automorphism `σ` of `S` over `R` carries the projection to weight `n` for the
cocharacter `l` to the projection to weight `n` for `σ l`. -/
theorem smul_cocharacterWeightProj (σ : S ≃ₐ[R] S) (l : S ⊗[R] H →ₐc[S] LaurentPolynomial S)
    (n : ℤ) (x : S ⊗[R] V) :
    letI := Comodule.baseChange (R := R) (H := H) (M := V) S
    σ • l.cocharacterWeightProj (S ⊗[R] V) n x =
      (l.scalarConjCocharacter σ).cocharacterWeightProj (S ⊗[R] V) n (σ • x) := by
  let _ := Comodule.baseChange (R := R) (H := H) (M := V) S
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, ScalarAut.smul_add_tensor, hx, hy]
  | tmul s v =>
    rw [ScalarAut.smul_tmul, TensorProduct.tmul_eq_smul_one_tmul s,
      TensorProduct.tmul_eq_smul_one_tmul (σ s), map_smul, map_smul, ScalarAut.smul_smulₛₗ,
      cocharacterWeightProj_apply, cocharacterWeightProj_apply]
    congr 1
    simp only [Comodule.baseChange_coact, Comodule.baseChangeCoact_tmul]
    induction Comodule.coact (R := R) (C := H) v using TensorProduct.inductionOn with
    | add x y hx hy =>
      simp only [TensorProduct.tmul_add, map_add, ScalarAut.smul_add_tensor, hx, hy]
    | tmul v h => simp [ScalarAut.smul_smulₛₗ]

end BialgHom
