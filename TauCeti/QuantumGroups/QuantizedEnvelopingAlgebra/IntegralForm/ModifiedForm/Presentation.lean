/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.ModifiedForm.TriangularGenerators
import TauCeti.Algebra.Algebra.Subalgebra.Lattice
import TauCeti.Algebra.DirectSum.HomogeneousExtend
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.ModifiedForm.Generators
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Weight.Quotient.Triangular

/-!
# The presentation of the modified form

Let `A = ℤ[v, v⁻¹]`, let `R` be a commutative `A`-algebra and `U_R` the specialization of Lusztig's
integral form `U_A`. Suppose that `U_A⁺` is flat over `A`. This file proves that the modified form
`⨁_μ U_R 1_μ` is presented by the relations of `ModifiedFormRelations`, and also by those of
`ModifiedFormTriangularRelations`: a family of elements of an `R`-algebra `B` that satisfies the
relations is the image of the family in the modified form under exactly one homomorphism of
`R`-algebras. Neither the modified form nor `B` needs a unit, and nothing is asserted about units.

The second version is the presentation in McGerty's Lemma 2.2, with generators `u⁺ 1_μ u⁻` and
`u⁻ 1_μ u⁺` and with the module relations on both sides.

The homomorphism is constructed on one summand `U_R 1_μ` at a time, from the isomorphism
`(R ⊗ U_A⁻) ⊗ (R ⊗ U_A⁺) ≃ U_R 1_μ`. Flatness of `U_A⁺` is used for this isomorphism only. It holds
in finite type (`TauCeti.CartanDatum.IsFiniteType.projective_integralFormPositive`).

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.ModifiedFormRelations.lift`: the families in `B` that satisfy
  the relations of `1_μ`, `u⁺ 1_μ` and `u⁻ 1_μ` are the homomorphisms from the modified form to `B`.
* `TauCeti.QuantizedEnvelopingAlgebra.ModifiedFormTriangularRelations.lift`: the same for families
  that satisfy the relations of `u⁺ 1_μ u⁻` and `u⁻ 1_μ u⁺`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.ModifiedFormRelations.existsUnique_nonUnitalAlgHom`: the
  universal property for the generators `u⁺ 1_μ` and `u⁻ 1_μ`.
* `TauCeti.QuantizedEnvelopingAlgebra.ModifiedFormTriangularRelations.existsUnique_nonUnitalAlgHom`:
  the universal property for the generators `u⁺ 1_μ u⁻` and `u⁻ 1_μ u⁺`.
* `TauCeti.QuantizedEnvelopingAlgebra.ModifiedForm.linearMap_ext_triangular`: a linear map from the
  modified form is determined by its values on the `x y 1_μ`, with `x` a word in the `Fᵢ^(n)` and
  `y` a word in the `Eᵢ^(n)`. This does not need flatness.

## References

* K. McGerty, *Hall algebras and quantum Frobenius*, Duke Math. J. 154 (2010), Lemma 2.2.
* G. Lusztig, *Introduction to Quantum Groups*, Birkhäuser, 1993, §§23.1, 31.1.3.
-/

public section

open DirectSum LaurentPolynomial TensorProduct

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] [DecidableEq X]
  {D : CartanDatum ι X Y} {R : Type*} [CommRing R] [Algebra ℤ[T;T⁻¹] R]
  {B : Type*} [NonUnitalSemiring B] [Module R B] [IsScalarTower R B B] [SMulCommClass R B B]

/-! ### Maps that agree on the generators

The results of this section do not need that `U_A⁺` is flat. -/

/-- An `R`-linear map from the modified form is determined by its values on the elements
`x y 1_μ`, for `x` a word in the `Fᵢ^(n)` and `y` a word in the `Eᵢ^(n)`. -/
theorem ModifiedForm.linearMap_ext_triangular {M : Type*} [AddCommMonoid M] [Module R M]
    {f g : ModifiedForm D R →ₗ[R] M}
    (h : ∀ (μ : X) (w w' : List (ι × ℕ)),
      f ((negativeToForm D R R (w.map fun p => negativeDividedF D R p.1 p.2).prod *
          positiveToForm D R R (w'.map fun p => positiveDividedE D R p.1 p.2).prod) •
            idem D R μ) =
        g ((negativeToForm D R R (w.map fun p => negativeDividedF D R p.1 p.2).prod *
          positiveToForm D R R (w'.map fun p => positiveDividedE D R p.1 p.2).prod) •
            idem D R μ)) : f = g := by
  have hof (μ : X) (u : IntegralFormBaseChange D R) :
      u • idem D R μ = of D R μ (Submodule.Quotient.mk u) := by
    rw [idem_def, ← map_smul, smul_weightGenerator]
  have key (μ : X) : f ∘ₗ (of D R μ).restrictScalars R = g ∘ₗ (of D R μ).restrictScalars R := by
    rw [← LinearMap.cancel_right (weightQuotientTriangularMap_surjective D R μ)]
    refine TensorProduct.ext (LinearMap.ext_on_range
      (Algebra.span_range_list_prod_eq_top (adjoin_range_negativeDividedF D R)) fun w => ?_)
    refine LinearMap.ext_on_range
      (Algebra.span_range_list_prod_eq_top (adjoin_range_positiveDividedE D R)) fun w' => ?_
    simpa [hof] using h μ w w'
  refine LinearMap.toAddMonoidHom_injective (addMonoidHom_ext fun u μ => ?_)
  simpa [hof] using LinearMap.congr_fun (key μ) (Submodule.Quotient.mk u)

section MapInjective

variable {B : Type*} [NonUnitalNonAssocSemiring B] [Module R B]

/-- A homomorphism from the modified form is determined by its values on the `1_μ`, `u⁺ 1_μ` and
`u⁻ 1_μ`. -/
theorem modifiedFormRelations_map_injective :
    Function.Injective ((modifiedFormRelations D R).map (B' := B)) := by
  intro f g h
  refine ModifiedForm.nonUnitalAlgHom_ext (fun μ => ?_) (fun i n μ => ?_) fun i n μ => ?_
  · simpa using congrArg (fun r => r.idem μ) h
  · simpa using congrArg (fun r => r.positive μ (positiveDividedE D R i n)) h
  · simpa using congrArg (fun r => r.negative μ (negativeDividedF D R i n)) h

/-- A homomorphism from the modified form is determined by its values on the `u⁺ 1_μ u⁻` and
`u⁻ 1_μ u⁺`. -/
theorem modifiedFormTriangularRelations_map_injective :
    Function.Injective ((modifiedFormTriangularRelations D R).map (B' := B)) := fun f g h =>
  modifiedFormRelations_map_injective <| by
    simpa using congrArg ModifiedFormTriangularRelations.toModifiedFormRelations h

end MapInjective

namespace ModifiedFormRelations

/-! ### The linear map -/

variable [Module.Flat ℤ[T;T⁻¹] (integralFormPositive D (FractionRing ℤ[T;T⁻¹]))]
  (rel : ModifiedFormRelations D R B)

/-- The linear map `U_R 1_μ → B` with `x y 1_μ ↦ (x 1_(μ+ν)) (y 1_μ)`, for `x` in the negative half
and `y` of degree `ν` in the positive half. -/
private noncomputable def liftSummand (μ : X) : WeightQuotient D R μ →ₗ[R] B :=
  TensorProduct.lift (homogeneousExtend (positiveGrading D R).piece fun ν =>
    ((LinearMap.mul R B).compl₁₂ (rel.negative (μ + ν)) (rel.positive μ)).flip ∘ₗ
      ((positiveGrading D R).piece ν).subtype).flip ∘ₗ
    (weightQuotientTriangularEquiv D R μ).symm.toLinearMap

/-- The linear map from the modified form to `B` that is `liftSummand` on each summand. -/
private noncomputable def liftLinear : ModifiedForm D R →ₗ[R] B :=
  DirectSum.toModule R X B rel.liftSummand ∘ₗ
    ((ModifiedForm.toDirectSum D R).restrictScalars R).toLinearMap

private theorem liftLinear_of (μ : X) (x : WeightQuotient D R μ) :
    rel.liftLinear (ModifiedForm.of D R μ x) = rel.liftSummand μ x := by
  simp [liftLinear, ← DirectSum.lof_eq_of R, DirectSum.toModule_lof]

private theorem liftSummand_mk_mul (μ : X) (x : NegativeBaseChange D R) {ν : X}
    {y : PositiveBaseChange D R} (hy : y ∈ (positiveGrading D R).piece ν) :
    rel.liftSummand μ (Submodule.Quotient.mk (negativeToForm D R R x * positiveToForm D R R y)) =
      rel.negative (μ + ν) x * rel.positive μ y := by
  simp [liftSummand, homogeneousExtend_of_mem _ _ hy]

omit [Module.Flat ℤ[T;T⁻¹] (integralFormPositive D (FractionRing ℤ[T;T⁻¹]))] in
private theorem negative_mul_positive_eq_smul_idem (μ : X) (x : NegativeBaseChange D R) {ν : X}
    {y : PositiveBaseChange D R} (hy : y ∈ (positiveGrading D R).piece ν) :
    (modifiedFormRelations D R).negative (μ + ν) x * (modifiedFormRelations D R).positive μ y =
      (negativeToForm D R R x * positiveToForm D R R y) • ModifiedForm.idem D R μ := by
  rw [modifiedFormRelations_negative, modifiedFormRelations_positive,
    ModifiedForm.smul_idem_mul_smul_idem _ (positiveToForm_mem_specializedGrading R hy)]

private theorem liftLinear_negative_mul_positive (μ : X) (x : NegativeBaseChange D R) {ν : X}
    {y : PositiveBaseChange D R} (hy : y ∈ (positiveGrading D R).piece ν) :
    rel.liftLinear ((modifiedFormRelations D R).negative (μ + ν) x *
      (modifiedFormRelations D R).positive μ y) = rel.negative (μ + ν) x * rel.positive μ y := by
  rw [negative_mul_positive_eq_smul_idem μ x hy, ModifiedForm.idem_def, ← map_smul,
    smul_weightGenerator, liftLinear_of, liftSummand_mk_mul _ _ _ hy]

/-! ### The linear map is multiplicative -/

private theorem liftLinear_positive (μ : X) (u : PositiveBaseChange D R) :
    rel.liftLinear ((modifiedFormRelations D R).positive μ u) = rel.positive μ u := by
  have h : rel.liftLinear ∘ₗ (modifiedFormRelations D R).positive μ = rel.positive μ :=
    decompose_lhom_ext (positiveGrading D R).piece fun ν => LinearMap.ext fun y => by
      simp only [LinearMap.comp_apply, Submodule.subtype_apply]
      have h := rel.liftLinear_negative_mul_positive μ 1 y.property
      rwa [negative_one, negative_one, idem_mul_positive_of_mem _ _ y.property,
        idem_mul_positive_of_mem _ _ y.property] at h
  rw [← LinearMap.comp_apply, h]

private theorem liftLinear_negative_mul (κ : X) (u : NegativeBaseChange D R)
    (z : ModifiedForm D R) :
    rel.liftLinear ((modifiedFormRelations D R).negative κ u * z) =
      rel.negative κ u * rel.liftLinear z := by
  have h : rel.liftLinear ∘ₗ LinearMap.mulLeft R ((modifiedFormRelations D R).negative κ u) =
      LinearMap.mulLeft R (rel.negative κ u) ∘ₗ rel.liftLinear := by
    refine ModifiedForm.linearMap_ext_triangular fun μ w w' => ?_
    have hw := prod_map_negativeDividedF_mem_negativeGrading (D := D) (R := R) w
    have hy := prod_map_positiveDividedE_mem_positiveGrading (D := D) (R := R) w'
    rw [← negative_mul_positive_eq_smul_idem μ _ hy]
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
    rw [rel.liftLinear_negative_mul_positive μ _ hy, ← mul_assoc, ← mul_assoc,
      negative_mul_negative_of_mem _ _ _ _ hw, negative_mul_negative_of_mem _ _ _ _ hw]
    split_ifs
    · exact rel.liftLinear_negative_mul_positive μ _ hy
    · rw [zero_mul, zero_mul, map_zero]
  simpa only [LinearMap.comp_apply, LinearMap.mulLeft_apply] using LinearMap.congr_fun h z

private theorem liftLinear_negative (μ : X) (u : NegativeBaseChange D R) :
    rel.liftLinear ((modifiedFormRelations D R).negative μ u) = rel.negative μ u := by
  have h := rel.liftLinear_negative_mul μ u ((modifiedFormRelations D R).positive μ 1)
  rwa [rel.liftLinear_positive, positive_one, positive_one, negative_mul_idem,
    negative_mul_idem] at h

/-- If the linear map is compatible with left multiplication of `z` by all `Eᵢ^(a) 1_κ`, then the
same holds for the product of `Fⱼ^(b) 1_μ` and `z`. -/
private theorem liftLinear_positive_mul_negative_mul {z : ModifiedForm D R}
    (hz : ∀ i a κ, rel.liftLinear ((modifiedFormRelations D R).positive κ
      (positiveDividedE D R i a) * z) =
        rel.positive κ (positiveDividedE D R i a) * rel.liftLinear z)
    (i : ι) (a : ℕ) (κ : X) (j : ι) (b : ℕ) (μ : X) :
    rel.liftLinear ((modifiedFormRelations D R).positive κ (positiveDividedE D R i a) *
        ((modifiedFormRelations D R).negative μ (negativeDividedF D R j b) * z)) =
      rel.positive κ (positiveDividedE D R i a) *
        (rel.negative μ (negativeDividedF D R j b) * rel.liftLinear z) := by
  by_cases h : κ = μ - b • D.root j
  · subst h
    rw [← mul_assoc, ← mul_assoc]
    rcases eq_or_ne i j with rfl | hij
    · rw [positive_mul_negative, positive_mul_negative, Finset.sum_mul, Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [smul_mul_assoc, smul_mul_assoc, map_smul, mul_assoc, mul_assoc, liftLinear_negative_mul,
        hz]
    · rw [positive_mul_negative_of_ne _ hij, positive_mul_negative_of_ne _ hij, mul_assoc,
        mul_assoc, liftLinear_negative_mul, hz]
  · rw [sub_eq_add_neg] at h
    have hF := negativeDividedF_mem_negativeGrading (D := D) (R := R) j b
    rw [← mul_assoc, ← mul_assoc, positive_mul_negative_of_ne_of_mem _ h _ hF,
      positive_mul_negative_of_ne_of_mem _ h _ hF, zero_mul, zero_mul, map_zero]

private theorem liftLinear_positiveDividedE_mul (i : ι) (a : ℕ) (κ : X) (z : ModifiedForm D R) :
    rel.liftLinear ((modifiedFormRelations D R).positive κ (positiveDividedE D R i a) * z) =
      rel.positive κ (positiveDividedE D R i a) * rel.liftLinear z := by
  have h : rel.liftLinear ∘ₗ LinearMap.mulLeft R
      ((modifiedFormRelations D R).positive κ (positiveDividedE D R i a)) =
        LinearMap.mulLeft R (rel.positive κ (positiveDividedE D R i a)) ∘ₗ rel.liftLinear := by
    refine ModifiedForm.linearMap_ext_triangular fun μ w w' => ?_
    have hy := prod_map_positiveDividedE_mem_positiveGrading (D := D) (R := R) w'
    rw [← negative_mul_positive_eq_smul_idem μ _ hy]
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
    induction w generalizing i a κ with
    | nil =>
      rw [List.map_nil, List.prod_nil, negative_one, idem_mul_positive_of_mem _ _ hy,
        liftLinear_positive, positive_mul_positive_of_mem _ _ _ _ hy,
        positive_mul_positive_of_mem _ _ _ _ hy]
      split_ifs
      · exact rel.liftLinear_positive μ _
      · exact map_zero _
    | cons p w ih =>
      have hw := prod_map_negativeDividedF_mem_negativeGrading (D := D) (R := R) w
      rw [List.map_cons, List.prod_cons, negative_mul_of_mem _ _ _ hw, mul_assoc,
        rel.liftLinear_positive_mul_negative_mul ih, liftLinear_negative_mul,
        liftLinear_negative_mul, liftLinear_negative_mul]
  simpa only [LinearMap.comp_apply, LinearMap.mulLeft_apply] using LinearMap.congr_fun h z

private theorem liftLinear_mul (x z : ModifiedForm D R) :
    rel.liftLinear (x * z) = rel.liftLinear x * rel.liftLinear z := by
  have hx : x ∈ NonUnitalAlgebra.adjoin R (ModifiedForm.generators D R) := by
    rw [ModifiedForm.adjoin_generators]
    exact NonUnitalAlgebra.mem_top
  induction hx using NonUnitalAlgebra.adjoin_induction generalizing z with
  | mem x hx =>
    obtain ⟨μ, rfl⟩ | ⟨i, n, μ, rfl⟩ | ⟨i, n, μ, rfl⟩ := ModifiedForm.mem_generators_iff.1 hx
    · have h := rel.liftLinear_negative_mul μ 1 z
      rwa [← rel.liftLinear_negative, negative_one, modifiedFormRelations_idem] at h
    · have h := rel.liftLinear_positiveDividedE_mul i n μ z
      rwa [← rel.liftLinear_positive, modifiedFormRelations_positive,
        positiveToForm_positiveDividedE] at h
    · have h := rel.liftLinear_negative_mul μ (negativeDividedF D R i n) z
      rwa [← rel.liftLinear_negative, modifiedFormRelations_negative,
        negativeToForm_negativeDividedF] at h
  | add x y _ _ hx hy => rw [add_mul, map_add, hx, hy, map_add, add_mul]
  | zero => rw [zero_mul, map_zero, zero_mul]
  | mul x y _ _ hx hy => rw [mul_assoc, hx, hy, hx, mul_assoc]
  | smul r x _ hx => rw [smul_mul_assoc, map_smul, hx, map_smul, smul_mul_assoc]

/-! ### The universal property -/

/-- The homomorphism from the modified form to `B` for a family that satisfies the relations. -/
private noncomputable def liftHom : ModifiedForm D R →ₙₐ[R] B :=
  { rel.liftLinear with
    map_zero' := map_zero rel.liftLinear
    map_mul' := rel.liftLinear_mul }

private theorem liftHom_apply (x : ModifiedForm D R) : rel.liftHom x = rel.liftLinear x := (rfl)

private theorem map_liftHom : (modifiedFormRelations D R).map rel.liftHom = rel := by
  ext
  · rw [map_idem, liftHom_apply, ← negative_one, liftLinear_negative, negative_one]
  · rw [map_positive, liftHom_apply, liftLinear_positive]
  · rw [map_negative, liftHom_apply, liftLinear_negative]

/-- **The presentation of the modified form.** Suppose that `U_A⁺` is flat over `A = ℤ[v, v⁻¹]`. The
families of elements `1_μ`, `u⁺ 1_μ` and `u⁻ 1_μ` of an `R`-algebra `B` that satisfy the relations
of the modified form are the homomorphisms of `R`-algebras from the modified form to `B`. Neither
algebra needs a unit. -/
noncomputable def lift : ModifiedFormRelations D R B ≃ (ModifiedForm D R →ₙₐ[R] B) where
  toFun := liftHom
  invFun := (modifiedFormRelations D R).map
  left_inv := map_liftHom
  right_inv _ := modifiedFormRelations_map_injective (map_liftHom _)

@[simp]
theorem lift_symm_apply (f : ModifiedForm D R →ₙₐ[R] B) :
    lift.symm f = (modifiedFormRelations D R).map f := (rfl)

@[simp]
theorem map_lift : (modifiedFormRelations D R).map (lift rel) = rel := lift.symm_apply_apply rel

@[simp]
theorem lift_modifiedFormRelations_map (f : ModifiedForm D R →ₙₐ[R] B) :
    lift ((modifiedFormRelations D R).map f) = f := by
  rw [← lift_symm_apply, Equiv.apply_symm_apply]

@[simp]
theorem lift_idem (μ : X) : lift rel (ModifiedForm.idem D R μ) = rel.idem μ := by
  rw [← modifiedFormRelations_idem, ← map_idem, map_lift]

@[simp]
theorem lift_positiveToForm_smul_idem (μ : X) (u : PositiveBaseChange D R) :
    lift rel (positiveToForm D R R u • ModifiedForm.idem D R μ) = rel.positive μ u := by
  rw [← modifiedFormRelations_positive, ← map_positive, map_lift]

@[simp]
theorem lift_negativeToForm_smul_idem (μ : X) (u : NegativeBaseChange D R) :
    lift rel (negativeToForm D R R u • ModifiedForm.idem D R μ) = rel.negative μ u := by
  rw [← modifiedFormRelations_negative, ← map_negative, map_lift]

@[simp]
theorem lift_specializedDividedE_smul_idem (i : ι) (n : ℕ) (μ : X) :
    lift rel (specializedDividedE D R i n • ModifiedForm.idem D R μ) =
      rel.positive μ (positiveDividedE D R i n) := by
  rw [← positiveToForm_positiveDividedE (R := R), lift_positiveToForm_smul_idem]

@[simp]
theorem lift_specializedDividedF_smul_idem (i : ι) (n : ℕ) (μ : X) :
    lift rel (specializedDividedF D R i n • ModifiedForm.idem D R μ) =
      rel.negative μ (negativeDividedF D R i n) := by
  rw [← negativeToForm_negativeDividedF (R := R), lift_negativeToForm_smul_idem]

/-- The homomorphism of the image of a family under `f` is the composition with `f`. -/
theorem lift_map {B' : Type*} [NonUnitalSemiring B'] [Module R B'] [IsScalarTower R B' B']
    [SMulCommClass R B' B'] (f : B →ₙₐ[R] B') : lift (rel.map f) = f.comp (lift rel) := by
  rw [← Equiv.eq_symm_apply, lift_symm_apply, ← map_map, map_lift]

/-- The family in the modified form itself corresponds to the identity. -/
@[simp]
theorem lift_modifiedFormRelations :
    lift (modifiedFormRelations D R) = NonUnitalAlgHom.id R (ModifiedForm D R) := by
  rw [← Equiv.eq_symm_apply, lift_symm_apply, map_id]

/-- **The universal property of the modified form for the `u⁺ 1_μ` and `u⁻ 1_μ`.** Suppose that
`U_A⁺` is flat over `A = ℤ[v, v⁻¹]`, and that elements of an `R`-algebra `B`, not necessarily with a
unit, satisfy the relations of the `1_μ`, `u⁺ 1_μ` and `u⁻ 1_μ`. Then exactly one homomorphism of
`R`-algebras from the modified form to `B` maps all `u⁺ 1_μ` and `u⁻ 1_μ` to these elements. -/
theorem existsUnique_nonUnitalAlgHom : ∃! f : ModifiedForm D R →ₙₐ[R] B,
    (∀ μ u, f (positiveToForm D R R u • ModifiedForm.idem D R μ) = rel.positive μ u) ∧
      ∀ μ u, f (negativeToForm D R R u • ModifiedForm.idem D R μ) = rel.negative μ u := by
  refine ⟨lift rel, ⟨rel.lift_positiveToForm_smul_idem, rel.lift_negativeToForm_smul_idem⟩,
    fun f hf => ?_⟩
  rw [← Equiv.symm_apply_eq, lift_symm_apply]
  ext μ u
  · rw [← positive_one, ← rel.positive_one, map_positive, modifiedFormRelations_positive, hf.1]
  · rw [map_positive, modifiedFormRelations_positive, hf.1]
  · rw [map_negative, modifiedFormRelations_negative, hf.2]

end ModifiedFormRelations

namespace ModifiedFormTriangularRelations

variable [Module.Flat ℤ[T;T⁻¹] (integralFormPositive D (FractionRing ℤ[T;T⁻¹]))]
  (rel : ModifiedFormTriangularRelations D R B)

/-- **The presentation of the modified form by the `u⁺ 1_μ u⁻` and `u⁻ 1_μ u⁺`.** Suppose that
`U_A⁺` is flat over `A = ℤ[v, v⁻¹]`. The families of elements `u⁺ 1_μ u⁻` and `u⁻ 1_μ u⁺` of an
`R`-algebra `B` that satisfy the relations of the modified form are the homomorphisms of
`R`-algebras from the modified form to `B`. Neither algebra needs a unit. -/
noncomputable def lift :
    ModifiedFormTriangularRelations D R B ≃ (ModifiedForm D R →ₙₐ[R] B) :=
  (equiv D R B).trans ModifiedFormRelations.lift

theorem lift_apply : lift rel = ModifiedFormRelations.lift rel.toModifiedFormRelations := by
  rw [lift, Equiv.trans_apply, equiv_apply]

@[simp]
theorem lift_symm_apply (f : ModifiedForm D R →ₙₐ[R] B) :
    lift.symm f = (modifiedFormTriangularRelations D R).map f := by
  rw [Equiv.symm_apply_eq, lift_apply, toModifiedFormRelations_map,
    toModifiedFormRelations_modifiedFormTriangularRelations,
    ← ModifiedFormRelations.lift_symm_apply, Equiv.apply_symm_apply]

@[simp]
theorem map_lift : (modifiedFormTriangularRelations D R).map (lift rel) = rel := by
  rw [← lift_symm_apply, Equiv.symm_apply_apply]

@[simp]
theorem lift_modifiedFormTriangularRelations_map (f : ModifiedForm D R →ₙₐ[R] B) :
    lift ((modifiedFormTriangularRelations D R).map f) = f := by
  rw [← lift_symm_apply, Equiv.apply_symm_apply]

/-- The homomorphisms of a family `u⁺ 1_μ`, `u⁻ 1_μ` and of the corresponding family
`u⁺ 1_μ u⁻`, `u⁻ 1_μ u⁺` are equal. -/
@[simp]
theorem lift_equiv_symm (rel : ModifiedFormRelations D R B) :
    lift ((equiv D R B).symm rel) = ModifiedFormRelations.lift rel := by
  rw [lift_apply, toModifiedFormRelations_equiv_symm]

/-- The homomorphism of a family maps `u⁺ 1_μ u⁻` to the element for `u⁺ 1_μ u⁻`. The rule is tried
before the arguments are simplified, since simp rewrites `u⁺ 1_μ u⁻` for some `u⁻`. -/
@[simp↓]
theorem lift_posNeg (μ : X) (u : PositiveBaseChange D R) (u' : NegativeBaseChange D R) :
    lift rel ((modifiedFormTriangularRelations D R).posNeg μ u u') = rel.posNeg μ u u' := by
  rw [← map_posNeg, map_lift]

/-- The homomorphism of a family maps `u⁻ 1_μ u⁺` to the element for `u⁻ 1_μ u⁺`. The rule is tried
before the arguments are simplified, since simp rewrites `u⁻ 1_μ u⁺` for some `u⁺`. -/
@[simp↓]
theorem lift_negPos (μ : X) (u : NegativeBaseChange D R) (u' : PositiveBaseChange D R) :
    lift rel ((modifiedFormTriangularRelations D R).negPos μ u u') = rel.negPos μ u u' := by
  rw [← map_negPos, map_lift]

@[simp]
theorem lift_idem (μ : X) : lift rel (ModifiedForm.idem D R μ) = rel.posNeg μ 1 1 := by
  simp [lift_apply]

@[simp]
theorem lift_positiveToForm_smul_idem (μ : X) (u : PositiveBaseChange D R) :
    lift rel (positiveToForm D R R u • ModifiedForm.idem D R μ) = rel.posNeg μ u 1 := by
  simp [lift_apply]

@[simp]
theorem lift_negativeToForm_smul_idem (μ : X) (u : NegativeBaseChange D R) :
    lift rel (negativeToForm D R R u • ModifiedForm.idem D R μ) = rel.negPos μ u 1 := by
  simp [lift_apply]

@[simp]
theorem lift_specializedDividedE_smul_idem (i : ι) (n : ℕ) (μ : X) :
    lift rel (specializedDividedE D R i n • ModifiedForm.idem D R μ) =
      rel.posNeg μ (positiveDividedE D R i n) 1 := by
  simp [lift_apply]

@[simp]
theorem lift_specializedDividedF_smul_idem (i : ι) (n : ℕ) (μ : X) :
    lift rel (specializedDividedF D R i n • ModifiedForm.idem D R μ) =
      rel.negPos μ (negativeDividedF D R i n) 1 := by
  simp [lift_apply]

/-- The homomorphism of the image of a family under `f` is the composition with `f`. -/
theorem lift_map {B' : Type*} [NonUnitalSemiring B'] [Module R B'] [IsScalarTower R B' B']
    [SMulCommClass R B' B'] (f : B →ₙₐ[R] B') : lift (rel.map f) = f.comp (lift rel) := by
  rw [← Equiv.eq_symm_apply, lift_symm_apply, ← map_map, map_lift]

/-- The family in the modified form itself corresponds to the identity. -/
@[simp]
theorem lift_modifiedFormTriangularRelations :
    lift (modifiedFormTriangularRelations D R) = NonUnitalAlgHom.id R (ModifiedForm D R) := by
  rw [← Equiv.eq_symm_apply, lift_symm_apply, map_id]

/-- **The universal property of the modified form for the `u⁺ 1_μ u⁻` and `u⁻ 1_μ u⁺`.**
Suppose that `U_A⁺` is flat over `A = ℤ[v, v⁻¹]`, and that elements of an `R`-algebra `B`, not
necessarily with a unit, satisfy the relations of the `u⁺ 1_μ u⁻` and `u⁻ 1_μ u⁺`. Then exactly one
homomorphism of `R`-algebras from the modified form to `B` maps all `u⁺ 1_μ u⁻` and `u⁻ 1_μ u⁺` to
these elements. -/
theorem existsUnique_nonUnitalAlgHom : ∃! f : ModifiedForm D R →ₙₐ[R] B,
    (∀ μ u u', f ((modifiedFormTriangularRelations D R).posNeg μ u u') = rel.posNeg μ u u') ∧
      ∀ μ u u', f ((modifiedFormTriangularRelations D R).negPos μ u u') = rel.negPos μ u u' := by
  refine ⟨lift rel, ⟨rel.lift_posNeg, rel.lift_negPos⟩, fun f hf => ?_⟩
  rw [← Equiv.symm_apply_eq, lift_symm_apply]
  ext μ u u'
  · rw [map_posNeg, hf.1]
  · rw [map_negPos, hf.2]

end ModifiedFormTriangularRelations

end TauCeti.QuantizedEnvelopingAlgebra
