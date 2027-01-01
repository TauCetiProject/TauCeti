/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Weight.Grading
public import TauCeti.RingTheory.Idempotented.Basic

/-!
# The modified form of the specialized integral form

Let `R` be a commutative `ℤ[v, v⁻¹]`-algebra and `U_R` the specialization of Lusztig's integral
form. The modified form of `U_R` is `⨁_μ U_R 1_μ`, with the product `(u 1_μ) x = u x_μ`, where `x_μ`
is the component of `x` of left weight `μ`. It is an associative `R`-algebra, in general without a
unit; the `1_μ` are orthogonal idempotents, and their finite sums are local units.

The product is a case of a general action. Let `M` be a `U_R`-module with a weight grading. Then the
modified form acts on `M` by `(u 1_μ) m = u m_μ`, where `m_μ` is the component of `m` of weight `μ`:
the map `x ↦ x m` is the one given by the universal property of the summands `U_R 1_μ`. The modified
form is itself such a module, and the product is this action.

The summands are defined over every `R`, by a presentation. For `R = ℤ[v, v⁻¹]` this is Lusztig's
subalgebra of the modified form over `ℚ(v)`; see `ModifiedForm.map_injective` and
`ModifiedForm.range_map` in `ModifiedForm/BaseChange.lean`.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.ModifiedForm D R`: the modified form `⨁_μ U_R 1_μ`.
* `TauCeti.QuantizedEnvelopingAlgebra.ModifiedForm.toDirectSum`: the modified form as a direct sum.
* `TauCeti.QuantizedEnvelopingAlgebra.ModifiedForm.lift`: `U_R`-linear maps out of the modified form
  are the families of `U_R`-linear maps out of the `U_R 1_μ`.
* `TauCeti.QuantizedEnvelopingAlgebra.IsWeightGrading.act`: the action of the modified form on a
  module with a weight grading.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.ModifiedForm.addMonoidHom_ext`: an additive map out of the
  modified form is determined by its values on the `u 1_μ`.
* `TauCeti.QuantizedEnvelopingAlgebra.IsWeightGrading.act_mul`: the action is associative.
* `TauCeti.QuantizedEnvelopingAlgebra.ModifiedForm.idem_mul`,
  `TauCeti.QuantizedEnvelopingAlgebra.ModifiedForm.mul_idem`: left multiplication by `1_μ` is the
  projection to left weight `μ`, and right multiplication the projection to `U_R 1_μ`.
* `TauCeti.QuantizedEnvelopingAlgebra.ModifiedForm.smul_idem_mul_smul_idem`,
  `TauCeti.QuantizedEnvelopingAlgebra.ModifiedForm.smul_idem_mul_smul_idem_of_ne`: for homogeneous
  `u'`, the product of `u 1_μ` and `u' 1_κ` is `(u u') 1_κ` if `u'` maps weight `κ` to weight `μ`,
  and `0` otherwise.
* `TauCeti.QuantizedEnvelopingAlgebra.ModifiedForm.exists_finset_sum_idem_mul`: for each `x`, all
  large enough finite sums of the `1_μ` are two-sided units for `x`.
* The instances `NonUnitalRing (ModifiedForm D R)` and `IsIdempotented (ModifiedForm D R)`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Birkhäuser, 1993, Chapter 23.
-/

public section

open DirectSum LaurentPolynomial

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] [DecidableEq X]
  {D : CartanDatum ι X Y} {R : Type*} [CommRing R] [Algebra ℤ[T;T⁻¹] R]
  {M : Type*} [AddCommGroup M] [Module R M] [Module (IntegralFormBaseChange D R) M]
  [IsScalarTower R (IntegralFormBaseChange D R) M]

/-! ### The modified form as a module

The proofs in this section use that `ModifiedForm D R` is by definition the direct sum of the
`U_R 1_μ`, with `of` and `proj` its inclusions and projections. -/

variable (D R) in
/-- The modified form `⨁_μ U_R 1_μ` of `U_R`. It is a separate type, since its product is not the
componentwise one. -/
@[expose] def ModifiedForm : Type _ := ⨁ μ : X, WeightQuotient D R μ

namespace ModifiedForm

noncomputable instance : AddCommGroup (ModifiedForm D R) :=
  DirectSum.instAddCommGroup (β := fun μ : X => WeightQuotient D R μ)

noncomputable instance {T : Type*} [Semiring T] [Module T (IntegralFormBaseChange D R)]
    [IsScalarTower T (IntegralFormBaseChange D R) (IntegralFormBaseChange D R)] :
    Module T (ModifiedForm D R) :=
  inferInstanceAs (Module T (⨁ μ : X, WeightQuotient D R μ))

instance {T T' : Type*} [Semiring T] [Semiring T'] [SMul T T']
    [Module T (IntegralFormBaseChange D R)] [Module T' (IntegralFormBaseChange D R)]
    [IsScalarTower T (IntegralFormBaseChange D R) (IntegralFormBaseChange D R)]
    [IsScalarTower T' (IntegralFormBaseChange D R) (IntegralFormBaseChange D R)]
    [IsScalarTower T T' (IntegralFormBaseChange D R)] : IsScalarTower T T' (ModifiedForm D R) :=
  inferInstanceAs (IsScalarTower T T' (⨁ μ : X, WeightQuotient D R μ))

variable (D R) in
/-- The inclusion of the summand `U_R 1_μ`. -/
noncomputable def of (μ : X) :
    WeightQuotient D R μ →ₗ[IntegralFormBaseChange D R] ModifiedForm D R :=
  DirectSum.lof (IntegralFormBaseChange D R) X (fun μ => WeightQuotient D R μ) μ

variable (D R) in
/-- The projection to the summand `U_R 1_μ`. -/
noncomputable def proj (μ : X) :
    ModifiedForm D R →ₗ[IntegralFormBaseChange D R] WeightQuotient D R μ :=
  DirectSum.component (IntegralFormBaseChange D R) X (fun μ => WeightQuotient D R μ) μ

variable (D R) in
/-- The modified form as the direct sum of the `U_R 1_μ`, as a `U_R`-module. -/
noncomputable def toDirectSum :
    ModifiedForm D R ≃ₗ[IntegralFormBaseChange D R] ⨁ μ : X, WeightQuotient D R μ :=
  LinearEquiv.refl _ _

omit [DecidableEq X] in
@[simp] theorem toDirectSum_apply (x : ModifiedForm D R) (μ : X) :
    toDirectSum D R x μ = proj D R μ x := (rfl)

omit [DecidableEq X] in
@[simp] theorem proj_toDirectSum_symm (x : ⨁ μ : X, WeightQuotient D R μ) (μ : X) :
    proj D R μ ((toDirectSum D R).symm x) = x μ := (rfl)

variable (D R) in
/-- The idempotent `1_μ` of the modified form. -/
noncomputable def idem (μ : X) : ModifiedForm D R := of D R μ (weightGenerator D R μ)

theorem idem_def (μ : X) : idem D R μ = of D R μ (weightGenerator D R μ) := (rfl)

@[simp] theorem proj_of_same (μ : X) (x : WeightQuotient D R μ) : proj D R μ (of D R μ x) = x :=
  DirectSum.component.lof_self ..

theorem proj_of_ne {μ ν : X} (h : μ ≠ ν) (x : WeightQuotient D R μ) :
    proj D R ν (of D R μ x) = 0 :=
  (DirectSum.component.of (IntegralFormBaseChange D R) ν μ x).trans (dite_eq_right h)

@[simp] theorem toDirectSum_of (μ : X) (x : WeightQuotient D R μ) :
    toDirectSum D R (of D R μ x) = DirectSum.of (fun μ => WeightQuotient D R μ) μ x := by
  refine DFinsupp.ext fun ν => ?_
  rw [toDirectSum_apply]
  rcases eq_or_ne μ ν with rfl | h
  · rw [proj_of_same, DirectSum.of_eq_same]
  · rw [proj_of_ne h, DirectSum.of_eq_of_ne _ _ _ h.symm]

omit [DecidableEq X] in
/-- Elements of the modified form are equal if all their components are equal. -/
theorem ext_proj {x y : ModifiedForm D R} (h : ∀ μ, proj D R μ x = proj D R μ y) : x = y :=
  DFinsupp.ext h

omit [Module R M] [IsScalarTower R (IntegralFormBaseChange D R) M] in
/-- Two `U_R`-linear maps out of the modified form are equal if they agree on every `1_μ`. -/
@[ext]
theorem hom_ext {f g : ModifiedForm D R →ₗ[IntegralFormBaseChange D R] M}
    (h : ∀ μ, f (idem D R μ) = g (idem D R μ)) : f = g := by
  refine DirectSum.linearMap_ext _ fun μ => ?_
  refine LinearMap.ext_on (span_weightGenerator D R μ) ?_
  rintro _ rfl
  exact h μ

variable (M) in
/-- **The universal property of the direct sum.** The `U_R`-linear maps out of the modified form are
the families of `U_R`-linear maps out of the `U_R 1_μ`, by restriction to the summands. -/
noncomputable def lift : (∀ μ, WeightQuotient D R μ →ₗ[IntegralFormBaseChange D R] M) ≃ₗ[R]
    (ModifiedForm D R →ₗ[IntegralFormBaseChange D R] M) :=
  DFinsupp.lsum R (M := fun μ : X => WeightQuotient D R μ)

@[simp]
theorem lift_of (φ : ∀ μ, WeightQuotient D R μ →ₗ[IntegralFormBaseChange D R] M) (μ : X)
    (x : WeightQuotient D R μ) : lift M φ (of D R μ x) = φ μ x :=
  DFinsupp.lsum_single R φ μ x

@[simp]
theorem lift_symm_apply (g : ModifiedForm D R →ₗ[IntegralFormBaseChange D R] M) (μ : X) :
    (lift M).symm g μ = g ∘ₗ of D R μ :=
  LinearMap.ext fun x => by
    rw [LinearMap.comp_apply, ← lift_of ((lift M).symm g), LinearEquiv.apply_symm_apply]

/-- An additive predicate holds on the modified form if it holds on every `u 1_μ`. -/
@[elab_as_elim]
theorem induction_on {P : ModifiedForm D R → Prop} (x : ModifiedForm D R)
    (smul_idem : ∀ (μ : X) (u : IntegralFormBaseChange D R), P (u • idem D R μ))
    (add : ∀ x y, P x → P y → P (x + y)) : P x := by
  induction x using DirectSum.induction_on with
  | zero => exact zero_smul (IntegralFormBaseChange D R) (idem D R 0) ▸ smul_idem 0 0
  | of μ x =>
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have h := smul_idem μ u
    rwa [idem_def, ← map_smul, smul_weightGenerator] at h
  | add x y hx hy => exact add x y hx hy

/-- An additive map out of the modified form is determined by its values on the `u 1_μ`. -/
theorem addMonoidHom_ext {B : Type*} [AddZeroClass B] {f g : ModifiedForm D R →+ B}
    (h : ∀ (u : IntegralFormBaseChange D R) (μ : X), f (u • idem D R μ) = g (u • idem D R μ)) :
    f = g := by
  ext x
  induction x using induction_on with
  | smul_idem μ u => exact h u μ
  | add x y hx hy => rw [map_add, map_add, hx, hy]

variable (D R) in
/-- The grading of the modified form by left weights: `u 1_μ` has degree `ν + μ` if `u` has degree
`ν`. -/
noncomputable def grading : InternalGrading R (ModifiedForm D R) X :=
  InternalGrading.directSum fun μ => weightQuotientGrading D R μ

/-- An element has left weight `ν` exactly when all its components have degree `ν`. -/
theorem mem_grading_piece {ν : X} {x : ModifiedForm D R} :
    x ∈ (grading D R).piece ν ↔ ∀ μ, proj D R μ x ∈ (weightQuotientGrading D R μ).piece ν := by
  rw [grading, InternalGrading.directSum_piece]
  exact InternalGrading.mem_directSumPiece_iff _ _ _

/-- `1_μ` has left weight `μ`. -/
theorem idem_mem_grading (μ : X) : idem D R μ ∈ (grading D R).piece μ := by
  rw [mem_grading_piece]
  intro ν
  rcases eq_or_ne μ ν with rfl | h
  · simpa [idem_def] using weightGenerator_mem_weightQuotientGrading μ
  · rw [idem_def, proj_of_ne h]
    exact zero_mem _

variable (D R) in
/-- The grading of the modified form by left weights is a weight grading. -/
theorem isWeightGrading_grading : IsWeightGrading D (grading D R) := by
  have (μ : X) : IsScalarTower R (IntegralFormBaseChange D R) (WeightQuotient D R μ) :=
    inferInstance
  exact IsWeightGrading.directSum (N := fun μ => WeightQuotient D R μ)
    isWeightGrading_weightQuotientGrading

variable (D R) in
/-- `1_μ` is a vector of weight `μ` for the action of `U_R` on the modified form. -/
theorem idem_mem_toralWeightSpace (μ : X) :
    idem D R μ ∈ toralWeightSpace D R (ModifiedForm D R) μ :=
  (isWeightGrading_grading D R).piece_le μ (idem_mem_grading μ)

/-- If `u` has degree `ν`, then `u 1_μ` has left weight `μ + ν`. -/
theorem smul_idem_mem_grading {u : IntegralFormBaseChange D R} {ν : X}
    (hu : u ∈ (specializedGrading D R).piece ν) (μ : X) :
    u • idem D R μ ∈ (grading D R).piece (μ + ν) :=
  add_comm ν μ ▸ (isWeightGrading_grading D R).smul_mem hu (idem_mem_grading μ)

end ModifiedForm

/-! ### The action on a module with a weight grading -/

namespace IsWeightGrading

variable {G : InternalGrading R M X}

/-- The action of the modified form on a module with a weight grading, `(u 1_μ) m = u m_μ`, as a
function of `m` and then of the element of the modified form. -/
noncomputable def act (hG : IsWeightGrading D G) :
    M →ₗ[R] (ModifiedForm D R →ₗ[IntegralFormBaseChange D R] M) :=
  (ModifiedForm.lift M).toLinearMap ∘ₗ LinearMap.pi fun μ =>
    (weightQuotientHomEquiv M μ).symm.toLinearMap ∘ₗ Submodule.inclusion (hG.piece_le μ) ∘ₗ
      DirectSum.component R X (fun ν => G.piece ν) μ ∘ₗ (decomposeLinearEquiv G.piece).toLinearMap

/-- `1_μ` acts by the projection to degree `μ`. -/
@[simp]
theorem act_idem (hG : IsWeightGrading D G) (m : M) (μ : X) :
    hG.act m (ModifiedForm.idem D R μ) = decompose G.piece m μ := by
  rw [act, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, ModifiedForm.idem_def,
    ModifiedForm.lift_of]
  exact weightQuotientHomEquiv_symm_apply_weightGenerator _

/-- The action of an element of the modified form of left weight `ν` has values in degree `ν`. -/
theorem act_mem (hG : IsWeightGrading D G) (m : M) {ν : X} {x : ModifiedForm D R}
    (hx : x ∈ (ModifiedForm.grading D R).piece ν) : hG.act m x ∈ G.piece ν :=
  (ModifiedForm.isWeightGrading_grading D R).map_mem_piece hG (hG.act m) hx

/-- The action commutes with the projections to the degrees. -/
theorem act_decompose (hG : IsWeightGrading D G) (m : M) (x : ModifiedForm D R) (μ : X) :
    hG.act m (decompose (ModifiedForm.grading D R).piece x μ) =
      decompose G.piece (hG.act m x) μ :=
  DirectSum.map_decompose_shift (ModifiedForm.grading D R).piece G.piece
    (hG.act m).toAddMonoidHom id Function.injective_id (fun _ _ hx => hG.act_mem m hx) μ x

end IsWeightGrading

/-! ### The product -/

namespace ModifiedForm

/-- The product of the modified form: `(u 1_μ) x = u x_μ`. -/
noncomputable instance : Mul (ModifiedForm D R) :=
  ⟨fun x y => (isWeightGrading_grading D R).act y x⟩

theorem mul_def (x y : ModifiedForm D R) : x * y = (isWeightGrading_grading D R).act y x := (rfl)

/-- `(u x) y = u (x y)` for `u ∈ U_R`, and for scalars from any ring `T` that acts through `U_R`. -/
instance {T : Type*} [Semiring T] [Module T (IntegralFormBaseChange D R)]
    [IsScalarTower T (IntegralFormBaseChange D R) (IntegralFormBaseChange D R)] :
    IsScalarTower T (ModifiedForm D R) (ModifiedForm D R) :=
  ⟨fun t x y => by simp only [smul_eq_mul, mul_def, LinearMap.map_smul_of_tower]⟩

/-- Left multiplication by `1_μ` is the projection to left weight `μ`. -/
theorem idem_mul (μ : X) (x : ModifiedForm D R) :
    idem D R μ * x = decompose (grading D R).piece x μ := by
  rw [mul_def, IsWeightGrading.act_idem]

/-- An element has left weight `μ` exactly when `1_μ` fixes it from the left. -/
theorem mem_grading_piece_iff_idem_mul {μ : X} {x : ModifiedForm D R} :
    x ∈ (grading D R).piece μ ↔ idem D R μ * x = x := by
  rw [idem_mul]
  refine ⟨decompose_of_mem_same _, fun h => ?_⟩
  rw [← h]
  exact (decompose (grading D R).piece x μ).property

end ModifiedForm

/-- The action of the modified form is associative. -/
theorem IsWeightGrading.act_mul {G : InternalGrading R M X} (hG : IsWeightGrading D G) (m : M)
    (x y : ModifiedForm D R) : hG.act m (x * y) = hG.act (hG.act m y) x := by
  have h : hG.act m ∘ₗ (ModifiedForm.isWeightGrading_grading D R).act y = hG.act (hG.act m y) := by
    ext μ
    rw [LinearMap.comp_apply, act_idem, act_idem, act_decompose]
  exact LinearMap.congr_fun h x

namespace ModifiedForm

noncomputable instance : NonUnitalRing (ModifiedForm D R) where
  left_distrib x y z := by simp only [mul_def, map_add, LinearMap.add_apply]
  right_distrib x y z := by simp only [mul_def, map_add]
  zero_mul x := by simp only [mul_def, map_zero]
  mul_zero x := by simp only [mul_def, map_zero, LinearMap.zero_apply]
  mul_assoc x y z := by
    rw [mul_def (x * y) z, mul_def x (y * z), mul_def y z, IsWeightGrading.act_mul]

/-- The scalars from `R`, and those that act through `R`, commute with the product of the modified
form. -/
instance smulCommClass_base_self {T : Type*} [CommSemiring T] [Algebra T R] :
    SMulCommClass T (ModifiedForm D R) (ModifiedForm D R) :=
  ⟨fun t x y => by
    rw [← algebraMap_smul R t y, ← algebraMap_smul R t (x • y)]
    simp only [smul_eq_mul, mul_def, map_smul, LinearMap.smul_apply]⟩

/-- The `1_μ` are idempotent. -/
@[simp]
theorem idem_mul_idem_self (μ : X) : idem D R μ * idem D R μ = idem D R μ := by
  rw [idem_mul, decompose_of_mem_same _ (idem_mem_grading μ)]

/-- The `1_μ` are orthogonal. -/
theorem idem_mul_idem_of_ne {μ ν : X} (h : μ ≠ ν) : idem D R μ * idem D R ν = 0 := by
  rw [idem_mul, decompose_of_mem_ne _ (idem_mem_grading ν) h.symm]

/-- `(u 1_μ) x = u x` if `x` has left weight `μ`. -/
theorem smul_idem_mul_of_mem_grading (u : IntegralFormBaseChange D R) {μ : X}
    {x : ModifiedForm D R} (hx : x ∈ (grading D R).piece μ) : (u • idem D R μ) * x = u • x := by
  rw [smul_mul_assoc, mem_grading_piece_iff_idem_mul.1 hx]

/-- **The product of the modified form on homogeneous elements.** If `u'` has degree `ν`, then
`(u 1_(κ+ν)) (u' 1_κ) = (u u') 1_κ`. -/
theorem smul_idem_mul_smul_idem (u : IntegralFormBaseChange D R) {u' : IntegralFormBaseChange D R}
    {ν : X} (hu' : u' ∈ (specializedGrading D R).piece ν) (κ : X) :
    (u • idem D R (κ + ν)) * (u' • idem D R κ) = (u * u') • idem D R κ := by
  rw [smul_idem_mul_of_mem_grading u (smul_idem_mem_grading hu' κ), mul_smul]

/-- If `u'` has degree `ν` and `μ ≠ κ + ν`, then `(u 1_μ) (u' 1_κ) = 0`. -/
theorem smul_idem_mul_smul_idem_of_ne (u : IntegralFormBaseChange D R)
    {u' : IntegralFormBaseChange D R} {ν : X} (hu' : u' ∈ (specializedGrading D R).piece ν)
    {μ κ : X} (h : μ ≠ κ + ν) : (u • idem D R μ) * (u' • idem D R κ) = 0 := by
  rw [← mem_grading_piece_iff_idem_mul.1 (smul_idem_mem_grading hu' κ), smul_mul_assoc,
    ← mul_assoc, idem_mul_idem_of_ne h, zero_mul, smul_zero]

/-- Right multiplication by `1_μ` is the projection to the summand `U_R 1_μ`. -/
theorem mul_idem (x : ModifiedForm D R) (μ : X) : x * idem D R μ = of D R μ (proj D R μ x) := by
  have h : (isWeightGrading_grading D R).act (idem D R μ) = of D R μ ∘ₗ proj D R μ := by
    ext ν
    rw [← mul_def, LinearMap.comp_apply]
    rcases eq_or_ne ν μ with rfl | h
    · rw [idem_mul_idem_self, idem_def, proj_of_same]
    · rw [idem_mul_idem_of_ne h, idem_def ν, proj_of_ne h, map_zero]
  exact LinearMap.congr_fun h x

/-- For each `x`, the sum of the `1_μ` over a large enough finite set is a two-sided unit for
`x`. -/
theorem exists_finset_sum_idem_mul (x : ModifiedForm D R) :
    ∃ S : Finset X, ∀ T, S ⊆ T → (∑ μ ∈ T, idem D R μ) * x = x ∧ x * ∑ μ ∈ T, idem D R μ = x := by
  classical
  have hr : ∃ S : Finset X, ∀ T, S ⊆ T → x * ∑ μ ∈ T, idem D R μ = x := by
    induction x using induction_on with
    | smul_idem μ u =>
      refine ⟨{μ}, fun T hT => ?_⟩
      rw [smul_mul_assoc, Finset.mul_sum, Finset.sum_eq_single μ
        (fun ν _ hν => idem_mul_idem_of_ne hν.symm)
        (fun h => absurd (hT (Finset.mem_singleton_self μ)) h), idem_mul_idem_self]
    | add x y hx hy =>
      obtain ⟨S, hS⟩ := hx
      obtain ⟨S', hS'⟩ := hy
      refine ⟨S ∪ S', fun T hT => ?_⟩
      rw [add_mul, hS T (Finset.union_subset_left hT), hS' T (Finset.union_subset_right hT)]
  obtain ⟨S, hS⟩ := hr
  refine ⟨S ∪ (decompose (grading D R).piece x).support, fun T hT => ⟨?_, hS T
    (Finset.union_subset_left hT)⟩⟩
  simp only [Finset.sum_mul, idem_mul]
  conv_rhs => rw [← sum_support_decompose (grading D R).piece x]
  refine (Finset.sum_subset (Finset.union_subset_right hT) fun μ _ hμ => ?_).symm
  rw [DFinsupp.notMem_support_iff.1 hμ, Submodule.coe_zero]

/-- The modified form has local units, the finite sums of the `1_μ`. -/
instance : IsIdempotented (ModifiedForm D R) where
  exists_isIdempotentElem s := by
    classical
    choose S hS using exists_finset_sum_idem_mul (D := D) (R := R)
    refine ⟨∑ μ ∈ s.biUnion S, idem D R μ, ?_, fun x hx =>
      hS x _ (Finset.subset_biUnion_of_mem S hx)⟩
    rw [IsIdempotentElem, Finset.sum_mul]
    refine Finset.sum_congr rfl fun μ hμ => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single μ (fun ν _ hν => idem_mul_idem_of_ne hν.symm)
      (fun h => absurd hμ h), idem_mul_idem_self]

end ModifiedForm

end TauCeti.QuantizedEnvelopingAlgebra
