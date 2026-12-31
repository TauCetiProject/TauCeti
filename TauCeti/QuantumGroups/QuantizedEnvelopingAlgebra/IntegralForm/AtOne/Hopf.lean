/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HopfAlgebra.Primitive
public import TauCeti.Algebra.Bialgebra.Hom.Descend
public import TauCeti.Algebra.HopfAlgebra.Basic
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.AtOne.Basic
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Hopf
import TauCeti.Algebra.Bialgebra.NatAntidiagonal
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Generators

/-!
# The Hopf quotient of the specialized integral form by the torus

The quotient `IntegralFormAtOne D R` of the specialized integral form by all the relations
`K_y = 1` inherits its Hopf structure. Each `K_y` is group-like and its antipode is `K_(-y)`,
so the descent works at every parameter for which the specialized Hopf structure is available.
The hypothesis `IsIntegralFormTensorSeparated D R` holds in particular over every rational
algebra and, in finite type, over every coefficient ring (see
`TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Hopf.FiniteType`).

* `IntegralFormAtOne.mkBialgHom` is the quotient morphism.
* `IntegralFormAtOne.liftBialgHom` identifies bialgebra maps out of the quotient with bialgebra
  maps taking every toral generator to one. `IntegralFormAtOne.bialgHom_ext` gives uniqueness.
* `IntegralFormAtOne.isPrimitiveElem_simpleH` gives primitivity of the simple Cartan
  generators at every parameter.
* `IntegralFormAtOne.instIsCocomm` gives cocommutativity over the coefficient ring.
* At `v = 1`, the coproducts of the divided powers and toral binomials are the classical
  divided-power and Vandermonde sums. In particular the simple root vectors and the Cartan
  vectors of the full coweight lattice are primitive.

See G. Lusztig, *Finite dimensional Hopf algebras arising from quantized universal enveloping
algebras*, J. Amer. Math. Soc. 3 (1990), §6.7, for the simply laced, simply connected comparison.
-/

public section

open LaurentPolynomial Coalgebra HopfAlgebra Finset
open scoped TensorProduct

namespace TauCeti.QuantizedEnvelopingAlgebra.IntegralFormAtOne

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι]
  (D : CartanDatum ι X Y) (R : Type*) [CommRing R] [Algebra ℤ[T;T⁻¹] R]
  [IsIntegralFormTensorSeparated D R]

local notation "U" => IntegralFormBaseChange D R
local notation "Q" => IntegralFormAtOne D R

local notation "δ" => AlgHom.comp (Algebra.TensorProduct.map (mk D R) (mk D R))
  (Bialgebra.comulAlgHom R U)
local notation "ε" => Bialgebra.counitAlgHom R U

/-- The bialgebra structure descended along the quotient map. -/
noncomputable instance instBialgebra : Bialgebra R Q :=
  (mk D R).bialgebraOfSurjective (mk_surjective D R) _ _
    (lift_comp_mk D R ⟨δ, fun y => by simp [Algebra.TensorProduct.one_def]⟩)
    (lift_comp_mk D R ⟨ε, fun y => by simp⟩)

/-- The quotient map as a morphism of Hopf algebras. -/
noncomputable def mkBialgHom : U →ₐc[R] Q :=
  (mk D R).toBialgHomOfSurjective (mk_surjective D R) _ _
    (lift_comp_mk D R ⟨δ, fun y => by simp [Algebra.TensorProduct.one_def]⟩)
    (lift_comp_mk D R ⟨ε, fun y => by simp⟩)

@[simp] theorem mkBialgHom_toAlgHom : (mkBialgHom D R).toAlgHom = mk D R := by
  rw [mkBialgHom, AlgHom.toBialgHomOfSurjective_toAlgHom]

@[simp] theorem mkBialgHom_apply (x : U) : mkBialgHom D R x = mk D R x := by
  rw [mkBialgHom, AlgHom.toBialgHomOfSurjective_apply]

theorem mkBialgHom_surjective : Function.Surjective (mkBialgHom D R) := by
  simpa only [Function.Surjective, mkBialgHom_apply] using mk_surjective D R

/-- The Hopf structure induced by the specialized integral form on the quotient by `K_y = 1`. -/
noncomputable instance instHopfAlgebra : HopfAlgebra R Q := by
  let S : Q →ₐ[R] Qᵐᵒᵖ :=
    lift D R ⟨(AlgHom.op (mk D R)).comp (antipodeAlgHomOp R U), fun y => by simp⟩
  letI : HopfAlgebraStruct R Q :=
    { instBialgebra D R with
      antipode := (MulOpposite.opLinearEquiv R).symm.toLinearMap ∘ₗ S.toLinearMap }
  refine HopfAlgebra.ofSurjective (mkBialgHom D R) (mkBialgHom_surjective D R) ?_
  intro x
  -- Projecting the structure above applies the inverse of `opLinearEquiv` to the lift.
  suffices mk D R (antipode R x) = MulOpposite.unop (S (mk D R x)) by
    rw [mkBialgHom_apply, mkBialgHom_apply]
    exact this
  simp [S]

@[simp] theorem comul_mk (x : U) :
    comul (R := R) (mk D R x) =
      TensorProduct.map (mk D R).toLinearMap (mk D R).toLinearMap (comul x) := by
  simpa only [mkBialgHom_apply, ← BialgHom.toAlgHom_toLinearMap, mkBialgHom_toAlgHom,
    AlgHom.toLinearMap_eq_coe] using
    (CoalgHomClass.map_comp_comul_apply (mkBialgHom D R) x).symm

@[simp] theorem counit_mk (x : U) : counit (R := R) (mk D R x) = counit (R := R) x := by
  simpa only [mkBialgHom_apply] using CoalgHomClass.counit_comp_apply (mkBialgHom D R) x

@[simp] theorem antipode_mk (x : U) : antipode R (mk D R x) = mk D R (antipode R x) := by
  simpa only [mkBialgHom_apply] using (BialgHomClass.map_antipode (mkBialgHom D R) x).symm

section UniversalProperty

variable {B : Type*} [Semiring B] [Bialgebra R B]

/-- Bialgebra maps out of the quotient are determined by precomposition with the projection. -/
@[ext high] theorem bialgHom_ext {f g : Q →ₐc[R] B}
    (h : f.comp (mkBialgHom D R) = g.comp (mkBialgHom D R)) : f = g := by
  apply BialgHom.coe_toAlgHom_injective
  apply algHom_ext D R
  simpa only [BialgHom.comp_toAlgHom, mkBialgHom_toAlgHom] using
    congrArg BialgHom.toAlgHom h

/-- Bialgebra maps out of the quotient correspond to bialgebra maps on the specialized
integral form which send every `K_y` to one. -/
noncomputable def liftBialgHom :
    {f : U →ₐc[R] B // ∀ y, f (specializedK D R y) = 1} ≃ (Q →ₐc[R] B) where
  toFun f := (mkBialgHom D R).ofCompOfSurjective (mkBialgHom_surjective D R) f.val
    (lift D R ⟨f.val.toAlgHom, f.property⟩) (by rw [mkBialgHom_toAlgHom, lift_comp_mk])
  invFun g := ⟨g.comp (mkBialgHom D R), fun y => by simp⟩
  left_inv f := Subtype.ext (by simp only [BialgHom.ofCompOfSurjective_comp])
  right_inv g := by
    apply bialgHom_ext D R
    rw [BialgHom.ofCompOfSurjective_comp]

@[simp] theorem liftBialgHom_toAlgHom
    (f : {f : U →ₐc[R] B // ∀ y, f (specializedK D R y) = 1}) :
    (liftBialgHom D R f).toAlgHom = lift D R ⟨f.val.toAlgHom, f.property⟩ := by
  simp [liftBialgHom]

@[simp] theorem liftBialgHom_mk
    (f : {f : U →ₐc[R] B // ∀ y, f (specializedK D R y) = 1}) (x : U) :
    liftBialgHom D R f (mk D R x) = f.val x := by
  rw [← BialgHom.coe_toAlgHom, liftBialgHom_toAlgHom, lift_mk, BialgHom.coe_toAlgHom]

@[simp] theorem liftBialgHom_comp_mkBialgHom
    (f : {f : U →ₐc[R] B // ∀ y, f (specializedK D R y) = 1}) :
    (liftBialgHom D R f).comp (mkBialgHom D R) = f.val :=
  BialgHom.ext fun x => by rw [BialgHom.comp_apply, mkBialgHom_apply, liftBialgHom_mk]

@[simp] theorem liftBialgHom_symm_apply (g : Q →ₐc[R] B) :
    ((liftBialgHom D R).symm g).val = g.comp (mkBialgHom D R) := (rfl)

variable (f : {f : IntegralFormBaseChange D R →ₐc[R] B // ∀ y, f (specializedK D R y) = 1})

@[simp] theorem liftBialgHom_dividedE (i : ι) (n : ℕ) :
    liftBialgHom D R f (dividedE D R i n) = f.val (specializedDividedE D R i n) := by
  rw [dividedE_def, liftBialgHom_mk]

@[simp] theorem liftBialgHom_dividedF (i : ι) (n : ℕ) :
    liftBialgHom D R f (dividedF D R i n) = f.val (specializedDividedF D R i n) := by
  rw [dividedF_def, liftBialgHom_mk]

@[simp] theorem liftBialgHom_toralH (y : Y) :
    liftBialgHom D R f (toralH D R y) = f.val (specializedToralBinomial D R y 0 1) := by
  rw [toralH_def, liftBialgHom_mk]

@[simp] theorem liftBialgHom_simpleH (i : ι) :
    liftBialgHom D R f (simpleH D R i) = f.val (specializedSimpleToralBinomial D R i 1) := by
  rw [simpleH_def, liftBialgHom_mk]

end UniversalProperty

/-! ### The Hopf operations on generators -/

/-- The coproduct of a divided raising operator, with the toral factors removed. -/
theorem comul_dividedE (i : ι) (n : ℕ) :
    comul (R := R) (dividedE D R i n) =
      ∑ p ∈ antidiagonal n, algebraMap ℤ[T;T⁻¹] R (T (D.symmetrizer i : ℤ)) ^ (p.1 * p.2) •
        (dividedE D R i p.1 ⊗ₜ[R] dividedE D R i p.2) := by
  rw [dividedE_def, comul_mk, comul_specializedDividedE, map_sum,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun a _ => ?_
  rw [← algebraMap_smul R, map_smul, ← map_pow, T_pow, mul_comm _ (D.symmetrizer i : ℤ)]
  simp [dividedE_def]

/-- The coproduct of a divided lowering operator, with the toral factors removed. -/
theorem comul_dividedF (i : ι) (n : ℕ) :
    comul (R := R) (dividedF D R i n) =
      ∑ p ∈ antidiagonal n, algebraMap ℤ[T;T⁻¹] R (T (D.symmetrizer i : ℤ)) ^ (p.1 * p.2) •
        (dividedF D R i p.1 ⊗ₜ[R] dividedF D R i p.2) := by
  rw [dividedF_def, comul_mk, comul_specializedDividedF, map_sum,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun a _ => ?_
  rw [← algebraMap_smul R, map_smul, ← map_pow, T_pow, mul_comm _ (D.symmetrizer i : ℤ)]
  simp [dividedF_def]

/-- The coproduct of a shifted toral binomial. For zero shift, or at `v = 1`, this is the
ordinary Vandermonde sum. -/
theorem comul_mk_specializedToralBinomial (y : Y) (c : ℤ) (n : ℕ) :
    comul (R := R) (mk D R (specializedToralBinomial D R y c n)) =
      ∑ p ∈ antidiagonal n, algebraMap ℤ[T;T⁻¹] R (T (c * p.2)) •
        (mk D R (specializedToralBinomial D R y c p.1) ⊗ₜ[R]
          mk D R (specializedToralBinomial D R y 0 p.2)) := by
  rw [comul_mk, comul_specializedToralBinomial, map_sum,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun a _ => ?_
  rw [← algebraMap_smul R, map_smul]
  simp

/-- The simple raising generator is primitive, even before specializing `v` to one. -/
@[simp] theorem isPrimitiveElem_dividedE_one (i : ι) :
    Bialgebra.IsPrimitiveElem R (dividedE D R i 1) := by
  refine ⟨by simp [dividedE_def], ?_⟩
  rw [comul_dividedE]
  simp [Nat.sum_antidiagonal_succ]

/-- The simple lowering generator is primitive at every parameter. -/
@[simp] theorem isPrimitiveElem_dividedF_one (i : ι) :
    Bialgebra.IsPrimitiveElem R (dividedF D R i 1) := by
  refine ⟨by simp [dividedF_def], ?_⟩
  rw [comul_dividedF]
  simp [Nat.sum_antidiagonal_succ]

/-- The Cartan element of any coweight is primitive at every parameter. -/
@[simp] theorem isPrimitiveElem_toralH (y : Y) : Bialgebra.IsPrimitiveElem R (toralH D R y) := by
  refine ⟨by simp [toralH_def, signedLaurentQuantumBinomial_one_right], ?_⟩
  rw [toralH_def, comul_mk_specializedToralBinomial]
  simp [Nat.sum_antidiagonal_succ]

/-- The simple Cartan generator is primitive at every parameter. -/
@[simp] theorem isPrimitiveElem_simpleH (i : ι) :
    Bialgebra.IsPrimitiveElem R (simpleH D R i) := by
  refine ⟨by simp [simpleH_def], ?_⟩
  rw [simpleH_def, comul_mk, comul_specializedSimpleToralBinomial]
  simp [sum_range_succ]

@[simp] theorem comul_dividedE_one (i : ι) :
    comul (R := R) (dividedE D R i 1) =
      1 ⊗ₜ[R] dividedE D R i 1 + dividedE D R i 1 ⊗ₜ[R] 1 :=
  (isPrimitiveElem_dividedE_one D R i).comul_eq_tmul_add_tmul

@[simp] theorem comul_dividedF_one (i : ι) :
    comul (R := R) (dividedF D R i 1) =
      1 ⊗ₜ[R] dividedF D R i 1 + dividedF D R i 1 ⊗ₜ[R] 1 :=
  (isPrimitiveElem_dividedF_one D R i).comul_eq_tmul_add_tmul

@[simp] theorem comul_toralH (y : Y) :
    comul (R := R) (toralH D R y) =
      1 ⊗ₜ[R] toralH D R y + toralH D R y ⊗ₜ[R] 1 :=
  (isPrimitiveElem_toralH D R y).comul_eq_tmul_add_tmul

@[simp] theorem comul_simpleH (i : ι) :
    comul (R := R) (simpleH D R i) =
      1 ⊗ₜ[R] simpleH D R i + simpleH D R i ⊗ₜ[R] 1 :=
  (isPrimitiveElem_simpleH D R i).comul_eq_tmul_add_tmul

@[simp] theorem counit_simpleH (i : ι) : counit (R := R) (simpleH D R i) = 0 :=
  (isPrimitiveElem_simpleH D R i).counit_eq_zero

@[simp] theorem antipode_simpleH (i : ι) : antipode R (simpleH D R i) = -simpleH D R i :=
  Bialgebra.IsPrimitiveElem.antipode_eq_neg (R := R) (a := simpleH D R i)
    (isPrimitiveElem_simpleH D R i)

@[simp] theorem counit_dividedE (i : ι) {n : ℕ} (hn : n ≠ 0) :
    counit (R := R) (dividedE D R i n) = 0 := by
  simp [dividedE_def, hn]

@[simp] theorem counit_dividedF (i : ι) {n : ℕ} (hn : n ≠ 0) :
    counit (R := R) (dividedF D R i n) = 0 := by
  simp [dividedF_def, hn]

@[simp] theorem counit_toralH (y : Y) : counit (R := R) (toralH D R y) = 0 :=
  (isPrimitiveElem_toralH D R y).counit_eq_zero

@[simp] theorem antipode_toralH (y : Y) :
    antipode R (toralH D R y) = -toralH D R y :=
  Bialgebra.IsPrimitiveElem.antipode_eq_neg (R := R) (a := toralH D R y)
    (isPrimitiveElem_toralH D R y)

@[simp] theorem antipode_dividedE_one (i : ι) :
    antipode R (dividedE D R i 1) = -dividedE D R i 1 :=
  Bialgebra.IsPrimitiveElem.antipode_eq_neg (R := R) (a := dividedE D R i 1)
    (isPrimitiveElem_dividedE_one D R i)

@[simp] theorem antipode_dividedF_one (i : ι) :
    antipode R (dividedF D R i 1) = -dividedF D R i 1 :=
  Bialgebra.IsPrimitiveElem.antipode_eq_neg (R := R) (a := dividedF D R i 1)
    (isPrimitiveElem_dividedF_one D R i)

/-- The antipode of a divided raising operator, with the toral factor removed. -/
theorem antipode_dividedE (i : ι) (n : ℕ) :
    antipode R (dividedE D R i n) =
      ((-1 : R) ^ n * algebraMap ℤ[T;T⁻¹] R (T (D.symmetrizer i * (n * (n - 1)) : ℕ))) •
        dividedE D R i n := by
  rw [dividedE_def, antipode_mk, antipode_specializedDividedE, ← algebraMap_smul R]
  simp only [map_smul, map_mul, map_pow, map_neg, map_one, mk_specializedK, one_mul]

/-- The antipode of a divided lowering operator, with the toral factor removed. -/
theorem antipode_dividedF (i : ι) (n : ℕ) :
    antipode R (dividedF D R i n) =
      ((-1 : R) ^ n * algebraMap ℤ[T;T⁻¹] R (T (-(D.symmetrizer i * (n * (n - 1)) : ℕ)))) •
        dividedF D R i n := by
  rw [dividedF_def, antipode_mk, antipode_specializedDividedF, ← algebraMap_smul R]
  simp only [map_smul, map_mul, map_pow, map_neg, map_one, mk_specializedK, mul_one]

/-! ### Cocommutativity -/

private theorem comm_comul_toralBinomial (y : Y) (c : ℤ) (n : ℕ) :
    Algebra.TensorProduct.comm R Q Q (comul (mk D R (specializedToralBinomial D R y c n))) =
      comul (mk D R (specializedToralBinomial D R y c n)) := by
  let C := fun c n => mk D R (specializedToralBinomial D R y c n)
  let P := fun c n => Algebra.TensorProduct.comm R Q Q (comul (C c n)) = comul (C c n)
  have h₀ : ∀ t, P 0 t :=
    TauCeti.Bialgebra.comm_comul_apply_of_eq_sum_antidiagonal
      (Δ := Bialgebra.comulAlgHom R Q) (a := C 0) fun t => by
        simp [C, comul_mk_specializedToralBinomial, -comul_mk]
  -- In the Pascal recurrence the leading coefficient is a unit. Thus for fixed
  -- degree, symmetry at consecutive shifts is equivalent once it holds in lower degree.
  have step (d : ℤ) (t : ℕ) (h : P d t) : P (d + 1) (t + 1) ↔ P d (t + 1) := by
    have pascal : C (d + 1) (t + 1) =
        algebraMap ℤ[T;T⁻¹] R (T (t + 1 : ℤ)) • C d (t + 1) +
        algebraMap ℤ[T;T⁻¹] R (T (t - d : ℤ)) • C d t := by
      simp only [C, specializedToralBinomial_add_one, map_add, map_smul, map_mul,
        mk_specializedK, one_mul]
    dsimp only [P] at h ⊢
    rw [pascal]
    let : AddCommGroup (Q ⊗[R] Q) := Module.addCommMonoidToAddCommGroup R
    simp only [map_add, map_smul, h, add_left_inj,
      ((isUnit_T (t + 1 : ℤ)).map (algebraMap ℤ[T;T⁻¹] R)).smul_left_cancel]
  suffices P c n from this
  induction n generalizing c with
  | zero => simp [P, C, -comul_mk]
  | succ t ih =>
    induction c using Int.induction_on with
    | zero => exact h₀ _
    | succ d hd => exact (step _ t (ih _)).mpr hd
    | pred d hd => exact (step _ t (ih _)).mp (by simpa using hd)

/-- Killing every toral generator makes the coproduct cocommutative, at any parameter. -/
instance instIsCocomm : Coalgebra.IsCocomm R Q where
  comm_comp_comul := by
    have h : (Algebra.TensorProduct.comm R Q Q).toAlgHom.comp (Bialgebra.comulAlgHom R Q) =
        Bialgebra.comulAlgHom R Q := by
      apply algHom_ext D R
      refine integralFormBaseChange_algHom_ext (fun i n => ?_) (fun i n => ?_)
        (comm_comul_toralBinomial D R) <;>
        simp only [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, ← dividedE_def, ← dividedF_def,
          AlgEquiv.toAlgHom_apply, comul_dividedE, comul_dividedF, map_sum, map_smul,
          Algebra.TensorProduct.comm_tmul] <;>
        exact Nat.sum_antidiagonal_swap.symm.trans (by simp [mul_comm])
    -- The linear map underlying the algebra tensor swap is the tensor swap.
    exact congrArg AlgHom.toLinearMap h

end TauCeti.QuantizedEnvelopingAlgebra.IntegralFormAtOne
