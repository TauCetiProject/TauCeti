/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AntidiagonalSpecialOrthogonal.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Conjugation.Basic
public import TauCeti.Algebra.AlgebraicGroup.QuadraticOrthogonal.DetKernel
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Conjugation

/-!
# `SO_l^J` and the special orthogonal group of the split form

For `l : ℕ` let `q_l` be the standard split quadratic form on `Rˡ`,

`q_l(x) = Σ_{2i < l} x_i x_{l-1-i}`,

that is `x₀ x_{l-1} + ⋯ + x_{n-1} x_n` for `l = 2n` and the same sum plus `x_n²` for `l = 2n + 1`
(`TauCeti.AntidiagonalSpecialOrthogonal.splitForm`). It is defined over every commutative ring,
with no assumption on `2`.

Let `δ` be the diagonal matrix with entries `2` at the indices `i` with `2i + 1 < l` and `1`
elsewhere, so `δ = diag(2·Iₙ, Iₙ)` for `l = 2n` and `δ = diag(2·Iₙ, 1, Iₙ)` for `l = 2n + 1`.
Over every commutative ring,

`q_l(δ y) = yᵀ J_l y`

(`TauCeti.AntidiagonalSpecialOrthogonal.splitForm_splitScale_mulVec`), where `J_l` is the
antidiagonal matrix (`TauCeti.AntidiagonalSpecialOrthogonal.formMatrix`): each pair
`y_i y_{l-1-i}` occurs twice in `yᵀ J_l y` and once in `q_l` with the factor `2` from `δ`, and the
middle square `y_n²` occurs once in both. So when `2` is invertible, conjugation by `δ` carries
`SO_l^J = {g ∈ SL_l : g J_l gᵀ = J_l}` onto the determinant-one matrices preserving `q_l`
(`TauCeti.AntidiagonalSpecialOrthogonal.mem_detKernelPointsSubgroup_splitForm_iff`). In
coordinates, the coordinate automorphism of conjugation by `δ⁻¹` pulls the Hopf ideal of
`ker(det) ⊆ O(q_l)` (`TauCeti.QuadraticOrthogonal.detKernelHopfIdeal`) back to that of `SO_l^J`,
giving an isomorphism of group schemes

`SO_l^J ≅ ker(det) ⊆ O(q_l)`

over every commutative ring in which `2` is invertible. For `l` odd the target is the special
orthogonal group scheme `SO(q_l)` of the split form.

## Main declarations

* `TauCeti.AntidiagonalSpecialOrthogonal.splitForm`: the split form `q_l`.
* `TauCeti.AntidiagonalSpecialOrthogonal.splitScale` and
  `TauCeti.AntidiagonalSpecialOrthogonal.splitDelta`: the diagonal entries of `δ`, and `δ` as an
  invertible matrix when `2` is invertible.
* `TauCeti.AntidiagonalSpecialOrthogonal.splitForm_splitScale_mulVec`: `q_l(δ y) = yᵀ J_l y`.
* `TauCeti.AntidiagonalSpecialOrthogonal.forall_splitForm_mulVec_iff`: `x` preserves `q_l`
  exactly when `δ⁻¹ x δ` preserves `J_l`; with determinant one
  (`TauCeti.AntidiagonalSpecialOrthogonal.mem_detKernelPointsSubgroup_splitForm_iff`), exactly
  when `δ⁻¹ x δ ∈ SO_l^J`.
* `TauCeti.AntidiagonalSpecialOrthogonal.detKernelHopfIdeal_comapOfSurjective_conjCoordinateIso`:
  conjugation by `δ⁻¹` pulls the Hopf ideal of `ker(det) ⊆ O(q_l)` back to that of `SO_l^J`.
* `TauCeti.AntidiagonalSpecialOrthogonal.coordinateHopfAlgebraIsoSplitForm` and
  `TauCeti.AntidiagonalSpecialOrthogonal.groupSchemeIsoSplitForm`: the isomorphisms of coordinate
  Hopf algebras and of group schemes.
-/

public section

open CategoryTheory Matrix WithConv
open QuadraticForm (baseChangeForm)

namespace TauCeti.AntidiagonalSpecialOrthogonal

universe u v

/-! ### The split form -/

section SplitForm

variable (R : Type*) [CommRing R] (l : ℕ)

/-- The **standard split quadratic form** `q_l(x) = Σ_{2i < l} x_i x_{l-1-i}` on `Rˡ`: the
hyperbolic pairs `x_i x_{l-1-i}` for `2i + 1 < l`, and for odd `l` the middle square. -/
noncomputable def splitForm : QuadraticForm R (Fin l → R) :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin l ↦ 2 * (i : ℕ) < l), QuadraticMap.proj i i.rev

variable {R l} in
/-- Evaluation of the split form. -/
theorem splitForm_apply (x : Fin l → R) :
    splitForm R l x = ∑ i : Fin l, if 2 * (i : ℕ) < l then x i * x i.rev else 0 := by
  simp only [splitForm, Finset.sum_filter, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> simp

/-- The form with the coefficients of `q_l` over an `R`-algebra `A` is `q_l` over `A`. -/
@[simp]
theorem baseChangeForm_splitForm (A : Type*) [CommRing A] [Algebra R A] :
    baseChangeForm (splitForm R l) A = splitForm A l := by
  rw [splitForm, splitForm]
  induction Finset.univ.filter (fun i : Fin l ↦ 2 * (i : ℕ) < l) using Finset.cons_induction with
  | empty =>
    have h := QuadraticForm.baseChangeForm_add (0 : QuadraticForm R (Fin l → R)) 0 A
    rw [add_zero] at h
    simpa using h
  | cons i s hi ih =>
    rw [Finset.sum_cons, Finset.sum_cons, QuadraticForm.baseChangeForm_add, ih,
      QuadraticForm.baseChangeForm_proj]

/-- The diagonal entries of `δ`: `2` at the indices `i` with `2i + 1 < l`, `1` elsewhere. -/
def splitScale : Fin l → R :=
  fun i ↦ if 2 * (i : ℕ) + 1 < l then 2 else 1

variable {R l}

/-- `J_l` acts on vectors by reversing the coordinates. -/
theorem formMatrix_mulVec (y : Fin l → R) : formMatrix R l *ᵥ y = fun i ↦ y i.rev := by
  ext i
  simp [mulVec, dotProduct, formMatrix_apply]

/-- **`q_l(δ y) = yᵀ J_l y`** over every commutative ring: each pair `y_i y_{l-1-i}` occurs twice
on the right and once, with the factor `2` of `δ`, on the left; the middle square occurs once on
both sides. -/
theorem splitForm_splitScale_mulVec (y : Fin l → R) :
    splitForm R l (diagonal (splitScale R l) *ᵥ y) = y ⬝ᵥ (formMatrix R l *ᵥ y) := by
  rw [splitForm_apply, formMatrix_mulVec, dotProduct]
  -- Split `Σ_i y_i y_{l-1-i}` at the middle and reindex the upper half by `i ↦ l - 1 - i`.
  have hsplit : ∑ i : Fin l, y i * y i.rev =
      ∑ i : Fin l, ((if 2 * (i : ℕ) < l then y i * y i.rev else 0) +
        if 2 * (i.rev : ℕ) < l then 0 else y i * y i.rev) := by
    have hrev : ∑ i : Fin l, (if 2 * (i : ℕ) < l then 0 else y i * y i.rev) =
        ∑ i : Fin l, (if 2 * (i.rev : ℕ) < l then 0 else y i * y i.rev) := by
      refine Fintype.sum_equiv Fin.revPerm _ _ fun i ↦ ?_
      simp only [Fin.revPerm_apply, Fin.rev_rev, mul_comm]
    rw [Finset.sum_add_distrib, ← hrev, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
  rw [hsplit]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi := i.isLt
  have hr : (i.rev : ℕ) = l - (i + 1) := Fin.val_rev i
  simp only [mulVec_diagonal, splitScale]
  by_cases h1 : 2 * (i : ℕ) + 1 < l
  · simp only [h1, show 2 * (i : ℕ) < l by omega, show ¬2 * (i.rev : ℕ) + 1 < l by omega,
      show ¬2 * (i.rev : ℕ) < l by omega, ↓reduceIte]
    ring
  · by_cases h2 : 2 * (i : ℕ) < l
    · have hrev : i.rev = i := Fin.ext (by omega)
      simp only [hrev, h1, h2, ↓reduceIte]
      ring
    · simp only [h2, show 2 * (i.rev : ℕ) < l by omega, ↓reduceIte]
      ring

/-- A symmetric matrix that is alternating is zero when `2` is invertible. -/
private theorem eq_zero_of_isAltMod_bot [Invertible (2 : R)] {S : Matrix (Fin l) (Fin l) R}
    (hS : Sᵀ = S) (h : IsAltMod ⊥ S) : S = 0 := by
  ext i j
  have hij := (isAltMod_iff.mp h).2 i j
  rw [Ideal.mem_bot, ← transpose_apply S i j, hS, ← two_mul] at hij
  have h2 := congrArg (⅟2 * ·) hij
  simp only [← mul_assoc, invOf_mul_self, one_mul, mul_zero] at h2
  exact h2

/-- The inverse diagonal entries of `δ`: `⅟2` at the indices `i` with `2i + 1 < l`, `1`
elsewhere. -/
noncomputable def splitScaleInv [Invertible (2 : R)] : Fin l → R :=
  fun i ↦ if 2 * (i : ℕ) + 1 < l then ⅟2 else 1

/-- The entries of `splitScaleInv` are inverse to those of `splitScale`. -/
theorem splitScale_mul_splitScaleInv [Invertible (2 : R)] (i : Fin l) :
    splitScale R l i * splitScaleInv i = 1 := by
  simp only [splitScale, splitScaleInv]
  split_ifs <;> simp

variable (R l) in
/-- The matrix `δ` as an element of `GL_l(R)`, when `2` is invertible. -/
@[expose] noncomputable def splitDelta [Invertible (2 : R)] : GL (Fin l) R where
  val := diagonal (splitScale R l)
  inv := diagonal splitScaleInv
  val_inv := by
    rw [diagonal_mul_diagonal]
    simp_rw [splitScale_mul_splitScaleInv]
    exact diagonal_one
  inv_val := by
    rw [diagonal_mul_diagonal]
    simp_rw [mul_comm (splitScaleInv _), splitScale_mul_splitScaleInv]
    exact diagonal_one

/-- The matrix of `δ` is the diagonal matrix of `splitScale R l`. -/
@[simp]
theorem coe_splitDelta [Invertible (2 : R)] :
    (splitDelta R l : Matrix (Fin l) (Fin l) R) = diagonal (splitScale R l) :=
  rfl

/-- **`x` preserves `q_l` exactly when `δ⁻¹ x δ` preserves `J_l`**, when `2` is invertible. -/
theorem forall_splitForm_mulVec_iff [Invertible (2 : R)] (x : GL (Fin l) R) :
    (∀ z, splitForm R l ((x : Matrix (Fin l) (Fin l) R) *ᵥ z) = splitForm R l z) ↔
      (((splitDelta R l)⁻¹ * x * splitDelta R l : GL (Fin l) R) : Matrix (Fin l) (Fin l) R) *
          formMatrix R l *
          (((splitDelta R l)⁻¹ * x * splitDelta R l : GL (Fin l) R) :
            Matrix (Fin l) (Fin l) R)ᵀ = formMatrix R l := by
  set D := splitDelta R l
  set h : GL (Fin l) R := D⁻¹ * x * D
  have hx : (x : Matrix (Fin l) (Fin l) R) * (D : Matrix (Fin l) (Fin l) R) =
      (D : Matrix (Fin l) (Fin l) R) * (h : Matrix (Fin l) (Fin l) R) := by
    rw [← Units.val_mul, ← Units.val_mul]
    congr 1
    simp only [h, ← mul_assoc, mul_inv_cancel, one_mul]
  rw [mul_formMatrix_mul_transpose_eq_iff, ← transpose_mul_formMatrix_mul_eq_iff,
    ← sub_eq_zero]
  have hS : ((h : Matrix (Fin l) (Fin l) R)ᵀ * formMatrix R l * (h : Matrix (Fin l) (Fin l) R) -
      formMatrix R l)ᵀ = (h : Matrix (Fin l) (Fin l) R)ᵀ * formMatrix R l *
        (h : Matrix (Fin l) (Fin l) R) - formMatrix R l := by
    simp [transpose_sub, transpose_mul, transpose_formMatrix, Matrix.mul_assoc]
  refine ⟨fun hq ↦ eq_zero_of_isAltMod_bot hS ((isAltMod_bot_iff _).2 fun y ↦ ?_),
    fun h0 z ↦ ?_⟩
  · have := hq ((D : Matrix (Fin l) (Fin l) R) *ᵥ y)
    rw [mulVec_mulVec, hx, ← mulVec_mulVec, coe_splitDelta, splitForm_splitScale_mulVec,
      splitForm_splitScale_mulVec] at this
    rw [sub_mulVec, dotProduct_sub, dotProduct_transpose_mul_mul_mulVec, this, sub_self]
  · have hJ := sub_eq_zero.mp h0
    obtain ⟨y, rfl⟩ : ∃ y, (D : Matrix (Fin l) (Fin l) R) *ᵥ y = z :=
      ⟨((D⁻¹ : GL (Fin l) R) : Matrix (Fin l) (Fin l) R) *ᵥ z, by
        rw [mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]⟩
    rw [mulVec_mulVec, hx, ← mulVec_mulVec, coe_splitDelta, splitForm_splitScale_mulVec,
      splitForm_splitScale_mulVec, ← dotProduct_transpose_mul_mul_mulVec, hJ]

/-- Mapping `δ` along a ring homomorphism gives `δ`. -/
theorem map_splitDelta {A : Type*} [CommRing A] [Invertible (2 : R)] [Invertible (2 : A)]
    (f : R →+* A) : GeneralLinearGroup.map f (splitDelta R l) = splitDelta A l := by
  ext i j
  rw [GeneralLinearGroup.map_apply]
  change f (diagonal (splitScale R l) i j) = diagonal (splitScale A l) i j
  simp only [diagonal_apply, splitScale]
  split_ifs <;> first | exact map_ofNat f 2 | exact map_one f | exact map_zero f

/-- **`x` preserves `q_l` with determinant one exactly when `δ⁻¹ x δ ∈ SO_l^J`**, when `2` is
invertible. -/
theorem mem_detKernelPointsSubgroup_splitForm_iff {A : Type*} [CommRing A] [Algebra R A]
    [Invertible (2 : A)] (x : GL (Fin l) A) :
    x ∈ QuadraticOrthogonal.detKernelPointsSubgroup R l (splitForm R l) A ↔
      (splitDelta A l)⁻¹ * x * splitDelta A l ∈ pointsSubgroup l A := by
  rw [QuadraticOrthogonal.mem_detKernelPointsSubgroup_iff, mem_pointsSubgroup_iff,
    QuadraticOrthogonal.mem_pointsSubgroup_iff, baseChangeForm_splitForm,
    forall_splitForm_mulVec_iff, Units.val_mul, Units.val_mul, det_units_conj', and_comm]

end SplitForm

/-! ### The isomorphism `SO_l^J ≅ ker(det) ⊆ O(q_l)` -/

section HopfIdeal

variable (R : Type u) [CommRing R] [Invertible (2 : R)] (l : ℕ)

/-- **Conjugation by `δ⁻¹` pulls the Hopf ideal of `ker(det) ⊆ O(q_l)` back to that of
`SO_l^J`**, when `2` is invertible: a matrix `x` preserves `q_l` with determinant one exactly
when `δ⁻¹ x δ` lies in `SO_l^J`. -/
theorem detKernelHopfIdeal_comapOfSurjective_conjCoordinateIso :
    (QuadraticOrthogonal.detKernelHopfIdeal R l (splitForm R l)).comapOfSurjective
        (GeneralLinear.conjCoordinateIso (splitDelta R l)⁻¹).hom.hom
        (ConcreteCategory.bijective_of_isIso
          (GeneralLinear.conjCoordinateIso (splitDelta R l)⁻¹).hom).2 =
      definingHopfIdeal R l := by
  rw [GeneralLinear.comapOfSurjective_conjCoordinateIso_eq_conjugate]
  refine (HopfIdeal.eq_conjugate_of_forall_mem_iff _ fun A x => ?_).symm
  obtain ⟨A⟩ := A
  let _ : Invertible (2 : A) :=
    (Invertible.map (algebraMap R A) 2).copy 2 (map_ofNat (algebraMap R A) 2).symm
  refine (GeneralLinear.pointsMulEquiv_mem_hopfIdealPointsSubgroup_iff l _ A _).symm.trans
    (Iff.trans ?_ (GeneralLinear.pointsMulEquiv_mem_hopfIdealPointsSubgroup_iff l _ A x))
  rw [hopfIdealPointsSubgroup_definingHopfIdeal,
    QuadraticOrthogonal.hopfIdealPointsSubgroup_detKernelHopfIdeal,
    mem_detKernelPointsSubgroup_splitForm_iff]
  simp only [map_mul, map_inv, GeneralLinear.pointsMulEquiv_mapValue, MulEquiv.apply_symm_apply,
    Algebra.toRingHom_ofId, map_splitDelta, inv_inv]

/-- **`SO_l^J` and `ker(det) ⊆ O(q_l)` have isomorphic coordinate Hopf algebras** when `2` is
invertible, through conjugation by `δ⁻¹` on `GL_l`. -/
noncomputable def coordinateHopfAlgebraIsoSplitForm :
    coordinateHopfAlgebra R l ≅
      QuadraticOrthogonal.detKernelCoordinateHopfAlgebra R l (splitForm R l) :=
  CommHopfAlgCat.quotientIsoOfComapEq (GeneralLinear.conjCoordinateIso (splitDelta R l)⁻¹)
    (QuadraticOrthogonal.detKernelHopfIdeal R l (splitForm R l))
    (detKernelHopfIdeal_comapOfSurjective_conjCoordinateIso R l)

/-- The coordinate isomorphism is the quotient isomorphism induced by conjugation by `δ⁻¹`. -/
theorem coordinateHopfAlgebraIsoSplitForm_def :
    coordinateHopfAlgebraIsoSplitForm R l =
      CommHopfAlgCat.quotientIsoOfComapEq (GeneralLinear.conjCoordinateIso (splitDelta R l)⁻¹)
        (QuadraticOrthogonal.detKernelHopfIdeal R l (splitForm R l))
        (detKernelHopfIdeal_comapOfSurjective_conjCoordinateIso R l) :=
  (rfl)

/-- **`SO_l^J ≅ ker(det) ⊆ O(q_l)`** as group schemes over every commutative ring in which `2` is
invertible; for odd `l` the target is the special orthogonal group scheme of the split form. -/
noncomputable def groupSchemeIsoSplitForm :
    QuadraticOrthogonal.detKernelGroupScheme R l (splitForm R l) ≅ groupScheme R l :=
  (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).mapIso
    (coordinateHopfAlgebraIsoSplitForm R l).op

/-- The isomorphism of group schemes is the spectrum of the coordinate isomorphism. -/
theorem groupSchemeIsoSplitForm_def :
    groupSchemeIsoSplitForm R l = (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).mapIso
      (coordinateHopfAlgebraIsoSplitForm R l).op :=
  (rfl)

end HopfIdeal

end TauCeti.AntidiagonalSpecialOrthogonal
