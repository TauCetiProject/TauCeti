/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AntidiagonalSpecialOrthogonal.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Conjugation.Basic
public import TauCeti.Algebra.AlgebraicGroup.QuadraticOrthogonal.DetKernel
public import TauCeti.LinearAlgebra.QuadraticForm.Split
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Conjugation

/-!
# `SO_l^J` and the special orthogonal group of the split form

For `l : ℕ` let `q_l` be the standard split quadratic form on `Rˡ`,

`q_l(x) = Σ_{2i < l} x_i x_{l-1-i}`,

that is `x₀ x_{2n-1} + ⋯ + x_{n-1} x_n` for `l = 2n` and `x₀ x_{2n} + ⋯ + x_{n-1} x_{n+1} + x_n²`
for `l = 2n + 1` (`TauCeti.QuadraticForm.splitForm`). It is defined over every commutative ring,
with no assumption on `2`.

Let `δ` be the diagonal matrix with entries `2` at the indices `i` with `2i + 1 < l` and `1`
elsewhere, so `δ = diag(2·Iₙ, Iₙ)` for `l = 2n` and `δ = diag(2·Iₙ, 1, Iₙ)` for `l = 2n + 1`.
Over every commutative ring,

`q_l(δ y) = yᵀ J_l y`

(`TauCeti.AntidiagonalSpecialOrthogonal.splitForm_diagonal_splitScale_mulVec`), where `J_l` is the
antidiagonal matrix (`TauCeti.AntidiagonalSpecialOrthogonal.formMatrix`), which reverses the
coordinates (`TauCeti.AntidiagonalSpecialOrthogonal.formMatrix_mulVec`): each pair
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

* `TauCeti.AntidiagonalSpecialOrthogonal.splitScale` and
  `TauCeti.AntidiagonalSpecialOrthogonal.splitDelta`: the diagonal entries of `δ`, and `δ` as an
  invertible matrix when `2` is invertible, built with `TauCeti.diagGL` (`coe_splitDelta`,
  `coe_splitDelta_inv`).
* `TauCeti.AntidiagonalSpecialOrthogonal.splitForm_diagonal_splitScale_mulVec`:
  `q_l(δ y) = yᵀ J_l y`.
* `TauCeti.AntidiagonalSpecialOrthogonal.splitForm_mulVec_splitDelta_mulVec`:
  `q_l(x δ y) = (h y)ᵀ J_l (h y)` for `h = δ⁻¹ x δ`.
* `TauCeti.AntidiagonalSpecialOrthogonal.forall_splitForm_mulVec_iff`: `x` preserves `q_l`
  exactly when `δ⁻¹ x δ` preserves `J_l`; with determinant one
  (`TauCeti.AntidiagonalSpecialOrthogonal.mem_detKernelPointsSubgroup_splitForm_iff`), exactly
  when `δ⁻¹ x δ ∈ SO_l^J`.
* `detKernelHopfIdeal_comapOfSurjective_conjCoordinateIso_splitDelta_inv`, in the same namespace:
  conjugation by `δ⁻¹` pulls the Hopf ideal of `ker(det) ⊆ O(q_l)` back to that of `SO_l^J`.
* `TauCeti.AntidiagonalSpecialOrthogonal.coordinateHopfAlgebraIsoSplitForm` and
  `TauCeti.AntidiagonalSpecialOrthogonal.groupSchemeIsoSplitForm`: the isomorphisms of coordinate
  Hopf algebras and of group schemes.
-/

public section

open CategoryTheory Matrix WithConv
open QuadraticForm (baseChangeForm)
open TauCeti.QuadraticForm (splitForm splitForm_apply baseChangeForm_splitForm)

namespace TauCeti.AntidiagonalSpecialOrthogonal

universe u v

/-! ### The matrix `δ` -/

section SplitDelta

variable (R : Type*) [CommRing R] (l : ℕ)

/-- The diagonal entries of `δ`: `2` at the indices `i` with `2i + 1 < l`, `1` elsewhere. -/
def splitScale : Fin l → R :=
  fun i ↦ if 2 * (i : ℕ) + 1 < l then 2 else 1

variable {R l}

/-- The entries of `splitScale`. -/
theorem splitScale_apply (i : Fin l) :
    splitScale R l i = if 2 * (i : ℕ) + 1 < l then 2 else 1 :=
  (rfl)

/-- **`q_l(δ y) = yᵀ J_l y`** over every commutative ring. -/
theorem splitForm_diagonal_splitScale_mulVec (y : Fin l → R) :
    splitForm R l (diagonal (splitScale R l) *ᵥ y) = y ⬝ᵥ (formMatrix R l *ᵥ y) := by
  -- Each pair `y_i y_{l-1-i}` occurs twice on the right and once, with the factor `2` of `δ`, on
  -- the left; the middle square occurs once on both sides.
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
  simp only [mulVec_diagonal, splitScale_apply]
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

variable (R l) in
/-- The matrix `δ` as an element of `GL_l(R)`, when `2` is invertible. -/
noncomputable def splitDelta [Invertible (2 : R)] : GL (Fin l) R :=
  diagGL fun i ↦ if 2 * (i : ℕ) + 1 < l then unitOfInvertible 2 else 1

/-- The matrix of `δ` is the diagonal matrix of `splitScale R l`. -/
@[simp]
theorem coe_splitDelta [Invertible (2 : R)] :
    (splitDelta R l : Matrix (Fin l) (Fin l) R) = diagonal (splitScale R l) := by
  rw [splitDelta, diagGL_coe]
  congr 1
  ext i
  rw [splitScale_apply]
  split_ifs <;> rfl

/-- The matrix of `δ⁻¹` is diagonal, with entries `⅟2` at the indices `i` with `2i + 1 < l` and `1`
elsewhere. -/
theorem coe_splitDelta_inv [Invertible (2 : R)] :
    (((splitDelta R l)⁻¹ : GL (Fin l) R) : Matrix (Fin l) (Fin l) R) =
      diagonal fun i : Fin l ↦ if 2 * (i : ℕ) + 1 < l then ⅟2 else (1 : R) := by
  rw [splitDelta, ← map_inv, diagGL_coe]
  congr 1
  ext i
  rw [Pi.inv_apply]
  split_ifs <;> simp

/-- `q_l(x δ y) = (h y)ᵀ J_l (h y)` for `h = δ⁻¹ x δ`, when `2` is invertible. -/
theorem splitForm_mulVec_splitDelta_mulVec [Invertible (2 : R)] (x : GL (Fin l) R)
    (y : Fin l → R) :
    splitForm R l ((x : Matrix (Fin l) (Fin l) R) *ᵥ ((splitDelta R l : Matrix _ _ R) *ᵥ y)) =
      y ⬝ᵥ (((((splitDelta R l)⁻¹ * x * splitDelta R l : GL (Fin l) R) :
          Matrix (Fin l) (Fin l) R)ᵀ * formMatrix R l *
        (((splitDelta R l)⁻¹ * x * splitDelta R l : GL (Fin l) R) :
          Matrix (Fin l) (Fin l) R)) *ᵥ y) := by
  have hx : (x : Matrix (Fin l) (Fin l) R) * (splitDelta R l : Matrix (Fin l) (Fin l) R) =
      (splitDelta R l : Matrix (Fin l) (Fin l) R) *
        (((splitDelta R l)⁻¹ * x * splitDelta R l : GL (Fin l) R) : Matrix (Fin l) (Fin l) R) := by
    rw [← Units.val_mul, ← Units.val_mul]
    congr 1
    simp only [← mul_assoc, mul_inv_cancel, one_mul]
  rw [mulVec_mulVec, hx, ← mulVec_mulVec, coe_splitDelta, splitForm_diagonal_splitScale_mulVec,
    dotProduct_transpose_mul_mul_mulVec]

/-- **`x` preserves `q_l` exactly when `δ⁻¹ x δ` preserves `J_l`**, when `2` is invertible. -/
theorem forall_splitForm_mulVec_iff [Invertible (2 : R)] (x : GL (Fin l) R) :
    (∀ z, splitForm R l ((x : Matrix (Fin l) (Fin l) R) *ᵥ z) = splitForm R l z) ↔
      (((splitDelta R l)⁻¹ * x * splitDelta R l : GL (Fin l) R) : Matrix (Fin l) (Fin l) R) *
          formMatrix R l *
          (((splitDelta R l)⁻¹ * x * splitDelta R l : GL (Fin l) R) :
            Matrix (Fin l) (Fin l) R)ᵀ = formMatrix R l := by
  set D := splitDelta R l
  set h : GL (Fin l) R := D⁻¹ * x * D
  rw [mul_formMatrix_mul_transpose_eq_iff, ← transpose_mul_formMatrix_mul_eq_iff,
    ← sub_eq_zero]
  have hS : ((h : Matrix (Fin l) (Fin l) R)ᵀ * formMatrix R l * (h : Matrix (Fin l) (Fin l) R) -
      formMatrix R l)ᵀ = (h : Matrix (Fin l) (Fin l) R)ᵀ * formMatrix R l *
        (h : Matrix (Fin l) (Fin l) R) - formMatrix R l := by
    simp [transpose_sub, transpose_mul, transpose_formMatrix, Matrix.mul_assoc]
  refine ⟨fun hq ↦ ((isAltMod_bot_iff _).2 fun y ↦ ?_).eq_zero_of_transpose_eq hS,
    fun h0 z ↦ ?_⟩
  · have := hq ((D : Matrix (Fin l) (Fin l) R) *ᵥ y)
    rw [splitForm_mulVec_splitDelta_mulVec, coe_splitDelta,
      splitForm_diagonal_splitScale_mulVec] at this
    rw [sub_mulVec, dotProduct_sub, this, sub_self]
  · obtain ⟨y, rfl⟩ : ∃ y, (D : Matrix (Fin l) (Fin l) R) *ᵥ y = z :=
      ⟨((D⁻¹ : GL (Fin l) R) : Matrix (Fin l) (Fin l) R) *ᵥ z, by
        rw [mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]⟩
    rw [splitForm_mulVec_splitDelta_mulVec, sub_eq_zero.mp h0, coe_splitDelta,
      splitForm_diagonal_splitScale_mulVec]

/-- Mapping `δ` along a ring homomorphism gives `δ`. -/
@[simp]
theorem map_splitDelta {A : Type*} [CommRing A] [Invertible (2 : R)] [Invertible (2 : A)]
    (f : R →+* A) : GeneralLinearGroup.map f (splitDelta R l) = splitDelta A l := by
  rw [splitDelta, splitDelta, map_diagGL]
  congr 1
  ext i
  split_ifs <;> simp [map_ofNat]

/-- **`x` preserves `q_l` with determinant one exactly when `δ⁻¹ x δ ∈ SO_l^J`**, when `2` is
invertible. -/
theorem mem_detKernelPointsSubgroup_splitForm_iff {A : Type*} [CommRing A] [Algebra R A]
    [Invertible (2 : A)] (x : GL (Fin l) A) :
    x ∈ QuadraticOrthogonal.detKernelPointsSubgroup R l (splitForm R l) A ↔
      (splitDelta A l)⁻¹ * x * splitDelta A l ∈ pointsSubgroup l A := by
  rw [QuadraticOrthogonal.mem_detKernelPointsSubgroup_iff, mem_pointsSubgroup_iff,
    QuadraticOrthogonal.mem_pointsSubgroup_iff, baseChangeForm_splitForm,
    forall_splitForm_mulVec_iff, Units.val_mul, Units.val_mul, det_units_conj', and_comm]

end SplitDelta

/-! ### The isomorphism `SO_l^J ≅ ker(det) ⊆ O(q_l)` -/

section HopfIdeal

variable (R : Type u) [CommRing R] [Invertible (2 : R)] (l : ℕ)

/-- **Conjugation by `δ⁻¹` pulls the Hopf ideal of `ker(det) ⊆ O(q_l)` back to that of
`SO_l^J`**, when `2` is invertible: a matrix `x` preserves `q_l` with determinant one exactly
when `δ⁻¹ x δ` lies in `SO_l^J`. -/
theorem detKernelHopfIdeal_comapOfSurjective_conjCoordinateIso_splitDelta_inv :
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
    (detKernelHopfIdeal_comapOfSurjective_conjCoordinateIso_splitDelta_inv R l)

/-- The coordinate isomorphism is the quotient isomorphism induced by conjugation by `δ⁻¹`. -/
theorem coordinateHopfAlgebraIsoSplitForm_def :
    coordinateHopfAlgebraIsoSplitForm R l =
      CommHopfAlgCat.quotientIsoOfComapEq (GeneralLinear.conjCoordinateIso (splitDelta R l)⁻¹)
        (QuadraticOrthogonal.detKernelHopfIdeal R l (splitForm R l))
        (detKernelHopfIdeal_comapOfSurjective_conjCoordinateIso_splitDelta_inv R l) :=
  (rfl)

/-- **`SO_l^J ≅ ker(det) ⊆ O(q_l)`** as group schemes over every commutative ring in which `2` is
invertible; for odd `l` the target is the special orthogonal group scheme of the split form. -/
noncomputable def groupSchemeIsoSplitForm :
    groupScheme R l ≅ QuadraticOrthogonal.detKernelGroupScheme R l (splitForm R l) :=
  (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).mapIso
    (coordinateHopfAlgebraIsoSplitForm R l).op.symm

/-- The isomorphism of group schemes is the spectrum of the inverse coordinate isomorphism. -/
theorem groupSchemeIsoSplitForm_def :
    groupSchemeIsoSplitForm R l = (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).mapIso
      (coordinateHopfAlgebraIsoSplitForm R l).op.symm :=
  (rfl)

end HopfIdeal

end TauCeti.AntidiagonalSpecialOrthogonal
