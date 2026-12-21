/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.Matrix.Category
public import TauCeti.FieldTheory.RatFunc.Mobius
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map

/-!
# Spatial reversal of matrix difference systems

Let `σ` be an automorphism of a semiring `R`. Reversal (`reverse σ`) sends a matrix
difference system `σ(Y) = A Y` to `σ⁻¹(Y) = σ⁻¹(A)⁻¹ Y` over `(R, σ⁻¹)` and acts identically on
horizontal matrices. Double reversal returns the original system (`reverse_reverse_obj`), reversal
commutes with gauge transformations (`reverseMatrix_gauge`, `reverse_gauge`), and for the rational
`q`-shift `RatFunc.rescale q`, reversal replaces `A(z)` by `A(q⁻¹ z)⁻¹` (`reverse_obj_rescale`).
-/

public section

noncomputable section

open CategoryTheory Matrix

universe u

namespace TauCeti.MatrixDifferenceSystem

section Semiring

variable {R : Type u} [Semiring R] (σ : R ≃+* R)

/-- The reversed coefficient matrix `σ⁻¹(A)⁻¹` of a matrix difference system `σ(Y) = A Y`. -/
def reverseMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (A : GL ι R) : GL ι R :=
  (Units.mapEquiv (σ.symm.mapMatrix (m := ι)).toMulEquiv A)⁻¹

/-- Spatial reversal of a system family: `A(t) ↦ σ⁻¹(A t)⁻¹`. -/
def reverseFamily {τ : Type*} {n : ℕ} (σ : R ≃+* R) (A : τ → GL (Fin n) R)
    (t : τ) : GL (Fin n) R :=
  reverseMatrix σ (A t)

/-- Evaluation formula for spatial reversal of a system family. -/
@[simp]
theorem reverseFamily_apply {τ : Type*} {n : ℕ} (σ : R ≃+* R) (A : τ → GL (Fin n) R)
    (t : τ) : reverseFamily σ A t = reverseMatrix σ (A t) := by
  rfl

/-- Evaluation formula for `reverseMatrix`. -/
theorem reverseMatrix_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (A : GL ι R) :
    reverseMatrix σ A =
      (Units.map (RingHom.mapMatrix (m := ι) (σ.symm : R →+* R) :
        Matrix _ _ R →* Matrix _ _ R) A)⁻¹ := by
  rfl

/-- Reversal uses the inverse of the induced equivalence on invertible matrices. -/
theorem reverseMatrix_eq_symm {ι : Type*} [Fintype ι] [DecidableEq ι] (A : GL ι R) :
    reverseMatrix σ A = ((Units.mapEquiv (σ.mapMatrix (m := ι)).toMulEquiv).symm A)⁻¹ :=
  (rfl)

/-- Reversing along the inverse automorphism uses the forward equivalence. -/
theorem reverseMatrix_symm_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (A : GL ι R) :
    reverseMatrix σ.symm A = (Units.mapEquiv (σ.mapMatrix (m := ι)).toMulEquiv A)⁻¹ :=
  (rfl)

/-- Applying spatial reversal twice to a matrix returns the original matrix. -/
@[simp]
theorem reverseMatrix_reverseMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (A : GL ι R) :
    reverseMatrix σ.symm (reverseMatrix σ A) = A := by
  rw [reverseMatrix_symm_eq, reverseMatrix_eq_symm, map_inv, inv_inv,
    MulEquiv.apply_symm_apply]

/-- Reversal for the inverse automorphism is also a right inverse. -/
@[simp]
theorem reverseMatrix_symm_reverseMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (A : GL ι R) :
    reverseMatrix σ (reverseMatrix σ.symm A) = A :=
  reverseMatrix_reverseMatrix σ.symm A


private theorem map_symm_mul_reverseMatrix_eq_mul_mp {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (A : GL ι R) (B : GL κ R) (H : Matrix κ ι R)
    (h : H.map (σ : R →+* R) * A.val = B.val * H) :
    H.map (σ.symm : R →+* R) * (reverseMatrix σ A).val = (reverseMatrix σ B).val * H := by
  rw [reverseMatrix_eq, reverseMatrix_eq]
  have hm := congrArg (·.map (σ.symm : R →+* R)) h
  simp only [Matrix.map_mul, Matrix.map_map, ← RingHom.coe_comp, RingEquiv.symm_comp,
    RingHom.coe_id, Matrix.map_id] at hm
  set A' := Units.map (RingHom.mapMatrix (m := ι) (σ.symm : R →+* R) :
    Matrix ι ι R →* Matrix ι ι R) A
  set B' := Units.map (RingHom.mapMatrix (m := κ) (σ.symm : R →+* R) :
    Matrix κ κ R →* Matrix κ κ R) B
  have hmapped : H * A'.val = B'.val * H.map (σ.symm : R →+* R) := by
    simpa [A', B'] using hm
  calc H.map (σ.symm : R →+* R) * A'⁻¹.val
      = B'⁻¹.val * (B'.val * H.map (σ.symm : R →+* R)) * A'⁻¹.val := by
        rw [← Matrix.mul_assoc B'⁻¹.val, Units.inv_mul, Matrix.one_mul]
    _ = B'⁻¹.val * H := by
      rw [← hmapped, Matrix.mul_assoc, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]

/-- Reversing the shift replaces a horizontal matrix condition by the reversed condition. -/
theorem map_symm_mul_reverseMatrix_eq_mul_iff {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (A : GL ι R) (B : GL κ R) (H : Matrix κ ι R) :
    H.map (σ.symm : R →+* R) * (reverseMatrix σ A).val = (reverseMatrix σ B).val * H ↔
      H.map (σ : R →+* R) * A.val = B.val * H := by
  refine ⟨fun h ↦ ?_, map_symm_mul_reverseMatrix_eq_mul_mp σ A B H⟩
  have h' := map_symm_mul_reverseMatrix_eq_mul_mp σ.symm (reverseMatrix σ A) (reverseMatrix σ B) H h
  simpa [σ.symm_symm] using h'

/-- **Spatial reversal** of matrix difference systems: sends `A` to `σ⁻¹(A)⁻¹` and preserves
horizontal matrices. Exposed so that `((reverse σ).obj A).size` is definitionally `A.size`,
matching `gauge`. -/
@[expose] def reverse :
    MatrixDifferenceSystem (σ : R →+* R) ⥤ MatrixDifferenceSystem (σ.symm : R →+* R) where
  obj A := ⟨A.size, reverseMatrix σ A.matrix⟩
  map f := homMk f.val ((map_symm_mul_reverseMatrix_eq_mul_iff σ _ _ f.val).mpr f.property)
  map_id _ := hom_ext (by simp)
  map_comp _ _ := hom_ext (by simp)

@[simp]
theorem reverse_obj_size (A : MatrixDifferenceSystem (σ : R →+* R)) :
    ((reverse σ).obj A).size = A.size := (rfl)

theorem reverse_obj_eq (A : MatrixDifferenceSystem (σ : R →+* R)) :
    (reverse σ).obj A = ⟨A.size, reverseMatrix σ A.matrix⟩ := (rfl)

@[simp]
theorem reverse_obj_matrix (A : MatrixDifferenceSystem (σ : R →+* R)) :
    ((reverse σ).obj A).matrix = reverseMatrix σ A.matrix := (rfl)

@[simp]
theorem reverse_map_val {A B : MatrixDifferenceSystem (σ : R →+* R)} (f : A ⟶ B) :
    ((reverse σ).map f).val = f.val := by simp [reverse]

/-- Reversing twice returns the original matrix difference system. -/
@[simp]
theorem reverse_reverse_obj (A : MatrixDifferenceSystem (σ : R →+* R)) :
    (reverse σ.symm).obj ((reverse σ).obj A) = A :=
  MatrixDifferenceSystem.ext rfl (heq_of_eq (reverseMatrix_reverseMatrix σ A.matrix))

@[simp↓]
theorem reverse_reverse_map_val {A B : MatrixDifferenceSystem (σ : R →+* R)} (f : A ⟶ B) :
    ((reverse σ.symm).map ((reverse σ).map f)).val = f.val := by
  -- The second reversal uses σ.symm.symm and the reversed sizes reduce to the original sizes.
  erw [reverse_map_val, reverse_map_val]

/-- Double reversal identifies each system with the original via the identity matrix. -/
def reverseReverseIso (A : MatrixDifferenceSystem (σ : R →+* R)) :
    (reverse σ.symm).obj ((reverse σ).obj A) ≅ A :=
  eqToIso (reverse_reverse_obj σ A)

@[simp] theorem reverseReverseIso_hom_val (A : MatrixDifferenceSystem (σ : R →+* R)) :
    (reverseReverseIso σ A).hom.val = (1 : Matrix (Fin A.size) (Fin A.size) R) := by
  exact eqToHom_val (reverse_reverse_obj σ A)

@[simp] theorem reverseReverseIso_inv_val (A : MatrixDifferenceSystem (σ : R →+* R)) :
    (reverseReverseIso σ A).inv.val = (1 : Matrix (Fin A.size) (Fin A.size) R) := by
  exact eqToHom_val (reverse_reverse_obj σ A).symm

/-- The identity matrices comparing double reversal with the identity are natural. -/
def reverseReverseNatIso : reverse σ ⋙ reverse σ.symm ≅ 𝟭 _ :=
  NatIso.ofComponents (reverseReverseIso σ) fun {A B} f ↦ hom_ext (by
    simp only [Functor.comp_map, Functor.id_map]
    -- Reversal leaves the index types unchanged after reducing the object sizes.
    erw [comp_val, comp_val]
    simp only [RingEquiv.symm_symm, RingHom.coe_coe, reverseReverseIso_hom_val,
      ↓reverse_reverse_map_val]
    exact (Matrix.one_mul f.val).trans (Matrix.mul_one f.val).symm)

@[simp] theorem reverseReverseNatIso_hom_app (A : MatrixDifferenceSystem (σ : R →+* R)) :
    (reverseReverseNatIso σ).hom.app A = (reverseReverseIso σ A).hom := (rfl)

@[simp] theorem reverseReverseNatIso_inv_app (A : MatrixDifferenceSystem (σ : R →+* R)) :
    (reverseReverseNatIso σ).inv.app A = (reverseReverseIso σ A).inv := (rfl)

private theorem reverseReverseIso_hom_mul_inv (A : MatrixDifferenceSystem (σ : R →+* R)) :
    -- Reversal preserves size definitionally. Both annotations fix the same Fin A.size
    -- index for multiplication before Lean infers a matrix product instance.
    let x : Matrix (Fin A.size) (Fin A.size) R :=
      (reverseReverseIso σ.symm ((reverse σ).obj A)).hom.val
    let y : Matrix (Fin A.size) (Fin A.size) R :=
      (reverseReverseIso σ A).inv.val
    x * y = 1 := by
  simp only [reverseReverseIso_hom_val, reverseReverseIso_inv_val]
  exact Matrix.one_mul (1 : Matrix (Fin A.size) (Fin A.size) R)

/-- Spatial reversal is an equivalence with inverse reversal for the inverse automorphism. -/
-- The component equalities below already require the functor and inverse to reduce
-- in their morphism types, before evaluating the underlying matrices.
@[expose] def reverseEquivalence :
    MatrixDifferenceSystem (σ : R →+* R) ≌ MatrixDifferenceSystem (σ.symm : R →+* R) where
  functor := reverse σ
  inverse := reverse σ.symm
  unitIso := (reverseReverseNatIso σ).symm
  counitIso := reverseReverseNatIso σ.symm
  functor_unitIso_comp A := hom_ext (by
    erw [comp_val, reverse_map_val, id_val]
    exact reverseReverseIso_hom_mul_inv σ A)

instance : (reverse σ).IsEquivalence := (reverseEquivalence σ).isEquivalence_functor

@[simp] theorem reverseEquivalence_functor : (reverseEquivalence σ).functor = reverse σ := (rfl)

@[simp] theorem reverseEquivalence_inverse :
    (reverseEquivalence σ).inverse = reverse σ.symm := (rfl)

@[simp] theorem reverseEquivalence_unitIso_hom_app
    (A : MatrixDifferenceSystem (σ : R →+* R)) :
    (reverseEquivalence σ).unitIso.hom.app A = (reverseReverseIso σ A).inv :=
  (rfl)

@[simp] theorem reverseEquivalence_unitIso_inv_app
    (A : MatrixDifferenceSystem (σ : R →+* R)) :
    (reverseEquivalence σ).unitIso.inv.app A = (reverseReverseIso σ A).hom :=
  (rfl)

@[simp] theorem reverseEquivalence_counitIso_hom_app
    (A : MatrixDifferenceSystem (σ.symm : R →+* R)) :
    (reverseEquivalence σ).counitIso.hom.app A = (reverseReverseIso σ.symm A).hom :=
  (rfl)

@[simp] theorem reverseEquivalence_counitIso_inv_app
    (A : MatrixDifferenceSystem (σ.symm : R →+* R)) :
    (reverseEquivalence σ).counitIso.inv.app A = (reverseReverseIso σ.symm A).inv :=
  (rfl)

/-- Matrix-level commutation of spatial reversal with a gauge transformation:
`σ⁻¹(σ(G) A G⁻¹)⁻¹ = σ⁻¹(G) σ⁻¹(A)⁻¹ G⁻¹`. -/
theorem reverseMatrix_gauge {ι : Type*} [Fintype ι] [DecidableEq ι] (G A : GL ι R) :
    reverseMatrix σ (Units.map (RingHom.mapMatrix (m := ι) (σ : R →+* R) :
      Matrix _ _ R →* Matrix _ _ R) G * A * G⁻¹) =
      Units.map (RingHom.mapMatrix (m := ι) (σ.symm : R →+* R) : Matrix _ _ R →* Matrix _ _ R) G *
        reverseMatrix σ A * G⁻¹ := by
  simp only [reverseMatrix_eq, map_mul, map_inv, _root_.mul_inv_rev, inv_inv, mul_assoc,
    GeneralLinearGroup.unitsMap_mapMatrix_symm_apply_apply]

/-- Spatial reversal commutes with time-dependent gauges. -/
theorem reverseFamily_gaugeFamily {τ : Type*} {n : ℕ}
    (γ A : τ → GL (Fin n) R) :
    reverseFamily σ (gaugeFamily (σ : R →+* R) γ A) =
      gaugeFamily (σ.symm : R →+* R) γ (reverseFamily σ A) := by
  funext t
  rw [reverseFamily_apply, gaugeFamily_apply, gaugeFamily_apply, reverseFamily_apply]
  exact reverseMatrix_gauge σ (γ t) (A t)

/-- Reversal commutes with gauge transformations:
`((A.gauge G) reversed) = (A reversed).gauge G`. -/
theorem reverse_gauge (A : MatrixDifferenceSystem (σ : R →+* R)) (G : GL (Fin A.size) R) :
    (reverse σ).obj (A.gauge G) = ((reverse σ).obj A).gauge G :=
  MatrixDifferenceSystem.ext rfl (heq_of_eq (reverseMatrix_gauge σ G A.matrix))

end Semiring

section RatFunc

variable {K : Type u} [Field K] (q : Kˣ)

/-- The coefficient matrix for reversing the rational `q`-shift is `A(q⁻¹ z)⁻¹`. -/
theorem reverseMatrix_rescale {ι : Type*} [Fintype ι] [DecidableEq ι] (A : GL ι (RatFunc K)) :
    reverseMatrix (TauCeti.RatFunc.rescale q).toRingEquiv A =
      (Units.map (RingHom.mapMatrix (m := ι)
        ((TauCeti.RatFunc.rescale q⁻¹).toRingEquiv : RatFunc K →+* RatFunc K) :
        Matrix _ _ (RatFunc K) →* Matrix _ _ (RatFunc K))
          A)⁻¹ := by
  rw [reverseMatrix_eq, TauCeti.RatFunc.rescale_toRingEquiv_symm]

/-- Over `RatFunc K` with `q`-rescaling, `reverseFamily` sends `A(t)` to `A(q⁻¹ z, t)⁻¹`. -/
theorem reverseFamily_rescale {τ : Type*} {n : ℕ}
    (A : τ → GL (Fin n) (RatFunc K)) (t : τ) :
    reverseFamily (TauCeti.RatFunc.rescale q).toRingEquiv A t =
      (Units.map (RingHom.mapMatrix (m := Fin n)
        ((TauCeti.RatFunc.rescale q⁻¹).toRingEquiv : RatFunc K →+* RatFunc K) :
        Matrix _ _ (RatFunc K) →* Matrix _ _ (RatFunc K))
          (A t))⁻¹ := by
  rw [reverseFamily_apply, reverseMatrix_rescale]

/-- Over `RatFunc K` with `q`-rescaling, spatial reversal replaces `A(z)` by `A(q⁻¹ z)⁻¹`. -/
theorem reverse_obj_rescale
    (A : MatrixDifferenceSystem
      ((TauCeti.RatFunc.rescale q).toRingEquiv : RatFunc K →+* RatFunc K)) :
    (reverse (TauCeti.RatFunc.rescale q).toRingEquiv).obj A =
      ⟨A.size, (Units.map (RingHom.mapMatrix (m := Fin A.size)
        ((TauCeti.RatFunc.rescale q⁻¹).toRingEquiv : RatFunc K →+* RatFunc K) :
        Matrix _ _ (RatFunc K) →* Matrix _ _ (RatFunc K))
          A.matrix)⁻¹⟩ := by
  rw [reverse_obj_eq, reverseMatrix_rescale]

end RatFunc

end TauCeti.MatrixDifferenceSystem
