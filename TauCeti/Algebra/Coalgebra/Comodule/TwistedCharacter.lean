/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Trace
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.PointAction
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import TauCeti.Algebra.Algebra.Hom
import TauCeti.Data.Matrix.Mul
import TauCeti.LinearAlgebra.Charpoly.Inverse
import TauCeti.LinearAlgebra.Charpoly.Trace
import TauCeti.LinearAlgebra.TensorProduct.Basis
import TauCeti.LinearAlgebra.Trace.BaseChange
import TauCeti.LinearAlgebra.Trace.Basic

/-!
# Twisted characters of comodules

Let `M` be a comodule over `H`, and let `F` be a linear endomorphism of `M`. If `H` is a commutative
Hopf algebra, then `M` is a representation of the affine group `G = Spec H`. The *twisted character*
of `F` is the regular function `tr(u F | H ⊗ M)` on `G`, where `u` is the universal point of `G`. If
`H ⊗ M` is free over `H`, for example if `M` is free, then its value at a point `g` is `tr(g F)`.
For `F = 1` it is the character of `M` (`TauCeti.Comodule.twistedCharacter_one`). For example, if
`M` is a free module with an action of `G ⋊ W` and `F` is the action of `w`, then the twisted
character is the restriction of the character of `M` to the component `G × {w}`.

The trace is zero by convention on a module without a finite basis. So the results on the
twisted character alone need no finiteness assumption.

If `M` is free of finite rank over `k`, then the *twisted characteristic polynomial* of `F` is the
characteristic polynomial of `u F` on `H ⊗ M`. Its specialization at a point `g` is the
characteristic polynomial of `g F`. All results on it assume that `M` is free of finite rank.

## Main definitions

* `TauCeti.Comodule.twistedCharacter`: the trace of `F` composed with the action of the
  universal point, linear in `F`.
* `TauCeti.Comodule.twistedCharpoly`: the characteristic polynomial of `F` composed with the action
  of the universal point.

## Main results

* `AlgHom.apply_twistedCharacter`: if `H ⊗ M` is free over `H`, then the value at a point `g` is
  `tr(g F)`.
* `Module.Basis.twistedCharacter_eq_trace_coefficientMatrix_mul`: the formula in a basis.
* `CoalgHom.twistedCharacter_corestrict`: compatibility with coalgebra morphisms, if `M` is free
  over `k`.
* `Module.Basis.twistedCharpoly_eq_charpoly_coefficientMatrix_mul`: the twisted characteristic
  polynomial in a basis; `Module.End.natDegree_twistedCharpoly`: its degree is the rank;
  `Module.End.twistedCharacter_eq_neg_coeff_twistedCharpoly`: its subleading coefficient;
  `Module.End.det_endOfPoint_comp_baseChange_eq_sign_mul_coeff_zero_twistedCharpoly` and
  `Module.End.isUnit_coeff_zero_twistedCharpoly_iff`: its constant term;
  `BialgHom.twistedCharpoly_corestrict`: compatibility with bialgebra morphisms.
* `AlgHom.map_twistedCharpoly`: the specialization of the twisted characteristic polynomial at a
  point.

## References

* D. Treumann, A. Venkatesh, *Functoriality, Smith theory, and the Brauer homomorphism*, Annals of
  Mathematics 183 (2016), §7.3.
-/

public section

open Module TensorProduct

namespace TauCeti.Comodule

noncomputable section

variable (k H M : Type*) [CommSemiring k] [CommSemiring H] [Algebra k H] [Coalgebra k H]
  [AddCommMonoid M] [Module k M] [Comodule k H M]

/-- The **twisted character** of a linear endomorphism `F` of a comodule `M` over `H`: the trace of
the composite of `F` with the action of the universal point. If `H ⊗ M` is free over `H`, then its
value at a point `g` is the trace of `g ∘ F` (`AlgHom.apply_twistedCharacter`). -/
def twistedCharacter : End k M →ₗ[k] H :=
  (LinearMap.trace H (H ⊗[k] M)).restrictScalars k ∘ₗ
    (LinearMap.mulLeft k (endOfPoint M (AlgHom.id k H))) ∘ₗ
      (LinearMap.baseChangeHom k H M M)

variable {k H M}

theorem _root_.Module.End.twistedCharacter_apply (F : End k M) : twistedCharacter k H M F =
    LinearMap.trace H (H ⊗[k] M) (endOfPoint M (AlgHom.id k H) ∘ₗ F.baseChange H) :=
  (rfl)

/-- In a finite basis, the twisted character of `F` is the trace of the product of the coefficient
matrix with the matrix of `F`. -/
theorem _root_.Module.Basis.twistedCharacter_eq_trace_coefficientMatrix_mul {ι : Type*}
    [Fintype ι] [DecidableEq ι] (b : Basis ι k M) (F : End k M) :
    twistedCharacter k H M F =
      (coefficientMatrix (C := H) b * (LinearMap.toMatrix b b F).map (algebraMap k H)).trace := by
  rw [End.twistedCharacter_apply, LinearMap.trace_eq_matrix_trace H (b.baseChange H),
    LinearMap.toMatrix_comp _ (b.baseChange H), toMatrix_endOfPoint, AlgHom.coe_id, Matrix.map_id,
    Basis.toMatrix_baseChange_baseChange]

/-- **The twisted character computes traces.** Its value at a point `g` is the trace of `g ∘ F` on
the scalar extension. It is enough that `H ⊗ M` is free over `H`, which holds if `M` is free
over `k`. -/
@[simp]
theorem _root_.AlgHom.apply_twistedCharacter [Module.Free H (H ⊗[k] M)] {A : Type*}
    [CommSemiring A] [Algebra k A] (g : H →ₐ[k] A) (F : End k M) :
    g (twistedCharacter k H M F) =
      LinearMap.trace A (A ⊗[k] M) (endOfPoint M g ∘ₗ F.baseChange A) := by
  -- Make `A` an `H`-algebra through `g`.
  let _ : Algebra H A := g.toRingHom.toAlgebra
  have : IsScalarTower k H A := .of_algebraMap_eq fun r ↦ (g.commutes r).symm
  have hg : (IsScalarTower.toAlgHom k H A).comp (AlgHom.id k H) = g :=
    AlgHom.ext g.algebraMap_toAlgebra_apply
  rw [← hg, ← mapValue_endOfPoint_comp_baseChange, ← End.conj_cancelBaseChange_baseChange, hg,
    LinearMap.trace_linearEquiv_conj, LinearMap.trace_baseChange_of_free,
    End.twistedCharacter_apply, g.algebraMap_toAlgebra_apply]

/-- The twisted characters of a comodule vanish if its scalar extension to `H` is not free. -/
theorem twistedCharacter_eq_zero_of_not_free (h : ¬ Module.Free H (H ⊗[k] M)) (F : End k M) :
    twistedCharacter k H M F = 0 := by
  rw [End.twistedCharacter_apply, TauCeti.LinearMap.trace_eq_zero_of_not_exists_basis
    fun ⟨_, ⟨b⟩⟩ ↦ h (.of_basis b), LinearMap.zero_apply]

/-- If `M` is free over `k`, then corestricting the comodule `M` along a coalgebra morphism maps its
twisted characters along that morphism. -/
theorem _root_.CoalgHom.twistedCharacter_corestrict [Module.Free k M] {H' : Type*}
    [CommSemiring H'] [Algebra k H'] [Coalgebra k H'] (φ : H →ₗc[k] H') (F : End k M) :
    letI : Comodule k H' M := Corestrict φ
    twistedCharacter k H' M F = φ (twistedCharacter k H M F) := by
  classical
  let _ : Comodule k H' M := Corestrict φ
  by_cases hfin : Module.Finite k M
  · let b := Free.chooseBasis k M
    rw [b.twistedCharacter_eq_trace_coefficientMatrix_mul,
      b.twistedCharacter_eq_trace_coefficientMatrix_mul, coefficientMatrix_corestrict,
      AddMonoidHom.map_trace]
    simpa using congrArg Matrix.trace
      (Matrix.map_map_algebraMap_mul_mul_map_algebraMap φ (1 : Matrix _ _ k)
        (coefficientMatrix (C := H) b) (LinearMap.toMatrix b b F)).symm
  · simp only [End.twistedCharacter_apply,
      LinearMap.trace_tensorProduct_eq_zero_of_not_finite _ hfin, LinearMap.zero_apply, map_zero]

end

section Charpoly

open Polynomial

variable (k H M : Type*) [CommSemiring k] [CommRing H] [Algebra k H] [Coalgebra k H]
  [AddCommMonoid M] [Module k M] [Comodule k H M] [Module.Free k M] [Module.Finite k M]

/-- The **twisted characteristic polynomial** of a linear endomorphism `F` of a comodule `M` that is
free of finite rank: the characteristic polynomial of the composite of `F` with the action of the
universal point. Its specialization at a point `g` is the characteristic polynomial of `g ∘ F`
(`AlgHom.map_twistedCharpoly`). -/
noncomputable def twistedCharpoly (F : End k M) : H[X] :=
  (endOfPoint M (AlgHom.id k H) ∘ₗ F.baseChange H).charpoly

variable {k H M}

theorem _root_.Module.End.twistedCharpoly_def (F : End k M) : twistedCharpoly k H M F =
    (endOfPoint M (AlgHom.id k H) ∘ₗ F.baseChange H).charpoly :=
  (rfl)

theorem _root_.Module.End.monic_twistedCharpoly (F : End k M) : (twistedCharpoly k H M F).Monic :=
  LinearMap.charpoly_monic _

/-- The degree of the twisted characteristic polynomial is the rank of the comodule. -/
@[simp]
theorem _root_.Module.End.natDegree_twistedCharpoly [StrongRankCondition k] (F : End k M) :
    (twistedCharpoly k H M F).natDegree = finrank k M := by
  rcases subsingleton_or_nontrivial H with hH | hH
  · -- Over the zero coalgebra the coaction vanishes, so the comodule does.
    have : Subsingleton M := coact_eq_zero_iff (R := k) (C := H).mp (Subsingleton.elim _ _)
    rw [finrank_zero_of_subsingleton, Polynomial.natDegree_of_subsingleton]
  · rw [End.twistedCharpoly_def, LinearMap.charpoly_natDegree, finrank_baseChange]

/-- In a finite basis, the twisted characteristic polynomial of `F` is the characteristic polynomial
of the product of the coefficient matrix with the matrix of `F`. -/
theorem _root_.Module.Basis.twistedCharpoly_eq_charpoly_coefficientMatrix_mul {ι : Type*}
    [Fintype ι] [DecidableEq ι] (b : Basis ι k M) (F : End k M) :
    twistedCharpoly k H M F = (coefficientMatrix (C := H) b *
      (LinearMap.toMatrix b b F).map (algebraMap k H)).charpoly := by
  rw [End.twistedCharpoly_def, ← LinearMap.charpoly_toMatrix _ (b.baseChange H),
    LinearMap.toMatrix_comp _ (b.baseChange H), toMatrix_endOfPoint, AlgHom.coe_id, Matrix.map_id,
    Basis.toMatrix_baseChange_baseChange]

/-- The twisted character is the negative of the subleading coefficient of the twisted
characteristic polynomial. -/
theorem _root_.Module.End.twistedCharacter_eq_neg_coeff_twistedCharpoly (F : End k M)
    (h : 0 < finrank k M) :
    twistedCharacter k H M F = -(twistedCharpoly k H M F).coeff (finrank k M - 1) := by
  rcases subsingleton_or_nontrivial H with hH | hH
  · exact Subsingleton.elim _ _
  · have := (algebraMap k H).domain_nontrivial
    rw [End.twistedCharacter_apply, End.twistedCharpoly_def,
      LinearMap.trace_eq_neg_charpoly_coeff_finrank_sub_one (by rwa [finrank_baseChange]),
      finrank_baseChange]

/-- The constant term of the twisted characteristic polynomial is, up to sign, the determinant of
the composite of `F` with the action of the universal point. -/
theorem _root_.Module.End.det_endOfPoint_comp_baseChange_eq_sign_mul_coeff_zero_twistedCharpoly
    (F : End k M) :
    LinearMap.det (endOfPoint M (AlgHom.id k H) ∘ₗ F.baseChange H) =
      (-1) ^ finrank k M * (twistedCharpoly k H M F).coeff 0 := by
  rcases subsingleton_or_nontrivial H with hH | hH
  · exact Subsingleton.elim _ _
  · have := (algebraMap k H).domain_nontrivial
    rw [LinearMap.det_eq_sign_charpoly_coeff, finrank_baseChange, End.twistedCharpoly_def]

/-- The constant term of the twisted characteristic polynomial is a unit exactly when the composite
of `F` with the action of the universal point is invertible. -/
theorem _root_.Module.End.isUnit_coeff_zero_twistedCharpoly_iff (F : End k M) :
    IsUnit ((twistedCharpoly k H M F).coeff 0) ↔
      IsUnit (endOfPoint M (AlgHom.id k H) ∘ₗ F.baseChange H) := by
  rw [End.twistedCharpoly_def, LinearMap.isUnit_coeff_zero_charpoly_iff,
    LinearMap.isUnit_iff_isUnit_det]

/-- The twisted characteristic polynomial specializes at a point `g` to the characteristic
polynomial of `g ∘ F` on the scalar extension. -/
@[simp]
theorem _root_.AlgHom.map_twistedCharpoly {A : Type*} [CommRing A] [Algebra k A] (g : H →ₐ[k] A)
    (F : End k M) : (twistedCharpoly k H M F).map (g : H →+* A) =
      (endOfPoint M g ∘ₗ F.baseChange A).charpoly := by
  -- Make `A` an `H`-algebra through `g`.
  let _ : Algebra H A := g.toRingHom.toAlgebra
  have : IsScalarTower k H A := .of_algebraMap_eq fun r ↦ (g.commutes r).symm
  have hg : (IsScalarTower.toAlgHom k H A).comp (AlgHom.id k H) = g :=
    AlgHom.ext g.algebraMap_toAlgebra_apply
  have h : (g : H →+* A) = algebraMap H A :=
    RingHom.ext fun a ↦ (g.algebraMap_toAlgebra_apply a).symm
  rw [h, End.twistedCharpoly_def, ← LinearMap.charpoly_baseChange, ← LinearEquiv.charpoly_conj
    (AlgebraTensorModule.cancelBaseChange k H A A M),
    End.conj_cancelBaseChange_baseChange, mapValue_endOfPoint_comp_baseChange, hg]

/-- The values of the coefficients of the twisted characteristic polynomial at a point `g` are the
coefficients of the characteristic polynomial of `g ∘ F`. -/
@[simp]
theorem _root_.AlgHom.apply_coeff_twistedCharpoly {A : Type*} [CommRing A] [Algebra k A]
    (g : H →ₐ[k] A) (F : End k M) (n : ℕ) : g ((twistedCharpoly k H M F).coeff n) =
      (endOfPoint M g ∘ₗ F.baseChange A).charpoly.coeff n := by
  rw [← g.map_twistedCharpoly, coeff_map, AlgHom.coe_toRingHom]

/-- Corestricting a comodule along a bialgebra morphism maps its twisted characteristic polynomials
along that morphism. -/
theorem _root_.BialgHom.twistedCharpoly_corestrict {k H H' M : Type*} [CommSemiring k] [CommRing H]
    [Bialgebra k H] [CommRing H'] [Bialgebra k H'] [AddCommMonoid M] [Module k M] [Comodule k H M]
    [Module.Free k M] [Module.Finite k M] (φ : H →ₐc[k] H') (F : End k M) :
    letI : Comodule k H' M := Corestrict φ.toCoalgHom
    twistedCharpoly k H' M F = (twistedCharpoly k H M F).map (φ : H →+* H') := by
  let _ : Comodule k H' M := Corestrict φ.toCoalgHom
  have h : ((φ : H →ₐ[k] H') : H →+* H') = φ := by ext; simp
  rw [End.twistedCharpoly_def, endOfPoint_corestrict φ, AlgHom.id_comp, ← h,
    AlgHom.map_twistedCharpoly]

end Charpoly

end TauCeti.Comodule
