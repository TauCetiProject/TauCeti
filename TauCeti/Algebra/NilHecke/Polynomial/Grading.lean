/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.NilHecke.Polynomial.Basic
public import TauCeti.Algebra.NilHecke.Grading
public import TauCeti.RingTheory.MvPolynomial.Demazure.Grading
public import TauCeti.Algebra.Category.GradedModuleCat.Basic

/-!
# The graded polynomial nilHecke module

Give each polynomial variable degree two. The polynomial action of a homogeneous nilHecke
element of degree `d` sends the polynomial piece of degree `e` into the piece of degree `d + e`.
This upgrades the polynomial representation to a graded module over the presented algebra,
with dots of degree two and divided differences of degree minus two.

`polynomialModule` is this object in the category of graded modules. The component formula
for the action allows homogeneous projections to be moved through any homogeneous nilHecke
operator. Projecting the operator before evaluating on a homogeneous polynomial also
projects the value, with the degree shifted by that polynomial's degree. Dually, evaluating at
the dots a polynomial homogeneous of weight `e` gives a nilHecke element of degree `e`.
All constructions allow arbitrary commutative coefficient rings and zero strands.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.2, for the graded polynomial representation of the nilHecke algebra.
-/

public section

noncomputable section

namespace TauCeti.NilHeckeAlgebra

open MvPolynomial

variable {R : Type*} [CommRing R] {n : ℕ}

private theorem generator_action_isWeightedHomogeneous (s : Fin n ⊕ Fin (n - 1))
    {e : ℤ} {p : MvPolynomial (Fin n) R}
    (hp : p.IsWeightedHomogeneous (fun _ ↦ (2 : ℤ)) e) :
    (polynomialRepresentation R n (Sum.elim x d s) p).IsWeightedHomogeneous
      (fun _ ↦ (2 : ℤ)) (generatorDegree n s + e) := by
  cases s with
  | inl i =>
    simpa using (isWeightedHomogeneous_X R (fun _ ↦ (2 : ℤ)) i).mul hp
  | inr r =>
    simpa using demazure_isWeightedHomogeneous (R := R)
      (i := (⟨r, by omega⟩ : Fin n)) (j := ⟨r + 1, by omega⟩) (by simp)
      (w := fun _ ↦ (2 : ℤ)) rfl (d := -2 + e) (by simpa using hp)

private theorem word_action_isWeightedHomogeneous (l : List (Fin n ⊕ Fin (n - 1)))
    {e : ℤ} {p : MvPolynomial (Fin n) R}
    (hp : p.IsWeightedHomogeneous (fun _ ↦ (2 : ℤ)) e) :
    (polynomialRepresentation R n (l.map (Sum.elim x d)).prod p).IsWeightedHomogeneous
      (fun _ ↦ (2 : ℤ)) ((l.map (generatorDegree n)).sum + e) := by
  induction l generalizing e p with
  | nil => simpa using hp
  | cons s l ih =>
    simpa only [List.map_cons, List.prod_cons, List.sum_cons, map_mul,
      mul_apply_eq_comp, add_assoc] using
      generator_action_isWeightedHomogeneous s (ih hp)

/-- A homogeneous nilHecke element acts with its prescribed degree on polynomials whose
variables have degree two. -/
theorem polynomialRepresentation_isWeightedHomogeneous {a : NilHeckeAlgebra R n} {d e : ℤ}
    (ha : a ∈ gradedPiece R n d) {p : MvPolynomial (Fin n) R}
    (hp : p.IsWeightedHomogeneous (fun _ ↦ (2 : ℤ)) e) :
    (polynomialRepresentation R n a p).IsWeightedHomogeneous
      (fun _ ↦ (2 : ℤ)) (d + e) := by
  induction ha using gradedPiece_induction with
  | word l hl => simpa only [← hl] using word_action_isWeightedHomogeneous l hp
  | zero => simpa using isWeightedHomogeneous_zero (R := R) (fun _ : Fin n ↦ (2 : ℤ)) (d + e)
  | add a b ha hb ia ib => simpa using ia.add ib
  | smul r a ha ia =>
    simpa using (weightedHomogeneousSubmodule R (fun _ : Fin n ↦ (2 : ℤ)) (d + e)).smul_mem r ia

/-- The polynomial representation is a graded action for the integer grading with variables
of degree two. -/
instance : SetLike.GradedSMul (gradedPiece R n)
    (weightedHomogeneousSubmodule R (fun _ : Fin n ↦ (2 : ℤ))) where
  smul_mem _ _ _ _ ha hp := by
    rw [mem_weightedHomogeneousSubmodule] at hp ⊢
    rw [smul_eq_polynomialRepresentation]
    exact polynomialRepresentation_isWeightedHomogeneous ha hp

/-- The polynomial representation as a graded module, with each variable in degree two. -/
abbrev polynomialModule (R : Type*) [CommRing R] (n : ℕ) : GradedModuleCat (gradedPiece R n) := by
  letI := weightedGradedAlgebra R (fun _ : Fin n ↦ (2 : ℤ))
  exact
    { carrier := MvPolynomial (Fin n) R
      grading := InternalGrading.ofDecomposition
        (weightedHomogeneousSubmodule R (fun _ : Fin n ↦ (2 : ℤ)))
      gradedSMul := by rw [InternalGrading.ofDecomposition_piece]; infer_instance }

/-- The degree `e` piece of the polynomial module consists of polynomials homogeneous of
weight `e` when each variable has weight two. -/
theorem polynomialModule_grading_piece (e : ℤ) :
    (polynomialModule R n).grading.piece e =
      weightedHomogeneousSubmodule R (fun _ : Fin n ↦ (2 : ℤ)) e := by
  let := weightedGradedAlgebra R (fun _ : Fin n ↦ (2 : ℤ))
  exact congrFun (InternalGrading.ofDecomposition_piece
    (weightedHomogeneousSubmodule R (fun _ : Fin n ↦ (2 : ℤ)))) e

/-- The degree `e` component of `a • p` is `a` acting on the degree `e - d` component of `p`,
where `a` is homogeneous of degree `d`. -/
theorem weightedHomogeneousComponent_smul {a : NilHeckeAlgebra R n} {d : ℤ}
    (ha : a ∈ gradedPiece R n d) (e : ℤ) (p : MvPolynomial (Fin n) R) :
    weightedHomogeneousComponent (fun _ ↦ (2 : ℤ)) e (a • p) =
      a • weightedHomogeneousComponent (fun _ ↦ (2 : ℤ)) (e - d) p := by
  let := weightedGradedAlgebra R (fun _ : Fin n ↦ (2 : ℤ))
  -- The component identification follows `TauCeti.weightedHomogeneousComponent_demazure`.
  have h := DirectSum.map_decompose_shift
    (weightedHomogeneousSubmodule R (fun _ : Fin n ↦ (2 : ℤ)))
    (weightedHomogeneousSubmodule R (fun _ : Fin n ↦ (2 : ℤ)))
    (DistribSMul.toAddMonoidHom _ a) (d + ·) (add_right_injective d)
    (fun _ _ hp ↦ SetLike.GradedSMul.smul_mem ha hp) (e - d) p
  simpa only [add_sub_cancel, coe_decompose_weightedHomogeneousSubmodule,
    DistribSMul.toAddMonoidHom_apply] using h.symm

/-- The homogeneous components of the graded polynomial module are the weighted homogeneous
components for variables of weight two. -/
theorem coe_decompose_polynomialModule (p : MvPolynomial (Fin n) R) (e : ℤ) :
    (DirectSum.decompose (polynomialModule R n).grading.piece p e : MvPolynomial (Fin n) R) =
      weightedHomogeneousComponent (fun _ ↦ (2 : ℤ)) e p := by
  let := weightedGradedAlgebra R (fun _ : Fin n ↦ (2 : ℤ))
  exact (InternalGrading.coe_decompose_ofDecomposition_piece_apply _ p e).trans
    (coe_decompose_weightedHomogeneousSubmodule _ p e)

/-- Projecting a nilHecke element before acting on a homogeneous polynomial is the
same as projecting its value, with the degree shifted by the polynomial's degree. -/
theorem polynomialRepresentation_proj_apply {p : MvPolynomial (Fin n) R} {e : ℤ}
    (hp : p.IsWeightedHomogeneous (fun _ ↦ (2 : ℤ)) e)
    (d : ℤ) (a : NilHeckeAlgebra R n) :
    polynomialRepresentation R n (GradedAlgebra.proj (gradedPiece R n) d a) p =
      weightedHomogeneousComponent (fun _ ↦ (2 : ℤ)) (d + e)
        (polynomialRepresentation R n a p) := by
  let := weightedGradedAlgebra R (fun _ : Fin n ↦ (2 : ℤ))
  let f : NilHeckeAlgebra R n →+ MvPolynomial (Fin n) R :=
    { toFun := fun a ↦ polynomialRepresentation R n a p
      map_zero' := by simp
      map_add' := by intros; simp }
  have h := DirectSum.map_decompose_shift (gradedPiece R n)
    (weightedHomogeneousSubmodule R (fun _ : Fin n ↦ (2 : ℤ)))
    f (· + e) (add_left_injective e)
    (fun _ _ ha ↦ polynomialRepresentation_isWeightedHomogeneous ha hp) d a
  simpa only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk, GradedAlgebra.proj_apply,
    coe_decompose_weightedHomogeneousSubmodule] using h

end TauCeti.NilHeckeAlgebra
