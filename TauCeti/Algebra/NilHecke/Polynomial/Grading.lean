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
operator. All constructions allow arbitrary commutative coefficient rings and zero strands.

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
  smul_mem _ _ _ _ ha hp := polynomialRepresentation_isWeightedHomogeneous ha hp

/-- The polynomial representation as a graded module, with each variable in degree two. -/
abbrev polynomialModule (R : Type*) [CommRing R] (n : ℕ) : GradedModuleCat (gradedPiece R n) := by
  letI := weightedGradedAlgebra R (fun _ : Fin n ↦ (2 : ℤ))
  exact
    { carrier := MvPolynomial (Fin n) R
      grading := InternalGrading.ofDecomposition
        (weightedHomogeneousSubmodule R (fun _ : Fin n ↦ (2 : ℤ)))
      gradedSMul := by rw [InternalGrading.ofDecomposition_piece]; infer_instance }

/-- On a homogeneous nilHecke element, taking a polynomial component commutes with the action
after subtracting the operator's degree from the input degree. -/
theorem weightedHomogeneousComponent_smul {a : NilHeckeAlgebra R n} {d : ℤ}
    (ha : a ∈ gradedPiece R n d) (e : ℤ) (p : MvPolynomial (Fin n) R) :
    weightedHomogeneousComponent (fun _ ↦ (2 : ℤ)) e (a • p) =
      a • weightedHomogeneousComponent (fun _ ↦ (2 : ℤ)) (e - d) p := by
  let := weightedGradedAlgebra R (fun _ : Fin n ↦ (2 : ℤ))
  have hhom : LinearMap.IsHomogeneous
      ((polynomialRepresentation R n a).restrictScalars R)
      (weightedHomogeneousSubmodule R (fun _ : Fin n ↦ (2 : ℤ)))
      (weightedHomogeneousSubmodule R (fun _ : Fin n ↦ (2 : ℤ))) d :=
    LinearMap.isHomogeneous_def.mpr fun i p hp ↦ by
      simpa only [LinearMap.restrictScalars_apply, mem_weightedHomogeneousSubmodule,
        add_comm i d] using polynomialRepresentation_isWeightedHomogeneous ha hp
  -- The decomposition uses the `decompose'` field of the weighted decomposition.
  have hcomp (q : MvPolynomial (Fin n) R) (i : ℤ) :
      (DirectSum.decompose (weightedHomogeneousSubmodule R (fun _ : Fin n ↦ (2 : ℤ))) q i :
        MvPolynomial (Fin n) R) = weightedHomogeneousComponent (fun _ ↦ (2 : ℤ)) i q :=
    weightedDecomposition.decompose'_apply R _ q i
  have h := hhom.map_decompose (e - d) p
  simpa only [sub_add_cancel, hcomp,
    LinearMap.restrictScalars_apply, smul_eq_polynomialRepresentation] using h.symm

end TauCeti.NilHeckeAlgebra
