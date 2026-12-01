/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.Foam.CircleAlgebra.Schur
public import TauCeti.Algebra.Category.GradedModuleCat.Algebra
public import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# The graded equivariant circle algebra

The Chern presentation carries an internal integer grading with `c_i`, `b_i` and the
coefficient parameter `e_i` all in degree `2i`. Parameter elimination transports the
weighted polynomial decomposition to the quotient. The convolution formula makes the
coefficient-ring action graded, so this is a module over the graded equivariant ring,
rather than a grading by submodules over that whole ring.

The algebra has only nonnegative even degrees. Its unit and balanced multiplication
make it a monoid object in the unsigned symmetric monoidal category of graded modules.
The Schur representatives have degree twice their number of cells in this actual quotient.
No basis property or foam-state comparison is needed for these constructions.

The grading convention for the Chern presentation follows H. Wu, *Equivariant colored
sl(N)-homology for links*, arXiv:1002.2662v2, §2.3.
-/

public section

noncomputable section

namespace TauCeti.CircleAlgebra

open MvPolynomial

variable (R : Type*) [CommRing R] (N a : ℕ)

/-- The coefficient-ring grading, with `e_(i+1)` in degree `2(i+1)`. -/
abbrev coefficientGrading : ℤ → Submodule R (MvPolynomial (Fin N) R) :=
  weightedHomogeneousSubmodule R (fun i : Fin N ↦ 2 * (i.val + 1 : ℤ))

instance : GradedAlgebra (coefficientGrading R N) :=
  MvPolynomial.weightedGradedAlgebra R (fun i : Fin N ↦ 2 * (i.val + 1 : ℤ))

/-- Quantum weights of the two Chern families. -/
def chernWeight : Fin a ⊕ Fin (N - a) → ℤ :=
  Sum.elim (fun i ↦ 2 * (i.val + 1 : ℤ)) (fun i ↦ 2 * (i.val + 1 : ℤ))

/-- Homogeneous pieces of the circle algebra, transported from its Chern coordinates. -/
def grading : ℤ → Submodule R (CircleAlgebra R N a) :=
  fun d ↦ (weightedHomogeneousSubmodule R (chernWeight N a) d).map
    (polynomialEquiv R N a).symm.toLinearMap

/-- The Chern-coordinate description of the homogeneous pieces. -/
theorem grading_def : grading R N a = fun d ↦
    (weightedHomogeneousSubmodule R (chernWeight N a) d).map
      (polynomialEquiv R N a).symm.toLinearMap := (rfl)

instance : SetLike.GradedMonoid (grading R N a) :=
  WeightedHomogeneousSubmodule.gradedMonoid_map _ (polynomialEquiv R N a).symm

instance : GradedAlgebra (A := CircleAlgebra R N a) (grading R N a) := by
  rw [grading_def]
  letI := WeightedHomogeneousSubmodule.gradedMonoid_map (chernWeight N a)
    (polynomialEquiv R N a).symm
  exact (WeightedHomogeneousSubmodule.isInternal_map (chernWeight N a)
    (polynomialEquiv R N a).symm).gradedAlgebra

/-- Membership is precisely weighted homogeneity in the Chern coordinates. -/
@[simp] theorem mem_grading_iff (d : ℤ) (z : CircleAlgebra R N a) :
    z ∈ grading R N a d ↔
      (polynomialEquiv R N a z).IsWeightedHomogeneous (chernWeight N a) d := by
  exact Submodule.mem_map_equiv (weightedHomogeneousSubmodule R (chernWeight N a) d)
    (e := (polynomialEquiv R N a).symm.toLinearEquiv)

/-- The first Chern family has the prescribed even degrees. -/
theorem c_mem_grading (i : Fin a) :
    c (R := R) (N := N) i ∈ grading R N a (2 * (i.val + 1 : ℤ)) := by
  rw [mem_grading_iff, polynomialEquiv_c]
  exact isWeightedHomogeneous_X R (chernWeight N a) (Sum.inl i)

/-- The complementary Chern family has the same degree convention. -/
theorem b_mem_grading (i : Fin (N - a)) :
    b (R := R) (a := a) i ∈ grading R N a (2 * (i.val + 1 : ℤ)) := by
  rw [mem_grading_iff, polynomialEquiv_b]
  exact isWeightedHomogeneous_X R (chernWeight N a) (Sum.inr i)

/-- The equivariant parameters act in their prescribed degrees. -/
theorem e_mem_grading (i : Fin N) :
    e (R := R) (a := a) i ∈ grading R N a (2 * (i.val + 1 : ℤ)) := by
  rw [← coeff_mul_chernPolynomial (R := R) (a := a) i]
  simpa only [nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_comm] using
    coeff_mul_chernPolynomial_mem (grading R N a)
      (c := c (R := R) (N := N) (a := a)) (e := b (R := R) (N := N) (a := a)) (2 : ℤ)
      (fun j ↦ by simpa [nsmul_eq_mul, mul_comm] using c_mem_grading R N a j)
      (fun j ↦ by simpa [nsmul_eq_mul, mul_comm] using b_mem_grading R N a j)
      (i.val + 1)

/-- The coefficient-algebra map preserves all homogeneous pieces. -/
theorem algebraMap_mem_grading {d : ℤ} {p : MvPolynomial (Fin N) R}
    (hp : p ∈ coefficientGrading R N d) :
    algebraMap (MvPolynomial (Fin N) R) (CircleAlgebra R N a) p ∈ grading R N a d := by
  have hp' : p.IsWeightedHomogeneous _ d := hp
  have heval := hp'.aeval_mem
    (𝒜 := grading R N a) (e_mem_grading R N a)
  have heq : aeval (e (R := R) (a := a)) =
      (IsScalarTower.toAlgHom R (MvPolynomial (Fin N) R) (CircleAlgebra R N a)) := by
    ext i
    simp [e_def]
  simpa only [heq, IsScalarTower.coe_toAlgHom'] using heval

instance : SetLike.GradedSMul (R := MvPolynomial (Fin N) R)
    (M := CircleAlgebra R N a) (coefficientGrading R N) (grading R N a) where
  smul_mem {_ _} p z hp hz := by
    rw [Algebra.smul_def p z]
    exact SetLike.mul_mem_graded (algebraMap_mem_grading R N a hp) hz

/-- Negative-degree pieces of the universal circle algebra vanish. -/
theorem grading_eq_bot_of_neg {d : ℤ} (hd : d < 0) : grading R N a d = ⊥ := by
  have hw : ∀ i, 0 ≤ chernWeight N a i := by
    rintro (i | i) <;> simp [chernWeight] <;> omega
  simp only [grading_def, weightedHomogeneousSubmodule_eq_bot_of_neg hw hd, Submodule.map_bot]

/-- The unshifted circle algebra is supported in even degrees. -/
@[simp] theorem grading_odd (j : ℤ) : grading R N a (2 * j + 1) = ⊥ := by
  classical
  apply (Submodule.eq_bot_iff _).mpr
  intro z hz
  apply (polynomialEquiv R N a).injective
  rw [map_zero]
  apply MvPolynomial.ext
  intro m
  by_contra hm
  have hd := (mem_grading_iff R N a _ z).mp hz hm
  have hw : Finsupp.weight (chernWeight N a) m =
      2 * m.sum (fun i n ↦ (n : ℤ) * Sum.elim
        (fun i : Fin a ↦ (i.val + 1 : ℤ))
        (fun i : Fin (N - a) ↦ (i.val + 1 : ℤ)) i) := by
    simp only [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    rintro (i | i) _ <;> simp only [chernWeight, Sum.elim_inl, Sum.elim_inr] <;> ring
  omega

/-- The rectangular Schur classes have degree twice their number of cells. -/
theorem schur_mem_grading (μ : YoungDiagram) (hμ : μ.rowLen 0 ≤ N - a) :
    schur R N a μ ∈ grading R N a (2 * μ.card) := by
  rw [mem_grading_iff, polynomialEquiv_schur]
  have h := (isWeightedHomogeneous_circleSchurPolynomial (R := R) N a μ hμ).comp_weight
    (Nat.castAddMonoidHom ℤ)
  convert h using 1
  · funext i
    rcases i with i | i <;> simp [chernWeight]
  · simp

/-- The circle algebra as a module over the internally graded equivariant coefficient ring. -/
abbrev gradedModule : GradedModuleCat (coefficientGrading R N) :=
  GradedModuleCat.ofGradedAlgebra (B := CircleAlgebra R N a)
    (coefficientGrading R N) (grading R N a)

open CategoryTheory

/-- The circle algebra is a commutative monoid object for the unsigned symmetry. -/
instance : IsCommMonObj (gradedModule R N a) :=
  GradedModuleCat.instIsCommMonObjOfGradedAlgebra (B := CircleAlgebra R N a)
    (coefficientGrading R N) (grading R N a)

end TauCeti.CircleAlgebra
