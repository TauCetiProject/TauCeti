/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Variational.PolynomialJet.Maxwell.Source
import TauCeti.LinearAlgebra.Matrix.Symmetric.SumSwap
import TauCeti.RingTheory.Derivation.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Exact variation of the sourced Maxwell density on fields

In a differential algebra, `evalRaisedFieldStrength δ g A i j` denotes `Fⁱʲ` evaluated on
the potential `A`, and `sourcedMaxwellDensity δ g A J` is the density at a fixed external
current. These are algebraic operations on fields. Commutativity of derivatives is necessary
for the gauge calculation and for comparison with polynomial jets, but not for expanding
the density along a line.

## Main results

* `PolynomialJet.fieldEval_sourcedMaxwellLagrangian` and
  `PolynomialJet.fieldEval_euler_inl_sourcedMaxwellLagrangian_eq` relate the field formulas
  to the polynomial Lagrangian and its Euler operator.
* `PolynomialJet.sourcedMaxwellDensity_add_smul_sub` separates the linear and quadratic
  terms for a finite perturbation, with an explicit divergence in the linear coefficient.
* `PolynomialJet.sourcedMaxwellDensity_gauge_sub` gives the exact density change along
  a gauge orbit.
-/

public section

namespace TauCeti.PolynomialJet

noncomputable section

variable {R ι B : Type*} [CommRing R] [Fintype ι] [CommRing B] [Algebra R B]
  (δ : ι → Derivation R B B)

/-- The raised field strength `Fⁱʲ` of the potential `A`. -/
def evalRaisedFieldStrength (g : Matrix ι ι R) (A : ι → B) (i j : ι) : B :=
  ∑ a, ∑ b, (g i a * g j b) • (δ a (A b) - δ b (A a))

theorem evalRaisedFieldStrength_def (g : Matrix ι ι R) (A : ι → B) (i j : ι) :
    evalRaisedFieldStrength δ g A i j = ∑ a, ∑ b, (g i a * g j b) • (δ a (A b) - δ b (A a)) :=
  (rfl)

theorem evalRaisedFieldStrength_swap (g : Matrix ι ι R) (A : ι → B) (i j : ι) :
    evalRaisedFieldStrength δ g A j i = -evalRaisedFieldStrength δ g A i j := by
  exact g.sum_sum_mul_smul_swap_of_skew
    (F := fun a b ↦ δ a (A b) - δ b (A a)) (fun _ _ ↦ (neg_sub _ _).symm) i j

@[simp]
theorem evalRaisedFieldStrength_self (g : Matrix ι ι R) (A : ι → B) (i : ι) :
    evalRaisedFieldStrength δ g A i i = 0 := by
  rw [evalRaisedFieldStrength_def]
  exact g.sum_sum_mul_smul_self_eq_zero_of_skew
    (F := fun a b ↦ δ a (A b) - δ b (A a)) (fun _ _ ↦ (neg_sub _ _).symm) (fun _ ↦ sub_self _) i

/-- Contraction of the field strengths of two potentials, with the indices on the
second one raised. -/
def maxwellPairing (g : Matrix ι ι R) (A H : ι → B) : B :=
  ∑ i, ∑ j, (δ i (A j) - δ j (A i)) * evalRaisedFieldStrength δ g H i j

theorem maxwellPairing_def (g : Matrix ι ι R) (A H : ι → B) :
    maxwellPairing δ g A H =
      ∑ i, ∑ j, (δ i (A j) - δ j (A i)) * evalRaisedFieldStrength δ g H i j :=
  (rfl)

/-- Symmetry under exchange of the two potentials. -/
theorem maxwellPairing_comm {g : Matrix ι ι R} (hg : g.IsSymm) (A H : ι → B) :
    maxwellPairing δ g A H = maxwellPairing δ g H A := by
  simp only [maxwellPairing, evalRaisedFieldStrength, Finset.mul_sum, mul_smul_comm]
  rw [hg.sum_sum_sum_sum_mul_smul_swap
    fun a b i j ↦ (δ i (A j) - δ j (A i)) * (δ a (H b) - δ b (H a))]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [mul_comm (δ _ _ - _)]

theorem maxwellPairing_add_smul_left (g : Matrix ι ι R) (A H K : ι → B) (t : R) :
    maxwellPairing δ g (A + t • H) K =
      maxwellPairing δ g A K + t • maxwellPairing δ g H K := by
  simp only [maxwellPairing, Pi.add_apply, Pi.smul_apply, map_add, Derivation.map_smul,
    add_sub_add_comm, ← smul_sub, add_mul, smul_mul_assoc, Finset.sum_add_distrib, Finset.smul_sum]

/-- The contraction with a perturbation is twice the sum of `δᵢ Hⱼ Fⁱʲ(A)`. -/
theorem maxwellPairing_eq_two_smul (g : Matrix ι ι R) (H A : ι → B) :
    maxwellPairing δ g H A = (2 : R) • ∑ i, ∑ j, δ i (H j) * evalRaisedFieldStrength δ g A i j := by
  have hs : ∑ i, ∑ j, δ j (H i) * evalRaisedFieldStrength δ g A i j =
      -∑ i, ∑ j, δ i (H j) * evalRaisedFieldStrength δ g A i j := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [evalRaisedFieldStrength_swap δ g A i j, mul_neg]
  simp only [maxwellPairing, sub_mul, Finset.sum_sub_distrib, hs, sub_neg_eq_add, two_smul]

/-- The density `-Fᵢⱼ Fⁱʲ / 4 - Jⁱ Aᵢ` evaluated on fields. -/
def sourcedMaxwellDensity [Invertible (2 : R)] (g : Matrix ι ι R) (A J : ι → B) : B :=
  -(⅟2 * ⅟2 : R) • maxwellPairing δ g A A - ∑ j, J j * A j

theorem sourcedMaxwellDensity_def [Invertible (2 : R)] (g : Matrix ι ι R) (A J : ι → B) :
    sourcedMaxwellDensity δ g A J =
      -(⅟2 * ⅟2 : R) • maxwellPairing δ g A A - ∑ j, J j * A j :=
  (rfl)

@[simp]
theorem sourcedMaxwellDensity_zero [Invertible (2 : R)] (g : Matrix ι ι R) (J : ι → B) :
    sourcedMaxwellDensity δ g 0 J = 0 := by
  simp [sourcedMaxwellDensity_def, maxwellPairing_def]

/-- Algebraic integration by parts in the linear coefficient. The boundary term has
components `-Hⱼ Fⁱʲ`. -/
theorem neg_sum_sum_deriv_mul_evalRaisedFieldStrength_sub_sum_mul_eq
    (g : Matrix ι ι R) (A J H : ι → B) :
    -(∑ i, ∑ j, δ i (H j) * evalRaisedFieldStrength δ g A i j) - ∑ j, J j * H j =
      (∑ j, H j * ((∑ i, δ i (evalRaisedFieldStrength δ g A i j)) - J j)) -
        ∑ i, δ i (∑ j, H j * evalRaisedFieldStrength δ g A i j) := by
  have h (i j : ι) : δ i (H j * evalRaisedFieldStrength δ g A i j) =
      H j * δ i (evalRaisedFieldStrength δ g A i j) +
        δ i (H j) * evalRaisedFieldStrength δ g A i j := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm (δ i (H j))]
  simp only [mul_sub, Finset.mul_sum, Finset.sum_sub_distrib, map_sum, h, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun j i ↦ H j * δ i (evalRaisedFieldStrength δ g A i j)),
    Finset.sum_congr rfl (fun j _ ↦ mul_comm (J j) (H j))]
  abel

variable [Invertible (2 : R)]

/-- **Exact expansion of the density.** The coefficient of `t` is the Euler term plus
a divergence. The coefficient of `t²` is the vacuum density of the perturbation alone. -/
theorem sourcedMaxwellDensity_add_smul_sub {g : Matrix ι ι R} (hg : g.IsSymm)
    (A J H : ι → B) (t : R) :
    sourcedMaxwellDensity δ g (A + t • H) J - sourcedMaxwellDensity δ g A J =
      t • ((∑ j, H j * ((∑ i, δ i (evalRaisedFieldStrength δ g A i j)) - J j)) -
        ∑ i, δ i (∑ j, H j * evalRaisedFieldStrength δ g A i j)) +
      t ^ 2 • sourcedMaxwellDensity δ g H 0 := by
  have h (u v w a b : B) :
      -(⅟2 * ⅟2 : R) •
          (u + t • ((2 : R) • b) + t • ((2 : R) • b + t • w)) - (v + t • a) -
        (-(⅟2 * ⅟2 : R) • u - v) = t • (-b - a) + t ^ 2 • (-(⅟2 * ⅟2 : R) • w) := by
    have h2 : -(⅟2 * ⅟2 : R) • ((2 : R) • ((2 : R) • b)) = -b := by
      simp [smul_smul, ← mul_assoc]
    linear_combination (norm := module) t • h2
  rw [← neg_sum_sum_deriv_mul_evalRaisedFieldStrength_sub_sum_mul_eq,
    sourcedMaxwellDensity, sourcedMaxwellDensity, sourcedMaxwellDensity,
    maxwellPairing_add_smul_left,
    maxwellPairing_comm δ hg A (A + t • H), maxwellPairing_comm δ hg H (A + t • H),
    maxwellPairing_add_smul_left, maxwellPairing_add_smul_left,
    maxwellPairing_comm δ hg A H, maxwellPairing_eq_two_smul δ g H A]
  simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, mul_add, mul_smul_comm, zero_mul,
    Finset.sum_const_zero, sub_zero, Finset.sum_add_distrib, ← Finset.smul_sum]
  exact h _ _ _ _ _

variable (hδ : ∀ i j, Commute (δ i : Module.End R B) (δ j))
include hδ in
/-- **Finite gauge substitution.** The vacuum terms cancel exactly. The coefficient
of the shift is `χ div J` minus the divergence of `χ J`, including for nonsymmetric `g`. -/
theorem sourcedMaxwellDensity_gauge_sub (g : Matrix ι ι R) (A J : ι → B) (χ : B) (t : R) :
    sourcedMaxwellDensity δ g (A + t • fun i ↦ δ i χ) J - sourcedMaxwellDensity δ g A J =
      t • (χ * (∑ i, δ i (J i)) - ∑ i, δ i (χ * J i)) := by
  have h (i j : ι) :
      δ i ((A + t • fun k ↦ δ k χ) j) - δ j ((A + t • fun k ↦ δ k χ) i) =
        δ i (A j) - δ j (A i) := by
    simp only [Pi.add_apply, Pi.smul_apply, map_add, Derivation.map_smul,
      (hδ i j).derivation_apply χ, add_sub_add_right_eq_sub]
  simp only [sourcedMaxwellDensity, maxwellPairing, evalRaisedFieldStrength, h]
  simp only [Pi.add_apply, Pi.smul_apply, Derivation.leibniz, smul_eq_mul, mul_add,
    mul_smul_comm, Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.mul_sum, smul_sub,
    smul_add]
  abel

omit [Invertible (2 : R)] in
/-- The flux is exactly the raised field strength evaluated on the given fields. -/
@[simp]
theorem fieldEval_raisedFieldStrength (x A J : ι → B) (g : Matrix ι ι R) (i j : ι) :
    fieldEval δ hδ x (Sum.elim A J) (raisedFieldStrength g i j) =
      evalRaisedFieldStrength δ g A i j := by
  simp [raisedFieldStrength_def, fieldEval_fieldStrength, evalRaisedFieldStrength]

/-- Evaluating the coupled Lagrangian on a potential `A` and current `J` gives their
sourced density independently of the value of the base coordinates `x`. -/
@[simp]
theorem fieldEval_sourcedMaxwellLagrangian (x A J : ι → B) (g : Matrix ι ι R) :
    fieldEval δ hδ x (Sum.elim A J) (sourcedMaxwellLagrangian g) =
      sourcedMaxwellDensity δ g A J := by
  simp [sourcedMaxwellLagrangian_def, maxwellLagrangian_def, maxwellSourcePairing_def,
    fieldEval_raisedFieldStrength, fieldEval_fieldStrength, sourcedMaxwellDensity, maxwellPairing]

/-- The coefficient of the potential variation, in terms of the flux on actual fields. -/
theorem fieldEval_euler_inl_sourcedMaxwellLagrangian_eq (x A J : ι → B)
    {g : Matrix ι ι R} (hg : g.IsSymm) (j : ι) :
    fieldEval δ hδ x (Sum.elim A J) (euler (Sum.inl j) (sourcedMaxwellLagrangian g)) =
      (∑ i, δ i (evalRaisedFieldStrength δ g A i j)) - J j := by
  rw [fieldEval_euler_inl_sourcedMaxwellLagrangian δ hδ x A J hg]
  simp only [fieldEval_raisedFieldStrength]

end

end TauCeti.PolynomialJet
