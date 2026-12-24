/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Variational.PolynomialJet.Maxwell
public import TauCeti.Geometry.Variational.PolynomialJet.FieldEvaluation
import TauCeti.Algebra.BigOperators.Finset.OffDiagonal

/-!
# Maxwell theory with a fixed external current

We put the potential `Aᵢ` and current `Jⁱ` on the two sides of `ι ⊕ ι`, respectively. The
current is a background field, so the Euler equations are imposed only on the first side.
The additional coordinates allow nonconstant currents and keep track of their derivatives.

## Main results

* `PolynomialJet.euler_inl_sourcedMaxwellLagrangian`: the field equation from `L - Jⁱ Aᵢ`
  is `Dᵢ Fⁱʲ = Jʲ`. Without the coupling the Euler operator gives just the vacuum equation,
  as in the uncoupled density on p. 31 of the 62-page notes below.
* `PolynomialJet.evolutionaryDeriv_maxwellGauge_sourcedMaxwellLagrangian`: the gauge
  variation is `χ Dᵢ Jⁱ - Dᵢ (χ Jⁱ)`.
* `PolynomialJet.fieldEval_euler_inl_sourcedMaxwellLagrangian` evaluates the Euler expression
  on a potential and current in an algebra with commuting derivations.

The inverse metric is constant. No signature or nonsingularity assumption is needed.
This does not assert off-shell conservation of a current built out of dynamical matter fields.

## References

* *Quantum Field Theory -UNSW.pdf* (62-page edition), p. 31, for the vacuum density.
* *Quantum Field Theory - Borcherds.pdf* (121-page edition), pp. 46–48, for gauge
  invariance and charge conservation.
-/

public section

namespace TauCeti.PolynomialJet

open MvPolynomial

noncomputable section

variable {R ι β : Type*} [CommRing R] [Fintype ι]

/-- The source coupling `Jⁱ Aᵢ`, to be subtracted from the vacuum Lagrangian. -/
def maxwellSourcePairing : PolynomialJet R ι (ι ⊕ ι) :=
  ∑ i, X (Sum.inr (Sum.inr i, 0)) * X (Sum.inr (Sum.inl i, 0))

theorem maxwellSourcePairing_def :
    (maxwellSourcePairing : PolynomialJet R ι (ι ⊕ ι)) =
      ∑ i, X (Sum.inr (Sum.inr i, 0)) * X (Sum.inr (Sum.inl i, 0)) :=
  (rfl)

theorem euler_inl_maxwellSourcePairing (j : ι) :
    euler (Sum.inl j) (maxwellSourcePairing (R := R)) = X (Sum.inr (Sum.inr j, 0)) := by
  classical
  simp [maxwellSourcePairing, euler_mul]

theorem euler_inr_maxwellSourcePairing (j : ι) :
    euler (Sum.inr j) (maxwellSourcePairing (R := R)) = X (Sum.inr (Sum.inl j, 0)) := by
  classical
  simp [maxwellSourcePairing, euler_mul]

variable [Invertible (2 : R)]

/-- Maxwell Lagrangian with minimal coupling to a fixed current, `-Fᵢⱼ Fⁱʲ / 4 - Jⁱ Aᵢ`. -/
def sourcedMaxwellLagrangian (g : Matrix ι ι R) : PolynomialJet R ι (ι ⊕ ι) :=
  maxwellLagrangian g - maxwellSourcePairing

theorem sourcedMaxwellLagrangian_def (g : Matrix ι ι R) :
    sourcedMaxwellLagrangian g = maxwellLagrangian g - maxwellSourcePairing :=
  (rfl)

/-- **Sourced Maxwell equations** in Euler form. Only the potential is varied. -/
theorem euler_inl_sourcedMaxwellLagrangian {g : Matrix ι ι R} (hg : g.IsSymm) (j : ι) :
    euler (Sum.inl j) (sourcedMaxwellLagrangian g) =
      (∑ i, totalDeriv i (raisedFieldStrength g i j)) - X (Sum.inr (Sum.inr j, 0)) := by
  rw [sourcedMaxwellLagrangian, map_sub, euler_inl_maxwellLagrangian hg,
    euler_inl_maxwellSourcePairing]

/-- Varying the source itself would give `-Aⱼ`. This component is not imposed as a
field equation when the source is fixed. -/
theorem euler_inr_sourcedMaxwellLagrangian (g : Matrix ι ι R) (j : ι) :
    euler (Sum.inr j) (sourcedMaxwellLagrangian g) = -X (Sum.inr (Sum.inl j, 0)) := by
  rw [sourcedMaxwellLagrangian, map_sub, euler_inr_maxwellLagrangian,
    euler_inr_maxwellSourcePairing, zero_sub]

/-- For a fixed current the gauge variation has the sign `+χ div J` modulo a divergence.
This calculation needs neither a symmetric metric nor the field equations. -/
theorem evolutionaryDeriv_maxwellGauge_sourcedMaxwellLagrangian
    (g : Matrix ι ι R) (χ : PolynomialJet R ι (ι ⊕ ι)) :
    evolutionaryDeriv (maxwellGauge χ) (sourcedMaxwellLagrangian g) =
      χ * (∑ i, totalDeriv i (X (Sum.inr (Sum.inr i, 0)))) -
        ∑ i, totalDeriv i (χ * X (Sum.inr (Sum.inr i, 0))) := by
  simp only [sourcedMaxwellLagrangian, map_sub, evolutionaryDeriv_maxwellGauge_maxwellLagrangian,
    maxwellSourcePairing, map_sum, Derivation.leibniz, smul_eq_mul, evolutionaryDeriv_X_field,
    iteratedTotalDeriv_zero, one_apply_eq_self, maxwellGauge_inr, maxwellGauge_inl,
    mul_zero, add_zero, Finset.sum_add_distrib, ← Finset.mul_sum]
  abel

section Evaluation

variable {B : Type*} [CommRing B] [Algebra R B]
  (δ : ι → Derivation R B B) (hδ : ∀ i j, Commute (δ i : Module.End R B) (δ j))
  (x : ι → B)

omit [Invertible (2 : R)] in
/-- Evaluation of a field strength on a potential in a differential algebra. -/
theorem fieldEval_fieldStrength (f : ι ⊕ β → B) (i j : ι) :
    fieldEval δ hδ x f (fieldStrength i j) = δ i (f (Sum.inl j)) - δ j (f (Sum.inl i)) := by
  classical
  simp [fieldStrength_def, Finsupp.coe_single]

omit [Invertible (2 : R)] in
/-- The components with raised indices contain no explicit base coordinates. Consequently
differentiation commutes with their evaluation even without duality assumptions on `x`. -/
theorem fieldEval_totalDeriv_raisedFieldStrength (f : ι ⊕ β → B) (g : Matrix ι ι R) (i j k : ι) :
    fieldEval δ hδ x f (totalDeriv k (raisedFieldStrength g i j)) =
      δ k (fieldEval δ hδ x f (raisedFieldStrength g i j)) := by
  classical
  simp only [raisedFieldStrength_def, fieldStrength_def, map_sum, map_sub, Derivation.map_smul,
    map_smul, fieldEval_X_field, totalDeriv_X_field, FunLike.coe_add, Finsupp.coe_single,
    multiIndexDeriv_add_single', mul_apply_eq_comp, Derivation.coeFn_coe]

/-- **Field evaluation of the sourced Euler operator.** At `J = 0` this recovers the
vacuum equations, with no constraint on the value of the potential itself. -/
theorem fieldEval_euler_inl_sourcedMaxwellLagrangian (A J : ι → B)
    {g : Matrix ι ι R} (hg : g.IsSymm) (j : ι) :
    fieldEval δ hδ x (Sum.elim A J) (euler (Sum.inl j) (sourcedMaxwellLagrangian g)) =
      (∑ i, δ i (fieldEval δ hδ x (Sum.elim A J) (raisedFieldStrength g i j))) - J j := by
  simp [euler_inl_sourcedMaxwellLagrangian hg, fieldEval_totalDeriv_raisedFieldStrength]

omit [Invertible (2 : R)] in
/-- **Conservation from the sourced equations.** Alternation of the raised field and
commutation of derivatives suffice. No metric hypotheses or explicit dual coordinates
are needed once the sourced equations hold. -/
theorem sum_deriv_eq_zero_of_maxwell (f : ι ⊕ β → B) (J : ι → B) (g : Matrix ι ι R)
    (hA : ∀ j, ∑ i, δ i (fieldEval δ hδ x f (raisedFieldStrength g i j)) = J j) :
    ∑ j, δ j (J j) = 0 := by
  have hj (j : ι) := (hA j).symm
  simp_rw [hj, map_sum]
  refine Finset.sum_sum_eq_zero_of_diag _ (fun i _ ↦ by simp) fun i _ j _ _ ↦ ?_
  rw [raisedFieldStrength_swap g i j, map_neg, map_neg, map_neg,
    show ∀ u, δ j (δ i u) = δ i (δ j u) from fun u ↦ LinearMap.congr_fun (hδ j i) u,
    neg_add_cancel]

end Evaluation

end

end TauCeti.PolynomialJet
