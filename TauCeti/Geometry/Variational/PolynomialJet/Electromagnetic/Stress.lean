/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Variational.PolynomialJet.Maxwell
public import TauCeti.Geometry.Variational.PolynomialJet.Substitution

/-!
# Maxwell stress and the translation current

Let `g` denote a constant inverse metric and `L = -F²/4` the Maxwell Lagrangian. For direction
`j`, translation of the potential has characteristic `Dⱼ Aₐ`, while its gauge-covariant
counterpart has characteristic `Fⱼₐ = Dⱼ Aₐ - Dₐ Aⱼ`. We use the sign of the canonical tensor
`Tⁱⱼ = (∂L/∂(Dᵢ Aₐ)) Dⱼ Aₐ - δⁱⱼ L`, opposite to the Noether current for base translation
with characteristic `-Dⱼ Aₐ`. Thus both tensors have the diagonal term `+δⁱⱼ F²/4`.
The term `-δⁱⱼ F²/4` on p. 47 of the notes below would instead add `δⁱⱼ L` to the
momentum term, reversing the sign of the diagonal contribution in this convention.

## Main results

* `PolynomialJet.pderiv_maxwellLagrangian`: the canonical momentum is `-Fⁱᵃ`.
* `PolynomialJet.maxwellGaugeShift_maxwellStress`: finite gauge invariance by substitution.
* `PolynomialJet.maxwellTranslationCurrent_sub_maxwellStress`: the canonical current minus
  the gauge-invariant stress is the Maxwell gauge current with parameter `Aⱼ`.
* `PolynomialJet.maxwellTranslationCurrent_sub_maxwellStress_apply`: this difference is
  `Dₐ (Aⱼ Fᵃⁱ) - Aⱼ Eⁱ`. On solutions only the superpotential current remains.
* `PolynomialJet.totalDivergence_maxwellStress`: the local balance law
  `Dᵢ Tⁱⱼ = -Fⱼₐ Eᵃ`, where `Eᵃ` denotes the Maxwell Euler expression.

These polynomial identities allow any finite set of directions and additional field labels.
Neither the improvement nor the balance law needs a nondegenerate inverse metric.

## References

* E. Noether, *Invariante Variationsprobleme* (1918), for currents of variational symmetries.
* *Quantum Field Theory - Borcherds.pdf* (121-page edition), p. 47, for the comparison
  of the canonical and gauge-invariant tensors.
-/

public section

namespace TauCeti.PolynomialJet

open MvPolynomial

noncomputable section

variable {R ι β : Type*} [CommRing R]

/-- The differential Bianchi identity for a field strength built from a potential. -/
theorem totalDeriv_fieldStrength (j μ ν : ι) :
    totalDeriv j (fieldStrength μ ν : PolynomialJet R ι (ι ⊕ β)) =
      totalDeriv μ (fieldStrength j ν) - totalDeriv ν (fieldStrength j μ) := by
  simp only [fieldStrength_eq_sub_totalDeriv, map_sub]
  rw [totalDeriv_comm μ j, totalDeriv_comm ν j, totalDeriv_comm μ ν]
  abel

variable [Fintype ι]

/-- Covariant translation along `j` acts on the field strength by the total derivative. -/
theorem evolutionaryDeriv_fieldStrength_fieldStrength (j μ ν : ι) :
    evolutionaryDeriv (Sum.elim (fieldStrength j) 0)
        (fieldStrength μ ν : PolynomialJet R ι (ι ⊕ β)) =
      totalDeriv j (fieldStrength μ ν) := by
  rw [evolutionaryDeriv_fieldStrength, totalDeriv_fieldStrength j]
  rfl

/-- Finite gauge substitution `A ↦ A + dε`, prolonged to every jet. Extra fields
are fixed. The parameter can itself be a differential polynomial. -/
def maxwellGaugeShift (ε : PolynomialJet R ι (ι ⊕ β)) :
    PolynomialJet R ι (ι ⊕ β) →ₐ[R] PolynomialJet R ι (ι ⊕ β) :=
  substitution (fun a ↦ X (Sum.inr (a, 0)) + maxwellGauge ε a)

theorem maxwellGaugeShift_def (ε : PolynomialJet R ι (ι ⊕ β)) :
    maxwellGaugeShift ε = substitution (fun a ↦ X (Sum.inr (a, 0)) + maxwellGauge ε a) :=
  (rfl)

@[simp]
theorem maxwellGaugeShift_fieldStrength (ε : PolynomialJet R ι (ι ⊕ β)) (μ ν : ι) :
    maxwellGaugeShift ε (fieldStrength μ ν) = fieldStrength μ ν := by
  simp only [maxwellGaugeShift, fieldStrength_def, map_sub, substitution_X_field,
    iteratedTotalDeriv_single, pow_one, Derivation.coeFn_coe, map_add, totalDeriv_X_field,
    zero_add, maxwellGauge_inl]
  rw [totalDeriv_comm μ ν, add_sub_add_right_eq_sub]

@[simp]
theorem maxwellGaugeShift_raisedFieldStrength (ε : PolynomialJet R ι (ι ⊕ β))
    (g : Matrix ι ι R) (μ ν : ι) :
    maxwellGaugeShift ε (raisedFieldStrength g μ ν) = raisedFieldStrength g μ ν := by
  simp only [raisedFieldStrength_def, map_sum, map_smul, maxwellGaugeShift_fieldStrength]

variable [Invertible (2 : R)]

/-- The canonical Maxwell current of translations in the direction `j`, using the explicit
boundary term of the first variation of the Maxwell Lagrangian. -/
def maxwellTranslationCurrent (g : Matrix ι ι R) (j : ι) :
    ι →₀ PolynomialJet R ι (ι ⊕ β) :=
  maxwellBoundaryTerm g (fun a ↦ X (Sum.inr (a, Finsupp.single j 1))) -
    Finsupp.single j (maxwellLagrangian g)

/-- The gauge-invariant mixed Maxwell stress, as a current for each direction `j`.
The component indexed by `i` is `-∑ₐ Fⁱᵃ Fⱼₐ - δⁱⱼ L`. -/
def maxwellStress (g : Matrix ι ι R) (j : ι) : ι →₀ PolynomialJet R ι (ι ⊕ β) :=
  maxwellBoundaryTerm g (Sum.elim (fieldStrength j) 0) -
    Finsupp.single j (maxwellLagrangian g)

theorem maxwellTranslationCurrent_apply [DecidableEq ι] (g : Matrix ι ι R) (j i : ι) :
    maxwellTranslationCurrent (β := β) g j i =
      -(∑ a, raisedFieldStrength g i a * X (Sum.inr (Sum.inl a, Finsupp.single j 1))) -
        if i = j then maxwellLagrangian g else 0 := by
  rw [maxwellTranslationCurrent, sub_apply, maxwellBoundaryTerm_apply, Finsupp.single_apply]

theorem maxwellStress_apply [DecidableEq ι] (g : Matrix ι ι R) (j i : ι) :
    maxwellStress (β := β) g j i =
      -(∑ a, raisedFieldStrength g i a * fieldStrength j a) -
        if i = j then maxwellLagrangian g else 0 := by
  rw [maxwellStress, sub_apply, maxwellBoundaryTerm_apply, Finsupp.single_apply]
  rfl

/-- The canonical momentum conjugate to `Dᵢ Aₐ` is `-Fⁱᵃ`. On first derivatives of
the potential, this partial derivative agrees with the prolonged variation `Qₐ = xⁱ`
supported on component `a`. -/
theorem pderiv_maxwellLagrangian {g : Matrix ι ι R} (hg : g.IsSymm) (i a : ι) :
    pderiv (Sum.inr (Sum.inl a, Finsupp.single i 1)) (maxwellLagrangian (β := β) g) =
      -raisedFieldStrength g i a := by
  classical
  let Q : ι ⊕ β → PolynomialJet R ι (ι ⊕ β) :=
    Sum.elim (fun b ↦ if b = a then X (Sum.inl i) else 0) 0
  have he (μ ν : ι) :
      pderiv (Sum.inr (Sum.inl a, Finsupp.single i 1))
        (X (Sum.inr (Sum.inl ν, Finsupp.single μ 1)) : PolynomialJet R ι (ι ⊕ β)) =
        totalDeriv μ (Q (Sum.inl ν)) := by
    by_cases h : ν = a <;>
      simp [Q, h, Pi.single_apply, Finsupp.single_left_inj one_ne_zero]
  have hf (μ ν : ι) :
      pderiv (Sum.inr (Sum.inl a, Finsupp.single i 1))
        (fieldStrength (R := R) (β := β) μ ν) = evolutionaryDeriv Q (fieldStrength μ ν) := by
    rw [evolutionaryDeriv_fieldStrength, fieldStrength_def, map_sub, he, he]
  calc
    _ = evolutionaryDeriv Q (maxwellLagrangian g) := by
      simp only [maxwellLagrangian_def, raisedFieldStrength_def, map_sum, Derivation.map_smul,
        Derivation.leibniz, hf]
    _ = _ := by
      rw [evolutionaryDeriv_maxwellLagrangian_eq_neg_sum hg]
      simp [Q, apply_ite (totalDeriv _), mul_ite]

/-- The translation current is the usual canonical tensor built from the partial
derivatives of the Lagrangian. In particular, the diagonal term is `-L = +F²/4`. -/
theorem maxwellTranslationCurrent_eq_sum_pderiv [DecidableEq ι] {g : Matrix ι ι R}
    (hg : g.IsSymm) (j i : ι) :
    maxwellTranslationCurrent (β := β) g j i =
      (∑ a, pderiv (Sum.inr (Sum.inl a, Finsupp.single i 1)) (maxwellLagrangian g) *
        X (Sum.inr (Sum.inl a, Finsupp.single j 1))) -
      if i = j then maxwellLagrangian g else 0 := by
  simp only [maxwellTranslationCurrent_apply, pderiv_maxwellLagrangian hg, neg_mul,
    Finset.sum_neg_distrib]

@[simp]
theorem maxwellGaugeShift_maxwellLagrangian (ε : PolynomialJet R ι (ι ⊕ β))
    (g : Matrix ι ι R) :
    maxwellGaugeShift ε (maxwellLagrangian g) = maxwellLagrangian g := by
  simp only [maxwellLagrangian_def, map_smul, map_sum, map_mul, maxwellGaugeShift_fieldStrength,
    maxwellGaugeShift_raisedFieldStrength]

/-- The improved stress is unchanged by a finite gauge substitution. -/
@[simp]
theorem maxwellGaugeShift_maxwellStress (ε : PolynomialJet R ι (ι ⊕ β))
    (g : Matrix ι ι R) (j i : ι) :
    maxwellGaugeShift ε (maxwellStress g j i) = maxwellStress g j i := by
  classical
  rw [maxwellStress_apply]
  split <;> simp

/-- Under a finite shift of the potential, the canonical tensor picks up precisely
the gauge current of the differentiated parameter. -/
theorem maxwellGaugeShift_maxwellTranslationCurrent (ε : PolynomialJet R ι (ι ⊕ β))
    (g : Matrix ι ι R) (j i : ι) :
    maxwellGaugeShift ε (maxwellTranslationCurrent g j i) =
      maxwellTranslationCurrent g j i +
        maxwellBoundaryTerm g (maxwellGauge (totalDeriv j ε)) i := by
  classical
  have hx (a : ι) :
      maxwellGaugeShift ε (X (Sum.inr (Sum.inl a, Finsupp.single j 1))) =
        X (Sum.inr (Sum.inl a, Finsupp.single j 1)) + totalDeriv a (totalDeriv j ε) := by
    simp only [maxwellGaugeShift, substitution_X_field, iteratedTotalDeriv_single, pow_one,
      Derivation.coeFn_coe, map_add, totalDeriv_X_field, zero_add, maxwellGauge_inl]
    rw [totalDeriv_comm j a]
  have h : maxwellGaugeShift ε (if i = j then maxwellLagrangian g else 0) =
      if i = j then maxwellLagrangian g else 0 := by split <;> simp
  simp only [maxwellTranslationCurrent_apply, map_sub, map_neg, map_sum, map_mul, h, hx,
    maxwellGaugeShift_raisedFieldStrength, mul_add, Finset.sum_add_distrib,
    maxwellBoundaryTerm_apply, maxwellGauge_inl]
  abel

/-- The improved Maxwell stress is invariant under every infinitesimal gauge transformation,
including those with field-dependent parameter. -/
@[simp]
theorem evolutionaryDeriv_maxwellGauge_maxwellStress (g : Matrix ι ι R)
    (ε : PolynomialJet R ι (ι ⊕ β)) (j i : ι) :
    evolutionaryDeriv (maxwellGauge ε) (maxwellStress g j i) = 0 := by
  classical
  rw [maxwellStress_apply]
  split <;> simp

/-- **Canonical versus gauge-invariant stress.** Their difference is the gauge current with
parameter `Aⱼ`, independently of the field equations. -/
theorem maxwellTranslationCurrent_sub_maxwellStress (g : Matrix ι ι R) (j : ι) :
    maxwellTranslationCurrent (β := β) g j - maxwellStress g j =
      maxwellBoundaryTerm g (maxwellGauge (X (Sum.inr (Sum.inl j, 0)))) := by
  classical
  ext1 i
  simp only [sub_apply, maxwellTranslationCurrent_apply, maxwellStress_apply,
    maxwellBoundaryTerm_apply, maxwellGauge_inl, totalDeriv_X_field, zero_add,
    fieldStrength_def, mul_sub, Finset.sum_sub_distrib]
  abel

/-- **Maxwell improvement formula.** The difference is the divergence of the alternating
superpotential `Aⱼ Fᵃⁱ` together with an explicit Euler term `-Aⱼ Eⁱ`. -/
theorem maxwellTranslationCurrent_sub_maxwellStress_apply {g : Matrix ι ι R} (hg : g.IsSymm)
    (j i : ι) :
    maxwellTranslationCurrent (β := β) g j i - maxwellStress g j i =
      superpotentialCurrent (fun a b ↦ X (Sum.inr (Sum.inl j, 0)) *
        raisedFieldStrength g a b) i -
      X (Sum.inr (Sum.inl j, 0)) * euler (Sum.inl i) (maxwellLagrangian g) := by
  rw [← sub_apply, maxwellTranslationCurrent_sub_maxwellStress, maxwellBoundaryTerm_maxwellGauge hg]

/-- The canonical current changes under a gauge variation by the gauge current of
`Dⱼ ε`. This change need not vanish even on a free solution. -/
theorem evolutionaryDeriv_maxwellGauge_maxwellTranslationCurrent (g : Matrix ι ι R)
    (ε : PolynomialJet R ι (ι ⊕ β)) (j i : ι) :
    evolutionaryDeriv (maxwellGauge ε) (maxwellTranslationCurrent g j i) =
      maxwellBoundaryTerm g (maxwellGauge (totalDeriv j ε)) i := by
  classical
  rw [maxwellTranslationCurrent_apply, maxwellBoundaryTerm_apply]
  have h : evolutionaryDeriv (maxwellGauge ε)
      (if i = j then maxwellLagrangian g else 0) = 0 := by split <;> simp
  simp only [map_sub, h, sub_zero, map_neg, map_sum, Derivation.leibniz, smul_eq_mul,
    evolutionaryDeriv_maxwellGauge_raisedFieldStrength, mul_zero, add_zero,
    evolutionaryDeriv_X_field, iteratedTotalDeriv_single, pow_one, Derivation.coeFn_coe,
    maxwellGauge_inl]
  exact congrArg Neg.neg (Finset.sum_congr rfl fun a _ ↦
    congrArg (raisedFieldStrength g i a * ·) (totalDeriv_comm j a ε))

/-- A covariant translation changes the Maxwell Lagrangian by a total derivative. -/
theorem evolutionaryDeriv_fieldStrength_maxwellLagrangian (g : Matrix ι ι R) (j : ι) :
    evolutionaryDeriv (Sum.elim (fieldStrength j) 0)
        (maxwellLagrangian (β := β) g) =
      totalDeriv j (maxwellLagrangian g) := by
  simp only [maxwellLagrangian_def, raisedFieldStrength_def, Derivation.map_smul, map_sum,
    Derivation.leibniz, smul_eq_mul, evolutionaryDeriv_fieldStrength_fieldStrength]

/-- **Local balance of Maxwell stress.** Before imposing the equations of motion, the
divergence of the stress column in direction `j` is `-∑ₐ Fⱼₐ Eᵃ`. -/
theorem totalDivergence_maxwellStress {g : Matrix ι ι R} (hg : g.IsSymm) (j : ι) :
    totalDivergence R ι (ι ⊕ β) (maxwellStress g j) =
      -∑ a, fieldStrength j a * euler (Sum.inl a) (maxwellLagrangian g) := by
  classical
  rw [maxwellStress, totalDivergence_sub_eq_neg_finsum_mul_euler
    (evolutionaryDeriv_maxwellLagrangian hg (Sum.elim (fieldStrength j) 0))
    (by rw [totalDivergence_single, evolutionaryDeriv_fieldStrength_maxwellLagrangian])]
  rw [finsum_eq_sum_of_support_subset (s := Finset.univ.map Function.Embedding.inl),
    Finset.sum_map]
  · rfl
  · rintro (a | b) ha
    · simp
    · simp at ha

/-- The corresponding canonical balance uses `Dⱼ Aₐ` in place of `Fⱼₐ`. -/
theorem totalDivergence_maxwellTranslationCurrent {g : Matrix ι ι R} (hg : g.IsSymm)
    (j : ι) :
    totalDivergence R ι (ι ⊕ β) (maxwellTranslationCurrent g j) =
      -∑ a, X (Sum.inr (Sum.inl a, Finsupp.single j 1)) *
        euler (Sum.inl a) (maxwellLagrangian g) := by
  have h := congrArg (totalDivergence R ι (ι ⊕ β))
    (maxwellTranslationCurrent_sub_maxwellStress g j)
  rw [map_sub, totalDivergence_maxwellStress hg,
    totalDivergence_maxwellBoundaryTerm_maxwellGauge hg] at h
  simp only [fieldStrength_def, totalDeriv_X_field, zero_add, sub_mul, Finset.sum_sub_distrib] at h
  rw [sub_eq_iff_eq_add] at h
  rw [h]
  abel

end

end TauCeti.PolynomialJet
