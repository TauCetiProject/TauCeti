/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Toric.Delzant.Quotient.Volume
import TauCeti.Algebra.Group.Pi.Lemmas
import TauCeti.MeasureTheory.Measure.Lebesgue.Weighted.Simplex

/-!
# The Duistermaat–Heckman measures of `ℂPⁿ` and of its circles

Let `Δ_a = {y | 0 ≤ y (e k) for every k, and ∑ k, y (e k) ≤ a}` be the standard simplex of size
`a > 0` in `(ℝⁿ)*`, `n ≥ 1`, and let `(M_Δ, ω_Δ)` be its Delzant quotient, which is `ℂPⁿ` with
`2π a` times the Fubini–Study form (`TauCeti.Toric.DelzantQuotient.simplexDiffeomorph`), with the
moment map `μ_Δ : M_Δ → (ℝⁿ)*` of its torus action
(`TauCeti.Toric.DelzantQuotient.reducedMomentMap`). This file computes the Duistermaat–Heckman
measures of `ℂPⁿ` explicitly, both for the whole torus and for two kinds of circle subgroups.

* **The torus.** Read in the coordinates `y ↦ (y (e k))_k` of `(ℝⁿ)*`, the Duistermaat–Heckman
  measure `(μ_Δ)_* |ω_Δⁿ / n!|` is `(2π)ⁿ` times Lebesgue measure on the standard simplex
  `{x ∈ ℝⁿ | 0 ≤ x k, ∑ k, x k ≤ a}`
  (`TauCeti.Toric.duistermaatHeckmanMeasure_delzantQuotientSymplecticForm_simplex`).
* **The diagonal circle.** The circle with weight `(1, …, 1)` in the torus `ℝⁿ / 2πℤⁿ` has the
  moment map `⟨μ_Δ, (1, …, 1)⟩ = ∑ k, μ_Δ (e k)`. Its Duistermaat–Heckman measure has the density
  `(2π)ⁿ s^(n-1) / (n-1)!` on `[0, a]`
  (`duistermaatHeckmanMeasure_delzantQuotientSymplecticForm_reducedMomentMap_apply_one_simplex`).
* **A coordinate circle.** The circle with weight `e k` has the moment map `⟨μ_Δ, e k⟩`. Its
  Duistermaat–Heckman measure has the density `(2π)ⁿ (a - s)^(n-1) / (n-1)!` on `[0, a]`
  (`duistermaatHeckmanMeasure_delzantQuotientSymplecticForm_reducedMomentMap_apply_single_simplex`).

Both circle densities are polynomials of degree `n - 1` on the interval of regular values, the
degree bound `n - m` of the Duistermaat–Heckman theorem for a circle (`m = 1`) acting on a
manifold of dimension `2n`. For `ℂP¹`, the two-sphere of area `2π a`, both are the constant
density `2π` of Archimedes' theorem. The densities follow from the torus formula by pushing
Lebesgue measure on the simplex forward by the sum of the coordinates and by a coordinate
(`TauCeti.map_volume_restrict_setOf_sum_mul_le_sum_mul`,
`TauCeti.map_volume_restrict_setOf_sum_mul_le_eval`), since the Duistermaat–Heckman measure of a
composite `g ∘ μ` is the pushforward by `g` of that of `μ`
(`TauCeti.SmoothTwoForm.duistermaatHeckmanMeasure_comp`).

## References

* J. J. Duistermaat and G. J. Heckman, *On the variation in the cohomology of the symplectic form
  of the reduced phase space*, Invent. Math. 69 (1982), 259–268.
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 30.
-/

public section

noncomputable section

open Module MeasureTheory Set Real
open scoped Manifold ContDiff ENNReal

namespace TauCeti.Toric

open DelzantQuotient

variable {n : ℕ} [NeZero n] {a : ℝ}

/-- The Duistermaat–Heckman measure of a function `g` of the coordinates `y ↦ (y (e k))_k` of the
moment map of `ℂPⁿ` is the pushforward by `g` of `(2π)ⁿ` times Lebesgue measure on the standard
simplex. -/
private theorem duistermaatHeckmanMeasure_simplex_comp (ha : 0 < a)
    [MeasurableSpace (DelzantQuotient ((Int.castAddHom ℝ).compLeft (Fin n))
      (simplexNormal (Fin n)) (simplexSupport a))]
    [BorelSpace (DelzantQuotient ((Int.castAddHom ℝ).compLeft (Fin n)) (simplexNormal (Fin n))
      (simplexSupport a))]
    {F : Type*} [MeasurableSpace F] {g : (Fin n → ℝ) → F} (hg : Measurable g) :
    letI := (isDelzant_simplex ha).delzantQuotientChartedSpace (isIntegralLattice_intCast n)
    haveI : Fact (finrank ℝ (ProperSMul.QuotientModelSpace
        (kernelTorusLieAlgebra ((Int.castAddHom ℝ).compLeft (Fin n)) (simplexNormal (Fin n)))
        (Fin (Fintype.card (Option (Fin n)) + finrank ℝ (Fin n → ℝ)) → ℝ)) = 2 * n) :=
      ⟨by rw [(isDelzant_simplex ha).finrank_delzantQuotientModelSpace
        (isIntegralLattice_intCast n), Module.finrank_fin_fun]⟩
    haveI := (isDelzant_simplex ha).isManifold_delzantQuotient (isIntegralLattice_intCast n)
    haveI := compactSpace_delzantQuotient (isDelzant_simplex (κ := Fin n) ha).isBounded
    ((isDelzant_simplex ha).delzantQuotientSymplecticForm
        (isIntegralLattice_intCast n)).duistermaatHeckmanMeasure n
        (fun q ↦ g fun k ↦ reducedMomentMap (c := simplexSupport a)
          (surjective_linearCombination_simplexNormal (κ := Fin n)) q (Pi.single k 1)) =
      ENNReal.ofReal (2 * π) ^ n •
        (volume.restrict {x : Fin n → ℝ | (∀ k, 0 ≤ x k) ∧ ∑ k, x k ≤ a}).map g := by
  let _ := (isDelzant_simplex ha).delzantQuotientChartedSpace (isIntegralLattice_intCast n)
  have := (isDelzant_simplex ha).isManifold_delzantQuotient (isIntegralLattice_intCast n)
  have := compactSpace_delzantQuotient (isDelzant_simplex (κ := Fin n) ha).isBounded
  have : Fact (finrank ℝ (ProperSMul.QuotientModelSpace
      (kernelTorusLieAlgebra ((Int.castAddHom ℝ).compLeft (Fin n)) (simplexNormal (Fin n)))
      (Fin (Fintype.card (Option (Fin n)) + finrank ℝ (Fin n → ℝ)) → ℝ)) = 2 * n) :=
    ⟨by rw [(isDelzant_simplex ha).finrank_delzantQuotientModelSpace
      (isIntegralLattice_intCast n), Module.finrank_fin_fun]⟩
  borelize (StrongDual ℝ (Fin n → ℝ))
  let E := ((isIntegralLattice_intCast n).dualBasis (Pi.basisFun ℤ (Fin n))).equivFun
  have hmp := (isIntegralLattice_intCast n).measurePreserving_dualBasis_equivFun
    (Pi.basisFun ℤ (Fin n))
  -- The coordinates of the moment map are those of the dual basis of the standard lattice.
  have hE : (fun q ↦ g fun k ↦ reducedMomentMap (c := simplexSupport a)
      (surjective_linearCombination_simplexNormal (κ := Fin n)) q (Pi.single k 1)) =
      (g ∘ E) ∘ reducedMomentMap (c := simplexSupport a)
        (surjective_linearCombination_simplexNormal (κ := Fin n)) := by
    funext q
    simp only [Function.comp_apply]
    congr 1
    funext k
    simp [E, AddMonoidHom.compLeft_single]
  -- In these coordinates the simplex `Δ_a` is the standard simplex.
  have hpre : facetPolyhedron ((Int.castAddHom ℝ).compLeft (Fin n)) (simplexNormal (Fin n))
      (simplexSupport a) = E ⁻¹' {x : Fin n → ℝ | (∀ k, 0 ≤ x k) ∧ ∑ k, x k ≤ a} := by
    ext y
    simp [E, mem_facetPolyhedron_simplex_iff, AddMonoidHom.compLeft_single]
  have hS : MeasurableSet {x : Fin n → ℝ | (∀ k, 0 ≤ x k) ∧ ∑ k, x k ≤ a} := by
    simp only [ofPred_and, ofPred_forall]
    exact (MeasurableSet.iInter fun k ↦ measurableSet_le measurable_const
      (measurable_pi_apply k)).inter (measurableSet_le (by fun_prop) measurable_const)
  rw [hE, SmoothTwoForm.duistermaatHeckmanMeasure_comp (hg.comp hmp.measurable)
      (continuous_reducedMomentMap (c := simplexSupport a)
        (surjective_linearCombination_simplexNormal (κ := Fin n))).measurable,
    (isDelzant_simplex ha).duistermaatHeckmanMeasure_delzantQuotientSymplecticForm
      (isIntegralLattice_intCast n) (surjective_linearCombination_simplexNormal (κ := Fin n)),
    Measure.map_smul, hpre, ← Measure.map_map hg hmp.measurable,
    (hmp.restrict_preimage hS).map_eq]
  exact (hg.comp hmp.measurable).aemeasurable

/-- **The Duistermaat–Heckman measure of `ℂPⁿ`.** For `a > 0`, the moment map of the Delzant
quotient of the standard simplex of size `a`, which is `ℂPⁿ`, read in the coordinates
`y ↦ (y (e k))_k`, pushes the Liouville measure forward to `(2π)ⁿ` times Lebesgue measure on the
standard simplex `{x ∈ ℝⁿ | 0 ≤ x k, ∑ k, x k ≤ a}`. -/
theorem duistermaatHeckmanMeasure_delzantQuotientSymplecticForm_simplex (ha : 0 < a)
    [MeasurableSpace (DelzantQuotient ((Int.castAddHom ℝ).compLeft (Fin n))
      (simplexNormal (Fin n)) (simplexSupport a))]
    [BorelSpace (DelzantQuotient ((Int.castAddHom ℝ).compLeft (Fin n)) (simplexNormal (Fin n))
      (simplexSupport a))] :
    letI := (isDelzant_simplex ha).delzantQuotientChartedSpace (isIntegralLattice_intCast n)
    haveI : Fact (finrank ℝ (ProperSMul.QuotientModelSpace
        (kernelTorusLieAlgebra ((Int.castAddHom ℝ).compLeft (Fin n)) (simplexNormal (Fin n)))
        (Fin (Fintype.card (Option (Fin n)) + finrank ℝ (Fin n → ℝ)) → ℝ)) = 2 * n) :=
      ⟨by rw [(isDelzant_simplex ha).finrank_delzantQuotientModelSpace
        (isIntegralLattice_intCast n), Module.finrank_fin_fun]⟩
    haveI := (isDelzant_simplex ha).isManifold_delzantQuotient (isIntegralLattice_intCast n)
    haveI := compactSpace_delzantQuotient (isDelzant_simplex (κ := Fin n) ha).isBounded
    ((isDelzant_simplex ha).delzantQuotientSymplecticForm
        (isIntegralLattice_intCast n)).duistermaatHeckmanMeasure n
        (fun q k ↦ reducedMomentMap (c := simplexSupport a)
          (surjective_linearCombination_simplexNormal (κ := Fin n)) q (Pi.single k 1)) =
      ENNReal.ofReal (2 * π) ^ n •
        volume.restrict {x : Fin n → ℝ | (∀ k, 0 ≤ x k) ∧ ∑ k, x k ≤ a} := by
  simpa using duistermaatHeckmanMeasure_simplex_comp ha measurable_id

/-- **The Duistermaat–Heckman measure of the diagonal circle of `ℂPⁿ`.** For `a > 0`, the circle
with weight `(1, …, 1)` acting on `ℂPⁿ`, the Delzant quotient of the standard simplex of size `a`,
has the moment map `q ↦ ⟨μ_Δ q, (1, …, 1)⟩`. It pushes the Liouville measure forward to the
measure on `[0, a]` with density `(2π)ⁿ s^(n-1) / (n-1)!`. -/
theorem
    duistermaatHeckmanMeasure_delzantQuotientSymplecticForm_reducedMomentMap_apply_one_simplex
    (ha : 0 < a)
    [MeasurableSpace (DelzantQuotient ((Int.castAddHom ℝ).compLeft (Fin n))
      (simplexNormal (Fin n)) (simplexSupport a))]
    [BorelSpace (DelzantQuotient ((Int.castAddHom ℝ).compLeft (Fin n)) (simplexNormal (Fin n))
      (simplexSupport a))] :
    letI := (isDelzant_simplex ha).delzantQuotientChartedSpace (isIntegralLattice_intCast n)
    haveI : Fact (finrank ℝ (ProperSMul.QuotientModelSpace
        (kernelTorusLieAlgebra ((Int.castAddHom ℝ).compLeft (Fin n)) (simplexNormal (Fin n)))
        (Fin (Fintype.card (Option (Fin n)) + finrank ℝ (Fin n → ℝ)) → ℝ)) = 2 * n) :=
      ⟨by rw [(isDelzant_simplex ha).finrank_delzantQuotientModelSpace
        (isIntegralLattice_intCast n), Module.finrank_fin_fun]⟩
    haveI := (isDelzant_simplex ha).isManifold_delzantQuotient (isIntegralLattice_intCast n)
    haveI := compactSpace_delzantQuotient (isDelzant_simplex (κ := Fin n) ha).isBounded
    ((isDelzant_simplex ha).delzantQuotientSymplecticForm
        (isIntegralLattice_intCast n)).duistermaatHeckmanMeasure n
        (fun q ↦ reducedMomentMap (c := simplexSupport a)
          (surjective_linearCombination_simplexNormal (κ := Fin n)) q 1) =
      ENNReal.ofReal (2 * π) ^ n • (volume.restrict (Icc 0 a)).withDensity
        fun s ↦ ENNReal.ofReal (s ^ (n - 1) / (n - 1).factorial) := by
  -- The weight `(1, …, 1)` is the sum of the coordinate vectors.
  have hone : (fun q ↦ reducedMomentMap (c := simplexSupport a)
      (surjective_linearCombination_simplexNormal (κ := Fin n)) q 1) =
      fun q ↦ (fun x : Fin n → ℝ ↦ ∑ k, x k) fun k ↦ reducedMomentMap (c := simplexSupport a)
        (surjective_linearCombination_simplexNormal (κ := Fin n)) q (Pi.single k 1) := by
    funext q
    beta_reduce
    rw [← map_sum]
    congr 1
    simpa using (Finset.univ_sum_single (1 : Fin n → ℝ)).symm
  have h := map_volume_restrict_setOf_sum_mul_le_sum_mul (ι := Fin n) (a := fun _ ↦ 1)
    (fun _ ↦ one_pos) a
  simp only [one_mul, Finset.prod_const_one, mul_one, Fintype.card_fin] at h
  rw [hone, duistermaatHeckmanMeasure_simplex_comp ha (by fun_prop), h]

/-- **The Duistermaat–Heckman measure of a coordinate circle of `ℂPⁿ`.** For `a > 0`, the circle
with weight `e k` acting on `ℂPⁿ`, the Delzant quotient of the standard simplex of size `a`, has
the moment map `q ↦ ⟨μ_Δ q, e k⟩`. It pushes the Liouville measure forward to the measure on
`[0, a]` with density `(2π)ⁿ (a - s)^(n-1) / (n-1)!`. -/
theorem
    duistermaatHeckmanMeasure_delzantQuotientSymplecticForm_reducedMomentMap_apply_single_simplex
    (ha : 0 < a)
    [MeasurableSpace (DelzantQuotient ((Int.castAddHom ℝ).compLeft (Fin n))
      (simplexNormal (Fin n)) (simplexSupport a))]
    [BorelSpace (DelzantQuotient ((Int.castAddHom ℝ).compLeft (Fin n)) (simplexNormal (Fin n))
      (simplexSupport a))] (k : Fin n) :
    letI := (isDelzant_simplex ha).delzantQuotientChartedSpace (isIntegralLattice_intCast n)
    haveI : Fact (finrank ℝ (ProperSMul.QuotientModelSpace
        (kernelTorusLieAlgebra ((Int.castAddHom ℝ).compLeft (Fin n)) (simplexNormal (Fin n)))
        (Fin (Fintype.card (Option (Fin n)) + finrank ℝ (Fin n → ℝ)) → ℝ)) = 2 * n) :=
      ⟨by rw [(isDelzant_simplex ha).finrank_delzantQuotientModelSpace
        (isIntegralLattice_intCast n), Module.finrank_fin_fun]⟩
    haveI := (isDelzant_simplex ha).isManifold_delzantQuotient (isIntegralLattice_intCast n)
    haveI := compactSpace_delzantQuotient (isDelzant_simplex (κ := Fin n) ha).isBounded
    ((isDelzant_simplex ha).delzantQuotientSymplecticForm
        (isIntegralLattice_intCast n)).duistermaatHeckmanMeasure n
        (fun q ↦ reducedMomentMap (c := simplexSupport a)
          (surjective_linearCombination_simplexNormal (κ := Fin n)) q (Pi.single k 1)) =
      ENNReal.ofReal (2 * π) ^ n • (volume.restrict (Icc 0 a)).withDensity
        fun s ↦ ENNReal.ofReal ((a - s) ^ (n - 1) / (n - 1).factorial) := by
  have h := map_volume_restrict_setOf_sum_mul_le_eval (ι := Fin n) (a := fun _ ↦ 1)
    (fun _ ↦ one_pos) a k
  simp only [one_mul, Finset.prod_const_one, mul_one, div_one, Fintype.card_fin] at h
  rw [← h]
  exact duistermaatHeckmanMeasure_simplex_comp ha (measurable_pi_apply k)

end TauCeti.Toric
