/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.Seed.UniversalCoefficients.LaurentCoord

/-!
# Specialization of universal Laurent coordinates

Coefficientwise specialization of universal Laurent coordinates recovers the coordinates
of a classical scalar-coefficient seed along any admitted mutation word.

## References

* S. Fomin and A. Zelevinsky, [*Cluster algebras IV:
  Coefficients*](https://arxiv.org/abs/math/0602259), §2, for specializing universal
  expressions in the exchange coefficients.
* L. Chekhov and M. Shapiro, [*Teichmüller spaces of Riemann surfaces with orbifold points of
  arbitrary order and cluster variables*](https://arxiv.org/abs/1111.3963), §2, and
  T. Nakanishi, [*Structure of seeds in generalized cluster
  algebras*](https://arxiv.org/abs/1409.5967), §2, for the polynomial mutation rules.
-/

public section

noncomputable section

namespace TauCeti.Seed

open LaurentRing UniversalCoefficientRing

section WordSpecialization

private theorem isMutationWord_laurentChart_step
    {I K B C : Type*} [CommRing C] [Semiring B] [Algebra C B] [Fintype I] [DecidableEq I]
    [DecidableEq K] {row : K ↪ I} {s t' t : Seed (CoefficientSystem.trivial C) row 1 B}
    (r : K → ℕ) (hdeg : ∀ k, (s.state.polynomial k).degree = r k)
    (w : List K) (k : K) (hw : s.IsMutationWord w t') (hmut : t'.IsMutation k t)
    (ih : ∀ i : I,
      s.laurentChart (AddMonoidAlgebra.mapRingHom (I →₀ ℤ) (specialize s.state.polynomial hdeg)
        (laurentCoordOf s.state r hdeg w i)) =
        (t'.chart.monomial (Finsupp.single i 1) : B)) :
    s.laurentChart (AddMonoidAlgebra.mapRingHom (I →₀ ℤ) (specialize s.state.polynomial hdeg)
      (laurentCoordOf s.state r hdeg (w ++ [k]) (row k))) =
      (t.chart.monomial (Finsupp.single (row k) 1) : B) := by
  let φ := specialize s.state.polynomial hdeg
  have hmul := congrArg (fun p ↦ s.laurentChart (AddMonoidAlgebra.mapRingHom (I →₀ ℤ) φ p))
    (laurentCoord_append_singleton_mul s.state.exchange r
      (fun j ↦ hdeg j ▸ (s.state.polynomial j).degree_pos)
      (fun i j ↦ hdeg j ▸ s.state.degree_dvd i j) w k)
  have hstate : ((seedOf s.state r hdeg).state.mutationWord
      (CoefficientSystem.trivial _) w).map φ.toMonoidWithZeroHom = t'.state := by
    rw [seedOf, seed_state, ExchangeData.map_mutationWord_trivial, map_exchangeData_specialize,
      hw.state_eq]
  simp only [seedOf, seed_state] at hstate
  have hscalar : φ.toMonoidWithZeroHom.comp (CoefficientSystem.trivial _).toScalar =
      (CoefficientSystem.trivial C).toScalar.comp φ.toMonoidWithZeroHom := by
    simp [CoefficientSystem.trivial_toScalar]
  have heval : s.laurentChart.comp (MvPolynomial.aeval (fun i ↦
        AddMonoidAlgebra.mapRingHom (I →₀ ℤ) φ (laurentCoordOf s.state r hdeg w i))) =
      t'.laurentChart.comp MvPolynomial.toLaurent :=
    MvPolynomial.algHom_ext fun i ↦ by
      simpa only [AlgHom.comp_apply, MvPolynomial.aeval_X, MvPolynomial.toLaurent_X, laurentChart_X]
        using ih i
  have hleft : s.laurentChart (AddMonoidAlgebra.mapRingHom (I →₀ ℤ) φ
        (laurentCoordOf s.state r hdeg (w ++ [k]) (row k))) *
      (t'.chart.monomial (Finsupp.single (row k) 1) : B) =
      t'.exchangeElement k * (t'.chart.monomial (Finsupp.single (row k) 1) : B) := by
    conv_lhs => rw [← ih (row k)]
    rw [← map_mul, ← map_mul, hmul, MvPolynomial.map_aeval_eq_aeval_map φ _
      (AddMonoidAlgebra.mapRingHom_comp_algebraMap φ).symm,
      ExchangeData.map_exchangeNumeratorPolynomial φ hscalar, hstate,
      t'.exchangeElement_mul_coordinate_eq_polynomial]
    exact DFunLike.congr_fun heval _
  rw [hmut.coordinate_eq]
  exact (t'.chart.monomial (Finsupp.single (row k) 1)).isUnit.mul_right_cancel hleft

/-- Coefficientwise specialization of the universal Laurent coordinates gives the coordinates
along every admitted word in a classical scalar-coefficient seed over a commutative ring. -/
theorem IsMutationWord.laurentChart_mapRingHom_laurentCoord
    {I K B C : Type*} [CommRing C] [Semiring B] [Algebra C B] [Fintype I] [DecidableEq I]
    [DecidableEq K] {row : K ↪ I} {s t : Seed (CoefficientSystem.trivial C) row 1 B}
    (r : K → ℕ) (hdeg : ∀ k, (s.state.polynomial k).degree = r k)
    {w : List K} (h : s.IsMutationWord w t) (i : I) :
    s.laurentChart (AddMonoidAlgebra.mapRingHom (I →₀ ℤ) (specialize s.state.polynomial hdeg)
      (laurentCoordOf s.state r hdeg w i)) =
      (t.chart.monomial (Finsupp.single i 1) : B) := by
  induction w using List.reverseRecOn generalizing t i with
  | nil =>
    obtain rfl := isMutationWord_nil_iff.mp h
    simp
  | append_singleton w k ih =>
    obtain ⟨t', hw, hkw⟩ := isMutationWord_append_iff.mp h
    have hmut : t'.IsMutation k t := isMutationWord_singleton_iff.mp hkw
    by_cases hi : i = row k
    · subst hi
      exact isMutationWord_laurentChart_step r hdeg w k hw hmut (ih hw)
    · rw [laurentCoordOf, laurentCoord_append_singleton_of_ne _ _ _ _ w hi, ih hw i,
        congrArg Units.val (hmut.coordinate_eq_of_ne i hi)]

end WordSpecialization

end TauCeti.Seed
