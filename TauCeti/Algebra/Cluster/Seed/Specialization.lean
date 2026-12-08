/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.Seed.Exchange
public import TauCeti.Algebra.QuantumTorus.Specialization

/-!
# Specialization of a quantum exchange in its source chart

Evaluating the Laurent parameter at one sends the finite Laurent representative of an
exchange element to the classical exchange element in any chart of the specialized
polynomial data at unit parameter. This applies to all coordinates of a one-step mutation.
-/

public section

open LaurentPolynomial

namespace TauCeti.Seed

variable {R I K D F : Type*} [CommSemiring R] [Fintype I] [DecidableEq I]
  {row : K ↪ I} [Semiring D] [Algebra R[T;T⁻¹] D] [Semiring F] [Algebra R F]
  {s : Seed (CoefficientSystem.trivial R[T;T⁻¹]) row (genericUnit R) D}
  {t : Seed (CoefficientSystem.trivial R) row 1 F}

/-- When the classical seed has the specialized polynomial data, specializing any
representative of the quantum exchange element in its source chart evaluates to the classical
exchange element. -/
theorem specializeOne_eval_exchangeElement (k : K)
    (hstate : t.state = s.state.map (laurentEval (1 : Rˣ)).toRingHom.toMonoidWithZeroHom)
    {p : QuantumTorus R[T;T⁻¹] (I →₀ ℤ) (genericUnit R) s.form}
    (hp : s.chart.eval p = s.exchangeElement k) :
    (BasedChart.untwistedEquiv (fun _ _ ↦ one_zpow _) t.chart).val
      (QuantumTorus.specializeOne s.form p) = t.exchangeElement k := by
  have hp' := s.chart.eval_injective (hp.trans (s.exchangeElement_eq_eval k))
  rw [hp', t.exchangeElement_def]
  simp [QuantumTorus.specializeOne_smul, hstate]

variable [DecidableEq K] {s' : Seed (CoefficientSystem.trivial R[T;T⁻¹]) row (genericUnit R) D}
  {t' : Seed (CoefficientSystem.trivial R) row 1 F} {k : K}

/-- In corresponding source charts, each coordinate of the next quantum seed specializes
to the corresponding classical coordinate. The quantum representative belongs to the source
torus, where it is uniquely determined by the faithful chart. -/
theorem IsMutation.specializeOne_eval_coordinate (hs : s.IsMutation k s')
    (ht : t.IsMutation k t')
    (hstate : t.state = s.state.map (laurentEval (1 : Rˣ)).toRingHom.toMonoidWithZeroHom)
    (i : I) {p : QuantumTorus R[T;T⁻¹] (I →₀ ℤ) (genericUnit R) s.form}
    (hp : s.chart.eval p = (s'.chart.monomial (Finsupp.single i 1) : D)) :
    (BasedChart.untwistedEquiv (fun _ _ ↦ one_zpow _) t.chart).val
      (QuantumTorus.specializeOne s.form p) = (t'.chart.monomial (Finsupp.single i 1) : F) := by
  obtain rfl | hi := eq_or_ne i (row k)
  · rw [hs.coordinate_eq] at hp
    rw [ht.coordinate_eq]
    exact specializeOne_eval_exchangeElement k hstate hp
  · rw [hs.coordinate_eq_of_ne i hi] at hp
    have hp' := s.chart.eval_injective (hp.trans (s.chart.eval_monomial _).symm)
    rw [hp', ht.coordinate_eq_of_ne i hi]
    simp

end TauCeti.Seed
