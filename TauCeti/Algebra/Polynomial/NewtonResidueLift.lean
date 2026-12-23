/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.NewtonLift

/-!
# Lifting algebraic scalars through powers of a uniformizer

The first-order residue lift is the input to the chart argument in
`New.Lift.Chart.IsChartOf.exists_mem_bicommutant_xi_pow_dvd_sub`, in
`src/Lib/PadicHodge/Crystalline/FixedRatios.lean` of the community Riemann Hypothesis repository at
`bc0e48a9c6` (Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace RingHom

/-- If the residue of a separable scalar lifts to a subalgebra, then the scalar lifts to
that subalgebra modulo every power of a generator of the residue kernel. -/
theorem exists_mem_pow_dvd_sub_of_residue_mem_subalgebra {F K A D C : Type*}
    [Field F] [CommRing K] [Algebra F K] [CommRing A] [Algebra F A]
    [CommRing D] [Algebra F D] [CommRing C] (i : A →ₐ[F] D) (res : D →+* C)
    {ξ : D} (hres : ∀ x : D, res x = 0 → ξ ∣ x)
    (T : Subalgebra F A) (j : K →ₐ[F] D) {a : K} (ha : IsSeparable F a)
    (hlift : res (j a) ∈ Set.range (fun t : T ↦ res (i t))) (m : ℕ) :
    ∃ t ∈ T, ξ ^ m ∣ i t - j a := by
  obtain ⟨t, ht⟩ := hlift
  have htξ : ξ ∣ (i.comp T.val) t - j a := by
    apply hres
    rwa [AlgHom.comp_apply, map_sub, sub_eq_zero]
  have ha₀ : Polynomial.aeval (j a) (minpoly F a) = 0 := by
    rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  obtain ⟨s, hs⟩ := (i.comp T.val).exists_pow_dvd_map_sub_of_separable ha ha₀ htξ m
  exact ⟨s, s.property, hs⟩

end RingHom

#lint only simpNF unusedArguments
