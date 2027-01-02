/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.PadicIntegralAlgebra.Analytic
public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Analytic

/-!
# Weights as analytic coefficients on the principal units

Let `O_p = ℤ_p ⊗[ℤ] 𝓞 K` be the integral `p`-adic algebra of a number field `K`. For
`1 < (p - 1) s` the principal unit group `H_s = 1 + pˢ O_p` is uniform of dimension
`d = [K : ℚ]`, and a topological generating family `u₁, …, u_d` of `H_s` gives the chart

```text
ℤ_pᵈ ≃ₜ H_s ⊆ O_pˣ,     x ↦ u₁ ^ x₁ ⋯ u_d ^ x_d.
```

A continuous weight `κ : O_pˣ → Rˣ` defines the rank-one continuous representation `R(κ)` of
`O_pˣ` (`TauCeti.ContinuousRep.ofCharacter`). This file shows that it is a finite analytic
coefficient in these charts, in the sense of `TauCeti.ContinuousRep.IsAnalytic`. This translates
the analyticity of weights on the uniform principal unit groups, proved in
`TauCeti.NumberTheory.NumberField.PadicIntegralAlgebra.Analytic`, through
`TauCeti.ContinuousRep.isAnalytic_ofCharacter_iff`.

* If `‖κ(uᵢ) - 1‖ < r_h = p ^ (-1 / ((p - 1) pʰ))` for every generator, then `R(κ)` is analytic of
  level `h` in the chart of `u`.
* For any complete ultrametric normed commutative `ℚ_p`-algebra `R`, the line `R(κ)` is analytic
  at every level in the charts of `H_s` for every deep enough `s`; the depth depends on `κ`.
* If the norm of `R` is power-multiplicative, as on a uniform Banach `ℚ_p`-algebra, a single
  level serves for the charts of every uniform `H_s`.

## Main results

All declarations are in the namespace `TauCeti.NumberField.PadicIntegralAlgebra`.

* `isAnalytic_ofCharacter_of_norm_sub_one_lt`: the criterion on the generators.
* `exists_forall_isAnalytic_ofCharacter`: analyticity at every level on deep principal units.
* `exists_forall_le_isAnalytic_ofCharacter`: analyticity at a common level on every uniform
  principal unit group, for a power-multiplicative norm.

## References

* F. Andreatta, A. Iovita, V. Pilloni, *The adic, cuspidal, Hilbert eigenvarieties*, Res. Math.
  Sci. 3 (2016), §2, Proposition 2.8.
* G. Boxer, V. Pilloni, *Higher Coleman theory*, §6.1.
-/

public section

namespace TauCeti.NumberField.PadicIntegralAlgebra

variable {K : Type*} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
  {R : Type*} [NormedCommRing R] [Algebra ℤ_[p] R] [IsBoundedSMul ℤ_[p] R]
  [Module ℚ_[p] R] [IsBoundedSMul ℚ_[p] R] [IsUltrametricDist R] [CompleteSpace R]
  [NormOneClass R]

/-- **The criterion on the generators.** Let `1 < (p - 1) s` and let `u₁, …, u_d` topologically
generate `H_s`. If `‖κ(uᵢ) - 1‖ < r_h` for every `i`, then the line `R(κ)` is analytic of level `h`
in the chart `x ↦ u₁ ^ x₁ ⋯ u_d ^ x_d` of `H_s`. -/
theorem isAnalytic_ofCharacter_of_norm_sub_one_lt (κ : (PadicIntegralAlgebra K p)ˣ →ₜ* Rˣ)
    {s h : ℕ} (hs : 1 < (p - 1) * s) {u : Fin (Module.finrank ℚ K) → principalUnits K p s}
    (hu : (Subgroup.closure (Set.range u)).topologicalClosure = ⊤)
    (hκ : ∀ i, ‖((κ (u i) : Rˣ) : R) - 1‖ < amiceRadius p h) :
    (ContinuousRep.ofCharacter κ).IsAnalytic (fun x ↦ (isUniform_principalUnits hs
      |>.padicPowProdHomeomorph hu (topologicalGeneratorRankNat_principalUnits hs).symm x :
        (PadicIntegralAlgebra K p)ˣ)) h := by
  obtain ⟨f, -, hf⟩ :=
    exists_eval_eq_apply_padicPowProdHomeomorph_of_norm_sub_one_lt ℤ_[p] κ hs hu hκ
  exact (ContinuousRep.isAnalytic_ofCharacter_iff κ).mpr
    ((isPolydiscAnalytic_iff ℤ_[p]).mpr ⟨f, hf⟩)

/-- **Weights are analytic coefficients on deep principal units.** For a continuous weight `κ`
there is a depth `s₀` such that for every `s ≥ s₀` with `1 < (p - 1) s` and every topological
generating family `u₁, …, u_d` of `H_s`, the line `R(κ)` is analytic of every level `h` in the
chart `x ↦ u₁ ^ x₁ ⋯ u_d ^ x_d`. The depth depends on `κ`. -/
theorem exists_forall_isAnalytic_ofCharacter (κ : (PadicIntegralAlgebra K p)ˣ →ₜ* Rˣ) :
    ∃ s₀, ∀ s, s₀ ≤ s → ∀ (hs : 1 < (p - 1) * s)
      {u : Fin (Module.finrank ℚ K) → principalUnits K p s}
      (hu : (Subgroup.closure (Set.range u)).topologicalClosure = ⊤) (h : ℕ),
      (ContinuousRep.ofCharacter κ).IsAnalytic (fun x ↦ (isUniform_principalUnits hs
        |>.padicPowProdHomeomorph hu (topologicalGeneratorRankNat_principalUnits hs).symm x :
          (PadicIntegralAlgebra K p)ˣ)) h := by
  obtain ⟨s₀, hs₀⟩ :=
    exists_forall_exists_eval_eq_apply_padicPowProdHomeomorph ℤ_[p] (R := R) κ
  refine ⟨s₀, fun s hss hs u hu h ↦ ?_⟩
  obtain ⟨f, -, hf⟩ := hs₀ s hss hs hu h
  exact (ContinuousRep.isAnalytic_ofCharacter_iff κ).mpr
    ((isPolydiscAnalytic_iff ℤ_[p]).mpr ⟨f, hf⟩)

/-- **Weights on a uniform algebra are analytic coefficients at a common level.** If the norm of
`R` is power-multiplicative, as on a uniform Banach `ℚ_p`-algebra, then for every continuous weight
`κ` there is a level `h` such that for every `k ≥ h`, every `s` with `1 < (p - 1) s` and every
topological generating family `u₁, …, u_d` of `H_s`, the line `R(κ)` is analytic of level `k` in
the chart `x ↦ u₁ ^ x₁ ⋯ u_d ^ x_d`. -/
theorem exists_forall_le_isAnalytic_ofCharacter (hR : IsPowMul (‖·‖ : R → ℝ))
    (κ : (PadicIntegralAlgebra K p)ˣ →ₜ* Rˣ) :
    ∃ h, ∀ k, h ≤ k → ∀ {s : ℕ} (hs : 1 < (p - 1) * s)
      {u : Fin (Module.finrank ℚ K) → principalUnits K p s}
      (hu : (Subgroup.closure (Set.range u)).topologicalClosure = ⊤),
      (ContinuousRep.ofCharacter κ).IsAnalytic (fun x ↦ (isUniform_principalUnits hs
        |>.padicPowProdHomeomorph hu (topologicalGeneratorRankNat_principalUnits hs).symm x :
          (PadicIntegralAlgebra K p)ˣ)) k := by
  obtain ⟨h, hh⟩ :=
    exists_forall_le_exists_eval_eq_apply_padicPowProdHomeomorph ℤ_[p] hR κ
  refine ⟨h, fun k hk s hs u hu ↦ ?_⟩
  obtain ⟨f, -, hf⟩ := hh k hk hs hu
  exact (ContinuousRep.isAnalytic_ofCharacter_iff κ).mpr
    ((isPolydiscAnalytic_iff ℤ_[p]).mpr ⟨f, hf⟩)

end TauCeti.NumberField.PadicIntegralAlgebra
