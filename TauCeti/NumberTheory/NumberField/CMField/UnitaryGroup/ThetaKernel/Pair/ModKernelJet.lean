/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.Jet.Series
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.StandardData.WeilRep
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.Hom.IntegralOn
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Pair.Laws

/-!
# Kernels modulo an ideal at finite points as jets

Let `θ` be a linear form on the space of data of `Hom(S, T)`, with signs `(i, j) ↦ s′ᵢ sⱼ`. At
finite points `g = (1, k)`, `h = (1, k′)` the kernel modulo `𝔪` of a function `Ψ` of residues
and a polynomial `P` homogeneous of degree `d` is a jet: for every scale `t`,
`jet_P(J_t(ω_{a,b}(g, h) F_Ψ)) = t ^ d θ_{a,b}[Ψ, P](g, h)`, where `F_Ψ = lift Ψ · vac` is the
finite datum named by `Ψ`. Finite points integral above a prime `p` keep standard data at `p`
standard, once the value of the character of the pair is integral.

## Main results

* `TauCeti.WeilData.jetPairing_jetSeries_pairWeilRep_ofFinite`: the kernel modulo `𝔪` at finite
  points as a jet of the jet series of the translated datum.
* `TauCeti.WeilData.pairWeilRep_ofFinite_mem_standardData_padic`: stability of `p`-adic standard
  data under finite points integral above `p`.

## Attribution

Adapted from `New.Rows.jet_jetSeries_pairWeil_vacuumDatum` in
`src/New/UpperBound/Kernels/DefiniteKernelSize.lean` and `New.Parameters.pairWeil_mem_standardData`
in `src/New/UpperBound/Kernels/ThetaLiftGauge.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit bc0e48a9c6 (Apache 2.0),
where the spaces are standard definite and the characters have a weight.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField MvPolynomial
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField.AdeleRing

namespace TauCeti.WeilData

open ReproducingModel adelicUnitaryGroup

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {s' : n' → ℤˣ} (a b : normOneAutomorphicCharacters E)
  {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)

section Jet

variable [DecidableEq (InfinitePlace E)] {𝔪 : Modulus E} (h𝔪 : 𝔪.IsConjFree)

/-- **Kernels modulo `𝔪` at finite points are jets.** For `P` homogeneous of degree `d`, finite
points `k`, `k′`, a scale `t` and a constant `c`, the jet along `P` of the jet series at scale `t`
of `ω_{a,b}((1, k), (1, k′))` applied to `c` times the finite datum named by `Ψ` is
`c t ^ d θ_{a,b}[Ψ, P]((1, k), (1, k′))`. -/
theorem jetPairing_jetSeries_pairWeilRep_ofFinite (θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ)
    (Ψ : (n' × n → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
    {P : MvPolynomial (InfinitePlace E × n' × n) ℂ} {d : ℕ} (hP : P.IsHomogeneous d)
    (k : finiteAdelicUnitaryGroup E n) (k' : finiteAdelicUnitaryGroup E n') (t c : ℂ) :
    jetPairing P (W.jetSeries θ t (W.pairWeilRep s s' a b h₄ h₇ (ofFinite E s k, ofFinite E s' k')
        (c • W.schrodingerOp (pairSigns s' s) h𝔪.indicatorOne_support_mul_star_eq_zero
          (W.integralBoxResidueLiftRange h𝔪.indicatorOne_support_mul_star_eq_zero
            𝔪.finitePart_ne_bot Ψ)
          (W.dataVacuum (pairSigns s' s))))) =
      c * t ^ d * W.modKernel a b h₄ h₇ θ h𝔪 Ψ P (ofFinite E s k, ofFinite E s' k') := by
  rw [W.jetPairing_jetSeries_of_isHomogeneous hP, modKernel_apply, pairTheta_apply, modDatum_def,
    pairWeilRep_ofFinite_realIntegrated, map_smul, map_smul, map_smul, smul_eq_mul, mul_left_comm,
    mul_assoc]

end Jet

section Standard

variable {F : Type*} [NormedField F] [IsUltrametricDist F] (p : ℕ) [Fact p.Prime]
  [NormedAlgebra ℚ_[p] F] (ι : ℂ →+* F)

/-- **Stability of `p`-adic standard data under finite points of the pair.** Let `k`, `k′` be
finite points integral at the places above `p`, at which the character of the pair has an
integral value under `ι`. Then `ω_{a,b}((1, k), (1, k′))` maps the standard data of level `δ` at
`p` into themselves. -/
theorem pairWeilRep_ofFinite_mem_standardData_padic {δ : 𝓞 E} {c : ℂ}
    {k : finiteAdelicUnitaryGroup E n}
    (hk : k ∈ finiteAdelicUnitaryGroup.integralOn E n {w | (p : 𝓞 E) ∈ w.asIdeal})
    {k' : finiteAdelicUnitaryGroup E n'}
    (hk' : k' ∈ finiteAdelicUnitaryGroup.integralOn E n' {w | (p : 𝓞 E) ∈ w.asIdeal})
    (hχ : ‖ι (pairCharacter s s' a b (ofFinite E s k, ofFinite E s' k'))‖ ≤ 1)
    {f : W.spaceOfData (pairSigns s' s)}
    (hf : f ∈ W.standardData ((NormedField.valuation (K := F)).comap ι) (pairSigns s' s) δ
      {w | (p : 𝓞 E) ∉ w.asIdeal} c) :
    W.pairWeilRep s s' a b h₄ h₇ (ofFinite E s k, ofFinite E s' k') f ∈
      W.standardData ((NormedField.valuation (K := F)).comap ι) (pairSigns s' s) δ
        {w | (p : 𝓞 E) ∉ w.asIdeal} c := by
  have hmem : (pairCharacter s s' a b (ofFinite E s k, ofFinite E s' k') : ℂ) ∈
      ((NormedField.valuation (K := F)).comap ι).valuationSubring := by
    rw [Valuation.mem_valuationSubring_iff, Valuation.comap_apply, NormedField.valuation_apply]
    exact_mod_cast hχ
  rw [pairWeilRep_apply, ← ofFinite_finitePart_onHom_ofFinite]
  exact Submodule.smul_mem _
    (⟨_, hmem⟩ : ((NormedField.valuation (K := F)).comap ι).valuationSubring)
    (W.dataWeilRep_ofFinite_mem_standardData_padic h₄ h₇ p ι
      (finitePart_onHom_ofFinite_mem_integralOn hk hk') hf)

end Standard

end TauCeti.WeilData
