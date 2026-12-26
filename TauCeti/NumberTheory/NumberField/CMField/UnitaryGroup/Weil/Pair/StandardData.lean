/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.StandardData.WeilRep
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.Hom.IntegralOn
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Pair.Basic

/-!
# Standard data under finite points of the pair

Let `p` be a prime and `ι : ℂ →+* F` a ring map to an ultrametric normed `ℚ_p`-algebra. Finite
points `(1, k)`, `(1, k′)` of the pair `U(S) × U(T)`, integral at the places above `p`, keep the
standard data of `Hom(S, T)` at `p` standard, once the value of the character of the pair at them
is integral under `ι`.

## Main results

* `TauCeti.WeilData.pairWeilRep_ofFinite_mem_standardData_padic`: stability of `p`-adic standard
  data under finite points integral above `p`.

## Attribution

Adapted from `New.Parameters.pairWeil_mem_standardData` in
`src/New/UpperBound/Kernels/ThetaLiftGauge.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit bc0e48a9c6 (Apache 2.0),
where the spaces are standard definite and the characters have a weight.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField.AdeleRing

namespace TauCeti.WeilData

open ReproducingModel adelicUnitaryGroup

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {s' : n' → ℤˣ} (a b : normOneAutomorphicCharacters E)
  {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  {F : Type*} [NormedField F] [IsUltrametricDist F] (p : ℕ) [Fact p.Prime]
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
  have hv : ((NormedField.valuation (K := F)).comap ι)
      (pairCharacter s s' a b (ofFinite E s k, ofFinite E s' k') : ℂ) ≤ 1 := by
    rw [Valuation.comap_apply, NormedField.valuation_apply]
    exact_mod_cast hχ
  rw [pairWeilRep_apply, ← ofFinite_finitePart_onHom_ofFinite]
  exact W.smul_mem_standardData hv (W.dataWeilRep_ofFinite_mem_standardData_padic h₄ h₇ p ι
    (finitePart_onHom_ofFinite_mem_integralOn hk hk') hf)

end TauCeti.WeilData
