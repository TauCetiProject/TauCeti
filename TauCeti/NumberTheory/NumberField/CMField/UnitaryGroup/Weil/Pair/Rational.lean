/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Pair.Basic
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Determinant.Rational

/-!
# The Weil representation of a pair at rational points

Let `ω_{a,b}` be the Weil representation of `G(s) × G(s′)` on the space of data of `Hom(S, T)`
(`TauCeti.WeilData.pairWeilRep`), for hermitian spaces `S`, `T` with adelic frames and automorphic
characters `a`, `b` of `U(1)`. Determinants of rational points are principal ideles, so the
character `a(det γ′) b(det γ)⁻¹` of the pair is trivial at rational points `γ ∈ Γ_S`, `γ′ ∈ Γ_T`,
and `ω_{a,b}(γ, γ′)` is the Weil operator of `x ↦ γ′ x γ⁻¹`. The theta kernels of the pair use
this in `TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.Rational.Basic`.

## Main results

* `TauCeti.WeilData.pairCharacter_eq_one_of_mem_rationalPoints`: the character of the pair is
  trivial on rational points.
* `TauCeti.WeilData.pairWeilRep_of_mem_rationalPoints`: `ω_{a,b}(γ, γ′)` is the Weil operator of
  `x ↦ γ′ x γ⁻¹`.
* `TauCeti.WeilData.pairWeilRep_mul_of_mem_rationalPoints`: `ω_{a,b}(γ g, γ′ h)` is the Weil
  operator of `x ↦ γ′ x γ⁻¹` after `ω_{a,b}(g, h)`.

## Attribution

Ported from `New.pairWeil_of_mem_Gamma` in `src/Lib/Weil/DualPair/WeilAction.lean` of the
community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean).
-/

public section
noncomputable section

open NumberField TauCeti.GlobalNumberFields.HeckeCharacter

namespace TauCeti

namespace WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {s' : n' → ℤˣ} {S : FramedHermitianSpace E s} {T : FramedHermitianSpace E s'}
  (a b : normOneAutomorphicCharacters E) {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7)

/-- The **character of the pair is trivial on rational points**: `a(det γ′) b(det γ)⁻¹ = 1` for
`γ ∈ Γ_S` and `γ′ ∈ Γ_T`. -/
theorem pairCharacter_eq_one_of_mem_rationalPoints {γ : adelicUnitaryGroup E s}
    {γ' : adelicUnitaryGroup E s'} (hγ : γ ∈ S.rationalPoints) (hγ' : γ' ∈ T.rationalPoints) :
    pairCharacter s s' a b (γ, γ') = 1 := by
  rw [pairCharacter_apply,
    mem_normOneAutomorphicCharacters_iff.1 a.property _
      (adelicUnitaryGroup.det_mem_principalSubgroup_of_mem_rationalPoints hγ'),
    mem_normOneAutomorphicCharacters_iff.1 b.property _
      (adelicUnitaryGroup.det_mem_principalSubgroup_of_mem_rationalPoints hγ), inv_one, mul_one]

/-- For rational points `γ ∈ Γ_S` and `γ′ ∈ Γ_T`, `ω_{a,b}(γ, γ′)` is the Weil operator of
`x ↦ γ′ x γ⁻¹`. -/
theorem pairWeilRep_of_mem_rationalPoints {γ : adelicUnitaryGroup E s}
    {γ' : adelicUnitaryGroup E s'} (hγ : γ ∈ S.rationalPoints) (hγ' : γ' ∈ T.rationalPoints)
    (f : W.spaceOfData (pairSigns s' s)) :
    W.pairWeilRep s s' a b h₄ h₇ (γ, γ') f =
      W.dataWeilRep (pairSigns s' s) h₄ h₇ (adelicUnitaryGroup.onHom E s s' (γ, γ')) f := by
  rw [pairWeilRep_apply, pairCharacter_eq_one_of_mem_rationalPoints a b hγ hγ', Units.val_one,
    one_smul]

/-- For rational points `γ ∈ Γ_S` and `γ′ ∈ Γ_T`, `ω_{a,b}(γ g, γ′ h)` is the Weil operator of
`x ↦ γ′ x γ⁻¹` after `ω_{a,b}(g, h)`. -/
theorem pairWeilRep_mul_of_mem_rationalPoints {γ : adelicUnitaryGroup E s}
    {γ' : adelicUnitaryGroup E s'} (hγ : γ ∈ S.rationalPoints) (hγ' : γ' ∈ T.rationalPoints)
    (g : adelicUnitaryGroup E s) (h : adelicUnitaryGroup E s')
    (f : W.spaceOfData (pairSigns s' s)) :
    W.pairWeilRep s s' a b h₄ h₇ (γ * g, γ' * h) f =
      W.dataWeilRep (pairSigns s' s) h₄ h₇ (adelicUnitaryGroup.onHom E s s' (γ, γ'))
        (W.pairWeilRep s s' a b h₄ h₇ (g, h) f) := by
  rw [← Prod.mk_mul_mk, map_mul, mul_apply_eq_comp,
    pairWeilRep_of_mem_rationalPoints W a b h₄ h₇ hγ hγ']

end WeilData

end TauCeti
