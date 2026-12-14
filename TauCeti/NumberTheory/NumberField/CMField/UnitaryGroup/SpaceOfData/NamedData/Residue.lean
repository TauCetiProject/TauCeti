/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.NamedData
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.SchwartzBruhat.Residue

/-!
# The datum named by a function of residues

Let `S` be a set of finite places disjoint from its conjugate and `N` a nonzero ideal of `𝒪_E`.
A function `Ψ` of residues modulo `N Ô` on `n` coordinates lifts to a function `lift Ψ` on
`𝔸_fⁿ` (`TauCeti.integralBoxResidueLift`), which is Schwartz–Bruhat above `S`. Hence `lift Ψ`
names an operator on the space of data. Since the lift is linear, so is `Ψ ↦ lift Ψ` as a map into
the Schwartz–Bruhat combinations that name operators.

## Main definitions

* `TauCeti.WeilData.integralBoxResidueLiftRange`: the complex linear map `Ψ ↦ lift Ψ` into the
  range of `TauCeti.WeilData.schrodingerCombination`.

## Main results

* `TauCeti.WeilData.integralBoxResidueLift_mem_range_schrodingerCombination`: the lift of any
  function of residues modulo `N Ô` names a datum.
* `TauCeti.WeilData.coe_integralBoxResidueLiftRange`: the value of
  `TauCeti.WeilData.integralBoxResidueLiftRange` at `Ψ` is `lift Ψ`.
-/

public noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField

namespace TauCeti.WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n : Type*} [Fintype n] {S : Set (HeightOneSpectrum (𝓞 E))}

/-- The lift of a function `Ψ` of residues modulo `N Ô` always names a datum: it is
Schwartz–Bruhat above `S`. -/
theorem integralBoxResidueLift_mem_range_schrodingerCombination
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    {N : Ideal (𝓞 E)} (hN : N ≠ ⊥) (Ψ : (n → integralAdeles (𝓞 E) E ⧸ completedIdeal E N) → ℂ) :
    integralBoxResidueLift S N Ψ ∈ LinearMap.range (W.schrodingerCombination S) :=
  W.mem_range_schrodingerCombination hc (isSchwartzBruhatAbove_integralBoxResidueLift S hN Ψ)

/-- The lift `Ψ ↦ lift Ψ` of functions of residues modulo `N Ô`, for `S` disjoint from its
conjugate and `N ≠ 0`, as a complex linear map into the range of `W.schrodingerCombination S`,
where `lift Ψ` lies by `integralBoxResidueLift_mem_range_schrodingerCombination`. -/
def integralBoxResidueLiftRange (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    {N : Ideal (𝓞 E)} (hN : N ≠ ⊥) :
    ((n → integralAdeles (𝓞 E) E ⧸ completedIdeal E N) → ℂ) →ₗ[ℂ]
      LinearMap.range (W.schrodingerCombination (n := n) S) where
  toFun Ψ := ⟨_, W.integralBoxResidueLift_mem_range_schrodingerCombination hc hN Ψ⟩
  map_add' Ψ Ψ' := Subtype.ext (integralBoxResidueLift_add _ _ Ψ Ψ')
  map_smul' c Ψ := Subtype.ext (integralBoxResidueLift_smul _ _ c Ψ)

/-- The value of `integralBoxResidueLiftRange` at `Ψ` is the lift of `Ψ`. -/
@[simp]
theorem coe_integralBoxResidueLiftRange
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0) {N : Ideal (𝓞 E)}
    (hN : N ≠ ⊥) (Ψ : (n → integralAdeles (𝓞 E) E ⧸ completedIdeal E N) → ℂ) :
    (W.integralBoxResidueLiftRange hc hN Ψ : (n → FiniteAdeleRing (𝓞 E) E) → ℂ) =
      integralBoxResidueLift S N Ψ :=
  (rfl)

end TauCeti.WeilData
