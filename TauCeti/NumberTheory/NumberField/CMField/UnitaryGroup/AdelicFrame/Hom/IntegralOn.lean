/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.Hom
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IntegralOn
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Kronecker
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Idempotent.Kronecker

/-!
# The action of a pair on `Hom(S, T)` at a set of finite places

Let `E` be a CM field and `G(s)`, `G(s′)` adelic unitary groups, acting on `n′ × n` matrices by
`x ↦ h x g⁻¹` (`TauCeti.adelicUnitaryGroup.onHom`). For finite points `g = (1, k)`, `h = (1, k′)`
the finite part of this action is the invertible matrix `k′ ⊗ (k⁻¹)ᵀ`. Its cut along a set of
finite places stable under conjugation is the action of the cuts of `k` and `k′`, and it is
integral at the places where `k` and `k′` are.

## Main results

* `TauCeti.adelicUnitaryGroup.coe_finitePart_onHom_ofFinite_eq_kroneckerHom`: the finite part of
  `x ↦ k′ x k⁻¹` as a Kronecker product in the general linear group.
* `TauCeti.adelicUnitaryGroup.cut_finitePart_onHom_ofFinite`: its cut along a set of places.
* `TauCeti.adelicUnitaryGroup.finitePart_onHom_ofFinite_mem_integralOn`: its integrality at a set
  of places.

## Attribution

The last statement is adapted from `New.G.onHom_atPlace_mem` in
`src/Lib/Weil/DualPair/FiniteAction.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean).
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open Matrix Matrix.GeneralLinearGroup NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

namespace adelicUnitaryGroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {s' : n' → ℤˣ}

/-- The finite part of `x ↦ h x g⁻¹` at the finite points `g = (1, k)`, `h = (1, k′)` is
`k′ ⊗ (k⁻¹)ᵀ`. -/
theorem coe_finitePart_onHom_ofFinite_eq_kroneckerHom (k : finiteAdelicUnitaryGroup E n)
    (k' : finiteAdelicUnitaryGroup E n') :
    (finitePart E (pairSigns s' s) (onHom E s s' (ofFinite E s k, ofFinite E s' k')) :
        GL (n' × n) 𝔸ᶠ[E]) =
      kroneckerHom ((k' : GL n' 𝔸ᶠ[E]), inverseTranspose (k : GL n 𝔸ᶠ[E])) := by
  ext : 1
  rw [coe_finitePart_onHom_ofFinite, coe_kroneckerHom, coe_inverseTranspose, Subgroup.coe_inv]

/-- The cut along `S` of the finite part of `x ↦ k′ x k⁻¹` is the finite part of the same action for
the cuts of `k` and `k′` along `S`. -/
theorem cut_finitePart_onHom_ofFinite {S : Set (HeightOneSpectrum (𝓞 E))}
    (hS : conjPlace ⁻¹' S = S) (k : finiteAdelicUnitaryGroup E n)
    (k' : finiteAdelicUnitaryGroup E n') :
    finiteAdelicUnitaryGroup.cut E (n' × n) S hS
        (finitePart E (pairSigns s' s) (onHom E s s' (ofFinite E s k, ofFinite E s' k'))) =
      finitePart E (pairSigns s' s) (onHom E s s'
        (ofFinite E s (finiteAdelicUnitaryGroup.cut E n S hS k),
          ofFinite E s' (finiteAdelicUnitaryGroup.cut E n' S hS k'))) := by
  apply Subtype.ext
  rw [finiteAdelicUnitaryGroup.coe_cut, coe_finitePart_onHom_ofFinite_eq_kroneckerHom,
    coe_finitePart_onHom_ofFinite_eq_kroneckerHom, IsIdempotentElem.cutGL_kroneckerHom,
    IsIdempotentElem.cutGL_inverseTranspose, finiteAdelicUnitaryGroup.coe_cut,
    finiteAdelicUnitaryGroup.coe_cut]

/-- If `k` and `k′` are integral at the places of `B`, so is `x ↦ k′ x k⁻¹`. -/
theorem finitePart_onHom_ofFinite_mem_integralOn {B : Set (HeightOneSpectrum (𝓞 E))}
    {k : finiteAdelicUnitaryGroup E n} (hk : k ∈ finiteAdelicUnitaryGroup.integralOn E n B)
    {k' : finiteAdelicUnitaryGroup E n'} (hk' : k' ∈ finiteAdelicUnitaryGroup.integralOn E n' B) :
    finitePart E (pairSigns s' s) (onHom E s s' (ofFinite E s k, ofFinite E s' k')) ∈
      finiteAdelicUnitaryGroup.integralOn E (n' × n) B := by
  have hB : conjPlace ⁻¹' (B ∪ conjPlace ⁻¹' B) = B ∪ conjPlace ⁻¹' B :=
    Function.Involutive.preimage_union_preimage conjPlace_conjPlace B
  rw [← finiteAdelicUnitaryGroup.integralOn_union_preimage_conjPlace,
    ← finiteAdelicUnitaryGroup.cut_mem_integralAdelicUnitaryGroup_iff_mem_integralOn hB] at hk hk' ⊢
  rw [cut_finitePart_onHom_ofFinite]
  exact finitePart_onHom_ofFinite_mem_integralAdelicUnitaryGroup hk hk'

end adelicUnitaryGroup

end TauCeti
