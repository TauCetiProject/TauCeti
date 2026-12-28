/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.Hom
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IntegralOn
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Idempotent.Kronecker
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose

/-!
# The action of a pair on `Hom(S, T)` at a set of finite places

Let `E` be a CM field and `G(s)`, `G(s′)` adelic unitary groups, acting on `n′ × n` matrices by
`x ↦ h x g⁻¹` (`TauCeti.adelicUnitaryGroup.onHom`). For finite points `g = (1, k)`, `h = (1, k′)`
the finite part of this action is the invertible matrix `k′ ⊗ (k⁻¹)ᵀ`. Its cut along a set of
finite places stable under conjugation is the action of the cuts of `k` and `k′`, and it is
integral at the places where `k` and `k′` are. For arbitrary points `g`, `h` the finite part of
`x ↦ h x g⁻¹` depends only on the finite parts of `g` and `h`, so it is integral at, or supported
on, a set of places when they are.

## Main results

* `TauCeti.adelicUnitaryGroup.cut_finitePart_onHom_ofFinite`: the cut along a set of places of
  the finite part of `x ↦ k′ x k⁻¹`.
* `TauCeti.adelicUnitaryGroup.finitePart_onHom_ofFinite_mem_integralOn`: its integrality at a set
  of places.
* `TauCeti.adelicUnitaryGroup.det_cutGL_finitePart_onHom_ofFinite`: the determinant of its cut
  along any set `S` of places, `det(k′_S)^{|n|} · (det(k_S)^{|n′|})⁻¹`.
* `TauCeti.adelicUnitaryGroup.finitePart_onHom_mem_integralOn`,
  `TauCeti.adelicUnitaryGroup.finitePart_onHom_mem_supportedOn`: `x ↦ h x g⁻¹` is integral
  (supported) on `A` when `g_f` and `h_f` are.

## Attribution

`TauCeti.adelicUnitaryGroup.finitePart_onHom_ofFinite_mem_integralOn` is adapted from
`New.G.onHom_atPlace_mem` in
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

/-- The determinant of the cut along `S` of the finite part `u` of `x ↦ k′ x k⁻¹` on `n′ × n`
matrices: `det u_S = det(k′_S)^{|n|} · (det(k_S)^{|n′|})⁻¹`, where `k_S` is the matrix equal to `k`
at the places of `S` and to `1` elsewhere. -/
theorem det_cutGL_finitePart_onHom_ofFinite (S : Set (HeightOneSpectrum (𝓞 E)))
    (k : finiteAdelicUnitaryGroup E n) (k' : finiteAdelicUnitaryGroup E n') :
    GeneralLinearGroup.det ((isIdempotentElem_indicatorOne S).cutGL
        (finitePart E (pairSigns s' s) (onHom E s s' (ofFinite E s k, ofFinite E s' k')) :
          GL (n' × n) 𝔸ᶠ[E])) =
      GeneralLinearGroup.det ((isIdempotentElem_indicatorOne S).cutGL (k' : GL n' 𝔸ᶠ[E])) ^
          Fintype.card n *
        (GeneralLinearGroup.det ((isIdempotentElem_indicatorOne S).cutGL (k : GL n 𝔸ᶠ[E])) ^
          Fintype.card n')⁻¹ := by
  rw [coe_finitePart_onHom_ofFinite_eq_kroneckerHom, IsIdempotentElem.cutGL_kroneckerHom,
    IsIdempotentElem.cutGL_inverseTranspose, det_kroneckerHom, det_inverseTranspose, inv_pow]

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

/-- If `g ∈ G(s)` and `h ∈ G(s′)` have finite parts integral on `A`, then so has `x ↦ h x g⁻¹`. -/
theorem finitePart_onHom_mem_integralOn
    {A : Set (HeightOneSpectrum (𝓞 E))} {g : adelicUnitaryGroup E s} {h : adelicUnitaryGroup E s'}
    (hg : finitePart E s g ∈ finiteAdelicUnitaryGroup.integralOn E n A)
    (hh : finitePart E s' h ∈ finiteAdelicUnitaryGroup.integralOn E n' A) :
    finitePart E (pairSigns s' s) (onHom E s s' (g, h)) ∈
      finiteAdelicUnitaryGroup.integralOn E (n' × n) A := by
  rw [finitePart_onHom_eq_finitePart_onHom_ofFinite]
  exact finitePart_onHom_ofFinite_mem_integralOn hg hh

/-- If `g ∈ G(s)` and `h ∈ G(s′)` have finite parts supported on `A`, then so has
`x ↦ h x g⁻¹`. -/
theorem finitePart_onHom_mem_supportedOn
    {A : Set (HeightOneSpectrum (𝓞 E))} {g : adelicUnitaryGroup E s} {h : adelicUnitaryGroup E s'}
    (hg : finitePart E s g ∈ finiteAdelicUnitaryGroup.supportedOn E n A)
    (hh : finitePart E s' h ∈ finiteAdelicUnitaryGroup.supportedOn E n' A) :
    finitePart E (pairSigns s' s) (onHom E s s' (g, h)) ∈
      finiteAdelicUnitaryGroup.supportedOn E (n' × n) A := by
  rw [finiteAdelicUnitaryGroup.mem_supportedOn_iff] at hg hh ⊢
  intro w hw
  -- At `w`, the finite part is `h_w ⊗ (g_w⁻¹)ᵀ`, and `g_w = 1`, `h_w = 1`.
  rw [finitePart_onHom_eq_finitePart_onHom_ofFinite, finiteAdelicUnitaryGroup.proj_eq_map,
    coe_finitePart_onHom_ofFinite_eq_kroneckerHom, GeneralLinearGroup.map_kroneckerHom,
    GeneralLinearGroup.map_inverseTranspose, ← finiteAdelicUnitaryGroup.proj_eq_map,
    ← finiteAdelicUnitaryGroup.proj_eq_map, hg w hw, hh w hw, map_one, Prod.mk_one_one, map_one]

end adelicUnitaryGroup

end TauCeti
