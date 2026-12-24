/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.Hom.IntegralOn
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.NamedData.WeilAction
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Pair.Laws
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.SchwartzBruhat.GeneralLinearGroup

/-!
# Finite points of the pair acting on named data

Let `W` be Weil data, `a`, `b` automorphic characters of `U(1)` and `ω_{a,b}` the twisted Weil
representation of `U(n)(𝔸) × U(n')(𝔸)` on the data of `n' × n` matrices. For a set `S` of finite
places with `S ∩ conj S = ∅`, a Schwartz–Bruhat function `Ψ` above `S` and a Fock vector `v`,
consider the named datum `v ⊗ (Ψ·vac)`.

* For integral finite points `k`, `k′`, `ω_{a,b}((1, k), (1, k′))` sends `v ⊗ (Ψ·vac)` to
  `a(det k′) b(det k)⁻¹ · v ⊗ ((Ψ ∘ u⁻¹)·vac)`, where `u` is the action `x ↦ k′ x k⁻¹` of `(k, k′)`
  on `n′ × n` matrices.
* For finite points `k`, `k′` supported on `S ∪ conj S` and any datum `f`,
  `ω_{a,b}((1, k), (1, k′))` sends `v ⊗ (Ψ·f)` to
  `a(det k′) b(det k)⁻¹ conj χ_𝔸(det u_S) · v ⊗ ((Ψ ∘ u⁻¹)·f)`, where `u_S` is `u` at the places of
  `S` and `1` elsewhere, and `χ_𝔸` is the adelic character of the Weil data.

## Main results

* `TauCeti.WeilData.pairWeilRep_ofFinite_realIntegrated_schrodingerOp`: integral finite points.
* `TauCeti.WeilData.pairWeilRep_ofFinite_realIntegrated_schrodingerOp_of_mem_supportedOn`: finite
  points supported on `S ∪ conj S`.

## Attribution

The statements are the local steps of `New.BottomOfTower` in
`src/New/OneLift/FalseLifts/BottomOfTower.lean` of leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC), where the
translation of the block datum by integral points is computed on the factorial boxes; here they are
stated for any Schwartz–Bruhat function above `S`, through the Weil action on named data
(`TauCeti.WeilData.dataWeilRep_schrodingerOp`,
`TauCeti.WeilData.dataWeilRep_ofFinite_schrodingerOp`).
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Matrix
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open scoped ComplexConjugate NumberField.AdeleRing

namespace TauCeti

open ReproducingModel adelicUnitaryGroup

namespace WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {s' : n' → ℤˣ} (a b : normOneAutomorphicCharacters E)
  {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  [DecidableEq (InfinitePlace E)] {S : Set (HeightOneSpectrum (𝓞 E))}

/-- **Integral finite points act on named data through the function**: for `k ∈ K₀(n)`,
`k′ ∈ K₀(n′)` and `Ψ` Schwartz–Bruhat above `S`, `ω_{a,b}((1, k), (1, k′))(v ⊗ (Ψ·vac))` is
`a(det k′) b(det k)⁻¹` times `v ⊗ ((Ψ ∘ u⁻¹)·vac)`, where `u` is the finite part of the action of
`(k, k′)` on `n′ × n` matrices. -/
theorem pairWeilRep_ofFinite_realIntegrated_schrodingerOp {k : finiteAdelicUnitaryGroup E n}
    (hk : k ∈ integralAdelicUnitaryGroup E n) {k' : finiteAdelicUnitaryGroup E n'}
    (hk' : k' ∈ integralAdelicUnitaryGroup E n')
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    {Ψ : (n' × n → 𝔸ᶠ[E]) → ℂ} (hΨ : IsSchwartzBruhatAbove S Ψ)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns s' s))) :
    W.pairWeilRep s s' a b h₄ h₇ (ofFinite E s k, ofFinite E s' k')
        (W.realIntegrated (pairSigns s' s) v
          (W.schrodingerOp (pairSigns s' s) hc ⟨Ψ, W.mem_range_schrodingerCombination hc hΨ⟩
            (W.dataVacuum (pairSigns s' s)))) =
      (pairCharacter s s' a b (ofFinite E s k, ofFinite E s' k') : ℂ) •
        W.realIntegrated (pairSigns s' s) v
          (W.schrodingerOp (pairSigns s' s) hc
            ⟨fun x ↦ Ψ ((adelicUnitaryGroup.finitePart E (pairSigns s' s)
                (onHom E s s' (ofFinite E s k, ofFinite E s' k')))⁻¹ • x),
              W.mem_range_schrodingerCombination hc (hΨ.comp_subgroup_smul _)⟩
            (W.dataVacuum (pairSigns s' s))) := by
  set u := adelicUnitaryGroup.finitePart E (pairSigns s' s)
    (onHom E s s' (ofFinite E s k, ofFinite E s' k')) with hu_def
  have hu : u ∈ integralAdelicUnitaryGroup E (n' × n) :=
    finitePart_onHom_ofFinite_mem_integralAdelicUnitaryGroup hk hk'
  -- `u` preserves the box above `S`.
  have hbox (y : n' × n → 𝔸ᶠ[E]) :
      (integralBox (K := E) (ι := n' × n) S : Set (n' × n → 𝔸ᶠ[E])).indicator
        (fun _ ↦ (1 : ℂ)) (u • y) =
          (integralBox (K := E) (ι := n' × n) S : Set _).indicator (fun _ ↦ 1) y := by
    classical
    simp only [Set.indicator_apply, SetLike.mem_coe, Subgroup.smul_def,
      GeneralLinearGroup.smul_mem_integralBox_iff
        (mem_integralAdelicUnitaryGroup_iff_mem_range_integralGL.1 hu)]
  rw [pairWeilRep_ofFinite_realIntegrated, pairWeilRep_apply,
    W.dataWeilRep_schrodingerOp h₄ h₇ hc hΨ, map_smul, ← hu_def]
  have hname {f₁ f₂ : (n' × n → 𝔸ᶠ[E]) → ℂ}
      (h₁ : f₁ ∈ LinearMap.range (W.schrodingerCombination S))
      (h₂ : f₂ ∈ LinearMap.range (W.schrodingerCombination S)) (h : f₁ = f₂) :
      W.schrodingerOp (pairSigns s' s) hc ⟨f₁, h₁⟩ =
        W.schrodingerOp (pairSigns s' s) hc ⟨f₂, h₂⟩ :=
    congrArg _ (Subtype.ext h)
  rw [hname _ (W.mem_range_schrodingerCombination hc (by
      simpa only [OpenAddSubgroup.coe_toAddSubgroup] using isSchwartzBruhatAbove_integralBox S))
      (funext hbox), schrodingerOp_indicator, projOn_dataVacuum,
    ← ofFinite_finitePart_onHom_ofFinite,
    W.dataWeilRep_ofFinite_dataVacuum_eq_self_of_mem_integralAdelicUnitaryGroup h₄ h₇ hu]

/-- **Finite points supported on `S ∪ conj S` act on named data through the function**: for `k`,
`k′` supported on `S ∪ conj S`, `Ψ` Schwartz–Bruhat above `S` and any datum `f`,
`ω_{a,b}((1, k), (1, k′))(v ⊗ (Ψ·f))` is `a(det k′) b(det k)⁻¹ · conj χ_𝔸(det u_S)` times
`v ⊗ ((Ψ ∘ u⁻¹)·f)`, where `u` is the finite part of the action `x ↦ k′ x k⁻¹` on `n′ × n` matrices,
`u_S` is `u` at the places of `S` and `1` elsewhere, and `χ_𝔸` is the adelic character of the Weil
data. -/
theorem pairWeilRep_ofFinite_realIntegrated_schrodingerOp_of_mem_supportedOn
    {k : finiteAdelicUnitaryGroup E n}
    (hk : k ∈ finiteAdelicUnitaryGroup.supportedOn E n (S ∪ HeightOneSpectrum.conjPlace ⁻¹' S))
    {k' : finiteAdelicUnitaryGroup E n'}
    (hk' : k' ∈ finiteAdelicUnitaryGroup.supportedOn E n' (S ∪ HeightOneSpectrum.conjPlace ⁻¹' S))
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    {Ψ : (n' × n → 𝔸ᶠ[E]) → ℂ} (hΨ : IsSchwartzBruhatAbove S Ψ)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns s' s)))
    (f : W.spaceOfData (pairSigns s' s)) :
    W.pairWeilRep s s' a b h₄ h₇ (ofFinite E s k, ofFinite E s' k')
        (W.realIntegrated (pairSigns s' s) v
          (W.schrodingerOp (pairSigns s' s) hc ⟨Ψ, W.mem_range_schrodingerCombination hc hΨ⟩ f)) =
      ((pairCharacter s s' a b (ofFinite E s k, ofFinite E s' k') : ℂ) *
          conj (W.adelicChar.finitePart (GeneralLinearGroup.det
            ((isIdempotentElem_indicatorOne S).cutGL
              (adelicUnitaryGroup.finitePart E (pairSigns s' s)
                (onHom E s s' (ofFinite E s k, ofFinite E s' k')) : GL (n' × n) 𝔸ᶠ[E]))) : ℂ)) •
        W.realIntegrated (pairSigns s' s) v
          (W.schrodingerOp (pairSigns s' s) hc
            ⟨fun x ↦ Ψ ((adelicUnitaryGroup.finitePart E (pairSigns s' s)
                (onHom E s s' (ofFinite E s k, ofFinite E s' k')))⁻¹ • x),
              W.mem_range_schrodingerCombination hc (hΨ.comp_subgroup_smul _)⟩ f) := by
  have hω : W.dataWeilRep (pairSigns s' s) h₄ h₇ (onHom E s s' (ofFinite E s k, ofFinite E s' k')) =
      W.dataWeilRep (pairSigns s' s) h₄ h₇ (ofFinite E (pairSigns s' s)
        (adelicUnitaryGroup.finitePart E (pairSigns s' s)
          (onHom E s s' (ofFinite E s k, ofFinite E s' k')))) := by
    rw [ofFinite_finitePart_onHom_ofFinite]
  rw [pairWeilRep_ofFinite_realIntegrated, pairWeilRep_apply, hω,
    W.dataWeilRep_ofFinite_schrodingerOp h₄ h₇ hc hΨ
      (finitePart_onHom_mem_supportedOn (by rwa [finitePart_ofFinite])
        (by rwa [finitePart_ofFinite]))]
  simp only [map_smul, smul_smul]

end WeilData

end TauCeti
