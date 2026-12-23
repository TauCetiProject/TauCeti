/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Pair.Laws
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.NamedData.WeilAction
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted.LocalDatum.WeilAction

/-!
# Finite points of the pair acting on named data

Let `W` be Weil data, `a`, `b` automorphic characters of `U(1)` and `ω_{a,b}` the twisted Weil
representation of `U(n)(𝔸) × U(n')(𝔸)` on the data of `Hom(S, T)`. For a set `S` of finite places
with `S ∩ conj S = ∅`, a Schwartz–Bruhat function `Ψ` above `S` and a Fock vector `v`, consider the
named datum `v ⊗ (Ψ·vac)`.

* For integral finite points `k`, `k′`, `ω_{a,b}((1, k), (1, k′))` sends `v ⊗ (Ψ·vac)` to
  `a(det k′) b(det k)⁻¹ · v ⊗ ((Ψ ∘ u⁻¹)·vac)`, where `u` is the action `x ↦ k′ x k⁻¹` of `(k, k′)`
  on `Hom(S, T)`.
* For a finite point `k` supported on `S ∪ conj S`, `ω_{a,b}((1, k), 1)` sends `v ⊗ (Ψ·vac)` to a
  nonzero multiple of `v ⊗ ((Ψ ∘ u⁻¹)·vac)`.

## Main results

* `TauCeti.WeilData.pairWeilRep_ofFinite_realIntegrated_schrodingerOp`: integral finite points.
* `TauCeti.WeilData.exists_pairWeilRep_ofFinite_left_realIntegrated_schrodingerOp`: finite points
  supported on `S ∪ conj S`.
* `TauCeti.WeilData.finitePart_onHom_ofFinite_mem_supportedOn`: `x ↦ k′ x k⁻¹` is supported where
  `k` and `k′` are.

## Attribution

The statements are the local steps of `New.BottomOfTower` in
`src/New/OneLift/FalseLifts/BottomOfTower.lean` of leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC), where the
translation of the block datum by integral points is computed on the factorial boxes; here they are
stated for any Schwartz–Bruhat function above `S`, through the Weil action on named data on main.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Matrix
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField.AdeleRing

/-- Schwartz–Bruhat functions above `S` stay so under the action of a subgroup of
`GL_ι(𝔸_f)`, stated for the subgroup's own scalar action (unifying this action with that of
`GL_ι(𝔸_f)` inside `IsSchwartzBruhatAbove.comp_smul` is slow at the call sites). -/
theorem IsDedekindDomain.FiniteAdeleRing.IsSchwartzBruhatAbove.comp_subgroup_smul
    {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
    [IsFractionRing R K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Set (HeightOneSpectrum R)} {f : (ι → FiniteAdeleRing R K) → ℂ}
    (hf : IsSchwartzBruhatAbove S f) {H : Subgroup (GL ι (FiniteAdeleRing R K))} (g : H) :
    IsSchwartzBruhatAbove S fun x ↦ f (g • x) :=
  hf.comp_smul g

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
`(k, k′)` on `Hom(S, T)`. -/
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
    obtain ⟨g, hg⟩ := mem_integralAdelicUnitaryGroup_iff_mem_range_integralGL.1 (inv_mem hu)
    have hact (h : GL (n' × n) (integralAdeles (𝓞 E) E)) (y : n' × n → 𝔸ᶠ[E]) :
        integralGL E (n' × n) h • y =
          (h : Matrix _ _ _).map (integralAdeles (𝓞 E) E).val.toRingHom *ᵥ y := by
      rw [Units.smul_def, coe_integralGL, Matrix.smul_eq_mulVec]
    rw [← inv_inv u, Subgroup.smul_def, InvMemClass.coe_inv, ← hg, ← map_inv, hact]
    exact Matrix.GeneralLinearGroup.indicator_integralBox_map_mulVec g⁻¹ _ y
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

omit [DecidableEq (InfinitePlace E)] in
/-- `x ↦ k′ x k⁻¹` is supported where `k` and `k′` are. -/
theorem finitePart_onHom_ofFinite_mem_supportedOn {T : Set (HeightOneSpectrum (𝓞 E))}
    {k : finiteAdelicUnitaryGroup E n} (hk : k ∈ finiteAdelicUnitaryGroup.supportedOn E n T)
    {k' : finiteAdelicUnitaryGroup E n'} (hk' : k' ∈ finiteAdelicUnitaryGroup.supportedOn E n' T) :
    adelicUnitaryGroup.finitePart E (pairSigns s' s)
        (onHom E s s' (ofFinite E s k, ofFinite E s' k')) ∈
      finiteAdelicUnitaryGroup.supportedOn E (n' × n) T := by
  rw [finiteAdelicUnitaryGroup.mem_supportedOn_iff] at hk hk' ⊢
  intro w hw
  have h1 : finiteAdelicUnitaryGroup.proj E n w k⁻¹ = 1 := by rw [map_inv, hk w hw, inv_one]
  have h2 := hk' w hw
  refine Units.ext (Matrix.ext fun i j ↦ ?_)
  have e1 := congrArg (fun g : GL n _ ↦ Units.val g j.2 i.2) h1
  have e2 := congrArg (fun g : GL n' _ ↦ Units.val g i.1 j.1) h2
  simp only [finiteAdelicUnitaryGroup.proj_apply] at e1 e2 ⊢
  rw [coe_finitePart_onHom_ofFinite, kronecker_apply, transpose_apply,
    show ∀ x y : 𝔸ᶠ[E], (x * y) w = x w * y w from fun x y ↦ by
      simpa only [FiniteAdeleRing.proj_apply] using map_mul (FiniteAdeleRing.proj E w) x y,
    e1, e2]
  by_cases h₁ : i.1 = j.1 <;> by_cases h₂ : i.2 = j.2 <;>
    simp [Matrix.one_apply, Prod.ext_iff, h₁, h₂, eq_comm]

/-- **Finite points supported on `S ∪ conj S` act on named data through the function**: for
`k` supported on `S ∪ conj S` and `Ψ` Schwartz–Bruhat above `S`,
`ω_{a,b}((1, k), 1)(v ⊗ (Ψ·vac))` is a nonzero multiple of `v ⊗ ((Ψ ∘ u⁻¹)·vac)`, where `u` is the
finite part of the action of `(k, 1)` on `Hom(S, T)`. -/
theorem exists_pairWeilRep_ofFinite_left_realIntegrated_schrodingerOp
    {k : finiteAdelicUnitaryGroup E n}
    (hk : k ∈ finiteAdelicUnitaryGroup.supportedOn E n (S ∪ HeightOneSpectrum.conjPlace ⁻¹' S))
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    {Ψ : (n' × n → 𝔸ᶠ[E]) → ℂ} (hΨ : IsSchwartzBruhatAbove S Ψ)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns s' s))) :
    ∃ c : ℂ, c ≠ 0 ∧ W.pairWeilRep s s' a b h₄ h₇ (ofFinite E s k, 1)
        (W.realIntegrated (pairSigns s' s) v
          (W.schrodingerOp (pairSigns s' s) hc ⟨Ψ, W.mem_range_schrodingerCombination hc hΨ⟩
            (W.dataVacuum (pairSigns s' s)))) =
      c • W.realIntegrated (pairSigns s' s) v
          (W.schrodingerOp (pairSigns s' s) hc
            ⟨fun x ↦ Ψ ((adelicUnitaryGroup.finitePart E (pairSigns s' s)
                (onHom E s s' (ofFinite E s k, ofFinite E s' 1)))⁻¹ • x),
              W.mem_range_schrodingerCombination hc (hΨ.comp_subgroup_smul _)⟩
            (W.dataVacuum (pairSigns s' s))) := by
  have hu := finitePart_onHom_ofFinite_mem_supportedOn (s := s) (s' := s') hk (one_mem _)
  have hω : W.dataWeilRep (pairSigns s' s) h₄ h₇ (onHom E s s' (ofFinite E s k, ofFinite E s' 1)) =
      W.dataWeilRep (pairSigns s' s) h₄ h₇ (ofFinite E (pairSigns s' s)
        (adelicUnitaryGroup.finitePart E (pairSigns s' s)
          (onHom E s s' (ofFinite E s k, ofFinite E s' 1)))) := by
    rw [ofFinite_finitePart_onHom_ofFinite]
  rw [← map_one (ofFinite E s'), pairWeilRep_ofFinite_realIntegrated, pairWeilRep_apply, hω,
    W.dataWeilRep_ofFinite_schrodingerOp h₄ h₇ hc hΨ hu]
  simp only [map_smul, smul_smul]
  refine ⟨_, ?_, rfl⟩
  exact mul_ne_zero (Units.ne_zero _) (by simp)

end WeilData

end TauCeti
