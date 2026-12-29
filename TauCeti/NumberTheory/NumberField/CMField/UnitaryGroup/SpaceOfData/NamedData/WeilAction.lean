/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.NamedData
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Vacuum.WeilRep
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.SchwartzBruhat.GeneralLinearGroup
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IntegralOn.Box
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Place.PiIntegralAdeles

/-!
# The adelic Weil representation on named data

Let `E` be a CM field with Weil data, containing a primitive fourth and a primitive seventh root
of unity, let `s` be signs on a finite set `n`, and let `ω_V` be the adelic Weil representation of
`G(s)` on the space of data `𝒮(V)` (`TauCeti.WeilData.dataWeilRep`). Let `S` be a set of finite
places disjoint from its conjugate, `B_S` the box of the vectors integral at every place of `S`,
and `Ψ·f` the vector of `𝒮(V)` named by a Schwartz–Bruhat function `Ψ` above `S`
(`TauCeti.WeilData.schrodingerOp`).

For `g ∈ G(s)` with finite component `g_f`, the vector `u = ω_V(g)((1_{B_S} ∘ g_f)·f)` is fixed by
the vacuum projection `P^S`, and

`ω_V(g)(Ψ·f) = (Ψ ∘ g_f⁻¹)·u`.

If `g ∈ G_f` is `1` outside `S ∪ conj S`, then `u` is a multiple of `P^S f` and

`ω_V(g)(Ψ·f) = conj χ_𝔸(det_S g) · (Ψ ∘ g⁻¹)·f`,

where `χ_𝔸` is the adelic character of the Weil data and `det_S g` is the determinant of the
matrix equal to `g` at the places of `S` and to `1` elsewhere. In the Schrödinger model of the
places of `S ∪ conj S`, this is the action of `g` by `Ψ ↦ Ψ ∘ g⁻¹` twisted by a character of the
determinant.

## Main results

* `TauCeti.WeilData.dataWeilRep_schrodingerOp_schrodingerAct_comp`: `ω_V(g)` moves the translate
  `ρ(y)` of a name to `ϱ(finVec(e_{S ∪ conj S} y))`, and
  `TauCeti.WeilData.dataWeilRep_schrodingerOp_schrodingerCombination_comp`: its action on
  combinations of translates of the box.
* `TauCeti.WeilData.projOn_dataWeilRep_schrodingerOp_comp`: `P^S u = u`.
* `TauCeti.WeilData.dataWeilRep_schrodingerOp`: `ω_V(g)(Ψ·f) = (Ψ ∘ g_f⁻¹)·u`.
* `TauCeti.WeilData.dataWeilRep_ofFinite_schrodingerOp`: the law for `g ∈ G_f` equal to `1`
  outside `S ∪ conj S`.
* `TauCeti.WeilData.dataWeilRep_schrodingerOp_of_mem_integralOn`: for `g_f` integral at the places
  of `S`, `ω_V(g)(Ψ·f) = (Ψ ∘ g_f⁻¹)·ω_V(g) f`.
* `TauCeti.WeilData.dataWeilRep_ofFinite_schrodingerOp_dataVacuum`: for an integral finite point
  `g`, `ω_V(g)(Ψ·vac) = (Ψ ∘ g⁻¹)·vac`.

## Attribution

Ported from `New.Space.omega_schrodingerOp` and
`New.Space.omega_schrodingerOp_of_mem_supportedOn` (with the private map
`New.Space.omegaSchrodingerMap` and its lemma) in `src/Lib/Weil/MixedModel/NamedData.lean` of the
community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, revision `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean).
`TauCeti.WeilData.dataWeilRep_schrodingerOp_of_mem_integralOn` is adapted from
`New.Space.omega_schrodingerOp_of_mem` in `grh/src/Lib/Weil/DualPair/FiniteAction.lean` of grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead102f`, Apache 2.0, Copyright 2026 Anthropic,
PBC).

## References

* A. Weil, *Sur certains groupes d'opérateurs unitaires*, Acta Math. 111 (1964), 143–211.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open NumberField MeasureTheory Matrix Matrix.GeneralLinearGroup Function TauCeti.GlobalNumberFields
open scoped NumberField NumberField.AdeleRing ComplexConjugate

namespace TauCeti.WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ} {S : Set (HeightOneSpectrum (𝓞 E))}

local notation3 "Ôⁿ" => piIntegralAdeles (𝓞 E) E n

/-! ### The Weil action on named data -/

variable {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)

include h₄ h₇

/-- **Transport of translates.** Let `S` be disjoint from its conjugate, `Ψ` Schwartz–Bruhat above
`S`, and `g ∈ G(s)` with finite component `g_f`. Then
`ω_V(g)((ρ(y)Ψ ∘ g_f)·f) = ϱ(finVec(e_{S ∪ conj S} y)) ω_V(g)((Ψ ∘ g_f)·f)`. -/
theorem dataWeilRep_schrodingerOp_schrodingerAct_comp
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    {Ψ : (n → 𝔸ᶠ[E]) → ℂ} (hΨ : IsSchwartzBruhatAbove S Ψ) (g : adelicUnitaryGroup E s)
    (y : n → 𝔸ᶠ[E]) (f : W.spaceOfData s) :
    W.dataWeilRep s h₄ h₇ g (W.schrodingerOp s hc
        ⟨fun x ↦ W.schrodingerAct (indicatorOne S) y Ψ (adelicUnitaryGroup.finitePart E s g • x),
          W.mem_range_schrodingerCombination hc
            ((W.isSchwartzBruhatAbove_schrodingerAct hΨ y).comp_smul _)⟩ f) =
      W.dataHeisenbergRep s (W.finVec (projectPlaces (S ∪ conjPlace ⁻¹' S) y))
        (W.dataWeilRep s h₄ h₇ g (W.schrodingerOp s hc
          ⟨fun x ↦ Ψ (adelicUnitaryGroup.finitePart E s g • x),
            W.mem_range_schrodingerCombination hc (hΨ.comp_smul _)⟩ f)) := by
  classical
  set k := adelicUnitaryGroup.finitePart E s g
  obtain ⟨z, rfl⟩ : ∃ z, k • z = y := ⟨k⁻¹ • y, smul_inv_smul k y⟩
  -- `k` keeps the hermitian pairing, so `ρ(k z)Ψ ∘ k = ρ(z)(Ψ ∘ k)`.
  have hfun : (fun x ↦ W.schrodingerAct (indicatorOne S) (k • z) Ψ (k • x)) =
      W.schrodingerAct (indicatorOne S) z fun x ↦ Ψ (k • x) := by
    funext x
    have hk := star_mulVec_dotProduct_mulVec_of_mem_unitaryGroup
      (mem_unitarySubgroup_GL_iff_mem_unitaryGroup.mp k.property) z (2 • x + z)
    simp only [Subgroup.smul_def, Units.smul_def, Matrix.smul_eq_mulVec] at hk ⊢
    rw [schrodingerAct_apply, schrodingerAct_apply, ← hk, mulVec_add, mulVec_smul, mulVec_add]
  -- `k` commutes with the projection onto the places of `S ∪ conj S`.
  have hvec : g • W.finVec (projectPlaces (S ∪ conjPlace ⁻¹' S) z) =
      W.finVec (projectPlaces (S ∪ conjPlace ⁻¹' S) (k • z)) := by
    rw [finVec_eq_coordEquiv, finVec_eq_coordEquiv, smul_coordEquiv, smul_zero,
      projectPlaces_eq_smul, projectPlaces_eq_smul, smul_comm]
  simp only [hfun]
  rw [← hvec, ← dataWeilRep_dataHeisenbergRep]
  exact congrArg (W.dataWeilRep s h₄ h₇ g)
    (W.dataHeisenbergRep_schrodingerOp hc (hΨ.comp_smul (k : GL n 𝔸ᶠ[E])) z f).symm

/-- **The box transported by `g` is fixed by `P^S`.** Let `S` be disjoint from its conjugate and
`g ∈ G(s)` with finite component `g_f`. Then `u = ω_V(g)((1_{B_S} ∘ g_f)·f)` satisfies
`P^S u = u`. -/
@[simp]
theorem projOn_dataWeilRep_schrodingerOp_comp
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    (g : adelicUnitaryGroup E s) (f : W.spaceOfData s) :
    W.projOn s S (W.dataWeilRep s h₄ h₇ g (W.schrodingerOp s hc
        ⟨fun x ↦ (integralBox (K := E) (ι := n) S : Set (n → 𝔸ᶠ[E])).indicator (fun _ ↦ 1)
          (adelicUnitaryGroup.finitePart E s g • x),
          W.mem_range_schrodingerCombination hc
            ((isSchwartzBruhatAbove_integralBox S).comp_smul _)⟩ f)) =
      W.dataWeilRep s h₄ h₇ g (W.schrodingerOp s hc
        ⟨fun x ↦ (integralBox (K := E) (ι := n) S : Set (n → 𝔸ᶠ[E])).indicator (fun _ ↦ 1)
          (adelicUnitaryGroup.finitePart E s g • x),
          W.mem_range_schrodingerCombination hc
            ((isSchwartzBruhatAbove_integralBox S).comp_smul _)⟩ f) := by
  set e := indicatorOne (K := E) S
  set k := adelicUnitaryGroup.finitePart E s g
  set B := (integralBox (K := E) (ι := n) S : Set (n → 𝔸ᶠ[E])).indicator fun _ ↦ (1 : ℂ)
  have hB : IsSchwartzBruhatAbove S B := by
    simpa only [OpenAddSubgroup.coe_toAddSubgroup] using isSchwartzBruhatAbove_integralBox S
  refine W.map_projOn_eq_const (ContinuousLinearMap.id ℂ _) fun y hy ↦ ?_
  -- The integral translates, corrected by the semicharacter, fix the box.
  have hT : projectPlaces (S ∪ conjPlace ⁻¹' S) y = (e + star e) • y :=
    projectPlaces_union_preimage_conjPlace_of_mul_star_eq_zero hc y
  set a : ℂ := ↑(W.semichar ((e + star e) • y))
  have hy' : (e + star e) • y ∈ Ôⁿ := by
    rw [← hT]
    exact projectPlaces_mem_piIntegralAdeles _ hy
  have hfix : a • W.schrodingerAct e y B = B := by
    simpa only [OpenAddSubgroup.coe_toAddSubgroup] using
      W.semichar_smul_schrodingerAct_indicator_integralBox hc fun i ↦ mem_piIntegralAdeles.1 hy' i
  have hrange : (⟨fun x ↦ B (k • x), W.mem_range_schrodingerCombination hc (hB.comp_smul _)⟩ :
      LinearMap.range (W.schrodingerCombination (n := n) S)) =
        a • ⟨fun x ↦ W.schrodingerAct e y B (k • x),
          W.mem_range_schrodingerCombination hc
            ((W.isSchwartzBruhatAbove_schrodingerAct hB y).comp_smul _)⟩ :=
    Subtype.ext (funext fun x ↦ (congrFun hfix (k • x)).symm)
  rw [ContinuousLinearMap.id_apply, finHeisenbergOp_apply,
    ← W.dataWeilRep_schrodingerOp_schrodingerAct_comp h₄ h₇ hc hB, hT, hrange, map_smul,
    smul_apply, map_smul]

/-- **The Weil action on combinations of translates.** Let `S` be disjoint from its conjugate and
`g ∈ G(s)` with finite component `g_f`, and put `u = ω_V(g)((1_{B_S} ∘ g_f)·f)`. For coefficients
`c` with `Ψ = Σ_y c_y ρ(y) 1_{B_S}`,
`ω_V(g)((Ψ ∘ g_f)·f) = Σ_y c_y ϱ(finVec(e_{S ∪ conj S} y)) P^S u`. -/
theorem dataWeilRep_schrodingerOp_schrodingerCombination_comp
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    (g : adelicUnitaryGroup E s) (c : (n → 𝔸ᶠ[E]) →₀ ℂ) (f : W.spaceOfData s) :
    W.dataWeilRep s h₄ h₇ g (W.schrodingerOp s hc
        ⟨fun x ↦ W.schrodingerCombination S c (adelicUnitaryGroup.finitePart E s g • x),
          W.mem_range_schrodingerCombination hc
            ((W.isSchwartzBruhatAbove_schrodingerCombination S c).comp_smul _)⟩ f) =
      W.heisenbergCombination s S c (W.dataWeilRep s h₄ h₇ g (W.schrodingerOp s hc
        ⟨fun x ↦ (integralBox (K := E) (ι := n) S : Set (n → 𝔸ᶠ[E])).indicator (fun _ ↦ 1)
          (adelicUnitaryGroup.finitePart E s g • x),
          W.mem_range_schrodingerCombination hc
            ((isSchwartzBruhatAbove_integralBox S).comp_smul _)⟩ f)) := by
  set k := adelicUnitaryGroup.finitePart E s g
  set B := (integralBox (K := E) (ι := n) S : Set (n → 𝔸ᶠ[E])).indicator fun _ ↦ (1 : ℂ)
  have hB : IsSchwartzBruhatAbove S B := by
    simpa only [OpenAddSubgroup.coe_toAddSubgroup] using isSchwartzBruhatAbove_integralBox S
  set u := W.dataWeilRep s h₄ h₇ g (W.schrodingerOp s hc
    ⟨fun x ↦ B (k • x), W.mem_range_schrodingerCombination hc (hB.comp_smul _)⟩ f)
  have hu : W.projOn s S u = u := W.projOn_dataWeilRep_schrodingerOp_comp h₄ h₇ hc g f
  -- `c ↦ (Σ_y c_y ρ(y) 1_{B_S}) ∘ g_f`, a linear map into the range of the coefficient map
  set T : ((n → 𝔸ᶠ[E]) →₀ ℂ) →ₗ[ℂ] LinearMap.range (W.schrodingerCombination (n := n) S) :=
    ((LinearMap.funLeft ℂ ℂ (k • · : (n → 𝔸ᶠ[E]) → n → 𝔸ᶠ[E])).restrict
      (p := LinearMap.range (W.schrodingerCombination (n := n) S))
      (q := LinearMap.range (W.schrodingerCombination (n := n) S)) fun Ψ hΨ ↦
        (W.mem_range_schrodingerCombination_iff hc).2
          (((W.mem_range_schrodingerCombination_iff hc).1 hΨ).comp_smul (k : GL n 𝔸ᶠ[E]))) ∘ₗ
      (W.schrodingerCombination S).rangeRestrict
  have hT (c : (n → 𝔸ᶠ[E]) →₀ ℂ) : (⟨fun x ↦ W.schrodingerCombination S c (k • x),
      W.mem_range_schrodingerCombination hc
        ((W.isSchwartzBruhatAbove_schrodingerCombination S c).comp_smul _)⟩ :
      LinearMap.range (W.schrodingerCombination (n := n) S)) = T c := by
    refine Subtype.ext (funext fun x ↦ ?_)
    simp only [T, LinearMap.comp_apply, LinearMap.coe_restrict_apply, LinearMap.codRestrict_apply,
      LinearMap.funLeft_apply]
  rw [hT]
  -- Both sides are linear in `c`, and agree on a single translate by
  -- `dataWeilRep_schrodingerOp_schrodingerAct_comp`.
  induction c using Finsupp.induction_linear with
  | zero => simp only [map_zero, _root_.zero_apply]
  | add c d hc' hd =>
    rw [map_add, map_add, _root_.add_apply, map_add, hc', hd, map_add, _root_.add_apply]
  | single y a =>
    have hsingle : T (Finsupp.single y a) =
        a • ⟨fun x ↦ W.schrodingerAct (indicatorOne S) y B (k • x),
          W.mem_range_schrodingerCombination hc
            ((W.isSchwartzBruhatAbove_schrodingerAct hB y).comp_smul _)⟩ := by
      rw [← Finsupp.smul_single_one, map_smul, ← hT]
      exact congrArg (a • ·) (Subtype.ext (funext fun x ↦ by
        simp [schrodingerCombination_single, B]))
    rw [hsingle, map_smul, smul_apply, map_smul,
      W.dataWeilRep_schrodingerOp_schrodingerAct_comp h₄ h₇ hc hB,
      heisenbergCombination_single_apply, hu]

/-- **The Weil action on named data.** Let `S` be disjoint from its conjugate, `Ψ` Schwartz–Bruhat
above `S`, and `g ∈ G(s)` with finite component `g_f`. With `u = ω_V(g)((1_{B_S} ∘ g_f)·f)`, which
is fixed by `P^S`, `ω_V(g)(Ψ·f) = (Ψ ∘ g_f⁻¹)·u`. -/
theorem dataWeilRep_schrodingerOp
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    {Ψ : (n → 𝔸ᶠ[E]) → ℂ} (hΨ : IsSchwartzBruhatAbove S Ψ) (g : adelicUnitaryGroup E s)
    (f : W.spaceOfData s) :
    W.dataWeilRep s h₄ h₇ g (W.schrodingerOp s hc ⟨Ψ, W.mem_range_schrodingerCombination hc hΨ⟩ f) =
      W.schrodingerOp s hc
        ⟨fun x ↦ Ψ ((adelicUnitaryGroup.finitePart E s g)⁻¹ • x),
          W.mem_range_schrodingerCombination hc (hΨ.comp_smul _)⟩
        (W.dataWeilRep s h₄ h₇ g (W.schrodingerOp s hc
          ⟨fun x ↦ (integralBox (K := E) (ι := n) S : Set (n → 𝔸ᶠ[E])).indicator (fun _ ↦ 1)
            (adelicUnitaryGroup.finitePart E s g • x),
            W.mem_range_schrodingerCombination hc
              ((isSchwartzBruhatAbove_integralBox S).comp_smul _)⟩ f)) := by
  set k := adelicUnitaryGroup.finitePart E s g
  obtain ⟨c, hc'⟩ := W.mem_range_schrodingerCombination hc (hΨ.comp_smul (k⁻¹ : GL n 𝔸ᶠ[E]))
  -- restate `hc'`, given with the action of `(k : GL n 𝔸_f)⁻¹`, with that of `k⁻¹ ∈ G_f`
  replace hc' : W.schrodingerCombination S c = fun x ↦ Ψ (k⁻¹ • x) := by
    simpa only [Subgroup.smul_def, Subgroup.coe_inv] using hc'
  have hΨc : (⟨Ψ, W.mem_range_schrodingerCombination hc hΨ⟩ :
      LinearMap.range (W.schrodingerCombination (n := n) S)) =
        ⟨fun x ↦ W.schrodingerCombination S c (k • x), W.mem_range_schrodingerCombination hc
          ((W.isSchwartzBruhatAbove_schrodingerCombination S c).comp_smul _)⟩ :=
    Subtype.ext (funext fun x ↦ by simp only [hc', inv_smul_smul])
  have hΨc' : (⟨fun x ↦ Ψ (k⁻¹ • x), W.mem_range_schrodingerCombination hc (hΨ.comp_smul _)⟩ :
      LinearMap.range (W.schrodingerCombination (n := n) S)) =
        ⟨W.schrodingerCombination S c, LinearMap.mem_range_self _ c⟩ :=
    Subtype.ext hc'.symm
  rw [hΨc, W.dataWeilRep_schrodingerOp_schrodingerCombination_comp h₄ h₇ hc, hΨc',
    schrodingerOp_schrodingerCombination]

/-- **The Weil action of finite points supported on `S ∪ conj S`.** Let `S` be disjoint from its
conjugate, `Ψ` Schwartz–Bruhat above `S`, and `g ∈ G_f` equal to `1` outside `S ∪ conj S`. Then
`ω_V(g)(Ψ·f) = conj χ_𝔸(det g_S) · (Ψ ∘ g⁻¹)·f`, where `χ_𝔸` is the adelic character of the Weil
data and `g_S` is `g` at the places of `S` and `1` elsewhere. -/
theorem dataWeilRep_ofFinite_schrodingerOp
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    {Ψ : (n → 𝔸ᶠ[E]) → ℂ} (hΨ : IsSchwartzBruhatAbove S Ψ) {g : finiteAdelicUnitaryGroup E n}
    (hg : g ∈ finiteAdelicUnitaryGroup.supportedOn E n (S ∪ conjPlace ⁻¹' S))
    (f : W.spaceOfData s) :
    W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g)
        (W.schrodingerOp s hc ⟨Ψ, W.mem_range_schrodingerCombination hc hΨ⟩ f) =
      conj (W.adelicChar.finitePart
          (det ((isIdempotentElem_indicatorOne S).cutGL (g : GL n 𝔸ᶠ[E]))) : ℂ) •
        W.schrodingerOp s hc
          ⟨fun x ↦ Ψ (g⁻¹ • x), W.mem_range_schrodingerCombination hc (hΨ.comp_smul _)⟩ f := by
  -- `v = (1_{B_S} ∘ g)·f`, and `ω_V(g) v` is fixed by `P^S`.
  obtain ⟨v, hv⟩ : ∃ v, v = W.schrodingerOp s hc
      ⟨fun x ↦ (integralBox (K := E) (ι := n) S : Set (n → 𝔸ᶠ[E])).indicator (fun _ ↦ 1)
        (adelicUnitaryGroup.finitePart E s (adelicUnitaryGroup.ofFinite E s g) • x),
        W.mem_range_schrodingerCombination hc
          ((isSchwartzBruhatAbove_integralBox S).comp_smul _)⟩ f := ⟨_, rfl⟩
  have hfix : W.projOn s S (W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g) v) =
      W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g) v := by
    rw [hv]
    exact W.projOn_dataWeilRep_schrodingerOp_comp h₄ h₇ hc _ f
  -- `P^S v = c · P^S f` with `c = ⟨1_{B_S}, 1_{B_S} ∘ g⟩_S`.
  set c := localInner S (finiteVectorMeasure (𝓞 E) E n)
    ((integralBox (K := E) (ι := n) S : Set (n → 𝔸ᶠ[E])).indicator fun _ ↦ 1)
    (fun x ↦ (integralBox (K := E) (ι := n) S : Set (n → 𝔸ᶠ[E])).indicator (fun _ ↦ 1)
      ((g : GL n 𝔸ᶠ[E]) • x)) with hc_def
  have hB : IsSchwartzBruhatAbove S
      ((integralBox (K := E) (ι := n) S : Set (n → 𝔸ᶠ[E])).indicator fun _ ↦ (1 : ℂ)) := by
    simpa only [OpenAddSubgroup.coe_toAddSubgroup] using isSchwartzBruhatAbove_integralBox S
  have hproj : W.projOn s S v = c • W.projOn s S f := by
    rw [hv]
    simp only [adelicUnitaryGroup.finitePart_ofFinite, Subgroup.smul_def]
    exact W.projOn_schrodingerOp hc (hB.comp_smul (g : GL n 𝔸ᶠ[E])) f
  -- `ω_V(g) v = Δ_f(g) · P^S v`, from the compression of `ω_V(g⁻¹)` to the image of `P^S`.
  have hω : W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g) v =
      W.finMultiplier (g : GL n 𝔸ᶠ[E]) • W.projOn s S v := by
    have h := W.projOn_dataWeilRep_ofFinite h₄ h₇ (inv_mem hg) hfix
    have hinv : W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g⁻¹)
        (W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g) v) = v := by
      simpa only [map_inv, inv_inv] using
        W.dataWeilRep_dataWeilRep_inv h₄ h₇ (adelicUnitaryGroup.ofFinite E s g)⁻¹ v
    rw [hinv, Subgroup.coe_inv, finMultiplier_coe_inv, Complex.conj_conj] at h
    rw [h, smul_inv_smul₀ (W.finMultiplier_ne_zero _)]
  -- `Δ_f(g) c = conj χ_𝔸(det g_S)`.
  have hmult : W.finMultiplier (g : GL n 𝔸ᶠ[E]) * c =
      conj (W.adelicChar.finitePart
        (det ((isIdempotentElem_indicatorOne S).cutGL (g : GL n 𝔸ᶠ[E]))) : ℂ) := by
    have hne : (‖W.finMultiplier ((isIdempotentElem_indicatorOne S).cutGL
        (g : GL n 𝔸ᶠ[E]))‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (W.finMultiplier_ne_zero _))
    rw [hc_def, W.localInner_indicator_integralBox_comp_smul,
      W.finMultiplier_eq_of_mem_supportedOn (Set.disjoint_left.2 fun v hv hcv ↦
        indicatorOne_mul_star_eq_zero_iff.1 hc v hv hcv) hg]
    push_cast
    field_simp
  rw [W.dataWeilRep_schrodingerOp h₄ h₇ hc hΨ, ← hv, hω, hproj, smul_smul, hmult, map_smul,
    schrodingerOp_projOn]
  simp only [adelicUnitaryGroup.finitePart_ofFinite]

/-- **Integral elements on named data.** Let `S` be disjoint from its conjugate, `Ψ`
Schwartz–Bruhat above `S`, and `g ∈ G(s)` with `g_w ∈ GL_n(𝒪_w)` at every place `w ∈ S`. Then
`ω_V(g)(Ψ·f) = (Ψ ∘ g_f⁻¹)·ω_V(g) f`. -/
theorem dataWeilRep_schrodingerOp_of_mem_integralOn
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    {Ψ : (n → 𝔸ᶠ[E]) → ℂ} (hΨ : IsSchwartzBruhatAbove S Ψ) {g : adelicUnitaryGroup E s}
    (hg : adelicUnitaryGroup.finitePart E s g ∈ finiteAdelicUnitaryGroup.integralOn E n S)
    (f : W.spaceOfData s) :
    W.dataWeilRep s h₄ h₇ g (W.schrodingerOp s hc ⟨Ψ, W.mem_range_schrodingerCombination hc hΨ⟩ f) =
      W.schrodingerOp s hc
        ⟨fun x ↦ Ψ ((adelicUnitaryGroup.finitePart E s g)⁻¹ • x),
          W.mem_range_schrodingerCombination hc (hΨ.comp_smul _)⟩
        (W.dataWeilRep s h₄ h₇ g f) := by
  classical
  have hB : IsSchwartzBruhatAbove S
      ((integralBox (K := E) (ι := n) S : Set (n → 𝔸ᶠ[E])).indicator fun _ ↦ (1 : ℂ)) := by
    simpa only [OpenAddSubgroup.coe_toAddSubgroup] using isSchwartzBruhatAbove_integralBox S
  -- `g_f` preserves the box `B_S`, whose indicator names `P^S`, and `ω_V(g)` commutes with `P^S`.
  have hbox : ∀ h, W.schrodingerOp s hc ⟨fun x ↦ (integralBox (K := E) (ι := n) S :
      Set (n → 𝔸ᶠ[E])).indicator (fun _ ↦ 1) (adelicUnitaryGroup.finitePart E s g • x), h⟩ =
        W.projOn s S := fun h ↦ by
    rw [← W.schrodingerOp_indicator hc (W.mem_range_schrodingerCombination hc hB)]
    congr 2
    funext x
    simp only [Set.indicator_apply, SetLike.mem_coe,
      finiteAdelicUnitaryGroup.smul_mem_integralBox_iff_of_mem_integralOn hg]
  rw [W.dataWeilRep_schrodingerOp h₄ h₇ hc hΨ, hbox, W.dataWeilRep_projOn h₄ h₇ hg,
    schrodingerOp_projOn]

/-- **Integral finite points act on named vacuum data through the function.** Let `S` be disjoint
from its conjugate, `Ψ` Schwartz–Bruhat above `S`, and `g ∈ K₀(n)` an integral finite point. Then
`ω_V(g)(Ψ·vac) = (Ψ ∘ g⁻¹)·vac`. -/
theorem dataWeilRep_ofFinite_schrodingerOp_dataVacuum
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    {Ψ : (n → 𝔸ᶠ[E]) → ℂ} (hΨ : IsSchwartzBruhatAbove S Ψ) {g : finiteAdelicUnitaryGroup E n}
    (hg : g ∈ integralAdelicUnitaryGroup E n) :
    W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g)
        (W.schrodingerOp s hc ⟨Ψ, W.mem_range_schrodingerCombination hc hΨ⟩ (W.dataVacuum s)) =
      W.schrodingerOp s hc
        ⟨fun x ↦ Ψ (g⁻¹ • x), W.mem_range_schrodingerCombination hc (hΨ.comp_smul _)⟩
        (W.dataVacuum s) := by
  have hgS : adelicUnitaryGroup.finitePart E s (adelicUnitaryGroup.ofFinite E s g) ∈
      finiteAdelicUnitaryGroup.integralOn E n S := by
    rw [adelicUnitaryGroup.finitePart_ofFinite]
    exact finiteAdelicUnitaryGroup.integralAdelicUnitaryGroup_le_integralOn S hg
  rw [W.dataWeilRep_schrodingerOp_of_mem_integralOn h₄ h₇ hc hΨ hgS,
    W.dataWeilRep_ofFinite_dataVacuum_eq_self_of_mem_integralAdelicUnitaryGroup h₄ h₇ hg]
  simp only [adelicUnitaryGroup.finitePart_ofFinite]

end TauCeti.WeilData
