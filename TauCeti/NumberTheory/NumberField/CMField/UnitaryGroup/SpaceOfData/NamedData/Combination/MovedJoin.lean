/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.Hom.IntegralOn
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.NamedData.Combination
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ProductsAndTransport.Flip.Vacuum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Vacuum.Combination.WeilRep
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Pair.PadicUnit
public import TauCeti.NumberTheory.Padics.Complex.IntegralAway

/-!
# Moved and joined named data as bounded combinations of translates of the vacuum

Let `E` be a CM field with CM type `Φ` and Weil data `W`, containing primitive fourth and seventh
roots of unity. This file develops the bounded-combination calculus for finite-point translates of
data named by functions modulo an ideal and for the join of two consecutive edges `V → V′ → V′′`
into `Hom(V′, V⁻ ⊕ V′′)`:

* For a pair of spaces `(s, s′)` and automorphic characters `a`, `b` of `U(1)` with algebraic
  infinity types, moving a datum named by a function `Ψ` modulo an ideal `N` (with `g₀ q ∈ N` and
  `d q ∈ N Ô`) by finite points `(k, k′)` integral away from `q` yields a bounded combination in
  `integralAway q` of translates `ϱ_f(y) vac` with `conj d · y` integral away from `q`, denominator
  `N(g₀) ^ #(n′ × n)`, and size `B` when `q = 1`
  (`TauCeti.WeilData.isBoundedCombination_pairWeilRep_ofFinite_schrodingerOp_integralBoxResidueLift`).
* Consequently, the join of two moved named data along `TauCeti.WeilData.pairFlip` and
  `TauCeti.WeilData.boxProd` is a bounded combination in `integralAway q` of translates of the
  vacuum of `Hom(V′, V⁻ ⊕ V′′)` with row denominators `d` on `V⁻` and `conj d` on `V′′`
  (`TauCeti.WeilData.isBoundedCombination_boxProd_pairFlip_pairWeilRep_ofFinite_schrodingerOp`).

## Main results

* `TauCeti.WeilData.isBoundedCombination_pairWeilRep_ofFinite_schrodingerOp_integralBoxResidueLift`
* `TauCeti.WeilData.isBoundedCombination_boxProd_pairFlip_pairWeilRep_ofFinite_schrodingerOp`

## Provenance

Adapted from `New.Data.isAdmissibleCombination_translatedPointDatumY` and
`New.Data.isAdmissibleCombination_arrowProduct_translatedPointDatumY` in
`src/New/UpperBound/Seesaw/GoodDatum.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at commit
`72fead102f663d5c7a407964a13dc0cf9d977207` (Apache 2.0, Copyright 2026 Anthropic, PBC). There the
results are stated for the fixed chain spaces `Y_k`, the point datum `pointDatumY`, and the twist
modulus; here they are stated for arbitrary spaces, ideals, functions modulo an ideal, and
automorphic characters of algebraic infinity type.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open Matrix NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField NumberField.AdeleRing

namespace TauCeti.WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ}

private theorem isBoundedCombination_schrodingerOp_dataVacuum {κ : Type*} (τ : κ → ℂ ≃+* ℂ)
    {q : ℕ} {S : Set (HeightOneSpectrum (𝓞 E))}
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    {N : Ideal (𝓞 E)} (hN : N ≠ ⊥) {g₀ : 𝓞 E} {d : integralAdeles (𝓞 E) E}
    (hg₀ : g₀ * q ∈ N) (hd : d * q ∈ completedIdeal E N)
    {Ψ : (n → integralAdeles (𝓞 E) E ⧸ completedIdeal E N) → ℂ} {B : ℝ}
    (hΨ : ∀ y, Ψ y ∈ integralAway q) (hB : ∀ i, ∑ᶠ y, ‖τ i (Ψ y)‖ ≤ B) :
    IsBoundedCombination (integralAway q) (Complex.autSeminorm ∘ τ)
      (fun y : n → 𝔸ᶠ[E] ↦ W.finHeisenbergOp s y (W.dataVacuum s))
      {y | ∀ i, star (d : 𝔸ᶠ[E]) * y i ∈ sIntegralAdeles (𝓞 E) E {w | (q : 𝓞 E) ∈ w.asIdeal}}
      (Ideal.absNorm (Ideal.span {g₀}) ^ Fintype.card n) B
      (W.schrodingerOp s hc (W.integralBoxResidueLiftRange hc hN Ψ) (W.dataVacuum s)) := by
  rcases eq_or_ne q 0 with rfl | hq
  · have hsub :
        {y : n → 𝔸ᶠ[E] | projectPlaces S (star y) = star y ∧
          ∀ m ∈ completedIdeal E N, ∀ i, (m : 𝔸ᶠ[E]) * star (y i) ∈ integralAdeles (𝓞 E) E} ⊆
        {y | ∀ i, star (d : 𝔸ᶠ[E]) * y i ∈
          sIntegralAdeles (𝓞 E) E {w | (0 : 𝓞 E) ∈ w.asIdeal}} := by
      intro y _ i
      have huniv : ({w : HeightOneSpectrum (𝓞 E) | (0 : 𝓞 E) ∈ w.asIdeal} : Set _) = Set.univ :=
        Set.eq_univ_of_forall fun w ↦ w.asIdeal.zero_mem
      rw [huniv, sIntegralAdeles_univ]
      trivial
    have h0 := W.isBoundedCombination_schrodingerOp_integralBoxResidueLift (s := s)
      τ (fun _ hζ ↦ mem_integralAway_of_isOfFinOrder hζ) hc hN
      (D := (Ideal.absNorm (Ideal.span {g₀}) ^ Fintype.card n : ℂ))
      (by rw [integralAway_zero]; trivial) hΨ hB (W.dataVacuum s)
    rw [W.projOn_dataVacuum] at h0
    simpa using h0.mono hsub (integralAway 0).one_mem le_rfl
  · have hq_mem : (q : ℂ)⁻¹ ∈ integralAway q := by
      simpa using div_mem_integralAway (c := q) (d := 1) (n := q) (k := 1) (by simp)
    have h0 := W.isBoundedCombination_schrodingerOp_integralBoxResidueLift_of_mul_mem (s := s) τ
      (fun _ hζ ↦ mem_integralAway_of_isOfFinOrder hζ) hc hN hq hq_mem hg₀ hd hΨ hB (W.dataVacuum s)
    rwa [W.projOn_dataVacuum] at h0

/-- **A datum modulo an ideal moved by a finite pair integral away from `q`.** Let `S` be a set of
finite places disjoint from its conjugate, `N ≠ ⊥` an ideal dividing `g₀ q` and `d q` (`g₀ ∈ 𝒪_E`,
`d ∈ Ô`), and `Ψ` a function modulo `N Ô` with values in `integralAway q` and conjugate sum at most
`B`. Let `a`, `b` be automorphic characters of `U(1)` with algebraic infinity types, and let
`k`, `k′` be finite points integral away from `q`. Then `ω_{a,b}((1, k), (1, k′)) (Ψ · vac)` is a
bounded combination in `integralAway q` of the translates `ϱ_f(y) vac` with `conj d · y` integral
away from `q`, denominator `N(g₀) ^ #(n′ × n)`, and size `B` (under `τ` when `q = 1`). -/
theorem isBoundedCombination_pairWeilRep_ofFinite_schrodingerOp_integralBoxResidueLift
    {n' κ : Type*} [Fintype n'] [DecidableEq n'] {s' : n' → ℤˣ} {ζ₄ ζ₇ : E}
    (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7) (τ : κ → ℂ ≃+* ℂ)
    {q : ℕ} (hκ : κ → q = 1) {S : Set (HeightOneSpectrum (𝓞 E))}
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    {N : Ideal (𝓞 E)} (hN : N ≠ ⊥) {g₀ : 𝓞 E} {d : integralAdeles (𝓞 E) E}
    (hg₀ : g₀ * q ∈ N) (hd : d * q ∈ completedIdeal E N)
    {Ψ : (n' × n → integralAdeles (𝓞 E) E ⧸ completedIdeal E N) → ℂ} {B : ℝ}
    (hΨ : ∀ y, Ψ y ∈ integralAway q) (hB : ∀ i, ∑ᶠ y, ‖τ i (Ψ y)‖ ≤ B)
    {a b : normOneAutomorphicCharacters E} {ea eb : InfinitePlace E → ℤ}
    (ha : ∀ x : normOneIdeles (maximalRealSubfield E) E,
      IdeleGroup.toFiniteIdele (𝓞 E) E x.val = 1 →
      (a.val x : ℂ) = ∏ w, extensionEmbedding w (w.ideleInfiniteCoord x.val : w.Completion) ^ ea w)
    (hb : ∀ x : normOneIdeles (maximalRealSubfield E) E,
      IdeleGroup.toFiniteIdele (𝓞 E) E x.val = 1 →
      (b.val x : ℂ) = ∏ w, extensionEmbedding w (w.ideleInfiniteCoord x.val : w.Completion) ^ eb w)
    {k : finiteAdelicUnitaryGroup E n}
    (hk : k ∈ finiteAdelicUnitaryGroup.integralOn E n {w | (q : 𝓞 E) ∉ w.asIdeal})
    {k' : finiteAdelicUnitaryGroup E n'}
    (hk' : k' ∈ finiteAdelicUnitaryGroup.integralOn E n' {w | (q : 𝓞 E) ∉ w.asIdeal}) :
    IsBoundedCombination (integralAway q) (Complex.autSeminorm ∘ τ)
      (fun y : n' × n → 𝔸ᶠ[E] ↦
        W.finHeisenbergOp (pairSigns s' s) y (W.dataVacuum (pairSigns s' s)))
      {y | ∀ i, star (d : 𝔸ᶠ[E]) * y i ∈ sIntegralAdeles (𝓞 E) E {w | (q : 𝓞 E) ∈ w.asIdeal}}
      (Ideal.absNorm (Ideal.span {g₀}) ^ Fintype.card (n' × n)) B
      (W.pairWeilRep s s' a b h₄ h₇
        (adelicUnitaryGroup.ofFinite E s k, adelicUnitaryGroup.ofFinite E s' k')
        (W.schrodingerOp (pairSigns s' s) hc
          (W.integralBoxResidueLiftRange hc hN Ψ) (W.dataVacuum (pairSigns s' s)))) := by
  let g_hom : finiteAdelicUnitaryGroup E (n' × n) :=
    adelicUnitaryGroup.finitePart E (pairSigns s' s)
      (adelicUnitaryGroup.onHom E s s'
        (adelicUnitaryGroup.ofFinite E s k, adelicUnitaryGroup.ofFinite E s' k'))
  have hg_hom : g_hom ∈
      finiteAdelicUnitaryGroup.integralOn E (n' × n) {w | (q : 𝓞 E) ∉ w.asIdeal} :=
    adelicUnitaryGroup.finitePart_onHom_ofFinite_mem_integralOn hk hk'
  have hact :
      W.pairWeilRep s s' a b h₄ h₇
        (adelicUnitaryGroup.ofFinite E s k, adelicUnitaryGroup.ofFinite E s' k')
        (W.schrodingerOp (pairSigns s' s) hc
          (W.integralBoxResidueLiftRange hc hN Ψ) (W.dataVacuum (pairSigns s' s))) =
      (pairCharacter s s' a b
          (adelicUnitaryGroup.ofFinite E s k, adelicUnitaryGroup.ofFinite E s' k') : ℂ) •
        W.dataWeilRep (pairSigns s' s) h₄ h₇
          (adelicUnitaryGroup.ofFinite E (pairSigns s' s) g_hom)
          (W.schrodingerOp (pairSigns s' s) hc
            (W.integralBoxResidueLiftRange hc hN Ψ) (W.dataVacuum (pairSigns s' s))) := by
    rw [pairWeilRep_apply, adelicUnitaryGroup.ofFinite_finitePart_onHom_ofFinite]
  have hchar_int :
      (pairCharacter s s' a b
        (adelicUnitaryGroup.ofFinite E s k, adelicUnitaryGroup.ofFinite E s' k') : ℂ) ∈
      integralAway q := by
    rw [mem_integralAway_iff]
    intro l _ hl ι
    exact (norm_map_pairCharacter_ofFinite_eq_one s s' ha hb l ι
      (finiteAdelicUnitaryGroup.integralOn_coprime_le hl hk)
      (finiteAdelicUnitaryGroup.integralOn_coprime_le hl hk')).le
  have hchar_size : ∀ i : κ,
      (Complex.autSeminorm ∘ τ) i
        (pairCharacter s s' a b
          (adelicUnitaryGroup.ofFinite E s k, adelicUnitaryGroup.ofFinite E s' k') : ℂ) ≤ 1 := by
    intro i
    have h1 := adelicUnitaryGroup.norm_map_apply_det_ofFinite_eq_one_complex s' a ha
      (τ i).toRingHom k'
    have h2 := adelicUnitaryGroup.norm_map_apply_det_ofFinite_eq_one_complex s b hb
      (τ i).toRingHom k
    simp only [Function.comp_apply, Complex.autSeminorm_apply, pairCharacter_apply, Units.val_mul,
      Units.val_inv_eq_inv_val, map_mul, map_inv₀, norm_mul, norm_inv, ← RingEquiv.coe_toRingHom,
      h1, h2, inv_one, mul_one, le_rfl]
  have hd_mem : star (d : 𝔸ᶠ[E]) ∈ sIntegralAdeles (𝓞 E) E {w | (q : 𝓞 E) ∈ w.asIdeal} :=
    sIntegralAdeles_mono (𝓞 E) E (Set.empty_subset _)
      (by rw [sIntegralAdeles_empty]; exact IsCMField.star_mem_integralAdeles_iff.mpr d.property)
  have hdatum := W.isBoundedCombination_schrodingerOp_dataVacuum (s := pairSigns s' s) τ hc hN hg₀
    hd hΨ hB
  have hmoved :=
    (hdatum.map (W.dataWeilRep (pairSigns s' s) h₄ h₇
      (adelicUnitaryGroup.ofFinite E (pairSigns s' s) g_hom)).toLinearMap).subst_one
      fun y hy ↦ by
        dsimp only [Function.comp_apply, ContinuousLinearMap.coe_coe]
        simpa only [one_smul] using
          W.isBoundedCombination_dataWeilRep_ofFinite_of_mem_integralOn (s := pairSigns s' s)
            h₄ h₇ τ hκ hg_hom hd_mem hy 1
  rw [hact]
  exact hmoved.smul hchar_int hchar_size

/-- **Joining two moved named data.** Under the hypotheses of
`isBoundedCombination_pairWeilRep_ofFinite_schrodingerOp_integralBoxResidueLift` on two consecutive
edges `V → V′ → V′′` with the same denominator adele `d` and level `q`, the join along `pairFlip`
and `boxProd` of the two moved named data is a bounded combination in `integralAway q` of the
translates `ϱ_f(z) vac` on `Hom(V′, V⁻ ⊕ V′′)` with row denominators `d` on `V⁻` and `conj d` on
`V′′` away from `q`, denominator `N(g₁) ^ #(n′ × n) * N(g₂) ^ #(n′′ × n′)`, and size `B₁ * B₂`
(under `τ` when `q = 1`). -/
theorem isBoundedCombination_boxProd_pairFlip_pairWeilRep_ofFinite_schrodingerOp
    {n' n'' κ : Type*} [Fintype n'] [DecidableEq n'] [Fintype n''] [DecidableEq n'']
    {s' : n' → ℤˣ} {s'' : n'' → ℤˣ} {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
    (h₇ : IsPrimitiveRoot ζ₇ 7) {c : (integralAdeles (𝓞 E) E)ˣ} (hc : star c * c = -1)
    [DecidableEq (InfinitePlace E)] (τ : κ → ℂ ≃+* ℂ) {q : ℕ} (hκ : κ → q = 1)
    {S₁ S₂ : Set (HeightOneSpectrum (𝓞 E))}
    (hS₁ : indicatorOne (K := E) S₁ * star (indicatorOne (K := E) S₁) = 0)
    (hS₂ : indicatorOne (K := E) S₂ * star (indicatorOne (K := E) S₂) = 0)
    {N₁ N₂ : Ideal (𝓞 E)} (hN₁ : N₁ ≠ ⊥) (hN₂ : N₂ ≠ ⊥) {g₁ g₂ : 𝓞 E}
    {d : integralAdeles (𝓞 E) E} (hg₁ : g₁ * q ∈ N₁) (hg₂ : g₂ * q ∈ N₂)
    (hd₁ : d * q ∈ completedIdeal E N₁) (hd₂ : d * q ∈ completedIdeal E N₂)
    {Ψ₁ : (n' × n → integralAdeles (𝓞 E) E ⧸ completedIdeal E N₁) → ℂ}
    {Ψ₂ : (n'' × n' → integralAdeles (𝓞 E) E ⧸ completedIdeal E N₂) → ℂ} {B₁ B₂ : ℝ}
    (hΨ₁ : ∀ y, Ψ₁ y ∈ integralAway q) (hΨ₂ : ∀ y, Ψ₂ y ∈ integralAway q)
    (hB₁ : ∀ i, ∑ᶠ y, ‖τ i (Ψ₁ y)‖ ≤ B₁) (hB₂ : ∀ i, ∑ᶠ y, ‖τ i (Ψ₂ y)‖ ≤ B₂)
    {a₁ b₁ a₂ b₂ : normOneAutomorphicCharacters E} {ea₁ eb₁ ea₂ eb₂ : InfinitePlace E → ℤ}
    (ha₁ : ∀ x : normOneIdeles (maximalRealSubfield E) E,
      IdeleGroup.toFiniteIdele (𝓞 E) E x.val = 1 →
      (a₁.val x : ℂ) =
        ∏ w, extensionEmbedding w (w.ideleInfiniteCoord x.val : w.Completion) ^ ea₁ w)
    (hb₁ : ∀ x : normOneIdeles (maximalRealSubfield E) E,
      IdeleGroup.toFiniteIdele (𝓞 E) E x.val = 1 →
      (b₁.val x : ℂ) =
        ∏ w, extensionEmbedding w (w.ideleInfiniteCoord x.val : w.Completion) ^ eb₁ w)
    (ha₂ : ∀ x : normOneIdeles (maximalRealSubfield E) E,
      IdeleGroup.toFiniteIdele (𝓞 E) E x.val = 1 →
      (a₂.val x : ℂ) =
        ∏ w, extensionEmbedding w (w.ideleInfiniteCoord x.val : w.Completion) ^ ea₂ w)
    (hb₂ : ∀ x : normOneIdeles (maximalRealSubfield E) E,
      IdeleGroup.toFiniteIdele (𝓞 E) E x.val = 1 →
      (b₂.val x : ℂ) =
        ∏ w, extensionEmbedding w (w.ideleInfiniteCoord x.val : w.Completion) ^ eb₂ w)
    {k : finiteAdelicUnitaryGroup E n}
    (hk : k ∈ finiteAdelicUnitaryGroup.integralOn E n {w | (q : 𝓞 E) ∉ w.asIdeal})
    {k' : finiteAdelicUnitaryGroup E n'}
    (hk' : k' ∈ finiteAdelicUnitaryGroup.integralOn E n' {w | (q : 𝓞 E) ∉ w.asIdeal})
    {k'' : finiteAdelicUnitaryGroup E n''}
    (hk'' : k'' ∈ finiteAdelicUnitaryGroup.integralOn E n'' {w | (q : 𝓞 E) ∉ w.asIdeal}) :
    IsBoundedCombination (integralAway q) (Complex.autSeminorm ∘ τ)
      (fun z : (n ⊕ n'') × n' → 𝔸ᶠ[E] ↦
        W.finHeisenbergOp (pairSigns (Sum.elim (-s) s'') s') z
          (W.dataVacuum (pairSigns (Sum.elim (-s) s'') s')))
      {z | ∀ r, Sum.elim (fun _ : n ↦ (d : 𝔸ᶠ[E])) (fun _ : n'' ↦ star (d : 𝔸ᶠ[E])) r.1 * z r ∈
        sIntegralAdeles (𝓞 E) E {w | (q : 𝓞 E) ∈ w.asIdeal}}
      ((Ideal.absNorm (Ideal.span {g₁}) ^ Fintype.card (n' × n) : ℂ) *
        (Ideal.absNorm (Ideal.span {g₂}) ^ Fintype.card (n'' × n') : ℂ)) (B₁ * B₂)
      (W.boxProd (pairSigns_comp_sumProdDistrib (ε := Sum.elim (-s) s'') (ε₁ := -s) (ε₂ := s'')
          (e := Equiv.refl _) rfl s')
        ((W.pairFlip hc s s').map
          (W.pairWeilRep s s' a₁ b₁ h₄ h₇
            (adelicUnitaryGroup.ofFinite E s k, adelicUnitaryGroup.ofFinite E s' k')
            (W.schrodingerOp (pairSigns s' s) hS₁
              (W.integralBoxResidueLiftRange hS₁ hN₁ Ψ₁) (W.dataVacuum (pairSigns s' s)))))
        (W.pairWeilRep s' s'' a₂ b₂ h₄ h₇
          (adelicUnitaryGroup.ofFinite E s' k', adelicUnitaryGroup.ofFinite E s'' k'')
          (W.schrodingerOp (pairSigns s'' s') hS₂
            (W.integralBoxResidueLiftRange hS₂ hN₂ Ψ₂) (W.dataVacuum (pairSigns s'' s'))))) := by
  have h1 := W.isBoundedCombination_pairWeilRep_ofFinite_schrodingerOp_integralBoxResidueLift
    (s := s) (s' := s') h₄ h₇ τ hκ hS₁ hN₁ hg₁ hd₁ hΨ₁ hB₁ ha₁ hb₁ hk hk'
  have h2 := W.isBoundedCombination_pairWeilRep_ofFinite_schrodingerOp_integralBoxResidueLift
    (s := s') (s' := s'') h₄ h₇ τ hκ hS₂ hN₂ hg₂ hd₂ hΨ₂ hB₂ ha₂ hb₂ hk' hk''
  let b : W.spaceOfData (pairSigns s' s) →ₗ[ℂ]
      W.spaceOfData (pairSigns s'' s') →ₗ[ℂ]
        W.spaceOfData (pairSigns (Sum.elim (-s) s'') s') :=
    (W.boxProd (pairSigns_comp_sumProdDistrib (ε := Sum.elim (-s) s'') (ε₁ := -s) (ε₂ := s'')
      (e := Equiv.refl _) rfl s')).toLinearMap₁₂.comp (W.pairFlip hc s s').map.toLinearMap
  exact (h1.map₂ b h2).of_eq_smul fun p hp ↦ by
    obtain ⟨ζ, hζ, z, hz, heq⟩ :=
      W.exists_boxProd_pairFlip_finHeisenbergOp_eq_smul (s := s) (s' := s') (s'' := s'')
        hc (HeightOneSpectrum.preimage_conjPlace_setOf_natCast_mem q) hp.1 hp.2
    refine ⟨ζ, mem_integralAway_of_isOfFinOrder hζ, fun i ↦ ?_, z, hz, heq⟩
    have hnorm : ‖(τ i) ζ‖ = 1 := ((τ i : ℂ →* ℂ).isOfFinOrder hζ).norm_eq_one
    rw [Function.comp_apply, Complex.autSeminorm_apply, hnorm]

end TauCeti.WeilData
