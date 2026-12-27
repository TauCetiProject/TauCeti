/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.Hom.IntegralOn
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.NamedData.Combination
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ProductsAndTransport.Flip
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Vacuum.Combination.WeilRep
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Pair.PadicUnit
public import TauCeti.NumberTheory.Padics.Complex.IntegralAway
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Data.Torsion
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.PadicNorm

/-!
# Moved and joined named data as bounded combinations of translates of the vacuum

Let `E` be a CM field with CM type `Φ` and Weil data `W`, containing primitive fourth and seventh
roots of unity. This file develops the bounded-combination calculus for finite-point translates of
data named by functions modulo an ideal and for the join of two consecutive edges `V → V′ → V′′`
into `Hom(V′, V⁻ ⊕ V′′)`:

* A finite point `g` of the unitary group integral away from `q` sends a translate `ϱ_f(x)(a • vac)`
  with `d x` integral away from `q` (`d ∈ Ô`) to a bounded combination in `integralAway q` of
  translates `ϱ_f(y)(a • vac)` with `d y` integral away from `q`, denominator `1`, and size `1`
  when `q = 1` (`TauCeti.WeilData.isBoundedCombination_dataWeilRep_ofFinite_of_mem_integralOn`).
* For a pair of spaces `(s, s′)` and automorphic characters `a`, `b` of `U(1)` with algebraic
  infinity types, moving a datum named by a function `Ψ` modulo an ideal `N` (with `g₀ q ∈ N` and
  `d q ∈ N Ô`) by finite points `(k, k′)` integral away from `q` yields a bounded combination in
  `integralAway q` of translates `ϱ_f(y) vac` with `conj d · y` integral away from `q`, denominator
  `N(g₀) ^ #(n′ × n)`, and size `B` when `q = 1`
  (`TauCeti.WeilData.isBoundedCombination_pairWeilRep_ofFinite_schrodingerOp_integralBoxResidueLift`).
* Joining two translates `ϱ_f(t₁) vac` on `Hom(V, V′)` and `ϱ_f(t₂) vac` on `Hom(V′, V′′)` by the
  flip `TauCeti.WeilData.pairFlip` and the product `TauCeti.WeilData.boxProd` gives a root of unity
  times a translate `ϱ_f(z) vac` on `Hom(V′, V⁻ ⊕ V′′)` whose rows have denominator `d` on `V⁻` and
  `conj d` on `V′′` (`TauCeti.WeilData.exists_boxProd_pairFlip_finHeisenbergOp_eq_smul`).
* Consequently, the join of two moved named data is a bounded combination in `integralAway q` of
  translates of the vacuum of `Hom(V′, V⁻ ⊕ V′′)` with those row denominators
  (`TauCeti.WeilData.isBoundedCombination_boxProd_pairFlip_pairWeilRep_ofFinite_schrodingerOp`).

## Main results

* `TauCeti.WeilData.isBoundedCombination_dataWeilRep_ofFinite_of_mem_integralOn`
* `TauCeti.WeilData.isBoundedCombination_pairWeilRep_ofFinite_schrodingerOp_integralBoxResidueLift`
* `TauCeti.WeilData.exists_boxProd_pairFlip_finHeisenbergOp_eq_smul`
* `TauCeti.WeilData.isBoundedCombination_boxProd_pairFlip_pairWeilRep_ofFinite_schrodingerOp`

## Provenance

Adapted from `New.Seesaw.mulVec_mem_translations`, `New.Seesaw.mem_translations_of_mem_stdLattice`,
`New.Seesaw.isAdmissibleCombination_weil_of_mem_localLevel`,
`New.Seesaw.exists_arrowProduct_eq_smul_finHeisenbergOp`,
`New.Data.isAdmissibleCombination_translatedPointDatumY`, and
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

private theorem mem_integralAway_of_isOfFinOrder {q : ℕ} {ζ : ℂ} (hζ : IsOfFinOrder ζ) :
    ζ ∈ integralAway q := by
  obtain ⟨m, hm, hpow⟩ := hζ.exists_pow_eq_one
  refine mem_integralAway_iff.mpr fun l _ _ ι ↦ ?_
  have h1 : ‖ι ζ‖ ^ m = 1 := by rw [← norm_pow, ← map_pow, hpow, map_one, norm_one]
  exact le_of_eq ((pow_left_inj₀ (norm_nonneg _) zero_le_one hm.ne').mp (by simpa using h1))

private theorem integralOn_coprime_le {l q : ℕ} (hl : l.Coprime q) :
    finiteAdelicUnitaryGroup.integralOn E n {w | (q : 𝓞 E) ∉ w.asIdeal} ≤
      finiteAdelicUnitaryGroup.integralOn E n {w | (l : 𝓞 E) ∈ w.asIdeal} :=
  finiteAdelicUnitaryGroup.integralOn_antitone fun w hw hq ↦ by
    obtain ⟨a, b, hab⟩ := (Nat.isCoprime_iff_coprime.mpr hl).map (Int.castRingHom (𝓞 E))
    have h1 : (1 : 𝓞 E) ∈ w.asIdeal := by
      rw [← hab]
      exact w.asIdeal.add_mem (w.asIdeal.mul_mem_left a (by simpa using hw))
        (w.asIdeal.mul_mem_left b (by simpa using hq))
    exact w.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem w.asIdeal h1 isUnit_one)

private theorem norm_map_apply_det_ofFinite_eq_one_complex (s : n → ℤˣ)
    (a : normOneAutomorphicCharacters E) {e : InfinitePlace E → ℤ}
    (he : ∀ x : normOneIdeles (maximalRealSubfield E) E,
      IdeleGroup.toFiniteIdele (𝓞 E) E x.val = 1 →
      (a.val x : ℂ) = ∏ w, extensionEmbedding w (w.ideleInfiniteCoord x.val : w.Completion) ^ e w)
    (σ : ℂ →+* ℂ) (k : finiteAdelicUnitaryGroup E n) :
    ‖σ (a.val (adelicUnitaryGroup.det E s (adelicUnitaryGroup.ofFinite E s k)) : ℂ)‖ = 1 := by
  have hz : Matrix.GeneralLinearGroup.det (k : GL n 𝔸ᶠ[E]) ∈ unitarySubgroup (𝔸ᶠ[E])ˣ := by
    rw [mem_unitarySubgroup_iff, TauCeti.mem_unitary_units_iff,
      Matrix.GeneralLinearGroup.val_det_apply]
    exact Matrix.det_of_mem_unitary (mem_unitarySubgroup_GL_iff_mem_unitaryGroup.1 k.property)
  obtain ⟨y, hy⟩ := finiteIdeleDivConj_surjective (E := E) ⟨_, hz⟩
  have hy' : y / star y = Matrix.GeneralLinearGroup.det (k : GL n 𝔸ᶠ[E]) := by
    rw [← coe_finiteIdeleDivConj_apply, hy]
  have hdet : adelicUnitaryGroup.det E s (adelicUnitaryGroup.ofFinite E s k) =
      ideleDivConj (IdeleGroup.ofFiniteIdele (𝓞 E) E y) :=
    Subtype.ext (by
      rw [adelicUnitaryGroup.coe_det_ofFinite, finiteAdelicUnitaryGroup.coe_detNormOne,
        coe_ideleDivConj_ofFiniteIdele, hy'])
  rw [hdet, ← ofNormOne_apply_mk a.val (mem_normOneAutomorphicCharacters_iff.1 a.property),
    ← finitePart_apply]
  exact norm_map_finitePart_ofNormOne_eq_one _ he σ y

/-- **A translate of the vacuum moved by a finite point integral away from `q`.** Let `g` be a
finite point of the unitary group integral at all places not dividing `q`, let `d ∈ Ô`, and let
`d • x` be integral away from `q`. Then `ω_V(1, g) ϱ_f(x)(a • vac)` is a bounded combination in
`integralAway q`, with denominator `1` and size `1` (under any family of automorphisms `τ` when
`q = 1`), of the translates `ϱ_f(y)(a • vac)` with `d • y` integral away from `q`. -/
theorem isBoundedCombination_dataWeilRep_ofFinite_of_mem_integralOn {ζ₄ ζ₇ : E}
    (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7) {κ : Type*} (τ : κ → ℂ ≃+* ℂ)
    {q : ℕ} (hκ : κ → q = 1) {g : finiteAdelicUnitaryGroup E n}
    (hg : g ∈ finiteAdelicUnitaryGroup.integralOn E n {w | (q : 𝓞 E) ∉ w.asIdeal})
    {d : 𝔸ᶠ[E]} (hd : d ∈ integralAdeles (𝓞 E) E) {x : n → 𝔸ᶠ[E]}
    (hx : ∀ i, d * x i ∈ sIntegralAdeles (𝓞 E) E {w | (q : 𝓞 E) ∈ w.asIdeal}) (a : ℂ) :
    IsBoundedCombination (integralAway q) (Complex.autSeminorm ∘ τ)
      (fun y : n → 𝔸ᶠ[E] ↦ W.finHeisenbergOp s y (a • W.dataVacuum s))
      {y | ∀ i, d * y i ∈ sIntegralAdeles (𝓞 E) E {w | (q : 𝓞 E) ∈ w.asIdeal}} 1 1
      (W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g)
        (W.finHeisenbergOp s x (a • W.dataVacuum s))) := by
  have hA : ∀ z ∈ piIntegralAdeles (𝓞 E) E n,
      ∀ i, d * (g • (x + z)) i ∈ sIntegralAdeles (𝓞 E) E {w | (q : 𝓞 E) ∈ w.asIdeal} := by
    intro z hz i
    have hsmul : (g • (x + z)) i =
        ∑ j, (((g : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) i j) * (x j + z j) := by
      simp [HSMul.hSMul, SMul.smul, mulVec, dotProduct]
    rw [hsmul, Finset.mul_sum]
    refine sum_mem fun j _ ↦ mem_sIntegralAdeles.mpr fun w hw ↦ ?_
    have hw' : (q : 𝓞 E) ∉ w.asIdeal := hw
    have hgj : (((g : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) i j) w ∈ w.adicCompletionIntegers E :=
      finiteAdelicUnitaryGroup.entry_mem_adicCompletionIntegers_of_mem_integralOn hg hw' i j
    have hxz : (d * (x j + z j)) w ∈ w.adicCompletionIntegers E := by
      rw [mul_add]
      exact add_mem (mem_sIntegralAdeles.mp (hx j) w hw)
        (mem_integralAdeles.mp (mul_mem hd (mem_piIntegralAdeles.mp hz j)) w)
    have hterm : d * ((((g : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) i j) * (x j + z j)) =
        (((g : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) i j) * (d * (x j + z j)) := by ring
    rw [hterm]
    exact mul_mem hgj hxz
  have hden : (1 : ℂ) * (W.finMultiplier (g : GL n 𝔸ᶠ[E]) /
      finiteAdelicUnitaryGroup.relIndexLattice g) ∈ integralAway q := by
    rw [one_mul, ← W.inv_finMultiplier_coe_inv, mem_integralAway_iff]
    intro l _ hl ι
    have hginv : g⁻¹ ∈ finiteAdelicUnitaryGroup.integralOn E n {w | (l : 𝓞 E) ∈ w.asIdeal} :=
      integralOn_coprime_le hl (inv_mem hg)
    have hnorm : ‖ι (W.finMultiplier (g : GL n 𝔸ᶠ[E])⁻¹)‖ = 1 :=
      W.norm_map_finMultiplier_eq_one l ι fun w hw i j ↦
        finiteAdelicUnitaryGroup.entry_mem_adicCompletionIntegers_of_mem_integralOn hginv hw i j
    rw [map_inv₀, norm_inv, hnorm, inv_one]
  have hB : ∀ i : κ, ‖τ i (W.finMultiplier (g : GL n 𝔸ᶠ[E]))‖ ≤ 1 := by
    intro i
    have hq1 : q = 1 := hκ i
    have hg_int : g ∈ integralAdelicUnitaryGroup E n := by
      rw [← finiteAdelicUnitaryGroup.integralOn_univ]
      have huniv : ({w : HeightOneSpectrum (𝓞 E) | (q : 𝓞 E) ∉ w.asIdeal} : Set _) = Set.univ :=
        Set.eq_univ_of_forall fun w ↦ by
          simpa [hq1] using fun h1 ↦ w.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
      rwa [huniv] at hg
    rw [W.finMultiplier_eq_one_of_mem hg_int, map_one, norm_one]
  simpa only [one_smul] using
    W.isBoundedCombination_dataWeilRep_ofFinite_finHeisenbergOp_smul_dataVacuum (s := s) h₄ h₇ τ
      (fun _ hζ ↦ mem_integralAway_of_isOfFinOrder hζ) g hA a (mul_one _) hden hB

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
  · have htop : integralAway 0 = ⊤ := by
      ext z
      simp only [mem_integralAway_iff, Subring.mem_top, iff_true]
      intro l _ hl
      exact absurd (by simpa using hl) (Fact.out : l.Prime).ne_one
    have hsub :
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
      (by rw [htop]; trivial) hΨ hB (W.dataVacuum s)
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
      (integralOn_coprime_le hl hk) (integralOn_coprime_le hl hk')).le
  have hchar_size : ∀ i : κ,
      (Complex.autSeminorm ∘ τ) i
        (pairCharacter s s' a b
          (adelicUnitaryGroup.ofFinite E s k, adelicUnitaryGroup.ofFinite E s' k') : ℂ) ≤ 1 := by
    intro i
    have h1 := norm_map_apply_det_ofFinite_eq_one_complex s' a ha (τ i).toRingHom k'
    have h2 := norm_map_apply_det_ofFinite_eq_one_complex s b hb (τ i).toRingHom k
    simp only [Function.comp_apply, Complex.autSeminorm_apply, pairCharacter_apply, Units.val_mul,
      Units.val_inv_eq_inv_val, map_mul, map_inv₀, norm_mul, norm_inv, ← RingEquiv.coe_toRingHom,
      h1, h2, inv_one, mul_one, le_rfl]
  have hdatum := W.isBoundedCombination_schrodingerOp_dataVacuum (s := pairSigns s' s) τ hc hN hg₀
    hd hΨ hB
  have hmoved :=
    (hdatum.map (W.dataWeilRep (pairSigns s' s) h₄ h₇
      (adelicUnitaryGroup.ofFinite E (pairSigns s' s) g_hom)).toLinearMap).subst_one
      fun y hy ↦ by
        dsimp only [Function.comp_apply, ContinuousLinearMap.coe_coe]
        simpa only [one_smul] using
          W.isBoundedCombination_dataWeilRep_ofFinite_of_mem_integralOn (s := pairSigns s' s)
            h₄ h₇ τ hκ hg_hom (IsCMField.star_mem_integralAdeles_iff.mpr d.property) hy 1
  rw [hact]
  exact hmoved.smul hchar_int hchar_size

omit [Fintype n] [DecidableEq n] in
/-- Compatibility of the signs of `Hom(V′, V⁻ ⊕ V′′)` with `Equiv.sumProdDistrib`. -/
theorem pairSigns_sumElim_comp_sumProdDistrib_symm {n' n'' : Type*}
    (s : n → ℤˣ) (s' : n' → ℤˣ) (s'' : n'' → ℤˣ) :
    pairSigns (Sum.elim (-s) s'') s' ∘ (Equiv.sumProdDistrib n n'' n').symm =
      Sum.elim (pairSigns (-s) s') (pairSigns s'' s') := by
  ext (⟨_, _⟩ | ⟨_, _⟩) <;> simp [pairSigns_apply]

/-- **Joining two translated vacua.** Let `c ∈ Ôˣ` satisfy `conj c · c = -1` and let `T` be a set
of finite places stable under conjugation. If `conj d · t₁` and `conj d · t₂` are integral outside
`T`, then the join of `ϱ_f(t₁) vac` on `Hom(V, V′)` (flipped via `pairFlip`) and `ϱ_f(t₂) vac` on
`Hom(V′, V′′)` along `boxProd` is a root of unity times `ϱ_f(z) vac` on `Hom(V′, V⁻ ⊕ V′′)`, where
`z` has denominator `d` on the `V⁻`-rows and `conj d` on the `V′′`-rows outside `T`. -/
theorem exists_boxProd_pairFlip_finHeisenbergOp_eq_smul
    {n' n'' : Type*} [Fintype n'] [DecidableEq n'] [Fintype n''] [DecidableEq n'']
    {s' : n' → ℤˣ} {s'' : n'' → ℤˣ} {c : (integralAdeles (𝓞 E) E)ˣ} (hc : star c * c = -1)
    [DecidableEq (InfinitePlace E)] {d : 𝔸ᶠ[E]}
    {T : Set (HeightOneSpectrum (𝓞 E))} (hT : HeightOneSpectrum.conjPlace ⁻¹' T = T)
    {t₁ : n' × n → 𝔸ᶠ[E]} {t₂ : n'' × n' → 𝔸ᶠ[E]}
    (ht₁ : ∀ i, star d * t₁ i ∈ sIntegralAdeles (𝓞 E) E T)
    (ht₂ : ∀ i, star d * t₂ i ∈ sIntegralAdeles (𝓞 E) E T) :
    ∃ ζ : ℂ, IsOfFinOrder ζ ∧
      ∃ z : (n ⊕ n'') × n' → 𝔸ᶠ[E],
        (∀ r, Sum.elim (fun _ : n ↦ d) (fun _ : n'' ↦ star d) r.1 * z r ∈
          sIntegralAdeles (𝓞 E) E T) ∧
        W.boxProd (pairSigns_sumElim_comp_sumProdDistrib_symm s s' s'')
            ((W.pairFlip hc s s').map
              (W.finHeisenbergOp (pairSigns s' s) t₁ (W.dataVacuum (pairSigns s' s))))
            (W.finHeisenbergOp (pairSigns s'' s') t₂ (W.dataVacuum (pairSigns s'' s'))) =
          ζ • W.finHeisenbergOp (pairSigns (Sum.elim (-s) s'') s') z
            (W.dataVacuum (pairSigns (Sum.elim (-s) s'') s')) := by
  let z₁ : n × n' → 𝔸ᶠ[E] := fun p ↦ -((c : integralAdeles (𝓞 E) E) : 𝔸ᶠ[E]) * star (t₁ p.swap)
  have hflip : (W.pairFlip hc s s').finEquiv z₁ = t₁ := by
    funext p
    rw [W.pairFlip_finEquiv_apply hc s s' z₁ p]
    simp only [z₁, Prod.swap_swap, star_mul', star_neg, star_star]
    have hcc : ((c : integralAdeles (𝓞 E) E) : 𝔸ᶠ[E]) *
        star ((c : integralAdeles (𝓞 E) E) : 𝔸ᶠ[E]) = -1 := by
      rw [mul_comm]
      have h := congrArg
        (fun u : (integralAdeles (𝓞 E) E)ˣ ↦ ((u : integralAdeles (𝓞 E) E) : 𝔸ᶠ[E])) hc
      simpa using h
    linear_combination -t₁ p * hcc
  let z : (n ⊕ n'') × n' → 𝔸ᶠ[E] := Sum.elim z₁ t₂ ∘ Equiv.sumProdDistrib n n'' n'
  have hz : ∀ r, Sum.elim (fun _ : n ↦ d) (fun _ : n'' ↦ star d) r.1 * z r ∈
      sIntegralAdeles (𝓞 E) E T := by
    rintro ⟨a | b, l⟩
    · dsimp only [z, Equiv.sumProdDistrib, Equiv.coe_fn_mk, Sum.map_inl, Sum.elim_inl,
        Function.comp_apply, z₁, Prod.swap_prod_mk]
      have hprod : d * (-((c : integralAdeles (𝓞 E) E) : 𝔸ᶠ[E]) * star (t₁ (l, a))) =
          -((c : integralAdeles (𝓞 E) E) : 𝔸ᶠ[E]) * star (star d * t₁ (l, a)) := by
        rw [star_mul', star_star]
        ring
      rw [hprod]
      have hc_mem : -((c : integralAdeles (𝓞 E) E) : 𝔸ᶠ[E]) ∈ sIntegralAdeles (𝓞 E) E T :=
        sIntegralAdeles_mono (𝓞 E) E (Set.empty_subset _)
          (by rw [sIntegralAdeles_empty]; exact neg_mem (c : integralAdeles (𝓞 E) E).property)
      have ht₁' : star (star d * t₁ (l, a)) ∈ sIntegralAdeles (𝓞 E) E T :=
        star_mem_sIntegralAdeles_iff.mpr (by rw [hT]; exact ht₁ (l, a))
      exact mul_mem hc_mem ht₁'
    · simpa [z] using ht₂ (b, l)
  let ζ : ℂ := ((W.semichar z₁)⁻¹ : Circle) * (W.semichar t₁ : Circle)
  have hζ : IsOfFinOrder ζ :=
    Circle.coeHom.isOfFinOrder ((W.isOfFinOrder_semichar z₁).inv.mul (W.isOfFinOrder_semichar t₁))
  refine ⟨ζ, hζ, z, hz, ?_⟩
  have h1 := (W.pairFlip hc s s').map_finHeisenbergOp z₁ (W.dataVacuum (pairSigns s' s))
  rw [hflip, CoordChange.map_dataVacuum, RingHom.id_apply] at h1
  rw [h1, map_smul, _root_.smul_apply, W.boxProd_finHeisenbergOp, W.boxProd_dataVacuum]
  rfl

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
      (W.boxProd (pairSigns_sumElim_comp_sumProdDistrib_symm s s' s'')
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
    (W.boxProd (pairSigns_sumElim_comp_sumProdDistrib_symm s s' s'')).toLinearMap₁₂.comp
      (W.pairFlip hc s s').map.toLinearMap
  exact (h1.map₂ b h2).of_eq_smul fun p hp ↦ by
    obtain ⟨ζ, hζ, z, hz, heq⟩ :=
      W.exists_boxProd_pairFlip_finHeisenbergOp_eq_smul (s := s) (s' := s') (s'' := s'')
        hc (HeightOneSpectrum.preimage_conjPlace_setOf_natCast_mem q) hp.1 hp.2
    refine ⟨ζ, mem_integralAway_of_isOfFinOrder hζ, fun i ↦ ?_, z, hz, heq⟩
    have hnorm : ‖(τ i) ζ‖ = 1 := ((τ i : ℂ →* ℂ).isOfFinOrder hζ).norm_eq_one
    rw [Function.comp_apply, Complex.autSeminorm_apply, hnorm]

end TauCeti.WeilData
