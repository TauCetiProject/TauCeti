/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ProductsAndTransport.Flip
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Data.Torsion

/-!
# Joining translated vacua along the flip and box product

Let `E` be a CM field with CM type `Φ` and Weil data `W`, and let `c ∈ Ôˣ` satisfy
`conj c · c = -1`. For three hermitian spaces `V`, `V′`, `V′′` with signs `s`, `s′`, `s′′` and a
set `T` of finite places, flipping a translated vacuum `ϱ_f(t₁) vac` on `Hom(V, V′)` via
`TauCeti.WeilData.pairFlip` and taking its product `TauCeti.WeilData.boxProd` with a translated
vacuum `ϱ_f(t₂) vac` on `Hom(V′, V′′)` produces a root of unity times a single translated vacuum
`ϱ_f(z) vac` on `Hom(V′, V⁻ ⊕ V′′)`. If `conj d · t₁` and `conj d · t₂` are integral outside `T`,
then `z` has row denominators `d` on `V⁻` and `conj d` on `V′′` outside `T`.

## Main results

* `TauCeti.WeilData.exists_boxProd_pairFlip_finHeisenbergOp_eq_smul`

## Provenance

Adapted from `New.Seesaw.exists_arrowProduct_eq_smul_finHeisenbergOp` in
`src/New/UpperBound/Seesaw/GoodDatum.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at commit
`72fead102f663d5c7a407964a13dc0cf9d977207` (Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open NumberField
open scoped NumberField.AdeleRing

namespace TauCeti.WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n n' n'' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  [Fintype n''] [DecidableEq n''] {s : n → ℤˣ} {s' : n' → ℤˣ} {s'' : n'' → ℤˣ}

/-- **Joining two translated vacua.** Let `c ∈ Ôˣ` satisfy `conj c · c = -1` and let `T` be a set
of finite places stable under conjugation. If `conj d · t₁` and `conj d · t₂` are integral outside
`T`, then the join of `ϱ_f(t₁) vac` on `Hom(V, V′)` (flipped via `pairFlip`) and `ϱ_f(t₂) vac` on
`Hom(V′, V′′)` along `boxProd` is a root of unity times `ϱ_f(z) vac` on `Hom(V′, V⁻ ⊕ V′′)`, where
`z` has denominator `d` on the `V⁻`-rows and `conj d` on the `V′′`-rows outside `T`. -/
theorem exists_boxProd_pairFlip_finHeisenbergOp_eq_smul
    {c : (integralAdeles (𝓞 E) E)ˣ} (hc : star c * c = -1)
    [DecidableEq (InfinitePlace E)] {d : 𝔸ᶠ[E]}
    {T : Set (HeightOneSpectrum (𝓞 E))} (hT : HeightOneSpectrum.conjPlace ⁻¹' T = T)
    {t₁ : n' × n → 𝔸ᶠ[E]} {t₂ : n'' × n' → 𝔸ᶠ[E]}
    (ht₁ : ∀ i, star d * t₁ i ∈ sIntegralAdeles (𝓞 E) E T)
    (ht₂ : ∀ i, star d * t₂ i ∈ sIntegralAdeles (𝓞 E) E T) :
    ∃ ζ : ℂ, IsOfFinOrder ζ ∧
      ∃ z : (n ⊕ n'') × n' → 𝔸ᶠ[E],
        (∀ r, Sum.elim (fun _ : n ↦ d) (fun _ : n'' ↦ star d) r.1 * z r ∈
          sIntegralAdeles (𝓞 E) E T) ∧
        W.boxProd (pairSigns_comp_sumProdDistrib (ε := Sum.elim (-s) s'') (ε₁ := -s) (ε₂ := s'')
              (e := Equiv.refl _) rfl s')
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
  let e := (Equiv.sumProdDistrib n n'' n').symm.trans ((Equiv.refl (n ⊕ n'')).prodCongr (.refl n'))
  let z : (n ⊕ n'') × n' → 𝔸ᶠ[E] := Sum.elim z₁ t₂ ∘ e.symm
  have hz : ∀ r, Sum.elim (fun _ : n ↦ d) (fun _ : n'' ↦ star d) r.1 * z r ∈
      sIntegralAdeles (𝓞 E) E T := by
    rintro ⟨a | b, l⟩
    · simp only [z, e, z₁, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.prodCongr_symm,
        Equiv.refl_symm, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply,
        Function.comp_apply, Equiv.sumProdDistrib_apply_left, Sum.elim_inl, Prod.swap_prod_mk]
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
    · simp only [z, e, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.prodCongr_symm,
        Equiv.refl_symm, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply,
        Function.comp_apply, Equiv.sumProdDistrib_apply_right, Sum.elim_inr]
      exact ht₂ (b, l)
  let ζ : ℂ := ((W.semichar z₁)⁻¹ : Circle) * (W.semichar t₁ : Circle)
  have hζ : IsOfFinOrder ζ :=
    Circle.coeHom.isOfFinOrder ((W.isOfFinOrder_semichar z₁).inv.mul (W.isOfFinOrder_semichar t₁))
  refine ⟨ζ, hζ, z, hz, ?_⟩
  have h1 := (W.pairFlip hc s s').map_finHeisenbergOp z₁ (W.dataVacuum (pairSigns s' s))
  rw [hflip, CoordChange.map_dataVacuum, RingHom.id_apply] at h1
  rw [h1, map_smul, _root_.smul_apply, W.boxProd_finHeisenbergOp, W.boxProd_dataVacuum]

end TauCeti.WeilData
