/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum.Hom
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.NamedData.Products
public import
  TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ProductsAndTransport.WeilRep

/-!
# Relabelling the kernel modulo an ideal

Let `θ^{a,b}[Ψ, P]` be the kernel modulo a conjugation-free modulus `𝔪`
(`TauCeti.WeilData.modKernel`) of the pair with signs `s` on `n` and `s′` on `n′`. Relabel the
coordinates along bijections `e : n ≃ n₁` and `e′ : n′ ≃ n₂`, so that the signs become
`s₁ = s ∘ e⁻¹` and `s₂ = s′ ∘ e′⁻¹`, the points become `g₁ = reindexEquiv e g` and
`h₁ = reindexEquiv e′ h` (`TauCeti.adelicUnitaryGroup.reindexEquiv`), and the coordinates
`n′ × n` of the maps become `n₂ × n₁` along `e′ × e`. Then `Ψ` and `P` are relabelled
accordingly: `Ψ` is read through `e′ × e` and the variables of `P` are renamed along it.

The space of data of the relabelled pair is that of the old pair times the space of data of the
empty coordinates, along the splitting `(n′ × n) ⊕ ∅ ≃ n₂ × n₁`
(`TauCeti.pairSigns_comp_sumEmpty_prodCongr`). The relabelled datum is the old datum times the
vacuum, and the relabelled Weil operators act on the first factor only. The linear form `θ` is not
intrinsic, so the law relates two forms: `θ₁` on the relabelled space and `θ` on the old one, with
`θ₁(f ⊠ vac) = θ(f)`.

## Main results

* `TauCeti.WeilData.boxProd_modDatum_dataVacuum`: the relabelled datum is the old datum times the
  vacuum.
* `TauCeti.WeilData.pairWeilRep_reindexEquiv_boxProd`: the relabelled Weil operators act on the
  first factor.
* `TauCeti.WeilData.modKernel_reindexEquiv`: relabelling rows and columns changes `Ψ` and `P`
  accordingly.

## Attribution

Adapted from `New.modKernel_reindex` in `grh/src/Lib/Weil/DualPair/KernelLaws.lean` of grh-lean
(https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207,
Apache 2.0, Copyright 2026 Anthropic, PBC), which also splits off the zero space.
-/

public noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Matrix
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open scoped Kronecker NumberField.AdeleRing

namespace TauCeti

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n' n₁ n₂ : Type*}
  {s : n → ℤˣ} {s' : n' → ℤˣ} {s₁ : n₁ → ℤˣ} {s₂ : n₂ → ℤˣ} (e : n ≃ n₁) (e' : n' ≃ n₂)
  (he : s ∘ e.symm = s₁) (he' : s' ∘ e'.symm = s₂)

include he he' in
/-- The relabelled pair signs split, along `(n′ × n) ⊕ ∅ ≃ n₂ × n₁`, as the old pair signs and the
signs of the empty coordinates. -/
theorem pairSigns_comp_sumEmpty_prodCongr :
    pairSigns s₂ s₁ ∘ (Equiv.sumEmpty _ _).trans (e'.prodCongr e) =
      Sum.elim (pairSigns s' s) (1 : Empty → ℤˣ) := by
  subst he he'
  rw [Equiv.coe_trans, ← Function.comp_assoc, Equiv.prodCongr_apply, pairSigns_comp_prodMap,
    Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id, Function.comp_assoc,
    Equiv.symm_comp_self, Function.comp_id]
  exact funext (Sum.rec (fun _ ↦ rfl) (fun x ↦ x.elim))

variable [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype n₁] [DecidableEq n₁]
  [Fintype n₂] [DecidableEq n₂]

namespace WeilData

open adelicUnitaryGroup

variable {Φ : CMType E} (W : WeilData Φ) (a b : normOneAutomorphicCharacters E)
  {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  {𝔪 : Modulus E} (h𝔪 : 𝔪.IsConjFree)
  {g : adelicUnitaryGroup E s} {h : adelicUnitaryGroup E s'} {g₁ : adelicUnitaryGroup E s₁}
  {h₁ : adelicUnitaryGroup E s₂}

section Datum

variable [DecidableEq (InfinitePlace E)]

/-- **The relabelled datum** is the old datum times the vacuum of the empty coordinates:
`v_P ⊗ (lift Ψ · vac) ⊠ vac = v_{P₁} ⊗ (lift Ψ₁ · vac)`, with `Ψ₁(r) = Ψ(r ∘ (e′ × e))` and `P₁`
the renaming of `P` along `e′ × e`. -/
theorem boxProd_modDatum_dataVacuum
    (Ψ : (n' × n → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
    (P : MvPolynomial (InfinitePlace E × n' × n) ℂ) :
    W.boxProd (pairSigns_comp_sumEmpty_prodCongr e e' he he')
        (W.modDatum (ε := pairSigns s' s) h𝔪 Ψ (Fock.polyVector _ P))
        (W.dataVacuum (1 : Empty → ℤˣ)) =
      W.modDatum (ε := pairSigns s₂ s₁) h𝔪 (fun r ↦ Ψ (r ∘ e'.prodCongr e))
        (Fock.polyVector _ (MvPolynomial.rename (Prod.map id (e'.prodCongr e)) P)) := by
  subst he he'
  have hc := h𝔪.indicatorOne_support_mul_star_eq_zero
  set S := (𝔪.support : Set (HeightOneSpectrum (𝓞 E)))
  set σ := (Equiv.sumEmpty (n' × n) Empty).trans (e'.prodCongr e)
  have hσ (p : n' × n) : σ (.inl p) = e'.prodCongr e p := by
    simp only [σ, Equiv.trans_apply, Equiv.sumEmpty_apply_inl]
  -- The vacuum of the empty coordinates is a datum modulo `𝔪`: the box names `P^S`.
  have h₀ : W.dataVacuum (1 : Empty → ℤˣ) = W.realIntegrated _ (Fock.polyVector _ 1)
      (W.schrodingerOp _ hc ⟨_, W.mem_range_schrodingerCombination hc (by
        simpa only [OpenAddSubgroup.coe_toAddSubgroup] using
          isSchwartzBruhatAbove_integralBox (K := E) (ι := Empty) S)⟩ (W.dataVacuum _)) := by
    rw [schrodingerOp_indicator, projOn_dataVacuum, Fock.polyVector_one, ← projReal_apply,
      projReal_dataVacuum]
  -- On the relabelled coordinates, the lift of `Ψ₁` is the lift of `Ψ` at the old coordinates.
  have hΘ (x : n₂ × n₁ → 𝔸ᶠ[E]) : integralBoxResidueLift S 𝔪.finitePart
      (fun r ↦ Ψ (r ∘ e'.prodCongr e)) x =
        integralBoxResidueLift S 𝔪.finitePart Ψ (x ∘ σ ∘ Sum.inl) *
          (integralBox (K := E) (ι := Empty) S : Set (Empty → 𝔸ᶠ[E])).indicator (fun _ ↦ 1)
            (x ∘ σ ∘ Sum.inr) := by
    have hx : x ∘ σ ∘ Sum.inl = x ∘ e'.prodCongr e :=
      funext fun p ↦ by simp only [Function.comp_apply, hσ]
    rw [Set.indicator_of_mem ((mem_integralBox_iff S _).2 fun i ↦ i.elim), mul_one, hx,
      ← integralBoxResidueLift_comp_equiv (e'.prodCongr e) _ x]
    simp only [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
  rw [h₀, modDatum_eq_realIntegrated, modDatum_eq_realIntegrated, boxProd_realIntegrated,
    Fock.boxProd_polyVector, boxProd_schrodingerOp _ _ hc _ _
      ⟨_, W.mem_range_schrodingerCombination hc
        (isSchwartzBruhatAbove_integralBoxResidueLift _ 𝔪.finitePart_ne_bot _)⟩ hΘ,
    boxProd_dataVacuum, map_one, mul_one]
  -- The renaming of the real coordinates along the splitting is the renaming along `e′ × e`.
  have hr : ⇑(Fock.blockSplitEquiv (InfinitePlace E) σ) ∘ Sum.inl =
      Prod.map id ⇑(e'.prodCongr e) :=
    funext fun p ↦ by simp only [Function.comp_apply, Fock.blockSplitEquiv_inl, hσ, Prod.map, id]
  rw [hr]

end Datum

/-- **The relabelled Weil operators act on the first factor**:
`ω_{a,b}(g₁, h₁)(f ⊠ vac) = ω_{a,b}(g, h) f ⊠ vac` for `g₁`, `h₁` the relabellings of `g`, `h`. -/
theorem pairWeilRep_reindexEquiv_boxProd
    (hg : (g₁ : GL n₁ (InfiniteAdeleRing E) × GL n₁ 𝔸ᶠ[E]) =
      (e.reindexGL _ (g : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).1,
        e.reindexGL _ (g : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).2))
    (hh : (h₁ : GL n₂ (InfiniteAdeleRing E) × GL n₂ 𝔸ᶠ[E]) =
      (e'.reindexGL _ (h : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).1,
        e'.reindexGL _ (h : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).2))
    (f : W.spaceOfData (pairSigns s' s)) :
    W.pairWeilRep s₁ s₂ a b h₄ h₇ (g₁, h₁)
        (W.boxProd (pairSigns_comp_sumEmpty_prodCongr e e' he he') f
          (W.dataVacuum (1 : Empty → ℤˣ))) =
      W.boxProd (pairSigns_comp_sumEmpty_prodCongr e e' he he')
        (W.pairWeilRep s s' a b h₄ h₇ (g, h) f) (W.dataVacuum (1 : Empty → ℤˣ)) := by
  subst he he'
  obtain rfl : g₁ = reindexEquiv E e s g := Subtype.ext (hg.trans (coe_reindexEquiv e g).symm)
  obtain rfl : h₁ = reindexEquiv E e' s' h := Subtype.ext (hh.trans (coe_reindexEquiv e' h).symm)
  rw [pairWeilRep_apply, pairWeilRep_apply, pairCharacter_apply, pairCharacter_apply,
    det_reindexEquiv, det_reindexEquiv,
    W.dataWeilRep_boxProd h₄ h₇ _ (coe_onHom_reindexEquiv e e' g h), map_one,
    ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, ContinuousLinearMap.map_smul₂]

variable [DecidableEq (InfinitePlace E)] (θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ)

/-- **Relabelling the kernel**: relabelling the rows and columns along `e′ × e` changes `Ψ` and
`P` accordingly, `θ₁^{a,b}[Ψ₁, P₁](g₁, h₁) = θ^{a,b}[Ψ, P](g, h)` with `Ψ₁(r) = Ψ(r ∘ (e′ × e))`,
`P₁` the renaming of `P` along `e′ × e` and `g₁`, `h₁` the relabellings of `g`, `h`, for linear
forms with `θ₁(f ⊠ vac) = θ(f)`. -/
theorem modKernel_reindexEquiv (θ₁ : W.spaceOfData (pairSigns s₂ s₁) →L[ℂ] ℂ)
    (hθ : ∀ f, θ₁ (W.boxProd (pairSigns_comp_sumEmpty_prodCongr e e' he he') f
      (W.dataVacuum (1 : Empty → ℤˣ))) = θ f)
    (hg : (g₁ : GL n₁ (InfiniteAdeleRing E) × GL n₁ 𝔸ᶠ[E]) =
      (e.reindexGL _ (g : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).1,
        e.reindexGL _ (g : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).2))
    (hh : (h₁ : GL n₂ (InfiniteAdeleRing E) × GL n₂ 𝔸ᶠ[E]) =
      (e'.reindexGL _ (h : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).1,
        e'.reindexGL _ (h : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).2))
    (Ψ : (n' × n → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
    (P : MvPolynomial (InfinitePlace E × n' × n) ℂ) :
    W.modKernel a b h₄ h₇ θ₁ h𝔪 (fun r ↦ Ψ (r ∘ e'.prodCongr e))
        (MvPolynomial.rename (Prod.map id (e'.prodCongr e)) P) (g₁, h₁) =
      W.modKernel a b h₄ h₇ θ h𝔪 Ψ P (g, h) := by
  rw [modKernel_apply, modKernel_apply, pairTheta_apply, pairTheta_apply,
    ← boxProd_modDatum_dataVacuum (he := he) (he' := he'),
    pairWeilRep_reindexEquiv_boxProd (he := he) (he' := he') (hg := hg) (hh := hh), hθ]

end WeilData

end TauCeti
