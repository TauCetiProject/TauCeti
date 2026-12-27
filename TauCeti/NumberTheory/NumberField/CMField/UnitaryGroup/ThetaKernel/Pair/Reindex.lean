/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum.Hom
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ThetaFunctional
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.NamedData.Modulus.Products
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
* `TauCeti.WeilData.exists_norm_eq_one_modKernel_reindexEquiv`: the same for theta functionals of
  reindexed spaces, up to a constant of modulus one.

## Attribution

Adapted from `New.modKernel_reindex` in `grh/src/Lib/Weil/DualPair/KernelLaws.lean` of grh-lean
(https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207,
Apache 2.0, Copyright 2026 Anthropic, PBC), which also splits off the zero space.
-/

public noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing MeasureTheory NumberField Matrix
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
  -- Pointwise: on `(j, i)` both sides are `s' j * s i`, by `e.symm (e i) = i`.
  funext x
  rcases x with ⟨j, i⟩ | ⟨⟨⟩⟩
  simp [Equiv.prodCongr_apply]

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
  -- The vacuum of the empty coordinates is the datum modulo `𝔪` of the constants `1` and `1`.
  have h₀ : W.dataVacuum (1 : Empty → ℤˣ) = W.modDatum h𝔪 1 (Fock.polyVector _ 1) := by
    rw [modDatum_one_left, Fock.polyVector_one, ← projReal_apply, projReal_dataVacuum]
  -- The first part of the splitting is the relabelling along `e′ × e`.
  have hσ : ⇑((Equiv.sumEmpty (n' × n) Empty).trans (e'.prodCongr e)) ∘ Sum.inl =
      e'.prodCongr e := funext fun p ↦ by simp
  rw [h₀, boxProd_modDatum_polyVector, hσ]
  simp only [Pi.one_apply, map_one, mul_one]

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

/-- **Relabelling the kernel for theta functionals**: if the frames of `S₁` and `T₁` are those of
`S` and `T` reindexed along `e : n ≃ n₁` and `e' : n' ≃ n₂`, then for theta functionals `θ₁` of
`Hom(S₁, T₁)` and `θ` of `Hom(S, T)` there is a constant `c` of modulus one such that
`θ₁^{a,b}[Ψ₁, P₁](g₁, h₁) = c · θ^{a,b}[Ψ, P](g, h)` for all characters, all `𝔪`, `Ψ`, `P` and
relabelled points. -/
theorem exists_norm_eq_one_modKernel_reindexEquiv {S : FramedHermitianSpace E s}
    {T : FramedHermitianSpace E s'} {S₁ : FramedHermitianSpace E s₁}
    {T₁ : FramedHermitianSpace E s₂}
    (hS : S₁.frame = (S.reindex e).frame) (hT : T₁.frame = (T.reindex e').frame)
    {ν : Measure (((n' × n → InfiniteAdeleRing E) × (n' × n → 𝔸ᶠ[E])) ⧸
      (S.hom T).rationalVectors.range)} [IsProbabilityMeasure ν] [ν.IsAddRightInvariant]
    {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ}
    (hθ : ReproducingModel.IsThetaFunctional (S.hom T).rationalVectors ν θ)
    {ν₁ : Measure (((n₂ × n₁ → InfiniteAdeleRing E) × (n₂ × n₁ → 𝔸ᶠ[E])) ⧸
      (S₁.hom T₁).rationalVectors.range)} [IsProbabilityMeasure ν₁] [ν₁.IsAddRightInvariant]
    {θ₁ : W.spaceOfData (pairSigns s₂ s₁) →L[ℂ] ℂ}
    (hθ₁ : ReproducingModel.IsThetaFunctional (S₁.hom T₁).rationalVectors ν₁ θ₁) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ (a b : normOneAutomorphicCharacters E) (𝔪 : Modulus E)
      (h𝔪 : 𝔪.IsConjFree)
      (Ψ : (n' × n → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
      (P : MvPolynomial (InfinitePlace E × n' × n) ℂ) (g : adelicUnitaryGroup E s)
      (h : adelicUnitaryGroup E s') (g₁ : adelicUnitaryGroup E s₁)
      (h₁ : adelicUnitaryGroup E s₂),
      (g₁ : GL n₁ (InfiniteAdeleRing E) × GL n₁ 𝔸ᶠ[E]) =
        (e.reindexGL _ (g : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).1,
          e.reindexGL _ (g : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).2) →
      (h₁ : GL n₂ (InfiniteAdeleRing E) × GL n₂ 𝔸ᶠ[E]) =
        (e'.reindexGL _ (h : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).1,
          e'.reindexGL _ (h : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).2) →
      W.modKernel a b h₄ h₇ θ₁ h𝔪 (fun r ↦ Ψ (r ∘ e'.prodCongr e))
          (MvPolynomial.rename (Prod.map id (e'.prodCongr e)) P) (g₁, h₁) =
        c * W.modKernel a b h₄ h₇ θ h𝔪 Ψ P (g, h) := by
  have hhe : s ∘ e.symm = s₁ := (FramedHermitianSpace.signs_eq_of_frame_eq hS).symm
  have hhe' : s' ∘ e'.symm = s₂ := (FramedHermitianSpace.signs_eq_of_frame_eq hT).symm
  obtain ⟨ν₀, θ₀, _, _, hθ₀⟩ :=
    W.exists_isProbabilityMeasure_isThetaFunctional (FramedHermitianSpace.standard E Empty)
  have hframe : (S₁.hom T₁).frame =
      (((S.hom T).sum (FramedHermitianSpace.standard E Empty)).reindex
        ((Equiv.sumEmpty (n' × n) Empty).trans (e'.prodCongr e))).frame := by
    apply Prod.ext <;> apply Units.ext <;> ext i j <;>
      simp [FramedHermitianSpace.frame_hom, hS, hT, FramedHermitianSpace.frame_reindex,
        FramedHermitianSpace.frame_sum, FramedHermitianSpace.frame_standard,
        GeneralLinearGroup.inverseTranspose_reindexGL, GeneralLinearGroup.coe_kroneckerHom,
        Equiv.coe_reindexGL, coe_fromBlocksGL]
  obtain ⟨c₀, hc₀, hbox⟩ := hθ₁.exists_norm_eq_one_apply_boxProd_of_blocks
    (pairSigns_comp_sumEmpty_prodCongr e e' hhe hhe') hframe hθ hθ₀
  refine ⟨c₀ * θ₀ (W.dataVacuum (1 : Empty → ℤˣ)), ?_,
    fun a b 𝔪 h𝔪 Ψ P g h g₁ h₁ hg hh ↦ ?_⟩
  · rw [norm_mul, hc₀, one_mul, dataVacuum_eq, hθ₀.norm_apply_vacuum]
  · have hθ_eq : ∀ f, θ₁ (W.boxProd (pairSigns_comp_sumEmpty_prodCongr e e' hhe hhe') f
        (W.dataVacuum (1 : Empty → ℤˣ))) = ((c₀ * θ₀ (W.dataVacuum 1)) • θ) f := fun f ↦ by
      rw [hbox]
      simp [smul_eq_mul]
      ring
    rw [W.modKernel_reindexEquiv e e' hhe hhe' a b h₄ h₇ h𝔪 ((c₀ * θ₀ (W.dataVacuum 1)) • θ) θ₁
      hθ_eq hg hh Ψ P, modKernel_apply, pairTheta_apply, ← pairTheta_apply, ← modKernel_apply]
    simp [modKernel_apply, pairTheta_apply, smul_eq_mul]

end WeilData

end TauCeti
