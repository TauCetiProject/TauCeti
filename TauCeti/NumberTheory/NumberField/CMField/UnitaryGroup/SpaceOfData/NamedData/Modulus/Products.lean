/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.NamedData.Modulus
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.NamedData.Products

/-!
# Products of data modulo an ideal

Let `E` be a CM field with Weil data, `𝔪` a conjugation-free modulus with residues
`R_𝔪 = Ô / 𝔪 Ô`, and `e : ι₁ ⊕ ι₂ ≃ ι` a splitting of the coordinates compatible with the signs.
The product of data (`TauCeti.WeilData.boxProd`) of the data modulo `𝔪`
(`TauCeti.WeilData.modDatum`) of `(Ψ₁, v₁)` and `(Ψ₂, v₂)` is the datum modulo `𝔪` of the function
`r ↦ Ψ₁(r₁) Ψ₂(r₂)` on `R_𝔪^ι`, where `r₁`, `r₂` are the parts of `r` along `e`, and of the external
product of the Fock vectors `v₁` and `v₂`. For the Fock vectors of polynomials `P₁`, `P₂` the
external product is the Fock vector of `P₁ P₂`, with the variables of each factor renamed along `e`.

The datum modulo `𝔪` of the constant function `1` is the real insertion of the Fock vector into the
vacuum. So the vacuum is a datum modulo every `𝔪`, and the product of a datum modulo `𝔪` with the
vacuum is again one.

## Main results

* `TauCeti.WeilData.boxProd_modDatum`, `TauCeti.WeilData.boxProd_modDatum_polyVector`: products of
  data modulo `𝔪`.
* `TauCeti.WeilData.modDatum_one_left`: the datum modulo `𝔪` of the constant function `1`.

## Attribution

Ported from `New.boxProd_integrated_schrodingerOp_liftFn` in `src/Lib/Weil/DualPair/KernelLaws.lean`
of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean). There the Fock vectors are those of
polynomials; here they are arbitrary.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField
open TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing

namespace TauCeti.WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {ι ι₁ ι₂ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂]
  [DecidableEq ι₂] {ε : ι → ℤˣ} {ε₁ : ι₁ → ℤˣ} {ε₂ : ι₂ → ℤˣ} {e : ι₁ ⊕ ι₂ ≃ ι}
  [DecidableEq (InfinitePlace E)] {𝔪 : Modulus E} (h𝔪 : 𝔪.IsConjFree)

/-- The datum modulo `𝔪` of the constant function `1` and a Fock vector `v` is the real insertion of
`v` into the vacuum. -/
@[simp]
theorem modDatum_one_left (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) ε)) :
    W.modDatum h𝔪 (1 : (ι → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ) v =
      W.realIntegrated ε v (W.dataVacuum ε) := by
  have hc := h𝔪.indicatorOne_support_mul_star_eq_zero
  -- The lift of `1` is the indicator of the box, which names the vacuum projection above `𝔪`.
  have h : (integralBox (K := E) (ι := ι) (𝔪.support : Set (HeightOneSpectrum (𝓞 E))) :
      Set (ι → 𝔸ᶠ[E])).indicator (fun _ ↦ (1 : ℂ)) ∈
        LinearMap.range (W.schrodingerCombination 𝔪.support) := by
    simpa only [OpenAddSubgroup.coe_toAddSubgroup] using
      W.mem_range_schrodingerCombination hc (isSchwartzBruhatAbove_integralBox (K := E) (ι := ι) _)
  have h₁ : W.schrodingerOp ε hc (W.integralBoxResidueLiftRange hc 𝔪.finitePart_ne_bot 1) =
      W.projOn ε 𝔪.support := by
    rw [← W.schrodingerOp_indicator hc h]
    congr 1
    exact Subtype.ext ((W.coe_integralBoxResidueLiftRange hc 𝔪.finitePart_ne_bot 1).trans
      (integralBoxResidueLift_one _ _))
  rw [modDatum_def, h₁, projOn_dataVacuum]

variable (hε : ε ∘ e = Sum.elim ε₁ ε₂)
  (Ψ₁ : (ι₁ → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
  (Ψ₂ : (ι₂ → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)

/-- **Products of data modulo `𝔪`.** Along a splitting `e : ι₁ ⊕ ι₂ ≃ ι` compatible with the signs,
the product of the data modulo `𝔪` of `(Ψ₁, v₁)` and `(Ψ₂, v₂)` is the datum modulo `𝔪` of
`r ↦ Ψ₁(r₁) Ψ₂(r₂)` and the external product of the Fock vectors `v₁` and `v₂`, where `r₁`, `r₂` are
the parts of `r` along `e`. -/
theorem boxProd_modDatum (v₁ : Fock.FockSpace (Fock.blockSign (InfinitePlace E) ε₁))
    (v₂ : Fock.FockSpace (Fock.blockSign (InfinitePlace E) ε₂)) :
    W.boxProd hε (W.modDatum h𝔪 Ψ₁ v₁) (W.modDatum h𝔪 Ψ₂ v₂) =
      W.modDatum h𝔪 (fun r ↦ Ψ₁ (r ∘ e ∘ Sum.inl) * Ψ₂ (r ∘ e ∘ Sum.inr))
        (Fock.boxProd (Fock.blockSign_comp_blockSplitEquiv _ hε) v₁ v₂) := by
  rw [modDatum_eq_realIntegrated, modDatum_eq_realIntegrated, modDatum_eq_realIntegrated,
    boxProd_realIntegrated, boxProd_schrodingerOp _ _ _ _ _
      ⟨_, W.mem_range_schrodingerCombination h𝔪.indicatorOne_support_mul_star_eq_zero
        (isSchwartzBruhatAbove_integralBoxResidueLift _ 𝔪.finitePart_ne_bot _)⟩
      (fun x ↦ integralBoxResidueLift_mul_comp e _ _ Ψ₁ Ψ₂ x), boxProd_dataVacuum]

/-- **Products of data modulo `𝔪` of polynomials.** Along a splitting `e : ι₁ ⊕ ι₂ ≃ ι` compatible
with the signs, the product of the data modulo `𝔪` of `(Ψ₁, P₁)` and `(Ψ₂, P₂)` is the datum modulo
`𝔪` of `r ↦ Ψ₁(r₁) Ψ₂(r₂)` and of `P₁ P₂`, the variables of `P₁` and `P₂` being renamed along
`e`. -/
theorem boxProd_modDatum_polyVector (P₁ : MvPolynomial (InfinitePlace E × ι₁) ℂ)
    (P₂ : MvPolynomial (InfinitePlace E × ι₂) ℂ) :
    W.boxProd hε (W.modDatum h𝔪 Ψ₁ (Fock.polyVector _ P₁))
        (W.modDatum h𝔪 Ψ₂ (Fock.polyVector _ P₂)) =
      W.modDatum (ε := ε) h𝔪 (fun r ↦ Ψ₁ (r ∘ e ∘ Sum.inl) * Ψ₂ (r ∘ e ∘ Sum.inr))
        (Fock.polyVector _ (MvPolynomial.rename (Prod.map id (e ∘ Sum.inl)) P₁ *
          MvPolynomial.rename (Prod.map id (e ∘ Sum.inr)) P₂)) := by
  rw [boxProd_modDatum, Fock.boxProd_polyVector]
  -- The splitting of the real coordinates induced by `e` renames only the coordinate index.
  have h₁ : ⇑(Fock.blockSplitEquiv (InfinitePlace E) e) ∘ Sum.inl = Prod.map id (e ∘ Sum.inl) :=
    funext fun p ↦ Fock.blockSplitEquiv_inl _ e p
  have h₂ : ⇑(Fock.blockSplitEquiv (InfinitePlace E) e) ∘ Sum.inr = Prod.map id (e ∘ Sum.inr) :=
    funext fun p ↦ Fock.blockSplitEquiv_inr _ e p
  rw [h₁, h₂]

end TauCeti.WeilData
