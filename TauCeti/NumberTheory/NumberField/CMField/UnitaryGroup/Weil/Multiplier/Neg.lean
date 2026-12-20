/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Determinant
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Multiplier
import TauCeti.Analysis.HeisenbergModel.Fock.NegBlock

/-!
# The adelic multiplier under negation of the signs

Let `E` be a CM field with a CM type `Φ` and Weil data `(j, α, υ)`, and let `s` be signs on a
finite set `ι`. The groups `G(s)` and `G(-s)` have the same elements
(`TauCeti.adelicUnitaryGroup_neg`); write `g⁻ ∈ G(-s)` for `g ∈ G(s)`
(`TauCeti.adelicUnitaryGroup.negEquiv`). Then the adelic
multiplier of `g⁻` is the conjugate of that of `g`, twisted by the splitting character at the
determinant: `conj Δ(g⁻) = υ(det g) Δ(g)`.

At an infinite place `w`, the Fock multiplier of `g⁻` is the conjugate determinant of the block
`g₊₊` of sign `+1`, which is `det g_w · conj (det g₋₋)` by Jacobi's identity
(`TauCeti.Fock.det_negBlock_neg`). At the finite places the multiplier is kept and
`conj Δ_f(g) = υ_f(det g) Δ_f(g)` (`TauCeti.WeilData.finitePart_upsilon_det_mul_finMultiplier`).
The infinite factors `det g_w` have modulus one, so their product with `υ_f(det g)` is
`υ(det g)`.

## Main results

* `TauCeti.WeilData.conj_weilMultiplier_of_eq_neg`: `conj Δ(g′) = υ(det g) Δ(g)` for `g ∈ G(s)`
  and `g′ ∈ G(t)` with `t = -s` and the same matrices.
* `TauCeti.WeilData.conj_weilMultiplier_negEquiv`: `conj Δ(g⁻) = υ(det g) Δ(g)`.

## Attribution

Adapted from `New.conj_weilMultiplier_of_eq_neg` in `grh/src/Lib/Weil/DualPair/FiniteAction.lean`
of https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`
(Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open IsDedekindDomain Matrix NumberField
open scoped NumberField.AdeleRing ComplexConjugate

namespace TauCeti.WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {Φ : CMType E} (W : WeilData Φ) {s : ι → ℤˣ}

/-- **The multiplier under negation of the signs**: for `g ∈ G(s)`, `conj Δ(g⁻) = υ(det g) Δ(g)`,
where `g⁻ ∈ G(-s)` has the matrices of `g`. -/
theorem conj_weilMultiplier_negEquiv (g : adelicUnitaryGroup E s) :
    conj (W.weilMultiplier (adelicUnitaryGroup.negEquiv E s g)) =
      (W.υ (adelicUnitaryGroup.det E s g : IdeleGroup (𝓞 E) E) : ℂ) * W.weilMultiplier g := by
  set gi := adelicUnitaryGroup.infinitePart E s g
  -- At `w`, the component of `g⁻` read through `Φ_w` is that of `g`, as an element of `U(s)`.
  have hu (w : InfinitePlace E) : ((Φ.unitaryAt w (-s)
      (adelicUnitaryGroup.infinitePart E (-s) (adelicUnitaryGroup.negEquiv E s g)) : GL ι ℂ) :
        Matrix ι ι ℂ) =
          ((Fock.signMatrixEquiv s (Φ.unitaryAt w s gi) : GL ι ℂ) : Matrix ι ι ℂ) := by
    simp only [gi, CMType.coe_unitaryAt, adelicUnitaryGroup.coe_infinitePart,
      adelicUnitaryGroup.coe_negEquiv, Fock.coe_signMatrixEquiv]
  -- At `w`, the phase of `det g` is `det (Φ_w g_w)`, which has modulus one.
  have hdet (w : InfinitePlace E) : Φ.completionEmbedding w (w.ideleInfiniteCoord
      (IdeleGroup.ofInfiniteIdele (𝓞 E) E
        (GeneralLinearGroup.det (g : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).1))) =
          ((Φ.unitaryAt w s gi : GL ι ℂ) : Matrix ι ι ℂ).det := by
    simp only [gi, InfinitePlace.coe_ideleInfiniteCoord, IdeleGroup.coe_ofInfiniteIdele,
      ← CMType.infiniteAdeleToComplex_apply, GeneralLinearGroup.val_det_apply, RingHom.map_det,
      RingHom.mapMatrix_apply, CMType.coe_unitaryAt, adelicUnitaryGroup.coe_infinitePart]
  -- `υ(det g)` is the product of the phases `det (Φ_w g_w)` and of `υ_f(det g_f)`.
  have hυ : (W.υ (adelicUnitaryGroup.det E s g : IdeleGroup (𝓞 E) E) : ℂ) =
      (∏ w : InfinitePlace E, ((Φ.unitaryAt w s gi : GL ι ℂ) : Matrix ι ι ℂ).det) *
        W.υ.finitePart
          (GeneralLinearGroup.det (g : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).2) := by
    rw [adelicUnitaryGroup.coe_det, QuotientGroup.mk_mul, map_mul, Units.val_mul,
      W.isSplitting.apply_of_mem_integralUnits _
      (by rw [IdeleGroup.toFiniteIdele_ofInfiniteIdele]; exact one_mem _),
      CMType.coe_idelePhase_apply, GlobalNumberFields.HeckeCharacter.finitePart_apply]
    refine congrArg (· * _) (Finset.prod_congr rfl fun w _ ↦ ?_)
    rw [← Φ.norm_completionEmbedding, hdet, ← Fock.coe_signMatrixEquiv s,
      norm_det_eq_one_of_mem_unitaryGroupOf Fock.isUnit_signMatrix
        (Fock.signMatrixEquiv s (Φ.unitaryAt w s gi)).property, Complex.ofReal_one, div_one]
  -- The finite multiplier of `g⁻` is that of `g`, and `conj Δ_f(g) = υ_f(det g) Δ_f(g)`.
  have hfin : conj (W.finMultiplier
      (adelicUnitaryGroup.finitePart E (-s) (adelicUnitaryGroup.negEquiv E s g) : GL ι 𝔸ᶠ[E])) =
        W.υ.finitePart (GeneralLinearGroup.det (g : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).2) *
          W.finMultiplier (g : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).2 := by
    rw [adelicUnitaryGroup.coe_finitePart, adelicUnitaryGroup.coe_negEquiv]
    exact (W.finitePart_upsilon_det_mul_finMultiplier g.property.2).symm
  -- At `w`, the conjugate Fock multiplier of `g⁻` is `det (Φ_w g_w)` times that of `g`, by
  -- Jacobi's identity.
  have hinf (w : InfinitePlace E) : conj (conj (Fock.negBlock (-s) ((Φ.unitaryAt w (-s)
      (adelicUnitaryGroup.infinitePart E (-s) (adelicUnitaryGroup.negEquiv E s g)) : GL ι ℂ) :
        Matrix ι ι ℂ)).det) = ((Φ.unitaryAt w s gi : GL ι ℂ) : Matrix ι ι ℂ).det *
          conj (Fock.negBlock s ((Φ.unitaryAt w s gi : GL ι ℂ) : Matrix ι ι ℂ)).det := by
    rw [Complex.conj_conj, hu, Fock.det_negBlock_neg, Fock.coe_signMatrixEquiv]
  rw [weilMultiplier_def, weilMultiplier_def, map_mul, map_prod, hfin, hυ,
    Finset.prod_congr rfl fun w _ ↦ hinf w, Finset.prod_mul_distrib,
    adelicUnitaryGroup.coe_finitePart]
  ring

/-- **The multiplier under negation of the signs**, for `g ∈ G(s)` and `g′ ∈ G(t)` with `t = -s`
and the same matrices: `conj Δ(g′) = υ(det g) Δ(g)`. -/
theorem conj_weilMultiplier_of_eq_neg {t : ι → ℤˣ} (hst : t = -s) {g : adelicUnitaryGroup E s}
    {g' : adelicUnitaryGroup E t}
    (hg : (g' : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]) = g) :
    conj (W.weilMultiplier g') =
      (W.υ (adelicUnitaryGroup.det E s g : IdeleGroup (𝓞 E) E) : ℂ) * W.weilMultiplier g := by
  subst hst
  obtain rfl : g' = adelicUnitaryGroup.negEquiv E s g :=
    Subtype.ext (hg.trans (adelicUnitaryGroup.coe_negEquiv g).symm)
  exact W.conj_weilMultiplier_negEquiv g

end TauCeti.WeilData
