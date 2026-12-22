/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.Different
public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Data
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.BaseChange
import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Units
import TauCeti.NumberTheory.NumberField.CMField.Basic
import TauCeti.NumberTheory.NumberField.CMField.Different
import TauCeti.NumberTheory.NumberField.CMField.FinitePlace
import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Splitting.BaseChange
import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Splitting.Restriction
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.RingTheory.DedekindDomain.Different.Basic
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.IdealExtension
import TauCeti.RingTheory.Localization.FractionRing

/-!
# Weil data on a CM extension

Let `L / E` be an extension of CM fields, `Φ` a CM type of `E` and `Ψ` the CM type of `L` induced
by `Φ` (the embeddings of `L` whose restriction to `E` lies in `Φ`). Weil data `(j, α, υ)` of `E`
for `Φ` give Weil data of `L` for `Ψ` when the relative different `𝔇_{L/E}` has even order at
every finite place `u = conj u` of `L`, for instance when no such place divides it: keep `j`,
take the base change `υ ∘ N_{L/E}` of the splitting character
(`TauCeti.GlobalNumberFields.HeckeCharacter.IsSplitting.baseChange`), and replace the extension of
`α` to `L` by its product with a finite idele `β` such that `β (conj β)` generates the relative
inverse different `𝔇_{L/E}⁻¹`.

Such a `β` exists because `𝔇_{L/E}` is invariant under conjugation
(`TauCeti.NumberField.IsCMField.conjugateFractionalIdeal_dual_one`) and has even order at the
places fixed by conjugation: a conjugation-invariant fractional ideal of a CM field whose orders at
the places fixed by conjugation are even has the form `J (conj J)`, with `J` the fractional ideal of
a finite idele (`TauCeti.NumberField.IsCMField.exists_toFractionalIdeal_mul_star_eq`), which gives
`TauCeti.NumberField.IsCMField.exists_toFractionalIdeal_mul_star_eq_dual_one`. If a
place `u = conj u` divides `𝔇_{L/E}` to an odd power, the order at `u` of `j⁻¹ 𝔇_L⁻¹` is odd
while that of every `γ (conj γ)` is even, so no finite idele `γ` of `L` completes `j` to Weil
data: the hypothesis is necessary for keeping `j`.

## Main results

* `TauCeti.NumberField.IsCMField.exists_toFractionalIdeal_mul_star_eq_dual_one`: a finite idele
  `β` of `L` with `β (conj β)` generating `𝔇_{L/E}⁻¹`, when `𝔇_{L/E}` has even order at the places
  fixed by conjugation.
* `TauCeti.WeilData.baseChange`: the Weil data of `L` for the induced CM type built from Weil data
  of `E` and a finite idele `β` with `β (conj β)` generating `𝔇_{L/E}⁻¹`, with
  `TauCeti.WeilData.baseChange_j`, `TauCeti.WeilData.baseChange_α` and
  `TauCeti.WeilData.baseChange_upsilon`.
* `TauCeti.WeilData.nonempty_induced`: Weil data of `L` for the induced CM type exist when
  `𝔇_{L/E}` has even order at the places fixed by conjugation.

## Attribution

Ported from the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from lsernau/grh-lean), file `src/Lib/ClassField/Grunwald.lean`, declarations
`New.nonempty_weilData_of_not_dvd_differentIdeal`, `New.multiplicity_star_differentIdeal` and the
private `exists_idele_val_mul_star_eq_inv`, recast on Tau Ceti's `WeilData`, whose self-duality
is stated with fractional ideals, and through the relative inverse different and the tower formula
`FractionalIdeal.dual_eq_dual_mul_dual`, in place of the parity argument on absolute differents.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField NumberField.IsCMField
open TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing nonZeroDivisors

namespace TauCeti.NumberField.IsCMField

variable (E : Type*) {L : Type*} [Field E] [NumberField E] [IsCMField E] [Field L] [NumberField L]
  [IsCMField L] [Algebra E L]

/-- If the relative different of an extension `L / E` of CM fields has even order at every place
of `L` fixed by conjugation, some finite idele `β` of `L` has `β (conj β)` generating the relative
inverse different `𝔇_{L/E}⁻¹`. -/
theorem exists_toFractionalIdeal_mul_star_eq_dual_one
    (h : ∀ u : HeightOneSpectrum (𝓞 L), u.conjPlace = u →
      Even (FractionalIdeal.count L u (differentIdeal (𝓞 E) (𝓞 L) : FractionalIdeal (𝓞 L)⁰ L))) :
    ∃ β : 𝔸ᶠ[L]ˣ, (toFractionalIdeal (β * star β) : FractionalIdeal (𝓞 L)⁰ L) =
      FractionalIdeal.dual (𝓞 E) E 1 := by
  have hne : FractionalIdeal.dual (𝓞 E) E (1 : FractionalIdeal (𝓞 L)⁰ L) ≠ 0 :=
    FractionalIdeal.dual_ne_zero (𝓞 E) E one_ne_zero
  obtain ⟨β, hβ⟩ := exists_toFractionalIdeal_mul_star_eq (I := Units.mk0 _ hne)
    (conjugateFractionalIdeal_dual_one E) fun u hu ↦ by
      rw [Units.val_mk0, FractionalIdeal.count_dual_one_eq_neg_count_differentIdeal (𝓞 E) E]
      exact (h u hu).neg
  exact ⟨β, by rw [hβ, Units.val_mk0]⟩

end TauCeti.NumberField.IsCMField

namespace TauCeti.WeilData

variable {E L : Type} [Field E] [NumberField E] [IsCMField E] [Field L] [NumberField L]
  [IsCMField L] [Algebra E L] {Φ : CMType E} (W : WeilData Φ)

/-- **Weil data on a CM extension.** Let `L ⊇ E` be CM fields and `β` a finite idele of `L` such
that `β (conj β)` generates the relative inverse different `𝔇_{L/E}⁻¹`. Weil data `(j, α, υ)` of `E`
for `Φ` give Weil data of `L` for the CM type induced by `Φ`: the image of `j` in `L`, the
extension of `α` to `L` times `β`, and the base change `υ ∘ N_{L/E}` of `υ`. Such a `β` exists when
`𝔇_{L/E}` has even order at every finite place of `L` fixed by conjugation
(`TauCeti.NumberField.IsCMField.exists_toFractionalIdeal_mul_star_eq_dual_one`). -/
def baseChange (β : 𝔸ᶠ[L]ˣ)
    (hβ : (toFractionalIdeal (β * star β) : FractionalIdeal (𝓞 L)⁰ L) =
      FractionalIdeal.dual (𝓞 E) E 1) :
    WeilData (Φ.induced (algebraMap E L)) where
  j := algebraMap E L W.j
  star_j := by
    rw [star_eq_complexConj, complexConj_algebraMap, ← star_eq_complexConj, W.star_j, map_neg]
  im_embedding_j_pos φ hφ := W.im_embedding_j_pos _ (CMType.mem_induced.mp hφ)
  isIntegral_one_sub_inv_j_div_two := by
    simpa [map_ofNat] using map_isIntegral_int (algebraMap E L) W.isIntegral_one_sub_inv_j_div_two
  α := Units.map (finiteAdeleExtension (𝓞 E) E (𝓞 L) L : 𝔸ᶠ[E] →* 𝔸ᶠ[L]) W.α * β
  spanSingleton_mul_toFractionalIdeal := by
    set e : 𝔸ᶠ[E]ˣ →* 𝔸ᶠ[L]ˣ :=
      Units.map (finiteAdeleExtension (𝓞 E) E (𝓞 L) L : 𝔸ᶠ[E] →* 𝔸ᶠ[L])
    -- the extension of finite ideles commutes with conjugation
    have he : e W.α * star (e W.α) = e (W.α * star W.α) := by
      rw [map_mul, Units.ext_iff, Units.val_mul, Units.val_mul, Units.coe_star]
      simp only [e, Units.coe_map, MonoidHom.coe_ofClass, Units.coe_star, finiteAdeleExtension_star]
    have hsplit : toFractionalIdeal ((e W.α * β) * star (e W.α * β)) =
        toFractionalIdeal (e W.α * star (e W.α)) * toFractionalIdeal (β * star β) := by
      rw [← map_mul, star_mul]
      congr 1
      ac_rfl
    have hext := congrArg (FractionalIdeal.extendedHom L (𝓞 L))
      W.spanSingleton_mul_toFractionalIdeal
    rw [map_mul, FractionalIdeal.extendedHom_spanSingleton,
      TauCeti.IsFractionRing.map_eq_algebraMap] at hext
    have hα : (toFractionalIdeal (e W.α * star (e W.α)) : FractionalIdeal (𝓞 L)⁰ L) =
        FractionalIdeal.extendedHom L (𝓞 L)
          (toFractionalIdeal (W.α * star W.α) : FractionalIdeal (𝓞 E)⁰ E) := by
      rw [he, toFractionalIdeal_unitsMap_finiteAdeleExtension, Units.coe_map,
        RingHom.coe_toMonoidHom]
    rw [FractionalIdeal.dual_eq_dual_mul_dual ℤ ℚ E (𝓞 E) (𝓞 L) L, ← hext, hsplit, Units.val_mul,
      hα, hβ]
    ring
  υ := HeckeCharacter.baseChange L W.υ
  isSplitting := W.isSplitting.baseChange
  finiteComponent_eq_neg_one w hw ϖ hϖ :=
    W.isSplitting.baseChange.finiteComponent_apply_eq_neg_one hw
      (w.isUniformizer_iff_valued_eq_exp_neg_one.mp hϖ)

variable (β : 𝔸ᶠ[L]ˣ) (hβ : (toFractionalIdeal (β * star β) : FractionalIdeal (𝓞 L)⁰ L) =
  FractionalIdeal.dual (𝓞 E) E 1)

/-- The element `j` of the base change is the image of `j`. -/
@[simp]
theorem baseChange_j : (W.baseChange β hβ).j = algebraMap E L W.j := (rfl)

/-- The finite idele `α` of the base change is the extension of `α` times `β`. -/
@[simp]
theorem baseChange_α : (W.baseChange β hβ).α =
    Units.map (finiteAdeleExtension (𝓞 E) E (𝓞 L) L : 𝔸ᶠ[E] →* 𝔸ᶠ[L]) W.α * β := (rfl)

/-- The splitting character of the base change is `υ ∘ N_{L/E}`. -/
@[simp]
theorem baseChange_upsilon : (W.baseChange β hβ).υ = HeckeCharacter.baseChange L W.υ := (rfl)

include W in
/-- **Weil data on a CM extension exist.** If the relative different `𝔇_{L/E}` has even order at
every finite place of `L` fixed by conjugation, Weil data of `E` for `Φ` give Weil data of `L` for
the induced CM type. -/
theorem nonempty_induced
    (h : ∀ u : HeightOneSpectrum (𝓞 L), u.conjPlace = u →
      Even (FractionalIdeal.count L u (differentIdeal (𝓞 E) (𝓞 L) : FractionalIdeal (𝓞 L)⁰ L))) :
    Nonempty (WeilData (Φ.induced (algebraMap E L))) :=
  have ⟨β, hβ⟩ := NumberField.IsCMField.exists_toFractionalIdeal_mul_star_eq_dual_one E h
  ⟨W.baseChange β hβ⟩

end TauCeti.WeilData
