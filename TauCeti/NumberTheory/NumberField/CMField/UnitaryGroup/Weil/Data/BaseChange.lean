/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.Different
public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
public import TauCeti.NumberTheory.NumberField.CMField.FractionalIdeal
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Data
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.BaseChange
import TauCeti.NumberTheory.NumberField.CMField.Basic
import TauCeti.NumberTheory.NumberField.CMField.FinitePlace
import TauCeti.NumberTheory.NumberField.CMField.Trace
import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Splitting.BaseChange
import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Splitting.Restriction
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.RingTheory.DedekindDomain.Factorization
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.IdealExtension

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
places fixed by conjugation. In general, a conjugation-invariant fractional ideal of a CM field
whose orders at the places fixed by conjugation are even has the form `J (conj J)`, with `J` the
fractional ideal of a finite idele
(`TauCeti.NumberField.IsCMField.exists_toFractionalIdeal_mul_star_eq`): split each pair
`{w, conj w}` of conjugate places by a well-ordering, and halve the order at a fixed place. If a
place `u = conj u` divides `𝔇_{L/E}` to an odd power, the order at `u` of `j⁻¹ 𝔇_L⁻¹` is odd
while that of every `γ (conj γ)` is even, so no finite idele `γ` of `L` completes `j` to Weil
data: the hypothesis is necessary for keeping `j`.

## Main results

* `TauCeti.NumberField.IsCMField.exists_toFractionalIdeal_mul_star_eq`: a conjugation-invariant
  invertible fractional ideal with even orders at the places fixed by conjugation is the fractional
  ideal of `β (conj β)` for a finite idele `β`.
* `TauCeti.NumberField.IsCMField.conjugateFractionalIdeal_dual_one`: the relative inverse different
  of an extension of CM fields is invariant under conjugation.
* `TauCeti.WeilData.baseChange`: the Weil data of `L` for the induced CM type, with
  `TauCeti.WeilData.baseChange_j` and `TauCeti.WeilData.baseChange_υ`.

## Attribution

Ported from the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from lsernau/grh-lean), file `src/Lib/ClassField/Grunwald.lean`, declarations
`New.nonempty_weilData_of_not_dvd_differentIdeal`, `New.multiplicity_star_differentIdeal` and the
private `exists_idele_val_mul_star_eq_inv`, recast on Tau Ceti's `WeilData`, whose self-duality
is stated with fractional ideals, and through the relative different in place of the tower formula
for absolute differents.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField NumberField.IsCMField
open TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing nonZeroDivisors

namespace TauCeti.NumberField.IsCMField

variable {L : Type*} [Field L] [NumberField L] [IsCMField L]

/-- **Fractional ideals of the form `J (conj J)`.** In a CM field, an invertible fractional ideal
`I` with `conj I = I` whose orders at the places fixed by conjugation are even is the fractional
ideal of `β (conj β)` for some finite idele `β`. -/
theorem exists_toFractionalIdeal_mul_star_eq {I : (FractionalIdeal (𝓞 L)⁰ L)ˣ}
    (hI : conjugateFractionalIdeal L (I : FractionalIdeal (𝓞 L)⁰ L) = I)
    (heven : ∀ w : HeightOneSpectrum (𝓞 L), w.conjPlace = w →
      Even (FractionalIdeal.count L w (I : FractionalIdeal (𝓞 L)⁰ L))) :
    ∃ β : 𝔸ᶠ[L]ˣ, toFractionalIdeal (β * star β) = I := by
  classical
  obtain ⟨a, rfl⟩ := toFractionalIdeal_surjective I
  -- the orders of `a` are invariant under conjugation of the place
  have hconj (w : HeightOneSpectrum (𝓞 L)) : adicOrd a w.conjPlace = adicOrd a w := by
    rw [← adicOrd_star, ← count_coe_toFractionalIdeal, toFractionalIdeal_star, hI,
      count_coe_toFractionalIdeal]
  -- the orders of `β`: half the order of `a` at a fixed place, the order of `a` at the first place
  -- of each pair `{w, conj w}` for a well-ordering, and `0` at the second
  let n (w : HeightOneSpectrum (𝓞 L)) : ℤ :=
    if w.conjPlace = w then adicOrd a w / 2
    else if WellOrderingRel w w.conjPlace then adicOrd a w else 0
  have hn : n.support.Finite := by
    refine (Filter.eventually_cofinite.mp (eventually_adicOrd_eq_zero a)).subset fun w hw h0 ↦ hw ?_
    simp only [n, h0, Int.zero_ediv, ite_self]
  obtain ⟨β, hβ⟩ := exists_forall_adicOrd_eq (K := L) hn
  refine ⟨β, FractionalIdeal.units_ext_count fun w ↦ ?_⟩
  rw [count_coe_toFractionalIdeal, count_coe_toFractionalIdeal, adicOrd_mul, adicOrd_star, hβ,
    hβ]
  by_cases hw : w.conjPlace = w
  · obtain ⟨k, hk⟩ := heven w hw
    rw [count_coe_toFractionalIdeal] at hk
    simp only [n, hw, ↓reduceIte]
    omega
  · simp only [n, hw, HeightOneSpectrum.conjPlace_conjPlace, hconj, Ne.symm hw, ↓reduceIte]
    rcases trichotomous_of WellOrderingRel w w.conjPlace with hr | heq | hr
    · simp only [hr, asymm hr, ↓reduceIte, add_zero]
    · exact absurd heq.symm hw
    · simp only [hr, asymm hr, ↓reduceIte, zero_add]

variable (E : Type*) [Field E] [NumberField E] [IsCMField E] [Algebra E L]

/-- **The relative inverse different of an extension of CM fields is invariant under
conjugation.** -/
@[simp]
theorem conjugateFractionalIdeal_dual_one :
    conjugateFractionalIdeal L (FractionalIdeal.dual (𝓞 E) E (1 : FractionalIdeal (𝓞 L)⁰ L)) =
      FractionalIdeal.dual (𝓞 E) E 1 := by
  -- conjugation maps the dual into itself; it is an involution
  have key (x : L) (hx : x ∈ FractionalIdeal.dual (𝓞 E) E (1 : FractionalIdeal (𝓞 L)⁰ L)) :
      complexConj L x ∈ FractionalIdeal.dual (𝓞 E) E (1 : FractionalIdeal (𝓞 L)⁰ L) := by
    rw [FractionalIdeal.mem_dual one_ne_zero] at hx ⊢
    intro y hy
    obtain ⟨b, rfl⟩ := (FractionalIdeal.mem_one_iff _).mp hy
    have hb : complexConj L (algebraMap (𝓞 L) L b) =
        algebraMap (𝓞 L) L (ringOfIntegersComplexConj L b) := by
      rw [← RingOfIntegers.coe_eq_algebraMap, ← RingOfIntegers.coe_eq_algebraMap,
        coe_ringOfIntegersComplexConj]
    obtain ⟨r, hr⟩ := RingHom.mem_range.mp (hx (complexConj L (algebraMap (𝓞 L) L b))
      (by rw [hb]; exact FractionalIdeal.coe_mem_one _ _))
    have hr' : complexConj E (algebraMap (𝓞 E) E r) =
        algebraMap (𝓞 E) E (ringOfIntegersComplexConj E r) := by
      rw [← RingOfIntegers.coe_eq_algebraMap, ← RingOfIntegers.coe_eq_algebraMap,
        coe_ringOfIntegersComplexConj]
    refine RingHom.mem_range.mpr ⟨ringOfIntegersComplexConj E r, ?_⟩
    rw [← hr', hr, Algebra.traceForm_apply, Algebra.traceForm_apply, ← trace_complexConj, map_mul,
      complexConj_apply_apply]
  ext x
  rw [mem_conjugateFractionalIdeal_iff]
  exact ⟨fun h ↦ by simpa using key _ h, key x⟩

end TauCeti.NumberField.IsCMField

namespace TauCeti.WeilData

variable {E L : Type} [Field E] [NumberField E] [IsCMField E] [Field L] [NumberField L]
  [IsCMField L] [Algebra E L] {Φ : CMType E} (W : WeilData Φ)

/-- If the relative different has even order at every place of `L` fixed by conjugation, some
finite idele `β` of `L` has `β (conj β)` generating the relative inverse different `𝔇_{L/E}⁻¹`.
-/
theorem exists_toFractionalIdeal_mul_star_eq_dual_one
    (h : ∀ u : HeightOneSpectrum (𝓞 L), u.conjPlace = u →
      Even (FractionalIdeal.count L u (differentIdeal (𝓞 E) (𝓞 L) : FractionalIdeal (𝓞 L)⁰ L))) :
    ∃ β : 𝔸ᶠ[L]ˣ, (toFractionalIdeal (β * star β) : FractionalIdeal (𝓞 L)⁰ L) =
      FractionalIdeal.dual (𝓞 E) E 1 := by
  have hne : FractionalIdeal.dual (𝓞 E) E (1 : FractionalIdeal (𝓞 L)⁰ L) ≠ 0 :=
    FractionalIdeal.dual_ne_zero (𝓞 E) E one_ne_zero
  obtain ⟨β, hβ⟩ := NumberField.IsCMField.exists_toFractionalIdeal_mul_star_eq
    (I := Units.mk0 _ hne) (NumberField.IsCMField.conjugateFractionalIdeal_dual_one E) fun u hu ↦ by
      rw [Units.val_mk0, ← inv_inv (FractionalIdeal.dual (𝓞 E) E 1),
        ← coeIdeal_differentIdeal (𝓞 E) E, FractionalIdeal.count_inv]
      exact (h u hu).neg
  exact ⟨β, by rw [hβ, Units.val_mk0]⟩

/-- **Weil data on a CM extension.** Let `L ⊇ E` be CM fields such that the relative different
`𝔇_{L/E}` has even order at every finite place `u` of `L` with `conj u = u` (for instance, no
such place divides `𝔇_{L/E}`). Weil data `(j, α, υ)` of `E` for `Φ` give Weil data of `L` for the
CM type induced by `Φ`: the image of `j` in `L`, the base change `υ ∘ N_{L/E}` of `υ`, and the
extension of `α` to `L` times a finite idele `β` for which `β (conj β)` generates `𝔇_{L/E}⁻¹`. -/
def baseChange (h : ∀ u : HeightOneSpectrum (𝓞 L), u.conjPlace = u →
    Even (FractionalIdeal.count L u (differentIdeal (𝓞 E) (𝓞 L) : FractionalIdeal (𝓞 L)⁰ L))) :
    WeilData (Φ.induced (algebraMap E L)) where
  j := algebraMap E L W.j
  star_j := by
    rw [star_eq_complexConj, complexConj_algebraMap, ← star_eq_complexConj, W.star_j, map_neg]
  im_embedding_j_pos φ hφ := W.im_embedding_j_pos _ (CMType.mem_induced.mp hφ)
  isIntegral_one_sub_inv_j_div_two := by
    simpa [map_ofNat] using map_isIntegral_int (algebraMap E L) W.isIntegral_one_sub_inv_j_div_two
  α := Units.map (finiteAdeleExtension (𝓞 E) E (𝓞 L) L : 𝔸ᶠ[E] →* 𝔸ᶠ[L]) W.α *
    (exists_toFractionalIdeal_mul_star_eq_dual_one (E := E) h).choose
  spanSingleton_mul_toFractionalIdeal := by
    have hβ := (exists_toFractionalIdeal_mul_star_eq_dual_one (E := E) h).choose_spec
    set β := (exists_toFractionalIdeal_mul_star_eq_dual_one (E := E) h).choose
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
    -- the map of fraction fields induced by `𝓞 E → 𝓞 L` is `algebraMap E L`
    have hmap : IsFractionRing.map (FaithfulSMul.algebraMap_injective (𝓞 E) (𝓞 L)) =
        algebraMap E L :=
      IsLocalization.ringHom_ext (𝓞 E)⁰ <| RingHom.ext fun a ↦ by
        simp [IsFractionRing.map, ← IsScalarTower.algebraMap_apply]
    have hext := congrArg (FractionalIdeal.extendedHom L (𝓞 L))
      W.spanSingleton_mul_toFractionalIdeal
    rw [map_mul, FractionalIdeal.extendedHom_spanSingleton, hmap] at hext
    have hα : (toFractionalIdeal (e W.α * star (e W.α)) : FractionalIdeal (𝓞 L)⁰ L) =
        FractionalIdeal.extendedHom L (𝓞 L)
          (toFractionalIdeal (W.α * star W.α) : FractionalIdeal (𝓞 E)⁰ E) := by
      rw [he, toFractionalIdeal_unitsMap_finiteAdeleExtension, Units.coe_map]
      rfl
    rw [FractionalIdeal.dual_eq_dual_mul_dual ℤ ℚ E (𝓞 E) (𝓞 L) L, ← hext, hsplit, Units.val_mul,
      hα, hβ]
    ring
  υ := HeckeCharacter.baseChange L W.υ
  isSplitting := W.isSplitting.baseChange
  finiteComponent_eq_neg_one w hw ϖ hϖ :=
    W.isSplitting.baseChange.finiteComponent_apply_eq_neg_one hw
      (w.isUniformizer_iff_valued_eq_exp_neg_one.mp hϖ)

variable (h : ∀ u : HeightOneSpectrum (𝓞 L), u.conjPlace = u →
  Even (FractionalIdeal.count L u (differentIdeal (𝓞 E) (𝓞 L) : FractionalIdeal (𝓞 L)⁰ L)))

/-- The element `j` of the base change is the image of `j`. -/
@[simp]
theorem baseChange_j : (W.baseChange h).j = algebraMap E L W.j := (rfl)

/-- The splitting character of the base change is `υ ∘ N_{L/E}`. -/
@[simp]
theorem baseChange_υ : (W.baseChange h).υ = HeckeCharacter.baseChange L W.υ := (rfl)

end TauCeti.WeilData
