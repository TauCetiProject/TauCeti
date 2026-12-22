/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Ideal.GoingUp

/-!
# The place of a number field below a maximal ideal of the algebraic integers

Let `F` be a number field and `L` a field extension of `F`, for instance `ℂ`. A maximal ideal `M` of
the ring `integralClosure ℤ L` of algebraic integers of `L` contracts to a nonzero prime ideal of
`𝓞 F`, that is, to a finite place `TauCeti.placeBelow F M` of `F`. Every finite place of `F` arises
in this way.

## Main definitions

* `TauCeti.placeBelow F M`: the finite place of `F` below `M`.

## Main results

* `TauCeti.mem_asIdeal_placeBelow_iff`: an element of `𝓞 F` lies in `placeBelow F M` exactly when
  its image in `L` lies in `M`.
* `TauCeti.exists_isMaximal_placeBelow_eq`: every finite place of `F` is `placeBelow F M` for some
  maximal ideal `M`.
-/

public section

noncomputable section

open IsDedekindDomain NumberField

namespace TauCeti

variable (F : Type*) {L : Type*} [Field F] [Field L] [Algebra F L]

variable (L) in
/-- The inclusion of the algebraic integers of `F` in those of `L`. -/
private def integersToIntegralClosure : 𝓞 F →+* integralClosure ℤ L :=
  (IsIntegralClosure.lift ℤ (integralClosure ℤ L) L : 𝓞 F →ₐ[ℤ] integralClosure ℤ L)

private theorem coe_integersToIntegralClosure (x : 𝓞 F) :
    (integersToIntegralClosure F L x : L) = algebraMap F L x :=
  (IsIntegralClosure.algebraMap_lift ℤ (integralClosure ℤ L) L x).trans
    (IsScalarTower.algebraMap_apply (𝓞 F) F L x)

variable (L) in
private theorem isIntegral_integersToIntegralClosure :
    (integersToIntegralClosure F L).IsIntegral :=
  RingHom.IsIntegral.tower_top (algebraMap ℤ (𝓞 F)) _ <| by
    rw [Subsingleton.elim ((integersToIntegralClosure F L).comp _) (algebraMap ℤ _)]
    exact algebraMap_isIntegral_iff.mpr inferInstance

variable [NumberField F]

/-- **The place below a maximal ideal.** For a number field `F`, an extension `L` of `F` and a
maximal ideal `M` of the algebraic integers of `L`, the finite place of `F` whose prime ideal is
the contraction of `M` to `𝓞 F`. -/
def placeBelow (M : Ideal (integralClosure ℤ L)) [M.IsMaximal] : HeightOneSpectrum (𝓞 F) where
  asIdeal := M.comap (integersToIntegralClosure F L)
  isPrime := inferInstance
  ne_bot h := by
    have hmax := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal
      (integersToIntegralClosure F L)
      (isIntegral_integersToIntegralClosure F L) M
    rw [h] at hmax
    exact RingOfIntegers.not_isField F (Ring.isField_iff_maximal_bot.mpr hmax)

variable {F}

/-- **Membership in the place below.** If `x ∈ 𝓞 F` and `y` is the same number read in `L`, then `x`
lies in the place of `F` below `M` exactly when `y` lies in `M`. -/
theorem mem_asIdeal_placeBelow_iff {M : Ideal (integralClosure ℤ L)} [M.IsMaximal] {x : 𝓞 F}
    {y : integralClosure ℤ L} (h : (y : L) = algebraMap F L x) :
    x ∈ (placeBelow F M).asIdeal ↔ y ∈ M := by
  rw [show y = integersToIntegralClosure F L x from
    Subtype.ext (h.trans (coe_integersToIntegralClosure F x).symm)]
  exact Ideal.mem_comap

/-- A natural number lies in the place of `F` below `M` exactly when it lies in `M`: in particular,
`placeBelow F M` lies over the prime `p` exactly when `p ∈ M`. -/
@[simp]
theorem natCast_mem_asIdeal_placeBelow_iff {M : Ideal (integralClosure ℤ L)} [M.IsMaximal] {n : ℕ} :
    (n : 𝓞 F) ∈ (placeBelow F M).asIdeal ↔ (n : integralClosure ℤ L) ∈ M :=
  mem_asIdeal_placeBelow_iff (by simp)

variable (L) in
/-- **Every finite place of a number field `F` lies below a maximal ideal** of the algebraic
integers of any extension `L` of `F`. -/
theorem exists_isMaximal_placeBelow_eq (v : HeightOneSpectrum (𝓞 F)) :
    ∃ (M : Ideal (integralClosure ℤ L)) (_ : M.IsMaximal), placeBelow F M = v := by
  algebraize [integersToIntegralClosure F L]
  have : Algebra.IsIntegral (𝓞 F) (integralClosure ℤ L) :=
    algebraMap_isIntegral_iff.mp (isIntegral_integersToIntegralClosure F L)
  have := v.isMaximal
  have hinj : Function.Injective (algebraMap (𝓞 F) (integralClosure ℤ L)) := fun x y h ↦ by
    have := congrArg (Subtype.val : integralClosure ℤ L → L) h
    exact RingOfIntegers.ext ((algebraMap F L).injective <|
      (coe_integersToIntegralClosure F x).symm.trans
        (this.trans (coe_integersToIntegralClosure F y)))
  obtain ⟨M, hM, h⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := integralClosure ℤ L)
    v.asIdeal (by rw [(RingHom.injective_iff_ker_eq_bot _).mp hinj]; exact bot_le)
  exact ⟨M, hM, HeightOneSpectrum.ext h⟩

end TauCeti
