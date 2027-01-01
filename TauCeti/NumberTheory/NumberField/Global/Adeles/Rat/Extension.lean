/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.Extension
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Rat.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Hom

/-!
# The adele ring of `ℚ` and a change of the ring of integers

The adeles of `ℚ` can be formed for any Dedekind domain with fraction field `ℚ`, for instance `ℤ` or
`𝓞 ℚ`. The comparison of the adele rings for two of these rings does not change the real component.

## Main results

* `NumberField.AdeleRing.ratRealComponent_adeleExtension`: the real component of a rational adele
  does not depend on the ring of integers.
-/

public section

open IsDedekindDomain NumberField.InfinitePlace.Completion

/-- **The real component of a rational adele does not depend on the ring of integers.** The
comparison of the adele rings of `ℚ` for two rings of integers preserves the real component. -/
@[simp]
theorem NumberField.AdeleRing.ratRealComponent_adeleExtension {R B : Type*} [CommRing R]
    [IsDedekindDomain R] [Algebra R ℚ] [IsFractionRing R ℚ] [CommRing B] [IsDedekindDomain B]
    [Algebra B ℚ] [IsFractionRing B ℚ] [Algebra R B] [IsScalarTower R B ℚ]
    [Algebra.IsIntegral R B] (a : AdeleRing R ℚ) :
    ratRealComponent (adeleExtension R ℚ B ℚ a) = ratRealComponent a := by
  -- Two ring homomorphisms from the completion of `ℚ` at an infinite place to `ℝ` agree.
  have key (v : InfinitePlace ℚ) (hv : v.IsReal) (f : v.Completion →+* ℝ) :
      f (a.1 v) = ratRealComponent a := by
    obtain rfl : v = Rat.infinitePlace := Subsingleton.elim _ _
    let e := ringEquivRealOfIsReal hv
    have hf := DFunLike.congr_fun
      (Subsingleton.elim (f.comp (e.symm : ℝ →+* _)) (RingHom.id ℝ)) (e (a.1 Rat.infinitePlace))
    rw [RingHom.comp_apply, RingHom.coe_coe, e.symm_apply_apply, RingHom.id_apply] at hf
    rw [hf, ratRealComponent_apply]
    exact ringEquivRealOfIsReal_apply _ _
  rw [ratRealComponent_apply, adeleExtension_fst, infiniteAdeleExtension_apply]
  have hv : (Rat.infinitePlace.comap (algebraMap ℚ ℚ)).IsReal := by
    rw [Subsingleton.elim (Rat.infinitePlace.comap (algebraMap ℚ ℚ)) Rat.infinitePlace]
    exact Rat.isReal_infinitePlace
  exact key _ hv ((extensionEmbeddingOfIsReal Rat.isReal_infinitePlace).comp
    (AbsoluteValue.Completion.map _ Rat.infinitePlace.val))
