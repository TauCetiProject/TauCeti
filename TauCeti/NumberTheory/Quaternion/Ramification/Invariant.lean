/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.CentralSimple.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalInvariant
public import TauCeti.NumberTheory.Quaternion.Ramification.Basic
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Kummer.Quaternion
import TauCeti.NumberTheory.LocalField.Quaternion.Invariant
import TauCeti.NumberTheory.QuadraticForm.Global.ArchimedeanSymbol

/-!
# Ramification of a quaternion algebra and its local invariants

Let `F` be a number field and `a, b ∈ Fˣ`. The class `[B] ∈ Br F` of `B = ℍ[F,a,b]` is the image of
the quaternion symbol `TauCeti.BrauerGroup.quaternionClass a b` under the comparison
`TauCeti.ClassFieldTheory.brauerGroupEquivBr`. This file proves that the local invariants of class
field theory detect the ramification of `B`: at a finite or real place the invariant of `[B]` is
`1/2` in `ℚ/ℤ` when `B` is ramified there, and it is `0` otherwise. At a complex place every
invariant is `0` (`TauCeti.ClassFieldTheory.infiniteInvAt_eq_zero_of_isComplex`).

So the ramified places of `B`, which are defined by Hilbert symbols, can be used in the global
Brauer sequence, where a class is given by its local invariants.

The statements at the real places hold for every field `F` in which `2` is invertible.

## Main results

* `TauCeti.QuaternionAlgebra.isRamifiedAt_iff_finiteInvAt_eq_half`,
  `TauCeti.QuaternionAlgebra.isRamifiedAtReal_iff_infiniteInvAt_eq_half`: `B` is ramified at a
  finite or real place exactly when the invariant of `[B]` there is `1/2`.
* `TauCeti.ClassFieldTheory.finiteInvAt_quaternionClass`,
  `TauCeti.ClassFieldTheory.infiniteInvAt_quaternionClass`: the values of the invariants.
* `TauCeti.ClassFieldTheory.brBaseChange_quaternionClass_eq_zero_iff`: `[B]` vanishes over an
  extension exactly when the Hilbert symbol of `a` and `b` there is `1`.

## References

* J. Voight, *Quaternion Algebras*, Graduate Texts in Mathematics 288, Springer (2021),
  Chapter 14.
* J. S. Milne, *Class Field Theory*, version 4.03 (2020), Chapter VIII, §4.
-/

public section

open IsDedekindDomain NumberField NumberField.InfinitePlace

namespace TauCeti

namespace ClassFieldTheory

/-- The class of `ℍ[K,a,b]` vanishes in `Br L`, for an arbitrary field extension `L/K`, exactly when
the Hilbert symbol of `a` and `b` over `L` is `1`. -/
theorem brBaseChange_quaternionClass_eq_zero_iff {K : Type*} [Field K] [Invertible (2 : K)]
    (L : Type*) [Field L] [Algebra K L] [Invertible (2 : L)] (a b : Kˣ) :
    brBaseChange K L (brauerGroupEquivBr K (Additive.ofMul (BrauerGroup.quaternionClass a b))) =
        0 ↔
      hilbertSymbol (Units.map (algebraMap K L).toMonoidHom a)
        (Units.map (algebraMap K L).toMonoidHom b) = 1 := by
  rw [brBaseChange_brauerGroupEquivBr_quaternionClass,
    map_eq_zero_iff _ (brauerGroupEquivBr L).injective, ofMul_eq_zero,
    BrauerGroup.quaternionClass_eq_one_iff, hilbertSymbol_eq_one_iff_nonempty_algEquiv_matrix]

open TauCeti.QuaternionAlgebra

variable {F : Type} [Field F] [Invertible (2 : F)]

open scoped Classical in
/-- **The invariant of a quaternion algebra at a finite place** `v` of a number field `F`: it is
`1/2` if `ℍ[F,a,b]` is ramified at `v`, and `0` otherwise. -/
theorem finiteInvAt_quaternionClass [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (a b : Fˣ) :
    finiteInvAt F v (brauerGroupEquivBr F (Additive.ofMul (BrauerGroup.quaternionClass a b))) =
      if IsRamifiedAt a b v then ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) else 0 := by
  let : Invertible (2 : v.adicCompletion F) := invertibleOfNonzero two_ne_zero
  have hmap (c : Fˣ) : Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom c =
      v.unitAtFinitePlace c := Units.ext (by simp)
  split_ifs with h
  · rwa [finiteInvAt_apply, brBaseChange_brauerGroupEquivBr_quaternionClass,
      BrauerGroup.invMap_brauerGroupEquivBr_quaternionClass_eq_half_iff, hmap, hmap,
      ← isRamifiedAt_def]
  · rwa [finiteInvAt_eq_zero_iff, brBaseChange_quaternionClass_eq_zero_iff, hmap, hmap,
      ← not_isRamifiedAt_iff]

open scoped Classical in
/-- **The invariant of a quaternion algebra at a real place** `w` of a field `F`: it is `1/2` if
`ℍ[F,a,b]` is ramified at `w`, that is, if `a` and `b` are both negative at `w`, and `0`
otherwise. -/
theorem infiniteInvAt_quaternionClass (w : {w : InfinitePlace F // w.IsReal}) (a b : Fˣ) :
    infiniteInvAt F w.val
        (brauerGroupEquivBr F (Additive.ofMul (BrauerGroup.quaternionClass a b))) =
      if IsRamifiedAtReal a b w then ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) else 0 := by
  have h2 : (2 : w.val.Completion) ≠ 0 := by
    rw [← map_ofNat (algebraMap F w.val.Completion) 2]
    exact (map_ne_zero _).2 (Invertible.ne_zero (2 : F))
  let : Invertible (2 : w.val.Completion) := invertibleOfNonzero h2
  have h := brBaseChange_quaternionClass_eq_zero_iff w.val.Completion a b
  rw [hilbertSymbol_completion_eq_unitAtRealPlace, ← not_isRamifiedAtReal_iff] at h
  rw [infiniteInvAt_apply, infiniteInvMap_apply_eq_ite]
  split_ifs with h0 hr hr
  · exact absurd hr (h.1 h0)
  · rfl
  · rfl
  · exact absurd (h.2 hr) h0

end ClassFieldTheory

namespace QuaternionAlgebra

open ClassFieldTheory

variable {F : Type} [Field F] [Invertible (2 : F)] {a b : Fˣ}

/-- The class of `1/2` in `ℚ/ℤ` is not zero. -/
private theorem half_ne_zero : ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) ≠ 0 := by
  rw [← Nat.cast_ofNat (R := ℚ) (n := 2), ← ZMod.toRatAddCircle_one, Ne,
    map_eq_zero_iff _ (ZMod.toRatAddCircle_injective 2)]
  decide

/-- **Ramification at a finite place is local invariant `1/2`.** The quaternion algebra `ℍ[F,a,b]`
over a number field `F` is ramified at a finite place `v` exactly when its Brauer class has
invariant `1/2` at `v`. -/
theorem isRamifiedAt_iff_finiteInvAt_eq_half [NumberField F] {v : HeightOneSpectrum (𝓞 F)} :
    IsRamifiedAt a b v ↔
      finiteInvAt F v
          (brauerGroupEquivBr F (Additive.ofMul (BrauerGroup.quaternionClass a b))) =
        ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) := by
  classical
  rw [finiteInvAt_quaternionClass]
  split_ifs with h
  · simp only [h]
  · simp only [h, half_ne_zero.symm]

/-- **Ramification at a real place is local invariant `1/2`.** The quaternion algebra `ℍ[F,a,b]` is
ramified at a real place `w` of `F` exactly when its Brauer class has invariant `1/2` at `w`. -/
theorem isRamifiedAtReal_iff_infiniteInvAt_eq_half {w : {w : InfinitePlace F // w.IsReal}} :
    IsRamifiedAtReal a b w ↔
      infiniteInvAt F w.val
          (brauerGroupEquivBr F (Additive.ofMul (BrauerGroup.quaternionClass a b))) =
        ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) := by
  classical
  rw [infiniteInvAt_quaternionClass]
  split_ifs with h
  · simp only [h]
  · simp only [h, half_ne_zero.symm]

end QuaternionAlgebra

end TauCeti
