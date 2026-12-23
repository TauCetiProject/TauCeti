/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.BaseChange
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.InfinitePlace
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Invariant
public import TauCeti.NumberTheory.NumberField.LocalGlobal.Completion
import Mathlib.NumberTheory.NumberField.Completion.Ramification
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic
import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Basic

/-!
# The local invariants of a global Brauer class

Let `K` be a number field. For every place of `K` this file defines the local invariant of a
cohomological Brauer class `x ∈ Br K = H²(G_K, (Kˢ)ˣ)`, the first ingredients of the global
Brauer sequence

```text
0 → Br K → ⨁_v Br K_v → ℚ/ℤ → 0.
```

The localization map at a place is base change `TauCeti.ClassFieldTheory.brBaseChange` to the
completion, that is, restriction to the decomposition group, and the local invariant is the
invariant of the local Brauer class:

* at a finite place `v`, `finiteInvAt K v x = inv_{K_v} (x ⊗ K_v)`, with the invariant
  `TauCeti.ClassFieldTheory.invMap` of the nonarchimedean local field `v.adicCompletion K`,
  normalized by arithmetic Frobenius;
* at an infinite place `w`, `infiniteInvAt K w x` is the archimedean invariant
  `TauCeti.ClassFieldTheory.infiniteInvMap w` of `x ⊗ K_w`, which is `0` at a complex place and
  `0` or `1/2` at a real place.

Both are additive in `x`, and each vanishes exactly when the localization of `x` does, since the
local invariant maps are injective. The invariants at the infinite places make sense, and are
defined, for every field with its infinite places.

## Main definitions

* `TauCeti.ClassFieldTheory.finiteInvAt K v`: the local invariant `Br K → ℚ/ℤ` at a finite place.
* `TauCeti.ClassFieldTheory.infiniteInvAt K w`: the local invariant `Br K → ℚ/ℤ` at an infinite
  place.

## Main results

* `TauCeti.ClassFieldTheory.finiteInvAt_eq_zero_iff`,
  `TauCeti.ClassFieldTheory.infiniteInvAt_eq_zero_iff`: a local invariant vanishes exactly when the
  localization does.
* `TauCeti.ClassFieldTheory.infiniteInvAt_eq_zero_of_isComplex`: the invariants at complex places
  vanish.
* `TauCeti.ClassFieldTheory.infiniteInvAt_mem_torsionBy_two`: the archimedean invariants are
  killed by `2`.
* `TauCeti.ClassFieldTheory.infiniteInvAt_brBaseChange_eq_zero_iff`: the comparison of the
  archimedean invariants at a real place of an extension and at the place below it.
* `TauCeti.ClassFieldTheory.finiteInvAt_brBaseChange`: extension of number fields multiplies the
  local invariants at the finite places by the local degrees.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (8.1.17).
* J. S. Milne, *Class Field Theory*, Chapter VIII, §4.
-/

public section

noncomputable section

namespace TauCeti.ClassFieldTheory

open IsDedekindDomain NumberField

variable (K : Type) [Field K]

/-! ### Infinite places -/

/-- **The local invariant at an infinite place** `w` of a field `K`: the archimedean invariant of
the localization `Br K → Br K_w`. -/
def infiniteInvAt (w : InfinitePlace K) : Br K →+ AddCircle (1 : ℚ) :=
  (infiniteInvMap w).comp (brBaseChange K w.Completion)

/-- The local invariant at an infinite place is the archimedean invariant of the localization. -/
theorem infiniteInvAt_apply (w : InfinitePlace K) (x : Br K) :
    infiniteInvAt K w x = infiniteInvMap w (brBaseChange K w.Completion x) :=
  (rfl)

/-- The local invariant at an infinite place vanishes exactly when the localization of the class
vanishes. -/
@[simp]
theorem infiniteInvAt_eq_zero_iff (w : InfinitePlace K) (x : Br K) :
    infiniteInvAt K w x = 0 ↔ brBaseChange K w.Completion x = 0 := by
  rw [infiniteInvAt_apply, infiniteInvMap_eq_zero_iff]

/-- The local invariant at a complex place vanishes. -/
theorem infiniteInvAt_eq_zero_of_isComplex (w : InfinitePlace K) (hw : w.IsComplex) (x : Br K) :
    infiniteInvAt K w x = 0 :=
  infiniteInvMap_eq_zero_of_isComplex w hw _

/-- The local invariants at the infinite places are killed by `2`: they lie in `{0, 1/2}`. -/
theorem infiniteInvAt_mem_torsionBy_two (w : InfinitePlace K) (x : Br K) :
    infiniteInvAt K w x ∈ AddSubgroup.torsionBy (AddCircle (1 : ℚ)) (2 : ℤ) := by
  rcases w.isReal_or_isComplex with hw | hw
  · have h : infiniteInvAt K w x ∈ Set.range (infiniteInvMap w) := ⟨_, rfl⟩
    rwa [range_infiniteInvMap_of_isReal w hw] at h
  · rw [infiniteInvAt_eq_zero_of_isComplex K w hw]
    exact zero_mem _

section Extension

variable (L : Type) [Field L] [Algebra K L]

attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

/-- If the invariant of a Brauer class at the place of `K` below `w` is zero, then the invariant of
its image over `L` at `w` is zero. -/
theorem infiniteInvAt_brBaseChange_eq_zero (w : InfinitePlace L) {b : Br K}
    (hb : infiniteInvAt K (w.comap (algebraMap K L)) b = 0) :
    infiniteInvAt L w (brBaseChange K L b) = 0 := by
  rw [infiniteInvAt_eq_zero_iff, brBaseChange_brBaseChange,
    ← brBaseChange_brBaseChange K (w.comap (algebraMap K L)).Completion,
    (infiniteInvAt_eq_zero_iff K _ b).1 hb, map_zero]

/-- At a real place `w` of `L`, the invariant of the image over `L` of a Brauer class of `K` is zero
exactly when its invariant at the place of `K` below `w` is zero. -/
theorem infiniteInvAt_brBaseChange_eq_zero_iff {w : InfinitePlace L} (hw : w.IsReal) (b : Br K) :
    infiniteInvAt L w (brBaseChange K L b) = 0 ↔
      infiniteInvAt K (w.comap (algebraMap K L)) b = 0 := by
  refine ⟨fun h ↦ ?_, infiniteInvAt_brBaseChange_eq_zero K L w⟩
  rw [infiniteInvAt_eq_zero_iff, brBaseChange_brBaseChange] at h
  -- A real place is unramified, so the two completions are isomorphic over `K`.
  let e : (w.comap (algebraMap K L)).Completion ≃ₐ[(w.comap (algebraMap K L)).Completion]
      w.Completion :=
    .ofBijective (Algebra.ofId _ _) <| Algebra.finrank_eq_one_iff_bijective_algebraMap.1 <|
      InfinitePlace.IsUnramified.finrank_eq_one (w.comap (algebraMap K L)) (hw.isUnramified K)
  rw [infiniteInvAt_eq_zero_iff]
  exact brBaseChange_eq_zero_of_algHom (e.symm.restrictScalars K).toAlgHom h

end Extension

/-! ### Finite places -/

section Finite

variable [NumberField K]

/-- **The local invariant at a finite place** `v` of a number field `K`: the invariant of the
nonarchimedean local field `K_v` of the localization `Br K → Br K_v`,
`x ↦ inv_{K_v} (x ⊗ K_v)`. -/
def finiteInvAt (v : HeightOneSpectrum (𝓞 K)) : Br K →+ AddCircle (1 : ℚ) :=
  (invMap (v.adicCompletion K)).toAddMonoidHom.comp (brBaseChange K (v.adicCompletion K))

/-- The local invariant at a finite place is the invariant of the localization. -/
theorem finiteInvAt_apply (v : HeightOneSpectrum (𝓞 K)) (x : Br K) :
    finiteInvAt K v x = invMap (v.adicCompletion K) (brBaseChange K (v.adicCompletion K) x) :=
  (rfl)

/-- The local invariant at a finite place vanishes exactly when the localization of the class
vanishes. -/
@[simp]
theorem finiteInvAt_eq_zero_iff (v : HeightOneSpectrum (𝓞 K)) (x : Br K) :
    finiteInvAt K v x = 0 ↔ brBaseChange K (v.adicCompletion K) x = 0 := by
  rw [finiteInvAt_apply, map_eq_zero_iff _ (invMap _).injective]

open scoped AdicCompletionExtension in
/-- **Local invariants are multiplied by the local degree under extension of number fields**: for
a place `w` of `L` above the place `v` of `K`, `inv_w (x ⊗ L) = [L_w : K_v] • inv_v x`. -/
theorem finiteInvAt_brBaseChange (L : Type) [Field L] [NumberField L] [Algebra K L]
    (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal]
    (x : Br K) :
    finiteInvAt L w (brBaseChange K L x) =
      Module.finrank (v.adicCompletion K) (w.adicCompletion L) • finiteInvAt K v x := by
  rw [finiteInvAt_apply, finiteInvAt_apply, brBaseChange_brBaseChange K L (w.adicCompletion L),
    ← brBaseChange_brBaseChange K (v.adicCompletion K) (w.adicCompletion L),
    brBaseChange_eq_brRes (v.adicCompletion K) (w.adicCompletion L) IsSepClosed.lift, invMap_brRes]

end Finite

end TauCeti.ClassFieldTheory
