/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Unitization
public import Mathlib.RingTheory.Ideal.Maps
import TauCeti.Algebra.Algebra.Unitization

/-!
# The unitization of a nonunital subring on the augmentation ideal

For a nonunital subring `s` of a ring `R`, Mathlib's `NonUnitalSubring.unitization` is the ring
map `ℤ ⊕ s → R`, `(n, x) ↦ n + x`, from the Dorroh unitalization. On the augmentation ideal, the
kernel of `Unitization.fstHom`, it is a bijection onto `s`.

## Main results

* `NonUnitalSubring.image_unitization_setOf_fst_eq_zero`: the elements of the augmentation ideal
  whose component in `s` lies in a subset `t ⊆ s` are mapped onto `t`.
* `NonUnitalSubring.image_unitization_ker_fstHom`: the augmentation ideal is mapped onto `s`.
* `NonUnitalSubring.injOn_unitization_ker_fstHom`: the map is injective on the augmentation ideal.
-/

public section

namespace NonUnitalSubring

variable {R S : Type*} [Ring R] [SetLike S R] [NonUnitalSubringClass S R] (s : S)

/-- The unitization map `ℤ ⊕ s → R` sends the elements `(0, x)` with `x ∈ t` onto `t`, for any
subset `t` of `s`. -/
theorem image_unitization_setOf_fst_eq_zero {t : Set R} (ht : t ⊆ s) :
    unitization s '' {k | k.fst = 0 ∧ (k.snd : R) ∈ t} = t := by
  ext x
  refine ⟨?_, fun hx ↦ ⟨((⟨x, ht hx⟩ : s) : Unitization ℤ s), ⟨rfl, hx⟩, by simp⟩⟩
  rintro ⟨k, ⟨hk, hkt⟩, rfl⟩
  simpa [hk] using hkt

/-- The unitization map `ℤ ⊕ s → R` sends the augmentation ideal, the kernel of
`Unitization.fstHom`, onto `s`. -/
theorem image_unitization_ker_fstHom :
    unitization s '' (RingHom.ker (Unitization.fstHom ℤ s).toRingHom : Set (Unitization ℤ s)) =
      s := by
  convert image_unitization_setOf_fst_eq_zero s subset_rfl using 2
  ext k
  simp

/-- The unitization map `ℤ ⊕ s → R` is injective on the augmentation ideal, the kernel of
`Unitization.fstHom`. -/
theorem injOn_unitization_ker_fstHom :
    Set.InjOn (unitization s)
      (RingHom.ker (Unitization.fstHom ℤ s).toRingHom : Set (Unitization ℤ s)) := by
  intro k hk l hl hkl
  have hk₀ : k.fst = 0 := by simpa using hk
  have hl₀ : l.fst = 0 := by simpa using hl
  have hkl' : k.snd = l.snd := Subtype.ext (by simpa [hk₀, hl₀] using hkl)
  rw [← Unitization.inr_snd_of_fst_eq_zero hk₀, ← Unitization.inr_snd_of_fst_eq_zero hl₀, hkl']

end NonUnitalSubring
