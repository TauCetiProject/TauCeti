/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Automorphism.ConjClasses

/-!
# Invariance of `autFixingConjClasses` under changes of the family

For a family `p : ι → G`, `TauCeti.autFixingConjClasses p` is the subgroup of automorphisms
sending each `p i` to a conjugate of itself. It is the algebraic pure mapping class group of a
surface group once `p` is the family of peripheral elements. This file records that the subgroup
depends only on the conjugacy classes of the family, and is unchanged by reindexing the family or
inverting all its elements.

## Main results

* `TauCeti.autFixingConjClasses_congr`: pointwise conjugate families define the same subgroup.
* `TauCeti.autFixingConjClasses_comp_equiv`: reindexing by an equivalence does not change it.
* `TauCeti.autFixingConjClasses_inv`: inverting the whole family does not change it.
-/

public section

namespace TauCeti

variable {G : Type*} [Group G] {ι ι' : Type*}

/-- **Conjugacy-class invariance.** If each `q i` is conjugate to `p i`, then an automorphism fixes
every `p i` up to conjugacy exactly when it fixes every `q i` up to conjugacy. -/
theorem autFixingConjClasses_congr {p q : ι → G} (h : ∀ i, IsConj (p i) (q i)) :
    autFixingConjClasses p = autFixingConjClasses q := by
  ext φ
  rw [mem_autFixingConjClasses, mem_autFixingConjClasses]
  constructor
  · intro hp i
    exact ((φ.toMonoidHom.map_isConj (h i)).symm).trans ((hp i).trans (h i))
  · intro hq i
    exact ((φ.toMonoidHom.map_isConj (h i).symm).symm).trans ((hq i).trans (h i).symm)

/-- **Reindexing invariance.** Precomposing a family with an equivalence of index types does not
change `autFixingConjClasses`. -/
theorem autFixingConjClasses_comp_equiv (e : ι' ≃ ι) (p : ι → G) :
    autFixingConjClasses (p ∘ e) = autFixingConjClasses p := by
  ext φ
  rw [mem_autFixingConjClasses, mem_autFixingConjClasses]
  constructor
  · intro h i
    obtain ⟨i', rfl⟩ := e.surjective i
    exact h i'
  · intro h i
    exact h (e i)

/-- **Inversion invariance.** Inverting every element of the family does not change
`autFixingConjClasses`. -/
theorem autFixingConjClasses_inv (p : ι → G) :
    autFixingConjClasses (fun i => (p i)⁻¹) = autFixingConjClasses p := by
  ext φ
  rw [mem_autFixingConjClasses, mem_autFixingConjClasses]
  constructor
  · intro h i
    have h' : IsConj (φ (p i))⁻¹ (p i)⁻¹ := by simpa [map_inv] using h i
    simpa [map_inv] using (isConj_inv_iff.mp h')
  · intro h i
    have h' : IsConj (φ (p i))⁻¹ (p i)⁻¹ := by
      simpa [map_inv] using (isConj_inv_iff.mpr (h i))
    simpa [map_inv] using h'

end TauCeti
