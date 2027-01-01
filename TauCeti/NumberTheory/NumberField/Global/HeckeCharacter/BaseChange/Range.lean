/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.BaseChange
import TauCeti.FieldTheory.IsAlgClosed.Units
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Open
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Splitting
import TauCeti.Topology.Algebra.Group.CharacterExtension

/-!
# The image of base change of Hecke characters

Let `L/K` be an extension of number fields. The norm `C_L → C_K` of idele classes is a closed map
with open image, and `ℂˣ` is divisible, so a Hecke character of `L` is a base change `χ ∘ N_{L/K}`
exactly when it is trivial on the idele classes of norm `1`. No class field theory is needed.

For a cyclic extension the condition becomes invariance under the Galois group
(`TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.Hilbert90`).

## Main results

* `TauCeti.GlobalNumberFields.HeckeCharacter.mem_range_baseChange_iff`: a Hecke character is a base
  change exactly when it is trivial on the kernel of the norm.
-/

public section

open NumberField

namespace TauCeti.GlobalNumberFields.HeckeCharacter

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-- **The image of base change of Hecke characters.** For an extension `L/K` of number fields, a
Hecke character of `L` is of the form `χ ∘ N_{L/K}` exactly when it is trivial on the idele classes
of norm `1`. -/
theorem mem_range_baseChange_iff {θ : HeckeCharacter L} :
    θ ∈ (baseChange L : HeckeCharacter K →* HeckeCharacter L).range ↔
      ∀ c, ideleClassNormMap K L c = 1 → θ c = 1 := by
  refine Iff.trans ?_ (ContinuousMonoidHom.exists_comp_eq_iff_ker_le_ker_of_isStrictMap
    (H := IdeleClassGroup (𝓞 L) L) (G := IdeleClassGroup (𝓞 K) K) (ideleClassNormMap K L)
    ((isProperMap_ideleClassNormMap K L).isClosedMap.isStrictMap
      (isProperMap_ideleClassNormMap K L).continuous) (isOpen_range_ideleClassNormMap K L) θ)
  exact MonoidHom.mem_range.trans <| exists_congr fun χ ↦ Eq.congr_left <|
    ContinuousMonoidHom.ext fun c ↦ baseChange_apply χ c

end TauCeti.GlobalNumberFields.HeckeCharacter
