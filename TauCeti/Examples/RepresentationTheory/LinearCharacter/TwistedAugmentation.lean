/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.LinearCharacter.Exact
public import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Totient

/-!
# Failure of surjectivity on inverse-character eigenvectors modulo nine

For `G = (ℤ/9)ˣ` and the tautological character `χ`, the twisted augmentation sends the
regular basis vector `[g]` to `g⁻¹`. It is onto by `Representation.charAugmentation_surjective`.
Every scalar has weight `χ⁻¹` in the target, but only the multiples of three lift to vectors
of that weight.
-/

public section

open Representation

namespace TauCeti.Examples

/-- The image on inverse-character eigenvectors is the ideal `(6) = (3)` in `ℤ/9`. -/
theorem map_charEigenspace_charAugmentation_inv_zmod_nine :
    ((leftRegular (ZMod 9) (ZMod 9)ˣ).charEigenspace (MonoidHom.id (ZMod 9)ˣ)⁻¹).map
      (charAugmentation (MonoidHom.id (ZMod 9)ˣ)⁻¹).toLinearMap = Ideal.span {(3 : ZMod 9)} := by
  rw [map_charEigenspace_charAugmentation, Nat.card_eq_fintype_card,
    ZMod.card_units_eq_totient]
  exact le_antisymm (Ideal.span_singleton_le_span_singleton.mpr ⟨2, by decide⟩)
    (Ideal.span_singleton_le_span_singleton.mpr ⟨2, by decide⟩)

/-- The scalar `1` has no inverse-character lift along the twisted augmentation modulo nine. -/
theorem one_notMem_map_charEigenspace_charAugmentation_inv_zmod_nine :
    (1 : ZMod 9) ∉ ((leftRegular (ZMod 9) (ZMod 9)ˣ).charEigenspace (MonoidHom.id (ZMod 9)ˣ)⁻¹).map
      (charAugmentation (MonoidHom.id (ZMod 9)ˣ)⁻¹).toLinearMap := by
  rw [map_charEigenspace_charAugmentation_inv_zmod_nine, Ideal.mem_span_singleton,
    ← isUnit_iff_dvd_one]
  exact mt (ZMod.isUnit_iff_coprime 3 9).mp (by decide)

end TauCeti.Examples
