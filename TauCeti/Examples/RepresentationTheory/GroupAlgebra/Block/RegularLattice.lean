/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.RingHoms
public import TauCeti.Algebra.MonoidAlgebra.Augmentation.Basic
public import TauCeti.Algebra.Module.ProjectiveCover.Basic
public import TauCeti.RepresentationTheory.Induction.Permutation
public import TauCeti.RingTheory.KrullSchmidt.Indecomposable
import TauCeti.Algebra.MonoidAlgebra.LocalRing
import TauCeti.Algebra.Module.Projective.Top

/-!
# The regular `ℤ₂`-lattice of `C₂`

For `C₂` at `p = 2` with `O = ℤ₂`, the regular lattice `ℤ₂[C₂]` is indecomposable projective with
reduction the projective cover of the trivial module, and its ordinary character is `1 + sgn`.

* `ℤ₂[C₂]` and `𝔽₂[C₂]` are local rings, because `C₂` is a `2`-group and `2` is not a unit of
  `ℤ₂` or `𝔽₂`; so each is indecomposable (and free, hence projective) as a module over itself.
* Reduction of coefficients `ℤ₂[C₂] → 𝔽₂[C₂]` is surjective.
* The quotient map of `𝔽₂[C₂]` by the augmentation ideal, onto the trivial module, is a projective
  cover.
* The ordinary character of `ℚ₂ ⊗ ℤ₂[C₂] = ℚ₂[C₂]`, the regular permutation representation, is
  `1 + sgn`: `2` at the identity and `0` at the other element.
-/

public section

namespace TauCeti.RegularLatticeCTwoExample

open _root_.MonoidAlgebra

/-- The cyclic group `C₂` of order `2`. -/
abbrev C₂ : Type := Multiplicative (ZMod 2)

private theorem isPGroup_C₂ : IsPGroup 2 C₂ :=
  IsPGroup.of_card (n := 1) (by simp [Nat.card_eq_fintype_card])

/-- **`ℤ₂[C₂]` is a local ring.** -/
instance isLocalRing_padicInt : IsLocalRing (MonoidAlgebra ℤ_[2] C₂) :=
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  TauCeti.MonoidAlgebra.isLocalRing_of_isPGroup
    (PadicInt.not_isUnit_iff.mpr (by rw [PadicInt.norm_p]; norm_num)) isPGroup_C₂

/-- **`𝔽₂[C₂]` is a local ring.** -/
instance isLocalRing_zmod : IsLocalRing (MonoidAlgebra (ZMod 2) C₂) :=
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  TauCeti.MonoidAlgebra.isLocalRing_of_isPGroup (by decide) isPGroup_C₂

/-- **The regular lattice `ℤ₂[C₂]` is indecomposable**, and it is projective, being free of rank
one over itself. -/
theorem isIndecomposableModule_padicInt :
    IsIndecomposableModule (MonoidAlgebra ℤ_[2] C₂) (MonoidAlgebra ℤ_[2] C₂) ∧
      Module.Projective (MonoidAlgebra ℤ_[2] C₂) (MonoidAlgebra ℤ_[2] C₂) :=
  ⟨isIndecomposableModule_self _, inferInstance⟩

/-- **The reduction `𝔽₂[C₂]` is indecomposable** as a module over itself. -/
theorem isIndecomposableModule_zmod :
    IsIndecomposableModule (MonoidAlgebra (ZMod 2) C₂) (MonoidAlgebra (ZMod 2) C₂) :=
  isIndecomposableModule_self _

/-- Reduction of coefficients `ℤ₂[C₂] → 𝔽₂[C₂]` is surjective. -/
theorem mapRingHom_toZMod_surjective :
    Function.Surjective (mapRingHom C₂ (PadicInt.toZMod (p := 2))) :=
  MonoidAlgebra.map_surjective _ (ZMod.ringHom_surjective _)

/-- The augmentation ideal of `𝔽₂[C₂]`, with quotient the trivial module. -/
noncomputable abbrev augmentationIdeal : Ideal (MonoidAlgebra (ZMod 2) C₂) :=
  RingHom.ker (augmentation (ZMod 2) C₂)

instance nontrivial_quotient_augmentationIdeal :
    Nontrivial (MonoidAlgebra (ZMod 2) C₂ ⧸ augmentationIdeal) :=
  Submodule.Quotient.nontrivial_iff.mpr fun h ↦ by
    have : (1 : MonoidAlgebra (ZMod 2) C₂) ∈ augmentationIdeal := h ▸ Submodule.mem_top
    simp [RingHom.mem_ker] at this

/-- **`𝔽₂[C₂]` is the projective cover of the trivial module**: the quotient map by the
augmentation ideal is a projective cover. -/
theorem isProjectiveCover_mkQ_augmentationIdeal :
    IsProjectiveCover (augmentationIdeal.mkQ) :=
  isIndecomposableModule_zmod.isProjectiveCover_of_surjective _ _
    (Submodule.mkQ_surjective _)

/-- The sign character of `C₂`, with values in `ℚ₂`. -/
noncomputable def sgn (g : C₂) : ℚ_[2] := if g = 1 then 1 else -1

/-- **The ordinary character of the regular lattice is `1 + sgn`**: the character of
`ℚ₂ ⊗ ℤ₂[C₂] = ℚ₂[C₂]`, the regular permutation representation of `C₂`. -/
theorem character_ofMulAction_eq_one_add_sgn (g : C₂) :
    (Representation.ofMulAction ℚ_[2] C₂ C₂).character g = 1 + sgn g := by
  rw [char_ofMulAction, Nat.card_eq_fintype_card, Fintype.card_subtype]
  by_cases hg : g = 1
  · subst hg
    simp [sgn]
    norm_num
  · simp [sgn, hg]

end TauCeti.RegularLatticeCTwoExample
