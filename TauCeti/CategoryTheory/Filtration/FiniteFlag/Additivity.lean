/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Filtration.FiniteFlag.Multiplicity

/-!
# Additivity and length of finite flags

For independent factor classes, multiplicities add along conflations and finite direct
sums. Their total is the length of every flag by the prescribed factors. In particular
the zero class detects zero objects among these filtered objects, even when it fails
to do so in the ambient category.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti.ExactStructure

universe w

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  {E : ExactStructure C} {P : ObjectProperty C} {X Y : C} {n m : ℕ}
  {ι : Type*} {Θ : ι → C}

namespace hasFiniteFlag

/-- Each member of a family admits a flag by that family. -/
theorem of_label (E : ExactStructure C) (Θ : ι → C) (i : ι) :
    E.hasFiniteFlag (ObjectProperty.ofObj Θ).isoClosure (Θ i) :=
  E.le_hasFiniteFlag _ _ ((ObjectProperty.ofObj Θ).le_isoClosure _ ⟨i⟩)

/-- Vanishing of the chosen vector forces the flag realizing it to be empty. -/
theorem isZero_of_multiplicities_eq_zero
    (hX : E.hasFiniteFlag (ObjectProperty.ofObj Θ).isoClosure X)
    (hz : hX.multiplicities = 0) : IsZero X := by
  obtain ⟨k, F, l, _, he⟩ := hX.exists_labelling_multiplicities
  have eq := congrArg (Finsupp.linearCombination ℕ (fun _ : ι ↦ (1 : ℕ))) (he.symm.trans hz)
  have hk : k = 0 := by simpa using eq
  subst k
  exact F.isZero

variable [EssentiallySmall.{w} C]
  (h : LinearIndependent ℕ (fun i ↦ (ExactK0.of (Θ i) : ExactK0 E)))

include h

/-- The factor indexed by `i` contributes a single copy of `i`. -/
theorem multiplicities_of_label (i : ι) :
    (of_label E Θ i).multiplicities = Finsupp.single i 1 := by
  rw [multiplicities_eq_iff_of_eq h, Finsupp.linearCombination_single, one_smul]

/-- Multiplicities vanish precisely on zero objects. -/
theorem multiplicities_eq_zero_iff (hX : E.hasFiniteFlag (ObjectProperty.ofObj Θ).isoClosure X) :
    hX.multiplicities = 0 ↔ IsZero X := by
  refine ⟨hX.isZero_of_multiplicities_eq_zero, fun hz ↦ ?_⟩
  rw [hX.multiplicities_eq_iff_of_eq h, map_zero]
  exact ExactK0.of_eq_zero_of_isZero hz

/-- The class map reflects zero on objects filtered by independent classes. -/
theorem of_eq_zero_iff (hX : E.hasFiniteFlag (ObjectProperty.ofObj Θ).isoClosure X) :
    (ExactK0.of X : ExactK0 E) = 0 ↔ IsZero X := by
  rw [← hX.multiplicities_eq_zero_iff h, hX.multiplicities_eq_iff_of_eq h, map_zero]

/-- A conflation between filtered ends yields the sum of their multiplicities. -/
theorem multiplicities_of_conflation {S : ShortComplex C} (hS : E.Conflation S)
    (h₁ : E.hasFiniteFlag (ObjectProperty.ofObj Θ).isoClosure S.X₁)
    (h₃ : E.hasFiniteFlag (ObjectProperty.ofObj Θ).isoClosure S.X₃) :
    ((E.isExtensionClosed_hasFiniteFlag _).prop_X₂ hS h₁ h₃).multiplicities =
      h₁.multiplicities + h₃.multiplicities := by
  rw [multiplicities_eq_iff_of_eq h, ExactK0.of_conflation hS, map_add,
    ← h₁.of_eq_linearCombination, ← h₃.of_eq_linearCombination]

/-- The split conflation gives additivity for a binary biproduct. -/
theorem multiplicities_biprod (hX : E.hasFiniteFlag (ObjectProperty.ofObj Θ).isoClosure X)
    (hY : E.hasFiniteFlag (ObjectProperty.ofObj Θ).isoClosure Y) :
    ((E.isExtensionClosed_hasFiniteFlag _).prop_biprod hX hY).multiplicities =
      hX.multiplicities + hY.multiplicities :=
  multiplicities_of_conflation h (E.conflation_biprodShortComplex X Y) hX hY

/-- Finite direct sums add the multiplicity vectors of the summands. -/
theorem multiplicities_biproduct {J : Type*} [Fintype J] {f : J → C} [HasBiproduct f]
    (hf : ∀ j, E.hasFiniteFlag (ObjectProperty.ofObj Θ).isoClosure (f j)) :
    ((E.hasFiniteFlag (ObjectProperty.ofObj Θ).isoClosure).prop_of_iso
      (biproduct.isoCoproduct f).symm
      ((E.hasFiniteFlag _).prop_coproduct hf)).multiplicities =
        ∑ j, (hf j).multiplicities := by
  rw [multiplicities_eq_iff_of_eq h, ExactK0.of_biproduct, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ (hf j).of_eq_linearCombination

/-- The sum of the intrinsic multiplicities is the number of flag steps. -/
theorem sum_multiplicities (hX : E.hasFiniteFlag (ObjectProperty.ofObj Θ).isoClosure X)
    (F : FiniteFlag E (ObjectProperty.ofObj Θ).isoClosure X n) :
    hX.multiplicities.sum (fun _ c ↦ c) = n := by
  obtain ⟨l, hl⟩ := F.exists_labelling
  rw [hX.multiplicities_eq_of_isLabelling h hl, ← Finsupp.sum_finsetSum_index]
  · simp
  · intro _
    rfl
  · intro _ _ _
    rfl

end hasFiniteFlag

/-- The length of a flag is independent of the flag within this family. -/
theorem FiniteFlag.length_eq [EssentiallySmall.{w} C]
    (h : LinearIndependent ℕ (fun i ↦ (ExactK0.of (Θ i) : ExactK0 E)))
    (F : FiniteFlag E (ObjectProperty.ofObj Θ).isoClosure X n)
    (G : FiniteFlag E (ObjectProperty.ofObj Θ).isoClosure X m) : n = m :=
  (F.hasFiniteFlag.sum_multiplicities h F).symm.trans (F.hasFiniteFlag.sum_multiplicities h G)

end TauCeti.ExactStructure
