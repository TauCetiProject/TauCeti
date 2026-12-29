/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Presentation
public import TauCeti.GroupTheory.SpecificGroups.Sporadic.McLaughlin.Basic
import Mathlib.Algebra.Group.Subgroup.Pointwise
import TauCeti.GroupTheory.Perm.Table

/-!
# The presentation of the McLaughlin group holds in the ATLAS model

Sending the two generators of the transcribed presentation to `McL.a⁻¹` and `McL.b⁻¹`
satisfies all fifteen relators. Inversion corrects the source's left-to-right composition
to Mathlib's right-to-left composition. The assigned permutations generate exactly the
permutation model `TauCeti.Sporadic.McL`, so `exists_surjective_McL` gives a surjection from
the presented group onto this model. In particular the presented group is nontrivial. No
assertion about the order or simplicity of either group is made here.

## Main declarations

* `TauCeti.Sporadic.McL.presentationHom`: the homomorphism from the presented group to the
  permutations of `Fin 275`.
* `TauCeti.Sporadic.exists_surjective_McL`: the presented group maps onto the model.

## Implementation notes

The lift and range arguments use `GroupPresentation.homEquiv` and
`GroupPresentation.exists_surjective_of_closure_range_eq`.

## References

* R. A. Wilson, R. A. Parker, J. N. Bray et al., *ATLAS of Finite Group Representations*,
  version 3, representation `McLG1-p275B0` and Bray's presentation `McLG1-P1`,
  <https://brauer.maths.qmul.ac.uk/Atlas/v3/>.
-/

public section

open scoped commutatorElement

namespace TauCeti.Sporadic

namespace McL

/-- The presentation generators go to the inverses of the file generators, correcting
for the source's order of composition. -/
def presentationImage (i : Fin SporadicName.McL.presentation.generatorCount) :
    Equiv.Perm (Fin 275) :=
  if (i : ℕ) = 0 then a⁻¹ else b⁻¹

@[simp]
theorem presentationImage_zero (h : 0 < SporadicName.McL.presentation.generatorCount) :
    presentationImage ⟨0, h⟩ = a⁻¹ := by
  simp [presentationImage]

@[simp]
theorem presentationImage_one (h : 1 < SporadicName.McL.presentation.generatorCount) :
    presentationImage ⟨1, h⟩ = b⁻¹ := by
  simp [presentationImage]

/-- The assignment has precisely the two inverse file generators as its values. -/
theorem range_presentationImage : Set.range presentationImage = {a⁻¹, b⁻¹} := by
  have h : SporadicName.McL.presentation.generatorCount = 2 := by simp
  ext σ
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩
    by_cases hi : (i : ℕ) = 0 <;> simp [presentationImage, hi]
  · rintro (rfl | rfl)
    · exact ⟨⟨0, by omega⟩, presentationImage_zero _⟩
    · exact ⟨⟨1, by omega⟩, presentationImage_one _⟩

/- The kernel evaluates words in these permutations through their tables, written in `25` rows of
`11` points. -/
private instance : Equiv.Perm.HasTable 9 11 25 a := .ofPerm a (by decide)

private instance : Equiv.Perm.HasTable 9 11 25 b := .ofPerm b (by decide)

private instance : Equiv.Perm.HasTable 9 11 25 a⁻¹ :=
  -- `a` is defined as an involution, so its inverse is the same function
  .copy (σ := a) inferInstance (Equiv.ext fun _ ↦ rfl)

private instance : Equiv.Perm.HasTable 9 11 25 b⁻¹ := .ofPerm _ (by decide)

/- The relators. The first two and the fourth are the orders of the generators and of their product;
each of the others is one kernel check. -/
private abbrev x := a⁻¹
private abbrev y := b⁻¹
private abbrev s₁ := x * y
private abbrev s₂ := x * y ^ 2
private abbrev t₁ := x * y⁻¹
private abbrev t₂ := x * y⁻¹ ^ 2

private theorem relator0 : x ^ 2 = 1 := by
  simpa only [orderOf_inv, orderOf_a] using pow_orderOf_eq_one a⁻¹

private theorem relator1 : y ^ 5 = 1 := by
  simpa only [orderOf_inv, orderOf_b] using pow_orderOf_eq_one b⁻¹

private theorem relator2 : ⁅x⁻¹, y⁻¹⁆ ^ 5 = 1 :=
  Equiv.Perm.eq_one_of_table (by decide +kernel)

private theorem relator3 : s₁ ^ 11 = 1 := by
  -- `b * a` is conjugate to `a * b`, so it has the same order
  have h : orderOf (b * a) = 11 :=
    (SemiconjBy.orderOf_eq a (mul_assoc a b a).symm).trans orderOf_a_mul_b
  rw [s₁, ← mul_inv_rev, inv_pow, inv_eq_one, ← h, pow_orderOf_eq_one]

private theorem relator4 : s₂ ^ 12 = 1 :=
  Equiv.Perm.eq_one_of_table (by decide +kernel)

private theorem relator5 : ⁅x⁻¹, (y ^ 2)⁻¹⁆ ^ 6 = 1 :=
  Equiv.Perm.eq_one_of_table (by decide +kernel)

private theorem relator6 : (s₁ * t₂) ^ 7 = 1 :=
  Equiv.Perm.eq_one_of_table (by decide +kernel)

private theorem relator7 : ⁅x⁻¹, (y⁻¹ ^ 2 * s₁ * s₁ * s₂)⁻¹⁆ ^ 2 = 1 :=
  Equiv.Perm.eq_one_of_table (by decide +kernel)

private theorem relator8 :
    ⁅x⁻¹, (y⁻¹ ^ 2 * s₂ * t₁ * s₁ * s₂ ^ 2 * s₁ * t₁)⁻¹⁆ = 1 :=
  Equiv.Perm.eq_one_of_table (by decide +kernel)

private theorem relator9 : ⁅x⁻¹, (y * s₂ ^ 3)⁻¹⁆ ^ 2 = 1 :=
  Equiv.Perm.eq_one_of_table (by decide +kernel)

private theorem relator10 : ⁅x⁻¹, (y ^ 2 * s₁ * s₂ ^ 2)⁻¹⁆ ^ 2 = 1 :=
  Equiv.Perm.eq_one_of_table (by decide +kernel)

private theorem relator11 :
    s₁ * s₂ * t₂ * s₁ * t₁ * s₂ * (t₂ * s₁) ^ 2 * (s₂ * t₂ * s₂) ^ 2 = 1 :=
  Equiv.Perm.eq_one_of_table (by decide +kernel)

private theorem relator12 : ⁅x⁻¹, (y ^ 2 * s₂ * t₁ * s₂)⁻¹⁆ ^ 2 = 1 :=
  Equiv.Perm.eq_one_of_table (by decide +kernel)

private theorem relator13 : ⁅x⁻¹, (y ^ 2 * s₁)⁻¹⁆ ^ 4 = 1 :=
  Equiv.Perm.eq_one_of_table (by decide +kernel)

private theorem relator14 : ⁅x⁻¹, (y ^ 2 * s₂)⁻¹⁆ ^ 4 = 1 :=
  Equiv.Perm.eq_one_of_table (by decide +kernel)

/-- All fifteen transcribed McLaughlin relators hold on the inverse file generators. -/
theorem lift_presentationImage_toFreeGroup_eq_one :
    ∀ t ∈ SporadicName.McL.presentation.transcribed,
      FreeGroup.lift presentationImage t.toFreeGroup = 1 := by
  -- Abstract the presentation first, because it occurs in the generator index type.
  suffices key : ∀ P : GroupPresentation, P = mclPresentation → ∀ t ∈ P.transcribed,
      FreeGroup.lift (fun i : Fin P.generatorCount ↦ if (i : ℕ) = 0 then a⁻¹ else b⁻¹)
        t.toFreeGroup = 1 from
    key _ SporadicName.presentation_McL
  rintro P rfl
  simp only [mclPresentation_transcribed, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, Relator.lift_toFreeGroup, Relator.eval_mul, Relator.eval_pow,
    Relator.eval_inv, Relator.eval_comm, Relator.eval_gen, one_ne_zero, ↓reduceIte]
  exact ⟨relator0, relator1, relator2, relator3, relator4, relator5, relator6, relator7,
    relator8, relator9, relator10, relator11, relator12, relator13, relator14⟩

/-- The images of the presentation generators generate exactly the ATLAS model. -/
theorem closure_range_presentationImage :
    Subgroup.closure (Set.range presentationImage) = McL := by
  rw [range_presentationImage, McL_def]
  simpa only [Set.inv_insert, Set.inv_singleton] using
    Subgroup.closure_inv ({a, b} : Set (Equiv.Perm (Fin 275)))

/-- The homomorphism from the presented group sending its generators to the inverse
file permutations. -/
def presentationHom : SporadicName.McL.Group →* Equiv.Perm (Fin 275) :=
  SporadicName.McL.presentation.homEquiv.symm
    ⟨presentationImage, lift_presentationImage_toFreeGroup_eq_one⟩

@[simp]
theorem presentationHom_of (i : Fin SporadicName.McL.presentation.generatorCount) :
    presentationHom (PresentedGroup.of i) = presentationImage i :=
  GroupPresentation.homEquiv_symm_apply_of _ _ i

/-- The permutation image of the presented group is exactly the model. -/
theorem range_presentationHom : presentationHom.range = McL :=
  (GroupPresentation.range_homEquiv_symm _ _).trans closure_range_presentationImage

end McL

/-- The presented McLaughlin group maps onto its ATLAS degree-275 permutation model. -/
theorem exists_surjective_McL :
    ∃ f : SporadicName.McL.Group →* McL, Function.Surjective f :=
  SporadicName.McL.presentation.exists_surjective_of_closure_range_eq
    ⟨McL.presentationImage, McL.lift_presentationImage_toFreeGroup_eq_one⟩
    McL.closure_range_presentationImage

/-- The presented group is nontrivial because it surjects onto the model. -/
instance : Nontrivial SporadicName.McL.Group :=
  exists_surjective_McL.choose_spec.nontrivial

end TauCeti.Sporadic
