/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Janko.One.PermutationModel
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Presentation
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Tactic.IntervalCases
import TauCeti.GroupTheory.Perm.Table

/-!
# The presentation of the first Janko group holds in the ATLAS model

The presentation `TauCeti.Sporadic.j1Presentation` uses left-to-right products, whereas Mathlib
composes permutations right to left. Assigning its generators to the inverses of the two ATLAS
permutations `J1.a` and `J1.b` satisfies all five transcribed relators and generates exactly the
permutation model `TauCeti.Sporadic.J1`. Consequently the presented group surjects onto the model,
by the canonical homomorphism `TauCeti.Sporadic.J1.presentationHom`. No assertion about the order
or simplicity of the group is made here.

## Main declarations

* `TauCeti.Sporadic.J1.presentationHom`: the homomorphism from the presented group to the
  permutations of `Fin 266`.
* `TauCeti.Sporadic.exists_surjective_J1`: the presented group maps onto the model.

## References

* R. A. Wilson, R. A. Parker, J. N. Bray et al., *ATLAS of Finite Group Representations*,
  version 3, <https://brauer.maths.qmul.ac.uk/Atlas/v3/spor/J1/>.
-/

public section

namespace TauCeti.Sporadic

namespace J1

/-- The presentation generators act by the inverses of the ATLAS generators, converting the
source's left-to-right products to Mathlib's composition convention. -/
def presentationImage : Fin Sporadic.j1Presentation.generatorCount → Equiv.Perm (Fin 266) :=
  fun i => if i.val = 0 then a⁻¹ else b⁻¹

@[simp]
theorem presentationImage_zero : presentationImage ⟨0, by simp⟩ = a⁻¹ := (rfl)

@[simp]
theorem presentationImage_one : presentationImage ⟨1, by simp⟩ = b⁻¹ := (rfl)

/- The kernel evaluates words in these permutations through their tables, written in `19` rows of
`14` points. -/
private instance : Equiv.Perm.HasTable 9 14 19 a := .ofPerm a (by decide)

private instance : Equiv.Perm.HasTable 9 14 19 b := .ofPerm b (by decide)

private instance : Equiv.Perm.HasTable 9 14 19 a⁻¹ :=
  .copy (σ := a) inferInstance a_inv

private instance : Equiv.Perm.HasTable 9 14 19 b⁻¹ := .ofPerm _ (by decide)

private theorem relator_zero :
    Relator.eval presentationImage (Sporadic.j1Presentation.transcribed[0]'(by simp)) = 1 := by
  simp only [Sporadic.j1Presentation_transcribed, List.getElem_cons_zero,
    Relator.eval_pow, Relator.eval_gen, presentationImage_zero]
  simpa only [orderOf_inv, orderOf_a] using pow_orderOf_eq_one a⁻¹

private theorem relator_one :
    Relator.eval presentationImage (Sporadic.j1Presentation.transcribed[1]'(by simp)) = 1 := by
  simp only [Sporadic.j1Presentation_transcribed, List.getElem_cons_succ, List.getElem_cons_zero,
    Relator.eval_pow, Relator.eval_gen, presentationImage_one]
  simpa only [orderOf_inv, orderOf_b] using pow_orderOf_eq_one b⁻¹

private theorem relator_two :
    Relator.eval presentationImage (Sporadic.j1Presentation.transcribed[2]'(by simp)) = 1 := by
  simp only [Sporadic.j1Presentation_transcribed, List.getElem_cons_succ, List.getElem_cons_zero,
    Relator.eval_pow, Relator.eval_mul, Relator.eval_gen,
    presentationImage_zero, presentationImage_one]
  -- `b * a` is conjugate to `a * b`, so it has the same order
  have h : orderOf (b * a) = 7 :=
    (SemiconjBy.orderOf_eq a (mul_assoc a b a).symm).trans orderOf_a_mul_b
  rw [← mul_inv_rev, inv_pow, inv_eq_one, ← h, pow_orderOf_eq_one]

private theorem relator_three :
    Relator.eval presentationImage (Sporadic.j1Presentation.transcribed[3]'(by simp)) = 1 := by
  simp only [Sporadic.j1Presentation_transcribed, List.getElem_cons_succ, List.getElem_cons_zero,
    Relator.eval_pow, Relator.eval_mul, Relator.eval_inv, Relator.eval_gen,
    presentationImage_zero, presentationImage_one]
  exact Equiv.Perm.eq_one_of_table (by decide +kernel)

private theorem relator_four :
    Relator.eval presentationImage (Sporadic.j1Presentation.transcribed[4]'(by simp)) = 1 := by
  simp only [Sporadic.j1Presentation_transcribed, List.getElem_cons_succ, List.getElem_cons_zero,
    Relator.eval_pow, Relator.eval_mul, Relator.eval_inv, Relator.eval_gen,
    presentationImage_zero, presentationImage_one]
  exact Equiv.Perm.eq_one_of_table (by decide +kernel)

/-- All five transcribed relators hold on the inverse ATLAS pair. -/
theorem lift_presentationImage_toFreeGroup_eq_one
    (t : Relator (Fin Sporadic.j1Presentation.generatorCount))
    (ht : t ∈ Sporadic.j1Presentation.transcribed) :
    FreeGroup.lift presentationImage t.toFreeGroup = 1 := by
  rw [Relator.lift_toFreeGroup]
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ht
  have hi5 : i < 5 := by simpa using hi
  interval_cases i
  · exact relator_zero
  · exact relator_one
  · exact relator_two
  · exact relator_three
  · exact relator_four

/-- The satisfying assignment generates exactly the ATLAS model, not a proper subgroup. -/
theorem closure_range_presentationImage :
    Subgroup.closure (Set.range presentationImage) = J1 := by
  have hrange : Set.range presentationImage = {a⁻¹, b⁻¹} := by
    exact Set.range_ite_const ⟨⟨0, by simp⟩, rfl⟩ ⟨⟨1, by simp⟩, by decide⟩
  rw [hrange, J1_def]
  simpa only [Set.inv_insert, Set.inv_singleton] using
    Subgroup.closure_inv ({a, b} : Set (Equiv.Perm (Fin 266)))

/-- The presentation generators of `SporadicName.J1.Group` are those of `j1Presentation`. -/
private theorem generatorCount_eq :
    SporadicName.J1.presentation.generatorCount = Sporadic.j1Presentation.generatorCount :=
  congrArg GroupPresentation.generatorCount SporadicName.presentation_J1

/-- The assignment `presentationImage`, indexed by the generators of `SporadicName.J1.Group`. -/
private def groupImage (i : Fin SporadicName.J1.presentation.generatorCount) :
    Equiv.Perm (Fin 266) :=
  presentationImage (Fin.cast generatorCount_eq i)

/-- `groupImage` is `presentationImage` precomposed with the cast of generator indices. -/
private theorem groupImage_eq : groupImage = presentationImage ∘ finCongr generatorCount_eq :=
  funext fun i ↦ by simp only [groupImage, Function.comp_apply, finCongr_apply]

/-- All five transcribed relators hold on `groupImage`. -/
private theorem lift_groupImage_toFreeGroup_eq_one
    (t : Relator (Fin SporadicName.J1.presentation.generatorCount))
    (ht : t ∈ SporadicName.J1.presentation.transcribed) :
    FreeGroup.lift groupImage t.toFreeGroup = 1 := by
  -- The type of `groupImage` mentions `SporadicName.J1.presentation`, so the statement is first
  -- abstracted over the presentation and then specialized along `presentation_J1`.
  suffices key : ∀ (P : GroupPresentation)
      (hP : P.generatorCount = j1Presentation.generatorCount), P = j1Presentation →
      ∀ t ∈ P.transcribed,
        FreeGroup.lift (fun i ↦ presentationImage (Fin.cast hP i)) t.toFreeGroup = 1 from
    key _ generatorCount_eq SporadicName.presentation_J1 t ht
  rintro P hP rfl
  simpa only [Fin.cast_eq_self] using lift_presentationImage_toFreeGroup_eq_one

/-- The homomorphism from the presented group of `J₁` to `Equiv.Perm (Fin 266)` sending the
presentation generators to `presentationImage`. -/
def presentationHom : SporadicName.J1.Group →* Equiv.Perm (Fin 266) :=
  SporadicName.J1.presentation.homEquiv.symm ⟨groupImage, lift_groupImage_toFreeGroup_eq_one⟩

/-- The canonical presentation homomorphism sends the first presentation generator to the inverse
of the ATLAS generator `a`. -/
@[simp]
theorem presentationHom_of_zero :
    presentationHom (PresentedGroup.of ⟨0, by simp⟩) = a⁻¹ :=
  (GroupPresentation.homEquiv_symm_apply_of _ _ _).trans presentationImage_zero

/-- The canonical presentation homomorphism sends the second presentation generator to the
inverse of the ATLAS generator `b`. -/
@[simp]
theorem presentationHom_of_one :
    presentationHom (PresentedGroup.of ⟨1, by simp⟩) = b⁻¹ :=
  (GroupPresentation.homEquiv_symm_apply_of _ _ _).trans presentationImage_one

/-- The range of `presentationHom` is the permutation model `J1`. -/
theorem range_presentationHom : presentationHom.range = J1 := by
  rw [← closure_range_presentationImage, presentationHom, GroupPresentation.range_homEquiv_symm,
    Subtype.coe_mk, groupImage_eq, EquivLike.range_comp]

end J1

/-- The existing presentation of `J₁` surjects onto its exact ATLAS permutation model. -/
theorem exists_surjective_J1 :
    ∃ f : SporadicName.J1.Group →* J1, Function.Surjective f := by
  unfold SporadicName.Group
  rw [SporadicName.presentation_J1]
  exact Sporadic.j1Presentation.exists_surjective_of_closure_range_eq
    ⟨J1.presentationImage, J1.lift_presentationImage_toFreeGroup_eq_one⟩
    J1.closure_range_presentationImage

/-- The transcribed presentation of `J₁` does not collapse to the trivial group. -/
instance nontrivial_group_J1 : Nontrivial SporadicName.J1.Group := by
  obtain ⟨f, hf⟩ := exists_surjective_J1
  exact hf.nontrivial

end TauCeti.Sporadic
