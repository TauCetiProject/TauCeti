/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Filtration.FiniteFlag.Snoc
public import TauCeti.CategoryTheory.Subobject.InverseImage
import Mathlib.Algebra.BigOperators.Fin
import TauCeti.CategoryTheory.Exact.BaseChange

/-!
# Concatenating finite flags along a conflation

Filter the middle object first by the flag of the subobject, then by the inverse images
of the stages of the quotient flag. Pulling back the last inclusion in the quotient flag
reduces the construction to a shorter flag followed by a single extension. Iterating
concatenation refines a flag by prescribed flags on its individual quotients.
The pullback argument uses `TauCeti.ExactStructure.conflation_baseChange` and
`TauCeti.ExactStructure.conflation_comp_of_isPullback` for the chosen exact structure.
Only pullbacks of deflations are needed.
-/

public section

namespace CategoryTheory.ObjectProperty.FiniteFlag

open Limits TauCeti

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  {E : ExactStructure C} {P : ObjectProperty C} {m n : ℕ}

section Lift

variable {Q : ObjectProperty C} {X : C} (F : FiniteFlag E Q X n)

/-- Lift one block of a refinement to subobjects of the ambient object. -/
noncomputable def liftedStages (i : Fin n) (H : FiniteFlag E P (F.piece i) m) :
    List (Subobject X) :=
  (H.stages.map (Subobject.pullbackAlong (F.π i)
        (fun j ↦ E.hasPullbacks_deflations.hasPullback j (F.isDeflation i)))).map
    (Subobject.map (F.filtration.ι.app i.succ)).obj

lemma liftedStages_def (i : Fin n) (H : FiniteFlag E P (F.piece i) m) :
    F.liftedStages i H =
      (H.stages.map (Subobject.pullbackAlong (F.π i)
        (fun j ↦ E.hasPullbacks_deflations.hasPullback j (F.isDeflation i)))).map
        (Subobject.map (F.filtration.ι.app i.succ)).obj := (rfl)

@[simp]
lemma length_liftedStages (i : Fin n) (H : FiniteFlag E P
    (F.piece i) m) : (F.liftedStages i H).length = m := by
  simp [liftedStages]

@[simp]
lemma getElem_liftedStages (i : Fin n) (H : FiniteFlag E P
    (F.piece i) m) (j : ℕ) (hj : j < (F.liftedStages i H).length) :
    (F.liftedStages i H)[j] = (Subobject.map (F.filtration.ι.app i.succ)).obj
      ((Subobject.pullbackAlong (F.π i)
        (fun j ↦ E.hasPullbacks_deflations.hasPullback j (F.isDeflation i)))
        (H.stages[j]'(by simpa using hj))) := by
  simp only [liftedStages, List.getElem_map]

end Lift

variable {S : ShortComplex C}

/-- The preimage of each quotient stage carries the initial segment of the required flag.
We allow an arbitrary pullback square so that successive pullbacks can be pasted. -/
private theorem exists_prefix (hS : E.Conflation S) (F : FiniteFlag E P S.X₁ m)
    (G : FiniteFlag E P S.X₃ n) (i : Fin (n + 1)) {D : C} {d : D ⟶ S.X₂}
    {p : D ⟶ G.filtration.obj i} (sq : IsPullback d p S.g (G.filtration.ι.app i)) :
    letI := (E.isKernelCokernelPair S hS).mono_f
    letI : Mono d := sq.mono_fst_of_mono
    ∃ H : FiniteFlag E P D (m + i.val),
      H.factors = F.factors ++ G.factors.take i.val ∧
      H.stages.map (Subobject.map d).obj = F.stages.map (Subobject.map S.f).obj ++
        (G.stages.take i.val).map (Subobject.pullbackAlong S.g
          (fun j ↦ E.hasPullbacks_deflations.hasPullback j (E.isDeflation_g hS))) := by
  have := (E.isKernelCokernelPair S hS).mono_f
  induction i using Fin.induction generalizing D with
  | zero =>
    have h := E.conflation_baseChange hS sq
    rw [baseChange_def] at h
    have : IsIso (baseChangeι S sq) :=
      KernelFork.IsLimit.isIso_ι _ (E.isKernelCokernelPair _ h).fIsKernel
        (G.bottom.eq_of_tgt _ _)
    refine ⟨F.ofIso (asIso (baseChangeι S sq)), by simp, ?_⟩
    simp only [stages_ofIso, asIso_hom, List.map_map, Function.comp_def, ← Subobject.map_comp,
      baseChangeι_fst, Fin.val_zero, List.take_zero, List.map_nil, List.append_nil]
  | succ i ih =>
    have : Mono d := sq.mono_fst_of_mono
    let f := homOfLE (Fin.castSucc_le_succ i)
    let D := FilteredObject.mk S.X₃ G.filtration
    let u := D.stepMap f
    have hp := E.conflation_baseChange hS sq
    rw [baseChange_def] at hp
    have : HasPullback p u := E.hasPullbacks_deflations.hasPullback u (E.isDeflation_g hp)
    have t := IsPullback.of_hasPullback p u
    have prev := t.paste_horiz sq
    have hu := D.stepMap_stepι f
    simp only [← FilteredObject.filtration_ι_app] at hu
    rw [hu] at prev
    obtain ⟨H, hf, hs⟩ := ih prev
    have h := E.conflation_comp_of_isPullback (G.conflation i) hp t
    refine ⟨H.snoc h (G.factor i), ?_, ?_⟩
    · rw [factors_snoc, hf, Fin.val_succ, List.take_succ_eq_append_getElem (by simp)]
      simp only [getElem_factors, List.append_assoc, Fin.val_castSucc]
    · rw [stages_snoc, List.map_append]
      simp only [List.map_map, Function.comp_def, ← Subobject.map_comp]
      rw [hs, Fin.val_succ, List.take_succ_eq_append_getElem (by simp)]
      simp only [getElem_stages, Fin.val_castSucc, List.map_append, List.append_assoc,
        List.map_singleton, Subobject.map_top, Subobject.pullbackAlong_mk _ sq]

private theorem exists_append (hS : E.Conflation S) (F : FiniteFlag E P S.X₁ m)
    (G : FiniteFlag E P S.X₃ n) :
    letI := (E.isKernelCokernelPair S hS).mono_f
    ∃ H : FiniteFlag E P S.X₂ (m + n), H.factors = F.factors ++ G.factors ∧
      H.stages = F.stages.map (Subobject.map S.f).obj ++
        G.stages.map (Subobject.pullbackAlong S.g
          (fun j ↦ E.hasPullbacks_deflations.hasPullback j (E.isDeflation_g hS))) := by
  have := (E.isKernelCokernelPair S hS).mono_f
  have := G.top
  let u := G.filtration.ι.app (Fin.last n)
  have := E.hasPullbacks_deflations.hasPullback u (E.isDeflation_g hS)
  obtain ⟨H, hf, hs⟩ := exists_prefix hS F G (Fin.last n) (IsPullback.of_hasPullback S.g u)
  refine ⟨H.ofIso (asIso (pullback.fst S.g u)), ?_, ?_⟩
  · simpa only [factors_ofIso, Fin.val_last, List.take_of_length_le G.length_factors.le] using hf
  · simpa only [stages_ofIso, asIso_hom, Fin.val_last,
      List.take_of_length_le G.length_stages.le] using hs

/-- Concatenate flags along a conflation, starting with the flag on the subobject
and continuing with the inverse images of the quotient flag. -/
noncomputable def append (F : FiniteFlag E P S.X₁ m) (hS : E.Conflation S)
    (G : FiniteFlag E P S.X₃ n) : FiniteFlag E P S.X₂ (m + n) :=
  (exists_append hS F G).choose

/-- The subobject factors precede the quotient factors, with each order preserved. -/
@[simp]
lemma factors_append (F : FiniteFlag E P S.X₁ m) (hS : E.Conflation S)
    (G : FiniteFlag E P S.X₃ n) : (F.append hS G).factors = F.factors ++ G.factors :=
  (exists_append hS F G).choose_spec.1

/-- The stages are the direct images of the subobject flag followed by the inverse
images of the quotient flag, omitting the initial zero of the quotient flag. -/
@[simp]
lemma stages_append (F : FiniteFlag E P S.X₁ m) (hS : E.Conflation S)
    (G : FiniteFlag E P S.X₃ n) :
    letI := (E.isKernelCokernelPair S hS).mono_f
    (F.append hS G).stages = F.stages.map (Subobject.map S.f).obj ++
      G.stages.map (Subobject.pullbackAlong S.g
          (fun j ↦ E.hasPullbacks_deflations.hasPullback j (E.isDeflation_g hS))) :=
  (exists_append hS F G).choose_spec.2

section Refinement

variable {Q : ObjectProperty C} {X : C} (F : FiniteFlag E Q X n) {k : Fin n → ℕ}
  (G : ∀ i, FiniteFlag E P (F.piece i) (k i))

private theorem exists_refinement :
    ∃ H : FiniteFlag E P X (∑ i, k i),
      H.factors = (List.ofFn fun i ↦ (G i).factors).flatten ∧
      H.stages = (List.ofFn fun i ↦ F.liftedStages i (G i)).flatten := by
  let blocks := List.ofFn fun i ↦ (G i).factors
  let stages := List.ofFn fun i ↦ F.liftedStages i (G i)
  have aux (i : Fin (n + 1)) :
      ∃ H : FiniteFlag E P (F.filtration.obj i) ((List.ofFn k).take i.val).sum,
        H.factors = (blocks.take i.val).flatten ∧
        H.stages.map (Subobject.map (F.filtration.ι.app i)).obj =
          (stages.take i.val).flatten := by
    induction i using Fin.induction with
    | zero => exact ⟨nil E P F.bottom, by simp, by simp⟩
    | succ i ih =>
      obtain ⟨H, hf, hs⟩ := ih
      rw [Fin.val_succ, List.take_succ_eq_append_getElem (by simp), List.sum_append,
        List.sum_singleton, List.getElem_ofFn]
      obtain ⟨K, hK, hK'⟩ := exists_append (F.conflation i) H (G i)
      refine ⟨K, hK.trans ?_, (congrArg (List.map _) hK').trans ?_⟩
      · rw [hf, List.take_succ_eq_append_getElem (l := blocks)
          (by simp [blocks]), List.flatten_append, List.flatten_singleton]
        simp only [blocks, List.getElem_ofFn, Fin.val_castSucc]
      · have hu := (FilteredObject.mk X F.filtration).stepMap_stepι
          (homOfLE (Fin.castSucc_le_succ i))
        simp only [← FilteredObject.filtration_ι_app] at hu
        simp only [List.map_append, List.map_map, Function.comp_def, ← Subobject.map_comp, hu, hs]
        rw [List.take_succ_eq_append_getElem (l := stages) (by simp [stages]),
          List.flatten_append, List.flatten_singleton]
        simp only [stages, List.getElem_ofFn, Fin.val_castSucc, liftedStages,
          List.map_map, Function.comp_def]
  have := F.top
  obtain ⟨H, hf, hs⟩ := aux (Fin.last n)
  rw [← Fin.sum_ofFn, ← List.take_of_length_le
    (l := List.ofFn k) (i := n) (by simp)]
  refine ⟨H.ofIso (asIso (F.filtration.ι.app (Fin.last n))), ?_, ?_⟩
  · simpa only [factors_ofIso, Fin.val_last, List.take_of_length_le
      (l := blocks) (i := n) (by simp [blocks])] using hf
  · simpa only [stages_ofIso, asIso_hom, Fin.val_last, List.take_of_length_le
      (l := stages) (i := n) (by simp [stages])] using hs

/-- Replace each quotient by its chosen flag. The new length is the sum of the block
lengths, which may vary and may be zero. -/
noncomputable def refinement : FiniteFlag E P X (∑ i, k i) :=
  (F.exists_refinement G).choose

/-- Refinement reads the factors of each block in the order of the original flag. -/
@[simp]
lemma factors_refinement :
    (F.refinement G).factors = (List.ofFn fun i ↦ (G i).factors).flatten :=
  (F.exists_refinement G).choose_spec.1

/-- Refinement inserts the inverse images of the chosen intermediate subobjects. -/
@[simp]
lemma stages_refinement :
    (F.refinement G).stages = (List.ofFn fun i ↦ F.liftedStages i (G i)).flatten :=
  (F.exists_refinement G).choose_spec.2

end Refinement

end CategoryTheory.ObjectProperty.FiniteFlag
