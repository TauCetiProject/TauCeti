/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Filtration.FiniteFlag.Snoc
public import TauCeti.CategoryTheory.Subobject.InverseImage
public import Mathlib.Algebra.BigOperators.Fin
import TauCeti.CategoryTheory.Exact.BaseChange
import TauCeti.Data.List.OfFn

/-!
# Concatenating finite flags along a conflation

Filter the middle object first by the flag of the subobject, then by the inverse images
of the stages of the quotient flag. Pulling back the last inclusion in the quotient flag
reduces the construction to a shorter flag followed by a single extension. Iterating
concatenation refines a flag by prescribed flags on its individual quotients.
The pullback argument uses `TauCeti.ExactStructure.conflation_baseChange` and
`TauCeti.ExactStructure.conflation_comp_of_isPullback` for the chosen exact structure.
Only pullbacks of deflations are needed. The construction preserves the chosen quotient
objects, even for a property that distinguishes isomorphic objects. The formulas for
isomorphism classes follow by applying `toSkeleton`.
-/

public section

namespace TauCeti.ExactStructure.FiniteFlag

open CategoryTheory CategoryTheory.Limits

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
      List.ofFn H.piece = List.ofFn F.piece ++ (List.ofFn G.piece).take i.val ∧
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
    rw [G.filtration.stepMap_ι_app f] at prev
    obtain ⟨H, hf, hs⟩ := ih prev
    have h := E.conflation_comp_of_isPullback (G.conflation i) hp t
    refine ⟨H.snoc h (G.factor i), ?_, ?_⟩
    · rw [piece_snoc, List.ofFn_succ', List.concat_eq_append, Fin.val_succ,
        List.take_succ_eq_append_getElem (by simp)]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, List.getElem_ofFn]
      rw [← List.append_assoc]
      exact congrArg (· ++ [G.piece i]) hf
    · rw [stages_snoc, List.map_append]
      simp only [List.map_map, Function.comp_def, ← Subobject.map_comp]
      rw [hs, Fin.val_succ, List.take_succ_eq_append_getElem (by simp)]
      simp only [getElem_stages, Fin.val_castSucc, List.map_append, List.append_assoc,
        List.map_singleton, Subobject.map_top, Subobject.pullbackAlong_mk _ sq]

private theorem exists_append (hS : E.Conflation S) (F : FiniteFlag E P S.X₁ m)
    (G : FiniteFlag E P S.X₃ n) :
    letI := (E.isKernelCokernelPair S hS).mono_f
    ∃ H : FiniteFlag E P S.X₂ (m + n), H.piece = Fin.append F.piece G.piece ∧
      H.stages = F.stages.map (Subobject.map S.f).obj ++
        G.stages.map (Subobject.pullbackAlong S.g
          (fun j ↦ E.hasPullbacks_deflations.hasPullback j (E.isDeflation_g hS))) := by
  have := (E.isKernelCokernelPair S hS).mono_f
  have := G.top
  let u := G.filtration.ι.app (Fin.last n)
  have := E.hasPullbacks_deflations.hasPullback u (E.isDeflation_g hS)
  obtain ⟨H, hf, hs⟩ := exists_prefix hS F G (Fin.last n) (IsPullback.of_hasPullback S.g u)
  refine ⟨H.ofIso (asIso (pullback.fst S.g u)), ?_, ?_⟩
  · apply List.ofFn_injective
    simpa only [piece_ofIso, Fin.val_last, List.ofFn_fin_append,
      List.take_of_length_le (List.length_ofFn (f := G.piece)).le] using hf
  · simpa only [stages_ofIso, asIso_hom, Fin.val_last,
      List.take_of_length_le G.length_stages.le] using hs

/-- Concatenate flags along a conflation, starting with the flag on the subobject
and continuing with the inverse images of the quotient flag. -/
noncomputable def append (F : FiniteFlag E P S.X₁ m) (hS : E.Conflation S)
    (G : FiniteFlag E P S.X₃ n) : FiniteFlag E P S.X₂ (m + n) :=
  (exists_append hS F G).choose

/-- Concatenation preserves the chosen quotients of both flags in order. -/
@[simp]
lemma piece_append (F : FiniteFlag E P S.X₁ m) (hS : E.Conflation S)
    (G : FiniteFlag E P S.X₃ n) :
    (F.append hS G).piece = Fin.append F.piece G.piece :=
  (exists_append hS F G).choose_spec.1

/-- The subobject factors precede the quotient factors, with each order preserved. -/
@[simp]
lemma factors_append (F : FiniteFlag E P S.X₁ m) (hS : E.Conflation S)
    (G : FiniteFlag E P S.X₃ n) : (F.append hS G).factors = F.factors ++ G.factors := by
  rw [factors_def, List.ofFn_comp', piece_append, List.ofFn_fin_append, List.map_append]
  simp only [List.map_ofFn, Function.comp_def, factors_def]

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
      List.ofFn H.piece = (List.ofFn fun i ↦ List.ofFn (G i).piece).flatten ∧
      H.stages = (List.ofFn fun i ↦ F.liftedStages i (G i)).flatten := by
  let blocks := List.ofFn fun i ↦ List.ofFn (G i).piece
  let stages := List.ofFn fun i ↦ F.liftedStages i (G i)
  have aux (i : Fin (n + 1)) :
      ∃ H : FiniteFlag E P (F.filtration.obj i) ((List.ofFn k).take i.val).sum,
        List.ofFn H.piece = (blocks.take i.val).flatten ∧
        H.stages.map (Subobject.map (F.filtration.ι.app i)).obj =
          (stages.take i.val).flatten := by
    induction i using Fin.induction with
    | zero => exact ⟨nil E P F.bottom, by simp, by simp⟩
    | succ i ih =>
      obtain ⟨H, hf, hs⟩ := ih
      rw [Fin.val_succ, List.take_succ_eq_append_getElem (by simp), List.sum_append,
        List.sum_singleton, List.getElem_ofFn]
      refine ⟨H.append (F.conflation i) (G i), ?_, ?_⟩
      · rw [piece_append, List.ofFn_fin_append, hf, List.take_succ_eq_append_getElem (l := blocks)
          (by simp [blocks]), List.flatten_append, List.flatten_singleton]
        simp only [blocks, List.getElem_ofFn, Fin.val_castSucc]
      · rw [stages_append]
        simp only [List.map_append, List.map_map, Function.comp_def, ← Subobject.map_comp,
          Filtration.stepMap_ι_app, hs]
        rw [List.take_succ_eq_append_getElem (l := stages) (by simp [stages]),
          List.flatten_append, List.flatten_singleton]
        simp only [stages, List.getElem_ofFn, Fin.val_castSucc, liftedStages,
          List.map_map, Function.comp_def]
  have := F.top
  obtain ⟨H, hf, hs⟩ := aux (Fin.last n)
  rw [← Fin.sum_ofFn, ← List.take_of_length_le
    (l := List.ofFn k) (i := n) (by simp)]
  refine ⟨H.ofIso (asIso (F.filtration.ι.app (Fin.last n))), ?_, ?_⟩
  · simpa only [piece_ofIso, Fin.val_last, List.take_of_length_le
      (l := blocks) (i := n) (by simp [blocks])] using hf
  · simpa only [stages_ofIso, asIso_hom, Fin.val_last, List.take_of_length_le
      (l := stages) (i := n) (by simp [stages])] using hs

/-- Replace each quotient by its chosen flag. The new length is the sum of the block
lengths, which may vary and may be zero. -/
noncomputable def refinement : FiniteFlag E P X (∑ i, k i) :=
  (F.exists_refinement G).choose

/-- The chosen quotients of the refinement form the concatenation of the blocks. -/
@[simp]
lemma ofFn_piece_refinement :
    List.ofFn (F.refinement G).piece = (List.ofFn fun i ↦ List.ofFn (G i).piece).flatten :=
  (F.exists_refinement G).choose_spec.1

/-- Position `j` of block `i` retains its original quotient object. -/
@[simp]
lemma piece_refinement (i : Fin n) (j : Fin (k i)) :
    (F.refinement G).piece (finSigmaFinEquiv ⟨i, j⟩) = (G i).piece j := by
  have h := List.getElem?_flatten_ofFn (fun p ↦ (G p).piece) i j
  rw [← ofFn_piece_refinement] at h
  simpa only [List.getElem?_ofFn, dite_eq_left (Fin.isLt _), Fin.eta, Option.some.injEq] using h

/-- Refinement reads the factors of each block in the order of the original flag. -/
@[simp]
lemma factors_refinement :
    (F.refinement G).factors = (List.ofFn fun i ↦ (G i).factors).flatten := by
  rw [factors_def, List.ofFn_comp', ofFn_piece_refinement, List.map_flatten]
  simp only [List.map_ofFn, Function.comp_def, factors_def]

/-- Refinement inserts the inverse images of the chosen intermediate subobjects. -/
@[simp]
lemma stages_refinement :
    (F.refinement G).stages = (List.ofFn fun i ↦ F.liftedStages i (G i)).flatten :=
  (F.exists_refinement G).choose_spec.2

end Refinement

end TauCeti.ExactStructure.FiniteFlag
