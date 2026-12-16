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
import Mathlib.Data.Fin.Tuple.Take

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

/-- Inside a pullback of a quotient stage, earlier projections are those of the
subobject flag, then composites of pullback projections with quotient maps. -/
private def PrefixProjections (F : FiniteFlag E P S.X₁ m) (G : FiniteFlag E P S.X₃ n)
    {D : C} {k : ℕ} (H : FiniteFlag E P D k) (d : D ⟶ S.X₂) : Prop :=
  (∀ (a : Fin m) (j : Fin k), j.val = a.val → ∀ {Y : C} (f : S.X₂ ⟶ Y),
    H.projection j (d ≫ f) = F.projection a (S.f ≫ f)) ∧
  ∀ (b : Fin n) (j : Fin k), j.val = m + b.val →
    ∃ (Z : C) (l : Z ⟶ S.X₂) (r : Z ⟶ G.filtration.obj b.succ),
      IsPullback l r S.g (G.filtration.ι.app b.succ) ∧
      ∀ {Y : C} (f : S.X₂ ⟶ Y),
        H.projection j (d ≫ f) = ⟨_, BinaryFan.mk (l ≫ f) (r ≫ G.π b)⟩

private theorem PrefixProjections.snoc {F : FiniteFlag E P S.X₁ m} {G : FiniteFlag E P S.X₃ n}
    {i : Fin n} {D : C} {d : D ⟶ S.X₂} {p : D ⟶ G.filtration.obj i.succ}
    (sq : IsPullback d p S.g (G.filtration.ι.app i.succ))
    {Z : C} {u : Z ⟶ D} {w : u ≫ p ≫ G.π i = 0}
    (h : E.Conflation (ShortComplex.mk u (p ≫ G.π i) w))
    {H : FiniteFlag E P Z (m + i.val)} (hp : PrefixProjections (S := S) F G H (u ≫ d)) :
    PrefixProjections (S := S) F G (H.snoc h (G.factor i)) d := by
  constructor
  · intro a j hj Y f
    cases j using Fin.lastCases with
    | last =>
      simp only [Fin.val_last] at hj
      omega
    | cast j =>
      simpa only [projection_snoc, Fin.snoc_castSucc, Category.assoc] using hp.1 a j hj f
  · intro b j hj
    cases j using Fin.lastCases with
    | last =>
      have hb : i = b := Fin.ext (Nat.add_left_cancel hj)
      subst b
      exact ⟨_, d, p, sq, fun f ↦ by simp only [projection_snoc, Fin.snoc_last]⟩
    | cast j =>
      obtain ⟨W, l, r, t, e⟩ := hp.2 b j hj
      refine ⟨W, l, r, t, fun f ↦ ?_⟩
      simpa only [projection_snoc, Fin.snoc_castSucc, Category.assoc] using e f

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
          (fun j ↦ E.hasPullbacks_deflations.hasPullback j (E.isDeflation_g hS))) ∧
      PrefixProjections (S := S) F G H d := by
  have := (E.isKernelCokernelPair S hS).mono_f
  induction i using Fin.induction generalizing D with
  | zero =>
    have h := E.conflation_baseChange hS sq
    rw [baseChange_def] at h
    have : IsIso (baseChangeι S sq) :=
      KernelFork.IsLimit.isIso_ι _ (E.isKernelCokernelPair _ h).fIsKernel
        (G.bottom.eq_of_tgt _ _)
    simp only [Fin.val_zero, Nat.add_zero]
    refine ⟨F.ofIso (asIso (baseChangeι S sq)), by simp, ?_, ?_, ?_⟩
    · simp [List.map_map, Function.comp_def, ← Subobject.map_comp]
    · intro a j hj Y f
      obtain rfl := Fin.ext hj.symm
      simp
    · intro b j hj
      omega
  | succ i ih =>
    have : Mono d := sq.mono_fst_of_mono
    let u := G.filtration.flagStep i
    have hp := E.conflation_baseChange hS sq
    rw [baseChange_def] at hp
    have : HasPullback p u := E.hasPullbacks_deflations.hasPullback u (E.isDeflation_g hp)
    have t := IsPullback.of_hasPullback p u
    have prev := t.paste_horiz sq
    rw [G.filtration.flagStep_ι_app i] at prev
    simp only [Fin.val_castSucc] at ih
    obtain ⟨H, hf, hs, hπ⟩ := ih prev
    have h := E.conflation_comp_of_isPullback (G.conflation i) hp t
    refine ⟨H.snoc h (G.factor i), ?_, ?_, hπ.snoc sq h⟩
    · simp only [piece_snoc, List.ofFn_succ', List.concat_eq_append, Fin.snoc_castSucc,
        Fin.snoc_last, Fin.val_succ, List.take_succ_ofFn, ← List.append_assoc]
      exact congrArg (· ++ [G.piece i]) hf
    · simp only [stages_snoc, List.map_append, List.map_map, Function.comp_def,
        ← Subobject.map_comp, hs, Fin.val_succ]
      simp [stages_def, List.take_succ_ofFn, Subobject.pullbackAlong_mk _ sq]

private theorem exists_append (hS : E.Conflation S) (F : FiniteFlag E P S.X₁ m)
    (G : FiniteFlag E P S.X₃ n) :
    letI := (E.isKernelCokernelPair S hS).mono_f
    ∃ H : FiniteFlag E P S.X₂ (m + n), H.piece = Fin.append F.piece G.piece ∧
      H.stages = F.stages.map (Subobject.map S.f).obj ++
        G.stages.map (Subobject.pullbackAlong S.g
          (fun j ↦ E.hasPullbacks_deflations.hasPullback j (E.isDeflation_g hS))) ∧
      (∀ i : Fin m, ∀ {Y : C} (f : S.X₂ ⟶ Y),
        H.projection (i.castAdd n) f = F.projection i (S.f ≫ f)) ∧
      ∀ i : Fin n, ∃ (Z : C) (l : Z ⟶ S.X₂) (r : Z ⟶ G.filtration.obj i.succ),
        IsPullback l r S.g (G.filtration.ι.app i.succ) ∧
        ∀ {Y : C} (f : S.X₂ ⟶ Y),
          H.projection (i.natAdd m) f = ⟨_, BinaryFan.mk (l ≫ f) (r ≫ G.π i)⟩ := by
  have := (E.isKernelCokernelPair S hS).mono_f
  have := G.top
  let u := G.filtration.ι.app (Fin.last n)
  have := E.hasPullbacks_deflations.hasPullback u (E.isDeflation_g hS)
  obtain ⟨H, hf, hs, hl, hr⟩ := exists_prefix hS F G (Fin.last n) (IsPullback.of_hasPullback S.g u)
  refine ⟨H.ofIso (asIso (pullback.fst S.g u)), ?_, ?_, ?_, ?_⟩
  · apply List.ofFn_injective
    simpa only [piece_ofIso, Fin.val_last, List.ofFn_fin_append,
      List.take_of_length_le (List.length_ofFn (f := G.piece)).le] using hf
  · simpa only [stages_ofIso, asIso_hom, Fin.val_last,
      List.take_of_length_le G.length_stages.le] using hs
  · intro i Y f
    simpa only [projection_ofIso, asIso_hom] using hl i (i.castAdd n) rfl f
  · intro i
    simpa only [projection_ofIso, asIso_hom] using hr i (i.natAdd m) rfl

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
  (exists_append hS F G).choose_spec.2.1

/-- A stage of the subobject flag keeps its projection under concatenation. -/
@[simp]
lemma projection_append_left (F : FiniteFlag E P S.X₁ m) (hS : E.Conflation S)
    (G : FiniteFlag E P S.X₃ n) (i : Fin m) {Y : C} (f : S.X₂ ⟶ Y) :
    (F.append hS G).projection (i.castAdd n) f = F.projection i (S.f ≫ f) :=
  (exists_append hS F G).choose_spec.2.2.1 i f

/-- On the quotient side, pull back the stage inclusion, then compose the map to
that stage with its given projection. The same square works for every `f`. -/
lemma projection_append_right (F : FiniteFlag E P S.X₁ m) (hS : E.Conflation S)
    (G : FiniteFlag E P S.X₃ n) (i : Fin n) :
    ∃ (Z : C) (l : Z ⟶ S.X₂) (r : Z ⟶ G.filtration.obj i.succ),
      IsPullback l r S.g (G.filtration.ι.app i.succ) ∧
      ∀ {Y : C} (f : S.X₂ ⟶ Y),
        (F.append hS G).projection (i.natAdd m) f = ⟨_, BinaryFan.mk (l ≫ f) (r ≫ G.π i)⟩ :=
  (exists_append hS F G).choose_spec.2.2.2 i

section Refinement

variable {Q : ObjectProperty C} {X : C} (F : FiniteFlag E Q X n) {k : Fin n → ℕ}
  (G : ∀ i, FiniteFlag E P (F.piece i) (k i))

/-- Each position of a completed block comes from the pullback of its stage
along the corresponding quotient map of the outer flag. -/
private def BlockProjections (t : ℕ) {D : C} {m : ℕ} (H : FiniteFlag E P D m) (d : D ⟶ X) : Prop :=
  ∀ (a : Fin n) (b : Fin (k a)), a.val < t →
    ∃ j : Fin m, j.val = ((List.ofFn k).take a.val).sum + b.val ∧
    ∃ (Z : C) (l : Z ⟶ F.filtration.obj a.succ) (r : Z ⟶ (G a).filtration.obj b.succ),
      IsPullback l r (F.π a) ((G a).filtration.ι.app b.succ) ∧
      H.projection j d = ⟨_, BinaryFan.mk (l ≫ F.filtration.ι.app a.succ) (r ≫ (G a).π b)⟩

private theorem BlockProjections.append (i : Fin n)
    {H : FiniteFlag E P (F.filtration.obj i.castSucc) ((List.ofFn k).take i.val).sum}
    (hp : F.BlockProjections G i.val H (F.filtration.ι.app i.castSucc)) :
    F.BlockProjections G (i.val + 1) (H.append (F.conflation i) (G i))
      (F.filtration.ι.app i.succ) := by
  intro a b ha
  rcases Nat.lt_succ_iff_lt_or_eq.mp ha with h | h
  · obtain ⟨j, hj, Z, l, r, sq, e⟩ := hp a b h
    refine ⟨j.castAdd (k i), hj, Z, l, r, sq, ?_⟩
    simpa only [projection_append_left, Filtration.flagStep_ι_app] using e
  · obtain rfl := Fin.ext h
    obtain ⟨Z, l, r, sq, e⟩ := H.projection_append_right (F.conflation a) (G a) b
    exact ⟨b.natAdd _, rfl, Z, l, r, sq, e _⟩

private theorem exists_refinement :
    ∃ H : FiniteFlag E P X (∑ i, k i),
      List.ofFn H.piece = (List.ofFn fun i ↦ List.ofFn (G i).piece).flatten ∧
      H.stages = (List.ofFn fun i ↦ F.liftedStages i (G i)).flatten ∧
      F.BlockProjections G n H (𝟙 X) := by
  have aux (i : Fin (n + 1)) :
      ∃ H : FiniteFlag E P (F.filtration.obj i) ((List.ofFn k).take i.val).sum,
        List.ofFn H.piece = ((List.ofFn fun a ↦ List.ofFn (G a).piece).take i.val).flatten ∧
        H.stages.map (Subobject.map (F.filtration.ι.app i)).obj =
          ((List.ofFn fun a ↦ F.liftedStages a (G a)).take i.val).flatten ∧
        F.BlockProjections G i.val H (F.filtration.ι.app i) := by
    induction i using Fin.induction with
    | zero => exact ⟨nil E P F.bottom, by simp, by simp, fun _ _ h ↦ (Nat.not_lt_zero _ h).elim⟩
    | succ i ih =>
      simp only [Fin.val_castSucc] at ih
      obtain ⟨H, hf, hs, hp⟩ := ih
      rw [Fin.val_succ, List.take_succ_ofFn k i, List.sum_append, List.sum_singleton]
      simp only [List.take_succ_ofFn, List.flatten_append, List.flatten_singleton]
      refine ⟨H.append (F.conflation i) (G i), ?_, ?_, BlockProjections.append F G i hp⟩
      · simp only [piece_append, List.ofFn_fin_append, hf]
      · simp only [stages_append, List.map_append, List.map_map, Function.comp_def,
          ← Subobject.map_comp, Filtration.flagStep_ι_app, hs, liftedStages]
  have := F.top
  obtain ⟨H, hf, hs, hp⟩ := aux (Fin.last n)
  rw [← Fin.sum_ofFn, ← List.take_of_length_le (l := List.ofFn k) (i := n) (by simp)]
  refine ⟨H.ofIso (asIso (F.filtration.ι.app (Fin.last n))), ?_, ?_, ?_⟩
  · simpa [List.take_of_length_le] using hf
  · simpa [List.take_of_length_le] using hs
  · simpa only [BlockProjections, projection_ofIso, asIso_hom, Category.comp_id, Fin.val_last]
      using hp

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
  simpa [← ofFn_piece_refinement, -finSigmaFinEquiv_apply] using
    List.getElem?_flatten_ofFn (fun p ↦ (G p).piece) i j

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
  (F.exists_refinement G).choose_spec.2.1

/-- In block `i`, the projection at position `j` is the pullback projection followed
by the prescribed quotient map in the block. The stage inclusion factors through
the upper endpoint of the block. -/
lemma projection_refinement (i : Fin n) (j : Fin (k i)) :
    ∃ (Z : C) (l : Z ⟶ F.filtration.obj i.succ) (r : Z ⟶ (G i).filtration.obj j.succ),
      IsPullback l r (F.π i) ((G i).filtration.ι.app j.succ) ∧
      (F.refinement G).projection (finSigmaFinEquiv ⟨i, j⟩) (𝟙 X) =
        ⟨_, BinaryFan.mk (l ≫ F.filtration.ι.app i.succ) (r ≫ (G i).π j)⟩ := by
  obtain ⟨a, ha, h⟩ := (F.exists_refinement G).choose_spec.2.2 i j i.isLt
  have he : a = finSigmaFinEquiv (n := k) ⟨i, j⟩ := by
    apply Fin.ext
    simp only [ha, ← Fin.ofFn_take_eq_take_ofFn i.isLt.le,
      List.sum_ofFn, finSigmaFinEquiv_apply, Fin.take]
  exact he ▸ h

end Refinement

end TauCeti.ExactStructure.FiniteFlag
