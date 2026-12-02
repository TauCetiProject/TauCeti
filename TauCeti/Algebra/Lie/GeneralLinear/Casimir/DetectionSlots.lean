/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.GeneralLinear.Casimir.DetectionDual

import Mathlib.Data.List.FinRange
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Coordinates and sections of detection tensors

Matrix-unit contractions give a linear equivalence between the actual tensor
tower and its finite coefficient arrays. Keeping an arbitrary matrix index
free in such an array defines a section with values in the actual degree-one
tensor. On an orthogonal layer every section comes from the first layer.
-/

public section

namespace TauCeti

open Matrix Submodule

attribute [local instance 100] LieRing.ofAssociativeRing

section Coordinates

universe u

variable {J : Type*} {V M : ModuleCat.{u} ℂ} [Module.Finite ℂ V]

private def finTupleUncurry (J N : Type*) [AddCommGroup N] [Module ℂ N] (t : ℕ) :
    (J → (Fin t → J) → N) ≃ₗ[ℂ] ((Fin (t + 1) → J) → N) where
  toFun f w := f (w 0) (Fin.tail w)
  invFun f p w := f (Fin.cons p w)
  left_inv f := by ext p w; simp
  right_inv f := by ext w; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Contraction against tuples of basis elements gives coordinates of the actual tensor tower. -/
noncomputable def detectionTensorCoordinates (b : Module.Basis J ℂ V) :
    (t : ℕ) → detectionTensorSpace V M t ≃ₗ[ℂ] ((Fin t → J) → M)
  | 0 => (LinearEquiv.funUnique (Fin 0 → J) ℂ M).symm
  | t + 1 => dualTensorHomEquiv ℂ V (detectionTensorSpace V M t) ≪≫ₗ
      (b.constr ℂ).symm ≪≫ₗ
      LinearEquiv.piCongrRight (fun _ ↦ detectionTensorCoordinates b t) ≪≫ₗ
      finTupleUncurry J M t

/-- The zero-degree coordinate array is constant. -/
theorem detectionTensorCoordinates_zero (b : Module.Basis J ℂ V)
    (z : detectionTensorSpace V M 0) (w : Fin 0 → J) :
    detectionTensorCoordinates b 0 z w = z := by
  rw [detectionTensorCoordinates]
  rfl

/-- Computing tensor coordinates contracts the leading slot and then the remaining slots. -/
theorem detectionTensorCoordinates_succ (b : Module.Basis J ℂ V) (t : ℕ)
    (z : detectionTensorSpace V M (t + 1)) (w : Fin (t + 1) → J) :
    detectionTensorCoordinates b (t + 1) z w =
      detectionTensorCoordinates b t
        (dualTensorHom ℂ V (detectionTensorSpace V M t) z (b (w 0))) (Fin.tail w) := by
  rw [detectionTensorCoordinates]
  have h := (dualTensorHomEquiv ℂ V (detectionTensorSpace V M t)).congr_arg
    (dualTensorHomEquiv_symm_dualTensorHom (R := ℂ) z)
  rw [LinearEquiv.apply_symm_apply] at h
  change detectionTensorCoordinates b t
    ((dualTensorHomEquiv ℂ V (detectionTensorSpace V M t) z) (b (w 0))) (Fin.tail w) = _
  rw [← h]

end Coordinates

section MatrixSlots

universe un uh

variable {n : Type un} {H : Type uh} [Fintype n] [DecidableEq n]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ρ : Matrix n n ℂ →ₗ⁅ℂ⁆ Module.End ℂ H} {ε : n → Bool} {x : H}

private noncomputable def matrixUnitBasis :
    Module.Basis (n × n) ℂ (ULift.{uh} (Matrix n n ℂ)) :=
  (Matrix.stdBasis ℂ n n).map ULift.moduleEquiv.symm

/-- The coefficient array of an actual detection tensor, with the lift removed from the
values in the cyclic span. The order of the coordinates is the order of contraction. -/
noncomputable def glBlockDetectionCoordinates (ρ : Matrix n n ℂ →ₗ⁅ℂ⁆ Module.End ℂ H)
    (ε : n → Bool) (x : H) (t : ℕ) :
    glBlockDetectionSpace ρ ε x t ≃ₗ[ℂ] ((Fin t → n × n) → glBlockSpan ρ ε x) :=
  detectionTensorCoordinates matrixUnitBasis t ≪≫ₗ
    LinearEquiv.piCongrRight (fun _ ↦ ULift.moduleEquiv)

-- Keep the lifted cyclic span out of the statements that use the coordinates.
private theorem coordinates_apply (t : ℕ) (z : glBlockDetectionSpace ρ ε x t)
    (w : Fin t → n × n) :
    glBlockDetectionCoordinates ρ ε x t z w =
      (detectionTensorCoordinates (matrixUnitBasis (n := n)) t z w).down := by
  unfold glBlockDetectionCoordinates
  rfl

/-- The zero-degree coordinate is just the vector in the cyclic span. -/
theorem glBlockDetectionCoordinates_zero (z : glBlockDetectionSpace ρ ε x 0)
    (w : Fin 0 → n × n) :
    glBlockDetectionCoordinates ρ ε x 0 z w = z.down := by
  rw [coordinates_apply, detectionTensorCoordinates_zero]

/-- The leading matrix-unit contraction agrees with the leading coordinate of the array. -/
theorem glBlockDetectionCoordinates_succ (t : ℕ)
    (z : glBlockDetectionSpace ρ ε x (t + 1)) (w : Fin (t + 1) → n × n) :
    glBlockDetectionCoordinates ρ ε x (t + 1) z w =
      glBlockDetectionCoordinates ρ ε x t
        (dualTensorHom ℂ (ULift.{uh} (Matrix n n ℂ)) (glBlockDetectionSpace ρ ε x t) z
          ⟨single (w 0).1 (w 0).2 1⟩) (Fin.tail w) := by
  rw [coordinates_apply, coordinates_apply, detectionTensorCoordinates_succ]
  unfold matrixUnitBasis
  rw [Module.Basis.map_apply, Matrix.stdBasis_eq_single]
  rfl

/-- The coordinates of the actual detector are the old word projections in reversed order. -/
theorem glBlockDetectionCoordinates_projection [(glBlockSpan ρ ε x).HasOrthogonalProjection]
    (t : ℕ) (w : Fin t → n × n) (y : H) :
    glBlockDetectionCoordinates ρ ε x t (glBlockDetection ρ ε x t y) w =
      glBlockWordProjectionList ρ ε x (List.ofFn w).reverse y := by
  induction t generalizing y with
  | zero =>
    rw [glBlockDetectionCoordinates_zero, glBlockDetection_zero_apply, List.ofFn_zero,
      List.reverse_nil, glBlockWordProjection_nil]
  | succ t ih =>
    rw [glBlockDetectionCoordinates_succ, glBlockDetection_contract, ih, List.ofFn_succ,
      List.reverse_cons, glBlockWordProjection_append_single]
    rfl

/-- Reordering slots is a linear automorphism of the actual tensor tower. -/
noncomputable def glBlockDetectionPermute (ρ : Matrix n n ℂ →ₗ⁅ℂ⁆ Module.End ℂ H)
    (ε : n → Bool) (x : H) {t : ℕ} (σ : Equiv.Perm (Fin t)) :
    glBlockDetectionSpace ρ ε x t ≃ₗ[ℂ] glBlockDetectionSpace ρ ε x t :=
  glBlockDetectionCoordinates ρ ε x t ≪≫ₗ
    LinearEquiv.funCongrLeft ℂ (glBlockSpan ρ ε x) (Equiv.arrowCongr σ.symm (Equiv.refl _)) ≪≫ₗ
    (glBlockDetectionCoordinates ρ ε x t).symm

/-- Slot permutation acts by precomposition of the coordinate tuple. -/
theorem glBlockDetectionCoordinates_permute {t : ℕ} (σ : Equiv.Perm (Fin t))
    (z : glBlockDetectionSpace ρ ε x t) (w : Fin t → n × n) :
    glBlockDetectionCoordinates ρ ε x t (glBlockDetectionPermute ρ ε x σ z) w =
      glBlockDetectionCoordinates ρ ε x t z (w ∘ σ) := by
  unfold glBlockDetectionPermute
  simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  rfl

/-- Keep slot `i` free and fix the remaining matrix-unit coordinates to `w`.
The result lies in the actual degree-one tensor space. -/
noncomputable def glBlockDetectionSection (ρ : Matrix n n ℂ →ₗ⁅ℂ⁆ Module.End ℂ H)
    (ε : n → Bool) (x : H) {s : ℕ} (i : Fin (s + 1)) (w : Fin s → n × n) :
    glBlockDetectionSpace ρ ε x (s + 1) →ₗ[ℂ] glBlockDetectionSpace ρ ε x 1 :=
  (glBlockDetectionCoordinates ρ ε x 1).symm.toLinearMap.comp
    ((LinearMap.funLeft ℂ (glBlockSpan ρ ε x) (fun p : Fin 1 → n × n ↦
      i.insertNth (p 0) w)).comp (glBlockDetectionCoordinates ρ ε x (s + 1)).toLinearMap)

/-- A covariance formula for a section: read its free slot in the input array. -/
theorem glBlockDetectionCoordinates_section {s : ℕ} (i : Fin (s + 1)) (w : Fin s → n × n)
    (z : glBlockDetectionSpace ρ ε x (s + 1)) (p : Fin 1 → n × n) :
    glBlockDetectionCoordinates ρ ε x 1 (glBlockDetectionSection ρ ε x i w z) p =
      glBlockDetectionCoordinates ρ ε x (s + 1) z (i.insertNth (p 0) w) := by
  unfold glBlockDetectionSection
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  rfl

private theorem wordProjection_perm [(glBlockSpan ρ ε x).HasOrthogonalProjection]
    (hρ : IsSignatureAdjointOn ρ ε (fun _ _ ↦ True)) {y : H} {w w' : List (n × n)}
    (h : w.Perm w') (hy : y ∈ (glBlockFiltration ρ ε x (w.length - 1))ᗮ) :
    glBlockWordProjectionList ρ ε x w y = glBlockWordProjectionList ρ ε x w' y := by
  suffices hpre : ∀ pre : List (n × n),
      y ∈ (glBlockFiltration ρ ε x (pre.length + w.length - 1))ᗮ →
        glBlockWordProjectionList ρ ε x (pre ++ w) y =
          glBlockWordProjectionList ρ ε x (pre ++ w') y by
    simpa using hpre [] (by simpa using hy)
  clear hy
  induction h with
  | nil => simp
  | @cons p w w' _ ih =>
    intro pre hy
    have hv : y ∈ (glBlockFiltration ρ ε x ((pre ++ [p]).length + w.length - 1))ᗮ := by
      convert hy using 3
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    simpa only [List.append_assoc, List.singleton_append] using ih (pre ++ [p]) hv
  | swap p q w =>
    intro pre hy
    have hv : y ∈ (glBlockFiltration ρ ε x (pre.length + w.length + 1))ᗮ := by
      convert hy using 3
      simp only [List.length_cons]
      omega
    have hlen (a b : n × n) : (pre ++ a :: b :: w).length = pre.length + w.length + 2 := by
      simp [Nat.add_assoc]
    rw [glBlockWordProjectionList_eq _ _ (hlen q p), glBlockWordProjectionList_eq _ _ (hlen p q)]
    exact glBlockWordProjection_swap_adjacent hρ pre w q p hv
  | @trans w w' w'' h _ ih ih' =>
    intro pre hy
    exact (ih pre hy).trans (ih' pre (by rwa [← h.length_eq]))

/-- On the degree-`t` orthogonal layer the actual detection tensor is symmetric
in all matrix slots. -/
theorem glBlockDetectionPermute_detection [(glBlockSpan ρ ε x).HasOrthogonalProjection]
    (hρ : IsSignatureAdjointOn ρ ε (fun _ _ ↦ True)) {t : ℕ} {y : H}
    (hy : y ∈ (glBlockFiltration ρ ε x (t - 1))ᗮ) (σ : Equiv.Perm (Fin t)) :
    glBlockDetectionPermute ρ ε x σ (glBlockDetection ρ ε x t y) =
      glBlockDetection ρ ε x t y := by
  apply (glBlockDetectionCoordinates ρ ε x t).injective
  funext w
  rw [glBlockDetectionCoordinates_permute, glBlockDetectionCoordinates_projection,
    glBlockDetectionCoordinates_projection]
  refine wordProjection_perm hρ (by simpa using σ.ofFn_comp_perm w) ?_
  simpa using hy

/-- Reindexing the input by the slot permutation carrying `i` to `j`, while keeping
the order of all other slots, turns the section at `i` into the section at `j`. -/
theorem glBlockDetectionSection_permute {s : ℕ} (i j : Fin (s + 1)) (w : Fin s → n × n)
    (z : glBlockDetectionSpace ρ ε x (s + 1)) :
    glBlockDetectionSection ρ ε x j w
      (glBlockDetectionPermute ρ ε x ((finSuccEquiv' i).trans (finSuccEquiv' j).symm) z) =
        glBlockDetectionSection ρ ε x i w z := by
  apply (glBlockDetectionCoordinates ρ ε x 1).injective
  funext p
  rw [glBlockDetectionCoordinates_section, glBlockDetectionCoordinates_permute,
    glBlockDetectionCoordinates_section]
  apply congrArg (glBlockDetectionCoordinates ρ ε x (s + 1) z)
  symm
  apply Fin.insertNth_eq_iff.mpr
  constructor
  · simp
  · funext k
    simp [Fin.removeNth]

/-- Every one-slot section on a vector orthogonal to the preceding step comes
from the first orthogonal layer via the actual degree-one detector. -/
theorem exists_first_layer_glBlockDetectionSection [(glBlockSpan ρ ε x).HasOrthogonalProjection]
    [(glBlockFiltration ρ ε x 1).HasOrthogonalProjection]
    (hρ : IsSignatureAdjointOn ρ ε (fun _ _ ↦ True))
    {s : ℕ} {y : H} (hy : y ∈ (glBlockFiltration ρ ε x s)ᗮ)
    (i : Fin (s + 1)) (w : Fin s → n × n) :
    ∃ z ∈ glBlockFiltration ρ ε x 1 ⊓ (glBlockSpan ρ ε x)ᗮ,
      glBlockDetectionSection ρ ε x i w (glBlockDetection ρ ε x (s + 1) y) =
        glBlockDetection ρ ε x 1 z := by
  have hperm := glBlockDetectionSection_permute i (Fin.last s) w
    (glBlockDetection ρ ε x (s + 1) y)
  rw [glBlockDetectionPermute_detection hρ (by simpa using hy)] at hperm
  rw [← hperm]
  obtain ⟨z, hz, he⟩ := exists_first_layer_glBlockWordProjection_section hρ hy
    ⟨(List.ofFn w).reverse, by simp⟩
  refine ⟨z, hz, (glBlockDetectionCoordinates ρ ε x 1).injective (funext fun p ↦ ?_)⟩
  rw [glBlockDetectionCoordinates_section, glBlockDetectionCoordinates_projection,
    glBlockDetectionCoordinates_projection, Fin.insertNth_last']
  have hs : List.ofFn (Fin.snoc w (p 0)) = (List.ofFn w).concat (p 0) := by
    rw [List.ofFn_succ']
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
  have hp : List.ofFn p = [p 0] := by rw [List.ofFn_succ, List.ofFn_zero]
  rw [hs, List.concat_eq_append, List.reverse_append, hp]
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  rw [glBlockWordProjectionList_eq _ _ (show (p 0 :: (List.ofFn w).reverse).length = s + 1 by simp),
    glBlockWordProjectionList_eq _ _ (show [p 0].length = 1 by rfl)]
  exact he (p 0)

/-- The single-slot contragredient matrix-unit operator, in the coordinate array
of an actual detection tensor. -/
def glDetectionSlot {S : Type*} [AddCommGroup S] [Module ℂ S]
    {t : ℕ} (i : Fin t) (a b : n) : Module.End ℂ ((Fin t → n × n) → S) where
  toFun f w :=
    (if (w i).2 = a then f (Function.update w i ((w i).1, b)) else 0) -
      if (w i).1 = b then f (Function.update w i (a, (w i).2)) else 0
  map_add' f g := by
    funext w
    change (_ - _ : S) = (_ - _) + (_ - _)
    split_ifs <;> simp <;> abel
  map_smul' c f := by
    funext w
    change (_ - _ : S) = c • (_ - _)
    split_ifs <;> simp [smul_sub]

omit [Fintype n] in
/-- The coordinate formula for the individual slot operator. -/
theorem glDetectionSlot_apply {S : Type*} [AddCommGroup S] [Module ℂ S] {t : ℕ}
    (i : Fin t) (a b : n) (f : (Fin t → n × n) → S) (w : Fin t → n × n) :
    glDetectionSlot i a b f w =
      (if (w i).2 = a then f (Function.update w i ((w i).1, b)) else 0) -
        if (w i).1 = b then f (Function.update w i (a, (w i).2)) else 0 := by
  unfold glDetectionSlot
  rfl

/-- The actual diagonal action of a compact matrix unit is the cyclic-span action
plus the sum of the contragredient actions at all slots. -/
theorem glBlockDetectionCoordinates_action_single (t : ℕ) (a b : n) (hab : ε a = ε b)
    (z : glBlockDetectionSpace ρ ε x t) (w : Fin t → n × n) :
    glBlockDetectionCoordinates ρ ε x t
      (glBlockDetectionAction ρ ε x t (glCompactBlockSingle ε a b hab) z) w =
      glCompactBlockSpanAction ρ ε x (glCompactBlockSingle ε a b hab)
        (glBlockDetectionCoordinates ρ ε x t z w) +
      ∑ i : Fin t, glDetectionSlot i a b (glBlockDetectionCoordinates ρ ε x t z) w := by
  induction t with
  | zero =>
    rw [Fin.sum_univ_zero, add_zero, glBlockDetectionCoordinates_zero,
      glBlockDetectionAction_zero_apply, glBlockDetectionCoordinates_zero]
  | succ t ih =>
    let X : Matrix n n ℂ := single (w 0).1 (w 0).2 1
    let contract : Matrix n n ℂ →ₗ[ℂ] glBlockSpan ρ ε x :=
      (LinearMap.proj (Fin.tail w)).comp
        ((glBlockDetectionCoordinates ρ ε x t).toLinearMap.comp
          ((dualTensorHom ℂ (ULift.{uh} (Matrix n n ℂ))
            (glBlockDetectionSpace ρ ε x t) z).comp ULift.moduleEquiv.symm.toLinearMap))
    have contract_eq (i j : n) :
        contract (single i j 1) =
          glBlockDetectionCoordinates ρ ε x (t + 1) z (Function.update w 0 (i, j)) := by
      rw [glBlockDetectionCoordinates_succ, Function.update_self, Fin.tail_update_zero]
      rfl
    rw [glBlockDetectionCoordinates_succ, glBlockDetectionAction_contract, map_sub,
      Pi.sub_apply, ih, Fin.sum_univ_succ]
    rw [← glBlockDetectionCoordinates_succ t z w]
    have htail (i : Fin t) :
        glDetectionSlot i a b (glBlockDetectionCoordinates ρ ε x t
          (dualTensorHom ℂ (ULift.{uh} (Matrix n n ℂ)) (glBlockDetectionSpace ρ ε x t) z ⟨X⟩))
            (Fin.tail w) =
          glDetectionSlot i.succ a b (glBlockDetectionCoordinates ρ ε x (t + 1) z) w := by
      simp only [glDetectionSlot_apply, Fin.tail]
      congr 2 <;>
        rw [glBlockDetectionCoordinates_succ, Function.update_of_ne (Fin.succ_ne_zero _).symm]
      · rw [Fin.tail_update_succ]
      · rw [Fin.tail_update_succ]
    have hsum :
        (∑ i : Fin t, glDetectionSlot i a b (glBlockDetectionCoordinates ρ ε x t
          (dualTensorHom ℂ (ULift.{uh} (Matrix n n ℂ)) (glBlockDetectionSpace ρ ε x t) z ⟨X⟩))
            (Fin.tail w)) =
          ∑ i : Fin t, glDetectionSlot i.succ a b (glBlockDetectionCoordinates ρ ε x (t + 1) z) w :=
      Finset.sum_congr rfl fun i _ ↦ htail i
    rw [hsum]
    have hlead :
        -contract ⁅single a b (1 : ℂ), X⁆ =
          glDetectionSlot 0 a b (glBlockDetectionCoordinates ρ ε x (t + 1) z) w := by
      rw [show X = single (w 0).1 (w 0).2 1 from rfl, Matrix.lie_single_single]
      simp only [mul_one, map_sub, neg_sub, apply_ite contract, map_zero, contract_eq,
        glDetectionSlot_apply, eq_comm (a := b) (b := (w 0).1)]
    rw [coe_glCompactBlockSingle]
    change _ - contract ⁅single a b (1 : ℂ), X⁆ = _
    rw [sub_eq_add_neg, hlead]
    abel

omit [Fintype n] in
/-- Under a slot permutation the single-slot action moves to the corresponding slot. -/
theorem glDetectionSlot_permute {S : Type*} [AddCommGroup S] [Module ℂ S] {t : ℕ}
    (σ : Equiv.Perm (Fin t)) (i : Fin t) (a b : n)
    (f : (Fin t → n × n) → S) (w : Fin t → n × n) :
    glDetectionSlot i a b (fun q ↦ f (q ∘ σ)) w = glDetectionSlot (σ.symm i) a b f (w ∘ σ) := by
  simp only [glDetectionSlot_apply, Function.update_comp_equiv, Function.comp_apply,
    Equiv.apply_symm_apply]

/-- Slot permutations commute with each compact matrix-unit action on the actual tensor. -/
theorem glBlockDetectionPermute_action_single {t : ℕ} (σ : Equiv.Perm (Fin t))
    (a b : n) (hab : ε a = ε b) (z : glBlockDetectionSpace ρ ε x t) :
    glBlockDetectionPermute ρ ε x σ
      (glBlockDetectionAction ρ ε x t (glCompactBlockSingle ε a b hab) z) =
    glBlockDetectionAction ρ ε x t (glCompactBlockSingle ε a b hab)
      (glBlockDetectionPermute ρ ε x σ z) := by
  apply (glBlockDetectionCoordinates ρ ε x t).injective
  funext w
  rw [glBlockDetectionCoordinates_permute, glBlockDetectionCoordinates_action_single,
    glBlockDetectionCoordinates_action_single, glBlockDetectionCoordinates_permute]
  have h (q : Fin t → n × n) := glBlockDetectionCoordinates_permute σ z q
  rw [funext h]
  simp_rw [glDetectionSlot_permute]
  congr 1
  exact (Equiv.sum_comp σ.symm _).symm

omit [Fintype n] in
/-- A section restricts the action on its free slot and simply evaluates the other slots. -/
theorem glDetectionSlot_insertNth {S : Type*} [AddCommGroup S] [Module ℂ S]
    {s : ℕ} (i : Fin (s + 1)) (a b : n)
    (f : (Fin (s + 1) → n × n) → S) (w : Fin s → n × n) (p : n × n) :
    glDetectionSlot i a b f (i.insertNth p w) =
      (if p.2 = a then f (i.insertNth (p.1, b) w) else 0) -
        if p.1 = b then f (i.insertNth (a, p.2) w) else 0 := by
  simp only [glDetectionSlot_apply, Fin.insertNth_apply_same, Fin.update_insertNth]

omit [Fintype n] in
/-- Matrix-unit actions on different slots commute, with the slots held fixed independently. -/
theorem glDetectionSlot_commute {S : Type*} [AddCommGroup S] [Module ℂ S]
    {t : ℕ} {i j : Fin t} (hij : i ≠ j) (a b c d : n) :
    Commute (glDetectionSlot (S := S) i a b) (glDetectionSlot j c d) := by
  ext f w
  simp only [mul_apply_eq_comp, glDetectionSlot_apply,
    Function.update_of_ne hij, Function.update_of_ne hij.symm, Function.update_comm hij]
  split_ifs <;> abel

/-- Slot permutations intertwine the diagonal action of every compact-block element. -/
theorem glBlockDetectionPermute_action {t : ℕ} (σ : Equiv.Perm (Fin t))
    (A : glCompactBlock ε) (z : glBlockDetectionSpace ρ ε x t) :
    glBlockDetectionPermute ρ ε x σ (glBlockDetectionAction ρ ε x t A z) =
      glBlockDetectionAction ρ ε x t A (glBlockDetectionPermute ρ ε x σ z) := by
  let T : n → n → glCompactBlock ε := fun a b ↦
    if hab : ε a = ε b then (A : Matrix n n ℂ) a b • glCompactBlockSingle ε a b hab else 0
  have hA : A = ∑ a, ∑ b, T a b := by
    apply Subtype.ext
    change (A : Matrix n n ℂ) = (glCompactBlock ε).incl (∑ a, ∑ b, T a b)
    simp only [map_sum]
    conv_lhs => rw [matrix_eq_sum_single (A : Matrix n n ℂ)]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hab : ε a = ε b
    · simp [T, hab, Matrix.smul_single]
    · have ht := glCompactBlock_apply_eq_zero A hab
      simp [T, hab, ht]
  rw [hA]
  simp only [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases hab : ε a = ε b
  · simp only [T, dite_eq_left hab, map_smul, LinearMap.smul_apply]
    rw [glBlockDetectionPermute_action_single]
  · simp [T, hab]

end MatrixSlots

end TauCeti
