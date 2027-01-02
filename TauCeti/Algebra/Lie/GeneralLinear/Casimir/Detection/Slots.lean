/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.GeneralLinear.Casimir.Detection.Tensor
public import TauCeti.Algebra.Lie.Matrix.Single

import Mathlib.Data.List.FinRange
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Coordinates and sections of detection tensors

Matrix-unit contractions identify detection tensors with arrays of vectors in the compact cyclic
span, indexed by tuples of matrix units. The results on the detector assume that the representation
is signature-adjoint, that is `IsSignatureAdjointOn ρ ε (fun _ _ ↦ True)`. Then the detector is
injective on every orthogonal layer, its values there are symmetric in the matrix slots, and each
section, in which all matrix units but one are fixed, comes from the first layer.
-/

public section

namespace TauCeti

open Matrix Submodule

attribute [local instance 100] LieRing.ofAssociativeRing

section MatrixSlots

variable {𝕜 n H : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  {ρ : Matrix n n 𝕜 →ₗ⁅𝕜⁆ Module.End 𝕜 H} {ε : n → Bool} {x : H}

/-- Unlifted coefficients of a detection tensor, indexed in contraction order. -/
noncomputable def glBlockDetectionCoordinates (ρ : Matrix n n 𝕜 →ₗ⁅𝕜⁆ Module.End 𝕜 H)
    (ε : n → Bool) (x : H) (t : ℕ) :
    glBlockDetectionSpace ρ ε x t ≃ₗ[𝕜] ((Fin t → n × n) → glBlockSpan ρ ε x) :=
  dualTensorTowerCoordinates (Matrix.stdBasis 𝕜 n n) t ≪≫ₗ
    LinearEquiv.piCongrRight (fun _ ↦ ULift.moduleEquiv)

-- Keep the lifted cyclic span out of the statements that use the coordinates.
private theorem coordinates_apply (t : ℕ) (z : glBlockDetectionSpace ρ ε x t)
    (w : Fin t → n × n) :
    glBlockDetectionCoordinates ρ ε x t z w =
      (dualTensorTowerCoordinates (Matrix.stdBasis 𝕜 n n) t z w).down := by
  simp only [glBlockDetectionCoordinates, LinearEquiv.trans_apply, LinearEquiv.piCongrRight_apply]
  -- The coefficient equivalence removes the universe lift pointwise.
  rfl

/-- The zero-degree coordinate is just the vector in the cyclic span. -/
@[simp]
theorem glBlockDetectionCoordinates_zero_apply (z : glBlockDetectionSpace ρ ε x 0)
    (w : Fin 0 → n × n) :
    glBlockDetectionCoordinates ρ ε x 0 z w = z.down := by
  rw [coordinates_apply, dualTensorTowerCoordinates_zero]
  -- The constant array returns z at the unique empty tuple.
  rfl

/-- The leading matrix-unit contraction agrees with the leading coordinate of the array. -/
@[simp]
theorem glBlockDetectionCoordinates_succ_apply (t : ℕ)
    (z : glBlockDetectionSpace ρ ε x (t + 1)) (w : Fin (t + 1) → n × n) :
    glBlockDetectionCoordinates ρ ε x (t + 1) z w =
      glBlockDetectionCoordinates ρ ε x t
        (dualTensorHom 𝕜 (Matrix n n 𝕜) (glBlockDetectionSpace ρ ε x t) z
          (single (w 0).1 (w 0).2 1)) (Fin.tail w) := by
  rw [coordinates_apply, coordinates_apply, dualTensorTowerCoordinates_succ_apply,
    Matrix.stdBasis_eq_single]

/-- The coordinates of the detector are the list-indexed word projections in reversed order. -/
theorem glBlockDetectionCoordinates_glBlockDetection [(glBlockSpan ρ ε x).HasOrthogonalProjection]
    (t : ℕ) (w : Fin t → n × n) (y : H) :
    glBlockDetectionCoordinates ρ ε x t (glBlockDetection ρ ε x t y) w =
      glBlockWordProjectionList ρ ε x (List.ofFn w).reverse y := by
  induction t generalizing y with
  | zero =>
    rw [glBlockDetectionCoordinates_zero_apply, glBlockDetection_zero_apply, List.ofFn_zero,
      List.reverse_nil, glBlockWordProjectionList_apply, matrixWordAction_nil_apply]
  | succ t ih =>
    rw [glBlockDetectionCoordinates_succ_apply, dualTensorHom_glBlockDetection_succ, ih,
      List.ofFn_succ, List.reverse_cons, glBlockWordProjectionList_append_singleton_apply]
    -- The tail in the coordinate formula is the index shift in List.ofFn_succ.
    rfl

/-- In a signature-adjoint representation, detection is injective on each positive-degree orthogonal
layer. -/
theorem injOn_glBlockDetection
    [(glBlockSpan ρ ε x).HasOrthogonalProjection]
    (hρ : IsSignatureAdjointOn ρ ε (fun _ _ ↦ True)) (s : ℕ) :
    Set.InjOn (glBlockDetection ρ ε x (s + 1))
      (glBlockFiltration ρ ε x (s + 1) ⊓ (glBlockFiltration ρ ε x s)ᗮ : Submodule 𝕜 H) := by
  intro u hu v hv h
  apply injOn_glBlockWordProjection hρ s hu hv
  funext w
  have compare (t : ℕ) (w : {w : List (n × n) // w.length = t})
      (he : glBlockDetection ρ ε x t u = glBlockDetection ρ ε x t v) :
      glBlockWordProjection ρ ε x t u w = glBlockWordProjection ρ ε x t v w := by
    obtain ⟨w, rfl⟩ := w
    let coords : Fin w.length → n × n := fun i ↦ w.reverse.get (Fin.cast List.length_reverse.symm i)
    have hword : List.ofFn coords = w.reverse :=
      (List.ofFn_congr List.length_reverse w.reverse.get).symm.trans (List.ofFn_get _)
    have hh : glBlockDetectionCoordinates ρ ε x w.length
          (glBlockDetection ρ ε x w.length u) coords =
        glBlockDetectionCoordinates ρ ε x w.length
          (glBlockDetection ρ ε x w.length v) coords :=
      congrArg (fun z ↦ glBlockDetectionCoordinates ρ ε x w.length z coords) he
    rw [glBlockDetectionCoordinates_glBlockDetection, glBlockDetectionCoordinates_glBlockDetection,
      hword] at hh
    simpa only [List.reverse_reverse, glBlockWordProjection_apply] using hh
  exact compare _ w h

/-- Reordering slots is a linear automorphism of the tensor tower. -/
noncomputable def glBlockDetectionPermute (ρ : Matrix n n 𝕜 →ₗ⁅𝕜⁆ Module.End 𝕜 H)
    (ε : n → Bool) (x : H) {t : ℕ} (σ : Equiv.Perm (Fin t)) :
    glBlockDetectionSpace ρ ε x t ≃ₗ[𝕜] glBlockDetectionSpace ρ ε x t :=
  glBlockDetectionCoordinates ρ ε x t ≪≫ₗ
    LinearEquiv.funCongrLeft 𝕜 (glBlockSpan ρ ε x) (Equiv.arrowCongr σ.symm (Equiv.refl _)) ≪≫ₗ
    (glBlockDetectionCoordinates ρ ε x t).symm

/-- Slot permutation acts by precomposition of the coordinate tuple. -/
@[simp]
theorem glBlockDetectionCoordinates_permute {t : ℕ} (σ : Equiv.Perm (Fin t))
    (z : glBlockDetectionSpace ρ ε x t) (w : Fin t → n × n) :
    glBlockDetectionCoordinates ρ ε x t (glBlockDetectionPermute ρ ε x σ z) w =
      glBlockDetectionCoordinates ρ ε x t z (w ∘ σ) := by
  unfold glBlockDetectionPermute
  simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]
  -- The inverse of the arrow equivalence on indices precomposes by σ.
  rfl

/-- The identity permutation of the slots acts trivially. -/
@[simp]
theorem glBlockDetectionPermute_one (t : ℕ) :
    glBlockDetectionPermute ρ ε x (1 : Equiv.Perm (Fin t)) = LinearEquiv.refl 𝕜 _ :=
  LinearEquiv.ext fun z ↦ (glBlockDetectionCoordinates ρ ε x t).injective <| funext fun w ↦ by
    simp

/-- A product of slot permutations acts by its factors in turn, the right factor first. -/
theorem glBlockDetectionPermute_mul {t : ℕ} (σ τ : Equiv.Perm (Fin t)) :
    glBlockDetectionPermute ρ ε x (σ * τ) =
      glBlockDetectionPermute ρ ε x τ ≪≫ₗ glBlockDetectionPermute ρ ε x σ :=
  LinearEquiv.ext fun z ↦ (glBlockDetectionCoordinates ρ ε x t).injective <| funext fun w ↦ by
    simp [Function.comp_assoc]

/-- The inverse of a slot permutation is the action of the inverse permutation. -/
theorem glBlockDetectionPermute_symm {t : ℕ} (σ : Equiv.Perm (Fin t)) :
    (glBlockDetectionPermute ρ ε x σ).symm = glBlockDetectionPermute ρ ε x σ⁻¹ :=
  LinearEquiv.ext fun z ↦ (LinearEquiv.symm_apply_eq _).mpr <| by
    rw [← LinearEquiv.trans_apply, ← glBlockDetectionPermute_mul, mul_inv_cancel,
      glBlockDetectionPermute_one, LinearEquiv.refl_apply]

/-- Keep slot `i` free and fix the remaining matrix-unit coordinates to `w`.
The result lies in the degree-one tensor space. -/
noncomputable def glBlockDetectionSection (ρ : Matrix n n 𝕜 →ₗ⁅𝕜⁆ Module.End 𝕜 H)
    (ε : n → Bool) (x : H) {s : ℕ} (i : Fin (s + 1)) (w : Fin s → n × n) :
    glBlockDetectionSpace ρ ε x (s + 1) →ₗ[𝕜] glBlockDetectionSpace ρ ε x 1 :=
  (glBlockDetectionCoordinates ρ ε x 1).symm.toLinearMap.comp
    ((LinearMap.funLeft 𝕜 (glBlockSpan ρ ε x) (fun p : Fin 1 → n × n ↦
      i.insertNth (p 0) w)).comp (glBlockDetectionCoordinates ρ ε x (s + 1)).toLinearMap)

/-- The coordinates of a section insert its free slot into the input tuple. -/
@[simp]
theorem glBlockDetectionCoordinates_section {s : ℕ} (i : Fin (s + 1)) (w : Fin s → n × n)
    (z : glBlockDetectionSpace ρ ε x (s + 1)) (p : Fin 1 → n × n) :
    glBlockDetectionCoordinates ρ ε x 1 (glBlockDetectionSection ρ ε x i w z) p =
      glBlockDetectionCoordinates ρ ε x (s + 1) z (i.insertNth (p 0) w) := by
  unfold glBlockDetectionSection
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
    LinearMap.funLeft_apply]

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
    simpa only [glBlockWordProjection_apply] using
      glBlockWordProjection_swap_adjacent hρ pre w q p hv
  | @trans w w' w'' h _ ih ih' =>
    intro pre hy
    exact (ih pre hy).trans (ih' pre (by rwa [← h.length_eq]))

/-- In a signature-adjoint representation, on the degree-`t` orthogonal layer the detection tensor
is symmetric in all matrix slots. -/
theorem glBlockDetectionPermute_glBlockDetection [(glBlockSpan ρ ε x).HasOrthogonalProjection]
    (hρ : IsSignatureAdjointOn ρ ε (fun _ _ ↦ True)) {t : ℕ} {y : H}
    (hy : y ∈ (glBlockFiltration ρ ε x (t - 1))ᗮ) (σ : Equiv.Perm (Fin t)) :
    glBlockDetectionPermute ρ ε x σ (glBlockDetection ρ ε x t y) =
      glBlockDetection ρ ε x t y := by
  apply (glBlockDetectionCoordinates ρ ε x t).injective
  funext w
  rw [glBlockDetectionCoordinates_permute, glBlockDetectionCoordinates_glBlockDetection,
    glBlockDetectionCoordinates_glBlockDetection]
  refine wordProjection_perm hρ (by simpa using σ.ofFn_comp_perm w) ?_
  simpa using hy

/-- The slot permutation sending `i` to `j` and preserving the order of the remaining slots carries
the section at `i` to the section at `j`. -/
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

/-- In a signature-adjoint representation, each one-slot section on a successive layer comes from
the degree-one detector. -/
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
  rw [glBlockDetectionPermute_glBlockDetection hρ (by simpa using hy)] at hperm
  rw [← hperm]
  obtain ⟨z, hz, he⟩ := exists_first_layer_glBlockWordProjection_section hρ hy
    ⟨(List.ofFn w).reverse, by simp⟩
  refine ⟨z, hz, (glBlockDetectionCoordinates ρ ε x 1).injective (funext fun p ↦ ?_)⟩
  rw [glBlockDetectionCoordinates_section, glBlockDetectionCoordinates_glBlockDetection,
    glBlockDetectionCoordinates_glBlockDetection, Fin.insertNth_last']
  have hs : List.ofFn (Fin.snoc w (p 0)) = (List.ofFn w).concat (p 0) := by
    rw [List.ofFn_succ']
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
  have hp : List.ofFn p = [p 0] := by rw [List.ofFn_succ, List.ofFn_zero]
  rw [hs, List.concat_eq_append, List.reverse_append, hp]
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  simpa only [glBlockWordProjection_apply] using he (p 0)

/-- The contragredient matrix-unit action in one detector coordinate slot. -/
def glDetectionSlot {R S : Type*} [CommRing R] [AddCommGroup S] [Module R S]
    {t : ℕ} (i : Fin t) (a b : n) : Module.End R ((Fin t → n × n) → S) where
  toFun f w :=
    (if (w i).2 = a then f (Function.update w i ((w i).1, b)) else 0) -
      if (w i).1 = b then f (Function.update w i (a, (w i).2)) else 0
  map_add' f g := by
    funext w
    -- Evaluation at `w` turns addition of coefficient functions into pointwise addition.
    change (_ - _ : S) = (_ - _) + (_ - _)
    split_ifs <;> simp <;> abel
  map_smul' c f := by
    funext w
    -- Evaluation at `w` turns scalar multiplication of functions into the scalar action on `S`.
    change (_ - _ : S) = c • (_ - _)
    split_ifs <;> simp [smul_sub]

omit [Fintype n] in
/-- The coordinate formula for the individual slot operator. -/
@[simp]
theorem glDetectionSlot_apply {R S : Type*} [CommRing R] [AddCommGroup S] [Module R S] {t : ℕ}
    (i : Fin t) (a b : n) (f : (Fin t → n × n) → S) (w : Fin t → n × n) :
    glDetectionSlot (R := R) i a b f w =
      (if (w i).2 = a then f (Function.update w i ((w i).1, b)) else 0) -
        if (w i).1 = b then f (Function.update w i (a, (w i).2)) else 0 := by
  unfold glDetectionSlot
  rfl

private theorem glBlockDetectionCoordinates_neg_contract_single {t : ℕ} (a b : n)
    (z : glBlockDetectionSpace ρ ε x (t + 1)) (w : Fin (t + 1) → n × n) :
    -glBlockDetectionCoordinates ρ ε x t
      (dualTensorHom 𝕜 (Matrix n n 𝕜) (glBlockDetectionSpace ρ ε x t) z
        ⁅single a b (1 : 𝕜), single (w 0).1 (w 0).2 1⁆) (Fin.tail w) =
      glDetectionSlot (R := 𝕜) 0 a b (glBlockDetectionCoordinates ρ ε x (t + 1) z) w := by
  let contract : Matrix n n 𝕜 →ₗ[𝕜] glBlockSpan ρ ε x :=
    (LinearMap.proj (Fin.tail w)).comp
      ((glBlockDetectionCoordinates ρ ε x t).toLinearMap.comp
        (dualTensorHom 𝕜 (Matrix n n 𝕜) (glBlockDetectionSpace ρ ε x t) z))
  have contract_eq (i j : n) :
      contract (single i j 1) =
        glBlockDetectionCoordinates ρ ε x (t + 1) z (Function.update w 0 (i, j)) := by
    rw [glBlockDetectionCoordinates_succ_apply, Function.update_self, Fin.tail_update_zero]
    -- The composed linear map contracts the matrix and reads the tail coordinates.
    rfl
  -- Use linearity of the composed contraction to expand the commutator.
  change -contract ⁅single a b (1 : 𝕜), single (w 0).1 (w 0).2 1⁆ = _
  rw [Matrix.lie_single_single]
  simp only [mul_one, map_sub, neg_sub, apply_ite contract, map_zero, contract_eq,
    glDetectionSlot_apply, eq_comm (a := b) (b := (w 0).1)]

private theorem glBlockDetectionCoordinates_contract_slot {t : ℕ} (i : Fin t) (a b : n)
    (z : glBlockDetectionSpace ρ ε x (t + 1)) (w : Fin (t + 1) → n × n) :
    glDetectionSlot (R := 𝕜) i a b (glBlockDetectionCoordinates ρ ε x t
      (dualTensorHom 𝕜 (Matrix n n 𝕜) (glBlockDetectionSpace ρ ε x t) z
        (single (w 0).1 (w 0).2 1))) (Fin.tail w) =
      glDetectionSlot (R := 𝕜) i.succ a b (glBlockDetectionCoordinates ρ ε x (t + 1) z) w := by
  simp only [glDetectionSlot_apply, Fin.tail]
  congr 2 <;>
    rw [glBlockDetectionCoordinates_succ_apply, Function.update_of_ne (Fin.succ_ne_zero _).symm,
      Fin.tail_update_succ]

/-- The diagonal action of a compact matrix unit is the cyclic-span action
plus the sum of the contragredient actions at all slots. -/
theorem glBlockDetectionCoordinates_action_single (t : ℕ) (a b : n) (hab : ε a = ε b)
    (z : glBlockDetectionSpace ρ ε x t) (w : Fin t → n × n) :
    glBlockDetectionCoordinates ρ ε x t
      (glBlockDetectionAction ρ ε x t (glCompactBlockSingle (R := 𝕜) ε a b hab) z) w =
      glCompactBlockSpanAction ρ ε x (glCompactBlockSingle (R := 𝕜) ε a b hab)
        (glBlockDetectionCoordinates ρ ε x t z w) +
      ∑ i : Fin t, glDetectionSlot (R := 𝕜) i a b (glBlockDetectionCoordinates ρ ε x t z) w := by
  induction t with
  | zero =>
    rw [Fin.sum_univ_zero, add_zero, glBlockDetectionCoordinates_zero_apply,
      glBlockDetectionAction_zero_apply, glBlockDetectionCoordinates_zero_apply]
  | succ t ih =>
    rw [glBlockDetectionCoordinates_succ_apply, dualTensorHom_glBlockDetectionAction_succ, map_sub,
      Pi.sub_apply, ih, Fin.sum_univ_succ, ← glBlockDetectionCoordinates_succ_apply t z w,
      coe_glCompactBlockSingle, sub_eq_add_neg, glBlockDetectionCoordinates_neg_contract_single]
    simp only [glBlockDetectionCoordinates_contract_slot]
    abel

omit [Fintype n] in
/-- A section restricts the action on its free slot and simply evaluates the other slots. -/
theorem glDetectionSlot_insertNth {R S : Type*} [CommRing R] [AddCommGroup S] [Module R S]
    {s : ℕ} (i : Fin (s + 1)) (a b : n)
    (f : (Fin (s + 1) → n × n) → S) (w : Fin s → n × n) (p : n × n) :
    glDetectionSlot (R := R) i a b f (i.insertNth p w) =
      (if p.2 = a then f (i.insertNth (p.1, b) w) else 0) -
        if p.1 = b then f (i.insertNth (a, p.2) w) else 0 := by
  simp only [glDetectionSlot_apply, Fin.insertNth_apply_same, Fin.update_insertNth]

end MatrixSlots

end TauCeti
