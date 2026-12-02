/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.GeneralLinear.Casimir.DetectionSlots
public import TauCeti.Algebra.Lie.GeneralLinear.Casimir.FiltrationFinite

import TauCeti.Algebra.Lie.GeneralLinear.Casimir.Tensor
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# The spectral bound on successive compact-block layers

The Hilbert structure is the finite sum of the cyclic-span inner products in
matrix-unit tensor coordinates. A one-slot section intertwines the cyclic-span
action together with the action on its free slot.
-/

public section

namespace TauCeti

open Matrix Submodule Finset
open scoped InnerProductSpace

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

universe un uh

variable {n : Type un} {H : Type uh} [Fintype n] [DecidableEq n]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ρ : Matrix n n ℂ →ₗ⁅ℂ⁆ Module.End ℂ H} {ε : n → Bool} {x : H}

private abbrev SlotArray (n : Type*) (S : Type*) (t : ℕ) :=
  PiLp 2 (fun _ : Fin t → n × n ↦ S)

/-- The actual detection tensor in the Hilbert space of its matrix-unit coefficients. -/
noncomputable abbrev glBlockDetectionHilbertCoordinates (ρ : Matrix n n ℂ →ₗ⁅ℂ⁆ Module.End ℂ H)
    (ε : n → Bool) (x : H) (t : ℕ) :
    glBlockDetectionSpace ρ ε x t ≃ₗ[ℂ]
      PiLp 2 (fun _ : Fin t → n × n ↦ glBlockSpan ρ ε x) :=
  glBlockDetectionCoordinates ρ ε x t ≪≫ₗ (WithLp.linearEquiv 2 ℂ _).symm

private def spanUnit (ρ : Matrix n n ℂ →ₗ⁅ℂ⁆ Module.End ℂ H) (ε : n → Bool) (x : H)
    (a b : n) : Module.End ℂ (glBlockSpan ρ ε x) :=
  if hab : ε a = ε b then glCompactBlockSpanAction ρ ε x (glCompactBlockSingle ε a b hab) else 0

private def spanSlot {S : Type*} [AddCommGroup S] [Module ℂ S] (t : ℕ)
    (T : Module.End ℂ S) : Module.End ℂ (SlotArray n S t) :=
  (WithLp.linearEquiv 2 ℂ _).symm.conj
    (LinearMap.pi fun w : Fin t → n × n ↦ T.comp (LinearMap.proj w))

private abbrev dualSlot {S : Type*} [AddCommGroup S] [Module ℂ S] {t : ℕ}
    (i : Fin t) (a b : n) : Module.End ℂ (SlotArray n S t) :=
  (WithLp.linearEquiv 2 ℂ _).symm.conj (glDetectionSlot i a b)

omit [Fintype n] [DecidableEq n] in
private theorem spanSlot_apply {S : Type*} [AddCommGroup S] [Module ℂ S] {t : ℕ}
    (T : Module.End ℂ S) (z : SlotArray n S t) (w : Fin t → n × n) :
    spanSlot t T z w = T (z w) := by
  unfold spanSlot
  rfl

omit [Fintype n] in
private theorem dualSlot_apply {S : Type*} [AddCommGroup S] [Module ℂ S] {t : ℕ}
    (i : Fin t) (a b : n) (z : SlotArray n S t) (w : Fin t → n × n) :
    dualSlot i a b z w = glDetectionSlot i a b z.ofLp w := by
  rfl

private abbrev spanSlots (ρ : Matrix n n ℂ →ₗ⁅ℂ⁆ Module.End ℂ H)
    (ε : n → Bool) (x : H) (t : ℕ) (a b : n) :
    Module.End ℂ (SlotArray n (glBlockSpan ρ ε x) t) :=
  spanSlot t (spanUnit ρ ε x a b)

-- The same compact matrix-unit sum as in the slot-combination theorem.
private abbrev blockSum {S : Type*} [AddCommGroup S] [Module ℂ S]
    (ε : n → Bool) (T : n → n → Module.End ℂ S) : Module.End ℂ S :=
  ∑ a, ∑ b ∈ univ.filter (fun b ↦ ε a = ε b), T a b * T b a

omit [DecidableEq n] in
private theorem blockSum_apply {S : Type*} [AddCommGroup S] [Module ℂ S]
    (ε : n → Bool) (T : n → n → Module.End ℂ S) (z : S) :
    blockSum ε T z = ∑ a, ∑ b ∈ univ.filter (fun b ↦ ε a = ε b), T a b (T b a z) := by
  simp only [blockSum, LinearMap.sum_apply, mul_apply_eq_comp]

omit [DecidableEq n] in
private theorem blockSum_intertwines {S V : Type*} [AddCommGroup S] [Module ℂ S]
    [AddCommGroup V] [Module ℂ V] (ε : n → Bool)
    (T : n → n → Module.End ℂ S) (U : n → n → Module.End ℂ V) (P : S →ₗ[ℂ] V)
    (h : ∀ a b, ε a = ε b → ∀ z, P (T a b z) = U a b (P z)) (z : S) :
    P (blockSum ε T z) = blockSum ε U (P z) := by
  simp only [blockSum_apply, map_sum]
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b hb ↦ ?_
  have hab := (mem_filter.mp hb).2
  rw [h a b hab, h b a hab.symm]

private theorem hilbertCoordinates_action (t : ℕ) (a b : n) (hab : ε a = ε b)
    (z : glBlockDetectionSpace ρ ε x t) :
    glBlockDetectionHilbertCoordinates ρ ε x t
      (glBlockDetectionAction ρ ε x t (glCompactBlockSingle ε a b hab) z) =
      (spanSlots ρ ε x t a b + ∑ i : Fin t, dualSlot (S := glBlockSpan ρ ε x) i a b)
        (glBlockDetectionHilbertCoordinates ρ ε x t z) := by
  apply WithLp.ofLp_injective 2
  funext w
  change glBlockDetectionCoordinates ρ ε x t _ w = _
  simp only [LinearMap.add_apply, LinearMap.sum_apply, WithLp.ofLp_add, WithLp.ofLp_sum,
    Pi.add_apply, Finset.sum_apply,
    spanSlot_apply, dualSlot_apply, spanUnit, dite_eq_left hab]
  exact glBlockDetectionCoordinates_action_single t a b hab z w

private theorem hilbertDetection_blockSum [(glBlockSpan ρ ε x).HasOrthogonalProjection]
    (hρ : IsSignatureAdjointOn ρ ε (fun a b ↦ ε a = ε b)) (t : ℕ) (y : H) :
    let D := (glBlockDetectionHilbertCoordinates ρ ε x t).toLinearMap.comp
      (glBlockDetection ρ ε x t)
    D (glBlockCasimir ρ ε y) =
      blockSum ε (spanSlots ρ ε x t + fun a b ↦ ∑ i : Fin t, dualSlot i a b) (D y) := by
  intro D
  have hsum : glBlockCasimir ρ ε y = blockSum ε (fun a b ↦ ρ (single a b 1)) y := by
    simp only [glBlockCasimir_def, glRelationCasimir_apply, blockSum_apply]
  rw [hsum]
  apply blockSum_intertwines
  intro a b hab z
  have hc := glBlockDetection_map_compact (x := x) hρ t (glCompactBlockSingle ε a b hab) z
  rw [coe_glCompactBlockSingle] at hc
  change glBlockDetectionHilbertCoordinates ρ ε x t
    (glBlockDetection ρ ε x t (ρ (single a b 1) z)) = _
  rw [hc]
  exact hilbertCoordinates_action t a b hab _

private def hilbertSection {S : Type*} [AddCommGroup S] [Module ℂ S] {s : ℕ}
    (i : Fin (s + 1)) (w : Fin s → n × n) : SlotArray n S (s + 1) →ₗ[ℂ] SlotArray n S 1 :=
  (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap.comp
    ((LinearMap.funLeft ℂ S (fun p : Fin 1 → n × n ↦
      i.insertNth (p 0) w)).comp (WithLp.linearEquiv 2 ℂ _).toLinearMap)

omit [Fintype n] [DecidableEq n] in
private theorem hilbertSection_apply {S : Type*} [AddCommGroup S] [Module ℂ S] {s : ℕ}
    (i : Fin (s + 1)) (w : Fin s → n × n) (z : SlotArray n S (s + 1)) (p : Fin 1 → n × n) :
    hilbertSection i w z p = z (i.insertNth (p 0) w) :=
  rfl

private theorem hilbertSection_tensors {s : ℕ} (i : Fin (s + 1)) (w : Fin s → n × n)
    (z : glBlockDetectionSpace ρ ε x (s + 1)) :
    hilbertSection i w (glBlockDetectionHilbertCoordinates ρ ε x (s + 1) z) =
      glBlockDetectionHilbertCoordinates ρ ε x 1 (glBlockDetectionSection ρ ε x i w z) := by
  apply WithLp.ofLp_injective 2
  funext p
  rw [hilbertSection_apply]
  exact (glBlockDetectionCoordinates_section i w z p).symm

omit [Fintype n] [DecidableEq n] in
private theorem hilbertSection_span {S : Type*} [AddCommGroup S] [Module ℂ S] {s : ℕ}
    (i : Fin (s + 1)) (w : Fin s → n × n) (T : Module.End ℂ S) (z : SlotArray n S (s + 1)) :
    hilbertSection i w (spanSlot (s + 1) T z) = spanSlot 1 T (hilbertSection i w z) := by
  ext p
  simp only [hilbertSection_apply, spanSlot_apply]

omit [Fintype n] in
private theorem hilbertSection_slot {S : Type*} [AddCommGroup S] [Module ℂ S] {s : ℕ}
    (i : Fin (s + 1)) (w : Fin s → n × n) (a b : n) (z : SlotArray n S (s + 1)) :
    hilbertSection i w (dualSlot i a b z) = dualSlot (0 : Fin 1) a b (hilbertSection i w z) := by
  ext p
  rw [hilbertSection_apply, dualSlot_apply, glDetectionSlot_insertNth,
    dualSlot_apply, glDetectionSlot_apply]
  change _ = (if (p 0).2 = a then hilbertSection i w z (Function.update p 0 ((p 0).1, b))
    else 0) - if (p 0).1 = b then hilbertSection i w z (Function.update p 0 (a, (p 0).2)) else 0
  simp only [hilbertSection_apply, Function.update_self]

omit [DecidableEq n] in
private theorem sum_sections {A : Type*} [AddCommMonoid A] {s : ℕ}
    (i : Fin (s + 1)) (f : (Fin (s + 1) → n × n) → A) :
    (∑ w, f w) = ∑ w : Fin s → n × n, ∑ p : Fin 1 → n × n, f (i.insertNth (p 0) w) := by
  classical
  let e : (Fin 1 → n × n) ≃ (n × n) :=
    { toFun := fun p ↦ p 0
      invFun := fun p _ ↦ p
      left_inv := fun p ↦ funext fun j ↦ congrArg p (Subsingleton.elim _ _)
      right_inv := fun _ ↦ rfl }
  let equiv := (e.prodCongr (Equiv.refl (Fin s → n × n))).trans
    (Fin.insertNthEquiv (fun _ ↦ n × n) i)
  rw [← Equiv.sum_comp equiv f, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

omit [DecidableEq n] in
private theorem inner_sections {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S] {s : ℕ}
    (i : Fin (s + 1)) (z v : SlotArray n S (s + 1)) :
    ⟪z, v⟫_ℂ = ∑ w, ⟪hilbertSection i w z, hilbertSection i w v⟫_ℂ := by
  simp only [PiLp.inner_apply, hilbertSection_apply]
  exact sum_sections i _

omit [DecidableEq n] in
private theorem norm_sections {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S] {s : ℕ}
    (i : Fin (s + 1)) (z : SlotArray n S (s + 1)) :
    ‖z‖ ^ 2 = ∑ w, ‖hilbertSection i w z‖ ^ 2 := by
  simp_rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
  rw [inner_sections i z z, map_sum]

private def scalarComponent {S J : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [Fintype J] (b : OrthonormalBasis J ℂ S) (k : J) : SlotArray n S 1 →ₗ[ℂ]
      EuclideanSpace ℂ (n × n) where
  toFun z := WithLp.toLp 2 fun p ↦ b.repr (z (fun _ ↦ p)) k
  map_add' z v := by
    apply WithLp.ofLp_injective 2
    funext p
    change b.repr (z (fun _ ↦ p) + v (fun _ ↦ p)) k = _
    rw [map_add]
    rfl
  map_smul' c z := by
    apply WithLp.ofLp_injective 2
    funext p
    change b.repr (c • z (fun _ ↦ p)) k = _
    rw [map_smul]
    rfl

omit [Fintype n] [DecidableEq n] in
private theorem scalarComponent_apply {S J : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [Fintype J] (b : OrthonormalBasis J ℂ S) (k : J) (z : SlotArray n S 1) (p : n × n) :
    scalarComponent b k z p = b.repr (z (fun _ ↦ p)) k :=
  rfl

private theorem scalarComponent_slot {S J : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [Fintype J] (b : OrthonormalBasis J ℂ S) (k : J) (a c : n) (z : SlotArray n S 1) :
    scalarComponent b k (dualSlot (0 : Fin 1) a c z) =
      glDetectionDualCoordinateAction (single a c 1) (scalarComponent b k z) := by
  apply WithLp.ofLp_injective 2
  funext p
  obtain ⟨i, j⟩ := p
  change scalarComponent b k (dualSlot (0 : Fin 1) a c z) (i, j) = _
  rw [glDetectionDualCoordinateAction_single_apply, scalarComponent_apply,
    dualSlot_apply, glDetectionSlot_apply]
  have h (q : n × n) : Function.update (fun _ : Fin 1 ↦ (i, j)) 0 q = fun _ ↦ q := by
    funext m
    rw [Subsingleton.elim m 0, Function.update_self]
  simp only [h, map_sub, apply_ite b.repr, map_zero, scalarComponent_apply]
  split_ifs <;> rfl

omit [DecidableEq n] in
private theorem inner_components {S J : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [Fintype J] (b : OrthonormalBasis J ℂ S) (z v : SlotArray n S 1) :
    ⟪z, v⟫_ℂ = ∑ k, ⟪scalarComponent b k z, scalarComponent b k v⟫_ℂ := by
  simp only [PiLp.inner_apply, scalarComponent_apply]
  rw [Finset.sum_comm]
  let e : (n × n) ≃ (Fin 1 → n × n) :=
    { toFun := fun p _ ↦ p
      invFun := fun p ↦ p 0
      left_inv := fun _ ↦ rfl
      right_inv := fun p ↦ funext fun j ↦ congrArg p (Subsingleton.elim _ _) }
  rw [← Equiv.sum_comp e (fun p ↦ ⟪z p, v p⟫_ℂ)]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [← PiLp.inner_apply, b.repr.inner_map_map]
  rfl

omit [DecidableEq n] in
private theorem norm_components {S J : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [Fintype J] (b : OrthonormalBasis J ℂ S) (z : SlotArray n S 1) :
    ‖z‖ ^ 2 = ∑ k, ‖scalarComponent b k z‖ ^ 2 := by
  simp_rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
  rw [inner_components b z z, map_sum]

private theorem inner_dualSlot {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [FiniteDimensional ℂ S] {s : ℕ} (i : Fin (s + 1)) (a b : n)
    (hab : ε a = ε b) (z v : SlotArray n S (s + 1)) :
    ⟪dualSlot i a b z, v⟫_ℂ = ⟪z, dualSlot i b a v⟫_ℂ := by
  let basis := stdOrthonormalBasis ℂ S
  rw [inner_sections i (dualSlot i a b z) v, inner_sections i z (dualSlot i b a v)]
  refine sum_congr rfl fun w _ ↦ ?_
  rw [hilbertSection_slot, hilbertSection_slot, inner_components basis, inner_components basis]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [scalarComponent_slot, scalarComponent_slot]
  simpa only [ite_eq_left hab, one_mul] using
    (glDetectionDualCoordinateAction_isSignatureAdjointOn ε).inner_eq hab
      (scalarComponent basis k (hilbertSection i w z))
      (scalarComponent basis k (hilbertSection i w v))

private theorem re_inner_dualSlotCasimir_le {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [FiniteDimensional ℂ S] {s : ℕ}
    (i : Fin (s + 1)) (z : SlotArray n S (s + 1)) :
    RCLike.re ⟪z, blockSum ε (dualSlot i) z⟫_ℂ ≤ 4 * (Fintype.card n : ℝ) * ‖z‖ ^ 2 := by
  let basis := stdOrthonormalBasis ℂ S
  rw [inner_sections i z, map_sum, norm_sections i z, Finset.mul_sum]
  refine sum_le_sum fun w _ ↦ ?_
  rw [blockSum_intertwines ε (dualSlot i) (dualSlot 0) (hilbertSection i w)
    (fun a b _ ↦ hilbertSection_slot i w a b)]
  rw [inner_components basis, map_sum, norm_components basis, Finset.mul_sum]
  refine sum_le_sum fun k _ ↦ ?_
  rw [blockSum_intertwines ε (dualSlot 0) (fun a b ↦ glDetectionDualCoordinateAction (single a b 1))
    (scalarComponent basis k) (fun a b _ ↦ scalarComponent_slot basis k a b)]
  simpa only [glBlockCasimir_def, glRelationCasimir_apply, blockSum_apply,
    RCLike.re_eq_complex_re] using
    re_inner_glBlockCasimir_detectionDual_le ε (scalarComponent basis k (hilbertSection i w z))

private theorem coe_spanUnit (a b : n) (hab : ε a = ε b) (z : glBlockSpan ρ ε x) :
    (spanUnit ρ ε x a b z : H) = ρ (single a b 1) z := by
  rw [spanUnit, dite_eq_left hab, coe_glCompactBlockSpanAction_apply, coe_glCompactBlockSingle]

private theorem inner_spanSlots (hρ : IsSignatureAdjointOn ρ ε (fun a b ↦ ε a = ε b))
    (t : ℕ) (a b : n) (hab : ε a = ε b) (z v : SlotArray n (glBlockSpan ρ ε x) t) :
    ⟪spanSlots ρ ε x t a b z, v⟫_ℂ = ⟪z, spanSlots ρ ε x t b a v⟫_ℂ := by
  simp only [PiLp.inner_apply, spanSlot_apply]
  refine sum_congr rfl fun w _ ↦ ?_
  change ⟪(spanUnit ρ ε x a b (z w) : H), (v w : H)⟫_ℂ =
    ⟪(z w : H), (spanUnit ρ ε x b a (v w) : H)⟫_ℂ
  rw [coe_spanUnit a b hab, coe_spanUnit b a hab.symm,
    hρ.inner_eq hab, ite_eq_left hab, one_mul]

private theorem inner_dualSlots_sum {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [FiniteDimensional ℂ S] {s : ℕ} (a b : n) (hab : ε a = ε b)
    (z v : SlotArray n S (s + 1)) :
    ⟪(∑ i : Fin (s + 1), dualSlot (S := S) i a b) z, v⟫_ℂ =
      ⟪z, (∑ i : Fin (s + 1), dualSlot (S := S) i b a) v⟫_ℂ := by
  simp only [LinearMap.sum_apply, sum_inner, inner_sum]
  exact sum_congr rfl fun i _ ↦ inner_dualSlot i a b hab z v

omit [DecidableEq n] in
private theorem blockSum_symmetric {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    (T : n → n → Module.End ℂ S)
    (h : ∀ a b, ε a = ε b → ∀ z v, ⟪T a b z, v⟫_ℂ = ⟪z, T b a v⟫_ℂ) :
    (blockSum ε T).IsSymmetric := by
  intro z v
  simp only [blockSum_apply, sum_inner, inner_sum]
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b hb ↦ ?_
  have hab := (mem_filter.mp hb).2
  rw [h a b hab, h b a hab.symm]

omit [DecidableEq n] in
private theorem blockSum_nonneg {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    (T : n → n → Module.End ℂ S)
    (h : ∀ a b, ε a = ε b → ∀ z v, ⟪T a b z, v⟫_ℂ = ⟪z, T b a v⟫_ℂ) (z : S) :
    0 ≤ RCLike.re ⟪z, blockSum ε T z⟫_ℂ := by
  simp only [blockSum_apply, inner_sum, map_sum]
  refine sum_nonneg fun a _ ↦ sum_nonneg fun b hb ↦ ?_
  rw [← h b a (mem_filter.mp hb).2.symm, inner_self_eq_norm_sq]
  exact sq_nonneg _

private theorem blockSum_spanSlots_eq_smul {C : ℝ}
    (hC : glBlockCasimir ρ ε x = (C : ℂ) • x) (t : ℕ)
    (z : SlotArray n (glBlockSpan ρ ε x) t) :
    blockSum ε (spanSlots ρ ε x t) z = (C : ℂ) • z := by
  apply WithLp.ofLp_injective 2
  funext w
  let ev : SlotArray n (glBlockSpan ρ ε x) t →ₗ[ℂ] glBlockSpan ρ ε x :=
    (LinearMap.proj w).comp
      (WithLp.linearEquiv 2 ℂ ((Fin t → n × n) → glBlockSpan ρ ε x)).toLinearMap
  change ev (blockSum ε (spanSlots ρ ε x t) z) = (C : ℂ) • ev z
  rw [blockSum_intertwines ε (spanSlots ρ ε x t) (spanUnit ρ ε x) ev
    (fun a b _ u ↦ spanSlot_apply (spanUnit ρ ε x a b) u w)]
  apply Subtype.ext
  have he := blockSum_intertwines ε (spanUnit ρ ε x) (fun a b ↦ ρ (single a b 1))
    (glBlockSpan ρ ε x).subtype (coe_spanUnit (ρ := ρ) (ε := ε) (x := x)) (ev z)
  change (glBlockSpan ρ ε x).subtype (blockSum ε (spanUnit ρ ε x) (ev z)) =
    (C : ℂ) • (ev z : H)
  rw [he]
  change blockSum ε (fun a b ↦ ρ (single a b 1)) (ev z : H) = (C : ℂ) • (ev z : H)
  simpa only [glBlockCasimir_def, glRelationCasimir_apply, blockSum_apply] using
    glBlockCasimir_apply_eq_smul_of_mem_glBlockSpan hC (ev z).property

private theorem re_inner_smul_real {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    (v : S) (c : ℝ) :
    RCLike.re ⟪v, (c : ℂ) • v⟫_ℂ = c * ‖v‖ ^ 2 := by
  rw [inner_smul_right]
  change RCLike.re (RCLike.ofReal c * ⟪v, v⟫_ℂ) = _
  rw [RCLike.re_ofReal_mul, inner_self_eq_norm_sq]

private theorem lower_form_of_symmetric_spectrum {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [FiniteDimensional ℂ S] {T : Module.End ℂ S} (hT : T.IsSymmetric)
    {L : ℝ} (hL : ∀ (v : S) (c : ℝ), v ≠ 0 → T v = (c : ℂ) • v → L ≤ c) (v : S) :
    L * ‖v‖ ^ 2 ≤ RCLike.re ⟪v, T v⟫_ℂ := by
  let b := hT.eigenvectorBasis (rfl : Module.finrank ℂ S = _)
  rw [← b.repr.norm_map v, EuclideanSpace.norm_sq_eq, Finset.mul_sum,
    ← b.repr.inner_map_map v (T v), PiLp.inner_apply, map_sum]
  refine sum_le_sum fun i _ ↦ ?_
  let c := hT.eigenvalues (rfl : Module.finrank ℂ S = _) i
  have hci : L ≤ c := hL (b i) c (b.toBasis.ne_zero i) (hT.apply_eigenvectorBasis rfl i)
  have hc : b.repr (T v) i = (c : ℂ) * b.repr v i :=
    hT.eigenvectorBasis_apply_self_apply rfl v i
  rw [hc]
  change _ ≤ RCLike.re ⟪b.repr v i, (c : ℂ) • b.repr v i⟫_ℂ
  rw [re_inner_smul_real]
  exact mul_le_mul_of_nonneg_right hci (sq_nonneg _)

private theorem blockCasimir_mem_first
    (hρ : IsSignatureAdjointOn ρ ε (fun a b ↦ ε a = ε b)) {y : H}
    (hy : y ∈ glBlockFiltration ρ ε x 1 ⊓ (glBlockSpan ρ ε x)ᗮ) :
    glBlockCasimir ρ ε y ∈ glBlockFiltration ρ ε x 1 ⊓ (glBlockSpan ρ ε x)ᗮ := by
  have hunit (a b : n) (hab : ε a = ε b) (z : H)
      (hz : z ∈ glBlockFiltration ρ ε x 1 ⊓ (glBlockSpan ρ ε x)ᗮ) :
      ρ (single a b 1) z ∈ glBlockFiltration ρ ε x 1 ⊓ (glBlockSpan ρ ε x)ᗮ := by
    refine ⟨map_single_mem_glBlockFiltration hab hz.1, ?_⟩
    intro u hu
    have he := hρ.inner_eq hab.symm u z
    rw [ite_eq_left hab.symm, one_mul] at he
    rw [← he]
    exact hz.2 _ (map_single_mem_glBlockSpan ρ hab.symm hu)
  rw [glBlockCasimir_def, glRelationCasimir_apply]
  refine Submodule.sum_mem _ fun a _ ↦ Submodule.sum_mem _ fun b hb ↦ ?_
  have hab := (mem_filter.mp hb).2
  exact hunit a b hab _ (hunit b a hab.symm _ hy)

private theorem firstLayer_form [FiniteDimensional ℂ (glBlockSpan ρ ε x)]
    (hρ : IsSignatureAdjointOn ρ ε (fun _ _ ↦ True)) {C : ℝ}
    (hfirst : ∀ (u : H) (c : ℝ), u ∈ glBlockFiltration ρ ε x 1 ⊓ (glBlockSpan ρ ε x)ᗮ →
      u ≠ 0 → glBlockCasimir ρ ε u = (c : ℂ) • u → C + 4 * (Fintype.card n : ℝ) + 2 ≤ c)
    {y : H} (hy : y ∈ glBlockFiltration ρ ε x 1 ⊓ (glBlockSpan ρ ε x)ᗮ) :
    let z := glBlockDetectionHilbertCoordinates ρ ε x 1 (glBlockDetection ρ ε x 1 y)
    (C + 4 * (Fintype.card n : ℝ) + 2) * ‖z‖ ^ 2 ≤
      RCLike.re ⟪z, blockSum ε (spanSlots ρ ε x 1 + dualSlot 0) z⟫_ℂ := by
  intro z
  let W := glBlockFiltration ρ ε x 1 ⊓ (glBlockSpan ρ ε x)ᗮ
  let D := (glBlockDetectionHilbertCoordinates ρ ε x 1).toLinearMap.comp (glBlockDetection ρ ε x 1)
  let U := W.map D
  let T : Module.End ℂ (SlotArray n (glBlockSpan ρ ε x) 1) :=
    blockSum ε (spanSlots ρ ε x 1 + dualSlot 0)
  have hρK := hρ.mono (r' := fun a b ↦ ε a = ε b) (fun _ _ _ ↦ trivial)
  have hD (u : H) : D (glBlockCasimir ρ ε u) = T (D u) := by
    simpa only [Fin.sum_univ_one] using hilbertDetection_blockSum (x := x) hρK 1 u
  have hT : ∀ u ∈ U, T u ∈ U := by
    intro u hu
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hu
    exact Submodule.mem_map.mpr ⟨_, blockCasimir_mem_first hρK hv, hD v⟩
  let T₁ : Module.End ℂ U := T.restrict hT
  have hTs : T.IsSymmetric := by
    apply blockSum_symmetric
    intro a b hab u v
    simp only [Pi.add_apply, LinearMap.add_apply, inner_add_left, inner_add_right]
    rw [inner_spanSlots hρK 1 a b hab, inner_dualSlot 0 a b hab]
  have hts := hTs.restrict_invariant hT
  have hfin₀ : Module.Finite ℂ (glBlockSpan ρ ε x) := inferInstance
  have hfg₁ := fg_glBlockFiltration_of_fg_span (Module.Finite.iff_fg.mp hfin₀) 1
  let _ : Module.Finite ℂ (glBlockFiltration ρ ε x 1) := Module.Finite.iff_fg.mpr hfg₁
  have hfinW : Module.Finite ℂ W := Module.Finite.of_injective
    (Submodule.inclusion (show W ≤ glBlockFiltration ρ ε x 1 from inf_le_left))
    (Submodule.inclusion_injective _)
  let _ : Module.Finite ℂ U := Module.Finite.iff_fg.mpr ((Module.Finite.iff_fg.mp hfinW).map D)
  let z₁ : U := ⟨z, Submodule.mem_map.mpr ⟨y, hy, rfl⟩⟩
  have heig (u : U) (c : ℝ) (hu : u ≠ 0) (hc : T₁ u = (c : ℂ) • u) :
      C + 4 * (Fintype.card n : ℝ) + 2 ≤ c := by
    obtain ⟨v, hv, he⟩ := Submodule.mem_map.mp u.property
    have hv0 : v ≠ 0 := by
      intro h
      apply hu
      apply Subtype.ext
      rw [← he, h, map_zero]
      rfl
    have hinj : Set.InjOn D W := by
      intro u' hu' v' hv' he'
      apply injOn_glBlockDetection (x := x) hρ 0
      · simpa only [glBlockFiltration_zero] using hu'
      · simpa only [glBlockFiltration_zero] using hv'
      · exact (glBlockDetectionHilbertCoordinates ρ ε x 1).injective he'
    apply hfirst v c hv hv0
    apply hinj (blockCasimir_mem_first hρK hv) (Submodule.smul_mem W _ hv)
    rw [hD, map_smul, he]
    exact congrArg Subtype.val hc
  exact lower_form_of_symmetric_spectrum hts heig z₁

/-- If the compact Casimir is scalar on the cyclic generator and the first orthogonal
layer has gap `4 * card n + 2`, its eigenvalues in degree `s + 1` are at least
`C + 2 * (s + 1)`. The ambient space need only be an inner product space. -/
theorem le_compactCasimir_of_mem_orthogonal_layer_of_first
    [FiniteDimensional ℂ (glBlockSpan ρ ε x)]
    (hρ : IsSignatureAdjointOn ρ ε (fun _ _ ↦ True)) {C θ : ℝ}
    (hC : glBlockCasimir ρ ε x = (C : ℂ) • x)
    (hfirst : ∀ (u : H) (c : ℝ), u ∈ glBlockFiltration ρ ε x 1 ⊓ (glBlockSpan ρ ε x)ᗮ →
      u ≠ 0 → glBlockCasimir ρ ε u = (c : ℂ) • u → C + 4 * (Fintype.card n : ℝ) + 2 ≤ c)
    {s : ℕ} {y : H}
    (hy : y ∈ glBlockFiltration ρ ε x (s + 1) ⊓ (glBlockFiltration ρ ε x s)ᗮ)
    (hy0 : y ≠ 0) (hyc : glBlockCasimir ρ ε y = (θ : ℂ) • y) :
    C + 2 * ((s : ℝ) + 1) ≤ θ := by
  let S := glBlockSpan ρ ε x
  let D := (glBlockDetectionHilbertCoordinates ρ ε x (s + 1)).toLinearMap.comp
    (glBlockDetection ρ ε x (s + 1))
  let z := D y
  let A := spanSlots ρ ε x (s + 1)
  let B (i : Fin (s + 1)) : n → n → Module.End ℂ (SlotArray n S (s + 1)) := dualSlot i
  let Bsum (a b : n) := ∑ i, B i a b
  have hρK := hρ.mono (r' := fun a b ↦ ε a = ε b) (fun _ _ _ ↦ trivial)
  let _ : Module.Finite ℂ (glBlockFiltration ρ ε x 1) := Module.Finite.iff_fg.mpr
    (fg_glBlockFiltration_of_fg_span (Module.Finite.iff_fg.mp
      (inferInstanceAs (Module.Finite ℂ S))) 1)
  have hz : z ≠ 0 := by
    intro h
    apply hy0
    apply injOn_glBlockDetection hρ s hy (Submodule.zero_mem _)
    apply (glBlockDetectionHilbertCoordinates ρ ε x (s + 1)).injective
    change z = D 0
    rw [h, map_zero]
  have he : blockSum ε (A + Bsum) z = (θ : ℂ) • z := by
    have hh := hilbertDetection_blockSum (x := x) hρK (s + 1) y
    change D (glBlockCasimir ρ ε y) = blockSum ε (A + Bsum) z at hh
    rw [hyc, map_smul] at hh
    exact hh.symm
  have ha : blockSum ε A z = (C : ℂ) • z := blockSum_spanSlots_eq_smul hC (s + 1) z
  have hrest : 0 ≤ RCLike.re ⟪z, blockSum ε Bsum z⟫_ℂ :=
    blockSum_nonneg (ε := ε) Bsum (fun a b hab u v ↦ inner_dualSlots_sum a b hab u v) z
  have hslot (i : Fin (s + 1)) :
      RCLike.re ⟪z, blockSum ε (B i) z⟫_ℂ ≤ 4 * (Fintype.card n : ℝ) * ‖z‖ ^ 2 :=
    re_inner_dualSlotCasimir_le i z
  have hpair (i : Fin (s + 1)) :
      (C + 4 * (Fintype.card n : ℝ) + 2) * ‖z‖ ^ 2 ≤
        RCLike.re ⟪z, blockSum ε (A + B i) z⟫_ℂ := by
    rw [norm_sections i z, mul_sum, inner_sections i z, map_sum]
    refine sum_le_sum fun w _ ↦ ?_
    rw [blockSum_intertwines ε (A + B i) (spanSlots ρ ε x 1 + dualSlot 0) (hilbertSection i w) ?_]
    · obtain ⟨v, hv, hv'⟩ := exists_first_layer_glBlockDetectionSection hρ hy.2 i w
      have hs : hilbertSection i w z =
          glBlockDetectionHilbertCoordinates ρ ε x 1 (glBlockDetection ρ ε x 1 v) := by
        change hilbertSection i w (glBlockDetectionHilbertCoordinates ρ ε x (s + 1)
          (glBlockDetection ρ ε x (s + 1) y)) = _
        rw [hilbertSection_tensors, hv']
      rw [hs]
      exact firstLayer_form hρ hfirst hv
    · intro a b _ u
      simp only [Pi.add_apply, LinearMap.add_apply, map_add, A, B,
        hilbertSection_span, hilbertSection_slot]
  have h := le_eigenvalue_of_glRelationCasimir_slot_bounds
    (fun a b ↦ ε a = ε b) A B hz he ha hrest hpair hslot
  calc
    C + 2 * ((s : ℝ) + 1) = C + ((s : ℝ) + 1) * 2 := by rw [mul_comm]
    _ ≤ θ := by simpa only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] using h

end

end TauCeti
