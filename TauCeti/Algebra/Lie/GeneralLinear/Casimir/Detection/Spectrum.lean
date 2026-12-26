/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.GeneralLinear.Casimir.Detection.Dual
public import TauCeti.Algebra.Lie.GeneralLinear.Casimir.Detection.Slots

import TauCeti.Algebra.Lie.GeneralLinear.Casimir.Tensor
import TauCeti.Analysis.InnerProductSpace.CourantFischer.Basic
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Coordinates
import TauCeti.Analysis.InnerProductSpace.PiL2.TupleSection
import Mathlib.Analysis.InnerProductSpace.Semisimple

/-!
# The spectral bound on successive compact-block layers

For a finite-dimensional cyclic span with signature adjointness and generator
eigenvalue `C`, the first-layer bound `C + 4 * card n + δ` gives `C + (s + 1) * δ`
in degree `s + 1`. The lowest-type application uses `δ = 2`.
-/

public section

namespace TauCeti

open Matrix Submodule Finset
open PiLp (tupleSection_apply inner_eq_sum_inner_tupleSection norm_sq_eq_sum_norm_sq_tupleSection)
open scoped InnerProductSpace

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

variable {𝕜 n H : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  {ρ : Matrix n n 𝕜 →ₗ⁅𝕜⁆ Module.End 𝕜 H} {ε : n → Bool} {x : H}

private abbrev SlotArray (n : Type*) (S : Type*) (t : ℕ) :=
  PiLp 2 (fun _ : Fin t → n × n ↦ S)

/-- The detection tensor in the Hilbert space of its matrix-unit coefficients. -/
private abbrev glBlockDetectionHilbertCoordinates (ρ : Matrix n n 𝕜 →ₗ⁅𝕜⁆ Module.End 𝕜 H)
    (ε : n → Bool) (x : H) (t : ℕ) :
    glBlockDetectionSpace ρ ε x t ≃ₗ[𝕜]
      PiLp 2 (fun _ : Fin t → n × n ↦ glBlockSpan ρ ε x) :=
  glBlockDetectionCoordinates ρ ε x t ≪≫ₗ (WithLp.linearEquiv 2 𝕜 _).symm

private theorem glBlockDetectionHilbertCoordinates_apply (t : ℕ)
    (z : glBlockDetectionSpace ρ ε x t) (w : Fin t → n × n) :
    glBlockDetectionHilbertCoordinates ρ ε x t z w = glBlockDetectionCoordinates ρ ε x t z w :=
  -- Reading an entry removes the WithLp wrapper on the coefficient array.
  rfl

private def spanUnit (ρ : Matrix n n 𝕜 →ₗ⁅𝕜⁆ Module.End 𝕜 H) (ε : n → Bool) (x : H)
    (a b : n) : Module.End 𝕜 (glBlockSpan ρ ε x) :=
  if hab : ε a = ε b then
    glCompactBlockSpanAction ρ ε x (glCompactBlockSingle (R := 𝕜) ε a b hab)
  else 0

private def spanSlot {S : Type*} [AddCommGroup S] [Module 𝕜 S] (t : ℕ)
    (T : Module.End 𝕜 S) : Module.End 𝕜 (SlotArray n S t) :=
  (WithLp.linearEquiv 2 𝕜 _).symm.conj
    (LinearMap.pi fun w : Fin t → n × n ↦ T.comp (LinearMap.proj w))

variable (𝕜) in
private abbrev dualSlot {S : Type*} [AddCommGroup S] [Module 𝕜 S] {t : ℕ}
    (i : Fin t) (a b : n) : Module.End 𝕜 (SlotArray n S t) :=
  (WithLp.linearEquiv 2 𝕜 _).symm.conj (glDetectionSlot (R := 𝕜) i a b)

omit [Fintype n] [DecidableEq n] in
private theorem spanSlot_apply {S : Type*} [AddCommGroup S] [Module 𝕜 S] {t : ℕ}
    (T : Module.End 𝕜 S) (z : SlotArray n S t) (w : Fin t → n × n) :
    spanSlot t T z w = T (z w) := rfl

omit [Fintype n] in
private theorem dualSlot_apply {S : Type*} [AddCommGroup S] [Module 𝕜 S] {t : ℕ}
    (i : Fin t) (a b : n) (z : SlotArray n S t) (w : Fin t → n × n) :
    dualSlot 𝕜 i a b z w = glDetectionSlot (R := 𝕜) i a b z.ofLp w := (rfl)

private abbrev spanSlots (ρ : Matrix n n 𝕜 →ₗ⁅𝕜⁆ Module.End 𝕜 H)
    (ε : n → Bool) (x : H) (t : ℕ) (a b : n) :
    Module.End 𝕜 (SlotArray n (glBlockSpan ρ ε x) t) :=
  spanSlot t (spanUnit ρ ε x a b)

private theorem hilbertCoordinates_action (t : ℕ) (a b : n) (hab : ε a = ε b)
    (z : glBlockDetectionSpace ρ ε x t) :
    glBlockDetectionHilbertCoordinates ρ ε x t
      (glBlockDetectionAction ρ ε x t (glCompactBlockSingle (R := 𝕜) ε a b hab) z) =
      (spanSlots ρ ε x t a b + ∑ i : Fin t, dualSlot 𝕜 (S := glBlockSpan ρ ε x) i a b)
        (glBlockDetectionHilbertCoordinates ρ ε x t z) := by
  ext w : 1
  rw [glBlockDetectionHilbertCoordinates_apply, glBlockDetectionCoordinates_action_single t a b hab]
  simp only [LinearMap.add_apply, LinearMap.sum_apply, WithLp.ofLp_add, WithLp.ofLp_sum,
    Pi.add_apply, Finset.sum_apply,
    spanSlot_apply, dualSlot_apply, spanUnit, dite_eq_left hab]
  -- The array read by the slot operators is the coordinate array without its WithLp wrapper.
  rfl

private theorem hilbertDetection_glBlockCasimir [(glBlockSpan ρ ε x).HasOrthogonalProjection]
    (hρ : IsSignatureAdjointOn ρ ε (fun a b ↦ ε a = ε b)) (t : ℕ) (y : H) :
    let D := (glBlockDetectionHilbertCoordinates ρ ε x t).toLinearMap.comp
      (glBlockDetection ρ ε x t)
    D (glBlockCasimir ρ ε y) =
      (relationCasimirOf (fun a b ↦ ε a = ε b)
        (spanSlots ρ ε x t + fun a b ↦ ∑ i : Fin t, dualSlot 𝕜 i a b) :
        Module.End 𝕜 (SlotArray n (glBlockSpan ρ ε x) t)) (D y) := by
  intro D
  rw [glBlockCasimir_def, glRelationCasimir_eq_relationCasimirOf]
  apply relationCasimirOf_intertwines
  intro a b h z
  have hab := h.elim id Eq.symm
  have hc := glBlockDetection_intertwines (x := x) hρ t (glCompactBlockSingle (R := 𝕜) ε a b hab) z
  rw [coe_glCompactBlockSingle] at hc
  simp only [D, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [hc]
  exact hilbertCoordinates_action t a b hab _

variable (𝕜) in
private abbrev hilbertSection {S : Type*} [AddCommGroup S] [Module 𝕜 S] {s : ℕ} :=
  PiLp.tupleSection 𝕜 (J := n × n) (S := S) (s := s)

private theorem hilbertSection_tensors {s : ℕ} (i : Fin (s + 1)) (w : Fin s → n × n)
    (z : glBlockDetectionSpace ρ ε x (s + 1)) :
    hilbertSection 𝕜 i w (glBlockDetectionHilbertCoordinates ρ ε x (s + 1) z) =
      glBlockDetectionHilbertCoordinates ρ ε x 1 (glBlockDetectionSection ρ ε x i w z) := by
  ext p : 1
  rw [PiLp.tupleSection_apply, glBlockDetectionHilbertCoordinates_apply,
    glBlockDetectionHilbertCoordinates_apply, glBlockDetectionCoordinates_section]

omit [Fintype n] [DecidableEq n] in
private theorem hilbertSection_span {S : Type*} [AddCommGroup S] [Module 𝕜 S] {s : ℕ}
    (i : Fin (s + 1)) (w : Fin s → n × n) (T : Module.End 𝕜 S) (z : SlotArray n S (s + 1)) :
    hilbertSection 𝕜 i w (spanSlot (s + 1) T z) = spanSlot 1 T (hilbertSection 𝕜 i w z) := by
  ext p
  simp only [tupleSection_apply, spanSlot_apply]

omit [Fintype n] in
private theorem hilbertSection_slot {S : Type*} [AddCommGroup S] [Module 𝕜 S] {s : ℕ}
    (i : Fin (s + 1)) (w : Fin s → n × n) (a b : n) (z : SlotArray n S (s + 1)) :
    hilbertSection 𝕜 i w (dualSlot 𝕜 i a b z) =
      dualSlot 𝕜 (0 : Fin 1) a b (hilbertSection 𝕜 i w z) := by
  ext p
  rw [tupleSection_apply, dualSlot_apply, glDetectionSlot_insertNth,
    dualSlot_apply, glDetectionSlot_apply]
  -- Evaluating a Hilbert array reads its underlying coefficient function.
  change _ = (if (p 0).2 = a then hilbertSection 𝕜 i w z (Function.update p 0 ((p 0).1, b))
    else 0) - if (p 0).1 = b then hilbertSection 𝕜 i w z (Function.update p 0 (a, (p 0).2)) else 0
  simp only [tupleSection_apply, Function.update_self]

/-- `OrthonormalBasis.scalarComponent` for an array with one slot, indexed by the pair in that slot
instead of the one-entry tuple. -/
private def scalarComponent {S J : Type*} [NormedAddCommGroup S] [InnerProductSpace 𝕜 S]
    [Fintype J] (b : OrthonormalBasis J 𝕜 S) (k : J) :
    SlotArray n S 1 →ₗ[𝕜] EuclideanSpace 𝕜 (n × n) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 𝕜 𝕜 (Equiv.funUnique (Fin 1) (n × n))).toLinearMap.comp
    (b.scalarComponent k)

omit [DecidableEq n] in
private theorem scalarComponent_apply {S J : Type*} [NormedAddCommGroup S] [InnerProductSpace 𝕜 S]
    [Fintype J] (b : OrthonormalBasis J 𝕜 S) (k : J) (z : SlotArray n S 1) (p : n × n) :
    scalarComponent b k z p = b.repr (z (fun _ ↦ p)) k := by
  have h : uniqueElim p = fun _ : Fin 1 ↦ p := funext (uniqueElim_const p)
  simp [scalarComponent, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply, h]

omit [DecidableEq n] in
private theorem inner_eq_sum_inner_scalarComponent {S J : Type*} [NormedAddCommGroup S]
    [InnerProductSpace 𝕜 S] [Fintype J] (b : OrthonormalBasis J 𝕜 S) (z v : SlotArray n S 1) :
    ⟪z, v⟫_𝕜 = ∑ k, ⟪scalarComponent b k z, scalarComponent b k v⟫_𝕜 := by
  simp [scalarComponent, b.inner_eq_sum_inner_scalarComponent z v]

omit [DecidableEq n] in
private theorem norm_sq_eq_sum_norm_sq_scalarComponent {S J : Type*} [NormedAddCommGroup S]
    [InnerProductSpace 𝕜 S] [Fintype J] (b : OrthonormalBasis J 𝕜 S) (z : SlotArray n S 1) :
    ‖z‖ ^ 2 = ∑ k, ‖scalarComponent b k z‖ ^ 2 := by
  simp [scalarComponent, b.norm_sq_eq_sum_norm_sq_scalarComponent z]

private theorem scalarComponent_slot {S J : Type*} [NormedAddCommGroup S] [InnerProductSpace 𝕜 S]
    [Fintype J] (b : OrthonormalBasis J 𝕜 S) (k : J) (a c : n) (z : SlotArray n S 1) :
    scalarComponent b k (dualSlot 𝕜 (0 : Fin 1) a c z) =
      glDetectionDualCoordinateAction (single a c 1) (scalarComponent b k z) := by
  apply WithLp.ofLp_injective 2
  funext p
  obtain ⟨i, j⟩ := p
  -- Removing WithLp and evaluating at the pair gives the scalar coordinate.
  change scalarComponent b k (dualSlot 𝕜 (0 : Fin 1) a c z) (i, j) = _
  rw [glDetectionDualCoordinateAction_single_apply, scalarComponent_apply,
    dualSlot_apply, glDetectionSlot_apply]
  have h (q : n × n) : Function.update (fun _ : Fin 1 ↦ (i, j)) 0 q = fun _ ↦ q := by
    funext m
    rw [Subsingleton.elim m 0, Function.update_self]
  simp only [h, map_sub, apply_ite b.repr, map_zero, scalarComponent_apply]
  -- The WithLp coordinates unfold to the same scalars in every branch.
  split_ifs <;> rfl

private theorem inner_dualSlot {S : Type*} [NormedAddCommGroup S] [InnerProductSpace 𝕜 S]
    [FiniteDimensional 𝕜 S] {s : ℕ} (i : Fin (s + 1)) (a b : n)
    (z v : SlotArray n S (s + 1)) :
    ⟪dualSlot 𝕜 i a b z, v⟫_𝕜 = ⟪z, dualSlot 𝕜 i b a v⟫_𝕜 := by
  let basis := stdOrthonormalBasis 𝕜 S
  rw [inner_eq_sum_inner_tupleSection (𝕜 := 𝕜) i (dualSlot 𝕜 i a b z) v,
    inner_eq_sum_inner_tupleSection (𝕜 := 𝕜) i z (dualSlot 𝕜 i b a v)]
  refine sum_congr rfl fun w _ ↦ ?_
  rw [hilbertSection_slot, hilbertSection_slot,
    inner_eq_sum_inner_scalarComponent basis, inner_eq_sum_inner_scalarComponent basis]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [scalarComponent_slot, scalarComponent_slot]
  exact inner_glDetectionDualCoordinateAction_single a b
    (scalarComponent basis k (hilbertSection 𝕜 i w z))
    (scalarComponent basis k (hilbertSection 𝕜 i w v))

private theorem re_inner_dualSlotCasimir_le {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace 𝕜 S] [FiniteDimensional 𝕜 S] {s : ℕ}
    (i : Fin (s + 1)) (z : SlotArray n S (s + 1)) :
    RCLike.re ⟪z, relationCasimirOf (fun a b ↦ ε a = ε b) (dualSlot 𝕜 i) z⟫_𝕜 ≤
      4 * (Fintype.card n : ℝ) * ‖z‖ ^ 2 := by
  let basis := stdOrthonormalBasis 𝕜 S
  rw [inner_eq_sum_inner_tupleSection (𝕜 := 𝕜) i z, map_sum,
    norm_sq_eq_sum_norm_sq_tupleSection 𝕜 i z, Finset.mul_sum]
  refine sum_le_sum fun w _ ↦ ?_
  rw [relationCasimirOf_intertwines (fun a b ↦ ε a = ε b) (dualSlot 𝕜 i) (dualSlot 𝕜 0)
    (hilbertSection 𝕜 i w) (fun a b _ ↦ hilbertSection_slot i w a b)]
  rw [inner_eq_sum_inner_scalarComponent basis, map_sum,
    norm_sq_eq_sum_norm_sq_scalarComponent basis, Finset.mul_sum]
  refine sum_le_sum fun k _ ↦ ?_
  rw [relationCasimirOf_intertwines (fun a b ↦ ε a = ε b) (dualSlot 𝕜 0)
    (fun a b ↦ glDetectionDualCoordinateAction (single a b 1))
    (scalarComponent basis k) (fun a b _ ↦ scalarComponent_slot basis k a b)]
  simpa only [glBlockCasimir_def, glRelationCasimir_eq_relationCasimirOf] using
    re_inner_glBlockCasimir_glDetectionDualCoordinateAction_le ε
      (scalarComponent basis k (hilbertSection 𝕜 i w z))

private theorem coe_spanUnit (a b : n) (hab : ε a = ε b) (z : glBlockSpan ρ ε x) :
    (spanUnit ρ ε x a b z : H) = ρ (single a b 1) z := by
  rw [spanUnit, dite_eq_left hab, coe_glCompactBlockSpanAction_apply, coe_glCompactBlockSingle]

private theorem inner_spanSlots (hρ : IsSignatureAdjointOn ρ ε (fun a b ↦ ε a = ε b))
    (t : ℕ) (a b : n) (hab : ε a = ε b) (z v : SlotArray n (glBlockSpan ρ ε x) t) :
    ⟪spanSlots ρ ε x t a b z, v⟫_𝕜 = ⟪z, spanSlots ρ ε x t b a v⟫_𝕜 := by
  simp only [PiLp.inner_apply, spanSlot_apply]
  refine sum_congr rfl fun w _ ↦ ?_
  -- The cyclic-span inner product is the ambient inner product on the subtype.
  change ⟪(spanUnit ρ ε x a b (z w) : H), (v w : H)⟫_𝕜 =
    ⟪(z w : H), (spanUnit ρ ε x b a (v w) : H)⟫_𝕜
  rw [coe_spanUnit a b hab, coe_spanUnit b a hab.symm, hρ.inner_eq_of_eq hab hab]

private theorem inner_dualSlots_sum {S : Type*} [NormedAddCommGroup S] [InnerProductSpace 𝕜 S]
    [FiniteDimensional 𝕜 S] {s : ℕ} (a b : n)
    (z v : SlotArray n S (s + 1)) :
    ⟪(∑ i : Fin (s + 1), dualSlot 𝕜 (S := S) i a b) z, v⟫_𝕜 =
      ⟪z, (∑ i : Fin (s + 1), dualSlot 𝕜 (S := S) i b a) v⟫_𝕜 := by
  simp only [LinearMap.sum_apply, sum_inner, inner_sum]
  exact sum_congr rfl fun i _ ↦ inner_dualSlot i a b z v

private theorem relationCasimirOf_spanSlots_eq_smul {C : ℝ}
    (hC : glBlockCasimir ρ ε x = (C : 𝕜) • x) (t : ℕ)
    (z : SlotArray n (glBlockSpan ρ ε x) t) :
    relationCasimirOf (fun a b ↦ ε a = ε b) (spanSlots ρ ε x t) z = (C : 𝕜) • z := by
  apply WithLp.ofLp_injective 2
  funext w
  let ev : SlotArray n (glBlockSpan ρ ε x) t →ₗ[𝕜] glBlockSpan ρ ε x :=
    (LinearMap.proj w).comp
      (WithLp.linearEquiv 2 𝕜 ((Fin t → n × n) → glBlockSpan ρ ε x)).toLinearMap
  -- Evaluation at w is the projection of the array after removing WithLp.
  change ev (relationCasimirOf (fun a b ↦ ε a = ε b) (spanSlots ρ ε x t) z) = (C : 𝕜) • ev z
  rw [relationCasimirOf_intertwines (fun a b ↦ ε a = ε b)
    (spanSlots ρ ε x t) (spanUnit ρ ε x) ev
    (fun a b _ u ↦ spanSlot_apply (spanUnit ρ ε x a b) u w)]
  apply Subtype.ext
  have he := relationCasimirOf_intertwines (fun a b ↦ ε a = ε b)
    (spanUnit ρ ε x) (fun a b ↦ ρ (single a b 1)) (glBlockSpan ρ ε x).subtype
    (fun a b h ↦ coe_spanUnit a b (h.elim id Eq.symm)) (ev z)
  rw [← glRelationCasimir_eq_relationCasimirOf, ← glBlockCasimir_def] at he
  simpa only [Submodule.subtype_apply, Submodule.coe_smul] using
    he.trans (glBlockCasimir_apply_eq_smul_of_mem_glBlockSpan hC (ev z).property)

private theorem blockCasimir_mem_first
    (hρ : IsSignatureAdjointOn ρ ε (fun a b ↦ ε a = ε b)) {y : H}
    (hy : y ∈ glBlockFiltration ρ ε x 1 ⊓ (glBlockSpan ρ ε x)ᗮ) :
    glBlockCasimir ρ ε y ∈ glBlockFiltration ρ ε x 1 ⊓ (glBlockSpan ρ ε x)ᗮ := by
  refine ⟨glBlockCasimir_mem_glBlockFiltration hy.1, ?_⟩
  exact (isSymmetric_glBlockCasimir hρ).orthogonalComplement_mem_invtSubmodule
    (p := glBlockSpan ρ ε x) (fun _ h ↦ by
      rw [← glBlockFiltration_zero] at h ⊢
      exact glBlockCasimir_mem_glBlockFiltration h) hy.2

private theorem finite_map_firstLayer {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    [Module.Finite 𝕜 (glBlockSpan ρ ε x)] (D : H →ₗ[𝕜] V) :
    Module.Finite 𝕜 ((glBlockFiltration ρ ε x 1 ⊓ (glBlockSpan ρ ε x)ᗮ).map D) := by
  have : Module.Finite 𝕜 (glBlockFiltration ρ ε x 1) := Module.Finite.iff_fg.mpr
    (fg_glBlockFiltration_of_fg_glBlockSpan (Module.Finite.iff_fg.mp inferInstance) 1)
  have := Submodule.finiteDimensional_inf_left (glBlockFiltration ρ ε x 1) (glBlockSpan ρ ε x)ᗮ
  exact Module.Finite.map _ D

private theorem injOn_hilbertDetection [(glBlockSpan ρ ε x).HasOrthogonalProjection]
    (hρ : IsSignatureAdjointOn ρ ε (fun _ _ ↦ True)) (s : ℕ) :
    Set.InjOn ((glBlockDetectionHilbertCoordinates ρ ε x (s + 1)).toLinearMap.comp
      (glBlockDetection ρ ε x (s + 1)))
      (glBlockFiltration ρ ε x (s + 1) ⊓ (glBlockFiltration ρ ε x s)ᗮ : Submodule 𝕜 H) :=
  fun _ hu _ hv h ↦
    injOn_glBlockDetection hρ s hu hv ((glBlockDetectionHilbertCoordinates ρ ε x _).injective h)

private theorem firstLayer_form [FiniteDimensional 𝕜 (glBlockSpan ρ ε x)]
    (hρ : IsSignatureAdjointOn ρ ε (fun _ _ ↦ True)) {C δ : ℝ}
    (hfirst : ∀ (u : H) (c : ℝ), u ∈ glBlockFiltration ρ ε x 1 ⊓ (glBlockSpan ρ ε x)ᗮ →
      u ≠ 0 → glBlockCasimir ρ ε u = (c : 𝕜) • u → C + 4 * (Fintype.card n : ℝ) + δ ≤ c)
    {y : H} (hy : y ∈ glBlockFiltration ρ ε x 1 ⊓ (glBlockSpan ρ ε x)ᗮ) :
    let z := glBlockDetectionHilbertCoordinates ρ ε x 1 (glBlockDetection ρ ε x 1 y)
    (C + 4 * (Fintype.card n : ℝ) + δ) * ‖z‖ ^ 2 ≤
      RCLike.re ⟪z, (relationCasimirOf (fun a b ↦ ε a = ε b) (spanSlots ρ ε x 1 + dualSlot 𝕜 0) :
        Module.End 𝕜 (SlotArray n (glBlockSpan ρ ε x) 1)) z⟫_𝕜 := by
  intro z
  let W := glBlockFiltration ρ ε x 1 ⊓ (glBlockSpan ρ ε x)ᗮ
  let D := (glBlockDetectionHilbertCoordinates ρ ε x 1).toLinearMap.comp (glBlockDetection ρ ε x 1)
  let U := W.map D
  let T : Module.End 𝕜 (SlotArray n (glBlockSpan ρ ε x) 1) :=
    relationCasimirOf (fun a b ↦ ε a = ε b) (spanSlots ρ ε x 1 + dualSlot 𝕜 0)
  have hρK := hρ.mono (r' := fun a b ↦ ε a = ε b) (fun _ _ _ ↦ trivial)
  have hD (u : H) : D (glBlockCasimir ρ ε u) = T (D u) := by
    simpa only [Fin.sum_univ_one] using hilbertDetection_glBlockCasimir (x := x) hρK 1 u
  have hT : ∀ u ∈ U, T u ∈ U := by
    intro u hu
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hu
    exact Submodule.mem_map.mpr ⟨_, blockCasimir_mem_first hρK hv, hD v⟩
  let T₁ : Module.End 𝕜 U := T.restrict hT
  have hTs : T.IsSymmetric := by
    apply isSymmetric_relationCasimirOf
    intro a b hab u v
    simp only [Pi.add_apply, LinearMap.add_apply, inner_add_left, inner_add_right]
    rw [inner_spanSlots hρK 1 a b hab, inner_dualSlot 0 a b]
  have hts := hTs.restrict_invariant hT
  let _ : Module.Finite 𝕜 U := finite_map_firstLayer D
  let z₁ : U := ⟨z, Submodule.mem_map.mpr ⟨y, hy, rfl⟩⟩
  -- Transfer spectral bounds from the ambient layer to its finite-dimensional detected image.
  have heig (u : U) (c : ℝ) (hu : u ≠ 0) (hc : T₁ u = (c : 𝕜) • u) :
      C + 4 * (Fintype.card n : ℝ) + δ ≤ c := by
    obtain ⟨v, hv, he⟩ := Submodule.mem_map.mp u.property
    have hv0 : v ≠ 0 := by
      intro h
      apply hu
      apply Subtype.ext
      rw [← he, h, map_zero]
      -- Coercing the submodule zero gives the ambient zero.
      rfl
    have hinj : Set.InjOn D W := by
      simpa only [D, W, glBlockFiltration_zero] using injOn_hilbertDetection (x := x) hρ 0
    apply hfirst v c hv hv0
    apply hinj (blockCasimir_mem_first hρK hv) (Submodule.smul_mem W _ hv)
    rw [hD, map_smul, he]
    -- Coercion forgets the restriction and commutes with the scalar action.
    exact congrArg Subtype.val hc
  have hform := hts.le_re_inner_apply_self_of_mem_spanIndices rfl (s := Set.univ)
    (fun i _ ↦ heig _ _ ((hts.eigenvectorBasis rfl).toBasis.ne_zero i)
      (hts.apply_eigenvectorBasis rfl i))
    ((hts.eigenvectorBasis rfl).mem_spanIndices_iff.mpr
      (fun i hi ↦ (hi (Set.mem_univ i)).elim) :
      z₁ ∈ (hts.eigenvectorBasis rfl).spanIndices Set.univ)
  rw [hts z₁ z₁] at hform
  -- The induced inner product and norm agree with those of the ambient vector.
  exact hform

private theorem pair_form_of_detection [FiniteDimensional 𝕜 (glBlockSpan ρ ε x)]
    [(glBlockFiltration ρ ε x 1).HasOrthogonalProjection]
    (hρ : IsSignatureAdjointOn ρ ε (fun _ _ ↦ True)) {C δ : ℝ}
    (hfirst : ∀ (u : H) (c : ℝ), u ∈ glBlockFiltration ρ ε x 1 ⊓ (glBlockSpan ρ ε x)ᗮ →
      u ≠ 0 → glBlockCasimir ρ ε u = (c : 𝕜) • u → C + 4 * (Fintype.card n : ℝ) + δ ≤ c)
    {s : ℕ} {y : H} (hy : y ∈ (glBlockFiltration ρ ε x s)ᗮ) (i : Fin (s + 1)) :
    let z := glBlockDetectionHilbertCoordinates ρ ε x (s + 1) (glBlockDetection ρ ε x (s + 1) y)
    (C + 4 * (Fintype.card n : ℝ) + δ) * ‖z‖ ^ 2 ≤
      RCLike.re ⟪z, (relationCasimirOf (fun a b ↦ ε a = ε b)
        (spanSlots ρ ε x (s + 1) + dualSlot 𝕜 i) :
        Module.End 𝕜 (SlotArray n (glBlockSpan ρ ε x) (s + 1))) z⟫_𝕜 := by
  intro z
  rw [norm_sq_eq_sum_norm_sq_tupleSection 𝕜 i z, mul_sum,
    inner_eq_sum_inner_tupleSection (𝕜 := 𝕜) i z, map_sum]
  refine sum_le_sum fun w _ ↦ ?_
  rw [relationCasimirOf_intertwines (fun a b ↦ ε a = ε b)
    _ (spanSlots ρ ε x 1 + dualSlot 𝕜 0) (hilbertSection 𝕜 i w) ?_]
  · obtain ⟨v, hv, hv'⟩ := exists_first_layer_glBlockDetectionSection hρ hy i w
    have hs : hilbertSection 𝕜 i w z =
        glBlockDetectionHilbertCoordinates ρ ε x 1 (glBlockDetection ρ ε x 1 v) := by
      dsimp only [z]
      rw [hilbertSection_tensors, hv']
    rw [hs]
    exact firstLayer_form hρ hfirst hv
  · intro a b _ u
    simp only [Pi.add_apply, LinearMap.add_apply, map_add, hilbertSection_span, hilbertSection_slot]

/-- If the compact Casimir is scalar on the cyclic generator and the first orthogonal
layer has gap `4 * card n + δ` above the generator's eigenvalue `C`, its eigenvalues in
degree `s + 1` are at least `C + (s + 1) * δ`. -/
theorem le_glBlockCasimir_eigenvalue_of_mem_orthogonal_layer_of_first
    [FiniteDimensional 𝕜 (glBlockSpan ρ ε x)]
    (hρ : IsSignatureAdjointOn ρ ε (fun _ _ ↦ True)) {C δ θ : ℝ}
    (hC : glBlockCasimir ρ ε x = (C : 𝕜) • x)
    (hfirst : ∀ (u : H) (c : ℝ), u ∈ glBlockFiltration ρ ε x 1 ⊓ (glBlockSpan ρ ε x)ᗮ →
      u ≠ 0 → glBlockCasimir ρ ε u = (c : 𝕜) • u → C + 4 * (Fintype.card n : ℝ) + δ ≤ c)
    {s : ℕ} {y : H}
    (hy : y ∈ glBlockFiltration ρ ε x (s + 1) ⊓ (glBlockFiltration ρ ε x s)ᗮ)
    (hy0 : y ≠ 0) (hyc : glBlockCasimir ρ ε y = (θ : 𝕜) • y) :
    C + ((s : ℝ) + 1) * δ ≤ θ := by
  -- Detect the eigenvector, estimate each two-factor section, then sum the slot bounds.
  let S := glBlockSpan ρ ε x
  let D := (glBlockDetectionHilbertCoordinates ρ ε x (s + 1)).toLinearMap.comp
    (glBlockDetection ρ ε x (s + 1))
  let z := D y
  let A := spanSlots ρ ε x (s + 1)
  let B (i : Fin (s + 1)) : n → n → Module.End 𝕜 (SlotArray n S (s + 1)) := dualSlot 𝕜 i
  let Bsum (a b : n) := ∑ i, B i a b
  have hρK := hρ.mono (r' := fun a b ↦ ε a = ε b) (fun _ _ _ ↦ trivial)
  let _ : Module.Finite 𝕜 (glBlockFiltration ρ ε x 1) := Module.Finite.iff_fg.mpr
    (fg_glBlockFiltration_of_fg_glBlockSpan (Module.Finite.iff_fg.mp
      (inferInstanceAs (Module.Finite 𝕜 S))) 1)
  have hz : z ≠ 0 := by
    intro h
    apply hy0
    apply injOn_hilbertDetection hρ s hy (Submodule.zero_mem _)
    simpa only [map_zero] using h
  have he : relationCasimirOf (fun a b ↦ ε a = ε b) (A + Bsum) z = (θ : 𝕜) • z := by
    have hh : D (glBlockCasimir ρ ε y) = relationCasimirOf (fun a b ↦ ε a = ε b) (A + Bsum) z :=
      hilbertDetection_glBlockCasimir (x := x) hρK (s + 1) y
    rw [hyc, map_smul] at hh
    exact hh.symm
  have ha : relationCasimirOf (fun a b ↦ ε a = ε b) A z = (C : 𝕜) • z :=
    relationCasimirOf_spanSlots_eq_smul hC (s + 1) z
  have hrest : 0 ≤ RCLike.re ⟪z, relationCasimirOf (fun a b ↦ ε a = ε b) Bsum z⟫_𝕜 :=
    re_inner_relationCasimirOf_nonneg _ Bsum (fun a b _ u v ↦ inner_dualSlots_sum a b u v) z
  have hslot (i : Fin (s + 1)) :
      RCLike.re ⟪z, relationCasimirOf (fun a b ↦ ε a = ε b) (B i) z⟫_𝕜 ≤
        4 * (Fintype.card n : ℝ) * ‖z‖ ^ 2 :=
    re_inner_dualSlotCasimir_le i z
  have hpair (i : Fin (s + 1)) :
      (C + 4 * (Fintype.card n : ℝ) + δ) * ‖z‖ ^ 2 ≤
        RCLike.re ⟪z, relationCasimirOf (fun a b ↦ ε a = ε b) (A + B i) z⟫_𝕜 :=
    pair_form_of_detection hρ hfirst hy.2 i
  simpa only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] using
    le_eigenvalue_of_relationCasimirOf_slot_bounds
      (fun a b ↦ ε a = ε b) A B hz he ha hrest hpair hslot

end

end TauCeti
