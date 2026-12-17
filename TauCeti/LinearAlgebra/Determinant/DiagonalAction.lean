/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import TauCeti.LinearAlgebra.Determinant.InvariantSum
import Mathlib.Analysis.Real.Sqrt

/-!
# Positive diagonal actions on a real vector space

Every invariant subspace splits as a sum of weight spaces.
To separate one weight, successively apply linear polynomials in
the action that cancel the other weights. The determinant on each invariant
subspace is positive. It factors into the determinants on its contracting
and expanding parts.
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace LinearMap

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {F : Module.End ℝ V} {D : Submodule ℝ V}

/-- Linear coordinates in which the action is diagonal with positive entries. -/
structure DiagonalAction (F : Module.End ℝ V) (ι : Type*) [Fintype ι] where
  /-- The coordinate system. -/
  e : V ≃L[ℝ] (ι → ℝ)
  /-- The eigenvalue of each coordinate. -/
  scale : ι → ℝ
  /-- Every eigenvalue is positive. -/
  positive : ∀ i, 0 < scale i
  /-- The action multiplies each coordinate by its eigenvalue. -/
  diagonal : ∀ x i, e (F x) i = scale i * e x i

namespace DiagonalAction

variable (C : DiagonalAction F ι)

/-- The part of a subspace on which all coordinates have weights in `p`. -/
def part (D : Submodule ℝ V) (p : ℝ → Prop) : Submodule ℝ V where
  carrier := {x | x ∈ D ∧ ∀ i, ¬p (C.scale i) → C.e x i = 0}
  add_mem' := by
    intro x y hx hy
    refine ⟨D.add_mem hx.1 hy.1, fun i hi ↦ ?_⟩
    rw [map_add, Pi.add_apply, hx.2 i hi, hy.2 i hi, zero_add]
  zero_mem' := ⟨D.zero_mem, by simp⟩
  smul_mem' := by
    intro r x hx
    refine ⟨D.smul_mem r hx.1, fun i hi ↦ ?_⟩
    rw [map_smul, Pi.smul_apply, hx.2 i hi, smul_zero]

theorem mem_part {p : ℝ → Prop} {x : V} :
    x ∈ C.part D p ↔ x ∈ D ∧ ∀ i, ¬p (C.scale i) → C.e x i = 0 := Iff.rfl

theorem part_invariant (hd : ∀ x ∈ D, F x ∈ D) (p : ℝ → Prop) :
    ∀ x ∈ C.part D p, F x ∈ C.part D p := by
  intro x hx
  refine ⟨hd x hx.1, fun i hi ↦ ?_⟩
  rw [C.diagonal, hx.2 i hi, mul_zero]

theorem part_disjoint (D : Submodule ℝ V) {p q : ℝ → Prop}
    (h : ∀ i, p (C.scale i) → ¬q (C.scale i)) : Disjoint (C.part D p) (C.part D q) := by
  refine Submodule.disjoint_def.mpr fun x hx hy ↦ C.e.injective ?_
  rw [map_zero]
  ext i
  by_cases hp : p (C.scale i)
  · exact hy.2 i (h i hp)
  · exact hx.2 i hp

private theorem project_weight (hd : ∀ x ∈ D, F x ∈ D) {x : V} (hx : x ∈ D)
    (r : ℝ) (T : Finset ℝ) :
    ∃ y ∈ D, (∀ i, C.scale i = r → C.e y i = C.e x i) ∧
      ∀ i, C.scale i ∈ T → C.scale i ≠ r → C.e y i = 0 := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨x, hx, fun _ _ ↦ rfl, by simp⟩
  | @insert a T _ ih =>
    obtain ⟨y, hy, he, hz⟩ := ih
    by_cases ha : a = r
    · refine ⟨y, hy, he, fun i hi hn ↦ ?_⟩
      exact hz i ((Finset.mem_insert.mp hi).resolve_left (ha ▸ hn)) hn
    refine ⟨(r - a)⁻¹ • (F y - a • y), D.smul_mem _ (D.sub_mem (hd _ hy)
      (D.smul_mem _ hy)), fun i hi ↦ ?_, fun i hi hn ↦ ?_⟩
    · simp only [map_smul, map_sub, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, C.diagonal,
        hi, he i hi, ← sub_mul]
      exact inv_mul_cancel_left₀ (sub_ne_zero.mpr (Ne.symm ha)) _
    · simp only [map_smul, map_sub, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, C.diagonal]
      rcases Finset.mem_insert.mp hi with h | h
      · rw [h, sub_self, mul_zero]
      · rw [hz i h hn, mul_zero, mul_zero, sub_self, mul_zero]

/-- To prove that a subspace contains an invariant subspace, it is sufficient
to check this on vectors of a single weight. -/
theorem le_of_weight_vectors (hd : ∀ x ∈ D, F x ∈ D) {U : Submodule ℝ V}
    (h : ∀ r : ℝ, ∀ x ∈ D, (∀ i, C.scale i ≠ r → C.e x i = 0) → x ∈ U) :
    D ≤ U := by
  classical
  intro x hx
  let T := Finset.univ.image C.scale
  have hm (i : ι) : C.scale i ∈ T := Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  choose f hf he hz using fun r ↦ C.project_weight hd hx r T
  have hs : x = ∑ r ∈ T, f r := by
    apply C.e.injective
    rw [map_sum]
    ext i
    rw [Finset.sum_apply, Finset.sum_eq_single_of_mem (C.scale i) (hm i)]
    · exact (he _ i rfl).symm
    · exact fun r _ hr ↦ hz r i (hm i) (Ne.symm hr)
  rw [hs]
  refine Submodule.sum_mem _ fun r _ ↦ ?_
  exact h r _ (hf r) (fun i ↦ hz r i (hm i))

/-- If two predicates cover all coordinate weights, their parts span the invariant subspace. -/
theorem sup_parts (hd : ∀ x ∈ D, F x ∈ D) {p q : ℝ → Prop}
    (h : ∀ i, p (C.scale i) ∨ q (C.scale i)) :
    C.part D p ⊔ C.part D q = D := by
  refine le_antisymm (sup_le (fun _ hx ↦ hx.1) (fun _ hx ↦ hx.1)) ?_
  apply C.le_of_weight_vectors hd
  intro r x hx hz
  by_cases hp : p r
  · exact Submodule.mem_sup_left ⟨hx, fun i hi ↦ hz i (fun h' ↦ hi (h'.symm ▸ hp))⟩
  · refine Submodule.mem_sup_right ⟨hx, fun i hi ↦ hz i ?_⟩
    intro he
    exact hp (he ▸ (h i).resolve_right hi)

private theorem det_eq_mul_of_parts (hd : ∀ x ∈ D, F x ∈ D)
    (p q : ℝ → Prop) (hi : ∀ i, p (C.scale i) → ¬q (C.scale i))
    (hs : ∀ i, p (C.scale i) ∨ q (C.scale i)) :
    LinearMap.det (F.restrict hd) =
      LinearMap.det (F.restrict (C.part_invariant hd p)) *
        LinearMap.det (F.restrict (C.part_invariant hd q)) := by
  have : FiniteDimensional ℝ V :=
    FiniteDimensional.of_injective C.e.toLinearEquiv.toLinearMap C.e.injective
  exact det_restrict_eq_mul _ _ hd (C.part_disjoint D hi) (C.sup_parts hd hs)

/-- The determinant is the product of the determinants on the contracting
and expanding parts. The action fixes the remaining part pointwise. -/
theorem det_eq_mul (hd : ∀ x ∈ D, F x ∈ D) :
    LinearMap.det (F.restrict hd) =
      LinearMap.det (F.restrict (C.part_invariant hd (· < 1))) *
        LinearMap.det (F.restrict (C.part_invariant hd (1 < ·))) := by
  let W := C.part D (1 ≤ ·)
  have hw : ∀ x ∈ W, F x ∈ W := C.part_invariant hd _
  have he : C.part W (1 < ·) = C.part D (1 < ·) := by
    ext x
    exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦
      ⟨⟨h.1, fun i hi ↦ h.2 i (fun ht ↦ hi ht.le)⟩, h.2⟩⟩
  have hf : F.restrict (C.part_invariant hw (· ≤ 1)) = 1 := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    apply C.e.injective
    ext i
    change C.e (F (x : V)) i = C.e x i
    rw [C.diagonal]
    rcases lt_trichotomy (C.scale i) 1 with h | h | h
    · rw [x.property.1.2 i h.not_ge, mul_zero]
    · rw [h, one_mul]
    · rw [x.property.2 i h.not_ge, mul_zero]
  rw [C.det_eq_mul_of_parts hd (· < 1) (1 ≤ ·) (fun _ h ↦ h.not_ge) (fun _ ↦ lt_or_ge _ _),
    C.det_eq_mul_of_parts hw (· ≤ 1) (1 < ·) (fun _ h ↦ h.not_gt) (fun _ ↦ le_or_gt _ _),
    hf, map_one, one_mul, det_restrict_congr _ (C.part_invariant hd (1 < ·)) he]

include C in
private theorem det_nonneg (hd : ∀ x ∈ D, F x ∈ D) :
    0 ≤ LinearMap.det (F.restrict hd) := by
  let f : Module.End ℝ V := C.e.symm.toLinearEquiv.toLinearMap.comp
    (LinearMap.pi fun i ↦ Real.sqrt (C.scale i) •
      (LinearMap.proj i).comp C.e.toLinearEquiv.toLinearMap)
  have hf (x : V) (i : ι) : C.e (f x) i = Real.sqrt (C.scale i) * C.e x i := by
    simp [f]
  have hm : D ≤ D.comap f := by
    apply C.le_of_weight_vectors hd
    intro r x hx hz
    have he : f x = Real.sqrt r • x := by
      apply C.e.injective
      ext i
      rw [hf, map_smul, Pi.smul_apply, smul_eq_mul]
      by_cases hi : C.scale i = r
      · rw [hi]
      · rw [hz i hi, mul_zero, mul_zero]
    rw [Submodule.mem_comap, he]
    exact D.smul_mem _ hx
  have h : ∀ x ∈ D, f x ∈ D := fun _ hx ↦ hm hx
  have he : F.restrict hd = f.restrict h * f.restrict h := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    apply C.e.injective
    ext i
    change C.e (F (x : V)) i = C.e (f (f x)) i
    rw [C.diagonal, hf, hf, ← mul_assoc, Real.mul_self_sqrt (C.positive i).le]
  rw [he, map_mul]
  exact mul_self_nonneg _

include C in
/-- Positive weights give a positive determinant on each invariant subspace. -/
theorem det_pos (hd : ∀ x ∈ D, F x ∈ D) : 0 < LinearMap.det (F.restrict hd) := by
  have : FiniteDimensional ℝ V :=
    FiniteDimensional.of_injective C.e.toLinearEquiv.toLinearMap C.e.injective
  have hi : Function.Injective (F.restrict hd) := by
    intro x y h
    have he : F (x : V) = F (y : V) := congrArg Subtype.val h
    apply Subtype.ext
    apply C.e.injective
    funext i
    apply mul_left_cancel₀ (C.positive i).ne'
    rw [← C.diagonal, ← C.diagonal, he]
  exact lt_of_le_of_ne (C.det_nonneg hd) fun h ↦
    (LinearMap.det_eq_zero_iff_ker_ne_bot.mp h.symm) (LinearMap.ker_eq_bot.mpr hi)

end DiagonalAction

end LinearMap
