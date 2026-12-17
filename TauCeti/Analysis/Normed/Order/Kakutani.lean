/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import TauCeti.Analysis.Normed.Order.StateSpace.Extreme
import Mathlib.Topology.Algebra.Module.LocallyConvex
import TauCeti.Algebra.Order.Group.Pointwise.Interval
import TauCeti.Analysis.Normed.Order.PositiveDual
import TauCeti.Topology.Algebra.Module.Spaces.WeakDual

/-!
# Kakutani representation of order-unit Banach lattices

For a real Banach lattice with an order-unit norm, the normalized lattice homomorphisms form
a compact Hausdorff space. Evaluation gives a surjective linear isometry onto the continuous
real-valued functions on that space.

## Main declarations

* `IsOrderUnitNorm.map_sup_of_mem_extremePoints_stateSpace`: extreme states preserve suprema.
* `OrderUnit.latticeStateSpace`: the set of states that preserve suprema.
* `TauCeti.exists_linearIsometryEquiv_continuousMap`: the Kakutani representation.

## References

* P. van den Bosch, *The Grothendieck property of Weak Lp spaces and Marcinkiewicz spaces*,
  TU Delft master's thesis, 2019, Theorem 2.14.
* P. van den Bosch, *GrothendieckMarcinkiewicz*, the original Kakutani proof (Apache-2.0).
  <https://github.com/pascalvdbosch/GrothendieckMarcinkiewicz/blob/d21e468561467f1c8944006c718fea52ce016e4b/GrothendieckMarcinkiewicz/Lattice/Kakutani.lean>
-/

public section

open Set WeakDual

namespace TauCeti.IsOrderUnitNorm

open scoped Pointwise

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [IsOrderedAddMonoid E] {e : E}

private def boundedByNatSmul (p : E) : AddSubmonoid E where
  carrier := {y | ∃ n : ℕ, y ≤ n • p}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro a b ⟨m, hm⟩ ⟨n, hn⟩
    exact ⟨m + n, by rw [add_nsmul]; exact add_le_add hm hn⟩

omit [NormedSpace ℝ E] in
private theorem boundedByNatSmul_isHereditary (p : E) :
    IsHereditary (boundedByNatSmul p) := by
  rw [isHereditary_def]
  rintro a b _ hab ⟨n, hn⟩
  exact ⟨n, hab.trans hn⟩

variable [HasSolidNorm E]

private theorem apply_eq_zero_or_apply_eq_zero_of_inf_eq_zero (he : IsOrderUnitNorm e)
    {φ : WeakDual ℝ E} (hφ : φ ∈ extremePoints ℝ (OrderUnit.stateSpace e))
    {p q : E} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p ⊓ q = 0) : φ p = 0 ∨ φ q = 0 := by
  let I := boundedByNatSmul p
  have hI : IsHereditary I := boundedByNatSmul_isHereditary p
  set g := (toStrongDual φ).posPartOn hI with hg
  have hmono := OrderUnit.monotone_of_mem_stateSpace hφ.1
  have hle (x : E) (hx : 0 ≤ x) : g x ≤ φ x := by
    rw [hg, StrongDual.posPartOn_apply_of_nonneg _ hI hx]
    exact AddMonoidHom.posPartSupOn_le (φ := (toStrongDual φ).toAddMonoidHom) hx
      fun y _ hyx _ ↦ hmono hyx
  have hgp : g p = φ p :=
    le_antisymm (hle p hp) ((toStrongDual φ).le_posPartOn_apply hI hp ⟨1, by simp⟩)
  have hgq : g q = 0 := by
    rw [hg, StrongDual.posPartOn_apply_of_nonneg _ hI hq]
    refine le_antisymm (AddMonoidHom.posPartSupOn_le (φ := (toStrongDual φ).toAddMonoidHom) hq
      (fun y hy hyq ⟨n, hn⟩ ↦ ?_))
      (StrongDual.posPartSupOn_nonneg hq)
    rw [eq_zero_of_le_nsmul_of_le_disjoint hp hpq n hy hn hyq, map_zero]
  have hmul (x : E) : g x = g e * φ x :=
    he.apply_eq_mul_of_mem_extremePoints_stateSpace hφ
      (g := g.toContinuousLinearMap) g.monotone hle x
  by_cases hp₀ : φ p = 0
  · exact Or.inl hp₀
  right
  have he₁ : g e = 1 := mul_right_cancel₀ hp₀ (by rw [← hmul p, hgp, one_mul])
  simpa only [hgq, he₁, one_mul, eq_comm] using hmul q

/-- On a normed vector lattice with the order-unit norm of `e`, an extreme point of the state
space of `e` preserves binary suprema. -/
theorem map_sup_of_mem_extremePoints_stateSpace (he : IsOrderUnitNorm e)
    {φ : WeakDual ℝ E} (hφ : φ ∈ extremePoints ℝ (OrderUnit.stateSpace e)) (a b : E) :
    φ (a ⊔ b) = max (φ a) (φ b) := by
  have hstate := extremePoints_subset hφ
  have hsup : a ⊔ b = b + (a - b)⁺ := by
    rw [posPart_def, show (0 : E) = b - b from (sub_self b).symm, ← sup_sub, add_sub_cancel]
  have hsub : φ a - φ b = φ (a - b)⁺ - φ (a - b)⁻ := by
    rw [← map_sub, ← map_sub, posPart_sub_negPart]
  have hp := OrderUnit.map_nonneg_of_mem_stateSpace hstate (posPart_nonneg (a - b))
  have hn := OrderUnit.map_nonneg_of_mem_stateSpace hstate (negPart_nonneg (a - b))
  rw [hsup, map_add]
  rcases he.apply_eq_zero_or_apply_eq_zero_of_inf_eq_zero hφ
      (posPart_nonneg (a - b)) (negPart_nonneg (a - b)) (posPart_inf_negPart_eq_zero _) with h | h
  · rw [h, add_zero, max_eq_right (by linarith)]
  · rw [max_eq_left (by linarith)]
    linarith

end TauCeti.IsOrderUnitNorm

namespace TauCeti.OrderUnit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] {e : E}

/-- The state space restricted to the functionals preserving lattice suprema. -/
def latticeStateSpace (e : E) : Set (WeakDual ℝ E) :=
  OrderUnit.stateSpace e ∩ {φ | ∀ a b : E, φ (a ⊔ b) = max (φ a) (φ b)}

/-- A lattice state is a state that preserves binary suprema. -/
theorem mem_latticeStateSpace_iff {φ : WeakDual ℝ E} :
    φ ∈ latticeStateSpace e ↔
      φ ∈ stateSpace e ∧ ∀ a b : E, φ (a ⊔ b) = max (φ a) (φ b) :=
  Iff.rfl

/-- The lattice states form a closed subset of the weak dual. -/
theorem isClosed_latticeStateSpace : IsClosed (latticeStateSpace e) := by
  rw [latticeStateSpace, show {φ : WeakDual ℝ E | ∀ a b : E, φ (a ⊔ b) = max (φ a) (φ b)} =
    ⋂ a : E, ⋂ b : E, {φ | φ (a ⊔ b) = max (φ a) (φ b)} by ext; simp]
  exact OrderUnit.isClosed_stateSpace.inter (isClosed_iInter fun a ↦ isClosed_iInter fun b ↦
    isClosed_eq (WeakDual.continuous_eval continuous_id _)
      ((WeakDual.continuous_eval continuous_id _).max (WeakDual.continuous_eval continuous_id _)))

end TauCeti.OrderUnit

namespace TauCeti.IsOrderUnitNorm

open OrderUnit

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [IsOrderedAddMonoid E] [HasSolidNorm E] {e : E}

omit [IsOrderedAddMonoid E] [HasSolidNorm E] in
/-- The lattice states of an order-unit norm form a compact space. -/
theorem isCompact_latticeStateSpace (he : IsOrderUnitNorm e) :
    IsCompact (latticeStateSpace e) :=
  he.isCompact_stateSpace.of_isClosed_subset isClosed_latticeStateSpace
    (fun _ h ↦ (mem_latticeStateSpace_iff.1 h).1)

/-- Every extreme state is a lattice state. -/
theorem extremePoints_stateSpace_subset_latticeStateSpace (he : IsOrderUnitNorm e) :
    extremePoints ℝ (stateSpace e) ⊆ latticeStateSpace e :=
  fun _ h ↦ mem_latticeStateSpace_iff.2 ⟨extremePoints_subset h,
    he.map_sup_of_mem_extremePoints_stateSpace h⟩

omit [IsOrderedAddMonoid E] [HasSolidNorm E] in
private noncomputable def evaluationOnLatticeStates (e : E) :
    E →ₗ[ℝ] C(latticeStateSpace e, ℝ) where
  toFun x := ⟨fun φ ↦ φ.val x,
    (WeakDual.continuous_eval continuous_id x).comp continuous_subtypeVal⟩
  map_add' x y := ContinuousMap.ext fun φ ↦ map_add φ.val x y
  map_smul' c x := ContinuousMap.ext fun φ ↦ map_smul φ.val c x

omit [IsOrderedAddMonoid E] [HasSolidNorm E] in
@[simp] private theorem evaluationOnLatticeStates_apply (x : E) (φ : latticeStateSpace e) :
    evaluationOnLatticeStates e x φ = φ.val x := rfl

omit [IsOrderedAddMonoid E] [HasSolidNorm E] in
private theorem evaluationSeparates :
    (range (evaluationOnLatticeStates e)).SeparatesPointsStrongly := by
  let S := evaluationOnLatticeStates e
  intro f a b
  by_cases hab : a = b
  · subst b
    have h : S (f a • e) a = f a := by
      simp [S, OrderUnit.apply_eq_one_of_mem_stateSpace a.property.1]
    exact ⟨S (f a • e), mem_range_self _, h, h⟩
  obtain ⟨x, hx⟩ := DFunLike.ne_iff.1 (fun h ↦ hab (Subtype.ext h))
  let c := (f a - f b) / (a.val x - b.val x)
  let d := f a - c * a.val x
  refine ⟨S (c • x + d • e), mem_range_self _, ?_, ?_⟩
  · rw [evaluationOnLatticeStates_apply]
    simp only [map_add, map_smul, smul_eq_mul,
      OrderUnit.apply_eq_one_of_mem_stateSpace a.property.1, mul_one, d]
    ring
  · rw [evaluationOnLatticeStates_apply]
    simp only [map_add, map_smul, smul_eq_mul,
      OrderUnit.apply_eq_one_of_mem_stateSpace b.property.1, mul_one, d, c]
    field_simp [sub_ne_zero.2 hx]
    ring

/-- Kakutani representation for a real Banach lattice with an order-unit norm. -/
theorem exists_linearIsometryEquiv_continuousMap
    [CompleteSpace E] (he : IsOrderUnitNorm e) :
    ∃ (K : Type u) (_ : TopologicalSpace K) (_ : CompactSpace K) (_ : T2Space K)
      (S : E ≃ₗᵢ[ℝ] C(K, ℝ)), (∀ a b, S (a ⊔ b) = S a ⊔ S b) ∧ S e = 1 := by
  let K := latticeStateSpace e
  have hc : IsCompact K := he.isCompact_latticeStateSpace
  let : CompactSpace K := isCompact_iff_compactSpace.1 hc
  let S := evaluationOnLatticeStates e
  have hsup (a b : E) : S (a ⊔ b) = S a ⊔ S b := ContinuousMap.ext fun φ ↦ φ.property.2 a b
  have hinf (a b : E) : S (a ⊓ b) = S a ⊓ S b := by
    refine ContinuousMap.ext fun φ ↦ ?_
    simp only [S, ContinuousMap.inf_apply, evaluationOnLatticeStates_apply]
    have hab : a ⊓ b = -(-a ⊔ -b) := by rw [neg_sup, neg_neg, neg_neg]
    rw [hab, map_neg, φ.property.2, map_neg, map_neg, ← neg_inf, neg_neg]
  have hnorm (x : E) : ‖S x‖ = ‖x‖ := by
    refine le_antisymm ((ContinuousMap.norm_le _ (norm_nonneg x)).2 fun φ ↦ ?_) ?_
    · exact (Real.norm_eq_abs _).trans_le (he.abs_apply_le_of_mem_stateSpace φ.property.1 x)
    · obtain ⟨φ, hφ, hφx⟩ :=
        he.exists_mem_extremePoints_stateSpace_apply_eq_norm (abs_nonneg x)
      let χ : K := ⟨φ, he.extremePoints_stateSpace_subset_latticeStateSpace hφ⟩
      have h := (S x).norm_coe_le_norm χ
      rw [evaluationOnLatticeStates_apply] at h
      rw [Real.norm_eq_abs] at h
      have hφabs : φ |x| = |φ x| := by
        rw [show |x| = x ⊔ -x from rfl, he.map_sup_of_mem_extremePoints_stateSpace hφ,
          map_neg, abs_eq_max_neg]
      rw [hφabs, norm_abs_eq_norm] at hφx
      exact hφx ▸ h
  have hisom : Isometry S := AddMonoidHomClass.isometry_of_norm S hnorm
  have hclosed : IsClosed (range S) := hisom.isClosedEmbedding.isClosed_range
  have hdense := ContinuousMap.sublattice_closure_eq_top (range S) ⟨S 0, mem_range_self _⟩
    (by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact ⟨a ⊓ b, hinf a b⟩)
    (by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact ⟨a ⊔ b, hsup a b⟩)
    (evaluationSeparates (e := e))
  have hsurj : Function.Surjective S := by
    rw [hclosed.closure_eq] at hdense
    exact Set.range_eq_univ.mp hdense
  let T : E →ₗᵢ[ℝ] C(K, ℝ) := ⟨S, hnorm⟩
  refine ⟨↑K, inferInstance, inferInstance, inferInstance, LinearIsometryEquiv.ofSurjective T hsurj,
    hsup, ContinuousMap.ext fun φ ↦ OrderUnit.apply_eq_one_of_mem_stateSpace φ.property.1⟩

end TauCeti.IsOrderUnitNorm

namespace TauCeti

open Metric

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [IsOrderedAddMonoid E] [HasSolidNorm E] [PosSMulMono ℝ E] {e : E}

/-- A real Banach lattice whose closed unit ball is the symmetric interval generated by
`e` is isometrically lattice-isomorphic to continuous functions on a compact Hausdorff space.
The zero lattice is represented by the empty space. -/
theorem exists_linearIsometryEquiv_continuousMap [CompleteSpace E]
    (he : closedBall (0 : E) 1 = Icc (-e) e) :
    ∃ (K : Type u) (_ : TopologicalSpace K) (_ : CompactSpace K) (_ : T2Space K)
      (S : E ≃ₗᵢ[ℝ] C(K, ℝ)), (∀ a b, S (a ⊔ b) = S a ⊔ S b) ∧ S e = 1 := by
  have hnorm {x : E} {r : ℝ} (hr : 0 ≤ r) :
      ‖x‖ ≤ r ↔ -(r • e) ≤ x ∧ x ≤ r • e :=
    norm_le_iff_of_closedBall_eq_Icc he hr
  by_cases he0 : e = 0
  · have hzero (x : E) : x = 0 := by
      have h := (hnorm (x := x) (norm_nonneg x)).1 le_rfl
      simpa only [he0, smul_zero, neg_zero, ← le_antisymm_iff] using h.symm
    let K : Type u := PEmpty
    let : TopologicalSpace K := ⊥
    let T : E →ₗᵢ[ℝ] C(K, ℝ) :=
      ⟨0, fun x ↦ by rw [hzero x, LinearMap.zero_apply, norm_zero, norm_zero]⟩
    let S := LinearIsometryEquiv.ofSurjective T fun f ↦ ⟨0, Subsingleton.elim _ _⟩
    exact ⟨K, inferInstance, inferInstance, inferInstance, S,
      fun _ _ ↦ Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  exact (IsOrderUnitNorm.of_closedBall_eq_Icc he he0).exists_linearIsometryEquiv_continuousMap

end TauCeti
