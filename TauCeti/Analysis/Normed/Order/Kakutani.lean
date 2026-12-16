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
* `IsOrderUnitNorm.latticeStateSpace`: the set of states that preserve suprema.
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

omit [NormedSpace ℝ E] in
private theorem eq_zero_of_le_nsmul_of_le_disjoint {p q : E}
    (hp : 0 ≤ p) (hpq : p ⊓ q = 0) (n : ℕ) {y : E}
    (hy : 0 ≤ y) (hyp : y ≤ n • p) (hyq : y ≤ q) : y = 0 := by
  induction n generalizing y with
  | zero =>
    exact le_antisymm (by simpa using hyp) hy
  | succ n ih =>
    have hy' : y ∈ Icc (0 : E) (n • p) + Icc 0 p := by
      rw [Icc_add_Icc_of_semilatticeSup (nsmul_nonneg hp n) hp, zero_add, ← succ_nsmul]
      exact ⟨hy, hyp⟩
    obtain ⟨u, hu, v, hv, rfl⟩ := Set.mem_add.1 hy'
    have hqv := (le_add_of_nonneg_left hu.1).trans hyq
    have hv₀ := le_antisymm ((le_inf hv.2 hqv).trans_eq hpq) hv.1
    rw [hv₀, add_zero] at hyq ⊢
    exact ih hu.1 hu.2 hyq

variable [HasSolidNorm E]

private theorem apply_eq_zero_or_apply_eq_zero_of_inf_eq_zero (he : IsOrderUnitNorm e)
    {φ : WeakDual ℝ E} (hφ : φ ∈ extremePoints ℝ (OrderUnit.stateSpace e))
    {p q : E} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p ⊓ q = 0) : φ p = 0 ∨ φ q = 0 := by
  let I := boundedByNatSmul p
  have hI : IsHereditary I := boundedByNatSmul_isHereditary p
  let g := (toStrongDual φ).posPartOn hI
  have hmono := OrderUnit.monotone_of_mem_stateSpace hφ.1
  have hle (x : E) (hx : 0 ≤ x) : g x ≤ φ x := by
    change (toStrongDual φ).posPartOn hI x ≤ φ x
    rw [StrongDual.posPartOn_apply_of_nonneg _ hI hx]
    exact AddMonoidHom.posPartSupOn_le (φ := (toStrongDual φ).toAddMonoidHom) hx
      fun y _ hyx _ ↦ hmono hyx
  have hgp : g p = φ p :=
    le_antisymm (hle p hp) ((toStrongDual φ).le_posPartOn_apply hI hp ⟨1, by simp⟩)
  have hgq : g q = 0 := by
    change (toStrongDual φ).posPartOn hI q = 0
    rw [StrongDual.posPartOn_apply_of_nonneg _ hI hq]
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

/-- An extreme state on a normed vector lattice preserves binary suprema. -/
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

/-- The state space restricted to the functionals preserving lattice suprema. -/
def latticeStateSpace (e : E) : Set (WeakDual ℝ E) :=
  OrderUnit.stateSpace e ∩ {φ | ∀ a b : E, φ (a ⊔ b) = max (φ a) (φ b)}

omit [IsOrderedAddMonoid E] [HasSolidNorm E] in
theorem isClosed_latticeStateSpace : IsClosed (latticeStateSpace e) := by
  rw [latticeStateSpace, show {φ : WeakDual ℝ E | ∀ a b : E, φ (a ⊔ b) = max (φ a) (φ b)} =
    ⋂ a : E, ⋂ b : E, {φ | φ (a ⊔ b) = max (φ a) (φ b)} by ext; simp]
  exact OrderUnit.isClosed_stateSpace.inter (isClosed_iInter fun a ↦ isClosed_iInter fun b ↦
    isClosed_eq (WeakDual.continuous_eval continuous_id _)
      ((WeakDual.continuous_eval continuous_id _).max (WeakDual.continuous_eval continuous_id _)))

omit [IsOrderedAddMonoid E] [HasSolidNorm E] in
private noncomputable def evaluationOnLatticeStates (e : E) :
    E →ₗ[ℝ] C(latticeStateSpace e, ℝ) where
  toFun x := ⟨fun φ ↦ φ.val x,
    (WeakDual.continuous_eval continuous_id x).comp continuous_subtypeVal⟩
  map_add' x y := ContinuousMap.ext fun φ ↦ map_add φ.val x y
  map_smul' c x := ContinuousMap.ext fun φ ↦ map_smul φ.val c x

omit [IsOrderedAddMonoid E] [HasSolidNorm E] in
private theorem evaluationSeparates :
    (range (evaluationOnLatticeStates e)).SeparatesPointsStrongly := by
  let S := evaluationOnLatticeStates e
  intro f a b
  by_cases hab : a = b
  · subst b
    exact ⟨S (f a • e), mem_range_self _, by
      change a.val (f a • e) = f a
      simp [OrderUnit.apply_eq_one_of_mem_stateSpace a.property.1], by
      change a.val (f a • e) = f a
      simp [OrderUnit.apply_eq_one_of_mem_stateSpace a.property.1]⟩
  obtain ⟨x, hx⟩ := DFunLike.ne_iff.1 (fun h ↦ hab (Subtype.ext h))
  let c := (f a - f b) / (a.val x - b.val x)
  let d := f a - c * a.val x
  refine ⟨S (c • x + d • e), mem_range_self _, ?_, ?_⟩
  · change a.val (c • x + d • e) = f a
    simp only [map_add, map_smul, smul_eq_mul,
      OrderUnit.apply_eq_one_of_mem_stateSpace a.property.1, mul_one, d]
    ring
  · change b.val (c • x + d • e) = f b
    simp only [map_add, map_smul, smul_eq_mul,
      OrderUnit.apply_eq_one_of_mem_stateSpace b.property.1, mul_one, d, c]
    field_simp [sub_ne_zero.2 hx]
    ring

/-- Kakutani representation for a real Banach lattice with an order-unit norm. -/
private theorem exists_linearIsometryEquiv_continuousMap_of_isOrderUnitNorm
    [CompleteSpace E] (he : IsOrderUnitNorm e) :
    ∃ (K : Type u) (_ : TopologicalSpace K) (_ : CompactSpace K) (_ : T2Space K)
      (S : E ≃ₗᵢ[ℝ] C(K, ℝ)), (∀ a b, S (a ⊔ b) = S a ⊔ S b) ∧ S e = 1 := by
  let K := latticeStateSpace e
  have hc : IsCompact K :=
    he.isCompact_stateSpace.of_isClosed_subset isClosed_latticeStateSpace inter_subset_left
  let : CompactSpace K := isCompact_iff_compactSpace.1 hc
  let S := evaluationOnLatticeStates e
  have hsup (a b : E) : S (a ⊔ b) = S a ⊔ S b := ContinuousMap.ext fun φ ↦ φ.property.2 a b
  have hinf (a b : E) : S (a ⊓ b) = S a ⊓ S b := by
    refine ContinuousMap.ext fun φ ↦ ?_
    change φ.val (a ⊓ b) = min (φ.val a) (φ.val b)
    have hab : a ⊓ b = -(-a ⊔ -b) := by rw [neg_sup, neg_neg, neg_neg]
    rw [hab, map_neg, φ.property.2, map_neg, map_neg, ← neg_inf, neg_neg]
  have hnorm (x : E) : ‖S x‖ = ‖x‖ := by
    refine le_antisymm ((ContinuousMap.norm_le _ (norm_nonneg x)).2 fun φ ↦ ?_) ?_
    · exact (Real.norm_eq_abs _).trans_le (he.abs_apply_le_of_mem_stateSpace φ.property.1 x)
    · obtain ⟨φ, hφ, hφx⟩ :=
        he.exists_mem_extremePoints_stateSpace_apply_eq_norm (abs_nonneg x)
      let χ : K := ⟨φ, extremePoints_subset hφ, he.map_sup_of_mem_extremePoints_stateSpace hφ⟩
      have h := (S x).norm_coe_le_norm χ
      change ‖φ x‖ ≤ ‖S x‖ at h
      rw [Real.norm_eq_abs] at h
      have hφabs : φ |x| = |φ x| := by
        change φ (x ⊔ -x) = _
        rw [he.map_sup_of_mem_extremePoints_stateSpace hφ, map_neg]
        rfl
      rw [hφabs, norm_abs_eq_norm] at hφx
      exact hφx ▸ h
  have hisom : Isometry S := AddMonoidHomClass.isometry_of_norm S hnorm
  have hclosed : IsClosed (range S) := hisom.isClosedEmbedding.isClosed_range
  have hdense := ContinuousMap.sublattice_closure_eq_top (range S) ⟨S 0, mem_range_self _⟩
    (by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact ⟨a ⊓ b, hinf a b⟩)
    (by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact ⟨a ⊔ b, hsup a b⟩)
    (evaluationSeparates (e := e))
  have hsurj : Function.Surjective S := fun y ↦ by
    rw [hclosed.closure_eq] at hdense
    change y ∈ range S
    rw [hdense]
    trivial
  let T : E →ₗᵢ[ℝ] C(K, ℝ) := ⟨S, hnorm⟩
  refine ⟨↑K, inferInstance, inferInstance, inferInstance, LinearIsometryEquiv.ofSurjective T hsurj,
    hsup, ContinuousMap.ext fun φ ↦ OrderUnit.apply_eq_one_of_mem_stateSpace φ.property.1⟩

end TauCeti.IsOrderUnitNorm

namespace TauCeti

open Metric

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [IsOrderedAddMonoid E] [HasSolidNorm E] [PosSMulMono ℝ E] {e : E}

omit [IsOrderedAddMonoid E] [HasSolidNorm E] in
private theorem norm_le_iff_mem_orderInterval_of_closedBall
    (he : closedBall (0 : E) 1 = Icc (-e) e) {x : E} {r : ℝ} (hr : 0 ≤ r) :
    ‖x‖ ≤ r ↔ -(r • e) ≤ x ∧ x ≤ r • e := by
  rcases hr.eq_or_lt with rfl | hr
  · simp [norm_le_zero_iff, le_antisymm_iff, and_comm]
  have h : ‖r⁻¹ • x‖ ≤ 1 ↔ -e ≤ r⁻¹ • x ∧ r⁻¹ • x ≤ e := by
    rw [← mem_closedBall_zero_iff, he, mem_Icc]
  have hrinv := inv_nonneg.2 hr.le
  rw [norm_smul, Real.norm_of_nonneg hrinv, inv_mul_le_iff₀ hr, mul_one] at h
  refine h.trans ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h₁ := smul_le_smul_of_nonneg_left h.1 hr.le
    have h₂ := smul_le_smul_of_nonneg_left h.2 hr.le
    rw [smul_neg, smul_inv_smul₀ hr.ne'] at h₁
    rw [smul_inv_smul₀ hr.ne'] at h₂
    exact ⟨h₁, h₂⟩
  · have h₁ := smul_le_smul_of_nonneg_left h.1 hrinv
    have h₂ := smul_le_smul_of_nonneg_left h.2 hrinv
    rw [smul_neg, inv_smul_smul₀ hr.ne'] at h₁
    rw [inv_smul_smul₀ hr.ne'] at h₂
    exact ⟨h₁, h₂⟩

/-- A real Banach lattice whose closed unit ball is the symmetric interval generated by
`e` is isometrically lattice-isomorphic to continuous functions on a compact Hausdorff space.
The zero lattice is represented by the empty space. -/
theorem exists_linearIsometryEquiv_continuousMap [CompleteSpace E]
    (he : closedBall (0 : E) 1 = Icc (-e) e) :
    ∃ (K : Type u) (_ : TopologicalSpace K) (_ : CompactSpace K) (_ : T2Space K)
      (S : E ≃ₗᵢ[ℝ] C(K, ℝ)), (∀ a b, S (a ⊔ b) = S a ⊔ S b) ∧ S e = 1 := by
  have hnorm {x : E} {r : ℝ} (hr : 0 ≤ r) :
      ‖x‖ ≤ r ↔ -(r • e) ≤ x ∧ x ≤ r • e :=
    norm_le_iff_mem_orderInterval_of_closedBall he hr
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
  have hnegnonpos : 0 ≤ e := ((hnorm (x := 0) zero_le_one).1 (by simp)).2.trans_eq (one_smul ℝ e)
  have heLe : ‖e‖ ≤ 1 := (hnorm zero_le_one).2 (by
    rw [one_smul]
    exact ⟨(neg_nonpos.2 hnegnonpos).trans hnegnonpos, le_rfl⟩)
  have hscaled : e ≤ ‖e‖ • e := ((hnorm (norm_nonneg e)).1 le_rfl).2
  have hm : ‖e‖ ≤ ‖‖e‖ • e‖ := norm_le_norm_of_abs_le_abs (by
    rwa [abs_of_nonneg hnegnonpos, abs_of_nonneg (smul_nonneg (norm_nonneg e) hnegnonpos)])
  rw [norm_smul, Real.norm_of_nonneg (norm_nonneg e)] at hm
  have heOne : ‖e‖ = 1 := le_antisymm heLe (by
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h) (norm_pos_iff.mpr he0)])
  exact IsOrderUnitNorm.exists_linearIsometryEquiv_continuousMap_of_isOrderUnitNorm ⟨heOne, hnorm⟩

end TauCeti
