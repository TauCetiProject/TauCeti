/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Dominance
public import TauCeti.LinearAlgebra.RootSystem.Component.Basic
public import TauCeti.LinearAlgebra.RootSystem.Weyl.BasedAut
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Vector
import TauCeti.LinearAlgebra.RootSystem.Base.SimplePairing
import TauCeti.LinearAlgebra.RootSystem.Base.SpanInt
import TauCeti.LinearAlgebra.RootSystem.Component.Base
import TauCeti.LinearAlgebra.RootSystem.Dominance.Majorant
import TauCeti.LinearAlgebra.RootSystem.Indivisible

/-!
# Strong cone dominance

Let `b` be a base of a root pairing over an ordered ring. Cone dominance `x ≤ y`
(`RootPairing.rootConeLE`) says that `y - x` is a combination of the simple roots with nonnegative
coefficients. This file studies the relation `x ≪ y` that all these coefficients are positive
(`RootPairing.rootConeStrongLT`). Like Mathlib's `StrongLT` on functions, it is a strict inequality
in every coordinate. So it implies `x ≤ y`, and also `x ≠ y` if there is at least one simple root;
without roots, `x ≪ y` means `x = y`.

If `x ≪ y`, then `y - x` does not lie in the span of a proper subset of the simple roots
(`RootPairing.sub_notMem_span_of_rootConeStrongLT`). So `x` and `y` are told apart by a character of
the centre of every proper standard Levi subgroup.

## Main definitions

* `RootPairing.rootConeStrongLT`: `y - x` is a combination of the simple roots with positive
  coefficients.

## Main results

* `RootPairing.convex_setOf_rootConeStrongLT_right`: the weights `y` with `x ≪ y` form a convex set.
* `RootPairing.rootConeStrongLT_of_rootConeLE_of_rootConeStrongLT` and
  `RootPairing.rootConeStrongLT_of_rootConeStrongLT_of_rootConeLE`: transitivity with cone
  dominance.
* `RootPairing.Base.rootConeStrongLT_smul_smul_iff_of_mem_basedAut`: a based automorphism preserves
  strong cone dominance.
* `RootPairing.rootConeStrongLT_zero_of_mem_openDominantChamber`: a strictly dominant weight in the
  span of the roots is `≫ 0`.
* `RootPairing.rootConeStrongLT_of_add_twoWeylVector_rootConeLE`: if `x + 2ρ ≤ y`, then `x ≪ y`.
* `RootPairing.Base.pos_of_sum_smul_root_mem_dominantChamber`: if a simple root occurs with positive
  coefficient in a dominant combination of simple roots, so does every simple root of the same
  irreducible component.
* `RootPairing.rootConeStrongLT_zero_of_mem_dominantChamber`: in an irreducible root system a
  nonzero dominant weight is `≫ 0`.

## References

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, §13, Exercise 8.
-/

public section

open Finset TauCeti

namespace RootPairing

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-! ### The relation -/

section PartialOrder

variable [PartialOrder R] (P : RootPairing ι R M N) (b : P.Base)

/-- **Strong cone dominance** `x ≪ y`: the difference `y - x` is a linear combination of the simple
roots of `b` in which every coefficient is positive. -/
def rootConeStrongLT (x y : M) : Prop :=
  ∃ c : ι → R, (∀ i ∈ b.support, 0 < c i) ∧ y - x = ∑ i ∈ b.support, c i • P.root i

/-- Strong cone dominance is a positive simple-root expansion of the difference, by definition. -/
theorem rootConeStrongLT_iff_exists_pos {x y : M} :
    P.rootConeStrongLT b x y ↔
      ∃ c : ι → R, (∀ i ∈ b.support, 0 < c i) ∧ y - x = ∑ i ∈ b.support, c i • P.root i :=
  Iff.rfl

/-- Translating both endpoints leaves strong cone dominance unchanged. -/
@[simp]
theorem rootConeStrongLT_add_right_iff (x y z : M) :
    P.rootConeStrongLT b (x + z) (y + z) ↔ P.rootConeStrongLT b x y := by
  simp [rootConeStrongLT]

/-- Translating both endpoints on the left leaves strong cone dominance unchanged. -/
@[simp]
theorem rootConeStrongLT_add_left_iff (x y z : M) :
    P.rootConeStrongLT b (z + x) (z + y) ↔ P.rootConeStrongLT b x y := by
  simp [rootConeStrongLT]

/-- Negation reverses strong cone dominance. -/
@[simp]
theorem rootConeStrongLT_neg_iff (x y : M) :
    P.rootConeStrongLT b (-x) (-y) ↔ P.rootConeStrongLT b y x := by
  simp [rootConeStrongLT, sub_eq_add_neg, add_comm]

/-- `x ≪ y` exactly when `0 ≪ y - x`. -/
@[simp]
theorem rootConeStrongLT_zero_sub_iff {x y : M} :
    P.rootConeStrongLT b 0 (y - x) ↔ P.rootConeStrongLT b x y := by
  simp [rootConeStrongLT]

variable {P b} in
/-- A based automorphism preserves strong cone dominance. -/
theorem Base.rootConeStrongLT_smul_smul_iff_of_mem_basedAut {g : P.Aut} (hg : g ∈ b.basedAut)
    {x y : M} : P.rootConeStrongLT b (g • x) (g • y) ↔ P.rootConeStrongLT b x y := by
  have key {g : P.Aut} (hg : g ∈ b.basedAut) {x y : M} (h : P.rootConeStrongLT b x y) :
      P.rootConeStrongLT b (g • x) (g • y) := by
    obtain ⟨c, hc, hxy⟩ := h
    have hsupp := b.mem_support_indexEquiv_iff (Base.mem_basedAut_iff_forall_mem_support.mp hg)
    refine ⟨fun i ↦ c (g.indexEquiv.symm i), fun i hi ↦ hc _ ((hsupp _).mp (by simpa using hi)), ?_⟩
    rw [← smul_sub, hxy, smul_sum]
    refine sum_equiv g.indexEquiv (fun i ↦ (hsupp i).symm) fun i _ ↦ ?_
    simp only [_root_.Equiv.symm_apply_apply, Equiv.root_indexEquiv_eq_smul, smul_comm g]
  refine ⟨fun h ↦ ?_, key hg⟩
  simpa using key (inv_mem hg) h

/-- **Strong cone dominance in simple-root coordinates**: `∑ᵢ dᵢ αᵢ ≫ 0` exactly when every
coefficient `dᵢ` is positive, as the simple roots are linearly independent. -/
@[simp]
theorem rootConeStrongLT_zero_sum_smul_root_iff (d : ι → R) :
    P.rootConeStrongLT b 0 (∑ i ∈ b.support, d i • P.root i) ↔ ∀ i ∈ b.support, 0 < d i := by
  refine ⟨fun ⟨c, hc, hdc⟩ i hi ↦ ?_, fun hd ↦ ⟨d, hd, sub_zero _⟩⟩
  rw [sub_zero] at hdc
  exact (hc i hi).trans_eq (linearIndepOn_finset_iffₛ.mp b.linearIndepOn_root d c hdc i hi).symm

variable {P b} in
/-- **Strong cone dominance is seen by every proper Levi subgroup**: if `x ≪ y`, then `y - x` does
not lie in the span of a proper subset `J` of the simple roots. -/
theorem sub_notMem_span_of_rootConeStrongLT {x y : M} (h : P.rootConeStrongLT b x y)
    {J : Set b.support} (hJ : J ≠ Set.univ) :
    y - x ∉ Submodule.span R (P.root '' (Subtype.val '' J)) := by
  obtain ⟨c, hc, hxy⟩ := h
  obtain ⟨j, hj⟩ := (Set.ne_univ_iff_exists_notMem J).mp hJ
  rw [← Set.image_comp, Finsupp.mem_span_image_iff_linearCombination, hxy]
  rintro ⟨d, hd, hdc⟩
  -- Both sides are expansions in the simple roots, and `αⱼ` occurs only in one of them.
  have hc' : ∑ i ∈ b.support, c i • P.root i = Finsupp.linearCombination R
      (P.root ∘ Subtype.val) (Finsupp.equivFunOnFinite.symm fun i : b.support ↦ c i) := by
    rw [← sum_coe_sort, Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp
  have h := DFunLike.congr_fun
    (b.linearIndepOn_root.finsuppLinearCombination_injective (hdc.trans hc')) j
  rw [Finsupp.notMem_support_iff.mp fun hj' ↦ hj (hd hj')] at h
  exact (hc j j.property).ne h

variable {P b} in
/-- If there is at least one simple root, then `x ≪ y` implies `x ≠ y`. -/
theorem ne_of_rootConeStrongLT (hb : b.support.Nonempty) {x y : M}
    (h : P.rootConeStrongLT b x y) : x ≠ y := by
  have := hb.to_subtype
  rintro rfl
  exact sub_notMem_span_of_rootConeStrongLT h Set.empty_ne_univ (by simp)

section IsOrderedRing

variable [IsOrderedRing R]

/-- Strong cone dominance is compatible with adding comparisons. -/
theorem rootConeStrongLT_add {x₁ y₁ x₂ y₂ : M} (h₁ : P.rootConeStrongLT b x₁ y₁)
    (h₂ : P.rootConeStrongLT b x₂ y₂) : P.rootConeStrongLT b (x₁ + x₂) (y₁ + y₂) := by
  obtain ⟨c, hc, h₁⟩ := h₁
  obtain ⟨d, hd, h₂⟩ := h₂
  refine ⟨c + d, fun i hi ↦ add_pos_of_pos_of_nonneg (hc i hi) (hd i hi).le, ?_⟩
  simp only [Pi.add_apply, add_smul, sum_add_distrib, ← h₁, ← h₂, add_sub_add_comm]

/-- Strong cone dominance implies cone dominance. -/
theorem rootConeLE_of_rootConeStrongLT {x y : M} (h : P.rootConeStrongLT b x y) :
    P.rootConeLE b x y := by
  obtain ⟨c, hc, hxy⟩ := h
  exact (P.rootConeLE_iff_exists_nonneg b).2 ⟨c, fun i hi ↦ (hc i hi).le, hxy⟩

/-- If `x ≤ y` and `y ≪ z`, then `x ≪ z`. -/
theorem rootConeStrongLT_of_rootConeLE_of_rootConeStrongLT {x y z : M} (hxy : P.rootConeLE b x y)
    (hyz : P.rootConeStrongLT b y z) : P.rootConeStrongLT b x z := by
  obtain ⟨c, hc, hxy⟩ := (P.rootConeLE_iff_exists_nonneg b).1 hxy
  obtain ⟨d, hd, hyz⟩ := hyz
  refine ⟨d + c, fun i hi ↦ add_pos_of_pos_of_nonneg (hd i hi) (hc i hi), ?_⟩
  simp only [Pi.add_apply, add_smul, sum_add_distrib, ← hxy, ← hyz, sub_add_sub_cancel]

/-- If `x ≪ y` and `y ≤ z`, then `x ≪ z`. -/
theorem rootConeStrongLT_of_rootConeStrongLT_of_rootConeLE {x y z : M}
    (hxy : P.rootConeStrongLT b x y) (hyz : P.rootConeLE b y z) : P.rootConeStrongLT b x z := by
  rw [← rootConeStrongLT_neg_iff] at hxy ⊢
  exact P.rootConeStrongLT_of_rootConeLE_of_rootConeStrongLT b
    ((P.rootConeLE_neg_iff b _ _).2 hyz) hxy

/-- Strong cone dominance is transitive. -/
theorem rootConeStrongLT_trans {x y z : M} (hxy : P.rootConeStrongLT b x y)
    (hyz : P.rootConeStrongLT b y z) : P.rootConeStrongLT b x z :=
  P.rootConeStrongLT_of_rootConeStrongLT_of_rootConeLE b hxy
    (P.rootConeLE_of_rootConeStrongLT b hyz)

end IsOrderedRing

variable [IsStrictOrderedRing R]

/-- Scaling both endpoints by a positive scalar preserves strong cone dominance. -/
theorem rootConeStrongLT_smul {c : R} (hc : 0 < c) {x y : M} (h : P.rootConeStrongLT b x y) :
    P.rootConeStrongLT b (c • x) (c • y) := by
  obtain ⟨d, hd, h⟩ := h
  exact ⟨c • d, fun i hi ↦ mul_pos hc (hd i hi), by
    simp only [← smul_sub, h, smul_sum, Pi.smul_apply, smul_assoc]⟩

/-- **If `x + 2ρ ≤ y`, then `x ≪ y`**, since every simple root occurs in `2ρ`, the sum of the
positive roots, with a positive coefficient. -/
theorem rootConeStrongLT_of_add_twoWeylVector_rootConeLE [Finite ι] {x y : M}
    (h : P.rootConeLE b (x + twoWeylVector P b) y) : P.rootConeStrongLT b x y := by
  classical
  refine P.rootConeStrongLT_of_rootConeStrongLT_of_rootConeLE b ?_ h
  rw [← rootConeStrongLT_zero_sub_iff, add_sub_cancel_left]
  -- The sum of the simple roots is `≫ 0`, and the other positive roots are `≥ 0`.
  have hsimple : P.rootConeStrongLT b 0 (∑ i ∈ b.support, P.root i) := by
    simpa using P.rootConeStrongLT_zero_sum_smul_root_iff b 1
  refine P.rootConeStrongLT_of_rootConeStrongLT_of_rootConeLE b hsimple
    (P.rootConeLE_of_rootLE b ?_)
  have hsub : b.support ⊆ posRootsFinset P b := fun i hi ↦
    (mem_posRootsFinset P b i).mpr (support_subset_posRoots P b hi)
  rw [rootLE_iff_sub_mem_posRootCone, twoWeylVector_def, ← sum_sdiff_eq_sub hsub]
  exact sum_root_mem_posRootCone_of_subset P b sdiff_subset

/-- The weights strongly above a given weight form a convex set. -/
theorem convex_setOf_rootConeStrongLT_right (x : M) : Convex R {y | P.rootConeStrongLT b x y} := by
  rintro y ⟨c, hc, hy⟩ z ⟨d, hd, hz⟩ s t hs ht hst
  refine ⟨s • c + t • d, fun i hi ↦ ?_, ?_⟩
  · exact convex_Ioi (0 : R) (hc i hi) (hd i hi) hs ht hst
  · simp only [Pi.add_apply, Pi.smul_apply, add_smul, smul_assoc, Finset.sum_add_distrib,
      ← Finset.smul_sum, ← hy, ← hz, smul_sub]
    rw [sub_add_sub_comm, ← add_smul, hst, one_smul]

end PartialOrder

/-- Over an ordered field, a positive scalar can be cancelled from both endpoints of a strong cone
dominance comparison. -/
@[simp]
theorem rootConeStrongLT_smul_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Module K M] [Module K N] (P : RootPairing ι K M N) (b : P.Base) {c : K} (hc : 0 < c)
    (x y : M) : P.rootConeStrongLT b (c • x) (c • y) ↔ P.rootConeStrongLT b x y :=
  ⟨fun h ↦ by simpa [smul_smul, hc.ne'] using P.rootConeStrongLT_smul b (inv_pos.mpr hc) h,
    P.rootConeStrongLT_smul b hc⟩

/-! ### Dominant weights -/

section LinearOrder

variable [LinearOrder R] [IsStrictOrderedRing R] [Finite ι] {P : RootPairing ι R M N} {b : P.Base}

namespace Base

omit [Finite ι] in
/-- If `αⱼ` does not occur in a nonnegative combination `x` of simple roots, then
`⟨x, αⱼ^∨⟩ ≤ cᵢ ⟨αᵢ, αⱼ^∨⟩` for the coefficient `cᵢ` of every simple root `αᵢ`. -/
private theorem coroot'_sum_smul_root_le_mul_pairing {c : ι → R} (hc : ∀ i ∈ b.support, 0 ≤ c i)
    {i j : ι} (hi : i ∈ b.support) (hj : j ∈ b.support) (hcj : c j = 0) :
    P.coroot' j (∑ k ∈ b.support, c k • P.root k) ≤ c i * P.pairing i j := by
  classical
  simp only [map_sum, map_smul, smul_eq_mul, root_coroot'_eq_pairing]
  rw [← add_sum_erase _ _ hi]
  refine add_le_of_nonpos_right (sum_nonpos fun k hk ↦ ?_)
  obtain ⟨-, hk⟩ := mem_erase.mp hk
  obtain rfl | hkj := eq_or_ne k j
  · simp [hcj]
  · exact mul_nonpos_of_nonneg_of_nonpos (hc k hk) (b.pairing_le_zero_of_ne hkj hk hj)

/-- **Positivity spreads over an irreducible component**: if a simple root `αᵢ` occurs with positive
coefficient in a dominant combination of simple roots, then so does every simple root of the
irreducible component of `αᵢ`. -/
theorem pos_of_sum_smul_root_mem_dominantChamber [P.IsCrystallographic] {c : ι → R}
    (hc : ∑ i ∈ b.support, c i • P.root i ∈ dominantChamber P b) {i j : ι} (hi : i ∈ b.support)
    (hj : j ∈ b.support) (hij : P.componentOf i = P.componentOf j) (hci : 0 < c i) : 0 < c j := by
  have := b.isReduced
  have h : (diagramGraph b.cartanMatrix).Reachable ⟨i, hi⟩ ⟨j, hj⟩ :=
    b.reachable_nonorthogonalGraph_iff.mp (SimpleGraph.ConnectedComponent.exact hij)
  rw [b.diagramGraph_cartanMatrix_eq_comap, SimpleGraph.reachable_iff_reflTransGen] at h
  -- It suffices to pass from a simple root `αₖ` to a neighbour `αₗ` in the Dynkin diagram.
  refine h.head_induction_on (motive := fun (k : b.support) _ ↦ 0 < c k → 0 < c j) id
    (fun {k l} hkl _ ih hk ↦ ih ?_) hci
  refine (nonneg_of_sum_smul_root_mem_dominantChamber hc l.property).lt_of_ne' fun hl ↦ ?_
  obtain ⟨hne, horth⟩ := P.nonorthogonalGraph_adj.mp hkl
  have hpair : P.pairing k l < 0 := (b.pairing_le_zero_of_ne hne k.property l.property).lt_of_ne
    fun h0 ↦ horth ⟨h0, P.pairing_eq_zero_iff'.mp h0⟩
  exact (((mem_dominantChamber P b _).mp hc l l.property).trans
    (coroot'_sum_smul_root_le_mul_pairing (fun _ ↦ nonneg_of_sum_smul_root_mem_dominantChamber hc)
      k.property l.property hl)).not_gt (mul_neg_of_pos_of_neg hk hpair)

end Base

/-- **A strictly dominant weight in the span of the roots is `≫ 0`**. -/
theorem rootConeStrongLT_zero_of_mem_openDominantChamber {x : M}
    (hx : x ∈ openDominantChamber P b) (hspan : x ∈ P.rootSpan R) : P.rootConeStrongLT b 0 x := by
  obtain ⟨c, rfl⟩ := b.mem_rootSpan_iff_exists_sum_smul_root.mp hspan
  have hc {i : ι} (hi : i ∈ b.support) : 0 ≤ c i :=
    Base.nonneg_of_sum_smul_root_mem_dominantChamber
      (openDominantChamber_subset_dominantChamber P b hx) hi
  refine (P.rootConeStrongLT_zero_sum_smul_root_iff b c).2 fun i hi ↦ (hc hi).lt_of_ne' fun h ↦ ?_
  have := Base.coroot'_sum_smul_root_le_mul_pairing (fun _ ↦ hc) hi hi h
  rw [h, zero_mul] at this
  exact ((mem_openDominantChamber P b _).mp hx i hi).not_ge this

/-- A dominant weight in the span of the roots is `≫ 0` as soon as every irreducible component
contains a coroot on which it is not zero. -/
theorem rootConeStrongLT_zero_of_forall_component [P.IsCrystallographic] {x : M}
    (hx : x ∈ dominantChamber P b) (hspan : x ∈ P.rootSpan R)
    (hC : ∀ C : P.Component, ∃ i ∈ C.supp, P.coroot' i x ≠ 0) : P.rootConeStrongLT b 0 x := by
  obtain ⟨c, rfl⟩ := b.mem_rootSpan_iff_exists_sum_smul_root.mp hspan
  refine (P.rootConeStrongLT_zero_sum_smul_root_iff b c).2 fun j hj ↦ ?_
  obtain ⟨i, hi, hne⟩ := hC (P.componentOf j)
  -- Some simple root of the component of `αⱼ` occurs, for otherwise `αᵢ^∨` kills the combination.
  obtain ⟨k, hk, hck⟩ := exists_ne_zero_of_sum_ne_zero (by simpa only [map_sum] using hne)
  refine Base.pos_of_sum_smul_root_mem_dominantChamber hx hk hj ?_
    ((Base.nonneg_of_sum_smul_root_mem_dominantChamber hx hk).lt_of_ne' fun h ↦ hck (by simp [h]))
  rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hi
  refine (P.componentOf_eq_of_pairing_ne_zero fun h ↦ hck ?_).trans hi
  rw [map_smul, root_coroot'_eq_pairing, h, smul_zero]

end LinearOrder

/-- **In an irreducible root system a nonzero dominant weight is `≫ 0`**: every simple root occurs
in it with a positive coefficient. -/
theorem rootConeStrongLT_zero_of_mem_dominantChamber {K V W : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [Finite ι]
    {P : RootPairing ι K V W} {b : P.Base} [P.IsCrystallographic] [P.IsRootSystem]
    [P.IsIrreducible] {x : V} (hx : x ∈ dominantChamber P b) (h0 : x ≠ 0) :
    P.rootConeStrongLT b 0 x := by
  obtain ⟨i, hi⟩ := not_forall.mp (P.eq_zero_iff_forall_coroot'_eq_zero.not.mp h0)
  refine rootConeStrongLT_zero_of_forall_component hx (by simp) fun C ↦ ⟨i, ?_, hi⟩
  have := (P.isIrreducible_iff_connected_nonorthogonalGraph.mp ‹_›).preconnected
  exact (C.mem_supp_iff i).mpr (this.subsingleton_connectedComponent.elim _ _)

end RootPairing
