/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Coxeter.Length
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Vector
import TauCeti.GroupTheory.Coxeter.LongestElement
import TauCeti.LinearAlgebra.RootSystem.Weyl.Group

/-!
# The Weyl vector of a standard parabolic subgroup

Let `b` be a base of a finite reduced crystallographic root system and let `J` be a set of simple
roots. It determines a standard parabolic subgroup `P_J ⊇ B` with Levi subgroup `M_J`, whose roots
are the roots in the span of the simple roots of `J` (`TauCeti.leviRoots`); the positive roots
outside it are the roots of the unipotent radical of `P_J` (`TauCeti.unipotentRoots`), and their
number is `dim G / P_J`. The Weyl group of `M_J` is the standard parabolic subgroup
`W_J = (weylCoxeterSystem P b).parabolic J`.

This file develops the root combinatorics of this decomposition `Φ⁺ = Φ_J⁺ ⊔ Φ_u` and of the
**parabolic Weyl vector** `2ρ_J^u = ∑_{α ∈ Φ_u} α` (`TauCeti.twoParabolicWeylVector`), the sum of
the roots of the unipotent radical.
The main points are:

* `W_J` permutes the roots of the unipotent radical
  (`TauCeti.weylGroupToPerm_mem_unipotentRoots_iff`): a simple reflection `s_j` with `j ∈ J` sends
  a positive root `α ≠ α_j` to a positive root, and changes it by a multiple of `α_j`, so it does
  not move it into or out of the span of `J`. Hence `W_J` fixes `2ρ_J^u`
  (`TauCeti.smul_twoParabolicWeylVector`).
* A positive root in the span of `J` is a nonnegative integer combination of the simple roots of
  `J` (`TauCeti.root_mem_closure_of_isPos_of_mem_leviRoots`), by linear independence of the simple
  roots. So an element of `W` keeping the simple roots of `J` positive keeps every positive root
  of `M_J` positive, and one making them negative makes every positive root of `M_J` negative.
* Consequently `u` is the minimal representative of its coset `u W_J` exactly when it keeps every
  positive root of `M_J` positive (`TauCeti.isMinimalCosetRep_iff_forall_isPos`); its inversions
  are then roots of the unipotent radical, so `ℓ(u) ≤ dim G / P_J`.
* The longest element `w₀,J` of `W_J` inverts exactly the positive roots of `M_J`
  (`TauCeti.inversions_eq_posRoots_inter_leviRoots`), so `ℓ(w₀,J) + dim G / P_J = |Φ⁺|`, and it
  moves the Weyl vector to `w₀,J ρ = 2ρ_J^u - ρ`
  (`TauCeti.smul_weylVector_eq_twoParabolicWeylVector_sub`).

The last identity is what makes the weight shift `κ ↦ -w₀,J κ - 2ρ_J^u` of coherent Serre duality
on a flag variety, or on a Shimura variety with Hodge parabolic `P_J`, an involution compatible
with the `ρ`-shifted Weyl action: `(-w₀,J κ - 2ρ_J^u) + ρ = -w₀,J (κ + ρ)`.

## Main definitions

* `TauCeti.leviRoots`: the roots in the span of the simple roots of `J`.
* `TauCeti.unipotentRoots`: the positive roots outside the span of the simple roots of `J`.
* `TauCeti.twoParabolicWeylVector`: the sum `2ρ_J^u` of the roots of the unipotent radical.

## References

* J. E. Humphreys, *Reflection Groups and Coxeter Groups*, CUP (1990), Section 1.10.
* G. Boxer and V. Pilloni, *Higher Coleman theory*, §1.1 and §5.11.
-/

public section

namespace TauCeti

open RootPairing Set

universe u v w x

variable {ι : Type u} {R : Type v} {M : Type w} {N : Type x}
  [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N)

/-! ### Levi roots and unipotent roots -/

section Roots

variable (b : P.Base) (J : Set b.support)

/-- The **roots of the Levi subgroup** of the standard parabolic subgroup of a set `J` of simple
roots: the roots in the span of the simple roots of `J`. -/
def leviRoots : Set ι := {i | P.root i ∈ Submodule.span R (P.root '' (Subtype.val '' J))}

variable {P b J} in
@[simp]
lemma mem_leviRoots {i : ι} :
    i ∈ leviRoots P b J ↔ P.root i ∈ Submodule.span R (P.root '' (Subtype.val '' J)) :=
  Iff.rfl

variable {P b J} in
/-- A simple root of `J` is a root of the Levi subgroup. -/
lemma coe_mem_leviRoots {j : b.support} (hj : j ∈ J) : (j : ι) ∈ leviRoots P b J :=
  Submodule.subset_span ⟨j, ⟨j, hj, rfl⟩, rfl⟩

variable [CharZero R]

/-- The **roots of the unipotent radical** of the standard parabolic subgroup of a set `J` of
simple roots: the positive roots outside the span of the simple roots of `J`. Their number is the
dimension of the partial flag variety `G / P_J`. -/
def unipotentRoots : Set ι := posRoots P b \ leviRoots P b J

variable {P b J} in
@[simp]
lemma mem_unipotentRoots {i : ι} :
    i ∈ unipotentRoots P b J ↔ b.IsPos i ∧ i ∉ leviRoots P b J := by
  rw [unipotentRoots, Set.mem_sdiff, mem_posRoots]

variable {P b J} in
/-- **A positive root in the span of a set of simple roots is a nonnegative integer combination of
them.** Its expansion in all the simple roots has nonnegative coefficients, and by linear
independence the part outside `J`, which lies in the span of `J`, vanishes. -/
theorem root_mem_closure_of_isPos_of_mem_leviRoots {i : ι} (hi : b.IsPos i)
    (hJ : i ∈ leviRoots P b J) :
    P.root i ∈ AddSubmonoid.closure (P.root '' (Subtype.val '' J)) := by
  classical
  obtain ⟨f, -, hf⟩ := exists_root_eq_sum_nat_of_mem_posRoots P b ((mem_posRoots P b i).mpr hi)
  set v : b.support → M := fun j ↦ P.root j
  set A := ∑ j ∈ Finset.univ.filter (· ∈ J), f j • v j
  set B := ∑ j ∈ Finset.univ.filter (· ∉ J), f j • v j
  have himage : ∀ s : Set b.support, v '' s = P.root '' (Subtype.val '' s) := fun s ↦ by
    rw [Set.image_image]
  have hAB : P.root i = A + B := by
    rw [hf, ← Finset.sum_coe_sort b.support, Finset.sum_filter_add_sum_filter_not]
  have hA : A ∈ AddSubmonoid.closure (P.root '' (Subtype.val '' J)) :=
    AddSubmonoid.sum_mem _ fun j hj ↦ AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure
      (mem_image_of_mem P.root (mem_image_of_mem Subtype.val (Finset.mem_filter.mp hj).2))) _
  -- The part `B` outside `J` lies both in the span of `J` and in the span of its complement.
  have hBJ : B ∈ Submodule.span R (v '' J) := by
    rw [himage, show B = P.root i - A by rw [hAB, add_sub_cancel_left]]
    exact sub_mem hJ ((AddSubmonoid.closure_le
      (S := (Submodule.span R (P.root '' (Subtype.val '' J))).toAddSubmonoid)).mpr
        Submodule.subset_span hA)
  have hBJc : B ∈ Submodule.span R (v '' Jᶜ) :=
    Submodule.sum_mem _ fun j hj ↦ Submodule.smul_of_tower_mem _ _
      (Submodule.subset_span ⟨j, (Finset.mem_filter.mp hj).2, rfl⟩)
  have hB : B = 0 := (Submodule.disjoint_def.mp
    (b.linearIndepOn_root.linearIndependent.disjoint_span_image disjoint_compl_right)) B hBJ hBJc
  rwa [hAB, hB, add_zero]

variable {P b J} in
/-- **An element keeping the simple roots of `J` positive keeps every positive root of the Levi
subgroup positive.** -/
theorem isPos_weylGroupToPerm_of_mem_leviRoots {u : P.weylGroup}
    (hu : ∀ j ∈ J, b.IsPos (P.weylGroupToPerm u j)) {i : ι} (hi : b.IsPos i)
    (hJ : i ∈ leviRoots P b J) : b.IsPos (P.weylGroupToPerm u i) := by
  rw [← mem_posRoots, mem_posRoots_iff_root_mem_posRootCone, ← weylGroup_apply_root]
  have hcone : ∀ v ∈ AddSubmonoid.closure (P.root '' (Subtype.val '' J)),
      u • v ∈ posRootCone P b := fun v hv ↦ by
    induction hv using AddSubmonoid.closure_induction with
    | mem _ h =>
      obtain ⟨_, ⟨j, hj, rfl⟩, rfl⟩ := h
      rw [weylGroup_apply_root]
      exact root_mem_posRootCone_of_mem_posRoots P b ((mem_posRoots P b _).mpr (hu j hj))
    | zero => rw [smul_zero]; exact zero_mem _
    | add _ _ _ _ hx hy => rw [smul_add]; exact add_mem hx hy
  exact hcone _ (root_mem_closure_of_isPos_of_mem_leviRoots hi hJ)

variable {P b J} in
/-- **An element making the simple roots of `J` negative makes every positive root of the Levi
subgroup negative.** -/
theorem not_isPos_weylGroupToPerm_of_mem_leviRoots {u : P.weylGroup}
    (hu : ∀ j ∈ J, ¬ b.IsPos (P.weylGroupToPerm u j)) {i : ι} (hi : b.IsPos i)
    (hJ : i ∈ leviRoots P b J) : ¬ b.IsPos (P.weylGroupToPerm u i) := by
  -- The negative `-(u α)` lies in the positive root cone, and is the root of `-(u α)`.
  have hcone : ∀ v ∈ AddSubmonoid.closure (P.root '' (Subtype.val '' J)),
      -(u • v) ∈ posRootCone P b := fun v hv ↦ by
    induction hv using AddSubmonoid.closure_induction with
    | mem _ h =>
      obtain ⟨_, ⟨j, hj, rfl⟩, rfl⟩ := h
      rw [weylGroup_apply_root, ← root_reflectionPerm_self]
      exact root_mem_posRootCone_of_mem_posRoots P b
        ((reflectionPerm_self_mem_posRoots_iff_mem_negRoots P b _).mpr
          ((mem_negRoots P b _).mpr (hu j hj)))
    | zero => rw [smul_zero, neg_zero]; exact zero_mem _
    | add _ _ _ _ hx hy => rw [smul_add, neg_add]; exact add_mem hx hy
  have h := hcone _ (root_mem_closure_of_isPos_of_mem_leviRoots hi hJ)
  rw [weylGroup_apply_root, ← root_reflectionPerm_self,
    ← mem_posRoots_iff_root_mem_posRootCone, reflectionPerm_self_mem_posRoots_iff_mem_negRoots,
    mem_negRoots] at h
  exact h

end Roots

/-! ### The action of the Levi Weyl group -/

section Weyl

variable [Finite ι] [CharZero R] (b : P.Base) (J : Set b.support)

/-- The roots of the unipotent radical, as a finset. -/
noncomputable def unipotentRootsFinset : Finset ι := (Set.toFinite (unipotentRoots P b J)).toFinset

variable {P b J} in
@[simp]
lemma mem_unipotentRootsFinset {i : ι} :
    i ∈ unipotentRootsFinset P b J ↔ i ∈ unipotentRoots P b J :=
  Set.Finite.mem_toFinset _

/-- **Twice the parabolic Weyl vector**: the sum `2ρ_J^u` of the roots of the unipotent radical of
the standard parabolic subgroup of `J`. For `J = ∅` it is `2ρ`
(`TauCeti.twoParabolicWeylVector_empty`), and for `J` all the simple roots it is `0`
(`TauCeti.twoParabolicWeylVector_univ`). -/
noncomputable def twoParabolicWeylVector : M := ∑ i ∈ unipotentRootsFinset P b J, P.root i

lemma twoParabolicWeylVector_def :
    twoParabolicWeylVector P b J = ∑ i ∈ unipotentRootsFinset P b J, P.root i :=
  (rfl)

/-- For the Borel subgroup, `J = ∅`, the parabolic Weyl vector is the Weyl vector: every positive
root is a root of the unipotent radical. -/
@[simp]
theorem twoParabolicWeylVector_empty : twoParabolicWeylVector P b ∅ = twoWeylVector P b := by
  rw [twoParabolicWeylVector_def, twoWeylVector_def]
  refine Finset.sum_congr (Finset.ext fun i ↦ ?_) fun _ _ ↦ rfl
  rw [mem_unipotentRootsFinset, mem_unipotentRoots, mem_posRootsFinset, mem_posRoots,
    mem_leviRoots, Set.image_empty, Set.image_empty, Submodule.span_empty,
    Submodule.mem_bot]
  exact and_iff_left (P.ne_zero i)

/-- For the whole group, `J` all the simple roots, the parabolic Weyl vector vanishes: every root
lies in the span of the simple roots. -/
@[simp]
theorem twoParabolicWeylVector_univ : twoParabolicWeylVector P b Set.univ = 0 := by
  refine Finset.sum_eq_zero fun i hi ↦ absurd hi ?_
  rw [mem_unipotentRootsFinset, mem_unipotentRoots, not_and, not_not, mem_leviRoots,
    Set.image_univ, Subtype.range_coe]
  have hle := (AddSubmonoid.closure_le
    (S := (Submodule.span R (P.root '' (b.support : Set ι))).toAddSubmonoid)).mpr
      Submodule.subset_span
  rcases b.root_mem_or_neg_mem i with h | h
  · exact fun _ ↦ hle h
  · exact fun _ ↦ neg_neg (P.root i) ▸ neg_mem (hle h)

variable [IsDomain R] [P.IsCrystallographic] [P.IsReduced]

variable {P b J} in
/-- A simple reflection of `J` sends a root of the unipotent radical to a root of the unipotent
radical. -/
theorem reflectionPerm_mem_unipotentRoots {j : b.support} (hj : j ∈ J) {i : ι}
    (hi : i ∈ unipotentRoots P b J) : P.reflectionPerm j i ∈ unipotentRoots P b J := by
  obtain ⟨hpos, hnot⟩ := mem_unipotentRoots.mp hi
  have hij : i ≠ j := fun h ↦ hnot (h ▸ coe_mem_leviRoots hj)
  refine mem_unipotentRoots.mpr ⟨hpos.reflectionPerm j.property hij, fun hmem ↦ hnot ?_⟩
  -- `s_j α = α - ⟨α, α_j^∨⟩ α_j` differs from `α` by a multiple of `α_j`.
  have hroot : P.root i = P.root (P.reflectionPerm j i) + P.pairing i j • P.root j := by
    rw [root_reflectionPerm, reflection_apply_root, sub_add_cancel]
  rw [mem_leviRoots, hroot]
  exact add_mem hmem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, ⟨j, hj, rfl⟩, rfl⟩))

/-- **The Weyl group of the Levi subgroup permutes the roots of the unipotent radical.** -/
theorem weylGroupToPerm_mem_unipotentRoots_iff {w : P.weylGroup}
    (hw : w ∈ (weylCoxeterSystem P b).parabolic J) {i : ι} :
    P.weylGroupToPerm w i ∈ unipotentRoots P b J ↔ i ∈ unipotentRoots P b J := by
  let H : Subgroup P.weylGroup :=
    { carrier := {w | ∀ i, P.weylGroupToPerm w i ∈ unipotentRoots P b J ↔
        i ∈ unipotentRoots P b J}
      one_mem' := fun i ↦ by simp
      mul_mem' := fun {v w} hv hw i ↦ by
        rw [map_mul, Equiv.Perm.mul_apply, hv, hw]
      inv_mem' := fun {w} hw i ↦ by
        rw [← hw (P.weylGroupToPerm w⁻¹ i), ← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel,
          map_one, Equiv.Perm.one_apply] }
  refine ((weylCoxeterSystem P b).parabolic_le_iff.mpr fun j hj i ↦ ?_ : _ ≤ H) hw i
  rw [weylCoxeterSystem_simple, weylGroupToPerm_ofIdx_apply]
  refine ⟨fun h ↦ ?_, reflectionPerm_mem_unipotentRoots hj⟩
  simpa only [P.reflectionPerm_involutive j i] using reflectionPerm_mem_unipotentRoots hj h

/-- **The Weyl group of the Levi subgroup fixes the parabolic Weyl vector.** -/
theorem smul_twoParabolicWeylVector {w : P.weylGroup}
    (hw : w ∈ (weylCoxeterSystem P b).parabolic J) :
    w • twoParabolicWeylVector P b J = twoParabolicWeylVector P b J := by
  rw [twoParabolicWeylVector_def, Finset.smul_sum]
  simp_rw [weylGroup_apply_root]
  exact Finset.sum_equiv (P.weylGroupToPerm w) (fun i ↦ by
    rw [mem_unipotentRootsFinset, mem_unipotentRootsFinset,
      weylGroupToPerm_mem_unipotentRoots_iff P b J hw]) fun _ _ ↦ rfl

variable {P b J} in
/-- **Minimal coset representatives keep the Levi roots positive.** An element `u` is the minimal
representative of its coset `u W_J` exactly when it sends every positive root of the Levi subgroup
to a positive root. Read on inverses, the minimal representatives `w` of the cosets `W_J w` are
those with `w⁻¹ Φ_J⁺ ⊆ Φ⁺`, Kostant's representatives. -/
theorem isMinimalCosetRep_iff_forall_isPos {u : P.weylGroup} :
    (weylCoxeterSystem P b).IsMinimalCosetRep J u ↔
      ∀ i, b.IsPos i → i ∈ leviRoots P b J → b.IsPos (P.weylGroupToPerm u i) := by
  simp only [CoxeterSystem.isMinimalCosetRep_iff, isRightDescent_weylCoxeterSystem_iff, not_not]
  exact ⟨fun h _ hi hJ ↦ isPos_weylGroupToPerm_of_mem_leviRoots h hi hJ,
    fun h j hj ↦ h j (b.isPos_of_mem_support j.property) (coe_mem_leviRoots hj)⟩

variable {P b J} in
/-- The inversions of a minimal coset representative of `W / W_J` are roots of the unipotent
radical. -/
theorem inversions_subset_unipotentRoots {u : P.weylGroup}
    (hu : (weylCoxeterSystem P b).IsMinimalCosetRep J u) :
    inversions P b u ⊆ unipotentRoots P b J := fun i hi ↦ by
  obtain ⟨hpos, hneg⟩ := (mem_inversions P b u i).mp hi
  exact mem_unipotentRoots.mpr
    ⟨hpos, fun hJ ↦ hneg (isMinimalCosetRep_iff_forall_isPos.mp hu i hpos hJ)⟩

variable {P b J} in
/-- **A minimal coset representative is no longer than `dim G / P_J`.** -/
theorem length_le_ncard_unipotentRoots {u : P.weylGroup}
    (hu : (weylCoxeterSystem P b).IsMinimalCosetRep J u) :
    (weylCoxeterSystem P b).length u ≤ (unipotentRoots P b J).ncard := by
  rw [length_weylCoxeterSystem_eq]
  exact Set.ncard_le_ncard (inversions_subset_unipotentRoots hu)

/-! ### The longest element of the Levi Weyl group -/

variable {P b J} {w₀ : P.weylGroup} (hw₀ : w₀ ∈ (weylCoxeterSystem P b).parabolic J)
  (hmax : ∀ v ∈ (weylCoxeterSystem P b).parabolic J,
    (weylCoxeterSystem P b).length v ≤ (weylCoxeterSystem P b).length w₀)

include hw₀ hmax in
/-- **The longest element of the Levi Weyl group inverts exactly the positive Levi roots.** Every
simple root of `J` is a right descent of `w₀,J`, so `w₀,J` makes the simple roots of `J`, hence all
the positive roots of the Levi subgroup, negative; and as an element of `W_J` it permutes the roots
of the unipotent radical. -/
theorem inversions_eq_posRoots_inter_leviRoots :
    inversions P b w₀ = posRoots P b ∩ leviRoots P b J := by
  have hdesc : ∀ j ∈ J, ¬ b.IsPos (P.weylGroupToPerm w₀ j) := fun j hj ↦ by
    rw [← isRightDescent_weylCoxeterSystem_iff, CoxeterSystem.isRightDescent_iff]
    have := hmax _ (mul_mem hw₀ ((weylCoxeterSystem P b).simple_mem_parabolic hj))
    rcases (weylCoxeterSystem P b).length_mul_simple w₀ j with h | h <;> omega
  ext i
  rw [mem_inversions, mem_inter_iff, mem_posRoots]
  refine ⟨fun hi ↦ ⟨hi.1, by_contra fun hJ ↦ hi.2 ?_⟩, fun hi ↦
    ⟨hi.1, not_isPos_weylGroupToPerm_of_mem_leviRoots hdesc hi.1 hi.2⟩⟩
  exact (mem_unipotentRoots.mp ((weylGroupToPerm_mem_unipotentRoots_iff P b J hw₀).mpr
    (mem_unipotentRoots.mpr ⟨hi.1, hJ⟩))).1

include hw₀ hmax in
/-- **The length of `w₀,J` complements `dim G / P_J`**: `ℓ(w₀,J) + |Φ_u| = |Φ⁺|`. -/
theorem length_add_ncard_unipotentRoots :
    (weylCoxeterSystem P b).length w₀ + (unipotentRoots P b J).ncard = (posRoots P b).ncard := by
  rw [length_weylCoxeterSystem_eq, inversions_eq_posRoots_inter_leviRoots hw₀ hmax,
    unipotentRoots]
  exact Set.ncard_inter_add_ncard_sdiff_eq_ncard _ _

include hw₀ hmax in
/-- **The longest element of the Levi Weyl group moves `2ρ` to `2 (2ρ_J^u) - 2ρ`.** It negates the
positive Levi roots and permutes the roots of the unipotent radical. -/
theorem smul_twoWeylVector_eq_two_smul_twoParabolicWeylVector_sub :
    w₀ • twoWeylVector P b = (2 : R) • twoParabolicWeylVector P b J - twoWeylVector P b := by
  classical
  have hsub : unipotentRootsFinset P b J ⊆ posRootsFinset P b := fun i hi ↦
    (mem_posRootsFinset P b i).mpr (mem_unipotentRootsFinset.mp hi).1
  have hinv : inversionsFinset P b w₀⁻¹ = posRootsFinset P b \ unipotentRootsFinset P b J := by
    ext i
    rw [(weylCoxeterSystem P b).inv_eq_of_forall_length_le hw₀ hmax, mem_inversionsFinset,
      inversions_eq_posRoots_inter_leviRoots hw₀ hmax, Finset.mem_sdiff, mem_posRootsFinset,
      mem_unipotentRootsFinset, mem_unipotentRoots, mem_inter_iff, mem_posRoots]
    tauto
  have h := smul_twoWeylVector_sub_twoWeylVector P b w₀
  rw [hinv, Finset.sum_sdiff_eq_sub hsub, ← twoWeylVector_def, ← twoParabolicWeylVector_def]
    at h
  rw [← sub_add_cancel (w₀ • twoWeylVector P b) (twoWeylVector P b), h]
  module

include hw₀ hmax in
/-- **The longest element of the Levi Weyl group moves the Weyl vector to `2ρ_J^u - ρ`**: it
negates the half-sum of the positive Levi roots and fixes the half-sum of the roots of the
unipotent radical. -/
theorem smul_weylVector_eq_twoParabolicWeylVector_sub [Invertible (2 : R)] :
    w₀ • weylVector P b = twoParabolicWeylVector P b J - weylVector P b := by
  rw [weylVector_def, smul_comm,
    smul_twoWeylVector_eq_two_smul_twoParabolicWeylVector_sub hw₀ hmax, smul_sub, smul_smul,
    invOf_mul_self, one_smul]

end Weyl

end TauCeti
