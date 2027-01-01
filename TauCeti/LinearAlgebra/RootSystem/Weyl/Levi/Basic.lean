/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Coxeter.Combinatorics
public import TauCeti.LinearAlgebra.RootSystem.Coxeter.Length
public import TauCeti.LinearAlgebra.RootSystem.Weyl.BasedAut
import TauCeti.LinearAlgebra.Basis.CoordinateSubspace
import TauCeti.LinearAlgebra.RootSystem.Base.CorootBasis
import TauCeti.LinearAlgebra.RootSystem.Weyl.Group

/-!
# Levi roots and roots of the unipotent radical of a standard parabolic subgroup

Let `b` be a base of a finite reduced crystallographic root system and let `J` be a set of simple
roots. It determines a standard parabolic subgroup `P_J ⊇ B` with Levi subgroup `M_J`, whose roots
are the roots in the span of the simple roots of `J` (`TauCeti.leviRoots`); the positive roots
outside it are the roots of the unipotent radical of `P_J` (`TauCeti.unipotentRoots`), and their
number is `dim G / P_J`. The Weyl group of `M_J` is the standard parabolic subgroup
`W_J = (weylCoxeterSystem P b).parabolic J`.

This file develops the root combinatorics of this decomposition `Φ⁺ = Φ_J⁺ ⊔ Φ_u`.
The main points are:

* A positive root in the span of `J` is a nonnegative integer combination of the simple roots of
  `J` (`TauCeti.root_mem_closure_of_isPos_of_mem_leviRoots`), by linear independence of the simple
  roots. So an element of `W` keeping the simple roots of `J` positive keeps every positive root
  of `M_J` positive, and one making them negative makes every positive root of `M_J` negative.
* Over an ordered field, if a nonnegative integer combination `x` of simple roots plus a simple
  root `α` lies in the span of `J`, then `α ∈ J` and `x` lies in the span of `J`
  (`RootPairing.Base.mem_and_mem_span_of_add_root_mem_span`).
* The negative of a simple root `α_j` is positive or a root of `M_J` exactly when `j ∈ J`
  (`TauCeti.isPos_reflectionPerm_self_or_mem_leviRoots_iff`), so the roots of `P_J` determine `J`.
* The reflections in the roots of `M_J` permute these roots
  (`TauCeti.reflectionPerm_mem_leviRoots_iff`).
* The coroots of the roots of `M_J` are the coroots in the span of the simple coroots of `J`
  (`RootPairing.leviRoots_flip`).
* `u` is the minimal representative of its coset `u W_J` exactly when it keeps the simple roots of
  `J` positive (`TauCeti.isMinimalCosetRep_iff_forall_mem_isPos`).
* `W_J` permutes the roots of the unipotent radical
  (`TauCeti.weylGroupToPerm_mem_unipotentRoots_iff`): a simple reflection `s_j` with `j ∈ J` sends
  a positive root `α ≠ α_j` to a positive root, and changes it by a multiple of `α_j`, so it does
  not move it into or out of the span of `J`.
* Consequently `u` is the minimal representative of its coset `u W_J` exactly when it keeps every
  positive root of `M_J` positive (`TauCeti.isMinimalCosetRep_iff_forall_isPos`); its inversions
  are then roots of the unipotent radical, so `ℓ(u) ≤ dim G / P_J`
  (`TauCeti.length_le_ncard_unipotentRoots`).
* The longest element `w₀,J` of `W_J` inverts exactly the positive roots of `M_J`
  (`TauCeti.inversions_eq_posRoots_inter_leviRoots`), so `ℓ(w₀,J) + dim G / P_J = |Φ⁺|`
  (`TauCeti.length_add_ncard_unipotentRoots`). Hence the Kostant involution `w ↦ w₀,J w w₀` of the
  minimal representatives of the cosets `W_J w` sends `ℓ(w)` to `dim G / P_J - ℓ(w)`
  (`TauCeti.length_mul_mul_longestElement_add_length`).
* A based automorphism `δ` carries the roots of `M_J` and of the unipotent radical of `P_J` to those
  for `δ J` (`TauCeti.indexEquiv_mem_leviRoots_iff`, `TauCeti.indexEquiv_mem_unipotentRoots_iff`).

## Main definitions

* `TauCeti.leviRoots`: the roots in the span of the simple roots of `J`.
* `TauCeti.unipotentRoots`: the positive roots outside the span of the simple roots of `J`.

## References

* J. E. Humphreys, *Reflection Groups and Coxeter Groups*, CUP (1990), Section 1.10.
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

variable {P b J} in
/-- The simple roots of the Levi subgroup of `J` are those of `J`. As a `simp` lemma it applies
before membership in the Levi roots is unfolded. -/
@[simp high]
theorem coe_mem_leviRoots_iff [Nontrivial R] {j : b.support} :
    (j : ι) ∈ leviRoots P b J ↔ j ∈ J := by
  refine ⟨fun h ↦ by_contra fun hj ↦ ?_, coe_mem_leviRoots⟩
  rw [mem_leviRoots, image_image] at h
  exact b.linearIndepOn_root.linearIndependent.notMem_span_image hj h

variable {P} in
/-- Enlarging `J` enlarges the Levi subgroup, hence its set of roots. -/
theorem leviRoots_mono {J J' : Set b.support} (h : J ⊆ J') : leviRoots P b J ⊆ leviRoots P b J' :=
  fun _ hi ↦ Submodule.span_mono (image_mono (image_mono h)) hi

/-- The Levi subgroup of the set of all simple roots is the whole group: every root is one of its
roots. -/
@[simp]
theorem leviRoots_univ : leviRoots P b univ = univ := by
  refine eq_univ_of_forall fun i ↦ ?_
  rw [mem_leviRoots, image_univ, Subtype.range_coe_subtype, Finset.setOfPred_mem,
    b.span_root_support]
  exact Submodule.subset_span (mem_range_self i)

variable {P b J} in
/-- An additive map sending the simple roots of `J` into the positive root cone sends every
nonnegative integer combination of them into it. -/
theorem map_mem_posRootCone_of_mem_closure (f : M →+ M)
    (hf : ∀ j ∈ J, f (P.root j) ∈ posRootCone P b) {v : M}
    (hv : v ∈ AddSubmonoid.closure (P.root '' (Subtype.val '' J))) : f v ∈ posRootCone P b :=
  (AddSubmonoid.closure_le (S := (posRootCone P b).comap f)).mpr
    (by rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩; exact hf j hj) hv

variable {P b J} in
/-- The reflection in a root of the Levi subgroup of `J` permutes the roots of this subgroup. -/
theorem reflectionPerm_mem_leviRoots_iff {i : ι} (hi : i ∈ leviRoots P b J) (j : ι) :
    P.reflectionPerm i j ∈ leviRoots P b J ↔ j ∈ leviRoots P b J := by
  rw [mem_leviRoots] at hi
  rw [mem_leviRoots, mem_leviRoots, root_reflectionPerm, reflection_apply_root]
  exact Submodule.sub_mem_iff_left _ (Submodule.smul_mem _ _ hi)

variable {P b J} in
/-- A root of the Levi subgroup of `J` has its coroot in the span of the simple coroots of `J`. The
assumption is `[Fintype ι]` and not `[Finite ι]`, because `RootPairing.IsAnisotropic` needs it. -/
theorem coroot_mem_span_of_mem_leviRoots [Fintype ι] [IsDomain R] [P.IsAnisotropic]
    {i : ι} (hi : i ∈ leviRoots P b J) :
    P.coroot i ∈ Submodule.span R (P.coroot '' (Subtype.val '' J)) := by
  -- The canonical form identifies every root with a nonzero multiple of its coroot, up to `2`.
  have hform (j : ι) := P.rootForm_self_smul_coroot j
  have hle : Submodule.span R (P.root '' (Subtype.val '' J)) ≤
      (Submodule.span R (P.coroot '' (Subtype.val '' J))).comap (2 • P.Polarization) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, hj, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.smul_apply, ← hform]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)
  have hsmul := hle (mem_leviRoots.mp hi)
  rw [Submodule.mem_comap, LinearMap.smul_apply, ← hform] at hsmul
  -- The simple coroots are a basis of the coroot span, which removes the multiple.
  have himage : P.coroot '' (Subtype.val '' J) =
      (P.corootSpan R).subtype '' (b.corootSpanBasis '' J) := by
    simp [image_image]
  have hspan (x : P.corootSpan R) : (x : N) ∈ Submodule.span R (P.coroot '' (Subtype.val '' J)) ↔
      x ∈ Submodule.span R (b.corootSpanBasis '' J) :=
    himage ▸ Submodule.apply_mem_span_image_iff_mem_span (P.corootSpan R).injective_subtype
  have hne : P.RootForm (P.root i) (P.root i) ∈ nonZeroDivisorsLeft R :=
    (mem_nonZeroDivisors_of_ne_zero (IsAnisotropic.rootForm_root_ne_zero i)).1
  refine (hspan (P.corootSpanMem R i)).mpr <|
    (b.corootSpanBasis.smul_mem_span_image_iff hne).mp ?_
  exact (hspan (P.RootForm (P.root i) (P.root i) • P.corootSpanMem R i)).mp hsmul

/-- **The coroots of the Levi subgroup of `J`** are the coroots in the span of the simple coroots of
`J`: the Levi roots for the flipped root pairing are the same. -/
@[simp]
theorem _root_.RootPairing.leviRoots_flip [Fintype ι] [IsDomain R] [P.IsAnisotropic] :
    leviRoots P.flip b.flip J = leviRoots P b J := by
  -- The roots of `P.flip` are by definition the coroots of `P`, and conversely.
  refine Subset.antisymm (fun i hi ↦ ?_) fun i hi ↦ ?_ <;>
  · have h := coroot_mem_span_of_mem_leviRoots hi
    exact mem_leviRoots.mpr h

variable [CharZero R]

variable {P b J} in
/-- The negative `-α_j` of a simple root is positive or a root of the Levi subgroup of `J` exactly
when `j ∈ J`: it is not positive, and it lies in the span of `J` exactly when `α_j` does. So the
roots of the standard parabolic subgroup `P_J` determine `J`. -/
theorem isPos_reflectionPerm_self_or_mem_leviRoots_iff (j : b.support) :
    b.IsPos (P.reflectionPerm j j) ∨ P.reflectionPerm j j ∈ leviRoots P b J ↔ j ∈ J := by
  have hpos : ¬ b.IsPos (P.reflectionPerm j j) :=
    (Base.IsPos.neg_iff_not (b := b) (j : ι)).not.mpr
      (not_not.mpr (Base.isPos_of_mem_support j.property))
  rw [or_iff_right hpos, mem_leviRoots, root_reflectionPerm, reflection_apply_self, neg_mem_iff,
    ← mem_leviRoots, coe_mem_leviRoots_iff]

/-- The **roots of the unipotent radical** of the standard parabolic subgroup of a set `J` of
simple roots: the positive roots outside the span of the simple roots of `J`. Their number is the
dimension of the partial flag variety `G / P_J`. -/
def unipotentRoots : Set ι := posRoots P b \ leviRoots P b J

variable {P b J} in
@[simp]
lemma mem_unipotentRoots {i : ι} :
    i ∈ unipotentRoots P b J ↔ b.IsPos i ∧ i ∉ leviRoots P b J := by
  rw [unipotentRoots, Set.mem_sdiff, mem_posRoots]

variable {P} in
/-- Enlarging `J` enlarges the parabolic subgroup `P_J` and shrinks its unipotent radical, hence the
set of roots of the latter. -/
theorem unipotentRoots_anti {J J' : Set b.support} (h : J ⊆ J') :
    unipotentRoots P b J' ⊆ unipotentRoots P b J :=
  sdiff_subset_sdiff_right (leviRoots_mono b h)

/-- The unipotent radical of the whole group is trivial. -/
@[simp]
theorem unipotentRoots_univ : unipotentRoots P b univ = ∅ := by
  rw [unipotentRoots, leviRoots_univ, sdiff_univ]

variable {P b J} in
/-- **A positive root in the span of a set of simple roots is a nonnegative integer combination of
them.** -/
theorem root_mem_closure_of_isPos_of_mem_leviRoots {i : ι} (hi : b.IsPos i)
    (hJ : i ∈ leviRoots P b J) :
    P.root i ∈ AddSubmonoid.closure (P.root '' (Subtype.val '' J)) := by
  classical
  -- The expansion of the root in all the simple roots has nonnegative coefficients; by linear
  -- independence its part outside `J`, which lies in the span of `J`, vanishes.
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
    exact sub_mem hJ (Submodule.closure_le_toAddSubmonoid_span hA)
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
  refine map_mem_posRootCone_of_mem_closure (DistribSMul.toAddMonoidHom M u) (fun j hj ↦ ?_)
    (root_mem_closure_of_isPos_of_mem_leviRoots hi hJ)
  rw [DistribSMul.toAddMonoidHom_apply, weylGroup_apply_root]
  exact root_mem_posRootCone_of_mem_posRoots P b ((mem_posRoots P b _).mpr (hu j hj))

variable {P b J} in
/-- **An element making the simple roots of `J` negative makes every positive root of the Levi
subgroup negative.** -/
theorem not_isPos_weylGroupToPerm_of_mem_leviRoots {u : P.weylGroup}
    (hu : ∀ j ∈ J, ¬ b.IsPos (P.weylGroupToPerm u j)) {i : ι} (hi : b.IsPos i)
    (hJ : i ∈ leviRoots P b J) : ¬ b.IsPos (P.weylGroupToPerm u i) := by
  rw [← neg_root_mem_posRootCone_iff, ← weylGroup_apply_root]
  refine map_mem_posRootCone_of_mem_closure (-DistribSMul.toAddMonoidHom M u) (fun j hj ↦ ?_)
    (root_mem_closure_of_isPos_of_mem_leviRoots hi hJ)
  rw [neg_apply, DistribSMul.toAddMonoidHom_apply, weylGroup_apply_root]
  exact neg_root_mem_posRootCone_iff.mpr (hu j hj)

end Roots

/-! ### The action of the Levi Weyl group -/

section Weyl

variable [Finite ι] [CharZero R] [IsDomain R] [P.IsCrystallographic] [P.IsReduced]
  (b : P.Base) (J : Set b.support)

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

variable {P b J} in
/-- **Minimal coset representatives keep the simple roots of `J` positive.** An element `u` is the
minimal representative of its coset `u W_J` exactly when it sends every simple root of `J` to a
positive root: the simple reflection `s_j` is a right descent of `u` exactly when `u α_j < 0`. Read
at `u = w⁻¹`: `w` is the minimal element of its coset `W_J w`, Kostant's representative, exactly
when `w⁻¹ α_j > 0` for every simple root `α_j` of the Levi subgroup. -/
theorem isMinimalCosetRep_iff_forall_mem_isPos {u : P.weylGroup} :
    (weylCoxeterSystem P b).IsMinimalCosetRep J u ↔
      ∀ j ∈ J, b.IsPos (P.weylGroupToPerm u j) := by
  simp only [CoxeterSystem.isMinimalCosetRep_iff, isRightDescent_weylCoxeterSystem_iff, not_not]

variable {P b J} in
/-- **Minimal coset representatives keep the Levi roots positive.** An element `u` is the minimal
representative of its coset `u W_J` exactly when it sends every positive root of the Levi subgroup
to a positive root. Read on inverses, the minimal representatives `w` of the cosets `W_J w` are
those with `w⁻¹ Φ_J⁺ ⊆ Φ⁺`, Kostant's representatives. -/
theorem isMinimalCosetRep_iff_forall_isPos {u : P.weylGroup} :
    (weylCoxeterSystem P b).IsMinimalCosetRep J u ↔
      ∀ i, b.IsPos i → i ∈ leviRoots P b J → b.IsPos (P.weylGroupToPerm u i) := by
  rw [isMinimalCosetRep_iff_forall_mem_isPos]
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
/-- **The longest element of the Levi Weyl group inverts exactly the positive Levi roots.** -/
theorem inversions_eq_posRoots_inter_leviRoots :
    inversions P b w₀ = posRoots P b ∩ leviRoots P b J := by
  -- Every simple root of `J` is a right descent of `w₀,J`, so `w₀,J` makes the simple roots of
  -- `J`, hence all the positive Levi roots, negative; and as an element of `W_J` it permutes the
  -- roots of the unipotent radical.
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
/-- **The Kostant involution complements lengths in `dim G / P_J`**: for a minimal representative
`w` of its coset `W_J w`, `ℓ(w₀,J w w₀) + ℓ(w) = |Φ_u|`, where `w₀` is the longest element of
`W`. -/
theorem length_mul_mul_longestElement_add_length {w : P.weylGroup}
    (hw : (weylCoxeterSystem P b).IsMinimalCosetRep J w⁻¹) :
    (weylCoxeterSystem P b).length (w₀ * w * longestElement P b) +
      (weylCoxeterSystem P b).length w = (unipotentRoots P b J).ncard := by
  have h₁ :=
    CoxeterSystem.IsLongest.length_mul_mul_add_length_add_length_of_isMinimalCosetRep_inv
      (isLongest_longestElement P b) hw₀ hw
  have h₂ := length_add_ncard_unipotentRoots hw₀ hmax
  rw [length_weylCoxeterSystem_longestElement] at h₁
  omega

end Weyl

/-! ### Based automorphisms

A based automorphism `δ` permutes the simple roots, so it carries the Levi data of a set `J` of
simple roots to those of its image `δ J`, which is the image of `J` under
`RootPairing.Base.basedAutSupportPerm`. A set is `δ`-stable when `δ J = J`. -/

section BasedAut

variable {P} {b : P.Base} {J : Set b.support} {δ : P.Aut}

/-- An automorphism carrying the simple roots of `J` to those of `J'` carries the roots of the Levi
subgroup of `J` to those of the Levi subgroup of `J'`. -/
theorem indexEquiv_mem_leviRoots_iff {J' : Set b.support}
    (hJ : δ.indexEquiv '' (Subtype.val '' J) = Subtype.val '' J') {i : ι} :
    δ.indexEquiv i ∈ leviRoots P b J' ↔ i ∈ leviRoots P b J := by
  have himage : P.root '' (Subtype.val '' J') =
      DistribMulAction.toLinearEquiv R M δ '' (P.root '' (Subtype.val '' J)) := by
    rw [← hJ]
    simp only [image_image, Equiv.root_indexEquiv_eq_smul, DistribMulAction.toLinearEquiv_apply]
  rw [mem_leviRoots, mem_leviRoots, himage, ← LinearEquiv.coe_toLinearMap, ← Submodule.map_span,
    Equiv.root_indexEquiv_eq_smul, ← DistribMulAction.toLinearEquiv_apply R,
    Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]

/-- **A based automorphism `δ` carries the roots of the unipotent radical of `P_J` to those of the
unipotent radical of `P_{δ J}`.** -/
theorem indexEquiv_mem_unipotentRoots_iff [CharZero R] {δ : b.basedAut} {i : ι} :
    (δ : P.Aut).indexEquiv i ∈ unipotentRoots P b (b.basedAutSupportPerm δ '' J) ↔
      i ∈ unipotentRoots P b J := by
  rw [mem_unipotentRoots, mem_unipotentRoots,
    b.isPos_indexEquiv_iff (Base.mem_basedAut_iff_forall_mem_support.1 δ.property),
    indexEquiv_mem_leviRoots_iff (J := J)
      (by simp only [image_image, Base.coe_basedAutSupportPerm_apply])]

end BasedAut

end TauCeti

namespace RootPairing.Base

variable {ι R M N : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {P : RootPairing ι R M N}

/-- If the sum of a nonnegative integer combination `x` of simple roots and a simple root `α` lies
in the span of a set `J` of simple roots, then `α ∈ J` and `x` lies in the span of `J`. -/
theorem mem_and_mem_span_of_add_root_mem_span (b : P.Base) {J : Set b.support} {x : M}
    (hx : x ∈ AddSubmonoid.closure (P.root '' b.support)) {j : b.support}
    (h : x + P.root j ∈ Submodule.span R (P.root '' (Subtype.val '' J))) :
    j ∈ J ∧ x ∈ Submodule.span R (P.root '' (Subtype.val '' J)) := by
  classical
  have hj : j ∈ J := by
    -- Otherwise the coordinate of `α` vanishes on the span of `J`, but is at least `1` at `x + α`.
    by_contra hj
    obtain ⟨y, hy⟩ := b.exists_forall_root'_eq fun k ↦ if k = (j : ι) then (1 : R) else 0
    set f := P.toLinearMap.flip y
    -- `P.root' k` is the abbreviation `P.toLinearMap (P.root k)`, so `rw` closes the goal.
    have hf {k : ι} (hk : k ∈ b.support) : f (P.root k) = if k = (j : ι) then 1 else 0 := by
      rw [LinearMap.flip_apply, ← hy k hk]
    have hJ : Submodule.span R (P.root '' (Subtype.val '' J)) ≤ LinearMap.ker f := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩
      exact (hf k.property).trans (ite_eq_right fun h ↦ hj ((Subtype.ext h : k = j) ▸ hk))
    have hx' : 0 ≤ f x := by
      clear h
      induction hx using AddSubmonoid.closure_induction with
      | mem _ hk =>
        obtain ⟨k, hk, rfl⟩ := hk
        rw [hf hk]
        split_ifs <;> simp
      | zero => simp
      | add x y _ _ hx hy => exact map_add f x y ▸ add_nonneg hx hy
    have := LinearMap.mem_ker.mp (hJ h)
    rw [map_add, hf j.property, ite_eq_left rfl] at this
    linarith
  have hj' : P.root j ∈ Submodule.span R (P.root '' (Subtype.val '' J)) :=
    Submodule.subset_span ⟨j, ⟨j, hj, rfl⟩, rfl⟩
  exact ⟨hj, (Submodule.add_mem_iff_left _ hj').mp h⟩

end RootPairing.Base
