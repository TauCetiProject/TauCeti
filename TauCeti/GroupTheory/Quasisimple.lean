/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.IsPerfect
public import Mathlib.GroupTheory.Subgroup.Simple
import TauCeti.GroupTheory.DerivedCentralQuotient
import TauCeti.GroupTheory.Solvable.Basic

/-!
# Quasisimple groups

A group `G` is **quasisimple** (`TauCeti.IsQuasisimple G`) when it is perfect and its quotient
`G ⧸ Z(G)` by its centre is a simple group. Quasisimple groups are the perfect central extensions
of simple groups (`TauCeti.isQuasisimple_iff_exists_le_center`): a perfect group is quasisimple
exactly when its quotient by *some* central subgroup is simple. They are the building blocks of
the layer `E(G)` of a finite group, and the class to which `SL(2,5)` belongs, while it is not
almost simple.

A nonabelian simple group is quasisimple, with trivial centre; conversely a quasisimple group with
trivial centre is simple, so a simple group is quasisimple exactly when it is not commutative
(`IsSimpleGroup.isQuasisimple_iff`). A quasisimple group is nontrivial and not commutative. Every
normal subgroup of a quasisimple group other than the whole group is central
(`TauCeti.IsQuasisimple.le_center_of_normal`); more generally, in a perfect group with a simple
quotient by a solvable normal subgroup `N`, every proper normal subgroup lies in `N`
(`Subgroup.Normal.le_of_isSimpleGroup_quotient`). The class is closed under surjective
homomorphisms onto nontrivial groups (`TauCeti.IsQuasisimple.of_surjective`), in particular under
quotients by central subgroups and under isomorphism.

No finiteness assumption is made anywhere.

## Main definitions

* `TauCeti.IsQuasisimple G`: `G` is perfect and `G ⧸ center G` is simple.

## Main results

* `TauCeti.isQuasisimple_iff_exists_le_center`: a group is quasisimple exactly when it is perfect
  and has a simple quotient by a central subgroup.
* `TauCeti.IsQuasisimple.le_center_of_normal`: a proper normal subgroup of a quasisimple group is
  central.
* `TauCeti.IsQuasisimple.of_surjective`: every nontrivial homomorphic image of a quasisimple group
  is quasisimple.
* `TauCeti.IsQuasisimple.quotient`: the quotient of a quasisimple group by a central subgroup is
  quasisimple.
* `IsSimpleGroup.isQuasisimple_iff`: a simple group is quasisimple exactly when it is not
  commutative.
* `TauCeti.IsQuasisimple.isSimpleGroup_iff`: a quasisimple group is simple exactly when its centre
  is trivial.

## References

* M. Aschbacher, *Finite Group Theory*, 2nd ed., Cambridge University Press (2000), §31.
* I. M. Isaacs, *Finite Group Theory*, AMS Graduate Studies in Mathematics 92 (2008), Chapter 9.
-/

public section

universe u v

open Subgroup

namespace TauCeti

variable {G : Type u} [Group G] {H : Type v} [Group H]

variable (G) in
/-- A group is **quasisimple** when it is perfect and its quotient by its centre is a simple group.
Simplicity includes nontriviality, so the trivial group is not quasisimple. -/
structure IsQuasisimple : Prop where
  /-- A quasisimple group is perfect. -/
  isPerfect : Group.IsPerfect G
  /-- The quotient of a quasisimple group by its centre is simple. -/
  isSimpleGroup_quotient_center : IsSimpleGroup (G ⧸ center G)

namespace IsQuasisimple

/-- A quasisimple group is nontrivial. -/
theorem nontrivial (h : IsQuasisimple G) : Nontrivial G := by
  have := h.isSimpleGroup_quotient_center
  exact (QuotientGroup.mk'_surjective (center G)).nontrivial

/-- A quasisimple group is not commutative. -/
theorem not_isMulCommutative (h : IsQuasisimple G) : ¬IsMulCommutative G := by
  have := h.isPerfect
  have := h.nontrivial
  exact Group.IsPerfect.not_isMulCommutative G

/-- The centre of a quasisimple group is a proper subgroup. -/
theorem center_ne_top (h : IsQuasisimple G) : center G ≠ ⊤ :=
  fun hZ ↦ h.not_isMulCommutative (center_eq_top_iff.1 hZ)

/-- **A proper normal subgroup of a quasisimple group is central.** -/
theorem le_center_of_normal (h : IsQuasisimple G) {N : Subgroup G} (hN : N.Normal)
    (hN' : N ≠ ⊤) : N ≤ center G := by
  have := h.isSimpleGroup_quotient_center
  have := h.isPerfect
  exact hN.le_of_isSimpleGroup_quotient hN'

/-- If a quasisimple subgroup `K` and a subgroup `N` normalize each other, then `N`
either contains `K` or centralizes it. -/
theorem le_or_le_centralizer {K : Subgroup G} (h : IsQuasisimple K) (N : Subgroup G)
    (hKN : K ≤ normalizer (N : Set G)) (hNK : N ≤ normalizer (K : Set G)) :
    K ≤ N ∨ N ≤ centralizer (K : Set G) := by
  refine or_iff_not_imp_left.mpr fun hn ↦ ?_
  have hZ : N.subgroupOf K ≤ center K :=
    h.le_center_of_normal (normal_subgroupOf_of_le_normalizer hKN) (mt subgroupOf_eq_top.mp hn)
  -- The intersection is central in K, so the three subgroups lemma kills [K,K,N].
  have hc : ⁅⁅K, N⁆, K⁆ = ⊥ := by
    have hle : ⁅K, N⁆ ≤ K ⊓ N :=
      le_inf (le_normalizer_iff_commutator_le_left.mp hNK)
        (le_normalizer_iff_commutator_le_right.mp hKN)
    refine commutator_eq_bot_iff_le_centralizer.mpr (hle.trans ?_)
    intro x hx
    rw [mem_inf] at hx
    have hxZ := hZ (mem_subgroupOf.mpr hx.2 : (⟨x, hx.1⟩ : K) ∈ N.subgroupOf K)
    exact mem_centralizer_iff.mpr fun y hy ↦
      congrArg K.subtype (mem_center_iff.mp hxZ ⟨y, hy⟩)
  have := h.isPerfect
  rw [← commutator_eq_bot_iff_le_centralizer, commutator_comm]
  suffices ⁅⁅K, K⁆, N⁆ = ⊥ by rwa [commutator_eq_self] at this
  exact commutator_commutator_eq_bot_of_rotate hc (by rwa [commutator_comm N K])

/-- **Every nontrivial homomorphic image of a quasisimple group is quasisimple.** -/
theorem of_surjective (h : IsQuasisimple G) (f : G →* H) (hf : Function.Surjective f)
    [Nontrivial H] : IsQuasisimple H := by
  have := h.isPerfect
  have := h.isSimpleGroup_quotient_center
  have : Group.IsPerfect H := Group.IsPerfect.ofSurjective hf
  refine ⟨this, ?_⟩
  -- Being perfect and nontrivial, `H` has a nontrivial central quotient, onto which `G ⧸ Z(G)`
  -- maps.
  have hZ : (center G).map f ≤ center H := map_center_le_center hf
  exact IsSimpleGroup.isSimpleGroup_of_surjective
    (QuotientGroup.map (center G) (center H) f (map_le_iff_le_comap.1 hZ))
    (QuotientGroup.map_surjective_of_surjective _ _ f
      ((QuotientGroup.mk'_surjective _).comp hf) _)

/-- The quotient of a quasisimple group by a central subgroup is quasisimple. -/
theorem quotient (h : IsQuasisimple G) {N : Subgroup G} [N.Normal] (hN : N ≤ center G) :
    IsQuasisimple (G ⧸ N) :=
  have : Nontrivial (G ⧸ N) :=
    QuotientGroup.nontrivial_iff.2 fun hN' ↦ h.center_ne_top (top_le_iff.1 (hN' ▸ hN))
  h.of_surjective _ (QuotientGroup.mk'_surjective N)

/-- A quasisimple group is simple exactly when its centre is trivial. -/
theorem isSimpleGroup_iff (h : IsQuasisimple G) : IsSimpleGroup G ↔ center G = ⊥ := by
  refine ⟨fun _ ↦ IsSimpleGroup.center_eq_bot_of_not_isMulCommutative h.not_isMulCommutative,
    fun hZ ↦ ?_⟩
  have := h.isSimpleGroup_quotient_center
  exact (QuotientGroup.quotientMulEquivOfEq hZ |>.trans QuotientGroup.quotientBot).symm
    |>.isSimpleGroup

end IsQuasisimple

/-- Quasisimplicity is invariant under isomorphism. -/
theorem _root_.MulEquiv.isQuasisimple_congr (e : G ≃* H) : IsQuasisimple G ↔ IsQuasisimple H := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have := h.nontrivial
    have := e.injective.nontrivial
    exact h.of_surjective e e.surjective
  · have := h.nontrivial
    have := e.symm.injective.nontrivial
    exact h.of_surjective e.symm e.symm.surjective

/-- **A product of two nontrivial groups is not quasisimple.** -/
theorem not_isQuasisimple_prod [Nontrivial G] [Nontrivial H] : ¬IsQuasisimple (G × H) := by
  intro h
  -- Each factor is a proper normal subgroup, hence central, so both factors are commutative.
  obtain ⟨g₀, hg₀⟩ := exists_ne (1 : G)
  obtain ⟨h₀, hh₀⟩ := exists_ne (1 : H)
  have hG : (MonoidHom.snd G H).ker ≤ center (G × H) :=
    h.le_center_of_normal (MonoidHom.normal_ker _) fun ht ↦
      hh₀ (by simpa [mem_prod] using eq_top_iff.1 ht (mem_top ((1 : G), h₀)))
  have hH : (MonoidHom.fst G H).ker ≤ center (G × H) :=
    h.le_center_of_normal (MonoidHom.normal_ker _) fun ht ↦
      hg₀ (by simpa [mem_prod] using eq_top_iff.1 ht (mem_top (g₀, (1 : H))))
  refine h.not_isMulCommutative (.of_comm fun x y ↦ Prod.ext ?_ ?_)
  · simpa using (mem_center_iff.1 (hG (by simp [mem_prod] : (x.1, (1 : H)) ∈ _)) (y.1, 1)).symm
  · simpa using (mem_center_iff.1 (hH (by simp [mem_prod] : ((1 : G), x.2) ∈ _)) (1, y.2)).symm

/-- **Quasisimple groups are the perfect central extensions of simple groups.** A group is
quasisimple exactly when it is perfect and its quotient by some central subgroup is simple. -/
theorem isQuasisimple_iff_exists_le_center : IsQuasisimple G ↔ Group.IsPerfect G ∧
    ∃ (N : Subgroup G) (_ : N.Normal), N ≤ center G ∧ IsSimpleGroup (G ⧸ N) := by
  refine ⟨fun h ↦ ⟨h.isPerfect, center G, inferInstance, le_rfl, h.isSimpleGroup_quotient_center⟩,
    fun ⟨hP, N, _, hN, hS⟩ ↦ ?_⟩
  -- `Z(G)` is a proper normal subgroup, since `G` is perfect and nontrivial, so `Z(G) ≤ N`.
  have : Nontrivial G := (QuotientGroup.mk'_surjective N).nontrivial
  have : IsMulCommutative N := .of_comm fun a b ↦ Subtype.ext (mem_center_iff.1 (hN b.property) a)
  have hZ : center G ≤ N := instNormalCenter.le_of_isSimpleGroup_quotient
    fun h ↦ Group.IsPerfect.not_isMulCommutative G (center_eq_top_iff.1 h)
  exact ⟨hP, (QuotientGroup.quotientMulEquivOfEq (le_antisymm hZ hN)).isSimpleGroup⟩

end TauCeti

namespace IsSimpleGroup

open TauCeti

variable {G : Type u} [Group G]

/-- **A simple group is quasisimple exactly when it is not commutative.** -/
theorem isQuasisimple_iff [IsSimpleGroup G] : IsQuasisimple G ↔ ¬IsMulCommutative G := by
  refine ⟨IsQuasisimple.not_isMulCommutative, fun h ↦ ?_⟩
  have := TauCeti.IsSimpleGroup.isPerfect_of_not_isMulCommutative h
  refine isQuasisimple_iff_exists_le_center.2 ⟨this, ⊥, inferInstance, bot_le, ?_⟩
  exact QuotientGroup.quotientBot.isSimpleGroup

end IsSimpleGroup
