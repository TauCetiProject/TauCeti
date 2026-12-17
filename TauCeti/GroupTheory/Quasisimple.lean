/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.IsPerfect
public import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.GroupTheory.Commutator.Basic
import TauCeti.GroupTheory.DerivedCentralQuotient

/-!
# Quasisimple groups

A group `G` is **quasisimple** (`TauCeti.IsQuasisimple G`) when it is perfect and its quotient
`G ⧸ Z(G)` by its centre is a simple group. Quasisimple groups are the perfect central extensions
of simple groups (`TauCeti.isQuasisimple_iff_exists_le_center`): a perfect group is quasisimple
exactly when its quotient by *some* central subgroup is simple, and that subgroup is then the whole
centre. They are the building blocks of the layer `E(G)` of a finite group, and the class to which
`SL(2,5)` belongs, while it is not almost simple.

A nonabelian simple group is quasisimple, with trivial centre; conversely a quasisimple group with
trivial centre is simple, so a simple group is quasisimple exactly when it is not commutative
(`IsSimpleGroup.isQuasisimple_iff`). A quasisimple group is nontrivial and not commutative. Every
normal subgroup of a quasisimple group other than the whole group is central
(`TauCeti.IsQuasisimple.le_center_of_normal`). The class is closed under surjective homomorphisms
whose kernel is central (`TauCeti.IsQuasisimple.of_surjective`), in particular under quotients by
central subgroups and under isomorphism.

No finiteness assumption is made anywhere.

## Main definitions

* `TauCeti.IsQuasisimple G`: `G` is perfect and `G ⧸ center G` is simple.

## Main results

* `TauCeti.isQuasisimple_iff_exists_le_center`: a group is quasisimple exactly when it is perfect
  and has a simple quotient by a central subgroup.
* `TauCeti.IsQuasisimple.le_center_of_normal`: a proper normal subgroup of a quasisimple group is
  central.
* `TauCeti.IsQuasisimple.of_surjective`: the image of a quasisimple group under a surjective
  homomorphism with central kernel is quasisimple.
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
  let π := QuotientGroup.mk' (center G)
  rcases (hN.map π (QuotientGroup.mk'_surjective _)).eq_bot_or_eq_top with hb | ht
  · rw [← QuotientGroup.ker_mk' (center G)]
    exact (Subgroup.map_eq_bot_iff N).1 hb
  · -- Otherwise `G = N Z(G)`, so `G ⧸ N` is commutative and `N` contains `[G, G] = G`.
    refine absurd (top_le_iff.1 ?_) hN'
    have hsup := comap_map_eq π N
    rw [ht, comap_top, QuotientGroup.ker_mk'] at hsup
    rw [← Group.isPerfect_def.1 inferInstance]
    exact hN.commutator_le_of_self_sup_commutative_eq_top hsup.symm

/-- **The image of a quasisimple group under a surjective homomorphism with central kernel is
quasisimple.** -/
theorem of_surjective (h : IsQuasisimple G) (f : G →* H) (hf : Function.Surjective f)
    (hker : f.ker ≤ center G) : IsQuasisimple H := by
  have := h.isPerfect
  have := h.isSimpleGroup_quotient_center
  have : Group.IsPerfect H := Group.IsPerfect.ofSurjective hf
  refine ⟨this, ?_⟩
  -- `H` is nontrivial, since otherwise `Z(G) ≥ ker f = G`; being perfect, it then has a
  -- nontrivial central quotient, onto which `G ⧸ Z(G)` maps.
  have : Nontrivial H := by
    by_contra hH
    rw [not_nontrivial_iff_subsingleton] at hH
    exact h.center_ne_top (top_le_iff.1 fun g _ ↦ hker (f.mem_ker.2 (Subsingleton.elim _ _)))
  have hZ : (center G).map f ≤ center H := map_center_le_center hf
  exact IsSimpleGroup.isSimpleGroup_of_surjective
    (QuotientGroup.map (center G) (center H) f (map_le_iff_le_comap.1 hZ))
    (QuotientGroup.map_surjective_of_surjective _ _ f
      ((QuotientGroup.mk'_surjective _).comp hf) _)

/-- The quotient of a quasisimple group by a central subgroup is quasisimple. -/
theorem quotient (h : IsQuasisimple G) {N : Subgroup G} [N.Normal] (hN : N ≤ center G) :
    IsQuasisimple (G ⧸ N) :=
  h.of_surjective _ (QuotientGroup.mk'_surjective N) (by rwa [QuotientGroup.ker_mk'])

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
  refine ⟨fun h ↦ h.of_surjective e e.surjective ?_, fun h ↦ h.of_surjective e.symm
    e.symm.surjective ?_⟩ <;>
  · rw [MonoidHom.ker_eq_bot_iff _ |>.2 (MulEquiv.injective _)]
    exact bot_le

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
quasisimple exactly when it is perfect and its quotient by some central subgroup is simple. Such a
subgroup is then the whole centre. -/
theorem isQuasisimple_iff_exists_le_center : IsQuasisimple G ↔ Group.IsPerfect G ∧
    ∃ (N : Subgroup G) (_ : N.Normal), N ≤ center G ∧ IsSimpleGroup (G ⧸ N) := by
  refine ⟨fun h ↦ ⟨h.isPerfect, center G, inferInstance, le_rfl, h.isSimpleGroup_quotient_center⟩,
    fun ⟨hP, N, _, hN, hS⟩ ↦ ?_⟩
  -- The image of `Z(G)` in the simple group `G ⧸ N` is trivial, so `Z(G) = N`.
  have hZ : center G ≤ N := by
    have hnt : Nontrivial (G ⧸ N) := inferInstance
    let π := QuotientGroup.mk' N
    rcases ((center G).normal_of_characteristic.map π
      (QuotientGroup.mk'_surjective _)).eq_bot_or_eq_top with hb | ht
    · rw [← QuotientGroup.ker_mk' N]
      exact (Subgroup.map_eq_bot_iff _).1 hb
    · have hnt' : Nontrivial G := (QuotientGroup.mk'_surjective N).nontrivial
      refine absurd (center_eq_top_iff.1 ?_) (Group.IsPerfect.not_isMulCommutative G)
      have hsup := comap_map_eq π (center G)
      rwa [ht, comap_top, QuotientGroup.ker_mk', sup_eq_left.2 hN, eq_comm] at hsup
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
