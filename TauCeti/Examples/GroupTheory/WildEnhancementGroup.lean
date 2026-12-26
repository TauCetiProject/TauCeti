/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import TauCeti.GroupTheory.Perm.Centralizer.Basic
public import TauCeti.GroupTheory.WildInertialParameter.EnhancementGroup.Restriction

import TauCeti.Topology.Algebra.Group.Connected

/-!
# A nontrivial wild enhancement group

Let `W = S₃`, with the normal subgroup `P = A₃`, and let `L = S₅ × S₃` with its projection to `S₃`,
where `S₅` is the group of permutations of `{0, 1, 2} ⊔ {0, 1}`. The section `φ : S₃ →* L` given by
the action of `S₃` on `{0, 1, 2}` restricts to a wild inertial parameter `ρ` on `A₃`.

The transposition `s` of the two remaining points commutes with every permutation that centralizes
`ρ`, and with the image of `φ`, so it is central in the twisted centralizer of `ρ`. It is not
central in `S₅`, so its class is a nontrivial element of the wild enhancement group of `ρ`. For the
discrete topology, its image in the enhancement group of `φ` is nontrivial as well.
-/

public section

namespace TauCeti.Examples.WildEnhancementGroup

open Equiv Equiv.Perm TauCeti.WildInertialParameter

/-- The section `S₃ →* S₅ × S₃` of the second projection given by the action of `S₃` on the first
three points. -/
def section₃ : Perm (Fin 3) →* Perm (Fin 3 ⊕ Fin 2) × Perm (Fin 3) :=
  ((sumCongrHom (Fin 3) (Fin 2)).comp (MonoidHom.inl _ _)).prod (MonoidHom.id _)

theorem section₃_apply (w : Perm (Fin 3)) : section₃ w = (sumCongr w 1, w) :=
  (rfl)

theorem snd_comp_section₃ : (MonoidHom.snd _ _).comp section₃ = MonoidHom.id (Perm (Fin 3)) :=
  MonoidHom.snd_comp_prod _ _

/-- The restriction of the section to the alternating group `A₃`, a wild inertial parameter. -/
def parameter : WildInertialParameter (MonoidHom.snd (Perm (Fin 3 ⊕ Fin 2)) (Perm (Fin 3)))
    (alternatingGroup (Fin 3)).subtype :=
  ofSection section₃ snd_comp_section₃

@[simp]
theorem parameter_apply (p : alternatingGroup (Fin 3)) : parameter p = section₃ p :=
  ofSection_apply _ _ p

/-- The transposition of the two points on which `S₃` acts trivially. -/
def transposition : Perm (Fin 3 ⊕ Fin 2) :=
  swap (.inr 0) (.inr 1)

theorem transposition_eq_swap : transposition = swap (.inr 0) (.inr 1) :=
  (rfl)

/-- A permutation commuting with the three-cycle commutes with the transposition. -/
theorem commute_transposition (h : Perm (Fin 3 ⊕ Fin 2))
    (hh : h * (section₃ (finRotate 3)).1 = (section₃ (finRotate 3)).1 * h) :
    h * transposition = transposition * h := by
  -- `h` permutes the two fixed points of the three-cycle.
  have hfix : ∀ x, (section₃ (finRotate 3)).1 x = x → ∃ i, x = Sum.inr i := by decide
  have himage (i : Fin 2) : ∃ j, h (.inr i) = .inr j := by
    refine hfix _ ?_
    rw [← mul_apply, ← hh, mul_apply]
    exact congrArg h (by revert i; decide)
  obtain ⟨i, hi⟩ := himage 0
  obtain ⟨j, hj⟩ := himage 1
  have hij : i ≠ j := by
    rintro rfl
    exact absurd (h.injective (hi.trans hj.symm)) (by decide)
  have hswap : ∀ i j : Fin 2, i ≠ j →
      swap (Sum.inr i : Fin 3 ⊕ Fin 2) (.inr j) = swap (.inr 0) (.inr 1) := by decide
  rw [transposition_eq_swap, mul_swap_eq_swap_mul, hi, hj, hswap i j hij]

/-- The section commutes with the transposition. -/
theorem section₃_mul_transposition (w : Perm (Fin 3)) :
    section₃ w * (transposition, 1) = (transposition, 1) * section₃ w := by
  revert w
  decide

/-- The transposition is not central in `S₅`. -/
theorem transposition_notMem_center :
    ((transposition, 1) : Perm (Fin 3 ⊕ Fin 2) × Perm (Fin 3)) ∉ Subgroup.center _ := by
  intro h
  exact absurd (Subgroup.mem_center_iff.mp h (swap (.inl 0) (.inr 0), 1)) (by decide)

/-- The transposition is a central element of the twisted centralizer of `parameter`. -/
theorem exists_mem_center_twistedCentralizer :
    ∃ z : Subgroup.center (parameter.toMonoidHom.twistedCentralizer (MonoidHom.snd _ _)),
      ((z : parameter.toMonoidHom.twistedCentralizer (MonoidHom.snd _ _)) :
        Perm (Fin 3 ⊕ Fin 2) × Perm (Fin 3)) = (transposition, 1) := by
  have hc : finRotate 3 ∈ alternatingGroup (Fin 3) := mem_alternatingGroup.mpr (by decide)
  -- The description of the centre by the section `section₃` reduces this to `S₅`.
  let e := parameter.centerMulEquiv (φ := section₃) snd_comp_section₃
    (toMonoidHom_ofSection _ _).symm (center_eq_bot (by simp))
  have hs : ((transposition, 1) : Perm (Fin 3 ⊕ Fin 2) × Perm (Fin 3)) ∈
      Subgroup.centralizer (Set.range parameter.toMonoidHom) ⊓ (MonoidHom.snd _ _).ker := by
    refine ⟨?_, rfl⟩
    rintro _ ⟨p, rfl⟩
    rw [coe_toMonoidHom, parameter_apply]
    exact section₃_mul_transposition p
  refine ⟨e.symm ⟨(transposition, 1), ⟨⟨_, hs⟩, ?_, rfl⟩, ?_⟩,
    parameter.coe_centerMulEquiv_symm_apply _ _ _ _⟩
  · refine Subgroup.mem_center_iff.mpr fun h ↦ Subtype.ext (Prod.ext ?_ ?_)
    · have hh := Subgroup.mem_centralizer_iff.mp h.property.1 _ ⟨⟨_, hc⟩, rfl⟩
      simp only [coe_toMonoidHom, parameter_apply] at hh
      exact commute_transposition _ (congrArg Prod.fst hh).symm
    · simp
  · rintro _ ⟨w, rfl⟩
    exact section₃_mul_transposition w

/-- The wild enhancement group of `parameter` is nontrivial. -/
theorem nontrivial_wildEnhancementGroup : Nontrivial parameter.WildEnhancementGroup := by
  obtain ⟨z, hz⟩ := exists_mem_center_twistedCentralizer
  refine ⟨z, 1, fun h ↦ transposition_notMem_center ?_⟩
  rw [← hz]
  exact (mem_wildEnhancementKernel.mp ((QuotientGroup.eq_one_iff z).mp h)).1

/-- The values of the section lie in the twisted centralizer of `parameter`. -/
theorem range_section₃_le :
    section₃.range ≤ parameter.toMonoidHom.twistedCentralizer (MonoidHom.snd _ _) := by
  rintro _ ⟨w, rfl⟩
  exact MonoidHom.apply_mem_twistedCentralizer snd_comp_section₃
    (toMonoidHom_ofSection _ _).symm w

/-- The discrete topology on `S₅ × S₃`. -/
local instance discreteTopologicalSpace :
    TopologicalSpace (Perm (Fin 3 ⊕ Fin 2) × Perm (Fin 3)) :=
  ⊥

local instance : DiscreteTopology (Perm (Fin 3 ⊕ Fin 2) × Perm (Fin 3)) :=
  ⟨rfl⟩

/-- For the discrete topology, the homomorphism from the wild enhancement group of `parameter` to
the enhancement group of the section is nontrivial. -/
theorem toEnhancementGroup_ne_one :
    parameter.toEnhancementGroup (center_eq_bot (by simp)) range_section₃_le ≠ 1 := by
  intro h
  obtain ⟨z, hz⟩ := exists_mem_center_twistedCentralizer
  have h1 := DFunLike.congr_fun h (z : parameter.WildEnhancementGroup)
  rw [_root_.one_apply, toEnhancementGroup_mk_eq_one_iff,
    MonoidHom.mem_enhancementKernel_iff] at h1
  obtain ⟨c, hc, u, hu, hcu⟩ := h1
  rw [Subgroup.connectedComponentOfOne_eq_bot, Subgroup.mem_bot] at hc
  refine transposition_notMem_center ?_
  rwa [← hz, ← parameter.coe_centerToCentralizer_apply (center_eq_bot (by simp))
    range_section₃_le, ← hcu, hc, one_mul]

end TauCeti.Examples.WildEnhancementGroup
