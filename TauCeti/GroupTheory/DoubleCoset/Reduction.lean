/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.GroupTheory.QuotientGroup.Defs
public import TauCeti.GroupTheory.Torsion.Basic
public import TauCeti.RepresentationTheory.Induction.Mackey.Subgroup

/-!
# Reduction of double-coset stabilizers

Consider a class `Γ g K` in `Γ \ G / K`. In level coordinates its stabilizer is
`K ∩ g⁻¹ Γ g`. A local projection need not be faithful on the ambient group `G`:
faithfulness on `Γ` suffices to detect elements of this stabilizer. If the projection
on the stabilizer factors through an integral group, reduction from that group is faithful on
the stabilizer whenever the latter is torsion and the reduction kernel is torsion-free.
-/

public section

namespace TauCeti

variable {G A B C : Type*} [Group G] [MulOneClass A] [Group B] [MulOneClass C]
  {Γ K : Subgroup G} {g : G}

/-- Reduction is injective on a torsion double-coset stabilizer if the local projection `π` is
injective on `Γ`, its restriction to `K ∩ g⁻¹Γg` factors as `j ∘ ρ` through the integral group
`B`, and the kernel of the reduction `r` is torsion-free. -/
theorem injective_mackey_reduction_of_isMulTorsionFree_ker
    {π : G →* A} (hπ : Set.InjOn π Γ) {j : B →* A} {ρ : mackeySubgroup g⁻¹ Γ K →* B}
    (hρ : j.comp ρ = π.domRestrict (mackeySubgroup g⁻¹ Γ K))
    (r : B →* C) [IsMulTorsionFree r.ker] (hS : IsMulTorsion (mackeySubgroup g⁻¹ Γ K)) :
    Function.Injective (r.comp ρ) := by
  have hρπ (s : mackeySubgroup g⁻¹ Γ K) : j (ρ s) = π s := by
    simpa only [MonoidHom.comp_apply, MonoidHom.domRestrict_apply] using DFunLike.congr_fun hρ s
  have hinj : Function.Injective ρ := by
    intro s t hst
    have hs : g * s * g⁻¹ ∈ Γ := by simpa using (mem_mackeySubgroup_iff.mp s.property).2
    have ht : g * t * g⁻¹ ∈ Γ := by simpa using (mem_mackeySubgroup_iff.mp t.property).2
    have he : π (g * s * g⁻¹) = π (g * t * g⁻¹) := by
      simp only [map_mul, ← hρπ s, ← hρπ t, hst]
    exact Subtype.ext ((MulAut.conj g).injective (by
      simpa only [MulAut.conj_apply] using hπ hs ht he))
  -- The quotient map has the same fibers as `r` and has a group codomain.
  have : IsMulTorsionFree (QuotientGroup.mk' r.ker).ker := by
    rw [QuotientGroup.ker_mk']
    infer_instance
  have hq : Set.InjOn (QuotientGroup.mk' r.ker) ρ.range :=
    Set.injOn_iff_injective.mpr ((QuotientGroup.mk' r.ker).injective_domRestrict_of_isMulTorsion
      (IsMulTorsion.of_surjective ρ.rangeRestrict_surjective hS))
  intro s t hst
  have he : QuotientGroup.mk' r.ker (ρ s) = QuotientGroup.mk' r.ker (ρ t) := by
    simpa only [QuotientGroup.mk'_apply, QuotientGroup.eq_iff_div_mem, r.div_mem_ker_iff,
      MonoidHom.comp_apply] using hst
  exact hinj (hq ⟨s, rfl⟩ ⟨t, rfl⟩ he)

/-- If a reduction `r` of `K` is injective on the level-side stabilizer `K ∩ g⁻¹Γg`,
then any sublevel `J ≤ K` in its kernel has trivial stabilizer `Γ ∩ gJg⁻¹`. -/
theorem mackeySubgroup_eq_bot_of_le_ker {J : Subgroup G} (hle : J ≤ K) {r : K →* A}
    (hinj : Function.Injective (r.comp (mackeyToK g⁻¹ Γ K)))
    (hred : J.subgroupOf K ≤ r.ker) : mackeySubgroup g J Γ = ⊥ := by
  refine le_bot_iff.mp fun s hs ↦ Subgroup.mem_bot.mpr ?_
  obtain ⟨hsΓ, hsJ⟩ := mem_mackeySubgroup_iff.mp hs
  have hs' : g⁻¹ * s * g ∈ mackeySubgroup g⁻¹ Γ K :=
    mem_mackeySubgroup_iff.mpr ⟨hle hsJ, by simpa [mul_assoc] using hsΓ⟩
  let t : mackeySubgroup g⁻¹ Γ K := ⟨g⁻¹ * s * g, hs'⟩
  have ht : mackeyToK g⁻¹ Γ K t ∈ J.subgroupOf K := by
    simpa only [Subgroup.mem_subgroupOf, coe_mackeyToK_apply, t] using hsJ
  have he : t = 1 := hinj (by
    simpa only [MonoidHom.comp_apply, map_one] using MonoidHom.mem_ker.mp (hred ht))
  exact (MulAut.conj g⁻¹).injective (by simpa [t] using congrArg Subtype.val he)

/-- If the class has trivial stabilizer at a sublevel containing the reduction kernel, then
reduction is injective on the level-side stabilizer at the original level. -/
theorem injective_mackey_reduction_of_eq_bot {J : Subgroup G} {r : K →* A}
    (hred : r.ker ≤ J.subgroupOf K) (hfree : mackeySubgroup g J Γ = ⊥) :
    Function.Injective (r.comp (mackeyToK g⁻¹ Γ K)) := by
  rw [← MonoidHom.ker_eq_bot_iff]
  refine (Subgroup.eq_bot_iff_forall _).mpr fun t ht ↦ ?_
  rw [← MonoidHom.comap_ker] at ht
  have htJ : (t : G) ∈ J := by
    simpa only [Subgroup.mem_subgroupOf, coe_mackeyToK_apply] using
      hred (Subgroup.mem_comap.mp ht)
  let u : mackeySubgroup g⁻¹ Γ J :=
    ⟨t, mem_mackeySubgroup_iff.mpr ⟨htJ, (mem_mackeySubgroup_iff.mp t.property).2⟩⟩
  let e := mackeySubgroupInvEquiv Γ J g
  have he : e u = 1 := Subtype.ext (by
    simpa only [OneMemClass.coe_one] using (Subgroup.eq_bot_iff_forall _).mp hfree _ (e u).property)
  have hu : u = 1 := e.injective (he.trans (map_one e).symm)
  exact Subtype.ext (by simpa only [u, OneMemClass.coe_one] using congrArg Subtype.val hu)

/-- An injective homomorphism from the level-side stabilizer into a group gives divisibility
of `Nat.card` for the conjugate stabilizer in `Γ`. -/
theorem natCard_mackeySubgroup_dvd_of_injective {f : mackeySubgroup g⁻¹ Γ K →* B}
    (hf : Function.Injective f) : Nat.card (mackeySubgroup g K Γ) ∣ Nat.card B := by
  rw [← Nat.card_congr (mackeySubgroupInvEquiv Γ K g).toEquiv]
  exact Subgroup.card_dvd_of_injective f hf

end TauCeti
