/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Torsion
public import TauCeti.RepresentationTheory.Induction.Mackey.Subgroup

/-!
# Reduction of double-coset stabilizers

Consider a class `Γ g K` in `Γ \ G / K`. In level coordinates its stabilizer is
`K ∩ g⁻¹ Γ g`. A local projection need not be faithful on the ambient group `G`:
faithfulness on `Γ` suffices to detect elements of this stabilizer. If the projection
on `K` factors through an integral group, reduction from that group is faithful on
the stabilizer whenever the latter is torsion and the reduction kernel is torsion-free.
-/

public section

namespace TauCeti

variable {G A B C : Type*} [Group G] [MulOneClass A] [Group B] [MulOneClass C]
  {Γ K : Subgroup G} {g : G}

/-- Reduction is injective on a torsion double-coset stabilizer if the local projection `π` is
injective on `Γ`, its restriction to `K` factors as `j ∘ ρ` through the integral group `B`, and
the kernel of the reduction `r` is torsion-free. The stabilizer is read inside the level `K`,
not inside `Γ`. -/
theorem injective_comp_mackeyToK_of_isMulTorsionFree_ker
    {π : G →* A} (hπ : Set.InjOn π Γ) {j : B →* A} {ρ : K →* B}
    (hρ : j.comp ρ = π.domRestrict K) (r : B →* C) [IsMulTorsionFree r.ker]
    (hS : IsMulTorsion (mackeySubgroup g⁻¹ Γ K)) :
    Function.Injective (r.comp (ρ.comp (mackeyToK g⁻¹ Γ K))) := by
  let f := ρ.comp (mackeyToK g⁻¹ Γ K)
  have hfπ (s : mackeySubgroup g⁻¹ Γ K) : j (f s) = π s := by
    simpa [f] using DFunLike.congr_fun hρ (mackeyToK g⁻¹ Γ K s)
  have hf : Function.Injective f := by
    intro s t hst
    have hs : g * s * g⁻¹ ∈ Γ := by simpa using (mem_mackeySubgroup_iff.mp s.property).2
    have ht : g * t * g⁻¹ ∈ Γ := by simpa using (mem_mackeySubgroup_iff.mp t.property).2
    have he : π (g * s * g⁻¹) = π (g * t * g⁻¹) := by
      simp only [map_mul, ← hfπ s, ← hfπ t, hst]
    exact Subtype.ext ((MulAut.conj g).injective (by
      simpa only [MulAut.conj_apply] using hπ hs ht he))
  refine (injective_iff_map_eq_one (r.comp f)).mpr fun s hs ↦ hf ?_
  have hker : f s ∈ r.ker := MonoidHom.mem_ker.mpr (by
    simpa only [MonoidHom.comp_apply] using hs)
  have hfin : IsOfFinOrder (⟨f s, hker⟩ : r.ker) :=
    Submonoid.isOfFinOrder_coe.mp (f.isOfFinOrder (hS s))
  simpa only [map_one, Subgroup.coe_one] using congrArg Subtype.val hfin.eq_one'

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

end TauCeti
