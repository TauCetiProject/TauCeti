/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.TitsSystem.Coxeter
public import TauCeti.GroupTheory.Coxeter.Parabolic.Commute
public import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Irreducibility of a folded Weyl group

In the Tits system of Steinberg fixed points, each simple reflection maps to the longest
Weyl element of the standard parabolic subgroup on an orbit of simple reflections. These
are the generators of the fixed Weyl group in `CoxeterSystem.fixedSubgroup_diagramAut`.

`TauCeti.TitsSystem.IsIrreducible.of_folding` transfers irreducibility through precisely this
identification of the simple reflections. It does not require the reflections in a single
orbit to commute, so it also applies to the middle pair of adjacent nodes in type `A₂ₙ`.
Only the orbit parabolic subgroups need to be finite, not the whole Weyl group.

For the description of the simple reflections in the twisted case, see R. Steinberg,
*Lectures on Chevalley Groups*, Chapter 11.
-/

public section

namespace TauCeti.TitsSystem

variable {G H : Type*} [Group G] [Group H] {T : TitsSystem G} {T' : TitsSystem H}

/-- **Irreducibility descends under folding.** Suppose a homomorphism of Weyl groups maps
the simple reflections of `T'` bijectively onto the longest elements of the finite standard
parabolic subgroups on the orbits of `σ` in `T`. If `T` is irreducible then so is `T'`. -/
theorem IsIrreducible.of_folding (hirr : T.IsIrreducible) (σ : Equiv.Perm T.simple)
    (hfin : ∀ i, Finite (T.coxeterSystem.parabolic {j | σ.SameCycle i j}))
    (f : T'.WeylGroup →* T.WeylGroup) (hinj : Set.InjOn f T'.simple)
    (himage : f '' T'.simple =
      {w | ∃ i, w ∈ T.coxeterSystem.parabolic {j | σ.SameCycle i j} ∧
        ∀ v ∈ T.coxeterSystem.parabolic {j | σ.SameCycle i j},
          T.coxeterSystem.length v ≤ T.coxeterSystem.length w}) :
    T'.IsIrreducible := by
  let O (i : T.simple) := {j | σ.SameCycle i j}
  let P (i : T.simple) := T.coxeterSystem.parabolic (O i)
  -- Associate to each node the simple reflection of its orbit.
  have hex (i : T.simple) : ∃ t : T'.simple, f t ∈ P i ∧
      ∀ v ∈ P i, T.coxeterSystem.length v ≤ T.coxeterSystem.length (f t) := by
    obtain ⟨w, hw, hmax⟩ := Set.exists_max_image (P i : Set T.WeylGroup) T.coxeterSystem.length
      (Set.finite_coe_iff.mp (hfin i)) ⟨1, one_mem _⟩
    obtain ⟨t, ht, rfl⟩ : w ∈ f '' T'.simple := himage.symm ▸ ⟨i, hw, hmax⟩
    exact ⟨⟨t, ht⟩, hw, hmax⟩
  choose p hp hmax using hex
  have heq (i : T.simple) (t : T'.simple) (ht : f t ∈ P i)
      (h : ∀ v ∈ P i, T.coxeterSystem.length v ≤ T.coxeterSystem.length (f t)) : p i = t :=
    Subtype.ext (hinj (p i).property t.property
      (T.coxeterSystem.eq_of_forall_length_le ht h (hp i) (hmax i)))
  have hsurj : Function.Surjective p := by
    intro t
    have ht := Set.mem_image_of_mem f t.property
    rw [himage] at ht
    obtain ⟨i, hi, h⟩ := ht
    exact ⟨i, heq i t hi h⟩
  -- A commuting cut of the folded diagram pulls back to a commuting cut of the original.
  refine T'.isIrreducible_iff.mpr fun J hJ ↦ ?_
  have hcut : ∀ i ∈ p ⁻¹' J, ∀ j ∉ p ⁻¹' J, (i : T.WeylGroup) * j = j * i := by
    intro i hi j hj
    have hd : Disjoint (O i) (O j) := by
      refine Set.disjoint_left.mpr fun k hik hjk ↦ ?_
      have hij : σ.SameCycle i j := hik.trans hjk.symm
      have he : O i = O j := Set.ext fun _ ↦
        ⟨fun h ↦ hij.symm.trans h, fun h ↦ hij.trans h⟩
      have hP : P i = P j := congrArg T.coxeterSystem.parabolic he
      have hpij := heq i (p j) (hP.symm ▸ hp j) (hP.symm ▸ hmax j)
      exact hj (Set.mem_preimage.mpr (hpij ▸ Set.mem_preimage.mp hi))
    have hc : Commute (p i : T'.WeylGroup) (p j) := hJ _ hi _ hj
    have hs := (T.coxeterSystem.commute_iff_of_forall_length_le hd (hp i) (hmax i)
      (hp j) (hmax j)).mp (hc.map f) i (Equiv.Perm.SameCycle.rfl) j (Equiv.Perm.SameCycle.rfl)
    simpa only [coxeterSystem_simple] using hs.eq
  rcases T.isIrreducible_iff.mp hirr _ hcut with h | h
  · exact Or.inl (hsurj.preimage_injective (h.trans Set.preimage_empty.symm))
  · exact Or.inr (hsurj.preimage_injective (h.trans Set.preimage_univ.symm))

end TauCeti.TitsSystem
