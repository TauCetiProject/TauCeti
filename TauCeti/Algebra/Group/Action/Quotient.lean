/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Data.Set.Function
public import Mathlib.GroupTheory.GroupAction.Hom
import Mathlib.Algebra.FiveLemma

/-!
# Inversion of the action difference on a quotient sequence

For an equivariant surjective homomorphism of additive coefficient groups, the difference
between the action of an element and the identity is bijective on the full group if it is
bijective on both the kernel and quotient. This is the additive five lemma for the short
exact sequence obtained from the quotient map.
-/

public section

namespace TauCeti

variable {G M N : Type*} [Monoid G] [AddCommGroup M] [AddCommGroup N]
  [DistribMulAction G M] [DistribMulAction G N]

/-- If the generator difference is bijective on the quotient and the kernel of a
surjective equivariant map, it is bijective on the full coefficient group. -/
theorem bijective_smul_sub_of_quotient (g : G) (f : M →+[G] N)
    (hf : Function.Surjective f)
    (hker : Set.BijOn (fun m : M ↦ g • m - m)
      (f.toAddMonoidHom.ker : Set M) (f.toAddMonoidHom.ker : Set M))
    (hN : Function.Bijective fun n : N ↦ g • n - n) :
    Function.Bijective fun m : M ↦ g • m - m := by
  let F := f.toAddMonoidHom
  let K := F.ker
  let D : M →+ M := DistribSMul.toAddMonoidHom M g - AddMonoidHom.id M
  let E : N →+ N := DistribSMul.toAddMonoidHom N g - AddMonoidHom.id N
  have hcomm : F.comp D = E.comp F := by
    ext x
    simp [F, D, E]
  have hDfun : (D : M → M) = fun m ↦ g • m - m := by
    funext x
    simp [D]
  have hEfun : (E : N → N) = fun n ↦ g • n - n := by
    funext x
    simp [E]
  have hD : Set.BijOn D (K : Set M) (K : Set M) := by
    simpa only [hDfun] using hker
  have hE : Function.Bijective E := by
    simpa only [hEfun] using hN
  let Dker : K →+ K := (D.domRestrict K).codRestrict K fun x ↦ by
    simpa only [AddMonoidHom.domRestrict_apply, SetLike.mem_coe] using hD.mapsTo x.property
  have hDker : Function.Bijective Dker := by
    have he : (⇑Dker : K → K) = hD.mapsTo.restrict D (K : Set M) (K : Set M) := by
      funext x
      apply Subtype.ext
      simp only [Dker, AddMonoidHom.codRestrict_apply, AddMonoidHom.domRestrict_apply,
        Set.MapsTo.val_restrict_apply]
    rw [he]
    exact hD.bijective
  have hleft : Function.Exact (0 : Unit →+ K) K.subtype := by
    intro x
    simp [Set.mem_range, eq_comm]
  have hmiddle : Function.Exact K.subtype F := by
    intro x
    exact ⟨fun hx ↦ ⟨⟨x, AddMonoidHom.mem_ker.mpr hx⟩, rfl⟩,
      fun ⟨y, hy⟩ ↦ hy ▸ AddMonoidHom.mem_ker.mp y.property⟩
  have hright : Function.Exact F (0 : N →+ Unit) := by
    intro n
    simp only [AddMonoidHom.zero_apply, Set.mem_range, true_iff]
    exact hf n
  -- Apply the additive five lemma to the two copies of the kernel-quotient exact sequence.
  rw [← hDfun]
  exact AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
    0 K.subtype F 0 0 K.subtype F 0 (AddMonoidHom.id Unit) Dker D E (AddMonoidHom.id Unit)
    (by ext; simp) (by ext; simp [Dker]) hcomm (by ext)
    hleft hmiddle hright hleft hmiddle hright Function.surjective_id hDker hE
    Function.injective_id

end TauCeti
