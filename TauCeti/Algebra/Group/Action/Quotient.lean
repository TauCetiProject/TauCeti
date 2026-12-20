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
import TauCeti.Algebra.Exact.Basic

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
  let Dker : K →+ K := AddMonoidHom.restrict (M' := K.toAddSubmonoid)
    (N' := K.toAddSubmonoid) (f := D) hD.mapsTo
  -- The additive restriction changes only the subtype membership proofs, so its value is `D x`.
  have hDker_apply (x : K) : (Dker x : M) = D x := rfl
  have hDker : Function.Bijective Dker := by
    constructor
    · intro x y hxy
      apply Subtype.ext
      apply hD.injOn x.property y.property
      simpa only [hDker_apply] using congrArg (fun z : K ↦ (z : M)) hxy
    · intro y
      obtain ⟨x, hx, hxy⟩ := hD.surjOn y.property
      exact ⟨⟨x, hx⟩, Subtype.ext ((hDker_apply ⟨x, hx⟩).trans hxy)⟩
  have hleft : Function.Exact (0 : Unit →+ K) K.subtype := by
    rw [AddMonoidHom.exact_iff]
    simp
  have hmiddle : Function.Exact K.subtype F := F.exact_subtype_ker_map
  have hright : Function.Exact F (0 : N →+ Unit) := by
    rw [AddMonoidHom.exact_iff, AddMonoidHom.ker_zero, F.range_eq_top_of_surjective hf]
  -- Apply the additive five lemma to the two copies of the kernel-quotient exact sequence.
  rw [← hDfun]
  exact AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
    0 K.subtype F 0 0 K.subtype F 0 (AddMonoidHom.id Unit) Dker D E (AddMonoidHom.id Unit)
    (by ext; simp) (by ext x; exact hDker_apply x) hcomm (by ext)
    hleft hmiddle hright hleft hmiddle hright Function.surjective_id hDker hE
    Function.injective_id

end TauCeti
