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
import Mathlib.Tactic.Abel
import TauCeti.Algebra.Exact.Basic
import TauCeti.Algebra.Group.Subgroup.Ker

/-!
# Inversion of the action difference on a quotient sequence

For an equivariant homomorphism of additive coefficient groups, the difference between the
action of an element and the identity is injective on the full group if it is injective on
both the kernel and target, by the additive four lemma. For a surjective homomorphism,
surjectivity on the target and containment of the kernel in the image of the difference
imply surjectivity on the full group.
-/

public section

namespace TauCeti

variable {G M N : Type*} [Monoid G] [AddCommGroup M] [AddCommGroup N]
  [DistribMulAction G M] [DistribMulAction G N]

/-- If the generator difference is injective on the kernel and target of an equivariant map,
it is injective on the full coefficient group. -/
theorem injective_smul_sub_of_quotient (g : G) (f : M →+[G] N)
    (hker : Set.InjOn (fun m : M ↦ g • m - m) (f.toAddMonoidHom.ker : Set M))
    (hN : Function.Injective fun n : N ↦ g • n - n) :
    Function.Injective fun m : M ↦ g • m - m := by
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
  have hD : Set.MapsTo D (K : Set M) (K : Set M) :=
    fun _ hx ↦ AddSubgroup.mem_comap.mp (AddMonoidHom.ker_le_comap_ker_of_comp_eq hcomm.symm hx)
  let Dker : K →+ K := AddMonoidHom.restrict (M' := K.toAddSubmonoid)
    (N' := K.toAddSubmonoid) (f := D) hD
  -- The additive restriction changes only the subtype membership proofs, so its value is `D x`.
  have hDker_apply (x : K) : (Dker x : M) = D x := rfl
  have hDker_eq : (Dker : K → K) = hD.restrict D (K : Set M) (K : Set M) := by
    funext x
    apply Subtype.ext
    rw [hDker_apply, Set.MapsTo.val_restrict_apply]
  have hcommKer : K.subtype.comp Dker = D.comp K.subtype := by
    ext x
    exact hDker_apply x
  have hmiddle : Function.Exact K.subtype F := F.exact_subtype_ker_map
  rw [← hDfun] at hker ⊢
  rw [← hEfun] at hN
  have hDker : Function.Injective Dker := by
    rwa [hDker_eq, hD.restrict_inj]
  have hleft : Function.Exact (0 : Unit →+ K) K.subtype := by
    rw [AddMonoidHom.exact_iff]
    simp
  exact AddMonoidHom.injective_of_surjective_of_injective_of_injective
    0 K.subtype F 0 K.subtype F (AddMonoidHom.id Unit) Dker D E
    (by ext; simp) hcommKer hcomm hleft hmiddle hleft Function.surjective_id hDker hN

/-- If the generator difference is surjective on the quotient of a surjective equivariant map
and its image contains the kernel, it is surjective on the full coefficient group. -/
theorem surjective_smul_sub_of_quotient (g : G) (f : M →+[G] N)
    (hf : Function.Surjective f)
    (hker : (f.toAddMonoidHom.ker : Set M) ⊆ Set.range (fun m : M ↦ g • m - m))
    (hN : Function.Surjective fun n : N ↦ g • n - n) :
    Function.Surjective fun m : M ↦ g • m - m := by
  intro x
  obtain ⟨n, hn⟩ := hN (f x)
  dsimp only at hn
  obtain ⟨m, hm⟩ := hf n
  have hfm : f (g • m) = g • f m := f.map_smul g m
  have hz : x - (g • m - m) ∈ f.toAddMonoidHom.ker := by
    rw [AddMonoidHom.mem_ker]
    -- Use the equivariant map for the equivariance rewrite. Its underlying function is the same
    -- as that of the additive projection used to define the kernel.
    change f (x - (g • m - m)) = 0
    rw [map_sub, map_sub, hfm, hm, hn, sub_self]
  obtain ⟨y, hy⟩ := hker hz
  dsimp only at hy
  refine ⟨m + y, ?_⟩
  calc
    g • (m + y) - (m + y) = (g • m - m) + (g • y - y) := by rw [smul_add]; abel
    _ = x := by rw [hy]; abel

/-- If the generator difference is bijective on the quotient and the kernel of a
surjective equivariant map, it is bijective on the full coefficient group. -/
theorem bijective_smul_sub_of_quotient (g : G) (f : M →+[G] N)
    (hf : Function.Surjective f)
    (hker : Set.BijOn (fun m : M ↦ g • m - m)
      (f.toAddMonoidHom.ker : Set M) (f.toAddMonoidHom.ker : Set M))
    (hN : Function.Bijective fun n : N ↦ g • n - n) :
    Function.Bijective fun m : M ↦ g • m - m :=
  ⟨injective_smul_sub_of_quotient g f hker.injOn hN.1,
    surjective_smul_sub_of_quotient g f hf hker.surjOn.subset_range hN.2⟩

end TauCeti
