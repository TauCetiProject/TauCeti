/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Submodule.Relation.Chains
public import Mathlib.LinearAlgebra.Quotient.Basic
import TauCeti.LinearAlgebra.Submodule.Quotient

/-!
# The regular part of a linear relation

For a linear relation C, the elements admitting a bi-infinite chain form C♯.
Inside C♯, the elements that reach zero in finitely many steps and those
reachable from zero in finitely many steps together generate C♭.
For modules over a ring, both projections of the restricted relation onto
C♯/C♭ are surjective with the same kernel. Thus C acts on this quotient by
a linear automorphism.

See W. Crawley-Boevey, *Classification of modules for infinite-dimensional
string algebras*, §4. Here a pair (x,y) in C sends x to y.
-/

public section

namespace Submodule

section Chains

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  (C : Submodule R (M × M))

/-- The submodule C♯ of elements with chains extending in both directions. -/
def relSharp : Submodule R M := C.relInfiniteChain ⊓ C.relInv.relInfiniteChain

/-- C♯ is the intersection of the submodules for the two infinite chain directions. -/
theorem relSharp_def : C.relSharp = C.relInfiniteChain ⊓ C.relInv.relInfiniteChain := by
  rfl

/-- The sum C♭ in C♯ of the submodule of elements that can reach zero in finitely
many steps and the submodule of those reachable from zero in finitely many steps. -/
def relFlat : Submodule R M :=
  (C.relInfiniteChain ⊓ C.relInv.relFiniteChain) ⊔ (C.relFiniteChain ⊓ C.relInv.relInfiniteChain)

/-- The meet and join formula for the two summands of C♭. -/
theorem relFlat_def : C.relFlat =
    (C.relInfiniteChain ⊓ C.relInv.relFiniteChain) ⊔
      (C.relFiniteChain ⊓ C.relInv.relInfiniteChain) := by
  rfl

/-- Membership in C♯ amounts to infinite chains in both directions. -/
@[simp]
theorem mem_relSharp {x : M} : x ∈ C.relSharp ↔
    x ∈ C.relInfiniteChain ∧ x ∈ C.relInv.relInfiniteChain := by
  rw [relSharp_def, mem_inf]

/-- An element of C♭ decomposes into an element of C♯ that reaches zero and
one reached from zero, each in finitely many steps. -/
theorem mem_relFlat {x : M} : x ∈ C.relFlat ↔
    ∃ a ∈ C.relInfiniteChain ⊓ C.relInv.relFiniteChain,
      ∃ b ∈ C.relFiniteChain ⊓ C.relInv.relInfiniteChain, a + b = x := by
  rw [relFlat_def, mem_sup]

/-- Reversing all chains preserves C♯. -/
@[simp]
theorem relSharp_relInv : C.relInv.relSharp = C.relSharp := by
  simp [relSharp_def, inf_comm]

/-- Reversing all chains interchanges the summands of C♭. -/
@[simp]
theorem relFlat_relInv : C.relInv.relFlat = C.relFlat := by
  simp [relFlat_def, inf_comm, sup_comm]

/-- C♭ is contained in C♯. -/
theorem relFlat_le_relSharp : C.relFlat ≤ C.relSharp := by
  rw [relFlat_def, relSharp_def]
  exact sup_le (inf_le_inf le_rfl C.relInv.relFiniteChain_le_relInfiniteChain)
    (inf_le_inf C.relFiniteChain_le_relInfiniteChain le_rfl)

/-- Every element of C♯ has a successor in C♯. -/
theorem exists_relSharp_succ {x : M} (hx : x ∈ C.relSharp) :
    ∃ y ∈ C.relSharp, (x, y) ∈ C := by
  obtain ⟨hx₁, hx₂⟩ := C.mem_relSharp.mp hx
  obtain ⟨y, hy, h⟩ := mem_relImage.mp (C.relInv.relImage_relInfiniteChain.ge hx₂)
  have hxy : (x, y) ∈ C := mem_relInv.mp h
  exact ⟨y, C.mem_relSharp.mpr
    ⟨C.relImage_relInfiniteChain.le (mem_relImage.mpr ⟨x, hx₁, hxy⟩), hy⟩, hxy⟩

/-- Every element of C♯ has a predecessor in C♯. -/
theorem exists_relSharp_pred {y : M} (hy : y ∈ C.relSharp) :
    ∃ x ∈ C.relSharp, (x, y) ∈ C := by
  simpa only [relSharp_relInv, mem_relInv, Prod.swap_prod_mk] using
    C.relInv.exists_relSharp_succ (C.relSharp_relInv.ge hy)

/-- The restriction of C to pairs of elements of C♯. -/
def relSharpRestrict : Submodule R (C.relSharp × C.relSharp) :=
  C.comap (C.relSharp.subtype.prodMap C.relSharp.subtype)

/-- A pair in C♯ belongs to the restriction exactly when its underlying pair belongs to C. -/
@[simp]
theorem mem_relSharpRestrict {x y : C.relSharp} :
    (x, y) ∈ C.relSharpRestrict ↔ (x.val, y.val) ∈ C := by
  simp only [relSharpRestrict, mem_comap, LinearMap.prodMap_apply, subtype_apply]

end Chains

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
  (C : Submodule R (M × M))

/-- An output of an input in C♭ lies in C♭ if the output has an infinite forward chain. -/
theorem mem_relFlat_of_step {x y : M} (hx : x ∈ C.relFlat) (hy : y ∈ C.relInv.relInfiniteChain)
    (h : (x, y) ∈ C) : y ∈ C.relFlat := by
  obtain ⟨a, ha, b, hb, rfl⟩ := C.mem_relFlat.mp hx
  obtain ⟨ha₁, ha₂⟩ := mem_inf.mp ha
  obtain ⟨u, hu, k⟩ := mem_relImage.mp (C.relInv.relImage_relFiniteChain.ge ha₂)
  have hau : (a, u) ∈ C := mem_relInv.mp k
  have hu' : u ∈ C.relInfiniteChain :=
    C.relImage_relInfiniteChain.le (mem_relImage.mpr ⟨a, ha₁, hau⟩)
  have hby : (b, y - u) ∈ C := by
    simpa using C.sub_mem h hau
  exact C.mem_relFlat.mpr ⟨u, mem_inf.mpr ⟨hu', hu⟩, y - u,
    mem_inf.mpr ⟨C.relImage_relFiniteChain.le (mem_relImage.mpr ⟨b, (mem_inf.mp hb).1, hby⟩),
      C.relInv.relInfiniteChain.sub_mem hy (C.relInv.relFiniteChain_le_relInfiniteChain hu)⟩,
    add_sub_cancel _ _⟩

/-- A step within C♯ preserves and reflects membership in C♭. -/
theorem mem_relFlat_iff_of_step {x y : M} (hx : x ∈ C.relInfiniteChain)
    (hy : y ∈ C.relInv.relInfiniteChain)
    (h : (x, y) ∈ C) : x ∈ C.relFlat ↔ y ∈ C.relFlat := by
  refine ⟨fun hx' ↦ C.mem_relFlat_of_step hx' hy h, fun hy' ↦ ?_⟩
  exact C.relFlat_relInv.le (C.relInv.mem_relFlat_of_step (C.relFlat_relInv.ge hy')
    (by rwa [relInv_relInv]) (mem_relInv.mpr h))

/-- The regular quotient C♯/C♭ of a linear relation. -/
abbrev RelRegular := C.relSharp ⧸ C.relFlat.submoduleOf C.relSharp

/-- The input projection of the restricted relation, modulo C♭. -/
def relRegularFst : C.relSharpRestrict →ₗ[R] C.RelRegular :=
  (C.relFlat.submoduleOf C.relSharp).mkQ.comp
    ((LinearMap.fst R _ _).comp C.relSharpRestrict.subtype)

/-- The output projection of the restricted relation, modulo C♭. -/
def relRegularSnd : C.relSharpRestrict →ₗ[R] C.RelRegular :=
  (C.relFlat.submoduleOf C.relSharp).mkQ.comp
    ((LinearMap.snd R _ _).comp C.relSharpRestrict.subtype)

/-- The input projection returns the class of the first component. -/
@[simp]
theorem relRegularFst_apply (p : C.relSharpRestrict) :
    C.relRegularFst p = Quotient.mk p.val.1 := by
  simp only [relRegularFst, LinearMap.comp_apply, subtype_apply, LinearMap.fst_apply, mkQ_apply]

/-- The output projection returns the class of the second component. -/
@[simp]
theorem relRegularSnd_apply (p : C.relSharpRestrict) :
    C.relRegularSnd p = Quotient.mk p.val.2 := by
  simp only [relRegularSnd, LinearMap.comp_apply, subtype_apply, LinearMap.snd_apply, mkQ_apply]

/-- Every class occurs as an input since every element of C♯ has a successor in C♯. -/
theorem relRegularFst_surjective : Function.Surjective C.relRegularFst := by
  intro z
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective _ z
  obtain ⟨y, hy, h⟩ := C.exists_relSharp_succ x.property
  exact ⟨⟨(x, ⟨y, hy⟩), C.mem_relSharpRestrict.mpr h⟩, C.relRegularFst_apply _⟩

/-- Every class occurs as an output since every element of C♯ has a predecessor in C♯. -/
theorem relRegularSnd_surjective : Function.Surjective C.relRegularSnd := by
  intro z
  obtain ⟨y, rfl⟩ := Quotient.mk_surjective _ z
  obtain ⟨x, hx, h⟩ := C.exists_relSharp_pred y.property
  exact ⟨⟨(⟨x, hx⟩, y), C.mem_relSharpRestrict.mpr h⟩, C.relRegularSnd_apply _⟩

/-- The two projections to C♯/C♭ have equal kernels since a step in C♯ preserves
and reflects membership in C♭. -/
theorem ker_relRegularFst_eq_ker_relRegularSnd :
    C.relRegularFst.ker = C.relRegularSnd.ker := by
  ext p
  simp only [LinearMap.mem_ker, relRegularFst_apply, relRegularSnd_apply,
    Quotient.mk_eq_zero, mem_submoduleOf]
  exact C.mem_relFlat_iff_of_step (C.mem_relSharp.mp p.val.1.property).1
    (C.mem_relSharp.mp p.val.2.property).2 (C.mem_relSharpRestrict.mp p.property)

/-- The automorphism induced by C on C♯/C♭, sending the class of each input
to the class of any related output in C♯. -/
noncomputable def relRegularEquiv : C.RelRegular ≃ₗ[R] C.RelRegular :=
  C.relRegularFst.equivOfSurjectiveOfKerEq C.relRegularSnd C.relRegularFst_surjective
    C.relRegularSnd_surjective C.ker_relRegularFst_eq_ker_relRegularSnd

/-- The automorphism carries the input projection to the output projection. -/
theorem relRegularEquiv_apply_relRegularFst (p : C.relSharpRestrict) :
    C.relRegularEquiv (C.relRegularFst p) = C.relRegularSnd p := by
  rw [relRegularEquiv, LinearMap.equivOfSurjectiveOfKerEq_apply]

/-- A related pair in C♯ computes the automorphism on representatives. -/
@[grind →]
theorem relRegularEquiv_apply_mk {x y : C.relSharp} (h : (x.val, y.val) ∈ C) :
    C.relRegularEquiv (Quotient.mk x) = Quotient.mk y := by
  simpa only [relRegularFst_apply, relRegularSnd_apply] using
    C.relRegularEquiv_apply_relRegularFst ⟨(x, y), C.mem_relSharpRestrict.mpr h⟩

/-- The inverse automorphism sends the output class back to the input class. -/
@[grind →]
theorem relRegularEquiv_symm_apply_mk {x y : C.relSharp} (h : (x.val, y.val) ∈ C) :
    C.relRegularEquiv.symm (Quotient.mk y) = Quotient.mk x :=
  C.relRegularEquiv.symm_apply_eq.mpr (C.relRegularEquiv_apply_mk h).symm

/-- The action on related pairs uniquely determines the automorphism. -/
theorem relRegularEquiv_unique (e : C.RelRegular ≃ₗ[R] C.RelRegular)
    (h : ∀ x y : C.relSharp, (x.val, y.val) ∈ C → e (Quotient.mk x) = Quotient.mk y) :
    e = C.relRegularEquiv := by
  ext z
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective _ z
  obtain ⟨y, hy, hxy⟩ := C.exists_relSharp_succ x.property
  exact (h x ⟨y, hy⟩ hxy).trans (C.relRegularEquiv_apply_mk (y := ⟨y, hy⟩) hxy).symm

/-- The quotient for the inverse relation identifies with the original quotient
by keeping the same representatives. -/
noncomputable def relInvRegularEquiv : C.relInv.RelRegular ≃ₗ[R] C.RelRegular :=
  Quotient.equiv _ _ (LinearEquiv.ofEq _ _ C.relSharp_relInv) (by
    rw [map_equiv_eq_comap_symm]
    ext x
    simp only [mem_comap, mem_submoduleOf, LinearEquiv.coe_toLinearMap,
      LinearEquiv.ofEq_symm, LinearEquiv.coe_ofEq_apply, relFlat_relInv])

/-- The canonical identification from the inverse relation's regular quotient
to the original quotient preserves the ambient vector of each representative. -/
@[simp]
theorem relInvRegularEquiv_apply_mk (x : C.relInv.relSharp) :
    C.relInvRegularEquiv (Quotient.mk x) =
      Quotient.mk (⟨x.val, C.relSharp_relInv.le x.property⟩ : C.relSharp) := by
  simp only [relInvRegularEquiv, Quotient.equiv_apply, mapQ_apply, LinearEquiv.coe_toLinearMap]
  exact congrArg Quotient.mk (Subtype.ext (LinearEquiv.coe_ofEq_apply _ x))

/-- The reverse identification also preserves the ambient vector of each representative. -/
@[simp]
theorem relInvRegularEquiv_symm_apply_mk (x : C.relSharp) :
    C.relInvRegularEquiv.symm (Quotient.mk x) =
      Quotient.mk (⟨x.val, C.relSharp_relInv.ge x.property⟩ : C.relInv.relSharp) := by
  apply C.relInvRegularEquiv.injective
  rw [LinearEquiv.apply_symm_apply, relInvRegularEquiv_apply_mk]

/-- Identifying the two regular quotients conjugates the action of the inverse
relation to the inverse of the original automorphism. -/
theorem conj_relRegularEquiv_relInv_eq_symm :
    C.relInvRegularEquiv.symm.trans (C.relInv.relRegularEquiv.trans C.relInvRegularEquiv) =
      C.relRegularEquiv.symm := by
  ext w
  obtain ⟨z, rfl⟩ := C.relInvRegularEquiv.surjective w
  rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, LinearEquiv.trans_apply]
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective _ z
  obtain ⟨y, hy, h⟩ := C.relInv.exists_relSharp_succ x.property
  rw [C.relInv.relRegularEquiv_apply_mk (y := ⟨y, hy⟩) h,
    relInvRegularEquiv_apply_mk, relInvRegularEquiv_apply_mk]
  exact (C.relRegularEquiv_symm_apply_mk (mem_relInv.mp h)).symm

end Submodule
