/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Submodule.Relation.Chains
public import TauCeti.LinearAlgebra.Submodule.Section.Basic
import TauCeti.Algebra.Module.Submodule.Quotient.Basic
import TauCeti.LinearAlgebra.Submodule.Quotient

/-!
# The regular part of a linear relation

For a linear relation C, the elements admitting a bi-infinite chain form C♯.
Inside C♯, the elements that reach zero in finitely many steps and those
reachable from zero in finitely many steps together generate C♭.
For modules over a ring, both projections of the restricted relation onto
C♯/C♭ are surjective with the same kernel. Thus C acts on this quotient by
a linear automorphism.

More generally, if C is the composite of A and B, restricting A to the chain
spaces of the two cyclic orders gives a linear equivalence of their regular
quotients. The automorphism is the case in which B is the identity graph.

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

/-- The section of the regular quotient, with endpoints C♭ and C♯. -/
def relRegularSection : Section R M :=
  ⟨⟨C.relFlat, C.relSharp⟩, C.relFlat_le_relSharp⟩

@[simp]
theorem relRegularSection_fst : C.relRegularSection.fst = C.relFlat := (rfl)

@[simp]
theorem relRegularSection_snd : C.relRegularSection.snd = C.relSharp := (rfl)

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

variable {N : Type*} [AddCommMonoid N] [Module R N]
  (A : Submodule R (M × N)) (B : Submodule R (N × M))

/-- The middle point of a composite step on a bi-infinite chain belongs to the
bi-infinite chain space of the shifted composite. -/
theorem mem_relSharp_relComp_of_steps {x z : M} {y : N}
    (hx : x ∈ (A.relComp B).relInfiniteChain) (hz : z ∈ (A.relComp B).relInv.relInfiniteChain)
    (hxy : (x, y) ∈ A) (hyz : (y, z) ∈ B) : y ∈ (B.relComp A).relSharp := by
  rw [mem_relSharp, relInv_relComp, ← relImage_relInfiniteChain_relComp,
    ← B.relInv.relImage_relInfiniteChain_relComp]
  rw [relInv_relComp] at hz
  exact ⟨mem_relImage.mpr ⟨x, hx, hxy⟩, mem_relImage.mpr ⟨z, hz, mem_relInv.mpr hyz⟩⟩

/-- Every bi-infinite chain point has a successor across the cut. -/
theorem exists_relSharp_shift_succ {x : M} (hx : x ∈ (A.relComp B).relSharp) :
    ∃ y ∈ (B.relComp A).relSharp, (x, y) ∈ A := by
  obtain ⟨z, hz, h⟩ := (A.relComp B).exists_relSharp_succ hx
  obtain ⟨y, hxy, hyz⟩ := mem_relComp.mp h
  exact ⟨y, A.mem_relSharp_relComp_of_steps B ((mem_relSharp _).mp hx).1
    ((mem_relSharp _).mp hz).2 hxy hyz, hxy⟩

/-- Every bi-infinite chain point has a predecessor across the cut. -/
theorem exists_relSharp_shift_pred {y : N} (hy : y ∈ (B.relComp A).relSharp) :
    ∃ x ∈ (A.relComp B).relSharp, (x, y) ∈ A := by
  obtain ⟨z, hz, h⟩ := (B.relComp A).exists_relSharp_pred hy
  obtain ⟨x, hzx, hxy⟩ := mem_relComp.mp h
  exact ⟨x, B.mem_relSharp_relComp_of_steps A ((mem_relSharp _).mp hz).1
    ((mem_relSharp _).mp hy).2 hzx hxy, hxy⟩

/-- Restrict A to the bi-infinite chain spaces of the two composites. -/
def relSharpRestrict :
    Submodule R ((A.relComp B).relSharp × (B.relComp A).relSharp) :=
  A.comap ((A.relComp B).relSharp.subtype.prodMap (B.relComp A).relSharp.subtype)

/-- A pair of chain points is in the restriction exactly when its underlying pair is in A. -/
@[simp]
theorem mem_relSharpRestrict {x : (A.relComp B).relSharp} {y : (B.relComp A).relSharp} :
    (x, y) ∈ A.relSharpRestrict B ↔ (x.val, y.val) ∈ A := by
  simp only [relSharpRestrict, mem_comap, LinearMap.prodMap_apply, subtype_apply]

end Chains

section Shift

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] (A : Submodule R (M × N)) (B : Submodule R (N × M))

/-- A step across the cut preserves the denominator if its output has an infinite
forward chain. -/
theorem mem_relFlat_of_shift {x : M} {y : N} (hx : x ∈ (A.relComp B).relFlat)
    (hy : y ∈ (B.relComp A).relInv.relInfiniteChain) (h : (x, y) ∈ A) :
    y ∈ (B.relComp A).relFlat := by
  obtain ⟨a, ha, b, hb, rfl⟩ := (A.relComp B).mem_relFlat.mp hx
  obtain ⟨ha₁, ha₂⟩ := mem_inf.mp ha
  rw [relInv_relComp, ← A.relInv.relImage_relFiniteChain_relComp] at ha₂
  obtain ⟨u, hu, hau⟩ := mem_relImage.mp ha₂
  have hau' : (a, u) ∈ A := mem_relInv.mp hau
  have hby : (b, y - u) ∈ A := by simpa using A.sub_mem h hau'
  rw [← relInv_relComp] at hu
  refine (B.relComp A).mem_relFlat.mpr ⟨u, mem_inf.mpr ⟨?_, hu⟩, y - u,
    mem_inf.mpr ⟨?_, (B.relComp A).relInv.relInfiniteChain.sub_mem hy
      ((B.relComp A).relInv.relFiniteChain_le_relInfiniteChain hu)⟩, add_sub_cancel _ _⟩
  · rw [← relImage_relInfiniteChain_relComp]
    exact mem_relImage.mpr ⟨a, ha₁, hau'⟩
  · rw [← relImage_relFiniteChain_relComp]
    exact mem_relImage.mpr ⟨b, (mem_inf.mp hb).1, hby⟩

/-- A backward step across the cut preserves the denominator if its input
has an infinite backward chain. -/
theorem mem_relFlat_of_reverse_shift {x : M} {y : N} (hx : x ∈ (A.relComp B).relInfiniteChain)
    (hy : y ∈ (B.relComp A).relFlat) (h : (x, y) ∈ A) :
    x ∈ (A.relComp B).relFlat := by
  rw [← relFlat_relInv, relInv_relComp] at hy ⊢
  rw [← relInv_relInv (A.relComp B), relInv_relComp] at hx
  exact A.relInv.mem_relFlat_of_shift B.relInv hy hx (mem_relInv.mpr h)

/-- On bi-infinite chains, a step across the cut detects the denominator in both directions. -/
theorem mem_relFlat_iff_of_shift {x : M} {y : N} (hx : x ∈ (A.relComp B).relInfiniteChain)
    (hy : y ∈ (B.relComp A).relInv.relInfiniteChain) (h : (x, y) ∈ A) :
    x ∈ (A.relComp B).relFlat ↔ y ∈ (B.relComp A).relFlat :=
  ⟨fun hx' ↦ A.mem_relFlat_of_shift B hx' hy h,
    fun hy' ↦ A.mem_relFlat_of_reverse_shift B hx hy' h⟩

end Shift

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
  (C : Submodule R (M × M))

/-- An output of an input in C♭ lies in C♭ if the output has an infinite forward chain. -/
theorem mem_relFlat_of_step {x y : M} (hx : x ∈ C.relFlat) (hy : y ∈ C.relInv.relInfiniteChain)
    (h : (x, y) ∈ C) : y ∈ C.relFlat := by
  simpa only [graph_id_relComp] using C.mem_relFlat_of_shift LinearMap.id.graph
    (by rwa [relComp_graph_id]) (by rwa [graph_id_relComp]) h

/-- A step within C♯ preserves and reflects membership in C♭. -/
theorem mem_relFlat_iff_of_step {x y : M} (hx : x ∈ C.relInfiniteChain)
    (hy : y ∈ C.relInv.relInfiniteChain)
    (h : (x, y) ∈ C) : x ∈ C.relFlat ↔ y ∈ C.relFlat := by
  simpa only [relComp_graph_id, graph_id_relComp] using
    C.mem_relFlat_iff_of_shift LinearMap.id.graph
      (by rwa [relComp_graph_id]) (by rwa [graph_id_relComp]) h

-- Explicit endpoints let the representative simp lemmas match the existing quotient notation.
/-- The regular quotient C♯/C♭ of a linear relation, the factor of `relRegularSection`. -/
abbrev RelRegular := C.relSharp ⧸ C.relFlat.submoduleOf C.relSharp

/-- The factor of the regular section identifies canonically with the regular quotient. -/
noncomputable def relRegularSectionFactorEquiv :
    C.relRegularSection.Factor ≃ₗ[R] C.RelRegular :=
  subquotientEquivOfEq _ _ _ _ C.relRegularSection_fst C.relRegularSection_snd

/-- Passing to the regular quotient preserves the ambient representative. -/
@[simp]
theorem relRegularSectionFactorEquiv_apply_mk (x : C.relRegularSection.snd) :
    C.relRegularSectionFactorEquiv (Quotient.mk x) =
      Quotient.mk (⟨x.val, C.relRegularSection_snd.le x.property⟩ : C.relSharp) := by
  exact subquotientEquivOfEq_mk _ _ _ _ C.relRegularSection_fst C.relRegularSection_snd x

/-- Passing back to the section factor preserves the ambient representative. -/
@[simp]
theorem relRegularSectionFactorEquiv_symm_apply_mk (x : C.relSharp) :
    C.relRegularSectionFactorEquiv.symm (Quotient.mk x) =
      Quotient.mk (⟨x.val, C.relRegularSection_snd.ge x.property⟩ : C.relRegularSection.snd) := by
  exact subquotientEquivOfEq_symm_mk _ _ _ _ C.relRegularSection_fst C.relRegularSection_snd x

/-- Transport regular quotients along equality of relations, for example when
reassociating a composite. Representatives keep the same ambient value. -/
noncomputable def relRegularCongr {C D : Submodule R (M × M)} (h : C = D) :
    C.RelRegular ≃ₗ[R] D.RelRegular :=
  subquotientEquivOfEq _ _ _ _ (congrArg relFlat h) (congrArg relSharp h)

/-- Transport does not change the ambient representative. -/
@[simp]
theorem relRegularCongr_apply_mk {C D : Submodule R (M × M)} (h : C = D) (x : C.relSharp) :
    relRegularCongr h (Quotient.mk x) =
      Quotient.mk (⟨x.val, (congrArg relSharp h).le x.property⟩ : D.relSharp) := by
  exact subquotientEquivOfEq_mk _ _ _ _ (congrArg relFlat h) (congrArg relSharp h) x

/-- Transport along reflexivity is the identity. -/
@[simp]
theorem relRegularCongr_refl (C : Submodule R (M × M)) :
    relRegularCongr (rfl : C = C) = LinearEquiv.refl R C.RelRegular := by
  ext z
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective _ z
  rw [relRegularCongr_apply_mk, LinearEquiv.refl_apply]

/-- Reversing the equality reverses the transport. -/
@[simp]
theorem relRegularCongr_symm {C D : Submodule R (M × M)} (h : C = D) :
    (relRegularCongr h).symm = relRegularCongr h.symm := by
  ext z
  obtain ⟨y, rfl⟩ := Quotient.mk_surjective _ z
  apply (relRegularCongr h).injective
  rw [LinearEquiv.apply_symm_apply, relRegularCongr_apply_mk, relRegularCongr_apply_mk]

/-- Transport along consecutive equalities agrees with transport along their composite. -/
@[simp]
theorem relRegularCongr_trans {C D E : Submodule R (M × M)} (h : C = D) (h' : D = E) :
    (relRegularCongr h).trans (relRegularCongr h') = relRegularCongr (h.trans h') := by
  ext z
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective _ z
  rw [LinearEquiv.trans_apply, relRegularCongr_apply_mk, relRegularCongr_apply_mk,
    relRegularCongr_apply_mk]

section Shift

variable {N : Type*} [AddCommGroup N] [Module R N]
  (A : Submodule R (M × N)) (B : Submodule R (N × M))

/-- The input projection onto the regular quotient before moving the cut past A. -/
def relRegularFst : A.relSharpRestrict B →ₗ[R] (A.relComp B).RelRegular :=
  ((A.relComp B).relFlat.submoduleOf (A.relComp B).relSharp).mkQ.comp
    ((LinearMap.fst R _ _).comp (A.relSharpRestrict B).subtype)

/-- The output projection onto the regular quotient after moving the cut past A. -/
def relRegularSnd : A.relSharpRestrict B →ₗ[R] (B.relComp A).RelRegular :=
  ((B.relComp A).relFlat.submoduleOf (B.relComp A).relSharp).mkQ.comp
    ((LinearMap.snd R _ _).comp (A.relSharpRestrict B).subtype)

/-- The input projection returns the class of the first component. -/
@[simp]
theorem relRegularFst_apply (p : A.relSharpRestrict B) :
    A.relRegularFst B p = Quotient.mk p.val.1 := by
  simp only [relRegularFst, LinearMap.comp_apply, subtype_apply, LinearMap.fst_apply, mkQ_apply]

/-- The output projection returns the class of the second component. -/
@[simp]
theorem relRegularSnd_apply (p : A.relSharpRestrict B) :
    A.relRegularSnd B p = Quotient.mk p.val.2 := by
  simp only [relRegularSnd, LinearMap.comp_apply, subtype_apply, LinearMap.snd_apply, mkQ_apply]

/-- Every class occurs as an input by taking a successor across the cut. -/
theorem relRegularFst_surjective : Function.Surjective (A.relRegularFst B) := by
  intro z
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective _ z
  obtain ⟨y, hy, h⟩ := A.exists_relSharp_shift_succ B x.property
  exact ⟨⟨(x, ⟨y, hy⟩), (A.mem_relSharpRestrict B).mpr h⟩, A.relRegularFst_apply B _⟩

/-- Every class occurs as an output by taking a predecessor across the cut. -/
theorem relRegularSnd_surjective : Function.Surjective (A.relRegularSnd B) := by
  intro z
  obtain ⟨y, rfl⟩ := Quotient.mk_surjective _ z
  obtain ⟨x, hx, h⟩ := A.exists_relSharp_shift_pred B y.property
  exact ⟨⟨(⟨x, hx⟩, y), (A.mem_relSharpRestrict B).mpr h⟩, A.relRegularSnd_apply B _⟩

/-- The projections have equal kernels since the step detects the denominator. -/
theorem ker_relRegularFst_eq_ker_relRegularSnd :
    (A.relRegularFst B).ker = (A.relRegularSnd B).ker := by
  ext p
  simp only [LinearMap.mem_ker, relRegularFst_apply, relRegularSnd_apply,
    Quotient.mk_eq_zero, mem_submoduleOf]
  exact A.mem_relFlat_iff_of_shift B ((mem_relSharp _).mp p.val.1.property).1
    ((mem_relSharp _).mp p.val.2.property).2 ((A.mem_relSharpRestrict B).mp p.property)

/-- Shift the cut past A by sending a chain point to its next point modulo the
denominator. The reverse equivalence traverses A backwards. -/
noncomputable def relRegularShift :
    (A.relComp B).RelRegular ≃ₗ[R] (B.relComp A).RelRegular :=
  (A.relRegularFst B).equivOfSurjectiveOfKerEq (A.relRegularSnd B)
    (A.relRegularFst_surjective B) (A.relRegularSnd_surjective B)
    (A.ker_relRegularFst_eq_ker_relRegularSnd B)

/-- The shift carries the input projection to the output projection. -/
theorem relRegularShift_apply_relRegularFst (p : A.relSharpRestrict B) :
    A.relRegularShift B (A.relRegularFst B p) = A.relRegularSnd B p := by
  rw [relRegularShift, LinearMap.equivOfSurjectiveOfKerEq_apply]

/-- Any step in A between bi-infinite chain points computes the shift. -/
@[grind →]
theorem relRegularShift_apply_mk {x : (A.relComp B).relSharp} {y : (B.relComp A).relSharp}
    (h : (x.val, y.val) ∈ A) :
    A.relRegularShift B (Quotient.mk x) = Quotient.mk y := by
  simpa only [relRegularFst_apply, relRegularSnd_apply] using
    A.relRegularShift_apply_relRegularFst B ⟨(x, y), (A.mem_relSharpRestrict B).mpr h⟩

/-- A backward step in A computes the inverse shift. -/
@[grind →]
theorem relRegularShift_symm_apply_mk {x : (A.relComp B).relSharp} {y : (B.relComp A).relSharp}
    (h : (x.val, y.val) ∈ A) :
    (A.relRegularShift B).symm (Quotient.mk y) = Quotient.mk x :=
  (A.relRegularShift B).symm_apply_eq.mpr (A.relRegularShift_apply_mk B h).symm

/-- The action on steps between bi-infinite chain points determines the shift. -/
theorem relRegularShift_unique
    (e : (A.relComp B).RelRegular ≃ₗ[R] (B.relComp A).RelRegular)
    (h : ∀ (x : (A.relComp B).relSharp) (y : (B.relComp A).relSharp),
      (x.val, y.val) ∈ A → e (Quotient.mk x) = Quotient.mk y) :
    e = A.relRegularShift B := by
  ext z
  obtain ⟨p, rfl⟩ := A.relRegularFst_surjective B z
  rw [relRegularShift_apply_relRegularFst, relRegularFst_apply, relRegularSnd_apply]
  exact h _ _ ((A.mem_relSharpRestrict B).mp p.property)

end Shift

/-- The automorphism induced by C on C♯/C♭ is the shift past C with the
identity graph as the remaining piece. -/
noncomputable def relRegularEquiv : C.RelRegular ≃ₗ[R] C.RelRegular :=
  (relRegularCongr C.relComp_graph_id.symm).trans
    ((C.relRegularShift LinearMap.id.graph).trans (relRegularCongr C.graph_id_relComp))

/-- A related pair in C♯ computes the automorphism on representatives. -/
@[grind →]
theorem relRegularEquiv_apply_mk {x y : C.relSharp} (h : (x.val, y.val) ∈ C) :
    C.relRegularEquiv (Quotient.mk x) = Quotient.mk y := by
  rw [relRegularEquiv, LinearEquiv.trans_apply, relRegularCongr_apply_mk,
    LinearEquiv.trans_apply, C.relRegularShift_apply_mk _
      (y := ⟨y.val, by rw [graph_id_relComp]; exact y.property⟩) h,
    relRegularCongr_apply_mk]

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
  subquotientEquivOfEq _ _ _ _ C.relFlat_relInv C.relSharp_relInv

/-- The canonical identification from the inverse relation's regular quotient
to the original quotient preserves the ambient vector of each representative. -/
@[simp]
theorem relInvRegularEquiv_apply_mk (x : C.relInv.relSharp) :
    C.relInvRegularEquiv (Quotient.mk x) =
      Quotient.mk (⟨x.val, C.relSharp_relInv.le x.property⟩ : C.relSharp) := by
  exact subquotientEquivOfEq_mk _ _ _ _ C.relFlat_relInv C.relSharp_relInv x

/-- The reverse identification also preserves the ambient vector of each representative. -/
@[simp]
theorem relInvRegularEquiv_symm_apply_mk (x : C.relSharp) :
    C.relInvRegularEquiv.symm (Quotient.mk x) =
      Quotient.mk (⟨x.val, C.relSharp_relInv.ge x.property⟩ : C.relInv.relSharp) := by
  exact subquotientEquivOfEq_symm_mk _ _ _ _ C.relFlat_relInv C.relSharp_relInv x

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
