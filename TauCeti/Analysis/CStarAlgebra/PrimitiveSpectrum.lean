/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Order.HullKernel
public import TauCeti.Analysis.CStarAlgebra.Quotient
public import TauCeti.Topology.Algebra.Ring.TwoSidedIdeal.Closed
public import TauCeti.Analysis.CStarAlgebra.Ideal.Primitive
import TauCeti.Algebra.Star.Subalgebra
import TauCeti.Analysis.CStarAlgebra.Representation.Irreducible.Ideal

/-!
# The primitive spectrum of a C⋆-algebra

A two-sided ideal of a C⋆-algebra `A` is *primitive* when it is the kernel of an irreducible
representation of `A` on a Hilbert space. The primitive spectrum `Prim(A)` is the set of primitive
ideals with the hull–kernel topology: its closed sets are the sets of primitive ideals containing a
given two-sided ideal. The definition uses Hilbert spaces in the universe of `A`. By
`NonUnitalStarAlgHom.IsIrreducible.exists_linearIsometryEquiv`, every irreducible representation
is unitarily equivalent to one on such a space and has the same kernel.

Primitive ideals and their primeness come from `TauCeti.Analysis.CStarAlgebra.Ideal.Primitive`.

For every closed two-sided ideal `J`, the quotient and ideal spectra identify with
complementary closed and open subsets of the spectrum of `A`.

## Main declarations

* `TauCeti.CStarAlgebra.Prim`: the primitive spectrum with the hull–kernel topology.
* `TauCeti.CStarAlgebra.Prim.hull` and `TauCeti.CStarAlgebra.Prim.kernel`: the primitive ideals
  containing a closed ideal, and the intersection of a set of primitive ideals, forming an
  order-reversing Galois connection (`TauCeti.CStarAlgebra.Prim.gc`), with their values on the
  lattice operations of closed ideals (`TauCeti.CStarAlgebra.Prim.hull_inf` uses primeness).
* `TauCeti.CStarAlgebra.Prim.isClosed_iff_closedIdeal`: the closed sets are the hulls.
* `TauCeti.CStarAlgebra.Prim.closure_eq`: the closure of a set is the hull of its kernel, and
  `TauCeti.CStarAlgebra.Prim.closure_singleton` describes the closure of a point.
* `TauCeti.CStarAlgebra.Prim.homeomorphOfOrderIso`: an order isomorphism of the lattices of closed
  ideals that preserves primitivity induces a homeomorphism of primitive spectra.
* `TauCeti.CStarAlgebra.Prim.quotientHomeomorph`: `Prim(A/J)` is the hull of `J`.
* `TauCeti.CStarAlgebra.Prim.idealHomeomorph`: `Prim(J)` is the complement of the hull of `J`.

## References

* Bruce Blackadar, *Operator Algebras*, II.6.5.
-/

public section

universe u v

namespace TauCeti.CStarAlgebra

variable {A : Type u} [NonUnitalCStarAlgebra A]

variable (A) in
/-- The **primitive spectrum** `Prim(A)` of a C⋆-algebra: its primitive ideals, with the
hull–kernel topology. -/
structure Prim where
  /-- The underlying two-sided ideal. -/
  asTwoSidedIdeal : TwoSidedIdeal A
  /-- The ideal is primitive. -/
  isPrimitive : IsPrimitive asTwoSidedIdeal

namespace Prim

@[ext]
theorem ext {p q : Prim A} (h : p.asTwoSidedIdeal = q.asTwoSidedIdeal) : p = q := by
  cases p
  cases q
  cases h
  rfl

/-- A primitive ideal as a closed ideal. -/
def toClosedIdeal (p : Prim A) : ClosedIdeal A := ⟨p.asTwoSidedIdeal, p.isPrimitive.isClosed⟩

@[simp]
theorem val_toClosedIdeal (p : Prim A) : p.toClosedIdeal.val = p.asTwoSidedIdeal := (rfl)

@[simp]
theorem le_toClosedIdeal_iff {I : ClosedIdeal A} {p : Prim A} :
    I ≤ p.toClosedIdeal ↔ I.val ≤ p.asTwoSidedIdeal := Iff.rfl

/-- The **hull** of a closed ideal `I`: the primitive ideals containing `I`. -/
def hull (I : ClosedIdeal A) : Set (Prim A) := {p | I ≤ p.toClosedIdeal}

@[simp]
theorem mem_hull {I : ClosedIdeal A} {p : Prim A} : p ∈ hull I ↔ I ≤ p.toClosedIdeal := Iff.rfl

/-- The **kernel** of a set of primitive ideals: their intersection, as a closed ideal. -/
def kernel (s : Set (Prim A)) : ClosedIdeal A := sInf (toClosedIdeal '' s)

@[simp]
theorem val_kernel (s : Set (Prim A)) : (kernel s).val = sInf (asTwoSidedIdeal '' s) := by
  simp only [kernel, ClosedIdeal.val_sInf, Set.image_image, val_toClosedIdeal]

/-- Hull and kernel reverse inclusion. -/
theorem subset_hull_iff_le_kernel {s : Set (Prim A)} {I : ClosedIdeal A} :
    s ⊆ hull I ↔ I ≤ kernel s := by
  simp only [Set.subset_def, mem_hull, le_toClosedIdeal_iff]
  rw [← Subtype.coe_le_coe, val_kernel, le_sInf_iff, Set.forall_mem_image]

/-- The order-reversing hull–kernel Galois connection. -/
theorem gc : GaloisConnection (fun I : ClosedIdeal A ↦ OrderDual.toDual (hull I))
    (fun s ↦ kernel (OrderDual.ofDual s)) :=
  fun _ _ ↦ subset_hull_iff_le_kernel

@[simp]
theorem hull_bot : hull (⊥ : ClosedIdeal A) = Set.univ :=
  Set.eq_univ_of_forall fun p ↦ by
    rw [mem_hull, le_toClosedIdeal_iff, ClosedIdeal.val_bot]
    exact bot_le

/-- No primitive ideal contains the whole algebra. -/
@[simp]
theorem hull_top : hull (⊤ : ClosedIdeal A) = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun p hp ↦ p.isPrimitive.infPrime.ne_top ?_
  rwa [mem_hull, le_toClosedIdeal_iff, ClosedIdeal.val_top, top_le_iff] at hp

theorem hull_sup (I J : ClosedIdeal A) : hull (I ⊔ J) = hull I ∩ hull J := by
  ext p
  simp only [mem_hull, Set.mem_inter_iff]
  exact sup_le_iff

theorem hull_iSup {ι : Sort*} (I : ι → ClosedIdeal A) : hull (⨆ i, I i) = ⋂ i, hull (I i) := by
  ext p
  simp only [mem_hull, Set.mem_iInter]
  exact iSup_le_iff

/-- A primitive ideal contains the intersection of two closed ideals exactly when it contains one
of them, since primitive ideals are prime. -/
theorem hull_inf (I J : ClosedIdeal A) : hull (I ⊓ J) = hull I ∪ hull J := by
  ext p
  simp only [Set.mem_union, mem_hull, le_toClosedIdeal_iff, ClosedIdeal.val_inf]
  exact p.isPrimitive.infPrime.inf_le

@[simp]
theorem kernel_empty : kernel (∅ : Set (Prim A)) = ⊤ :=
  Subtype.ext <| by rw [val_kernel, Set.image_empty, sInf_empty, ClosedIdeal.val_top]

@[simp]
theorem hull_kernel_hull (I : ClosedIdeal A) : hull (kernel (hull I)) = hull I :=
  gc.l_u_l_eq_l I

@[simp]
theorem kernel_singleton (p : Prim A) : kernel {p} = p.toClosedIdeal :=
  Subtype.ext <| by rw [val_kernel, Set.image_singleton, sInf_singleton, val_toClosedIdeal]

/-- The hull–kernel topology is the relative lower topology on primitive two-sided ideals. -/
instance : TopologicalSpace (Prim A) :=
  TopologicalSpace.induced asTwoSidedIdeal (Topology.lower _)

private theorem isInducing_asTwoSidedIdeal :
    @Topology.IsInducing (Prim A) (TwoSidedIdeal A) _ (Topology.lower _) asTwoSidedIdeal :=
  @Topology.IsInducing.induced _ _ (Topology.lower _) asTwoSidedIdeal

instance : T0Space (Prim A) := by
  let : TopologicalSpace (TwoSidedIdeal A) := Topology.lower _
  have : Topology.IsLower (TwoSidedIdeal A) := ⟨rfl⟩
  exact Topology.IsEmbedding.t0Space
    ⟨isInducing_asTwoSidedIdeal, fun _ _ h ↦ ext h⟩

/-- The closed subsets of `Prim(A)` are the sets of primitive ideals containing a given two-sided
ideal. -/
theorem isClosed_iff (s : Set (Prim A)) :
    IsClosed s ↔ ∃ I : TwoSidedIdeal A, {p : Prim A | I ≤ p.asTwoSidedIdeal} = s :=
  isInducing_asTwoSidedIdeal.isClosed_iff_of_infPrime (fun p ↦ p.isPrimitive.infPrime) s

/-- The set of primitive ideals containing a two-sided ideal is closed. -/
theorem isClosed_setOf_le (I : TwoSidedIdeal A) :
    IsClosed {p : Prim A | I ≤ p.asTwoSidedIdeal} :=
  (isClosed_iff _).mpr ⟨I, rfl⟩

/-- The hull of a closed ideal is closed. -/
theorem isClosed_hull (J : ClosedIdeal A) : IsClosed (hull J) := by
  convert isClosed_setOf_le (A := A) J.val using 1
  exact Set.ext fun _ ↦ mem_hull.trans le_toClosedIdeal_iff

/-- The primitive ideals not containing a given closed ideal form an open set. -/
theorem isOpen_compl_hull (J : ClosedIdeal A) : IsOpen (hull J)ᶜ :=
  (isClosed_hull J).isOpen_compl

/-- The closed subsets of `Prim(A)` are the hulls of closed ideals. -/
theorem isClosed_iff_closedIdeal (s : Set (Prim A)) :
    IsClosed s ↔ ∃ I : ClosedIdeal A, hull I = s := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨I, rfl⟩ := (isClosed_iff s).mp h
    exact ⟨⟨I.topologicalClosure, I.isClosed_topologicalClosure⟩,
      Set.ext fun p ↦ mem_hull.trans (le_toClosedIdeal_iff.trans
        (I.topologicalClosure_le_iff _ p.isPrimitive.isClosed))⟩
  · rintro ⟨I, rfl⟩
    exact isClosed_hull I

/-- The closure of a set of primitive ideals is the hull of its kernel. -/
theorem closure_eq (s : Set (Prim A)) : closure s = hull (kernel s) := by
  rw [isInducing_asTwoSidedIdeal.closure_eq_of_infPrime (fun p ↦ p.isPrimitive.infPrime)]
  ext p
  simp only [Set.mem_ofPred_eq, mem_hull, le_toClosedIdeal_iff, val_kernel]

/-- A set of primitive ideals and its closure have the same kernel. -/
@[simp]
theorem kernel_closure (s : Set (Prim A)) : kernel (closure s) = kernel s := by
  rw [closure_eq]
  exact gc.u_l_u_eq_u (OrderDual.toDual s)

/-- The closure of a primitive ideal consists of the primitive ideals containing it. -/
theorem closure_singleton (p : Prim A) : closure ({p} : Set (Prim A)) = hull p.toClosedIdeal := by
  rw [closure_eq, kernel_singleton]

section Homeomorph

variable {B : Type v} [NonUnitalCStarAlgebra B] (f : ClosedIdeal B ≃o ClosedIdeal A)

private theorem continuous_of_orderIso (g : Prim B → Prim A)
    (hg : ∀ p, (g p).toClosedIdeal = f p.toClosedIdeal) : Continuous g := by
  refine continuous_iff_isClosed.mpr fun s hs ↦ ?_
  obtain ⟨I, rfl⟩ := (isClosed_iff_closedIdeal s).mp hs
  refine (isClosed_iff_closedIdeal _).mpr ⟨f.symm I, Set.ext fun p ↦ ?_⟩
  rw [Set.mem_preimage, mem_hull, mem_hull, hg, f.symm_apply_le]

/-- An order isomorphism of the lattices of closed ideals which preserves primitivity in both
directions induces a homeomorphism of primitive spectra. -/
def homeomorphOfOrderIso (hf : ∀ I, IsPrimitive I.val → IsPrimitive (f I).val)
    (hf' : ∀ I, IsPrimitive I.val → IsPrimitive (f.symm I).val) : Prim B ≃ₜ Prim A where
  toFun p := ⟨(f p.toClosedIdeal).val, hf _ p.isPrimitive⟩
  invFun q := ⟨(f.symm q.toClosedIdeal).val, hf' _ q.isPrimitive⟩
  left_inv p := Prim.ext <| congrArg Subtype.val (f.symm_apply_apply p.toClosedIdeal)
  right_inv q := Prim.ext <| congrArg Subtype.val (f.apply_symm_apply q.toClosedIdeal)
  continuous_toFun := continuous_of_orderIso f _ fun _ ↦ rfl
  continuous_invFun := continuous_of_orderIso f.symm _ fun _ ↦ rfl

@[simp]
theorem toClosedIdeal_homeomorphOfOrderIso (hf : ∀ I, IsPrimitive I.val → IsPrimitive (f I).val)
    (hf' : ∀ I, IsPrimitive I.val → IsPrimitive (f.symm I).val) (p : Prim B) :
    (homeomorphOfOrderIso f hf hf' p).toClosedIdeal = f p.toClosedIdeal :=
  (rfl)

@[simp]
theorem toClosedIdeal_homeomorphOfOrderIso_symm
    (hf : ∀ I, IsPrimitive I.val → IsPrimitive (f I).val)
    (hf' : ∀ I, IsPrimitive I.val → IsPrimitive (f.symm I).val) (q : Prim A) :
    ((homeomorphOfOrderIso f hf hf').symm q).toClosedIdeal = f.symm q.toClosedIdeal :=
  (rfl)

@[simp]
theorem asTwoSidedIdeal_homeomorphOfOrderIso
    (hf : ∀ I, IsPrimitive I.val → IsPrimitive (f I).val)
    (hf' : ∀ I, IsPrimitive I.val → IsPrimitive (f.symm I).val) (p : Prim B) :
    (homeomorphOfOrderIso f hf hf' p).asTwoSidedIdeal = (f p.toClosedIdeal).val :=
  (rfl)

@[simp]
theorem asTwoSidedIdeal_homeomorphOfOrderIso_symm
    (hf : ∀ I, IsPrimitive I.val → IsPrimitive (f I).val)
    (hf' : ∀ I, IsPrimitive I.val → IsPrimitive (f.symm I).val) (q : Prim A) :
    ((homeomorphOfOrderIso f hf hf').symm q).asTwoSidedIdeal = (f.symm q.toClosedIdeal).val :=
  (rfl)

end Homeomorph

/-- The set of primitive ideals containing a given set is closed. -/
theorem isClosed_setOf_subset (S : Set A) :
    IsClosed {p : Prim A | S ⊆ p.asTwoSidedIdeal} := by
  have h : {p : Prim A | S ⊆ p.asTwoSidedIdeal} =
      {p : Prim A | TwoSidedIdeal.span S ≤ p.asTwoSidedIdeal} :=
    Set.ext fun _ ↦ TwoSidedIdeal.span_le.symm
  rw [h]
  exact isClosed_setOf_le _

section Quotient

variable (J : ClosedIdeal A)

private def ofQuotient (q : Prim (A ⧸ J.val)) : hull J :=
  ⟨⟨(TwoSidedIdeal.Quotient.comapMkRelIso J.val q.asTwoSidedIdeal).val, by
    obtain ⟨H, _, _, _, π, hπ, hq⟩ := isPrimitive_iff.mp q.isPrimitive
    refine isPrimitive_iff.mpr ⟨H, _, _, _,
      π.comp (TwoSidedIdeal.Quotient.mkStarAlgHom J.val),
      (NonUnitalStarAlgHom.isIrreducible_comp_iff
        (TwoSidedIdeal.Quotient.mkStarAlgHom_surjective J.val)).mpr hπ, ?_⟩
    rw [← NonUnitalStarAlgHom.comap_ker, hq, TwoSidedIdeal.Quotient.comapMkRelIso_apply,
      TwoSidedIdeal.comap_mkStarAlgHom]⟩,
    mem_hull.mpr (le_toClosedIdeal_iff.mpr
      (TwoSidedIdeal.Quotient.comapMkRelIso J.val q.asTwoSidedIdeal).property)⟩

private theorem asTwoSidedIdeal_ofQuotient_eq (q : Prim (A ⧸ J.val)) :
    (ofQuotient J q).val.asTwoSidedIdeal =
      (TwoSidedIdeal.Quotient.comapMkRelIso J.val q.asTwoSidedIdeal).val := rfl

private theorem asTwoSidedIdeal_ofQuotient (q : Prim (A ⧸ J.val)) :
    (ofQuotient J q).val.asTwoSidedIdeal =
      TwoSidedIdeal.comap (TwoSidedIdeal.Quotient.mk J.val) q.asTwoSidedIdeal := by
  rw [asTwoSidedIdeal_ofQuotient_eq, TwoSidedIdeal.Quotient.comapMkRelIso_apply]

private theorem bijective_ofQuotient : Function.Bijective (ofQuotient J) := by
  refine ⟨fun q q' h ↦ Prim.ext ?_, fun ⟨p, hp⟩ ↦ ?_⟩
  · have h' := congrArg (fun r : hull J ↦ r.val.asTwoSidedIdeal) h
    rw [asTwoSidedIdeal_ofQuotient_eq, asTwoSidedIdeal_ofQuotient_eq] at h'
    exact (TwoSidedIdeal.Quotient.comapMkRelIso J.val).injective (Subtype.ext h')
  · obtain ⟨H, _, _, _, ρ, hρ, hker⟩ := isPrimitive_iff.mp p.isPrimitive
    have h0 (a : A) (ha : a ∈ J.val) : ρ a = 0 := by
      have hap : a ∈ p.asTwoSidedIdeal := le_toClosedIdeal_iff.mp (mem_hull.mp hp) ha
      rwa [← hker, TwoSidedIdeal.mem_ker] at hap
    set π := TwoSidedIdeal.Quotient.liftStarAlgHom J.val ρ h0
    have hcomp : π.comp (TwoSidedIdeal.Quotient.mkStarAlgHom J.val) = ρ :=
      TwoSidedIdeal.Quotient.liftStarAlgHom_comp_mkStarAlgHom J.val ρ h0
    have hπ : π.IsIrreducible :=
      (NonUnitalStarAlgHom.isIrreducible_comp_iff
        (TwoSidedIdeal.Quotient.mkStarAlgHom_surjective J.val)).mp (hcomp.symm ▸ hρ)
    refine ⟨⟨TwoSidedIdeal.ker π, isPrimitive_ker hπ⟩, Subtype.ext (Prim.ext ?_)⟩
    rw [asTwoSidedIdeal_ofQuotient, ← TwoSidedIdeal.comap_mkStarAlgHom,
      NonUnitalStarAlgHom.comap_ker, hcomp, hker]

private theorem continuous_ofQuotient : Continuous (ofQuotient J) := by
  refine continuous_iff_isClosed.mpr fun s hs ↦ ?_
  obtain ⟨t, ht, rfl⟩ := isClosed_induced_iff.mp hs
  obtain ⟨I, rfl⟩ := (isClosed_iff t).mp ht
  let f := TwoSidedIdeal.Quotient.mkStarAlgHom J.val
  convert isClosed_setOf_le (TwoSidedIdeal.map f I) using 1
  refine Set.ext fun q ↦ ?_
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, asTwoSidedIdeal_ofQuotient,
    TwoSidedIdeal.map_le_iff_le_comap, f, TwoSidedIdeal.comap_mkStarAlgHom]

private theorem isClosedMap_ofQuotient : IsClosedMap (ofQuotient J) := by
  intro s hs
  obtain ⟨I, rfl⟩ := (isClosed_iff s).mp hs
  let e := TwoSidedIdeal.Quotient.comapMkRelIso J.val
  have h : ofQuotient J '' {q : Prim (A ⧸ J.val) | I ≤ q.asTwoSidedIdeal} =
      Subtype.val ⁻¹' {p : Prim A | (e I).val ≤ p.asTwoSidedIdeal} := by
    refine Set.Subset.antisymm (Set.image_subset_iff.mpr fun q hq ↦ ?_) fun p hp ↦ ?_
    · simp only [Set.mem_preimage, Set.mem_ofPred_eq, asTwoSidedIdeal_ofQuotient_eq,
        Subtype.coe_le_coe, e, OrderIso.le_iff_le]
      exact hq
    · obtain ⟨q, rfl⟩ := (bijective_ofQuotient J).surjective p
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, asTwoSidedIdeal_ofQuotient_eq,
        Subtype.coe_le_coe, e, OrderIso.le_iff_le] at hp
      exact ⟨q, hp, rfl⟩
  rw [h]
  exact (isClosed_setOf_le _).preimage continuous_subtypeVal

/-- For a closed ideal `J`, the quotient spectrum `Prim(A/J)` is homeomorphic to the hull of `J`,
the closed set of primitive ideals of `A` containing `J`. -/
noncomputable def quotientHomeomorph : Prim (A ⧸ J.val) ≃ₜ hull J :=
  (Equiv.ofBijective _ (bijective_ofQuotient J)).toHomeomorphOfContinuousClosed
    (continuous_ofQuotient J) (isClosedMap_ofQuotient J)

@[simp]
theorem asTwoSidedIdeal_quotientHomeomorph (q : Prim (A ⧸ J.val)) :
    (quotientHomeomorph J q).val.asTwoSidedIdeal =
      TwoSidedIdeal.comap (TwoSidedIdeal.Quotient.mk J.val) q.asTwoSidedIdeal := by
  rw [quotientHomeomorph, Equiv.toHomeomorphOfContinuousClosed_apply, Equiv.coe_ofBijective]
  exact asTwoSidedIdeal_ofQuotient J q

@[simp]
theorem asTwoSidedIdeal_quotientHomeomorph_symm (p : hull J) :
    ((quotientHomeomorph J).symm p).asTwoSidedIdeal =
      TwoSidedIdeal.map (TwoSidedIdeal.Quotient.mk J.val) p.val.asTwoSidedIdeal := by
  obtain ⟨q, rfl⟩ := (quotientHomeomorph J).surjective p
  rw [Homeomorph.symm_apply_apply, quotientHomeomorph,
    Equiv.toHomeomorphOfContinuousClosed_apply, Equiv.coe_ofBijective,
    asTwoSidedIdeal_ofQuotient_eq, ← TwoSidedIdeal.Quotient.comapMkRelIso_symm_apply,
    OrderIso.symm_apply_apply]

end Quotient

section Ideal

variable (J : ClosedIdeal A)

private theorem not_le_toClosedIdeal (p : ↥(hull J)ᶜ) : ¬ J ≤ p.val.toClosedIdeal :=
  fun h ↦ p.property (mem_hull.mpr h)

private def toIdeal (p : ↥(hull J)ᶜ) : Prim J.val :=
  ⟨TwoSidedIdeal.comap J.val.starAlgHom p.val.asTwoSidedIdeal, by
    obtain ⟨H, _, _, _, π, hπ, hp⟩ := isPrimitive_iff.mp p.val.isPrimitive
    refine isPrimitive_iff.mpr ⟨H, _, _, _, π.comp J.val.starAlgHom,
      hπ.comp_starAlgHom (J := J.val)
        (by rw [hp, ← le_toClosedIdeal_iff]; exact not_le_toClosedIdeal J p), ?_⟩
    rw [← NonUnitalStarAlgHom.comap_ker, hp]⟩

private theorem asTwoSidedIdeal_toIdeal (p : ↥(hull J)ᶜ) :
    (toIdeal J p).asTwoSidedIdeal = TwoSidedIdeal.comap J.val.starAlgHom p.val.asTwoSidedIdeal :=
  rfl

private theorem exists_toIdeal_eq (r : Prim J.val) : ∃ p, toIdeal J p = r := by
  obtain ⟨H, _, _, _, ρ, hρ, hker⟩ := isPrimitive_iff.mp r.isPrimitive
  set π := (ρ.comp J.val.toNonUnitalStarSubalgebraEquiv.symm.toNonUnitalStarAlgHom).idealExtension
    J.val.mul_mem_toNonUnitalStarSubalgebra with hπdef
  have hcomp : π.comp J.val.starAlgHom = ρ := by
    rw [hπdef, ← J.val.subtype_comp_toNonUnitalStarSubalgebraEquiv,
      ← NonUnitalStarAlgHom.comp_assoc, NonUnitalStarAlgHom.idealExtension_comp_subtype]
    ext x
    rw [NonUnitalStarAlgHom.comp_apply, NonUnitalStarAlgHom.comp_apply,
      StarAlgEquiv.toNonUnitalStarAlgHom_apply, StarAlgEquiv.toNonUnitalStarAlgHom_apply,
      StarAlgEquiv.symm_apply_apply]
  have hπ : π.IsIrreducible :=
    ((NonUnitalStarAlgHom.isIrreducible_comp_iff
      (φ := J.val.toNonUnitalStarSubalgebraEquiv.symm.toNonUnitalStarAlgHom)
      J.val.toNonUnitalStarSubalgebraEquiv.symm.surjective).mpr hρ).idealExtension _
  have hJ : ¬ J.val ≤ TwoSidedIdeal.ker π := fun h ↦ by
    obtain ⟨x, hx⟩ := hρ.exists_apply_ne_zero
    rw [← DFunLike.congr_fun hcomp x, NonUnitalStarAlgHom.comp_apply,
      TwoSidedIdeal.starAlgHom_apply] at hx
    exact hx ((TwoSidedIdeal.mem_ker π).mp (h x.property))
  refine ⟨⟨⟨TwoSidedIdeal.ker π, isPrimitive_ker hπ⟩,
    Set.mem_compl fun h ↦ hJ (le_toClosedIdeal_iff.mp (mem_hull.mp h))⟩, Prim.ext ?_⟩
  rw [asTwoSidedIdeal_toIdeal, NonUnitalStarAlgHom.comap_ker, hcomp, hker]

private theorem comap_le_toIdeal_iff (I : TwoSidedIdeal A) (p : ↥(hull J)ᶜ) :
    I.comap J.val.starAlgHom ≤ (toIdeal J p).asTwoSidedIdeal ↔ I ≤ p.val.asTwoSidedIdeal := by
  rw [asTwoSidedIdeal_toIdeal]
  refine ⟨fun h ↦ ?_, fun h ↦ TwoSidedIdeal.comap_le_comap _ h⟩
  have hinf : I ⊓ J.val ≤ p.val.asTwoSidedIdeal := by
    intro a ha
    obtain ⟨haI, haJ⟩ := (TwoSidedIdeal.mem_inf _).mp ha
    have hmem : (⟨a, haJ⟩ : J.val) ∈ I.comap J.val.starAlgHom := by
      rw [TwoSidedIdeal.mem_comap, TwoSidedIdeal.starAlgHom_apply]
      exact haI
    have hp := h hmem
    simpa only [TwoSidedIdeal.mem_comap, TwoSidedIdeal.starAlgHom_apply] using hp
  exact (p.val.isPrimitive.infPrime.inf_le.mp hinf).resolve_right
    (mt le_toClosedIdeal_iff.mpr (not_le_toClosedIdeal J p))

private theorem bijective_toIdeal : Function.Bijective (toIdeal J) := by
  refine ⟨fun p p' h ↦ Subtype.ext (Prim.ext (le_antisymm ?_ ?_)), exists_toIdeal_eq J⟩
  · rw [← comap_le_toIdeal_iff J _ p', ← h, asTwoSidedIdeal_toIdeal]
  · rw [← comap_le_toIdeal_iff J _ p, h, asTwoSidedIdeal_toIdeal]

private theorem continuous_toIdeal : Continuous (toIdeal J) := by
  refine continuous_iff_isClosed.mpr fun s hs ↦ ?_
  obtain ⟨I, rfl⟩ := (isClosed_iff s).mp hs
  convert (isClosed_setOf_le (TwoSidedIdeal.map J.val.starAlgHom I)).preimage
    (continuous_subtypeVal (p := (· ∈ (hull J)ᶜ))) using 1
  refine Set.ext fun p ↦ ?_
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, asTwoSidedIdeal_toIdeal,
    TwoSidedIdeal.map_le_iff_le_comap]

private theorem isClosedMap_toIdeal : IsClosedMap (toIdeal J) := by
  intro s hs
  obtain ⟨t, ht, rfl⟩ := isClosed_induced_iff.mp hs
  obtain ⟨I, rfl⟩ := (isClosed_iff t).mp ht
  have h : toIdeal J '' (Subtype.val ⁻¹' {p : Prim A | I ≤ p.asTwoSidedIdeal}) =
      {r : Prim J.val | I.comap J.val.starAlgHom ≤ r.asTwoSidedIdeal} := by
    refine Set.Subset.antisymm (Set.image_subset_iff.mpr fun p hp ↦ ?_) fun r hr ↦ ?_
    · exact (comap_le_toIdeal_iff J I p).mpr hp
    · obtain ⟨p, rfl⟩ := exists_toIdeal_eq J r
      exact ⟨p, (comap_le_toIdeal_iff J I p).mp hr, rfl⟩
  rw [h]
  exact isClosed_setOf_le _

/-- For a closed ideal `J`, the ideal spectrum `Prim(J)` is homeomorphic to the complement of the
hull of `J`, the open set of primitive ideals of `A` not containing `J`. -/
noncomputable def idealHomeomorph : Prim J.val ≃ₜ ↥(hull J)ᶜ :=
  ((Equiv.ofBijective _ (bijective_toIdeal J)).toHomeomorphOfContinuousClosed
    (continuous_toIdeal J) (isClosedMap_toIdeal J)).symm

@[simp]
theorem asTwoSidedIdeal_idealHomeomorph_symm (p : ↥(hull J)ᶜ) :
    ((idealHomeomorph J).symm p).asTwoSidedIdeal =
      TwoSidedIdeal.comap J.val.starAlgHom p.val.asTwoSidedIdeal := by
  rw [idealHomeomorph, Homeomorph.symm_symm, Equiv.toHomeomorphOfContinuousClosed_apply,
    Equiv.coe_ofBijective]
  exact asTwoSidedIdeal_toIdeal J p

@[simp]
theorem comap_asTwoSidedIdeal_idealHomeomorph (r : Prim J.val) :
    TwoSidedIdeal.comap J.val.starAlgHom (idealHomeomorph J r).val.asTwoSidedIdeal =
      r.asTwoSidedIdeal := by
  rw [← asTwoSidedIdeal_idealHomeomorph_symm, Homeomorph.symm_apply_apply]

/-- On the open set corresponding to `J`, restriction reflects containment of ideals. -/
theorem comap_le_asTwoSidedIdeal_idealHomeomorph_symm_iff (I : TwoSidedIdeal A)
    (p : ↥(hull J)ᶜ) :
    I.comap J.val.starAlgHom ≤ ((idealHomeomorph J).symm p).asTwoSidedIdeal ↔
      I ≤ p.val.asTwoSidedIdeal := by
  rw [asTwoSidedIdeal_idealHomeomorph_symm, ← asTwoSidedIdeal_toIdeal]
  exact comap_le_toIdeal_iff J I p

end Ideal

end Prim

end TauCeti.CStarAlgebra
