/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Basic
import TauCeti.Topology.KrullDimension.Irreducible
import Mathlib.Algebra.Module.Submodule.Union

/-!
# Sections of line bundles avoiding finitely many zeros

Let `L` be a line bundle on a scheme over a field `k`. If each point of a finite set `F` with fewer
elements than `k` has a global section of `L` that does not vanish there, then one global section
vanishes at no point of `F`: the sections vanishing at a point form a proper subspace, and finitely
many proper subspaces, fewer than the elements of `k`, do not cover a vector space.

Hence a globally generated line bundle over an infinite field has a section vanishing at none of
finitely many given points. If moreover the underlying topological space of the scheme is Noetherian
of dimension at most one, it has two sections without common zero: a section that vanishes at no
generic point has finitely many zeros, and another section vanishes at none of them.

## Main results

In the namespace `TauCeti.AlgebraicGeometry.InvertibleSheaf`:

* `exists_subset_nonvanishingLocus_of_encard_lt`: a section vanishing at no point of a finite set
  with fewer elements than the base field.
* `IsGloballyGenerated.exists_subset_nonvanishingLocus`: over an infinite field, a globally
  generated line bundle has a section vanishing at none of finitely many given points.
* `IsGloballyGenerated.exists_nonvanishingLocus_sup_eq_top`: if moreover the underlying space is
  Noetherian of dimension at most one, it has two sections without common zero.

## References

* P. L. Clark, *Covering numbers in linear algebra*, Amer. Math. Monthly 119 (2012): how many proper
subspaces are needed to cover a vector space.
-/

public section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules TopologicalSpace

universe u

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

variable {X : Scheme.{u}} {L : InvertibleSheaf X}

variable (L) in
/-- **A section vanishing at no point of a small set.** Let `L` be a line bundle on a scheme over a
field `k` and `F` a finite set of points with fewer elements than `k`. If for every point of `F`
some global section of `L` does not vanish there, then `L` has a global section that vanishes at no
point of `F`. -/
theorem exists_subset_nonvanishingLocus_of_encard_lt {k : Type u} [Field k]
    [X.Over (Spec (.of k))] {F : Set X}
    (hF : ∀ x ∈ F, ∃ s : Γ(L.obj, ⊤), x ∈ L.obj.nonvanishingLocus s)
    (hk : F.encard < ENat.card k) : ∃ s : Γ(L.obj, ⊤), F ⊆ L.obj.nonvanishingLocus s := by
  have := (Set.encard_lt_top_iff.mp (hk.trans_le le_top)).to_subtype
  have := Fintype.ofFinite F
  -- The sections vanishing at a point form a subspace, the kernel of the evaluation in the fibre.
  obtain ⟨p, hp⟩ : ∃ p : F → Submodule k Γ(L.obj, ⊤),
      ∀ x s, s ∈ p x ↔ x.val ∉ L.obj.nonvanishingLocus s := by
    let : Algebra k Γ(X, ⊤) := X.algebraOfOver k ⊤
    have : IsScalarTower k Γ(X, ⊤) Γ(L.obj, ⊤) := .of_algebraMap_smul fun r s ↦
      (base_smul_globalSections_eq_baseRingToStructurePresheaf_smul k X L.obj r s).symm
    let eval (x : F) := (X.fromSpecResidueField x.val).pullbackSectionsLE L.obj ⊤ ⊤
      (X.fromSpecResidueField x.val).preimage_top.ge
    refine ⟨fun x ↦ (LinearMap.ker (eval x)).restrictScalars k, fun x s ↦ ?_⟩
    rw [mem_nonvanishingLocus_iff_pullbackSectionsLE_ne_zero s (Opens.mem_top x.val), not_not,
      Submodule.restrictScalars_mem, LinearMap.mem_ker]
  obtain ⟨s, -, hs⟩ := Set.exists_of_ssubset <|
    Submodule.iUnion_ssubset_of_forall_ne_top_of_card_lt Finset.univ p
      (fun x hx ↦ by
        obtain ⟨s, hs⟩ := hF x x.property
        exact (hp x s).mp (hx ▸ Submodule.mem_top) hs)
      (by rwa [Finset.card_univ, Set.coe_fintypeCard])
  exact ⟨s, fun x hx ↦ not_not.mp fun h ↦
    hs (Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_univ ⟨x, hx⟩)) ((hp ⟨x, hx⟩ s).mpr h))⟩

section Field

variable (k : Type u) [Field k] [Infinite k] [X.Over (Spec (.of k))]

include k in
/-- **A section vanishing at none of finitely many points.** Let `L` be a globally generated line
bundle on a scheme over an infinite field and `F` a finite set of points. Then `L` has a global
section that vanishes at no point of `F`. -/
theorem IsGloballyGenerated.exists_subset_nonvanishingLocus (hL : L.IsGloballyGenerated)
    {F : Set X} (hF : F.Finite) : ∃ s : Γ(L.obj, ⊤), F ⊆ L.obj.nonvanishingLocus s :=
  L.exists_subset_nonvanishingLocus_of_encard_lt (k := k)
    (fun x _ ↦ isGloballyGenerated_iff.mp hL x)
    (by rw [ENat.card_eq_top_of_infinite]; exact hF.encard_lt_top)

include k in
/-- **Two sections without common zero in dimension at most one.** Let `L` be a globally generated
line bundle on a scheme `X` over an infinite field whose underlying topological space is Noetherian
of dimension at most one. Then `L` has two global sections without common zero. -/
theorem IsGloballyGenerated.exists_nonvanishingLocus_sup_eq_top [NoetherianSpace X]
    (hL : L.IsGloballyGenerated) (hX : topologicalKrullDim X ≤ 1) :
    ∃ s t : Γ(L.obj, ⊤), L.obj.nonvanishingLocus s ⊔ L.obj.nonvanishingLocus t = ⊤ := by
  -- A section `s` that vanishes at no generic point has finitely many zeros.
  obtain ⟨s, hs⟩ := hL.exists_subset_nonvanishingLocus k
    (genericPoints.finite (NoetherianSpace.finite_irreducibleComponents (X := X)))
  have hfin : ((L.obj.nonvanishingLocus s : Set X)ᶜ).Finite :=
    (L.obj.nonvanishingLocus s).isOpen.isClosed_compl.finite_of_subset_closedPoints fun x hx ↦
      isClosed_singleton_of_topologicalKrullDim_le_one_of_notMem_genericPoints hX
        fun h ↦ hx (hs h)
  -- A section `t` that vanishes at none of them has no common zero with `s`.
  obtain ⟨t, ht⟩ := hL.exists_subset_nonvanishingLocus k hfin
  exact ⟨s, t, top_unique fun x _ ↦ or_iff_not_imp_left.mpr fun hx ↦ ht hx⟩

end Field

end TauCeti.AlgebraicGeometry.InvertibleSheaf
