/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import TauCeti.Algebra.Module.Submodule.Union

/-!
# Sections of line bundles on finite sets of points

## Sections vanishing at no point of a finite set

Let `L` be a line bundle on a scheme and `U` an open whose functions form an algebra over a local
ring `R` with infinite residue field, for instance over an infinite field. If each point of a finite
set `F` in `U` has a section of `L` over `U` that does not vanish there, then one section over `U`
vanishes at no point of `F` (`InvertibleSheaf.exists_subset_nonvanishingLocus_of_finite`).

The sections vanishing at a point form a proper submodule, and a module over `R` is not the union of
finitely many proper submodules
(`Submodule.exists_forall_notMem_of_forall_ne_top_of_isLocalRing`).

## Counting points with sections

Let `L` be a line bundle on a scheme `X` over a field `k`. If the nonvanishing loci of the global
sections of `L` form a basis of the topology of `X`, then every finite set of points of `X` has at
most `dim_k Γ(X, L)` elements (`InvertibleSheaf.card_le_finrank_of_isBasis_nonvanishingLocus`). So
if `Γ(X, L)` is finite-dimensional, then `X` has finitely many points
(`InvertibleSheaf.finite_of_isBasis_nonvanishingLocus`). In that case one section of `L` vanishes
nowhere (`InvertibleSheaf.exists_nonvanishingLocus_eq_top_of_isBasis_nonvanishingLocus`).

For an ample line bundle one needs in general the sections of all its powers to obtain a basis. On a
perfect scheme over `𝔽_p` those of the line bundle itself suffice, as sections of a `p ^ n`-th power
have roots.
-/

public section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules TopologicalSpace

universe u

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

variable {X : Scheme.{u}} (L : InvertibleSheaf X)

/-- The sections of a line bundle which vanish at a point form a submodule, the kernel of the
evaluation in the fibre. -/
private theorem exists_submodule_forall_mem_iff_notMem_nonvanishingLocus (R : Type*) [CommRing R]
    {U : X.Opens} [Algebra R Γ(X, U)] [Module R Γ(L.obj, U)]
    [IsScalarTower R Γ(X, U) Γ(L.obj, U)] {x : X} (hx : x ∈ U) :
    ∃ P : Submodule R Γ(L.obj, U), ∀ s, s ∈ P ↔ x ∉ L.obj.nonvanishingLocus s := by
  refine ⟨(LinearMap.ker ((X.fromSpecResidueField x).pullbackSectionsLE L.obj U ⊤
    (Scheme.fromSpecResidueField_preimage_eq_top x hx).ge)).restrictScalars R, fun s ↦ ?_⟩
  rw [mem_nonvanishingLocus_iff_pullbackSectionsLE_ne_zero s hx, not_not,
    Submodule.restrictScalars_mem, LinearMap.mem_ker]

/-- **A section vanishing at no point of a finite set.** Let `L` be a line bundle on a scheme `X`,
`U` an open whose functions `Γ(X, U)` form an algebra over a local ring `R` with infinite residue
field, and `F` a finite set of points. If every point of `F` lies in the nonvanishing locus of some
section of `L` over `U`, then `F` lies in the nonvanishing locus of one section of `L` over `U`. -/
theorem exists_subset_nonvanishingLocus_of_finite (R : Type*) [CommRing R] [IsLocalRing R]
    [Infinite (IsLocalRing.ResidueField R)] {U : X.Opens} [Algebra R Γ(X, U)] {F : Set X}
    (hF : ∀ x ∈ F, ∃ s : Γ(L.obj, U), x ∈ L.obj.nonvanishingLocus s) (hfin : F.Finite) :
    ∃ s : Γ(L.obj, U), F ⊆ L.obj.nonvanishingLocus s := by
  have hFU (x : F) : x.val ∈ U := (hF x x.property).elim fun s hs ↦ nonvanishingLocus_le s hs
  have := hfin.to_subtype
  let := Module.compHom Γ(L.obj, U) (algebraMap R Γ(X, U))
  have := IsScalarTower.of_compHom R Γ(X, U) Γ(L.obj, U)
  choose p hp using fun x : F ↦
    L.exists_submodule_forall_mem_iff_notMem_nonvanishingLocus R (hFU x)
  obtain ⟨s, hs⟩ := Submodule.exists_forall_notMem_of_forall_ne_top_of_isLocalRing p fun x hx ↦ by
    obtain ⟨s, hs⟩ := hF x x.property
    exact (hp x s).mp (hx ▸ Submodule.mem_top) hs
  exact ⟨s, fun x hx ↦ not_not.mp fun h ↦ hs ⟨x, hx⟩ ((hp ⟨x, hx⟩ s).mpr h)⟩

section Basis

variable (k : Type u) [Field k] [X.Over (Spec (.of k))]
  (h : Opens.IsBasis (Set.range fun s : Γ(L.obj, ⊤) ↦ L.obj.nonvanishingLocus s))

include h

/-- **A bound for the number of points by the number of sections.** Let `L` be a line bundle on a
scheme `X` over a field `k`, such that the nonvanishing loci of the global sections of `L` form a
basis of the topology. If `Γ(X, L)` is finite-dimensional, then a finite set of points of `X` has at
most `dim_k Γ(X, L)` elements. -/
theorem card_le_finrank_of_isBasis_nonvanishingLocus [FiniteDimensional k Γ(L.obj, ⊤)]
    (F : Finset X) : F.card ≤ Module.finrank k Γ(L.obj, ⊤) := by
  classical
  -- The base field acts on global sections through the global functions.
  let _ : Algebra k Γ(X, ⊤) := (baseRingToGlobalSections k X).toAlgebra
  have : IsScalarTower k Γ(X, ⊤) Γ(L.obj, ⊤) :=
    .of_algebraMap_smul fun r s ↦ (base_smul_globalSections k X L.obj r s).symm
  choose P hP using fun x : X ↦
    L.exists_submodule_forall_mem_iff_notMem_nonvanishingLocus k (Opens.mem_top x)
  -- Adding a point to `F` decreases the dimension of the space of sections vanishing on `F`, if the
  -- new point is not in the closure of `F`.
  suffices F.card + Module.finrank k (F.inf P : Submodule k _) ≤ Module.finrank k Γ(L.obj, ⊤) by
    omega
  induction F using Finset.strongInduction with
  | H F ih =>
    obtain rfl | hF := F.eq_empty_or_nonempty
    · simpa using Submodule.finrank_le _
    let := specializationOrder X
    obtain ⟨x, hx⟩ := F.exists_maximal hF
    have hxF : x ∉ closure (F.erase x : Set X) := fun hxc ↦ by
      rw [← Set.biUnion_of_singleton ((F.erase x : Finset X) : Set X),
        (F.erase x).finite_toSet.closure_biUnion] at hxc
      obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp hxc
      obtain ⟨hyx, hyF⟩ := Finset.mem_erase.mp hy
      exact hyx (hx.eq_of_le hyF (specializes_iff_mem_closure.mpr hxy)).symm
    obtain ⟨_, ⟨s, rfl⟩, hxs, hs⟩ := Opens.isBasis_iff_nbhd.mp h
      (U := ⟨(closure (F.erase x : Set X))ᶜ, isClosed_closure.isOpen_compl⟩) hxF
    have hlt : F.inf P < (F.erase x).inf P := by
      refine lt_of_le_of_ne (Finset.inf_mono (F.erase_subset x)) fun he ↦ ?_
      have hsF : s ∈ (F.erase x).inf P := (Submodule.mem_finsetInf).mpr fun y hy ↦
        (hP y s).mpr fun hys ↦ hs hys (subset_closure hy)
      exact (hP x s).mp (Submodule.mem_finsetInf.mp (he ▸ hsF) x hx.prop) hxs
    have := Submodule.finrank_lt_finrank_of_lt hlt
    have := ih _ (Finset.erase_ssubset hx.prop)
    have := Finset.card_erase_add_one hx.prop
    omega

/-- **Finitely many sections see finitely many points.** Let `L` be a line bundle on a scheme `X`
over a field `k`, such that the nonvanishing loci of the global sections of `L` form a basis of the
topology. If `Γ(X, L)` is finite-dimensional, then `X` has finitely many points. -/
theorem finite_of_isBasis_nonvanishingLocus [FiniteDimensional k Γ(L.obj, ⊤)] : Finite X := by
  by_contra hX
  have := not_finite_iff_infinite.mp hX
  obtain ⟨F, hF⟩ := Infinite.exists_subset_card_eq X (Module.finrank k Γ(L.obj, ⊤) + 1)
  have := L.card_le_finrank_of_isBasis_nonvanishingLocus k h F
  omega

omit k [Field k] [X.Over (Spec (.of k))] in
/-- Let `L` be a line bundle on a scheme with finitely many points, such that the nonvanishing loci
of the global sections of `L` form a basis of the topology. Then `L` has a global section which
vanishes nowhere. -/
theorem exists_nonvanishingLocus_eq_top_of_isBasis_nonvanishingLocus [Finite X] :
    ∃ s : Γ(L.obj, ⊤), L.obj.nonvanishingLocus s = ⊤ := by
  classical
  have := Fintype.ofFinite X
  choose P hP using fun x : X ↦
    L.exists_submodule_forall_mem_iff_notMem_nonvanishingLocus Γ(X, ⊤) (Opens.mem_top x)
  -- For each closed point `y` choose a section which vanishes at all other closed points.
  have hs (y : {y : X // IsClosed {y}}) : ∃ s : Γ(L.obj, ⊤), y.val ∈ L.obj.nonvanishingLocus s ∧
      ∀ z : {y : X // IsClosed {y}}, z ≠ y → z.val ∉ L.obj.nonvanishingLocus s := by
    have hc : IsClosed (⋃ z : {z : {y : X // IsClosed {y}} // z ≠ y}, {z.val.val} : Set X) :=
      isClosed_iUnion_of_finite fun z ↦ z.val.property
    obtain ⟨_, ⟨s, rfl⟩, hy, hs⟩ := Opens.isBasis_iff_nbhd.mp h (U := ⟨_, hc.isOpen_compl⟩)
      (x := y.val) (by simp [Subtype.ext_iff, eq_comm])
    exact ⟨s, hy, fun z hz hzs ↦ hs hzs (Set.mem_iUnion.mpr ⟨⟨z, hz⟩, rfl⟩)⟩
  choose s hsy hsz using hs
  refine ⟨∑ y, s y, top_le_iff.mp fun x _ ↦ ?_⟩
  -- Every point specializes to a closed point, and the sum does not vanish at closed points.
  obtain ⟨y, hxy, hy⟩ := isClosed_closure.exists_closed_singleton
    (Set.nonempty_of_mem (subset_closure (Set.mem_singleton x)))
  refine (specializes_iff_mem_closure.mpr hxy).mem_open (L.obj.nonvanishingLocus _).isOpen ?_
  by_contra hsum
  refine (hP y (s ⟨y, hy⟩)).mp ?_ (hsy ⟨y, hy⟩)
  rw [← Submodule.add_mem_iff_left (P y) (Submodule.sum_mem _ fun z hz ↦
    (hP y (s z)).mpr (hsz z ⟨y, hy⟩ (Finset.ne_of_mem_erase hz).symm)),
    Finset.add_sum_erase _ _ (Finset.mem_univ _)]
  exact (hP y _).mpr hsum

end Basis

end TauCeti.AlgebraicGeometry.InvertibleSheaf
