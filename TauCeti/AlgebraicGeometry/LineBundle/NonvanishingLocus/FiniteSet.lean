/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import TauCeti.Algebra.Module.Submodule.Union

/-!
# Sections of line bundles vanishing at no point of a finite set

Let `L` be a line bundle on a scheme and `U` an open whose functions form an algebra over a local
ring `R` with infinite residue field, for instance over an infinite field. If each point of a finite
set `F` in `U` has a section of `L` over `U` that does not vanish there, then one section over `U`
vanishes at no point of `F` (`InvertibleSheaf.exists_subset_nonvanishingLocus_of_finite`).

The sections vanishing at a point form a proper submodule, and a module over `R` is not the union of
finitely many proper submodules
(`Submodule.exists_forall_notMem_of_forall_ne_top_of_isLocalRing`).
-/

public section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

variable {X : Scheme.{u}} (L : InvertibleSheaf X)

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
  -- The sections vanishing at a point form a submodule, the kernel of the evaluation in the fibre.
  obtain ⟨p, hp⟩ : ∃ p : F → Submodule R Γ(L.obj, U),
      ∀ x s, s ∈ p x ↔ x.val ∉ L.obj.nonvanishingLocus s := by
    let eval (x : F) := (X.fromSpecResidueField x.val).pullbackSectionsLE L.obj U ⊤
      (Scheme.fromSpecResidueField_preimage_eq_top x.val (hFU x)).ge
    refine ⟨fun x ↦ (LinearMap.ker (eval x)).restrictScalars R, fun x s ↦ ?_⟩
    rw [mem_nonvanishingLocus_iff_pullbackSectionsLE_ne_zero s (hFU x), not_not,
      Submodule.restrictScalars_mem, LinearMap.mem_ker]
  obtain ⟨s, hs⟩ := Submodule.exists_forall_notMem_of_forall_ne_top_of_isLocalRing p fun x hx ↦ by
    obtain ⟨s, hs⟩ := hF x x.property
    exact (hp x s).mp (hx ▸ Submodule.mem_top) hs
  exact ⟨s, fun x hx ↦ not_not.mp fun h ↦ hs ⟨x, hx⟩ ((hp ⟨x, hx⟩ s).mpr h)⟩

end TauCeti.AlgebraicGeometry.InvertibleSheaf
