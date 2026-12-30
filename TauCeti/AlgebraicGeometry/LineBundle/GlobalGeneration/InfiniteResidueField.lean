/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Basic
import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus.FiniteSet
import TauCeti.Topology.KrullDimension.Irreducible

/-!
# Globally generated line bundles over a local ring with infinite residue field

A globally generated line bundle on a scheme over a local ring with infinite residue field, for
instance over an infinite field, has a section vanishing at none of finitely many given points. If
moreover the underlying topological space of the scheme is Noetherian of dimension at most one, it
has two sections without common zero.

## Main results

In the namespace `TauCeti.AlgebraicGeometry.InvertibleSheaf`:

* `IsGloballyGenerated.exists_subset_nonvanishingLocus`: the section for finitely many given points.
* `IsGloballyGenerated.exists_nonvanishingLocus_sup_eq_top`: the two sections without common zero.
-/

public section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules TopologicalSpace

universe u

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

variable {X : Scheme.{u}} {L : InvertibleSheaf X}
variable (R : Type u) [CommRing R] [IsLocalRing R] [Infinite (IsLocalRing.ResidueField R)]
  [X.Over (Spec (.of R))]

include R in
/-- **A section vanishing at none of finitely many points.** Let `L` be a globally generated line
bundle on a scheme over a local ring with infinite residue field, for instance over an infinite
field, and `F` a finite set of points. Then `L` has a global section that vanishes at no point of
`F`. -/
theorem IsGloballyGenerated.exists_subset_nonvanishingLocus (hL : L.IsGloballyGenerated)
    {F : Set X} (hF : F.Finite) : ∃ s : Γ(L.obj, ⊤), F ⊆ L.obj.nonvanishingLocus s :=
  let := X.algebraOfOver R ⊤
  L.exists_subset_nonvanishingLocus_of_finite R (fun x _ ↦ isGloballyGenerated_iff.mp hL x) hF

include R in
/-- **Two sections without common zero in dimension at most one.** Let `L` be a globally generated
line bundle on a scheme `X` over a local ring with infinite residue field, for instance over an
infinite field, whose underlying topological space is Noetherian of dimension at most one. Then `L`
has two global sections without common zero. -/
theorem IsGloballyGenerated.exists_nonvanishingLocus_sup_eq_top [NoetherianSpace X]
    (hL : L.IsGloballyGenerated) (hX : topologicalKrullDim X ≤ 1) :
    ∃ s t : Γ(L.obj, ⊤), L.obj.nonvanishingLocus s ⊔ L.obj.nonvanishingLocus t = ⊤ := by
  -- A section `s` that vanishes at no generic point has finitely many zeros.
  obtain ⟨s, hs⟩ := hL.exists_subset_nonvanishingLocus R
    (genericPoints.finite (NoetherianSpace.finite_irreducibleComponents (X := X)))
  have hfin : ((L.obj.nonvanishingLocus s : Set X)ᶜ).Finite :=
    (L.obj.nonvanishingLocus s).isOpen.isClosed_compl.finite_of_subset_closedPoints fun x hx ↦
      isClosed_singleton_of_topologicalKrullDim_le_one_of_notMem_genericPoints hX
        fun h ↦ hx (hs h)
  -- A section `t` that vanishes at none of them has no common zero with `s`.
  obtain ⟨t, ht⟩ := hL.exists_subset_nonvanishingLocus R hfin
  exact ⟨s, t, top_unique fun x _ ↦ or_iff_not_imp_left.mpr fun hx ↦ ht hx⟩

end TauCeti.AlgebraicGeometry.InvertibleSheaf
