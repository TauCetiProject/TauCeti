/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Fiber.Nonspecial

/-!
# Lifting global sections along a surjection of base rings

Let `Y = X ×_R R'` for a surjective ring map `R → R'`. If the global sections of a sheaf of modules
`M` on `X` commute with this base change, then every global section of the pullback of `M` to `Y`
lifts to a global section of `M`. For a line bundle on a proper flat family over a Noetherian ring,
this applies as soon as its first cohomology vanishes on every residue fibre.

## Main results

* `TauCeti.AlgebraicGeometry.exists_pullbackSections_eq_of_bijective_cohomologyBaseChange_zero`:
  the lifting statement for a sheaf of modules.
* `InvertibleSheaf.exists_pullbackSections_eq_of_forall_subsingleton_cohomology_one_fiber`:
  sections of a fibrewise nonspecial line bundle lift along surjections of base rings.

## References

* R. Hartshorne, *Algebraic Geometry*, Theorem III.12.11 (cohomology and base change).
-/

public section

open CategoryTheory AlgebraicGeometry TensorProduct
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
  {R' : Type u} [CommRing R'] [Algebra R R'] {Y : Scheme.{u}} [Y.Over (Spec (.of R'))]
  {g : Y ⟶ X}

/-- If global sections of `M` commute with the base change along a surjective ring map, then every
global section of the pullback of `M` is the pullback of a global section of `M`. -/
theorem exists_pullbackSections_eq_of_bijective_cohomologyBaseChange_zero
    (H : CommSq g (Y ↘ Spec (.of R')) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R R')))) (M : X.Modules)
    (h : Function.Bijective (cohomologyBaseChange H M 0))
    (hR : Function.Surjective (algebraMap R R')) (s : Γ((Scheme.Modules.pullback g).obj M, ⊤)) :
    ∃ t : Γ(M, ⊤), g.pullbackSections M ⊤ t = s := by
  obtain ⟨z, rfl⟩ := (globalSectionsBaseChangeLinearEquiv H M h).surjective s
  obtain ⟨t, rfl⟩ := TensorProduct.mk_surjective R Γ(M, ⊤) R' hR z
  exact ⟨t, (globalSectionsBaseChangeLinearEquiv_one_tmul H M h t).symm⟩

/-- On a proper flat family over a Noetherian ring `R`, if the first cohomology of a line bundle
`L` vanishes on every residue fibre, then the global sections of `L` lift along every surjective
base change `R → R'`. -/
theorem InvertibleSheaf.exists_pullbackSections_eq_of_forall_subsingleton_cohomology_one_fiber
    [IsNoetherianRing R] [IsProper (X ↘ Spec (.of R))] [Flat (X ↘ Spec (.of R))]
    (L : InvertibleSheaf X)
    (hL : ∀ p : Spec (.of R), Subsingleton
      (Cohomology ((Scheme.Modules.pullback ((X ↘ Spec (.of R)).fiberι p)).obj L.obj) 1))
    (H : IsPullback g (Y ↘ Spec (.of R')) (X ↘ Spec (.of R)) (Spec.algebraMap R R'))
    (hR : Function.Surjective (algebraMap R R'))
    (s : Γ((Scheme.Modules.pullback g).obj L.obj, ⊤)) :
    ∃ t : Γ(L.obj, ⊤), g.pullbackSections L.obj ⊤ t = s :=
  exists_pullbackSections_eq_of_bijective_cohomologyBaseChange_zero H.toCommSq L.obj
    (L.bijective_cohomologyBaseChange_zero_of_forall_subsingleton_cohomology_one_fiber hL H) hR s

end TauCeti.AlgebraicGeometry
