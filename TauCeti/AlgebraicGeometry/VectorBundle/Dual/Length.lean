/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic.FiniteSupport
public import TauCeti.AlgebraicGeometry.Modules.InternalHom.FinitePresentation
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Cokernels
import TauCeti.AlgebraicGeometry.Modules.Stalk.Exact
import TauCeti.AlgebraicGeometry.VectorBundle.Stalk
import TauCeti.RingTheory.FittingIdeal.Length

/-!
# Cokernel lengths and duals of vector bundles

Let `φ : E ⟶ F` be a monomorphism of vector bundles of the same rank on a scheme whose local rings
are domains. At every point its stalk is an injective map between free modules of the same rank,
so its transpose is injective too (`LinearMap.dualMap_injective_iff_of_finrank_eq`); as the stalk
of the dual morphism `φ^∨ : F^∨ ⟶ E^∨` is the transpose of the stalk of `φ`
(`AlgebraicGeometry.Scheme.Modules.dualStalkLinearEquiv_comp_stalkₗ_pre`), `φ^∨` is again a
monomorphism. When the local rings are moreover Noetherian of dimension at most one, the cokernels
of a square matrix and of its transpose have the same length, the colength of the ideal generated
by the common determinant (`LinearMap.length_quotient_range_dualMap`). So if the cokernel of `φ`
has finite support, the cokernels of `φ` and `φ^∨` have the same Euler characteristic. This works
at singular points as well as regular ones.

## Main declarations

* `FiniteLocallyFreeSheaf.mono_pre_hom_app`: when the local rings are domains, the dual of
  a monomorphism of vector bundles of the same rank is a monomorphism;
* `FiniteLocallyFreeSheaf.length_stalk_cokernel_pre_hom_app` and
  `FiniteLocallyFreeSheaf.eulerCharBelow_cokernel_pre_hom_app`: the cokernels of `φ` and `φ^∨` have
  stalks of the same length, and the same Euler characteristic when the cokernel of `φ` has finite
  support.

## References

* W. Fulton, *Intersection Theory*, Appendix A.2 (cokernel length and determinant).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed AlgebraicGeometry

namespace TauCeti

namespace AlgebraicGeometry

open _root_.AlgebraicGeometry Scheme.Modules

universe u

namespace FiniteLocallyFreeSheaf

variable {X : Scheme.{u}}

/-- **The dual of a monomorphism of vector bundles of the same rank is a monomorphism**, on a
scheme whose local rings are domains: at every point the stalk of `φ^∨ : F^∨ ⟶ E^∨` is the
transpose of the injective stalk of `φ`, a map between free modules of the same rank. -/
theorem mono_pre_hom_app [∀ x : X, IsDomain (X.presheaf.stalk x)]
    {E F : FiniteLocallyFreeSheaf X} (f : E ⟶ F) [Mono f.hom] (hr : ∀ x, E.rank x = F.rank x) :
    Mono ((pre f.hom).app (𝟙_ X.Modules)) := by
  refine (SheafOfModules.mono_iff_forall_injective_stalkMapCommRing (R := X.sheaf) _).mpr
    fun x ↦ ?_
  rw [← Hom.stalkₗ_eq_stalkMapCommRing]
  have hf := ((f.hom.stalkₗ x).dualMap_injective_iff_of_finrank_eq
    (by rw [E.finrank_stalk, F.finrank_stalk, hr])).mpr (f.hom.stalkₗ_injective_of_mono x)
  have h : Function.Injective ((dualStalkLinearEquiv E.obj x).toLinearMap ∘ₗ
      ((pre f.hom).app (𝟙_ X.Modules)).stalkₗ x) := by
    rw [dualStalkLinearEquiv_comp_stalkₗ_pre]
    exact hf.comp (dualStalkLinearEquiv F.obj x).injective
  rw [LinearMap.coe_comp] at h
  exact h.of_comp

/-- Dualizing preserves the length of a cokernel stalk of a map between vector bundles of equal
rank at a point where it is injective, over a Noetherian local domain of dimension at most one:
the stalk of `φ^∨` is the transpose of the stalk of `φ`. In particular the point may be
singular. -/
theorem length_stalk_cokernel_pre_hom_app {E F : FiniteLocallyFreeSheaf X} (f : E ⟶ F) (x : X)
    (hr : E.rank x = F.rank x) [IsDomain (X.presheaf.stalk x)]
    [IsNoetherianRing (X.presheaf.stalk x)] [Ring.KrullDimLE 1 (X.presheaf.stalk x)]
    (hf : Function.Injective (f.hom.stalkₗ x)) :
    Module.length (X.presheaf.stalk x)
        ((cokernel ((pre f.hom).app (𝟙_ X.Modules))).presheaf.stalk x) =
      Module.length (X.presheaf.stalk x) ((cokernel f.hom).presheaf.stalk x) := by
  rw [← (((pre f.hom).app (𝟙_ X.Modules)).cokernelStalkLinearEquiv x).length_eq,
    ← (f.hom.cokernelStalkLinearEquiv x).length_eq]
  -- Transport the cokernel stalk of `φ^∨` to the cokernel of the transpose of the stalk of `φ`.
  let e := Submodule.Quotient.equiv
    (LinearMap.range (((pre f.hom).app (𝟙_ X.Modules)).stalkₗ x))
    (LinearMap.range (f.hom.stalkₗ x).dualMap) (dualStalkLinearEquiv E.obj x) (by
      rw [← LinearMap.range_comp, dualStalkLinearEquiv_comp_stalkₗ_pre, LinearMap.range_comp,
        LinearMap.range_eq_top.mpr (dualStalkLinearEquiv F.obj x).surjective, Submodule.map_top])
  rw [e.length_eq]
  exact (f.hom.stalkₗ x).length_quotient_range_dualMap
    (by rw [E.finrank_stalk, F.finrank_stalk, hr]) hf

/-- On a scheme of dimension at most one locally of finite type over a field whose local rings
are domains, the cokernels of a monomorphism `φ : E ⟶ F` between vector bundles of the same rank
and of its dual `φ^∨ : F^∨ ⟶ E^∨` have the same Euler characteristic when the cokernel of `φ` has
finite support. Properness and regularity are unnecessary. -/
theorem eulerCharBelow_cokernel_pre_hom_app (k : Type u) [Field k]
    [X.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
    [∀ x : X, IsDomain (X.presheaf.stalk x)] (hX : ∀ x : X, Order.coheight x ≤ 1)
    {E F : FiniteLocallyFreeSheaf X} (f : E ⟶ F) [Mono f.hom] (hr : ∀ x, E.rank x = F.rank x)
    (hfin : {x : X | Nontrivial ((cokernel f.hom).presheaf.stalk x)}.Finite) (m : ℕ) :
    eulerCharBelow k X (cokernel ((pre f.hom).app (𝟙_ X.Modules))) (m + 1) =
      eulerCharBelow k X (cokernel f.hom) (m + 1) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  have hlen (x : X) :
      Module.length (X.presheaf.stalk x)
          ((cokernel ((pre f.hom).app (𝟙_ X.Modules))).presheaf.stalk x) =
        Module.length (X.presheaf.stalk x) ((cokernel f.hom).presheaf.stalk x) := by
    have := krullDimLE_of_coheight_le (hX x)
    exact length_stalk_cokernel_pre_hom_app f x (hr x) (f.hom.stalkₗ_injective_of_mono x)
  exact eulerCharBelow_eq_of_length_stalk_eq k _ _ hlen hfin m

end FiniteLocallyFreeSheaf

end AlgebraicGeometry

end TauCeti
