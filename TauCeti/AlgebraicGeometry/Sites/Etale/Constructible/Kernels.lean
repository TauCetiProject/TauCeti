/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.Kernels
public import TauCeti.AlgebraicGeometry.Sites.Etale.Constructible
public import TauCeti.AlgebraicGeometry.Sites.Etale.FiniteLisse.Kernels

/-!
# Kernels and cokernels of constructible étale sheaves

Constructible étale module sheaves are closed under cokernels over any coefficient ring,
and under kernels over a Noetherian coefficient ring. The statements hold on every scheme:
constructibility is checked on affine opens, with no global finiteness hypothesis on the base.
On an open admitting stratifications for both sheaves, their common refinement makes both
sheaves finite lisse on every stratum. Exactness of étale inverse image then reduces the
assertions to kernels and cokernels of finite lisse sheaves.

The closure instances use Mathlib's `ObjectProperty` API, so kernels and cokernels in the full
subcategory of constructible sheaves are created by its inclusion into all module sheaves.
These closure properties are part of the weak Serre condition used to form constructible
derived categories; closure under extensions is proved in
`TauCeti.AlgebraicGeometry.Sites.Etale.Constructible.Extensions`.

## References

* The Stacks Project, Lemma 59.71.6, Tag 03RZ.
* SGA 4, Exposé IX, §2.
-/

public section

open CategoryTheory Limits AlgebraicGeometry Scheme

universe u

namespace CategoryTheory.Sheaf

variable {X : Scheme.{u}} {Λ : Type u} [Ring Λ]
  {F G : Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ)} {U : X.Opens}

/-- Over a Noetherian coefficient ring, the kernel of a morphism between sheaves constructible
on an open is constructible on that open. -/
theorem IsConstructibleOn.kernel [IsNoetherianRing Λ]
    (hF : F.IsConstructibleOn U) (hG : G.IsConstructibleOn U) (φ : F ⟶ G) :
    (kernel φ).IsConstructibleOn U := by
  obtain ⟨S, hS⟩ := isConstructibleOn_iff.mp hF
  obtain ⟨T, hT⟩ := isConstructibleOn_iff.mp hG
  refine isConstructibleOn_iff.mpr ⟨S.inf T, fun i ↦ ?_⟩
  let P := ((S.inf T).f i).smallEtalePullback (ModuleCat.{u} Λ)
  exact (((S.inf_refines_left T).isFiniteLisse hS i).kernel
    ((S.inf_refines_right T).isFiniteLisse hT i) (P.map φ)).of_iso
      (PreservesKernel.iso P φ).symm

/-- The cokernel of a morphism between sheaves constructible on an open is constructible
on that open, over any coefficient ring. -/
theorem IsConstructibleOn.cokernel
    (hF : F.IsConstructibleOn U) (hG : G.IsConstructibleOn U) (φ : F ⟶ G) :
    (cokernel φ).IsConstructibleOn U := by
  obtain ⟨S, hS⟩ := isConstructibleOn_iff.mp hF
  obtain ⟨T, hT⟩ := isConstructibleOn_iff.mp hG
  refine isConstructibleOn_iff.mpr ⟨S.inf T, fun i ↦ ?_⟩
  let P := ((S.inf T).f i).smallEtalePullback (ModuleCat.{u} Λ)
  exact (((S.inf_refines_left T).isFiniteLisse hS i).cokernel
    ((S.inf_refines_right T).isFiniteLisse hT i) (P.map φ)).of_iso
      (PreservesCokernel.iso P φ).symm

end CategoryTheory.Sheaf

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{u}) (Λ : Type u) [Ring Λ]

/-- Constructible étale sheaves over a Noetherian coefficient ring are closed under ambient
kernels. -/
instance constructibleSheaf_isClosedUnderKernels [IsNoetherianRing Λ] :
    (X.constructibleSheaf Λ).IsClosedUnderKernels where
  kernels_le := by
    rintro _ ⟨φ, k, hk, hF, hG⟩
    exact (X.constructibleSheaf Λ).prop_of_iso (limit.isoLimitCone ⟨k, hk⟩)
      (constructibleSheaf_iff.mpr fun U hU ↦
        (constructibleSheaf_iff.mp hF U hU).kernel (constructibleSheaf_iff.mp hG U hU) φ)

/-- Constructible étale sheaves over any coefficient ring are closed under ambient cokernels. -/
instance constructibleSheaf_isClosedUnderCokernels :
    (X.constructibleSheaf Λ).IsClosedUnderCokernels where
  cokernels_le := by
    rintro _ ⟨φ, k, hk, hF, hG⟩
    exact (X.constructibleSheaf Λ).prop_of_iso (colimit.isoColimitCocone ⟨k, hk⟩)
      (constructibleSheaf_iff.mpr fun U hU ↦
        (constructibleSheaf_iff.mp hF U hU).cokernel (constructibleSheaf_iff.mp hG U hU) φ)

end AlgebraicGeometry.Scheme
