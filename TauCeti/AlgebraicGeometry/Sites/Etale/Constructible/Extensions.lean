/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.Extensions
public import TauCeti.AlgebraicGeometry.Sites.Etale.Constructible
public import TauCeti.AlgebraicGeometry.Sites.Etale.FiniteLisse.Extensions

/-!
# Extensions of constructible étale sheaves

Over a Noetherian coefficient ring, constructible étale sheaves of modules are closed under
extensions (`AlgebraicGeometry.Scheme.constructibleSheaf_isClosedUnderExtensions`). Together with
the closure under kernels, cokernels and isomorphisms and the zero sheaf
(`TauCeti.AlgebraicGeometry.Sites.Etale.Constructible.Kernels`,
`TauCeti.AlgebraicGeometry.Sites.Etale.Constructible`), this makes the constructible sheaves a weak
Serre class of the étale sheaves of `Λ`-modules (Stacks, Tag 02MO): the five closure properties
are the instances of Mathlib's classes `ObjectProperty.ContainsZero`,
`ObjectProperty.IsClosedUnderIsomorphisms`, `ObjectProperty.IsClosedUnderKernels`,
`ObjectProperty.IsClosedUnderCokernels` and `ObjectProperty.IsClosedUnderExtensions`.

As for kernels and cokernels, the statement holds on every scheme. On an open admitting
stratifications for both outer terms of a short exact sequence, their common refinement makes both
finite lisse on every stratum; pullback to a stratum is exact, so the middle term is finite lisse
there by the closure of finite lisse sheaves under extensions
(`CategoryTheory.Sheaf.isClosedUnderExtensions_isFiniteLisse`).

## References

* The Stacks Project, Lemma 59.71.6, Tag 03RZ.
* SGA 4, Exposé IX, §2.
-/

public section

open CategoryTheory Limits AlgebraicGeometry Scheme

universe u

namespace CategoryTheory.Sheaf

variable {X : Scheme.{u}} {Λ : Type u} [Ring Λ] [IsNoetherianRing Λ] {U : X.Opens}

/-- Over a Noetherian coefficient ring, the middle term of a short exact sequence of étale sheaves
whose outer terms are constructible on an open is constructible on that open. -/
theorem IsConstructibleOn.of_shortExact
    {S : ShortComplex (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))} (hS : S.ShortExact)
    (h₁ : S.X₁.IsConstructibleOn U) (h₃ : S.X₃.IsConstructibleOn U) :
    S.X₂.IsConstructibleOn U := by
  obtain ⟨T₁, hT₁⟩ := isConstructibleOn_iff.mp h₁
  obtain ⟨T₃, hT₃⟩ := isConstructibleOn_iff.mp h₃
  refine isConstructibleOn_iff.mpr ⟨T₁.inf T₃, fun i ↦ ?_⟩
  exact ObjectProperty.prop_X₂_of_shortExact _
    (Hom.shortExact_map_smallEtalePullback ((T₁.inf T₃).f i) hS)
    ((T₁.inf_refines_left T₃).isFiniteLisse hT₁ i) ((T₁.inf_refines_right T₃).isFiniteLisse hT₃ i)

end CategoryTheory.Sheaf

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{u}) (Λ : Type u) [Ring Λ] [IsNoetherianRing Λ]

/-- **Extensions of constructible sheaves.** Constructible étale sheaves over a Noetherian
coefficient ring are closed under extensions. -/
instance constructibleSheaf_isClosedUnderExtensions :
    (X.constructibleSheaf Λ).IsClosedUnderExtensions where
  prop_X₂_of_shortExact hS h₁ h₃ :=
    constructibleSheaf_iff.mpr fun U hU ↦
      (constructibleSheaf_iff.mp h₁ U hU).of_shortExact hS (constructibleSheaf_iff.mp h₃ U hU)

end AlgebraicGeometry.Scheme
