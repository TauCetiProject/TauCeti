/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveLine.Finite
public import TauCeti.AlgebraicGeometry.Curves.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.Modules.InternalHom.FinitePresentation
import TauCeti.AlgebraicGeometry.Cohomology.DimensionOne
import TauCeti.AlgebraicGeometry.Curves.Smooth.Basic
import TauCeti.AlgebraicGeometry.Curves.ProjectiveLine.FiniteCover
import TauCeti.AlgebraicGeometry.Modules.Stalk.Exact
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular

/-!
# Quotients and finiteness of coherent cohomology on a curve

Let `X` be a proper integral curve over a field `k`. It is a Noetherian scheme of dimension one, so
every sheaf of modules `M` on `X` has `Hⁿ(X, M) = 0` for all `n ≥ 2`
(`AlgebraicGeometry.Scheme.Modules.subsingleton_cohomology_of_two_le_of_topologicalKrullDim_le_one`).
Hence `H¹(X, -)` is right exact, and by
`AlgebraicGeometry.Scheme.Modules.cohomologyMap_one_surjective_of_epi_of_topologicalKrullDim_le_one`
epimorphisms of sheaves of modules are surjective on `H¹`, so a quotient of a sheaf of modules with
finite-dimensional `H¹` again has finite-dimensional `H¹`. The vanishing of `H²` is also
the vanishing hypothesis in `Scheme.Modules.finrank_cohomology_zero_sub_one_eq_add`; together with
finite-dimensional `H¹` of the first term and finite-dimensional `H⁰` and `H¹` of the middle term,
it makes the Euler characteristic `χ(X, M) = dim H⁰(X, M) - dim H¹(X, M)` additive.

Suppose moreover that the codimension-one local rings of `X` are discrete valuation rings, for
instance that `X` is a smooth proper connected curve. The cohomology of a quasi-coherent sheaf `M`
of finite type on `X` is then finite-dimensional over `k` in every degree. A rational function
`x ∈ k(X)` transcendental over `k` gives a finite morphism to the projective line
(`AlgebraicGeometry.Scheme.homToProjectiveLine`). The cohomology of a coherent sheaf on a scheme
finite over `ℙ¹_k` is finite-dimensional
(`AlgebraicGeometry.Scheme.Modules.finite_cohomology_of_isFinite_to_projectiveLine`).

Neither a rational point nor a perfect base field is assumed.

## Main results

* `AlgebraicGeometry.Scheme.Modules.finiteDimensional_cohomology_one_of_epi_of_isCurveOver`:
  finite-dimensionality of `H¹` passes to quotients;
* `AlgebraicGeometry.Scheme.Modules.subsingleton_cohomology_one_ihom_of_mono`:
  the vanishing of `H¹(X, 𝓗om(-, G))` passes to coherent subsheaves, on a curve which may be
  singular;
* `AlgebraicGeometry.Scheme.Modules.finiteDimensional_cohomology_of_isCurveOver` and
  `AlgebraicGeometry.Scheme.Modules.finiteDimensional_cohomology_of_smooth_of_connected`:
  `Hⁿ(X, M)` is finite-dimensional for `M` quasi-coherent of finite type, on a regular proper curve
  and on a smooth proper connected curve.

## References

* R. Hartshorne, *Algebraic Geometry*, Chapter III, Theorem 2.7 (Grothendieck vanishing) and
  Theorem 5.2 (finiteness of cohomology on projective schemes, here for curves).
-/

public section

open CategoryTheory Limits AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

section IsCurveOver

variable (k) [X.IsCurveOver k]
  [∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X))]

include k

omit [∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X))] in
/-- On a proper integral curve over a field, a quotient of a sheaf of modules with
finite-dimensional `H¹` again has finite-dimensional `H¹`. -/
theorem finiteDimensional_cohomology_one_of_epi_of_isCurveOver {M N : X.Modules}
    (f : M ⟶ N) [Epi f] [FiniteDimensional k (Cohomology M 1)] :
    FiniteDimensional k (Cohomology N 1) := by
  have : IsNoetherian X := Scheme.IsCurveOver.isNoetherian k X
  apply Module.Finite.of_surjective (cohomologyMapBaseLinear k X f 1)
  simpa only [coe_cohomologyMapBaseLinear] using
    cohomologyMap_one_surjective_of_epi_of_topologicalKrullDim_le_one
      (Scheme.IsCurveOver.topologicalKrullDim_eq_one k).le f

omit [∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X))] in
/-- On a curve over `k`, which may be singular, let `i : K ⟶ P` be a monomorphism of coherent
sheaves. If `H¹(X, 𝓗om(P, G))` vanishes, so does `H¹(X, 𝓗om(K, G))`: the restriction map
`𝓗om(P, G) ⟶ 𝓗om(K, G)` is surjective at the generic point, hence surjective on `H¹`. -/
theorem subsingleton_cohomology_one_ihom_of_mono
    {K P G : X.Modules} [K.IsFinitePresentation] [P.IsFinitePresentation]
    [G.IsFinitePresentation] (i : K ⟶ P) [Mono i]
    (h : Subsingleton (Cohomology ((ihom P).obj G) 1)) :
    Subsingleton (Cohomology ((ihom K).obj G) 1) := by
  have : IsNoetherian X := Scheme.IsCurveOver.isNoetherian k X
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace (X ↘ Spec (.of k))
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective (K := X.functionField)
    (i.stalkₗ (genericPoint X))
    (LinearMap.ker_eq_bot.2 (Hom.stalkₗ_injective_of_mono i (genericPoint X)))
  exact (cohomologyMap_one_surjective_of_surjective_stalkₗ_genericPoint
    (Scheme.IsCurveOver.topologicalKrullDim_eq_one k).le ((MonoidalClosed.pre i).app G)
    (stalkₗ_pre_app_surjective i G _ r hr)).subsingleton

/-- **Finiteness of coherent cohomology on a curve.** On a proper integral curve over a field `k`
whose codimension-one local rings are discrete valuation rings, the cohomology of a quasi-coherent
sheaf of modules of finite type is finite-dimensional over `k` in every degree. -/
theorem finiteDimensional_cohomology_of_isCurveOver (M : X.Modules) [M.IsQuasicoherent]
    [M.IsFiniteType] (n : ℕ) : FiniteDimensional k (Cohomology M n) := by
  have hF := IsCurveOver.isFunctionField (k := k) (X := X)
  obtain ⟨_, hx⟩ := hF.exists_transcendental
  exact finite_cohomology_of_isFinite_to_projectiveLine k (Scheme.homToProjectiveLine hx) M n

end IsCurveOver

variable (k) in
/-- **Finiteness of coherent cohomology on a smooth curve.** On a smooth proper connected curve of
relative dimension one over any field `k`, the cohomology of a quasi-coherent sheaf of modules of
finite type is finite-dimensional over `k` in every degree. -/
theorem finiteDimensional_cohomology_of_smooth_of_connected [IsProper (X ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))] [ConnectedSpace X] (M : X.Modules)
    [M.IsQuasicoherent] [M.IsFiniteType] (n : ℕ) : FiniteDimensional k (Cohomology M n) := by
  have := IsCurveOver.of_smooth_of_connected k X
  have := SmoothOfRelativeDimension.smooth 1 (X ↘ Spec (.of k))
  have := isDiscreteValuationRing_stalk_of_smooth k (X := X)
  exact finiteDimensional_cohomology_of_isCurveOver k M n

end AlgebraicGeometry.Scheme.Modules
