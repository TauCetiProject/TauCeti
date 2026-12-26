/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.MayerVietoris
public import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveLine.Finite
public import TauCeti.AlgebraicGeometry.Curves.AffineCover
public import TauCeti.AlgebraicGeometry.Curves.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.Modules.InternalHom.FinitePresentation
import TauCeti.AlgebraicGeometry.Cohomology.DimensionOne
import TauCeti.AlgebraicGeometry.Curves.Smooth.Basic
import TauCeti.AlgebraicGeometry.Curves.ProjectiveLine.FiniteCover
import TauCeti.AlgebraicGeometry.Modules.Stalk.Exact

/-!
# Vanishing above degree one and finiteness of quasi-coherent cohomology on a curve

Let `X` be a proper integral curve over a field `k` whose codimension-one local rings are
discrete valuation rings, for instance a smooth proper connected curve. Then `X` is covered by
two affine opens `U` and `V` (`AlgebraicGeometry.Scheme.exists_two_affine_opens`), their
intersection is affine because `X` is separated, and quasi-coherent sheaves on the Noetherian
affine schemes `U`, `V` and `U ∩ V` have no higher cohomology. The Mayer–Vietoris sequence of
the cover then shows that every quasi-coherent sheaf `M` on `X` has `Hⁿ(X, M) = 0` for all
`n ≥ 2`: cohomology vanishes above the dimension of the curve.

Through the long exact cohomology sequence, this vanishing makes `H¹(X, -)` right exact on
quasi-coherent sheaves. For a short exact sequence `0 ⟶ M₁ ⟶ M₂ ⟶ M₃ ⟶ 0` of sheaves of modules
with `M₁` quasi-coherent, the map `H¹(X, M₂) ⟶ H¹(X, M₃)` is surjective. By
`AlgebraicGeometry.Scheme.Modules.cohomologyMap_one_surjective_of_epi_of_topologicalKrullDim_le_one`
epimorphisms of quasi-coherent sheaves are surjective on `H¹`, so a quotient of a quasi-coherent
sheaf with finite-dimensional `H¹` again has finite-dimensional `H¹`. The vanishing of `H²` is also
the vanishing hypothesis in `Scheme.Modules.finrank_cohomology_zero_sub_one_eq_add`; together with
finite-dimensional `H¹` of the first term and finite-dimensional `H⁰` and `H¹` of the middle term,
it makes the Euler characteristic `χ(X, M) = dim H⁰(X, M) - dim H¹(X, M)` additive.

The cohomology of a quasi-coherent sheaf `M` of finite type on `X` is finite-dimensional over `k`
in every degree. A rational function `x ∈ k(X)` transcendental over `k` gives a finite morphism
to the projective line (`AlgebraicGeometry.Scheme.homToProjectiveLine`). The cohomology of a
coherent sheaf on a scheme finite over `ℙ¹_k` is finite-dimensional
(`AlgebraicGeometry.Scheme.Modules.finite_cohomology_of_isFinite_to_projectiveLine`).

Neither a rational point nor a perfect base field is assumed.

## Main results

* `AlgebraicGeometry.Scheme.Modules.subsingleton_cohomology_of_two_le_of_isCurveOver`:
  `Hⁿ(X, M) = 0` for `n ≥ 2` and `M` quasi-coherent on a regular proper curve;
* `AlgebraicGeometry.Scheme.Modules.subsingleton_cohomology_of_two_le_of_smooth_of_connected`:
  the same on a smooth proper connected curve of relative dimension one;
* `AlgebraicGeometry.Scheme.Modules.cohomologyMap_one_surjective_of_isCurveOver`:
  right exactness of `H¹` on such a curve;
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

* R. Hartshorne, *Algebraic Geometry*, Chapter III, Theorem 2.7 (Grothendieck vanishing),
  Theorem 4.5 (Čech computation of quasi-coherent cohomology on a separated Noetherian scheme) and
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

/-- **Vanishing above the dimension of a curve.** On a proper integral curve over a field whose
codimension-one local rings are discrete valuation rings, a quasi-coherent sheaf of modules has
no cohomology in degrees at least two. -/
theorem subsingleton_cohomology_of_two_le_of_isCurveOver (M : X.Modules) [M.IsQuasicoherent]
    (n : ℕ) (hn : 2 ≤ n) : Subsingleton (Cohomology M n) :=
  subsingleton_cohomology_of_two_le_of_isSeparated (R := k) (X.exists_two_affine_opens (k := k)) M
    n hn

/-- On a proper integral curve over a field whose codimension-one local rings are discrete
valuation rings, `H¹` is right exact: for a short exact sequence `0 ⟶ M₁ ⟶ M₂ ⟶ M₃ ⟶ 0` of
sheaves of modules with `M₁` quasi-coherent, `H¹(X, M₂) ⟶ H¹(X, M₃)` is surjective. -/
theorem cohomologyMap_one_surjective_of_isCurveOver {S : ShortComplex X.Modules}
    (hS : S.ShortExact) [S.X₁.IsQuasicoherent] :
    Function.Surjective (cohomologyMap S.g 1) :=
  cohomologyMap_surjective hS 1 2 rfl
    (subsingleton_cohomology_of_two_le_of_isCurveOver k S.X₁ 2 le_rfl)

omit [∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X))] in
/-- On a proper integral curve over a field, a quotient of a quasi-coherent sheaf of modules with
finite-dimensional `H¹` again has finite-dimensional `H¹`. -/
theorem finiteDimensional_cohomology_one_of_epi_of_isCurveOver {M N : X.Modules}
    [M.IsQuasicoherent] [N.IsQuasicoherent] (f : M ⟶ N) [Epi f]
    [FiniteDimensional k (Cohomology M 1)] : FiniteDimensional k (Cohomology N 1) := by
  have : IsNoetherian X := Scheme.IsCurveOver.isNoetherian k X
  have : X.IsSeparated := .of_isSeparated (X ↘ Spec (.of k))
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
  have : X.IsSeparated := .of_isSeparated (X ↘ Spec (.of k))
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
/-- **Vanishing above the dimension of a smooth curve.** On a smooth proper connected curve of
relative dimension one over any field, a quasi-coherent sheaf of modules has no cohomology in
degrees at least two. -/
theorem subsingleton_cohomology_of_two_le_of_smooth_of_connected [IsProper (X ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))] [ConnectedSpace X] (M : X.Modules)
    [M.IsQuasicoherent] (n : ℕ) (hn : 2 ≤ n) : Subsingleton (Cohomology M n) :=
  subsingleton_cohomology_of_two_le_of_isSeparated (R := k)
    (X.exists_two_affine_opens_of_smooth (k := k)) M n hn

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
