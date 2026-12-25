/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.FiniteCWType
public import TauCeti.Geometry.Manifold.VectorBundle.Holomorphic.CauchyRiemann
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Module
import TauCeti.Geometry.Manifold.VectorBundle.Holomorphic.BundleMap
import TauCeti.Geometry.Manifold.VectorBundle.Holomorphic.FiniteDimensional
import TauCeti.Geometry.Manifold.VectorBundle.Section.FiniteSpan
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.SmoothCokernel
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Surjective
import TauCeti.Geometry.Manifold.VectorBundle.Trivial
import TauCeti.Topology.VectorBundle.Orientation.Complex.EulerClass

/-!
# `∂bar` is onto on globally generated bundles in genus zero

Let `M` be a compact connected Riemann surface with `χ(M) > 0`, that is of genus zero, and let `V`
be a holomorphic vector bundle over `M` which is **globally generated**: its global holomorphic
sections take every value at every point. This file proves that every smooth `V`-valued `(0,1)`-form
is `∂bar` of a smooth section of `V`
(`TauCeti.dbarSmoothL_surjective_of_evalLinearMap_surjective`). In terms of cohomology, `H¹(M, V)`
vanishes.

On complex functions this is the vanishing of the cokernel of a Cauchy–Riemann operator on a line
bundle `L` with `c₁(L)[M] + χ(M) > 0`, for the trivial bundle `L`. It follows for functions with
values in a finite-dimensional vector space, one coordinate at a time
(`TauCeti.dbarSmoothL_trivial_surjective_of_eulerChar_pos`). Finally the holomorphic sections of `V`
form a finite-dimensional space `W`, and evaluation is a holomorphic map onto `V` from the trivial
bundle with fibre `W`, along which surjectivity of `∂bar` descends
(`TauCeti.dbarSmoothL_surjective_of_bundleMap`).

The argument uses neither the splitting of holomorphic bundles over the sphere into line bundles nor
a choice of coordinate on `M`.

## References

* W. Fulton and R. Pandharipande, *Notes on stable maps and quantum cohomology*, in *Algebraic
  geometry, Santa Cruz 1995*, Proc. Sympos. Pure Math. 62, Part 2, AMS (1997), 45–96, Lemma 10 and
  its proof.
* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  AMS Colloquium Publications 52 (2012), Appendix C.1 and Section 3.3.
-/

public section

open Bundle Module Set
open scoped ContDiff ENNReal Manifold TauCeti.ComplexManifold

noncomputable section

namespace TauCeti

variable {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ∞ M] [T2Space M]
  [CompactSpace M] [ConnectedSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

/-- On a compact connected Riemann surface with `χ(M) > 0`, every smooth complex `(0,1)`-form is
`∂bar` of a smooth function. -/
private theorem dbarSmoothL_trivial_complex_surjective (hχ : 0 < eulerChar M) :
    Function.Surjective (dbarSmoothL ℂ (Trivial M ℂ)) := by
  obtain ⟨A⟩ := FiniteBundleAtlas.nonempty (E := ℂ) (M := M) (F := ℂ) (V := Trivial M ℂ)
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  rw [dbarSmoothL_def, IsRealCauchyRiemannOperator.smoothL_surjective_iff_sobolevL_surjective A
    (p := 2) _ _ (by norm_num) (by norm_num)]
  refine IsRealCauchyRiemannOperator.sobolevL_surjective_of_evalFundamentalClass_add_eulerChar_pos
    A _ _ (by norm_num) (by norm_num) ?_
  rwa [complexEulerClass_trivial, map_zero, ULift.zero_down, zero_add]

/-- **`∂bar` is onto on vector-valued functions in genus zero.** On a compact connected Riemann
surface with `χ(M) > 0`, every smooth `(0,1)`-form with values in a finite-dimensional complex
vector space `F` is `∂bar` of a smooth function `M → F`. -/
theorem dbarSmoothL_trivial_surjective_of_eulerChar_pos (hχ : 0 < eulerChar M) :
    Function.Surjective (dbarSmoothL F (Trivial M F)) := by
  intro η
  let b := Module.finBasis ℂ F
  -- The coordinate `c i` and the inclusion `d i` of the `i`-th coordinate line, as holomorphic maps
  -- of trivial bundles.
  let c (i) : Cₛ^∞⟮𝓘(ℂ); F →L[ℂ] ℂ, fun x : M ↦ Trivial M F x →L[ℂ] Trivial M ℂ x⟯ :=
    ⟨fun _ ↦ (LinearMap.toContinuousLinearMap (b.coord i) : F →L[ℂ] ℂ),
      contMDiff_const_trivialHom _⟩
  let d (i) : Cₛ^∞⟮𝓘(ℂ); ℂ →L[ℂ] F, fun x : M ↦ Trivial M ℂ x →L[ℂ] Trivial M F x⟯ :=
    ⟨fun _ ↦ ((ContinuousLinearMap.id ℂ ℂ).smulRight (b i) : ℂ →L[ℂ] F),
      contMDiff_const_trivialHom _⟩
  have hc (i) (x : M) (v : F) := (c i).clmRestrictScalars_smul ℝ x Complex.I v
  choose g hg using fun i ↦ dbarSmoothL_trivial_complex_surjective hχ
    (smoothZeroOneSectionsMap ((c i).clmRestrictScalars ℝ) (hc i) η)
  refine ⟨∑ i, ((d i).clmRestrictScalars ℝ).clmApplyLinearMap (g i), ?_⟩
  rw [map_sum]
  simp_rw [dbarSmoothL_clmApplyLinearMap, hg]
  ext x v
  -- The coordinates of a vector of `F` in the basis `b` recover the vector.
  simp [ContMDiffSection.coe_sum, c, d]

/-- **`∂bar` is onto on globally generated bundles in genus zero.** Let `V` be a holomorphic vector
bundle over a compact connected Riemann surface `M` with `χ(M) > 0`. If the global holomorphic
sections of `V` take every value at every point of `M`, then every smooth `V`-valued `(0,1)`-form is
`∂bar` of a smooth section of `V`. In terms of cohomology, `H¹(M, V) = 0`. -/
theorem dbarSmoothL_surjective_of_evalLinearMap_surjective (hχ : 0 < eulerChar M)
    {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
    [FiberBundle F V] [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
    [∀ x, IsScalarTower ℝ ℂ (V x)] [VectorBundle ℂ F V] [∀ x, IsTopologicalAddGroup (V x)]
    [∀ x, ContinuousSMul ℝ (V x)] [∀ x, ContinuousSMul ℂ (V x)] [ContMDiffVectorBundle ∞ F V 𝓘(ℂ)]
    (hV : ∀ x, Function.Surjective (ContMDiffSection.evalLinearMap 𝓘(ℂ) F ∞ V x)) :
    Function.Surjective (dbarSmoothL F V) := by
  -- The space of holomorphic sections is finite-dimensional; a basis `b` defines a holomorphic map
  -- onto `V` from a trivial bundle.
  let b := Module.finBasis ℂ Cₛ^∞⟮𝓘(ℂ); F, V⟯
  let Φ : Cₛ^∞⟮𝓘(ℂ); (Fin _ → ℂ) →L[ℂ] F, fun x : M ↦ Trivial M (Fin _ → ℂ) x →L[ℂ] V x⟯ :=
    ⟨_, contMDiff_hom_sum_smulRight fun i ↦ (b i).contMDiff⟩
  refine dbarSmoothL_surjective_of_bundleMap Φ (fun x v ↦ ?_)
    (dbarSmoothL_trivial_surjective_of_eulerChar_pos hχ)
  obtain ⟨s, rfl⟩ := hV x v
  refine ⟨b.repr s, ?_⟩
  have h := congrArg (ContMDiffSection.evalLinearMap 𝓘(ℂ) F ∞ V x) (b.sum_repr s)
  rw [map_sum] at h
  simpa [Φ] using h

end TauCeti
