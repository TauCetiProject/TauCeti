/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Degree.Homological
public import TauCeti.Geometry.Manifold.Instances.MappingTorus.ClosedOrbit.Homology
public import TauCeti.Geometry.Manifold.Orientation.AddCircle
import TauCeti.AlgebraicTopology.Singular.LocalHomology.AddCircle

/-!
# The class of a closed surface covering an orbit torus

Let `x` be a periodic point of period `d > 0` of a diffeomorphism `φ`, and let
`τ : (ℝ / ℤ) × (ℝ / dℤ) → (ℝ / ℤ) × Y_φ` be its orbit torus `(s, θ) ↦ (s, [θ, x])`
(`TauCeti.SmoothMappingTorus.orbitTorus`), whose integral class `τ_*[T]` is the cross product
`[ℝ / ℤ] × [γ]` of the unit circle with the closed orbit `γ` through `x`
(`TauCeti.SmoothMappingTorus.orbitTorusHomologyClass`). A map from a closed surface that factors
through `τ` has as its integral class a multiple of that class, and the multiple is the mapping
degree of the factor: if `v : C → (ℝ / ℤ) × (ℝ / dℤ)` is a smooth map from a compact connected
boundaryless oriented surface with an integral fundamental class `μ`, then

`(τ ∘ v)_* μ = ± deg(v) • [ℝ / ℤ] × [γ]`,

with a sign comparing `μ` with the orientation of `C`
(`TauCeti.SmoothMappingTorus.exists_singularHomologyMap_orbitTorus_comp_eq_smul`). So the covering
multiplicity of a map onto an orbit torus is its integral multiplicity over the orbit-torus class,
the class whose multiples by the number of traversals of a primitive orbit are the classes of the
orbit tori of its iterates (`TauCeti.SmoothMappingTorus.orbitTorusHomologyClass_const_mul`).

The proof applies the degree formula for fundamental classes
(`TauCeti.Manifold.Orientation.exists_singularHomologyMap_int_eq_degree_smul`) to `v` and the
fundamental class `[ℝ / ℤ] × [ℝ / dℤ]` of the parameter torus
(`TauCeti.isFundamentalClass_addCircleProdFundamentalClass`), which `τ` carries to the orbit-torus
class (`TauCeti.SmoothMappingTorus.singularHomologyMap_orbitTorus_addCircleProdFundamentalClass`).

## Main results

* `TauCeti.SmoothMappingTorus.exists_singularHomologyMap_orbitTorus_comp_eq_smul`: a closed surface
  covering an orbit torus by a map of degree `m` has class `± m` times the orbit-torus class.

## References

* J. W. Milnor, *Topology from the Differentiable Viewpoint*, University Press of Virginia, 1965,
  §5 (the degree as a signed count of preimages).
* E.-N. Ionel and T. H. Parker, *Gromov invariants and symplectic maps*, Mathematische Annalen
  314 (1999), 127–158 (multiply covered tori over periodic orbits in `S¹ × Y_φ`).
-/

public noncomputable section

open Module
open scoped Manifold ContDiff

namespace TauCeti.SmoothMappingTorus

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}
  {φ : M ≃ₘ^n⟮I, I⟯ M} {d : ℕ} {x : M}
  {E' H' C : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] [TopologicalSpace C]
  [ChartedSpace H' C] [IsManifold I' ∞ C] [T2Space C] [CompactSpace C] [ConnectedSpace C]

/-- **A closed surface covering an orbit torus has a multiple of its class.** Let `x` be a periodic
point of period `d > 0`, and let `v` be a smooth map from a compact connected boundaryless surface
`C`, with an orientation `o` and an integral fundamental class `μ`, to the parameter torus
`(ℝ / ℤ) × (ℝ / dℤ)`, oriented as the product of the positive orientations of its circles. Then the
composite of `v` with the orbit torus `τ` of `x` sends `μ` to `± deg(v)` times the orbit-torus
class `[ℝ / ℤ] × [γ]`, with a sign `s = ±1` comparing `μ` with `o`. -/
theorem exists_singularHomologyMap_orbitTorus_comp_eq_smul (hE' : finrank ℝ E' = 2)
    [Fact (0 < (d : ℝ))] (hx : Function.IsPeriodicPt φ d x)
    (o : Manifold.Orientation I' C (Fin 2))
    {μ : ((singularChains ℤ).obj (TopCat.of C)).homology 2}
    (hμ : IsFundamentalClass (M := C) (N := ModuleCat.of ℤ ℤ) μ)
    {v : C → UnitAddCircle × AddCircle (d : ℝ)} (hv : ContMDiff I' (𝓘(ℝ).prod 𝓘(ℝ)) ∞ v) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      ContinuousMap.singularHomologyMap ℤ 2
          ⟨orbitTorus φ hx ∘ v, (continuous_orbitTorus hx).comp hv.continuous⟩ μ =
        (s * degree o ((AddCircle.orientation 1).prod (AddCircle.orientation (d : ℝ))) v) •
          orbitTorusHomologyClass hx := by
  obtain ⟨s, hs, h⟩ := Manifold.Orientation.exists_singularHomologyMap_int_eq_degree_smul
    (k := 1) hE' (by simp) o ((AddCircle.orientation 1).prod (AddCircle.orientation (d : ℝ)))
    (f := ⟨v, hv.continuous⟩) hv hμ (isFundamentalClass_addCircleProdFundamentalClass 1 d)
  -- The degree formula is stated in degree `1 + 1`, which is `2`.
  replace h : ContinuousMap.singularHomologyMap ℤ 2 ⟨v, hv.continuous⟩ μ =
      (s * degree o ((AddCircle.orientation 1).prod (AddCircle.orientation (d : ℝ))) v) •
        addCircleProdFundamentalClass 1 d := h
  refine ⟨s, hs, ?_⟩
  have hcomp : (⟨orbitTorus φ hx ∘ v, (continuous_orbitTorus hx).comp hv.continuous⟩ :
      C(C, UnitAddCircle × SmoothMappingTorus φ)) =
      (⟨orbitTorus φ hx, continuous_orbitTorus hx⟩ :
        C(UnitAddCircle × AddCircle (d : ℝ), UnitAddCircle × SmoothMappingTorus φ)).comp
        ⟨v, hv.continuous⟩ := rfl
  rw [hcomp, ContinuousMap.singularHomologyMap_comp, h, map_zsmul,
    singularHomologyMap_orbitTorus_addCircleProdFundamentalClass]

end TauCeti.SmoothMappingTorus
