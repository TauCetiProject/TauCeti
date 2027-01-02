/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Orientation.Sphere.Basic
public import TauCeti.Topology.VectorBundle.Orientation.SectionOrthogonal
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic

/-!
# The Euler class of the unit sphere and the radial field

Let `E` be an oriented real inner product space of dimension at least two, with unit sphere `S`.
The differential of the inclusion `S → E` identifies the tangent space at `u` with `u^⊥`
(`TauCeti.sphereTangentEquiv`), so the tangent bundle of `S` is the orthogonal complement of the
radial section `u ↦ u` of the trivial bundle `S × E`. For the outward-normal orientation of the
sphere (`Orientation.sphereOrientation`) the identification matches the orientation of `u^⊥` for
which `u` followed by a positive basis is a positive basis of `E`, so the two Euler classes agree.

## Main results

* `Orientation.eulerClass_sphereOrientation`: the Euler class of the tangent bundle of the oriented
  unit sphere is the Euler class of the orthogonal complement of the radial section.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §9 (the Euler class).
-/

public section

open Bundle Metric Module
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n : ℕ} [Fact (finrank ℝ E = n + 1 + 1)]

/-- **The tangent bundle of the unit sphere is the orthogonal complement of the radial field.** For
an oriented real inner product space `E`, the Euler class of the tangent bundle of the unit sphere
with its outward-normal orientation is the Euler class of the orthogonal complement of the section
`u ↦ u` of the trivial bundle with fibre `E`. -/
theorem _root_.Orientation.eulerClass_sphereOrientation (o : Orientation ℝ E (Fin (n + 1 + 1)))
    (hR : Continuous fun u : sphere (0 : E) 1 ↦
      (⟨u, (u : E)⟩ : TotalSpace E (Bundle.Trivial (sphere (0 : E) 1) E))) :
    o.sphereOrientation.toVectorBundleOrientation.eulerClass finrank_euclideanSpace_fin =
      (VectorBundleOrientation.trivial (sphere (0 : E) 1) o).orthogonalEulerClass hR
        (fun u ↦ ne_zero_of_mem_unit_sphere u) Fact.out := by
  refine VectorBundleOrientation.eulerClass_eq_orthogonalEulerClass _ hR _ _ _ _
    (fun u ↦ (sphereTangentEquiv u).toLinearEquiv) ?_ fun u ↦ ?_
  · exact (Bundle.Trivial.homeomorphProd (sphere (0 : E) 1) E).symm.continuous.comp
      ((FiberBundle.continuous_proj _ _).prodMk
        (contMDiff_coe_sphereTangentEquiv (m := 0)).continuous)
  · have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ (n + 1)
    let b := (o.sphereOrientation.orientationAt u).someBasis
      (o.sphereOrientation.finrank_tangentSpace_eq u).symm
    have hb : b.orientation = o.sphereOrientation.orientationAt u :=
      Orientation.someBasis_orientation _ _
    have hli := LinearIndependent.finCons_mvfderiv_coe_sphere u b.linearIndependent
    let c := basisOfLinearIndependentOfCardEqFinrank hli
      (by rw [Fintype.card_fin, (Fact.out : finrank ℝ E = n + 1 + 1)])
    have hc : ⇑c = Fin.cons (u : E)
        fun i ↦ mvfderiv (𝓡 (n + 1)) ((↑) : sphere (0 : E) 1 → E) u (b i) :=
      coe_basisOfLinearIndependentOfCardEqFinrank _ _
    refine ⟨b, c, hb.trans (o.sphereOrientation.toVectorBundleOrientation_apply u).symm, ?_, ?_,
      fun i ↦ ?_⟩
    · rw [VectorBundleOrientation.trivial_apply]
      refine Orientation.volumeForm_apply_pos_iff.1 ?_
      rw [hc]
      exact (o.orientation_eq_orientationAt_sphereOrientation_iff b).1 hb
    · rw [hc, Fin.cons_zero]
    · rw [hc, Fin.cons_succ]
      exact mvfderiv_subtypeVal_sphere_eq_sphereTangentEquiv u (b i)

end TauCeti
