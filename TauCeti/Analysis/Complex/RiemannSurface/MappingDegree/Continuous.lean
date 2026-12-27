/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.MappingDegree
public import TauCeti.Geometry.Manifold.Degree.Continuous
public import TauCeti.Geometry.Manifold.Instances.OnePoint.ContinuousSMul

/-!
# Möbius reparametrization and the degree of continuous maps of the Riemann sphere

A Möbius transformation of the Riemann sphere `OnePoint ℂ` has mapping degree one
(`Matrix.ProjectiveSpecialLinearGroup.degree_reindex_complexManifoldOrientation_smul`), and the
mapping degree of continuous maps is multiplicative. So precomposing a continuous map from the
Riemann sphere to an oriented surface with a Möbius transformation does not change its degree. The
statement is
`Matrix.ProjectiveSpecialLinearGroup.continuousDegree_reindex_complexManifoldOrientation_comp_smul`
and for smooth maps it is
`Matrix.ProjectiveSpecialLinearGroup.degree_reindex_complexManifoldOrientation_comp_smul`.

## References

* J. W. Milnor, *Topology from the Differentiable Viewpoint*, University Press of Virginia, 1965,
  §5.
-/

public section

open Module TauCeti
open scoped ContDiff Manifold MatrixGroups TauCeti.ComplexManifold

attribute [local instance] Complex.finrank_real_complex_fact

namespace Matrix.ProjectiveSpecialLinearGroup

/-- **Möbius reparametrization preserves the degree of a continuous map.** For a continuous map `f`
from the Riemann sphere, with its canonical orientation, to a connected oriented boundaryless
surface `P`, precomposing `f` with a Möbius transformation does not change its mapping degree. -/
theorem continuousDegree_reindex_complexManifoldOrientation_comp_smul
    {E H P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace P]
    [ChartedSpace H P] [IsManifold I ∞ P] [T2Space P] [SigmaCompactSpace P] [ConnectedSpace P]
    (o : Manifold.Orientation I P (Fin 2)) (f : C(OnePoint ℂ, P)) (g : PSL(2, ℂ)) :
    continuousDegree ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
        (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex))) o
      (f.comp ⟨(g • ·), continuous_const_smul g⟩) =
      continuousDegree ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
        (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex))) o f := by
  rw [continuousDegree_comp _ ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
      (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex))) o,
    continuousDegree_eq_degree (f := ⟨(g • ·), continuous_const_smul g⟩) _ _
      (contMDiff_const_smul (I := 𝓘(ℝ, ℂ)) (n := ∞) g), ContinuousMap.coe_mk,
    degree_reindex_complexManifoldOrientation_smul, mul_one]

end Matrix.ProjectiveSpecialLinearGroup
