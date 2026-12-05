/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.ComplexTangentBundle
public import TauCeti.Topology.VectorBundle.Complex.CylinderClutching

/-!
# Frames of the complex tangent bundle along loops

An almost complex structure `J` on a manifold `M` makes the tangent bundle a complex vector bundle
`(TM, J)` (`TauCeti.ContMDiffAlmostComplexStructure.toContinuousComplexStructure`), and a
real-linear isomorphism `G ≃ T_b M` from a complex normed space carrying multiplication by `i` to
`J` is a complex-linear isomorphism onto its fibre at `b`
(`TauCeti.ContMDiffAlmostComplexStructure.complexFrame`). This file shows that a periodic family of
such real frames along a loop, continuous into the tangent bundle, is a frame of `(TM, J)` along the
loop in the sense of `TauCeti.IsLoopFrame`
(`TauCeti.ContMDiffAlmostComplexStructure.isLoopFrame_complexFrame`): this is the form in which
frames of the tangent bundle along the loops of a cylinder enter its relative first Chern number,
`TauCeti.cylinderClutchingNumber`.
-/

public section

noncomputable section

open Bundle Module
open scoped ContDiff

namespace TauCeti.ContMDiffAlmostComplexStructure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ∞} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
  [FiniteDimensional ℂ G] [Fact (finrank ℝ E = 2 * finrank ℂ G)]

/-- **Complex frames along a loop.** A family of real frames `χ t : G ≃ T_(γ t) M` along a loop
`γ`, continuous into the tangent bundle, complex linear for `J` and taking the same values at
`t = 0` and `t = 1`, gives a frame `t ↦ J.complexFrame (χ t) _` of the complex vector bundle
`(TM, J)` along the loop. -/
theorem isLoopFrame_complexFrame (J : ContMDiffAlmostComplexStructure I n M)
    {γ : unitInterval → M} (hγ : γ 1 = γ 0) {χ : ∀ t, G ≃L[ℝ] TangentSpace I (γ t)}
    (hχ : Continuous fun q : unitInterval × G ↦ (⟨γ q.1, χ q.1 q.2⟩ : TangentBundle I M))
    (hχJ : ∀ t v, χ t (Complex.I • v) = J (γ t) (χ t v)) (hχp : ∀ v, χ 0 v = χ 1 v) :
    IsLoopFrame γ fun t ↦ J.complexFrame (χ t) (hχJ t) :=
  ⟨J.continuous_complexFrame hχ hχJ, fun v ↦
    J.mk_complexFrame_eq_mk_complexFrame _ _ (TotalSpace.ext hγ (heq_of_eq (hχp v).symm))⟩

end TauCeti.ContMDiffAlmostComplexStructure
