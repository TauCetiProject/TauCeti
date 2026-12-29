/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Curvature.Central.Circle
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.SpinC
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.HermitianLine.AddCircleProd
public import TauCeti.Topology.VectorBundle.SpinStructure.FirstChernClass

/-!
# `Spinᶜ` structures over `(ℝ / pℤ) × Y` with a determinant connection without circle curvature

Let `Y` be a path-connected smooth manifold without boundary and `s` a smooth `Spinᶜ` structure on a
real vector bundle over `(ℝ / pℤ) × Y` with fibre inner products. Its first Chern class `c₁(s)` is
that of the line of its determinant circle bundle. So if this circle bundle has a connection form
`A'` whose curvature `F_{A'} = i F` satisfies `ι_{∂ₛ} F = 0` for the unit field `∂ₛ = (1, 0)` of the
circle factor, then `c₁(s)` is pulled back from `Y`, two-torsion included. No connection on the
vector bundle is involved.

## Main results

* `TauCeti.SpinCStructure.firstChernClass_mem_range_snd_of_interior_eq_zero`: if `ι_{∂ₛ} F = 0`,
  then `c₁(s)` is pulled back from `Y`.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §3.1.
-/

public section

noncomputable section

open Bundle CategoryTheory CliffordAlgebra MonoidalCategory TauCeti.CliffordAlgebra
  TauCeti.PrincipalBundle
open scoped ContDiff Manifold

namespace TauCeti.SpinCStructure

variable {n : ℕ} [NeZero n]

/-- The proof that the standard form on `ℝⁿ`, `n ≥ 1`, is nonzero, on which `Spinᶜ(n)` depends. -/
local notation "hQn" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0)

variable {EY H : Type} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [FiniteDimensional ℝ EY]
  [TopologicalSpace H] {I : ModelWithCorners ℝ EY H} [I.Boundaryless]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace H Y] [T2Space Y] [IsManifold I ∞ Y]
  [PathConnectedSpace Y] {p : ℝ} [Fact (0 < p)]
  {F : Type*} {E : AddCircle p × Y → Type} [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  (s : SpinCStructure F E n)
  [ContMDiffFiberBundle ∞ (spinCGroup (realCliffordForm n 0)
    (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0))) s.P
    (𝓘(ℝ).prod I) (ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel n) (𝓡 1))]
  {A' : SmoothForm ((𝓘(ℝ).prod I).prod (𝓡 1))
    (ManifoldTotalSpace Circle (spinCDetCircleBundle n
      (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0)) s.P))
    (EuclideanSpace ℝ (Fin 1)) 1}

attribute [local instance 1100] ModuleCat.instLinear in
/-- **A `Spinᶜ` structure whose determinant connection has no circle curvature has a pulled-back
Chern class.** Let `s` be a smooth `Spinᶜ` structure on a real vector bundle over `(ℝ / pℤ) × Y`,
with `Y` path-connected, and `A'` a connection form on its determinant circle bundle with curvature
`F_{A'} = i F`. If `ι_{∂ₛ} F = 0` for the unit field `∂ₛ = (1, 0)` of the circle factor, then
`c₁(s)` is pulled back from `Y`, two-torsion included. -/
theorem firstChernClass_mem_range_snd_of_interior_eq_zero (hA' : IsConnectionForm A')
    (hι : RoughForm.interior (I := 𝓘(ℝ).prod I) (M := AddCircle p × Y) (F := ℝ)
      (fun _ ↦ ((1 : ℝ), (0 : EY))) hA'.circleCurvature.val = 0) :
    (TopCat.of (AddCircle p × Y)).uliftIntegralCohomologyEquiv 2 s.firstChernClass ∈
      LinearMap.range (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℤ)) (k := ℤ)
        (M := 𝟙_ (ModuleCat.{0} ℤ))
        (CartesianMonoidalCategory.snd (TopCat.of (AddCircle p)) (TopCat.of Y)) 2).hom := by
  -- `c₁(s)` is the class of the identity character of the determinant circle bundle.
  have h : s.firstChernClass = characterFirstChernClass (spinCDetCircleBundle n hQn s.P)
      (ContinuousMonoidHom.id Circle) := by
    rw [s.firstChernClass_eq_characterFirstChernClass, characterFirstChernClass_eq_extend,
      characterFirstChernClass_id]
    -- Both sides extend `s.P` along the determinant character, whose underlying homomorphism is
    -- the generic coercion on the left and `ContinuousMonoidHom.toMonoidHom` on the right.
    rfl
  rw [IsConnectionForm.circleCurvature_def] at hι
  rw [h]
  open AssociatedBundle in
  exact uliftIntegralCohomologyEquiv_characterFirstChernClass_mem_range_snd_of_interior_eq_zero
    _ hA' _ hι

end TauCeti.SpinCStructure
