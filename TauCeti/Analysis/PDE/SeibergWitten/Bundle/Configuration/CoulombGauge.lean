/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.CoordinateDeriv
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Configuration.Basic
public import TauCeti.Geometry.Manifold.DeRham.Harmonic
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Affine.Circle
import TauCeti.Geometry.Manifold.Riemannian.CoulombGauge.HarmonicPart

/-!
# Coulomb representatives of Seiberg–Witten configurations

Let `X` be a closed connected oriented Riemannian four-manifold with a smooth `Spinᶜ` structure, and
let `A'` be a connection form on the determinant circle bundle. A configuration `(A, ψ)` has
`A = A' + i θ` for a unique real one-form `θ`, and a gauge transformation `u` replaces `θ` by
`θ - 2 (-i dlog u)`. The homotopy class of `u` and a factor `exp (i f)` can be chosen so that the
new `θ` is coclosed and its `L²` pairing with each harmonic one-form is bounded independently of
the configuration. The configuration does not have to solve the Seiberg–Witten equations.

## Main results

* `TauCeti.SpinCStructure.exists_bound_forall_exists_smul_connection_eq_and_codifferential_eq_zero`:
  every configuration is gauge equivalent to one in Coulomb gauge with bounded harmonic part.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, Chapter 5.
-/

public section

noncomputable section

open Bundle Module CliffordAlgebra CliffordAlgebra.spinCGroup TauCeti.CliffordAlgebra
  TauCeti.PrincipalBundle
open scoped Manifold ContDiff

namespace TauCeti.SpinCStructure

/-- The proof that the standard form on `ℝ⁴` is nonzero, on which `Spinᶜ(4)` depends. -/
local notation "hpos" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)
local notation "SpinC" => spinCGroup (realCliffordForm 4 0) hpos

local notation "IC" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel 4) (𝓡 1)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)}
  {hQ : ∀ v, Q v = -‖v‖ ^ 2} {b : OrthonormalBasis (Fin 4) ℝ V}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)}
  {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (CoordinateSpace n) X]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ X] [T2Space X] [CompactSpace X]
  [PathConnectedSpace X] [MeasurableSpace X] [BorelSpace X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  {s : SpinCStructure (CoordinateSpace n)
    (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) 4}
  [ContMDiffFiberBundle ∞ SpinC s.P 𝓘(ℝ, CoordinateSpace n) IC]

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

-- The Riemannian volume is defined for a continuous metric, which the smooth one is.
attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

/-- **Coulomb representatives of configurations.** On a closed connected oriented Riemannian
four-manifold, relative to a connection form `A'` there are bounds `C α`, one for each harmonic
one-form `α`, such that every configuration is gauge equivalent to one with connection `A' + i θ`,
`d*θ = 0` and `|∫ ⟨θ, α⟩| ≤ C α` for all `α`. The bounds do not depend on the configuration. -/
theorem exists_bound_forall_exists_smul_connection_eq_and_codifferential_eq_zero
    (om : Manifold.Orientation I₀ X (Fin (2 + 2)))
    {A' : SmoothForm (𝓘(ℝ, CoordinateSpace n).prod (𝓡 1))
      (ManifoldTotalSpace Circle (spinCDetCircleBundle 4 hpos s.P)) (EuclideanSpace ℝ (Fin 1)) 1}
    (hA' : IsConnectionForm A') :
    ∃ C : harmonicForms om (show 0 + 1 + 3 = 2 + 2 from rfl) → ℝ,
      ∀ c : s.MonopoleConfiguration o hQ b ρ hρ I₀,
      ∃ (u : C^∞⟮I₀, X; 𝓡 1, Circle⟯) (θ : SmoothForm I₀ X ℝ 1),
        (u • c).connection.val = A' +
          SmoothForm.mpullback _ (ManifoldTotalSpace.contMDiff_proj ∞ Circle _ I₀ (𝓡 1))
            (SmoothForm.mapCoeff realToCircleLieAlgebra θ) ∧
        SmoothForm.codifferential om (show 0 + 1 + 3 = 2 + 2 from rfl) θ = 0 ∧
        ∀ α, |∫ x, alternatingFormInner (TangentSpace I₀ x) 1 (θ.val x) (α.val.val x)
          ∂riemannianVolume I₀ X| ≤ C α := by
  obtain ⟨C, hC⟩ := exists_bound_forall_exists_codifferential_sub_smul_circleLogDeriv_eq_zero om
    (show 0 + 1 + 1 + 2 = 2 + 2 from rfl) (show 0 + 1 + 3 = 2 + 2 from rfl) two_pos
  refine ⟨C, fun c ↦ ?_⟩
  obtain ⟨θ, hθ, -⟩ :=
    hA'.existsUnique_eq_add_mpullback_proj_mapCoeff c.connection.isConnectionForm
  obtain ⟨u, hu, hα⟩ := hC θ
  refine ⟨u, θ - (2 : ℝ) • u.circleLogDeriv, ?_, hu, hα⟩
  have h : θ - (2 : ℝ) • u.circleLogDeriv = θ + (-2 : ℝ) • u.circleLogDeriv := by module
  rw [MonopoleConfiguration.coe_connection_smul, hθ, add_assoc, ← map_add, ← map_add, h]

end TauCeti.SpinCStructure
