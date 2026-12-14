/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.Projectivization
public import TauCeti.Geometry.Manifold.Projectivization.MFDeriv
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# The smooth antipodal cover of real projective space

The projection from the unit sphere to real projective space is an analytic local
diffeomorphism. Its derivative is the homogeneous-coordinate derivative restricted
to the sphere tangent space. The radial kernel meets that tangent space trivially.

## References

* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Filter Function Metric Set Submodule
open scoped ContDiff LinearAlgebra.Projectivization Manifold Topology

namespace TauCeti.RealProjectiveSpace

variable (n : ℕ)

/-- The antipodal projection onto real projective space is an analytic local diffeomorphism
for the standard affine projective charts. -/
theorem isLocalDiffeomorph_homeomorphProjectivization_comp_mk :
    IsLocalDiffeomorph (𝓡 n) 𝓘(ℝ, Fin n → ℝ) ω
      (homeomorphProjectivization n ∘ mk n) := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let _ : Fact (Module.finrank ℝ E = n + 1) := ⟨by simp [E]⟩
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n + 1) ↦ ℝ)
  let F (x : sphere (0 : E) 1) := e x.val
  have hF : ContMDiff (𝓡 n) 𝓘(ℝ, Fin (n + 1) → ℝ) ω F :=
    e.contDiff.contMDiff.comp contMDiff_coe_sphere
  have hrep (x : sphere (0 : E) 1) :
      ∃ hx : F x ≠ 0, (homeomorphProjectivization n ∘ mk n) x =
        Projectivization.mk ℝ (F x) hx := by
    refine ⟨fun h ↦ ne_zero_of_mem_sphere one_ne_zero x (e.injective (h.trans e.map_zero.symm)), ?_⟩
    simpa only [Function.comp_apply, F, e, PiLp.coe_continuousLinearEquiv] using
      homeomorphProjectivization_mk n x
  have hp : ContMDiff (𝓡 n) 𝓘(ℝ, Fin n → ℝ) ω
      (homeomorphProjectivization n ∘ mk n) :=
    fun x ↦ Projectivization.contMDiffAt_of_eventually_eq_mk (hF x) (.of_forall hrep)
  intro x
  refine isLocalDiffeomorphAt_of_injective_mfderiv (s := univ) hp.contMDiffOn isOpen_univ
    (mem_univ x) BoundarylessManifold.isInteriorPoint (by simp) ?_ (by simp)
  apply LinearMap.ker_eq_bot.mp
  rw [Projectivization.ker_mfderiv_of_eventually_eq_mk
    ((hF x).mdifferentiableAt (by simp)) (.of_forall hrep)]
  rw [Submodule.eq_bot_iff]
  intro v hv
  have hcomp : mfderiv (𝓡 n) 𝓘(ℝ, Fin (n + 1) → ℝ) F x =
      e.toContinuousLinearMap.comp
        (mfderiv (𝓡 n) 𝓘(ℝ, E) ((↑) : sphere (0 : E) 1 → E) x) :=
    ((e.hasFDerivAt (x := (x : E))).hasMFDerivAt.comp x
      (contMDiff_coe_sphere.mdifferentiableAt one_ne_zero).hasMFDerivAt).mfderiv
  let D := mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) x
  have hvker : e (D v) ∈ ℝ ∙ F x := by
    have h : mfderiv (𝓡 n) 𝓘(ℝ, Fin (n + 1) → ℝ) F x v = e (D v) :=
      (DFunLike.congr_fun hcomp v).trans
        (congrArg e ((NormedSpace.fromTangentSpace_apply _ _).symm.trans
          (mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply ((↑) : sphere (0 : E) 1 → E) x v).symm))
    exact h ▸ Submodule.mem_comap.mp hv
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hvker
  have hrad : D v ∈ ℝ ∙ (x : E) :=
    Submodule.mem_span_singleton.mpr ⟨c, e.injective (by simpa only [F, map_smul] using hc)⟩
  have hortho : D v ∈ (ℝ ∙ (x : E))ᗮ := by
    rw [← range_mvfderiv_subtypeVal (E := E) (n := n) x]
    exact ⟨v, rfl⟩
  have hz : D v ∈ (ℝ ∙ (x : E)) ⊓ (ℝ ∙ (x : E))ᗮ := ⟨hrad, hortho⟩
  rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hz
  exact injective_mvfderiv_subtypeVal_sphere (E := E) (n := n) x (hz.trans D.map_zero.symm)

end TauCeti.RealProjectiveSpace
