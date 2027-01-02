/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Transgression
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.SurfaceGroup.FundamentalChain
import TauCeti.Geometry.Manifold.DeRham.Integration.Bijective

/-!
# Transgressions over a closed oriented surface

Let `M` be a closed connected oriented surface and `e : S⁺(g, 0) ≃* π₁(M, b₀)` an isomorphism with
the surface group of genus `g`. The value of the cochain of a transgression
(`TauCeti.UniversalCover.Transgression.cochain`) on the fundamental chain of the surface group is
proportional to the integral `∫_M ζ` of the transgressed form, with a factor that is the same for
all two-forms and all transgressions
(`TauCeti.UniversalCover.Transgression.evalFundamentalChain_mul_integralTopForm_comm`).
Indeed, when `∫_M ζ = 0` the form `ζ` is exact, and then the cochain is a coboundary.

## References

* W. M. Goldman, *The symplectic nature of fundamental groups of surfaces*, Advances in
  Mathematics 54 (1984), 200–225, §1.
-/

public section

noncomputable section

open Function
open scoped ContDiff Manifold

namespace TauCeti.UniversalCover.Transgression

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [BoundarylessManifold I M] [ConnectedSpace M]
  [LocallyPathConnectedSpace M] [SemilocallySimplyConnectedSpace M] {b₀ : M}
  {ζ ζ' : SmoothForm I M ℝ 2} (o : Manifold.Orientation I M (Fin 2)) {g : ℕ}
  (e : SurfaceGroup.Orientable g 0 ≃* FundamentalGroup M b₀)

/-- **The value on the fundamental chain is proportional to the integral.** Let `M` be a closed
connected oriented surface whose fundamental group is identified with `S⁺(g, 0)`. For
transgressions `T`, `T'` of two-forms `ζ`, `ζ'`, the values of their cochains on the fundamental
chain are proportional to the integrals of `ζ` and `ζ'`. -/
theorem evalFundamentalChain_mul_integralTopForm_comm (T : Transgression b₀ ζ)
    (T' : Transgression b₀ ζ') (x : UniversalCover b₀) :
    SurfaceGroup.Orientable.evalFundamentalChain (fun γ δ ↦ T.cochain x (e γ) (e δ)) *
        integralTopForm o ζ'.val =
      SurfaceGroup.Orientable.evalFundamentalChain (fun γ δ ↦ T'.cochain x (e γ) (e δ)) *
        integralTopForm o ζ.val := by
  -- The combination `(∫ ζ') ζ - (∫ ζ) ζ'` has integral zero, so it is exact.
  have hex : integralTopForm o ζ'.val • ζ - integralTopForm o ζ.val • ζ' ∈ exactForms I M 2 := by
    rw [mem_exactForms_iff_integralTopForm_eq_zero o, ← SmoothForm.integralTopFormₗ_apply, map_sub,
      map_smul, map_smul, SmoothForm.integralTopFormₗ_apply, SmoothForm.integralTopFormₗ_apply,
      smul_eq_mul, smul_eq_mul, mul_comm, sub_self]
  obtain ⟨c, hc⟩ := ((T.smul _).sub (T'.smul _)).exists_cochain_eq_of_mem_exactForms hex x
  have h := SurfaceGroup.Orientable.evalFundamentalChain_coboundary (c ∘ e)
  simp only [comp_apply, map_mul, ← hc, cochain_sub, cochain_smul] at h
  have hl (r : ℝ) (z : SurfaceGroup.Orientable g 0 → SurfaceGroup.Orientable g 0 → ℝ) :
      SurfaceGroup.Orientable.evalFundamentalChain (fun γ δ ↦ r * z γ δ) =
        r * SurfaceGroup.Orientable.evalFundamentalChain z :=
    (SurfaceGroup.Orientable.map_evalFundamentalChain (AddMonoidHom.mulLeft r) z).symm
  have hs := map_sub SurfaceGroup.Orientable.evalFundamentalChain
    (fun γ δ ↦ integralTopForm o ζ'.val * T.cochain x (e γ) (e δ))
    (fun γ δ ↦ integralTopForm o ζ.val * T'.cochain x (e γ) (e δ))
  rw [hl, hl] at hs
  linear_combination h - hs

end TauCeti.UniversalCover.Transgression
