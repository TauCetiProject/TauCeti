/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Trajectory.ModuliSpace
import TauCeti.Geometry.Manifold.IntegralCurve.Regularity
import TauCeti.Geometry.Symplectic.Floer.TimeIndependent.Manifold
import TauCeti.Geometry.Symplectic.Hamiltonian.Gradient

/-!
# Time-independent Floer trajectories of autonomous Hamiltonians are integral curves

Let `ω` be a two-form on a manifold `M`, `J₀` a smooth almost complex structure and `H : M → ℝ` an
autonomous Hamiltonian. A Floer trajectory `u` of `H` for `J₀` which does not depend on `t` is
`u(s, t) = γ(s)` for an integral curve `γ` of `J₀ X_H`. Conversely, when `ω` tames `J₀` and `H`
is `C¹`, every integral curve of `J₀ X_H` converging at both ends gives a Floer trajectory between
the constant loops at its limits. Neither compactness of `M`, weak exactness of `ω` nor smallness of
`H` is needed.

## Main results

* `TauCeti.SmoothTwoForm.IsFloerTrajectory.isMIntegralCurve_of_forall_apply_eq`: a
  time-independent Floer trajectory is an integral curve of `J₀ X_H`.
* `TauCeti.SmoothTwoForm.Tames.isFloerTrajectory_comp_fst`: an integral curve of `J₀ X_H` which
  converges at both ends is a Floer trajectory.

## References

* A. Floer, *Witten's complex and infinite dimensional Morse theory*, J. Differential Geom.
  **30** (1989), 207–221.
* D. Salamon and E. Zehnder, *Morse theory for periodic solutions of Hamiltonian systems and the
  Maslov index*, Comm. Pure Appl. Math. **45** (1992), 1303–1360, Section 7.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M]
  {ω : SmoothTwoForm I M} {H : M → ℝ} {J₀ : SmoothAlmostComplexStructure I M}

/-- **Time-independent Floer trajectories are integral curves.** A Floer trajectory of an autonomous
Hamiltonian `H` which does not depend on `t` is `u(s, t) = γ(s)` for an integral curve `γ` of
`J₀ X_H`. -/
theorem IsFloerTrajectory.isMIntegralCurve_of_forall_apply_eq {x₀ x₁ : ℝ → M} {u : ℝ × ℝ → M}
    (hu : IsFloerTrajectory ω (fun _ ↦ H) (fun _ ↦ J₀.almostComplexStructureAt) x₀ x₁ u)
    (h : ∀ s t, u (s, t) = u (s, 0)) :
    IsMIntegralCurve (fun s ↦ u (s, 0)) fun x ↦ J₀ x (ω.hamiltonianVectorField H x) := by
  obtain ⟨γ, rfl⟩ : ∃ γ : ℝ → M, u = fun z ↦ γ z.1 := ⟨fun s ↦ u (s, 0), funext fun z ↦ h _ _⟩
  refine Manifold.isMIntegralCurve_iff_curveVelocity_eq.2 fun s ↦
    ⟨(hu.contMDiff_one.comp (contMDiff_id.prodMk_space contMDiff_const)
      |>.mdifferentiable one_ne_zero) s, ?_⟩
  exact (isComplexLinearMap_perturbedMFDeriv_comp_fst_iff.1 (hu.isComplexLinearMap (s, 0))).trans
    (J₀.almostComplexStructureAt_apply _ _)

variable [FiniteDimensional ℝ E] [I.Boundaryless]

/-- **Connecting integral curves are Floer trajectories.** Let `ω` tame `J₀`, `H` be `C¹`, and let
`γ` be an integral curve of `J₀ X_H` running from `p` to `q`. Then `(s, t) ↦ γ(s)` is a Floer
trajectory of the autonomous Hamiltonian `H` between the constant loops at `p` and `q`. -/
theorem Tames.isFloerTrajectory_comp_fst (hJ : ω.Tames J₀) (hH : ContMDiff I 𝓘(ℝ) 1 H)
    {γ : ℝ → M}
    (hγ : IsMIntegralCurve γ fun x ↦ J₀ x (ω.hamiltonianVectorField H x)) {p q : M}
    (hp : Tendsto γ atBot (𝓝 p)) (hq : Tendsto γ atTop (𝓝 q)) :
    IsFloerTrajectory ω (fun _ ↦ H) (fun _ ↦ J₀.almostComplexStructureAt) (fun _ ↦ p) (fun _ ↦ q)
      fun z ↦ γ z.1 := by
  have hω := hJ.isNondegenerate
  have hγ₁ : ContMDiff 𝓘(ℝ) I 1 γ := by
    have : IsManifold I (0 + 1 : ℕ) M := .of_le (n := (⊤ : ℕ∞)) (by simp)
    exact_mod_cast Manifold.contMDiff_succ_of_isMIntegralCurve 0 hγ
      (hω.contMDiff_apply_hamiltonianVectorField J₀ (n := 0) (by simp) hH)
  have hv := Manifold.isMIntegralCurve_iff_curveVelocity_eq.1 hγ
  have hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 fun z : ℝ × ℝ ↦ γ z.1 := hγ₁.comp contDiff_fst.contMDiff
  have hfl (z : ℝ × ℝ) := (isComplexLinearMap_perturbedMFDeriv_comp_fst_iff (ω := ω) (H := H)
    (J := J₀.almostComplexStructureAt (γ z.1))).2
      ((hv z.1).2.trans (J₀.almostComplexStructureAt_apply _ _).symm)
  have hdens : Continuous (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ ↦ H) fun z ↦ γ z.1) :=
    hω.continuous_floerEnergyDensity_zero_left (hH.comp contMDiff_snd) hu
  have hnonneg (z : ℝ × ℝ) := floerEnergyDensity_nonneg hω ((hω.tames_iff).1 hJ _) (hfl z)
  refine ⟨⟨⟨hu, fun _ _ ↦ rfl, hfl⟩, fun t ↦ hp.comp tendsto_fst, fun t ↦ hq.comp tendsto_fst⟩,
    ?_, ⟨0, _, (isLoopCylinder_const (γ 0)).isCap⟩⟩
  -- The energy over the strip is `H q - H p`, since `H` increases along `γ`.
  have hmono (s : ℝ) : 0 ≤ mvfderiv I H (γ s) (Manifold.curveVelocity I γ s) := by
    rw [(hv s).2, ← hω.eval₂_hamiltonianVectorField]
    exact hJ.eval₂_nonneg _ _
  refine IntegrableOn.mono_set (t := univ ×ˢ Icc 0 1) ⟨hdens.aestronglyMeasurable, ?_⟩
    (prod_mono subset_rfl Ico_subset_Icc_self)
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hnonneg),
    hω.lintegral_floerEnergyDensity_comp_fst hH hγ₁ hmono hp hq]
  exact ENNReal.ofReal_lt_top

end TauCeti.SmoothTwoForm
