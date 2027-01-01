/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Trajectory.ModuliSpace
import TauCeti.Geometry.Symplectic.Floer.LoopEnergy
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Area
import TauCeti.Geometry.Symplectic.Hamiltonian.Gradient
import TauCeti.Geometry.Symplectic.Hamiltonian.PeriodicOrbit
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Floer trajectories of small autonomous Hamiltonians on closed manifolds

Let `(M, ω)` be a closed weakly exact symplectic manifold, `J₀` a smooth almost complex structure
tamed by `ω`, and `H : M → ℝ` a smooth function. For small `ε > 0` every Floer trajectory `u` of the
autonomous Hamiltonian `ε H` and the constant family `J₀` is independent of `t`, and runs between
constant loops at critical points of `H`
(`TauCeti.SmoothTwoForm.Tames.exists_pos_forall_apply_eq_of_isFloerTrajectory_smul`). Neither
nondegeneracy of the critical points of `H` nor compatibility of `J₀` with `ω` is assumed.

## The proof

The argument compares the area of `u` with the energy of its loops, and does not use the linearized
operator. The estimate on loops needs no derivative bounds on `u`; the behaviour of `u` at its ends
comes from the compactness theory of Floer trajectories in a closed manifold.

* The one-form `v ↦ ω(J₀ X_H, v)` integrates along a loop `γ` to at most
  `C ∫ ω(γ', J₀ γ')`, with `C` independent of `γ`
  (`TauCeti.SmoothTwoForm.Tames.exists_nonneg_forall_abs_integral_apply_curveVelocity_le`).
* By the Floer equation `∂ₛu = -J₀ (∂ₜu - ε X_H)`, the area density `ω(∂ₛu, ∂ₜu)` is
  `ω(∂ₜu, J₀ ∂ₜu) + ε ω(J₀ X_H, ∂ₜu)`
  (`TauCeti.SmoothTwoForm.eval₂_mfderiv_eq_of_isComplexLinearMap`). Integrating over a loop, the
  area is at least `(1 - ε C) ∫ ω(∂ₜu, J₀ ∂ₜu) dt`, which is nonnegative when `ε C < 1`.
* For small `ε` the one-periodic orbits of `ε H` are constant loops, of cap area `0`, so the total
  area of `u` is `0` (`TauCeti.SmoothTwoForm.IsFloerTrajectory.tendsto_rectangleIntegral`). Hence
  the area of every loop vanishes, and with it `ω(∂ₜu, J₀ ∂ₜu)`, so that `∂ₜu = 0`.

## Main definitions

* `TauCeti.SmoothTwoForm.HasTimeIndependentFloerTrajectories`: all Floer trajectories of an
  autonomous Hamiltonian are time-independent.

## Main results

* `TauCeti.SmoothTwoForm.Tames.exists_pos_forall_apply_eq_of_isFloerTrajectory_smul`,
  `TauCeti.SmoothTwoForm.Tames.exists_pos_forall_hasTimeIndependentFloerTrajectories_smul`: the
  Floer trajectories of a small autonomous Hamiltonian are time-independent.

## References

* A. Floer, *Witten's complex and infinite dimensional Morse theory*, J. Differential Geom.
  **30** (1989), 207–221 (the Floer trajectories of a small autonomous Hamiltonian are gradient
  lines).
* D. Salamon and E. Zehnder, *Morse theory for periodic solutions of Hamiltonian systems and the
  Maslov index*, Comm. Pure Appl. Math. **45** (1992), 1303–1360, Section 7.
* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 10.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M]
  {ω : SmoothTwoForm I M} {H : M → ℝ} {J₀ : SmoothAlmostComplexStructure I M}

/-! ### Time-independence -/

/-- All Floer trajectories of the autonomous Hamiltonian `H` for the almost complex structure `J₀`
are **time-independent**: `u(s, t)` does not depend on `t`. -/
def HasTimeIndependentFloerTrajectories (ω : SmoothTwoForm I M) (H : M → ℝ)
    (J₀ : SmoothAlmostComplexStructure I M) : Prop :=
  ∀ ⦃x₀ x₁ : ℝ → M⦄ ⦃u : ℝ × ℝ → M⦄,
    IsFloerTrajectory ω (fun _ ↦ H) (fun _ ↦ J₀.almostComplexStructureAt) x₀ x₁ u →
      ∀ s t, u (s, t) = u (s, 0)

/-- The Floer trajectories of `H` are time-independent when `u(s, t) = u(s, 0)` for all of them. -/
theorem hasTimeIndependentFloerTrajectories_iff :
    ω.HasTimeIndependentFloerTrajectories H J₀ ↔ ∀ ⦃x₀ x₁ : ℝ → M⦄ ⦃u : ℝ × ℝ → M⦄,
      IsFloerTrajectory ω (fun _ ↦ H) (fun _ ↦ J₀.almostComplexStructureAt) x₀ x₁ u →
        ∀ s t, u (s, t) = u (s, 0) :=
  Iff.rfl

/-! ### Loops of a solution of the Floer equation -/

variable {ε C : ℝ} {u : ℝ × ℝ → M}

/-- **The area of a loop of a solution dominates its energy.** Let `u` solve the Floer equation of
the autonomous Hamiltonian `ε H`, `ε ≥ 0`. If the integral of the one-form `ω(J₀ X_H, ·)` along the
loop `γ = u(s, ·)` is at most `C` times the energy `∫ ω(γ', J₀ γ')`, then the area
`∫ ω(∂ₛu, ∂ₜu) dt` is at least `1 - ε C` times that energy. -/
private theorem one_sub_mul_integral_le (hε : 0 ≤ ε) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u)
    (hfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J₀.almostComplexStructureAt (u z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ ↦ ε • H) u z).toLinearMap) {s : ℝ}
    (hC : |∫ t in 0..1, ω.eval₂ (u (s, t)) (J₀ (u (s, t)) (ω.hamiltonianVectorField H (u (s, t))))
        (Manifold.curveVelocity I (fun t ↦ u (s, t)) t)| ≤
      C * ∫ t in 0..1, ω.eval₂ (u (s, t)) (Manifold.curveVelocity I (fun t ↦ u (s, t)) t)
        (J₀ (u (s, t)) (Manifold.curveVelocity I (fun t ↦ u (s, t)) t))) :
    (1 - ε * C) * ∫ t in 0..1, ω.eval₂ (u (s, t)) (Manifold.curveVelocity I (fun t ↦ u (s, t)) t)
        (J₀ (u (s, t)) (Manifold.curveVelocity I (fun t ↦ u (s, t)) t)) ≤
      ∫ t in 0..1, ω.eval₂ (u (s, t)) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u (s, t) stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u (s, t) stdComplexLineImag) := by
  have hloop : ContMDiff 𝓘(ℝ) I 1 fun t ↦ u (s, t) :=
    hu.comp (contMDiff_const.prodMk_space contMDiff_id)
  have harea : Continuous fun t ↦ ω.eval₂ (u (s, t))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u (s, t) stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u (s, t) stdComplexLineImag) :=
    (continuous_eval₂_mfderiv ω hu).comp (Continuous.prodMk_right s)
  -- The area density minus the energy density is `ε` times the one-form on the velocity.
  have hpt (t : ℝ) : ω.eval₂ (u (s, t)) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u (s, t) stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u (s, t) stdComplexLineImag) -
        ω.eval₂ (u (s, t)) (Manifold.curveVelocity I (fun t ↦ u (s, t)) t)
          (J₀ (u (s, t)) (Manifold.curveVelocity I (fun t ↦ u (s, t)) t)) =
      ε * ω.eval₂ (u (s, t)) (J₀ (u (s, t)) (ω.hamiltonianVectorField H (u (s, t))))
        (Manifold.curveVelocity I (fun t ↦ u (s, t)) t) := by
    rw [eval₂_mfderiv_eq_of_isComplexLinearMap (hfl (s, t)),
      (hu.mdifferentiable one_ne_zero _).mfderiv_stdComplexLineImag_eq_curveVelocity,
      hamiltonianVectorField_const_smul, map_smul, SmoothBundleForm.eval₂_smul_left, smul_eq_mul]
    simp only [SmoothAlmostComplexStructure.almostComplexStructureAt_apply]
    exact add_sub_cancel_left _ _
  have hint := intervalIntegral.integral_sub (harea.intervalIntegrable (μ := volume) 0 1)
    ((ω.continuous_eval₂_curveVelocity_apply J₀ hloop).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_congr fun t _ ↦ hpt t, intervalIntegral.integral_const_mul] at hint
  have h := mul_le_mul_of_nonneg_left ((neg_le_neg hC).trans (neg_abs_le _)) hε
  linarith

/-- **Solutions of vanishing area are time-independent.** Let `u` solve the Floer equation of the
autonomous Hamiltonian `ε H` on the cylinder, with `ε ≥ 0`. Let `C` bound the integral of the
one-form `ω(J₀ X_H, ·)` along loops by their energies, and `ε C < 1`. If the area of `u` over
`[-R, R] × [0, 1]` tends to `0` as `R → ∞`, then `u` does not depend on `t`. -/
private theorem apply_eq_of_tendsto_rectangleIntegral (hJ : ω.Tames J₀)
    (hε : 0 ≤ ε) (hεC : ε * C < 1)
    (hC : ∀ {γ : ℝ → M}, ContMDiff 𝓘(ℝ) I 1 γ → γ 0 = γ 1 →
      |∫ t in 0..1, ω.eval₂ (γ t) (J₀ (γ t) (ω.hamiltonianVectorField H (γ t)))
        (Manifold.curveVelocity I γ t)| ≤ C * ∫ t in 0..1, ω.eval₂ (γ t)
          (Manifold.curveVelocity I γ t) (J₀ (γ t) (Manifold.curveVelocity I γ t)))
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u) (hper : ∀ s t, u (s, t + 1) = u (s, t))
    (hfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J₀.almostComplexStructureAt (u z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ ↦ ε • H) u z).toLinearMap)
    (harea : Tendsto (fun R : ℝ ↦ rectangleIntegral ω.val u (-R, 0) (R, 1)) atTop (𝓝 0))
    (s t : ℝ) : u (s, t) = u (s, 0) := by
  have hloop (s : ℝ) : ContMDiff 𝓘(ℝ) I 1 fun t ↦ u (s, t) :=
    hu.comp (contMDiff_const.prodMk_space contMDiff_id)
  have hle (s : ℝ) := one_sub_mul_integral_le (C := C) hε hu hfl
    (hC (hloop s) (by simpa using (hper s 0).symm))
  have hE (s t : ℝ) := hJ.eval₂_nonneg (u (s, t)) (Manifold.curveVelocity I (fun t ↦ u (s, t)) t)
  -- The area of every loop is nonnegative and the total area vanishes, so the area of every loop
  -- does, and with it its energy.
  have ha := (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (continuous_eval₂_mfderiv ω hu) 0 1).eq_zero_of_nonneg_of_tendsto_integral_zero
    (fun s ↦ (mul_nonneg (sub_nonneg.2 hεC.le)
      (intervalIntegral.integral_nonneg zero_le_one fun t _ ↦ hE s t)).trans (hle s))
    (harea.congr fun R ↦ by
      rw [rectangleIntegral_eq]
      simp only [SmoothBundleForm.eval₂_apply, stdComplexLineReal_eq, stdComplexLineImag_eq]) s
  refine Periodic.apply_eq_of_curveVelocity_eq_zero (I := I) (γ := fun t ↦ u (s, t)) (hper s)
    one_pos ((hloop s).mdifferentiable one_ne_zero) (fun t ht ↦ ?_) t 0
  by_contra h
  have hpos := intervalIntegral.integral_pos zero_lt_one
    (ω.continuous_eval₂_curveVelocity_apply J₀ (hloop s)).continuousOn
    (fun x _ ↦ hE s x) ⟨t, Ico_subset_Icc_self ht, SmoothTwoForm.tames_iff.1 hJ _ _ h⟩
  exact ((mul_pos (sub_pos.2 hεC) hpos).trans_le (hle s)).ne' ha

/-! ### Floer trajectories of small autonomous Hamiltonians -/

variable [FiniteDimensional ℝ E] [CompactSpace M] [T2Space M]

/-- **Floer trajectories of small autonomous Hamiltonians are time-independent.** Let `(M, ω)` be a
closed weakly exact symplectic manifold, `J₀` a smooth almost complex structure tamed by `ω`, and
`H` a smooth function. There is `ε₀ > 0` such that for `0 < ε ≤ ε₀` every Floer trajectory of the
Hamiltonian `ε H` for `J₀` runs between constant loops at critical points of `H` and does not depend
on `t`. -/
theorem Tames.exists_pos_forall_apply_eq_of_isFloerTrajectory_smul [I.Boundaryless]
    (hJ : ω.Tames J₀) (hωe : IsWeaklyExact ω.val) (hH : ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) H) :
    ∃ ε₀ > (0 : ℝ), ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ {x₀ x₁ : ℝ → M} {u : ℝ × ℝ → M},
      IsFloerTrajectory ω (fun _ ↦ ε • H) (fun _ ↦ J₀.almostComplexStructureAt) x₀ x₁ u →
        (∃ p ∈ criticalPoints I H, x₀ = fun _ ↦ p) ∧ (∃ q ∈ criticalPoints I H, x₁ = fun _ ↦ q) ∧
          ∀ s t, u (s, t) = u (s, 0) := by
  have hω := hJ.isNondegenerate
  obtain ⟨ε₁, hε₁, hper⟩ :=
    hω.exists_pos_forall_periodicSolutions_hamiltonianVectorField_smul_eq_image_criticalPoints
      (hH.of_le (by simp))
  obtain ⟨C, hC₀, hC⟩ := hJ.exists_nonneg_forall_abs_integral_apply_curveVelocity_le
    (β := fun x ↦ ω.flat x (J₀ x (ω.hamiltonianVectorField H x)))
    ((ω.contMDiff_flat.of_le (by simp)).clm_bundle_apply
      (hω.contMDiff_apply_hamiltonianVectorField J₀ (by simp) (hH.of_le (by simp))))
  refine ⟨min ε₁ (C + 1)⁻¹, lt_min hε₁ (by positivity), fun ε hε hεle {x₀ x₁ u} hu ↦ ?_⟩
  have hεC : ε * C < 1 := by
    have h : ε * (C + 1) ≤ 1 :=
      (le_inv_mul_iff₀' (by positivity)).1 (by simpa using hεle.trans (min_le_right _ _))
    linarith
  have hK : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry fun (_ : ℝ) ↦ ε • H) :=
    ((contDiff_const_smul ε).contMDiff.comp hH).comp contMDiff_snd
  have hJs (α : M) := Floer.contDiffOn_almostComplexInChartAt_const J₀ α (Q := ℝ) (n := ⊤)
  have hJt (_ : ℝ) := (hω.tames_iff).1 hJ
  have hends {x : ℝ → M}
      (hx : x ∈ periodicSolutions (fun _ ↦ ω.hamiltonianVectorField (ε • H)) 1) :
      ∃ p ∈ criticalPoints I H, x = fun _ ↦ p := by
    rw [hper ε hε (hεle.trans (min_le_left _ _))] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    exact ⟨p, hp, rfl⟩
  have h₀ := hends (hu.left_mem_periodicSolutions hω hK (fun _ ↦ rfl) hJs (fun _ ↦ rfl) hJt)
  have h₁ := hends (hu.right_mem_periodicSolutions hω hK (fun _ ↦ rfl) hJs (fun _ ↦ rfl) hJt)
  refine ⟨h₀, h₁, apply_eq_of_tendsto_rectangleIntegral hJ hε.le hεC
    (fun hγ h ↦ by simpa using hC hγ.contMDiffOn zero_le_one h) hu.contMDiff_one hu.apply_add_one
    hu.isComplexLinearMap ?_⟩
  have h := hu.tendsto_rectangleIntegral hω hωe hK (fun _ ↦ rfl) hJs (fun _ ↦ rfl) hJt
  obtain ⟨⟨p, -, rfl⟩, q, -, rfl⟩ := And.intro h₀ h₁
  simpa only [hωe.capArea_const, sub_self] using h

/-- **Small autonomous Hamiltonians have time-independent Floer trajectories**, on a closed weakly
exact symplectic manifold. -/
theorem Tames.exists_pos_forall_hasTimeIndependentFloerTrajectories_smul [I.Boundaryless]
    (hJ : ω.Tames J₀) (hωe : IsWeaklyExact ω.val) (hH : ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) H) :
    ∃ ε₀ > (0 : ℝ), ∀ ε, 0 < ε → ε ≤ ε₀ → ω.HasTimeIndependentFloerTrajectories (ε • H) J₀ := by
  obtain ⟨ε₀, hε₀, h⟩ := hJ.exists_pos_forall_apply_eq_of_isFloerTrajectory_smul hωe hH
  exact ⟨ε₀, hε₀, fun ε hε hεle _ _ _ hu ↦ (h ε hε hεle hu).2.2⟩

end TauCeti.SmoothTwoForm
