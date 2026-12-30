/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Trajectory.ModuliSpace
import Mathlib.Geometry.Manifold.WhitneyEmbedding
import TauCeti.Geometry.Manifold.MFDeriv.Curve.Lift
import TauCeti.Geometry.Manifold.MFDeriv.LoopIntegral
import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.Section
import TauCeti.Geometry.Symplectic.Floer.Tameness
import TauCeti.Geometry.Symplectic.Floer.TimeIndependent.Manifold
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Area
import TauCeti.Geometry.Symplectic.Hamiltonian.PeriodicOrbit

/-!
# Floer trajectories of small autonomous Hamiltonians on closed manifolds

Let `(M, ω)` be a closed weakly exact symplectic manifold, `J₀` a smooth almost complex structure
tamed by `ω`, and `H : M → ℝ` a smooth function. For small `ε > 0` every Floer trajectory `u` of the
autonomous Hamiltonian `ε H` and the constant family `J₀` is independent of `t`, and runs between
constant loops at critical points of `H`
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_isFloerTrajectory_smul_eq`). Neither
nondegeneracy of the critical points of `H` nor compatibility of `J₀` with `ω` is assumed.

## The proof

The argument compares the area of `u` with the energy of its loops, and uses neither a priori bounds
nor the linearized operator.

* The one-form `v ↦ ω(J₀ X_H, v)` integrates along a loop `γ` to at most
  `C ∫ ω(γ', J₀ γ')`, with `C` independent of `γ`
  (`IsNondegenerate.exists_nonneg_forall_abs_integral_eval₂_curveVelocity_le`).
  This is the bound `TauCeti.Manifold.exists_contMDiff_forall_norm_integral_apply_curveVelocity_le`
  for line integrals along loops, together with the uniform tameness of `J₀`.
* By the Floer equation `∂ₛu = -J₀ (∂ₜu - ε X_H)`, the area density `ω(∂ₛu, ∂ₜu)` is
  `ω(∂ₜu, J₀ ∂ₜu) + ε ω(J₀ X_H, ∂ₜu)`
  (`TauCeti.SmoothTwoForm.eval₂_mfderiv_eq_of_isComplexLinearMap`). Integrating over a loop, the
  area is at least `(1 - ε C) ∫ ω(∂ₜu, J₀ ∂ₜu) dt`, which is nonnegative when `ε C < 1`.
* For small `ε` the one-periodic orbits of `ε H` are constant loops, of cap area `0`, so the total
  area of `u` is `0` (`TauCeti.SmoothTwoForm.IsFloerTrajectory.tendsto_rectangleIntegral`). Hence
  the area of every loop vanishes, and with it `ω(∂ₜu, J₀ ∂ₜu)`, so that `∂ₜu = 0`.

## Main results

* `TauCeti.SmoothTwoForm.IsNondegenerate.exists_nonneg_forall_abs_integral_eval₂_curveVelocity_le`:
  the integral of a one-form along a loop is bounded by the energy of the loop.
* `TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_isFloerTrajectory_smul_eq`: the Floer
  trajectories of a small autonomous Hamiltonian are time-independent.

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

open Bundle Filter Function MeasureTheory Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M]
  {ω : SmoothTwoForm I M} {H : M → ℝ} {J₀ : SmoothAlmostComplexStructure I M}

/-- The value of `ω` on two continuous vector fields along a continuous curve is continuous. -/
private theorem continuous_eval₂_of_continuous (ω : SmoothTwoForm I M) {γ : ℝ → M}
    {V W : ∀ t, TangentSpace I (γ t)}
    (hV : Continuous fun t ↦ TotalSpace.mk' E (E := (TangentSpace I : M → Type _)) (γ t) (V t))
    (hW : Continuous fun t ↦ TotalSpace.mk' E (E := (TangentSpace I : M → Type _)) (γ t) (W t)) :
    Continuous fun t ↦ ω.eval₂ (γ t) (V t) (W t) := by
  have hV' : ContMDiff 𝓘(ℝ) I.tangent 0 fun t ↦
      TotalSpace.mk' E (E := (TangentSpace I : M → Type _)) (γ t) (V t) := contMDiff_zero_iff.2 hV
  have hW' : ContMDiff 𝓘(ℝ) I.tangent 0 fun t ↦
      TotalSpace.mk' E (E := (TangentSpace I : M → Type _)) (γ t) (W t) := contMDiff_zero_iff.2 hW
  have hγ : ContMDiff 𝓘(ℝ) I 0 γ := (contMDiff_proj (TangentSpace I)).comp hV'
  have h : ContMDiff 𝓘(ℝ) 𝓘(ℝ) 0 fun t ↦ ω.flat (γ t) (V t) (W t) := contMDiffOn_univ.1 <|
    ContMDiffOn.clm_bundle_apply₂_trivial
      (((ω.contMDiff_flat.of_le (by simp)).comp hγ).contMDiffOn) hV'.contMDiffOn hW'.contMDiffOn
  simpa only [flat_apply] using h.continuous

/-- The velocity of a `C¹` curve is a continuous curve in the tangent bundle. -/
private theorem continuous_curveVelocity_mk {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) I 1 γ) :
    Continuous fun t ↦ TotalSpace.mk' E (E := (TangentSpace I : M → Type _)) (γ t)
      (Manifold.curveVelocity I γ t) :=
  (hγ.contMDiff_curveVelocityLift (m := 0) (by simp)).continuous.congr fun t ↦
    Manifold.curveVelocityLift_apply ..

/-- The energy density `ω(γ', J₀ γ')` of a `C¹` curve is continuous. -/
private theorem continuous_eval₂_curveVelocity_apply {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) I 1 γ) :
    Continuous fun t ↦ ω.eval₂ (γ t) (Manifold.curveVelocity I γ t)
      (J₀ (γ t) (Manifold.curveVelocity I γ t)) := by
  have hv := continuous_curveVelocity_mk hγ
  have hv' : ContMDiff 𝓘(ℝ) I.tangent 0 fun t ↦
      TotalSpace.mk' E (E := (TangentSpace I : M → Type _)) (γ t) (Manifold.curveVelocity I γ t) :=
    contMDiff_zero_iff.2 hv
  exact continuous_eval₂_of_continuous ω hv (J₀.contMDiff_apply hv').continuous

/-- A nonnegative continuous function on `ℝ` whose integrals over `[-R, R]` tend to `0` as `R → ∞`
vanishes. -/
private theorem eq_zero_of_tendsto_integral_neg {a : ℝ → ℝ} (ha : Continuous a) (ha₀ : ∀ s, 0 ≤ a s)
    (h : Tendsto (fun R : ℝ ↦ ∫ s in -R..R, a s) atTop (𝓝 0)) (s : ℝ) : a s = 0 := by
  by_contra hs
  -- The integral over `[-R₀, R₀]`, with `R₀ = |s| + 1`, is positive and bounds later ones below.
  have hR₀ : (0 : ℝ) < |s| + 1 := by positivity
  have hpos : 0 < ∫ s in -(|s| + 1)..|s| + 1, a s :=
    intervalIntegral.integral_pos (by linarith) ha.continuousOn (fun x _ ↦ ha₀ x)
      ⟨s, ⟨by linarith [neg_abs_le s], by linarith [le_abs_self s]⟩, (ha₀ s).lt_of_ne' hs⟩
  refine hpos.not_ge (ge_of_tendsto h ((eventually_ge_atTop (|s| + 1)).mono fun R hR ↦ ?_))
  exact intervalIntegral.integral_mono_interval (by linarith) (by linarith) hR
    (ae_of_all _ ha₀) (ha.intervalIntegrable _ _)

/-- **The area density along a Floer cylinder.** If `u` solves the Floer equation
`∂ₛu + J (∂ₜu - X_K(u)) = 0` at `z`, then its area density there is
`ω(∂ₛu, ∂ₜu) = ω(∂ₜu, J ∂ₜu) + ω(J X_K(u), ∂ₜu)`. -/
theorem eval₂_mfderiv_eq_of_isComplexLinearMap {Kt : ℝ × ℝ → M → ℝ} {u : ℝ × ℝ → M} {z : ℝ × ℝ}
    {J : AlmostComplexStructure (TangentSpace I (u z))}
    (hu : IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) Kt u z).toLinearMap) :
    ω.eval₂ (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) =
      ω.eval₂ (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag)
          (J (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag)) +
        ω.eval₂ (u z) (J (ω.hamiltonianVectorField (Kt z) (u z)))
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) := by
  have h := isComplexLinearMap_perturbedMFDeriv_zero_left_iff.1 hu
  rw [map_sub, ← eq_neg_iff_add_eq_zero, neg_sub] at h
  rw [h, SmoothBundleForm.eval₂_swap ω (u z) _ (J (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag))]
  simp only [← flat_apply, map_sub, sub_apply]
  ring

/-! ### Integrals of one-forms along loops -/

section Loop

variable [FiniteDimensional ℝ E] [CompactSpace M] [T2Space M]

/-- **The integral of a one-form along a loop is bounded by its energy.** Let `ω` be a nondegenerate
two-form on a compact manifold taming `J₀`, and `Y` a `C¹` vector field. There is a constant `C`
such that `|∫ ω(Y(γ), γ')| ≤ C (b - a) ∫ ω(γ', J₀ γ')` for every `C¹` curve `γ` on `[a, b]` with
`γ a = γ b`. The bound is quadratic in the speed, and the loop need not be short. -/
theorem IsNondegenerate.exists_nonneg_forall_abs_integral_eval₂_curveVelocity_le
    (hω : ω.IsNondegenerate) (hJ : ω.Tames J₀) {Y : ∀ x : M, TangentSpace I x}
    (hY : ContMDiff I I.tangent 1 fun x ↦ (⟨x, Y x⟩ : TangentBundle I M)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {γ : ℝ → M} {a b : ℝ}, ContMDiff 𝓘(ℝ) I 1 γ → a ≤ b → γ a = γ b →
      |∫ t in a..b, ω.eval₂ (γ t) (Y (γ t)) (Manifold.curveVelocity I γ t)| ≤
        C * (b - a) * ∫ t in a..b, ω.eval₂ (γ t) (Manifold.curveVelocity I γ t)
          (J₀ (γ t) (Manifold.curveVelocity I γ t)) := by
  obtain ⟨n, e, he, -, hinj⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
  have hβ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 1 fun x ↦
      TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) x
        (ω.flat x (Y x)) := (ω.contMDiff_flat.of_le (by simp)).clm_bundle_apply hY
  obtain ⟨B, hB, hle⟩ := Manifold.exists_contMDiff_forall_norm_integral_apply_curveVelocity_le
    (he.of_le (by simp)) (fun x ↦ injective_mvfderiv_iff.2 (hinj x)) hβ
  obtain ⟨c, hc, htame⟩ := hω.exists_pos_forall_mul_norm_mvfderiv_sq_le (P := ℝ)
    (J := fun _ ↦ J₀.almostComplexStructureAt) (isCompact_singleton (x := 0)) isCompact_univ
    (fun α _ ↦ ((Floer.contDiffOn_almostComplexInChartAt_const J₀ α (n := 0)).continuousOn.mono
      (prod_mono (subset_univ _) subset_rfl)))
    (fun _ _ x _ ↦ (tames_iff hω).1 hJ x)
    ((he.of_le (by simp)).prodMk_space hB)
  refine ⟨c⁻¹, inv_nonneg.2 hc.le, fun {γ a b} hγ hab h ↦ ?_⟩
  have hQ := continuous_eval₂_curveVelocity_apply (ω := ω) (J₀ := J₀) hγ
  set p : M → EuclideanSpace ℝ (Fin n) × (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := fun x ↦ (e x, B x)
  have hp : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) 1 p :=
    (he.of_le (by simp)).prodMk_space hB
  have hw : Continuous fun t ↦
      ‖mvfderiv I p (γ t) (Manifold.curveVelocity I γ t)‖ ^ 2 := by
    have h := ((hp.comp hγ).contDiff.continuous_deriv le_rfl).norm.pow 2
    refine h.congr fun t ↦ ?_
    rw [Pi.pow_apply, Manifold.deriv_comp_curve (hp.mdifferentiable one_ne_zero _)
      (hγ.mdifferentiable one_ne_zero t)]
  calc |∫ t in a..b, ω.eval₂ (γ t) (Y (γ t)) (Manifold.curveVelocity I γ t)|
      ≤ (b - a) * ∫ t in a..b, ‖mvfderiv I p (γ t) (Manifold.curveVelocity I γ t)‖ ^ 2 := by
        simpa only [flat_apply, Real.norm_eq_abs] using hle hγ hab h
    _ ≤ (b - a) * ∫ t in a..b, c⁻¹ * ω.eval₂ (γ t) (Manifold.curveVelocity I γ t)
          (J₀ (γ t) (Manifold.curveVelocity I γ t)) := by
        refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono hab
          (hw.intervalIntegrable _ _) ((continuous_const.mul hQ).intervalIntegrable _ _)
          fun t ↦ ?_) (sub_nonneg.2 hab)
        have h := htame 0 rfl (γ t) (mem_univ _) (Manifold.curveVelocity I γ t)
        rw [hω.symplecticFormAt_apply, SmoothAlmostComplexStructure.almostComplexStructureAt_apply]
          at h
        exact (le_inv_mul_iff₀ hc).2 h
    _ = c⁻¹ * (b - a) * ∫ t in a..b, ω.eval₂ (γ t) (Manifold.curveVelocity I γ t)
          (J₀ (γ t) (Manifold.curveVelocity I γ t)) := by
        rw [intervalIntegral.integral_const_mul]; ring

end Loop

/-! ### Loops of a solution of the Floer equation -/

/-- A differentiable loop of period one whose velocity vanishes on `[0, 1]` is constant. -/
private theorem apply_eq_of_curveVelocity_eq_zero {γ : ℝ → M} (hγ : Periodic γ 1)
    (hγd : MDifferentiable 𝓘(ℝ) I γ)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, Manifold.curveVelocity I γ t = 0) (t : ℝ) : γ t = γ 0 := by
  have hv (t : ℝ) : Manifold.curveVelocity I γ t = 0 := by
    have hp := (hγ.int_mul ⌊t⌋).curveVelocity_add (I := I) (t := Int.fract t)
    rw [mul_one, Int.fract_add_floor] at hp
    exact hp.trans (h _ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩)
  refine hγd.apply_eq_of_mfderiv_eq_zero (fun t ↦ ?_) t 0
  ext
  exact (Manifold.curveVelocity_apply ..).symm.trans (hv t)

omit [IsManifold I (⊤ : ℕ∞) M] in
/-- The `∂_t` derivative of a map of the cylinder is the velocity of its loops. -/
private theorem mfderiv_stdComplexLineImag_eq {u : ℝ × ℝ → M}
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u) (s t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) I u (s, t) stdComplexLineImag =
      Manifold.curveVelocity I (fun t ↦ u (s, t)) t := by
  rw [stdComplexLineImag_eq]
  exact (Manifold.curveVelocity_eq_mfderiv_snd (f := fun s t ↦ u (s, t))
    (hu.mdifferentiable one_ne_zero _)).symm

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
    rw [eval₂_mfderiv_eq_of_isComplexLinearMap (hfl (s, t)), mfderiv_stdComplexLineImag_eq hu,
      hamiltonianVectorField_const_smul, map_smul, SmoothBundleForm.eval₂_smul_left, smul_eq_mul]
    simp only [SmoothAlmostComplexStructure.almostComplexStructureAt_apply]
    exact add_sub_cancel_left _ _
  have hint := intervalIntegral.integral_sub (harea.intervalIntegrable (μ := volume) 0 1)
    ((continuous_eval₂_curveVelocity_apply (ω := ω) (J₀ := J₀) hloop).intervalIntegrable 0 1)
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
  have ha := eq_zero_of_tendsto_integral_neg
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (continuous_eval₂_mfderiv ω hu) 0 1)
    (fun s ↦ (mul_nonneg (sub_nonneg.2 hεC.le)
      (intervalIntegral.integral_nonneg zero_le_one fun t _ ↦ hE s t)).trans (hle s))
    (harea.congr fun R ↦ by
      rw [rectangleIntegral_eq]
      simp only [SmoothBundleForm.eval₂_apply, stdComplexLineReal_eq, stdComplexLineImag_eq]) s
  refine apply_eq_of_curveVelocity_eq_zero (I := I) (γ := fun t ↦ u (s, t)) (hper s)
    ((hloop s).mdifferentiable one_ne_zero) (fun t ht ↦ ?_) t
  by_contra h
  have hpos := intervalIntegral.integral_pos zero_lt_one
    (continuous_eval₂_curveVelocity_apply (ω := ω) (J₀ := J₀) (hloop s)).continuousOn
    (fun x _ ↦ hE s x) ⟨t, ht, SmoothTwoForm.tames_iff.1 hJ _ _ h⟩
  exact ((mul_pos (sub_pos.2 hεC) hpos).trans_le (hle s)).ne' ha

/-! ### Floer trajectories of small autonomous Hamiltonians -/

variable [FiniteDimensional ℝ E] [CompactSpace M] [T2Space M]

/-- **Floer trajectories of small autonomous Hamiltonians are time-independent.** Let `(M, ω)` be a
closed weakly exact symplectic manifold, `J₀` a smooth almost complex structure tamed by `ω`, and
`H` a smooth function. There is `ε₀ > 0` such that for `0 < ε ≤ ε₀` every Floer trajectory of the
Hamiltonian `ε H` for `J₀` runs between constant loops at critical points of `H` and does not depend
on `t`. -/
theorem IsNondegenerate.exists_pos_forall_isFloerTrajectory_smul_eq [I.Boundaryless]
    (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val) (hH : ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) H)
    (hJ : ω.Tames J₀) :
    ∃ ε₀ > (0 : ℝ), ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ {x₀ x₁ : ℝ → M} {u : ℝ × ℝ → M},
      IsFloerTrajectory ω (fun _ ↦ ε • H) (fun _ ↦ J₀.almostComplexStructureAt) x₀ x₁ u →
        (∃ p ∈ criticalPoints I H, x₀ = fun _ ↦ p) ∧ (∃ q ∈ criticalPoints I H, x₁ = fun _ ↦ q) ∧
          ∀ s t, u (s, t) = u (s, 0) := by
  obtain ⟨ε₁, hε₁, hper⟩ :=
    hω.exists_pos_forall_periodicSolutions_hamiltonianVectorField_smul_eq_image_criticalPoints
      (hH.of_le (by simp))
  obtain ⟨C, hC₀, hC⟩ := hω.exists_nonneg_forall_abs_integral_eval₂_curveVelocity_le hJ
    (Y := fun x ↦ J₀ x (ω.hamiltonianVectorField H x))
    (J₀.contMDiff_apply (n := 1) (hω.contMDiff_hamiltonianVectorField (by simp)
      (hH.of_le (by simp))))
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
    (fun hγ h ↦ by simpa using hC hγ zero_le_one h) hu.contMDiff_one hu.apply_add_one
    hu.isComplexLinearMap ?_⟩
  have h := hu.tendsto_rectangleIntegral hω hωe hK (fun _ ↦ rfl) hJs (fun _ ↦ rfl) hJt
    fun _ ↦ ⟨J₀, fun x v ↦ J₀.almostComplexStructureAt_apply x v⟩
  obtain ⟨⟨p, -, rfl⟩, q, -, rfl⟩ := And.intro h₀ h₁
  simpa only [hωe.capArea_const, sub_self] using h

end TauCeti.SmoothTwoForm
