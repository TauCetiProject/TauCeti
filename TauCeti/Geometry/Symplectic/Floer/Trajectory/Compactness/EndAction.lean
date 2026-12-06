/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Level
import TauCeti.Geometry.Symplectic.Floer.CylinderAction.WeaklyExact
import TauCeti.Geometry.Symplectic.Floer.Manifold.Regularity
import TauCeti.Geometry.Symplectic.Floer.Manifold.Translation
import TauCeti.Geometry.Symplectic.Floer.Rotation
import TauCeti.Geometry.Symplectic.Floer.Stationary
import TauCeti.MeasureTheory.Integral.Lebesgue.Strip
import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-!
# The action along the ends of a Floer cylinder in a weakly exact manifold

Let `ω` be a nondegenerate two-form on a closed manifold `M` that is weakly exact, its integral over
every sphere vanishing (`TauCeti.IsWeaklyExact`), as for the symplectic form of a closed
symplectically aspherical manifold, and let `H` be a Hamiltonian of period one in time. Along a
Floer cylinder `u`, a solution of `∂ₛu + J_t(u) (∂ₜu - X_{H_t}(u)) = 0` of period one in `t`, one
of whose loops has a cap, every loop has a cap and the action `A_H(u(s, ·))` of the loops
(`TauCeti.contractibleLoopAction`) decreases in `s`, by the energy over the rectangle in between
(`TauCeti.SmoothTwoForm.IsNondegenerate.contractibleLoopAction_sub_nonneg_and_setLIntegral_eq`).

This file shows that, when `u` has finite energy, the action converges along each end of `u` to a
*critical value*: the action of a one-periodic orbit of `X_H` with a cap. No convergence of the
loops of `u` is assumed; on a manifold the loops converge to orbits only in `C⁰`, which does not
control their actions.

* **The action converges.** The action is antitone in `s`, and the drop of the action over any
  rectangle is at most the total energy, so it is bounded and has limits `L₋` at `s → -∞` and `L₊`
  at `s → ∞`.
* **The limits are critical values.** Translate `u` by `σ_k → ±∞`. The translates are Floer
  cylinders of the same energy, so in a weakly exact manifold a subsequence converges in `C¹` on
  compact sets, without bubbling, to a Floer cylinder `v` (in the namespace
  `TauCeti.SmoothTwoForm.IsNondegenerate`,
  `exists_tendstoLocallyUniformly_comp_subseq_cylindrical_of_isWeaklyExact`). At every height `s`
  the loops of the translates converge in `C¹` to the loop `v(s, ·)`, so their actions converge to
  its action (in the namespace `TauCeti.SmoothTwoForm`,
  `exists_isCap_and_tendsto_contractibleLoopAction_of_tendstoLocallyUniformly`); but these are
  actions of loops of `u` ever further along the end, so they tend to the limit `L`. Hence every
  loop of `v` has action `L`, the energy of `v` vanishes, and `v` is the stationary cylinder over a
  one-periodic orbit `x` (`TauCeti.SmoothTwoForm.mem_periodicSolutions_of_forall_apply_eq`) with a
  cap and with action `L`.

Consequently the energy of a finite-energy Floer cylinder is a difference of critical values,
`E(u) = A_H(x₋) - A_H(x₊)` for one-periodic orbits `x₋` and `x₊` with caps. This is the input of
the energy count of breaking, which is not treated here: for two levels of a breaking sequence
normalized at regular action values separated by a single critical value, the limits of the action
at the facing ends of the levels are both that critical value.

## Main results

In the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`:

* `forall_apply_eq_of_forall_contractibleLoopAction_eq`: a Floer cylinder along which the action
  is constant is stationary.
* `exists_mem_periodicSolutions_tendsto_contractibleLoopAction_atTop_of_isWeaklyExact`,
  `exists_mem_periodicSolutions_tendsto_contractibleLoopAction_atBot_of_isWeaklyExact`: along each
  end of a finite-energy Floer cylinder the action of the loops tends to the action of a
  one-periodic orbit with a cap.
* `exists_lintegral_floerEnergyDensity_eq_contractibleLoopAction_sub_of_isWeaklyExact`: the energy
  of a finite-energy Floer cylinder is the difference of the actions of two one-periodic orbits with
  caps, the limits of the action along its two ends.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611, on the compactness of spaces of connecting trajectories of symplectically aspherical
  manifolds.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1, Proposition 1.21, on the convergence of finite-energy Floer
  trajectories at their ends and the energy identity.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M]
  {ω : SmoothTwoForm I M} {H : ℝ → M → ℝ}
  {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {u : ℝ × ℝ → M}

omit [I.Boundaryless] [T2Space M] in
/-- **A Floer cylinder along which the action is constant is stationary.** Let `ω` be a
nondegenerate weakly exact two-form on a manifold `M`, `H` a jointly `C¹` Hamiltonian, and `u` a
`C²` Floer cylinder of period one in `t` for almost complex structures `J_t` tamed by `ω`, one loop
of which has a cap. If all the loops `u(s, ·)` have the same action, then `u` does not depend on
`s`: its energy over each rectangle `[a, b] × [0, 1]` is the drop of the action, which vanishes. -/
theorem forall_apply_eq_of_forall_contractibleLoopAction_eq (hω : ω.IsNondegenerate)
    (hωe : IsWeaklyExact ω.val) (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H))
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u) (hper : ∀ s t, u (s, t + 1) = u (s, t))
    (hfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) u z).toLinearMap)
    (hcap : ∃ s w, IsCap I w fun t ↦ u (s, t))
    (hA : ∀ s, contractibleLoopAction ω.val H (fun t ↦ u (s, t)) =
      contractibleLoopAction ω.val H (fun t ↦ u (0, t))) :
    ∀ s t, u (s, t) = u (0, t) := by
  set Ju : ∀ z, AlmostComplexStructure (TangentSpace I (u z)) := fun z ↦ J z.2 (u z)
  have hJ : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (Ju z) :=
    fun z _ ↦ hJt _ _
  have hfloer : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      Ju z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (H z.2) (u z)) = 0 :=
    fun z _ ↦ by simpa using (ω.isComplexLinearMap_perturbedMFDeriv_iff _ _ u z (Ju z)).1 (hfl z)
  have hper₂ (z : ℝ × ℝ) : u (z.1, z.2 + 1) = u z := hper z.1 z.2
  -- The energy over each rectangle `[-n, n] × [0, 1]` is the drop of the action, which vanishes.
  have hE : ∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) = 0 := by
    rw [← iUnion_Icc_neg_prod]
    refine le_antisymm ((lintegral_iUnion_le _ _).trans_eq (tsum_eq_zero_iff.2 fun n ↦ ?_))
      zero_le
    rw [(hω.contractibleLoopAction_sub_nonneg_and_setLIntegral_eq hωe hH hu hper₂ Ju hJ hfloer
      (neg_le_self n.cast_nonneg) (exists_isCap_of_exists_isCap hu hper₂ hcap _)).2, hA (-n),
      hA n, sub_self, ENNReal.ofReal_zero]
  have hst₀ := (hω.lintegral_floerEnergyDensity_eq_zero_iff hH (hu.of_le one_le_two) hJ
    hfloer).1 hE
  -- Every loop of `u` is a loop over `[0, 1]`, by periodicity.
  intro s t
  have hp (r : ℝ) : Periodic (fun t ↦ u (r, t)) 1 := fun t ↦ hper r t
  have h01 : t - ⌊t⌋ * 1 ∈ Icc (0 : ℝ) 1 := by
    rw [mul_one, Int.self_sub_floor]
    exact ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  calc u (s, t) = u (s, t - ⌊t⌋ * 1) := ((hp s).sub_int_mul_eq ⌊t⌋).symm
    _ = u (0, t - ⌊t⌋ * 1) := hst₀ s _ h01
    _ = u (0, t) := (hp 0).sub_int_mul_eq ⌊t⌋

/-- Every limit of the action along a sequence of translates of a finite-energy Floer cylinder,
the same at every height, is the action of a one-periodic orbit with a cap: the translates
converge to the stationary cylinder over that orbit. -/
private theorem exists_mem_periodicSolutions_eq_of_tendsto_comp_add [CompactSpace M]
    (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJper : Periodic J 1) (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
    (hJ₀ : ∀ t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J t x v = J₀ x v)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u) (hper : ∀ s t, u (s, t + 1) = u (s, t))
    (hfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) u z).toLinearMap)
    (hint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) u)
      (univ ×ˢ Ico 0 1))
    (hcap : ∃ s w, IsCap I w fun t ↦ u (s, t)) {σ : ℕ → ℝ} {L : ℝ}
    (hσ : ∀ s, Tendsto (fun k ↦ contractibleLoopAction ω.val H fun t ↦ u (σ k + s, t)) atTop
      (𝓝 L)) :
    ∃ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      (∃ w, IsCap I w x) ∧ contractibleLoopAction ω.val H x = L := by
  -- Sizes in `M` are measured through a Whitney embedding.
  obtain ⟨N, e, he, hemb, -⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
  have hu₂ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u := hu.of_le (by simp)
  have hper₂ (z : ℝ × ℝ) : u (z.1, z.2 + 1) = u z := hper z.1 z.2
  -- The translates by `σ k` are Floer cylinders with the energy of `u`, so a subsequence converges.
  set w : ℕ → ℝ × ℝ → M := fun k z ↦ u (z + (σ k, 0))
  have hw (k : ℕ) : ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (w k) :=
    hu.comp (contDiff_id.add contDiff_const).contMDiff
  have hwper (k : ℕ) (s t : ℝ) : w k (s, t + 1) = w k (s, t) := by
    simpa [w] using hper (s + σ k) t
  have hS (k : ℕ) : (· + ((σ k, 0) : ℝ × ℝ)) ⁻¹' (univ ×ˢ Ico 0 1) = univ ×ˢ Ico 0 1 := by
    ext z; simp
  obtain ⟨φ, v, hφ, -, hv, hvper, hconv, -, hd, hvfl, -, -⟩ :=
    hω.exists_tendstoLocallyUniformly_comp_subseq_cylindrical_of_isWeaklyExact hωe hH hHper hJ
      hJper hJt hJ₀ (he.of_le (by simp)) hemb.injective hw hwper
      (fun k z ↦ ω.isComplexLinearMap_perturbedMFDeriv_comp_add_right rfl (by simp)
        ((show (z + (σ k, 0)).2 = z.2 by simp) ▸ hfl (z + (σ k, 0))))
      (fun k ↦ hS k ▸
        (ω.integrableOn_floerEnergyDensity_cylindrical_comp_add_right_iff H _ _ _).2 hint)
      fun k ↦ hS k ▸ (ω.setIntegral_floerEnergyDensity_cylindrical_comp_add_right H _ _ _).le
  -- By elliptic regularity the `C¹` limit is `C²`.
  have hreg (α : M) :=
    hω.contDiffOn_almostComplexInChartAt_and_hamiltonianVectorFieldInChartAt_cylindrical
      (n := 2) hH hJ α
  have hv₂ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 v := by
    rw [← contMDiffOn_univ]
    exact ω.contMDiffOn_of_isComplexLinearMap_perturbedMFDeriv isOpen_univ (fun α ↦ (hreg α).1)
      (fun α ↦ contDiffOn_hamiltonianVectorFieldInChartAt_zero ω α) (fun α ↦ (hreg α).2)
      hv.contMDiffOn fun y _ ↦ hvfl y
  -- At every height `s` the loops of the translates converge in `C¹` to the loop of `v`, so the
  -- loop of `v` has a cap and its action is the limit `L` of their actions.
  have hact (s : ℝ) : (∃ c, IsCap I c fun t ↦ v (s, t)) ∧
      contractibleLoopAction ω.val H (fun t ↦ v (s, t)) = L := by
    have hloop (n : ℕ) : (fun t ↦ w (φ n) (s, t)) = fun t ↦ u (σ (φ n) + s, t) :=
      funext fun t ↦ by simp [w, add_comm]
    obtain ⟨hc, hA⟩ := exists_isCap_and_tendsto_contractibleLoopAction_of_tendstoLocallyUniformly
      hωe hH.continuous hemb.continuous hemb.injective (u := fun n ↦ w (φ n))
      (fun n ↦ (hw (φ n)).of_le (by simp)) (fun n ↦ hwper (φ n))
      (fun n ↦ hloop n ▸ exists_isCap_of_exists_isCap hu₂ hper₂ hcap _) hv₂ hvper hconv hd
    refine ⟨hc, tendsto_nhds_unique hA ?_⟩
    simpa only [hloop, Function.comp_def] using (hσ s).comp hφ.tendsto_atTop
  -- So the action is constant along `v`, and `v` is the stationary cylinder over an orbit.
  have hst := hω.forall_apply_eq_of_forall_contractibleLoopAction_eq hωe (hH.of_le (by norm_num))
    hJt hv₂ hvper hvfl ⟨0, (hact 0).1⟩ fun s ↦ (hact s).2.trans (hact 0).2.symm
  exact ⟨_, mem_periodicSolutions_of_forall_apply_eq (hv₂.mdifferentiable two_ne_zero) hvper hvfl
    hst, (hact 0).1, (hact 0).2⟩

omit [I.Boundaryless] [T2Space M] in
/-- The action along a finite-energy Floer cylinder with a capped loop has limits at both ends. -/
private theorem exists_tendsto_contractibleLoopAction_atBot_and_atTop (hω : ω.IsNondegenerate)
    (hωe : IsWeaklyExact ω.val) (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H))
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u) (hper : ∀ s t, u (s, t + 1) = u (s, t))
    (hfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) u z).toLinearMap)
    (hint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) u)
      (univ ×ˢ Ico 0 1))
    (hcap : ∃ s w, IsCap I w fun t ↦ u (s, t)) :
    (∀ n : ℕ, ∫⁻ z in Icc (-(n : ℝ)) n ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) =
      ENNReal.ofReal (contractibleLoopAction ω.val H (fun t ↦ u (-n, t)) -
        contractibleLoopAction ω.val H (fun t ↦ u (n, t)))) ∧
      ∃ L₀ L₁, Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ u (s, t)) atBot (𝓝 L₀) ∧
        Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ u (s, t)) atTop (𝓝 L₁) := by
  set A : ℝ → ℝ := fun s ↦ contractibleLoopAction ω.val H fun t ↦ u (s, t)
  set ρ : ℝ × ℝ → ℝ := ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u
  set Ju : ∀ z, AlmostComplexStructure (TangentSpace I (u z)) := fun z ↦ J z.2 (u z)
  have hfloer : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      Ju z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (H z.2) (u z)) = 0 :=
    fun z _ ↦ by simpa using (ω.isComplexLinearMap_perturbedMFDeriv_iff _ _ u z (Ju z)).1 (hfl z)
  -- Over `[a, b] × [0, 1]` the energy is the nonnegative drop `A a - A b` of the action.
  have hdrop {a b : ℝ} (hab : a ≤ b) := hω.contractibleLoopAction_sub_nonneg_and_setLIntegral_eq
    hωe hH hu (fun z ↦ hper z.1 z.2) Ju (fun z _ ↦ hJt _ _) hfloer hab
    (exists_isCap_of_exists_isCap hu (fun z ↦ hper z.1 z.2) hcap b)
  have hanti : Antitone A := fun a b hab ↦ sub_nonneg.1 (hdrop hab).1
  -- The total energy is finite, so the drop of the action is bounded.
  have hsets : ((univ : Set ℝ) ×ˢ Ico (0 : ℝ) 1 : Set (ℝ × ℝ)) =ᵐ[volume] univ ×ˢ Icc 0 1 := by
    rw [Measure.volume_eq_prod]
    exact Measure.set_prod_ae_eq Filter.EventuallyEqSet.rfl Ico_ae_eq_Icc
  have hfin : ∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1, ENNReal.ofReal (ρ z) ≠ ⊤ :=
    (hint.congr_set_ae hsets.symm).lintegral_lt_top.ne
  set T := (∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1, ENNReal.ofReal (ρ z)).toReal
  have hle {a b : ℝ} (hab : a ≤ b) : A a - A b ≤ T :=
    (ENNReal.ofReal_le_iff_le_toReal hfin).1 <| (hdrop hab).2 ▸
      lintegral_mono_set (prod_mono (subset_univ _) le_rfl)
  have htot : 0 ≤ T := ENNReal.toReal_nonneg
  refine ⟨fun n ↦ (hdrop (neg_le_self n.cast_nonneg)).2, _, _,
    tendsto_atBot_ciSup hanti ⟨A 0 + T, ?_⟩, tendsto_atTop_ciInf hanti ⟨A 0 - T, ?_⟩⟩
  · rintro _ ⟨s, rfl⟩
    rcases le_total s 0 with hs | hs
    · linarith [hle hs]
    · linarith [hanti hs]
  · rintro _ ⟨s, rfl⟩
    rcases le_total 0 s with hs | hs
    · linarith [hle hs]
    · linarith [hanti hs]

/-- **The action along the positive end of a Floer cylinder tends to a critical value.** Let `ω` be
a nondegenerate two-form on a closed manifold `M` that is weakly exact, `H` a `C³` Hamiltonian of
period one in time, and `J_t` almost complex structures as in the compactness theorem
(`exists_tendstoLocallyUniformly_comp_subseq_cylindrical_of_isWeaklyExact`, in this namespace).
Let `u` be a smooth Floer cylinder of period one in `t`, with integrable energy density over the
strip `ℝ × [0, 1)`, one loop of which has a cap. Then there is a one-periodic orbit `x` of `X_H`
with a cap such that the actions of the loops `u(s, ·)` tend to the action of `x` as `s → ∞`. -/
theorem exists_mem_periodicSolutions_tendsto_contractibleLoopAction_atTop_of_isWeaklyExact
    [CompactSpace M]
    (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJper : Periodic J 1) (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
    (hJ₀ : ∀ t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J t x v = J₀ x v)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u) (hper : ∀ s t, u (s, t + 1) = u (s, t))
    (hfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) u z).toLinearMap)
    (hint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) u)
      (univ ×ˢ Ico 0 1))
    (hcap : ∃ s w, IsCap I w fun t ↦ u (s, t)) :
    ∃ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1, (∃ w, IsCap I w x) ∧
      Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ u (s, t)) atTop
        (𝓝 (contractibleLoopAction ω.val H x)) := by
  obtain ⟨-, -, L, -, hL⟩ := exists_tendsto_contractibleLoopAction_atBot_and_atTop hω hωe
    (hH.of_le (by norm_num)) hJt (hu.of_le (by simp)) hper hfl hint hcap
  obtain ⟨x, hx, hxc, hxL⟩ := exists_mem_periodicSolutions_eq_of_tendsto_comp_add hω hωe hH hHper
    hJ hJper hJt hJ₀ hu hper hfl hint hcap (σ := fun k : ℕ ↦ (k : ℝ))
    fun s ↦ hL.comp (tendsto_atTop_add_const_right _ s tendsto_natCast_atTop_atTop)
  exact ⟨x, hx, hxc, hxL ▸ hL⟩

/-- **The action along the negative end of a Floer cylinder tends to a critical value.** Under the
hypotheses of `exists_mem_periodicSolutions_tendsto_contractibleLoopAction_atTop_of_isWeaklyExact`
(in this namespace),
there is a one-periodic orbit `x` of `X_H` with a cap such that the actions of the loops `u(s, ·)`
tend to the action of `x` as `s → -∞`. -/
theorem exists_mem_periodicSolutions_tendsto_contractibleLoopAction_atBot_of_isWeaklyExact
    [CompactSpace M]
    (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJper : Periodic J 1) (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
    (hJ₀ : ∀ t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J t x v = J₀ x v)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u) (hper : ∀ s t, u (s, t + 1) = u (s, t))
    (hfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) u z).toLinearMap)
    (hint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) u)
      (univ ×ˢ Ico 0 1))
    (hcap : ∃ s w, IsCap I w fun t ↦ u (s, t)) :
    ∃ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1, (∃ w, IsCap I w x) ∧
      Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ u (s, t)) atBot
        (𝓝 (contractibleLoopAction ω.val H x)) := by
  obtain ⟨-, L, -, hL, -⟩ := exists_tendsto_contractibleLoopAction_atBot_and_atTop hω hωe
    (hH.of_le (by norm_num)) hJt (hu.of_le (by simp)) hper hfl hint hcap
  obtain ⟨x, hx, hxc, hxL⟩ := exists_mem_periodicSolutions_eq_of_tendsto_comp_add hω hωe hH hHper
    hJ hJper hJt hJ₀ hu hper hfl hint hcap (σ := fun k : ℕ ↦ -(k : ℝ))
    fun s ↦ hL.comp (tendsto_atBot_add_const_right _ s
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop))
  exact ⟨x, hx, hxc, hxL ▸ hL⟩

/-- **The energy of a finite-energy Floer cylinder is a difference of critical values.** Under the
hypotheses of `exists_mem_periodicSolutions_tendsto_contractibleLoopAction_atTop_of_isWeaklyExact`
(in this namespace),
there are one-periodic orbits `x₀` and `x₁` of `X_H` with caps, the limits of the action of the
loops of `u` at `s → -∞` and at `s → ∞`, such that the energy of `u` over the strip `ℝ × [0, 1]` is
`A_H(x₀) - A_H(x₁)`. -/
theorem exists_lintegral_floerEnergyDensity_eq_contractibleLoopAction_sub_of_isWeaklyExact
    [CompactSpace M] (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJper : Periodic J 1) (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
    (hJ₀ : ∀ t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J t x v = J₀ x v)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u) (hper : ∀ s t, u (s, t + 1) = u (s, t))
    (hfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) u z).toLinearMap)
    (hint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) u)
      (univ ×ˢ Ico 0 1))
    (hcap : ∃ s w, IsCap I w fun t ↦ u (s, t)) :
    ∃ x₀ ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      ∃ x₁ ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
        (∃ w, IsCap I w x₀) ∧ (∃ w, IsCap I w x₁) ∧
        Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ u (s, t)) atBot
          (𝓝 (contractibleLoopAction ω.val H x₀)) ∧
        Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ u (s, t)) atTop
          (𝓝 (contractibleLoopAction ω.val H x₁)) ∧
        ∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) =
          ENNReal.ofReal
            (contractibleLoopAction ω.val H x₀ - contractibleLoopAction ω.val H x₁) := by
  obtain ⟨x₀, hx₀, hx₀c, h₀⟩ :=
    exists_mem_periodicSolutions_tendsto_contractibleLoopAction_atBot_of_isWeaklyExact
      hω hωe hH hHper hJ hJper hJt hJ₀ hu hper hfl hint hcap
  obtain ⟨x₁, hx₁, hx₁c, h₁⟩ :=
    exists_mem_periodicSolutions_tendsto_contractibleLoopAction_atTop_of_isWeaklyExact
      hω hωe hH hHper hJ hJper hJt hJ₀ hu hper hfl hint hcap
  obtain ⟨hE, -⟩ := exists_tendsto_contractibleLoopAction_atBot_and_atTop hω hωe
    (hH.of_le (by norm_num)) hJt (hu.of_le (by simp)) hper hfl hint hcap
  refine ⟨x₀, hx₀, x₁, hx₁, hx₀c, hx₁c, h₀, h₁, ?_⟩
  -- The energies over the rectangles `[-n, n] × [0, 1]` are the drops of the action.
  rw [← neg_sub_neg]
  exact setLIntegral_univ_prod_eq_ofReal_of_tendsto
    (F := fun s ↦ -contractibleLoopAction ω.val H fun t ↦ u (s, t))
    (fun n ↦ (hE n).trans (by rw [neg_sub_neg])) h₀.neg h₁.neg

end TauCeti.SmoothTwoForm.IsNondegenerate
