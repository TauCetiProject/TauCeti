/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Action
public import TauCeti.Geometry.Symplectic.Floer.Continuation.SolutionSet
public import TauCeti.Geometry.Symplectic.Hamiltonian.TimeDependent
import TauCeti.Algebra.Order.Floor.Ring
import TauCeti.Geometry.Symplectic.Floer.Compactness.Limit
import TauCeti.Geometry.Symplectic.Floer.ExponentialDecay
import TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Basic
import TauCeti.Geometry.Symplectic.Floer.Pregluing.ThinNeck
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# The ends of continuation cylinders and of their limits

Let `(V, ω)` be a finite-dimensional symplectic vector space with Floer data that are cylindrical
near the ends, with Hamiltonians `H₋` and `H₊` there, and consider the Floer cylinders with values
in a compact set `B` and energy at most `E` (`TauCeti.SymplecticForm.floerCylinderSet`). When the
one-periodic orbits of `H₋` and `H₊` in `B` are nondegenerate, this file describes the cylinders
near the ends, one at a time and along a convergent sequence.

* **One cylinder.** Its loops converge uniformly to a one-periodic orbit at each end
  (`TauCeti.SymplecticForm.exists_periodic_tendstoUniformly_atTop_of_mem_floerCylinderSet`,
  `TauCeti.SymplecticForm.exists_periodic_tendstoUniformly_atBot_of_mem_floerCylinderSet`), and its
  defect `∂t u - X_{H±}(u)` decays there
  (`TauCeti.SymplecticForm.tendstoUniformlyOn_sliceDefect_atTop_of_mem_floerCylinderSet`,
  `TauCeti.SymplecticForm.tendstoUniformlyOn_sliceDefect_atBot_of_mem_floerCylinderSet`).
* **The orbits of a limit.** Let cylinders `w_n` from `x₋` to `x₊` converge in `C¹` on compact sets
  to a cylinder `v` from `y₋` to `y₊`. The action increases along a cylinder by the energy, so
  `A(x₋) ≤ A(y₋) ≤ A(x₋) + E` and `A(x₊) - E ≤ A(y₊) ≤ A(x₊)`
  (`TauCeti.SymplecticForm.hamiltonianAction_mem_Icc_of_tendstoLocallyUniformly_atBot`,
  `TauCeti.SymplecticForm.hamiltonianAction_mem_Icc_of_tendstoLocallyUniformly_atTop`).
* **No loss of action.** If `A(y₋) = A(x₋)` and `A(y₊) = A(x₊)`, no energy escapes through the ends.
  Then the `w_n` stay near `y₋` and `y₊` there, uniformly in `n`, so that `y₋ = x₋`, `y₊ = x₊` and
  `w_n → v` uniformly on the whole cylinder
  (`TauCeti.SymplecticForm.eq_and_eq_and_tendstoUniformly_of_hamiltonianAction_eq`).
* **Two cylinders with the same ends** differ by a square integrable section
  (`TauCeti.SymplecticForm.integrableOn_norm_sub_sq_of_mem_floerCylinderSet`). This uses no
  exponential decay: the distance of a loop to a nearby nondegenerate orbit is at most a constant
  times the `L¹` norm of its defect, and the defect is square integrable because the energy is
  finite.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lectures 1 and 3, on the ends of finite-energy solutions and on breaking.
* M. Audin, M. Damian, *Morse theory and Floer homology*, Universitext, Springer (2014),
  Chapters 9 and 11, on convergence to broken trajectories.
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped Topology ENNReal NNReal Manifold

namespace TauCeti.SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {J : ℝ × ℝ → V → AlmostComplexStructure V}
  {Ks Kt : ℝ × ℝ → V → ℝ} {Jm Jp : ℝ → V → AlmostComplexStructure V} {Hm Hp : ℝ → V → ℝ} {R : ℝ}
  {B : Set V} {E : ℝ} {u v : ℝ × ℝ → V}

/-! ### The equation on the ends -/

section Ends

variable (hcyl : ∀ u, IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u)
include hcyl

/-- The data of the positive end are smooth, of period one in `t`, and tamed on `B`. -/
private theorem endData_pos (hKt : ContDiff ℝ (⊤ : ℕ∞) (uncurry Kt))
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hKtper : ∀ s t, Kt (s, t + 1) = Kt (s, t)) (hJper : ∀ s t, J (s, t + 1) = J (s, t))
    (hJt : ∀ z, ∀ x ∈ B, ω.Tames (J z x)) :
    ContDiff ℝ (⊤ : ℕ∞) (uncurry Hp) ∧
      ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × V ↦ (Jp p.1 p.2).toLinearMap.toContinuousLinearMap) ∧
      Periodic Hp 1 ∧ Periodic Jp 1 ∧ ∀ t, ∀ x ∈ B, ω.Tames (Jp t x) := by
  have hc := hcyl 0
  obtain ⟨hJp, hHp⟩ := hc.contDiff_endData_pos hJ hKt
  have hH (t : ℝ) : Kt (R, t) = Hp t := hc.hamiltonianT_eq_of_le (R, t) le_rfl
  have hJ' (t : ℝ) : J (R, t) = Jp t := hc.almostComplex_eq_of_le (R, t) le_rfl
  exact ⟨hHp, hJp, fun t ↦ by rw [← hH, ← hH, hKtper], fun t ↦ by rw [← hJ', ← hJ', hJper],
    fun t x hx ↦ hJ' t ▸ hJt (R, t) x hx⟩

/-- The data of the negative end are smooth, of period one in `t`, and tamed on `B`. -/
private theorem endData_neg (hKt : ContDiff ℝ (⊤ : ℕ∞) (uncurry Kt))
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hKtper : ∀ s t, Kt (s, t + 1) = Kt (s, t)) (hJper : ∀ s t, J (s, t + 1) = J (s, t))
    (hJt : ∀ z, ∀ x ∈ B, ω.Tames (J z x)) :
    ContDiff ℝ (⊤ : ℕ∞) (uncurry Hm) ∧
      ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × V ↦ (Jm p.1 p.2).toLinearMap.toContinuousLinearMap) ∧
      Periodic Hm 1 ∧ Periodic Jm 1 ∧ ∀ t, ∀ x ∈ B, ω.Tames (Jm t x) := by
  have hc := hcyl 0
  obtain ⟨hJm, hHm⟩ := hc.contDiff_endData_neg hJ hKt
  have hH (t : ℝ) : Kt (-R, t) = Hm t := hc.hamiltonianT_eq_of_le_neg (-R, t) le_rfl
  have hJ' (t : ℝ) : J (-R, t) = Jm t := hc.almostComplex_eq_of_le_neg (-R, t) le_rfl
  exact ⟨hHm, hJm, fun t ↦ by rw [← hH, ← hH, hKtper], fun t ↦ by rw [← hJ', ← hJ', hJper],
    fun t x hx ↦ hJ' t ▸ hJt (-R, t) x hx⟩

/-- For `s ≥ R` a cylinder solves the Floer equation of the positive end, with the same energy
density. -/
private theorem floer_pos (hu : u ∈ ω.floerCylinderSet J Ks Kt B E) {z : ℝ × ℝ} (hz : R ≤ z.1) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jp z.2 (u z))
        (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ Hp w.2) u z : ℝ × ℝ →ₗ[ℝ] V) ∧
      ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ Hp w.2) u z = ω.floerEnergyDensity Ks Kt u z := by
  have hu' := mem_floerCylinderSet.1 hu
  have hs : (fun _ ↦ 0) = Ks z := ((hcyl 0).hamiltonianS_eq_zero z fun h ↦ h.2.not_ge hz).symm
  have ht : Hp z.2 = Kt z := ((hcyl 0).hamiltonianT_eq_of_le z hz).symm
  rw [ω.perturbedFDeriv_congr (Ks' := Ks) (Kt' := Kt) u hs ht,
    ← (hcyl 0).almostComplex_eq_of_le z hz]
  exact ⟨hu'.2.2.2.1 z, ω.floerEnergyDensity_congr_perturbation u hs ht⟩

/-- For `s ≤ -R` a cylinder solves the Floer equation of the negative end, with the same energy
density. -/
private theorem floer_neg (hu : u ∈ ω.floerCylinderSet J Ks Kt B E) {z : ℝ × ℝ} (hz : z.1 ≤ -R) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jm z.2 (u z))
        (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ Hm w.2) u z : ℝ × ℝ →ₗ[ℝ] V) ∧
      ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ Hm w.2) u z = ω.floerEnergyDensity Ks Kt u z := by
  have hu' := mem_floerCylinderSet.1 hu
  have hs : (fun _ ↦ 0) = Ks z := ((hcyl 0).hamiltonianS_eq_zero z fun h ↦ h.1.not_ge hz).symm
  have ht : Hm z.2 = Kt z := ((hcyl 0).hamiltonianT_eq_of_le_neg z hz).symm
  rw [ω.perturbedFDeriv_congr (Ks' := Ks) (Kt' := Kt) u hs ht,
    ← (hcyl 0).almostComplex_eq_of_le_neg z hz]
  exact ⟨hu'.2.2.2.1 z, ω.floerEnergyDensity_congr_perturbation u hs ht⟩

/-- The energy of a cylinder over a part of the positive end is at most `E`. -/
private theorem setLIntegral_pos_le (hu : u ∈ ω.floerCylinderSet J Ks Kt B E) {S : Set ℝ}
    (hS : MeasurableSet S) (hSR : S ⊆ Ici R) :
    ∫⁻ z in S ×ˢ Icc 0 1, ENNReal.ofReal
      (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ Hp w.2) u z) ≤ ENNReal.ofReal E := by
  have hu' := mem_floerCylinderSet.1 hu
  rw [setLIntegral_congr_fun (hS.prod measurableSet_Icc) fun z hz ↦ by
    rw [(floer_pos hcyl hu (hSR hz.1)).2]]
  exact (lintegral_mono_set (prod_mono (subset_univ _) le_rfl)).trans hu'.2.2.2.2

/-- The energy of a cylinder over a part of the negative end is at most `E`. -/
private theorem setLIntegral_neg_le (hu : u ∈ ω.floerCylinderSet J Ks Kt B E) {S : Set ℝ}
    (hS : MeasurableSet S) (hSR : S ⊆ Iic (-R)) :
    ∫⁻ z in S ×ˢ Icc 0 1, ENNReal.ofReal
      (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ Hm w.2) u z) ≤ ENNReal.ofReal E := by
  have hu' := mem_floerCylinderSet.1 hu
  rw [setLIntegral_congr_fun (hS.prod measurableSet_Icc) fun z hz ↦ by
    rw [(floer_neg hcyl hu (hSR hz.1)).2]]
  exact (lintegral_mono_set (prod_mono (subset_univ _) le_rfl)).trans hu'.2.2.2.2

end Ends

/-! ### Convergence to periodic orbits -/

/-- The limit of the loops `u(s, ·)` of a Floer cylinder along a filter has period one. -/
theorem periodic_of_tendsto_of_mem_floerCylinderSet (hu : u ∈ ω.floerCylinderSet J Ks Kt B E)
    {l : Filter ℝ} [l.NeBot] {x : ℝ → V} (hlim : ∀ t, Tendsto (fun s ↦ u (s, t)) l (𝓝 (x t))) :
    Periodic x 1 := fun t ↦
  tendsto_nhds_unique ((hlim (t + 1)).congr fun s ↦ (mem_floerCylinderSet.1 hu).2.1 s t) (hlim t)

/-- The limit of the loops `u(s, ·)` of a Floer cylinder with values in a closed set `B`, along a
filter, stays in `B`. -/
theorem mem_of_tendsto_of_mem_floerCylinderSet (hB : IsClosed B)
    (hu : u ∈ ω.floerCylinderSet J Ks Kt B E) {l : Filter ℝ} [l.NeBot] {x : ℝ → V}
    (hlim : ∀ t, Tendsto (fun s ↦ u (s, t)) l (𝓝 (x t))) (t : ℝ) : x t ∈ B :=
  hB.mem_of_tendsto (hlim t) (.of_forall fun _ ↦ (mem_floerCylinderSet.1 hu).2.2.1 _)

/-- Two orbits of a Hamiltonian vector field with the same initial point agree. -/
private theorem eq_of_apply_zero_eq {H : ℝ → V → ℝ} {L : ℝ≥0}
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H)) {x y : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) (h : y 0 = x 0) : y = x :=
  funext fun t ↦ by
    rw [ω.eq_timeDependentHamiltonianFlow H hL hy 0 t, h,
      ← ω.eq_timeDependentHamiltonianFlow H hL hx 0 t]

/-- Maps `w_n` of period one in `t` that converge locally uniformly to `v`, and that are eventually
uniformly close to loops `y₋` and `y₊` near the two ends, converge uniformly. -/
private theorem tendstoUniformly_of_forall_exists_eventually_norm_sub_le {W : Type*}
    [NormedAddCommGroup W] {w : ℕ → ℝ × ℝ → W} {v : ℝ × ℝ → W} {ym yp : ℝ → W}
    (hlim : TendstoLocallyUniformly w v atTop) (hwper : ∀ n s t, w n (s, t + 1) = w n (s, t))
    (hvper : ∀ s t, v (s, t + 1) = v (s, t))
    (hm : ∀ δ > 0, ∃ T, ∀ᶠ n in atTop, ∀ s, s ≤ -T → ∀ t ∈ Icc (0 : ℝ) 1, ‖w n (s, t) - ym t‖ ≤ δ)
    (hp : ∀ δ > 0, ∃ T, ∀ᶠ n in atTop, ∀ s, T ≤ s → ∀ t ∈ Icc (0 : ℝ) 1, ‖w n (s, t) - yp t‖ ≤ δ) :
    TendstoUniformly w v atTop := by
  have hpt (z : ℝ × ℝ) : Tendsto (fun n ↦ w n z) atTop (𝓝 (v z)) :=
    (hlim.tendstoLocallyUniformlyOn (s := univ)).tendsto_at (mem_univ z)
  refine Metric.tendstoUniformly_iff.2 fun ε hε ↦ ?_
  obtain ⟨Tm, hTm⟩ := hm (ε / 3) (by positivity)
  obtain ⟨Tp, hTp⟩ := hp (ε / 3) (by positivity)
  have hcore := Metric.tendstoUniformlyOn_iff.1 (tendstoLocallyUniformly_iff_forall_isCompact.1 hlim
    (Icc (-Tm) Tp ×ˢ Icc 0 1) (isCompact_Icc.prod isCompact_Icc)) ε hε
  filter_upwards [hTm, hTp, hcore] with n hnm hnp hnc ⟨s, t⟩
  -- Reduce to `t ∈ [0, 1)` by periodicity.
  have hf : Int.fract t ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  have h₁ : w n (s, Int.fract t) = w n (s, t) :=
    Periodic.apply_fract (f := fun t ↦ w n (s, t)) (hwper n s) t
  have h₂ : v (s, Int.fract t) = v (s, t) :=
    Periodic.apply_fract (f := fun t ↦ v (s, t)) (hvper s) t
  rw [← h₁, ← h₂]
  -- At the ends both `w_n` and `v` are `ε / 3`-close to the limit loop.
  have hend {y : W} (hy : ∀ᶠ k in atTop, ‖w k (s, Int.fract t) - y‖ ≤ ε / 3)
      (hyn : ‖w n (s, Int.fract t) - y‖ ≤ ε / 3) :
      dist (v (s, Int.fract t)) (w n (s, Int.fract t)) < ε := by
    have hv := le_of_tendsto ((hpt (s, Int.fract t)).sub_const y).norm hy
    have := dist_triangle_right (v (s, Int.fract t)) (w n (s, Int.fract t)) y
    rw [dist_eq_norm _ y, dist_eq_norm _ y] at this
    linarith
  rcases le_or_gt s (-Tm) with hs | hs
  · exact hend (hTm.mono fun k hk ↦ hk s hs _ hf) (hnm s hs _ hf)
  rcases le_or_gt Tp s with hs' | hs'
  · exact hend (hTp.mono fun k hk ↦ hk s hs' _ hf) (hnp s hs' _ hf)
  · exact hnc _ ⟨⟨hs.le, hs'.le⟩, hf⟩

section Limits

variable (hcyl : ∀ u, IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u)
  (hKs : ContDiff ℝ (⊤ : ℕ∞) (uncurry Ks)) (hKt : ContDiff ℝ (⊤ : ℕ∞) (uncurry Kt))
  (hJ : ContDiff ℝ (⊤ : ℕ∞)
    fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
  (hKsper : ∀ s t, Ks (s, t + 1) = Ks (s, t)) (hKtper : ∀ s t, Kt (s, t + 1) = Kt (s, t))
  (hJper : ∀ s t, J (s, t + 1) = J (s, t))
  (hB : IsCompact B) (hJt : ∀ z, ∀ x ∈ B, ω.Tames (J z x))
include hcyl hKs hKt hJ hKsper hKtper hJper hB hJt

/-- **A continuation cylinder converges to a periodic orbit at `+∞`.** Let the Floer data be
smooth, of period one in `t` and cylindrical near the ends, with `J` tamed by `ω` on the compact set
`B`, and let the one-periodic orbits of `H₊` in `B` be nondegenerate. Then for every Floer cylinder
`u` with values in `B` and energy at most `E` the loops `u(s, ·)` converge uniformly, as `s → ∞`, to
a one-periodic orbit of `H₊` in `B`. -/
theorem exists_periodic_tendstoUniformly_atTop_of_mem_floerCylinderSet {L : ℝ≥0}
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension Hp))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hp t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hp hL 0 1) (y 0))
    (hu : u ∈ ω.floerCylinderSet J Ks Kt B E) :
    ∃ x : ℝ → V, Periodic x 1 ∧ (∀ t, HasDerivAt x (ω.hamiltonianVectorField (Hp t) (x t)) t) ∧
      (∀ t, x t ∈ B) ∧ TendstoUniformly (fun s t ↦ u (s, t)) x atTop := by
  have hu' := mem_floerCylinderSet.1 hu
  obtain ⟨hH, hJe, hHper, hJeper, hJet⟩ := endData_pos hcyl hKt hJ hKtper hJper hJt
  obtain ⟨M, hM⟩ := exists_forall_norm_fderiv_le_of_mem_floerCylinderSet hcyl (hKs.of_le (by simp))
    (hKt.of_le (by simp)) (hJ.of_le (by simp)) hKsper hKtper hB hJt E
  obtain ⟨c, hc, M', hcM⟩ := exists_pos_forall_mul_norm_sq_le_and_norm_le hB
    hJe.continuous.continuousOn hJeper hJet
  obtain ⟨x, hxper, hx, hlim⟩ := ω.exists_periodic_hasDerivAt_tendstoUniformly_atTop_of_floer
    (a := R) (J := fun z ↦ Jp z.2 (u z)) (hH.of_le (by simp)) hHper
    (hu'.1.of_le (by simp)).contDiffOn (fun s _ t ↦ hu'.2.1 s t) hB (fun s _ t ↦ hu'.2.2.1 _) hc
    (fun z _ v ↦ (hcM z.2 _ (hu'.2.2.1 z) v).1) (fun z _ v ↦ (hcM z.2 _ (hu'.2.2.1 z) v).2)
    (fun z hz ↦ (floer_pos hcyl hu (mem_Ioi.1 hz.1).le).1)
    ((setLIntegral_pos_le hcyl hu measurableSet_Ioi Ioi_subset_Ici_self).trans_lt
      ENNReal.ofReal_lt_top).ne (fun z _ ↦ hM u hu z) hL hnd
  exact ⟨x, hxper, hx, mem_of_tendsto_of_mem_floerCylinderSet hB.isClosed hu hlim.tendsto_at, hlim⟩

/-- **A continuation cylinder converges to a periodic orbit at `-∞`.** The counterpart of
`TauCeti.SymplecticForm.exists_periodic_tendstoUniformly_atTop_of_mem_floerCylinderSet` for the
Hamiltonian `H₋` of the negative end. -/
theorem exists_periodic_tendstoUniformly_atBot_of_mem_floerCylinderSet {L : ℝ≥0}
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension Hm))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hm t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hm hL 0 1) (y 0))
    (hu : u ∈ ω.floerCylinderSet J Ks Kt B E) :
    ∃ x : ℝ → V, Periodic x 1 ∧ (∀ t, HasDerivAt x (ω.hamiltonianVectorField (Hm t) (x t)) t) ∧
      (∀ t, x t ∈ B) ∧ TendstoUniformly (fun s t ↦ u (s, t)) x atBot := by
  have hu' := mem_floerCylinderSet.1 hu
  obtain ⟨hH, hJe, hHper, hJeper, hJet⟩ := endData_neg hcyl hKt hJ hKtper hJper hJt
  obtain ⟨M, hM⟩ := exists_forall_norm_fderiv_le_of_mem_floerCylinderSet hcyl (hKs.of_le (by simp))
    (hKt.of_le (by simp)) (hJ.of_le (by simp)) hKsper hKtper hB hJt E
  obtain ⟨c, hc, M', hcM⟩ := exists_pos_forall_mul_norm_sq_le_and_norm_le hB
    hJe.continuous.continuousOn hJeper hJet
  obtain ⟨x, hxper, hx, hlim⟩ := ω.exists_periodic_hasDerivAt_tendstoUniformly_atBot_of_floer
    (a := -R) (J := fun z ↦ Jm z.2 (u z)) (hH.of_le (by simp)) hHper
    (hu'.1.of_le (by simp)).contDiffOn (fun s _ t ↦ hu'.2.1 s t) hB (fun s _ t ↦ hu'.2.2.1 _) hc
    (fun z _ v ↦ (hcM z.2 _ (hu'.2.2.1 z) v).1) (fun z _ v ↦ (hcM z.2 _ (hu'.2.2.1 z) v).2)
    (fun z hz ↦ (floer_neg hcyl hu (mem_Iio.1 hz.1).le).1)
    ((setLIntegral_neg_le hcyl hu measurableSet_Iio Iio_subset_Iic_self).trans_lt
      ENNReal.ofReal_lt_top).ne (fun z _ ↦ hM u hu z) hL hnd
  exact ⟨x, hxper, hx, mem_of_tendsto_of_mem_floerCylinderSet hB.isClosed hu hlim.tendsto_at, hlim⟩

/-- If the points `u(s, 0)` of a cylinder converge to `x(0)` as `s → ∞`, for a one-periodic orbit
`x`, then its loops converge uniformly to `x`. -/
theorem tendstoUniformly_atTop_of_mem_floerCylinderSet {L : ℝ≥0}
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension Hp))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hp t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hp hL 0 1) (y 0))
    (hu : u ∈ ω.floerCylinderSet J Ks Kt B E) {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (Hp t) (x t)) t)
    (hux : Tendsto (fun s ↦ u (s, 0)) atTop (𝓝 (x 0))) :
    TendstoUniformly (fun s t ↦ u (s, t)) x atTop := by
  obtain ⟨y, -, hy, -, hlim⟩ := exists_periodic_tendstoUniformly_atTop_of_mem_floerCylinderSet
    hcyl hKs hKt hJ hKsper hKtper hJper hB hJt hL hnd hu
  rwa [eq_of_apply_zero_eq hL hy hx
    (tendsto_nhds_unique hux (hlim.tendsto_at 0))]

/-- If the points `u(s, 0)` of a cylinder converge to `x(0)` as `s → -∞`, for a one-periodic orbit
`x`, then its loops converge uniformly to `x`. -/
theorem tendstoUniformly_atBot_of_mem_floerCylinderSet {L : ℝ≥0}
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension Hm))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hm t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hm hL 0 1) (y 0))
    (hu : u ∈ ω.floerCylinderSet J Ks Kt B E) {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (Hm t) (x t)) t)
    (hux : Tendsto (fun s ↦ u (s, 0)) atBot (𝓝 (x 0))) :
    TendstoUniformly (fun s t ↦ u (s, t)) x atBot := by
  obtain ⟨y, -, hy, -, hlim⟩ := exists_periodic_tendstoUniformly_atBot_of_mem_floerCylinderSet
    hcyl hKs hKt hJ hKsper hKtper hJper hB hJt hL hnd hu
  rwa [eq_of_apply_zero_eq hL hy hx
    (tendsto_nhds_unique hux (hlim.tendsto_at 0))]

omit hJper in
/-- The actions of the loops of a cylinder converge to the action of the loop to which they
converge uniformly, along `s → ∞` or `s → -∞`. -/
private theorem tendsto_hamiltonianAction_of_mem {H : ℝ → V → ℝ}
    (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H)) {l : Filter ℝ} [l.NeBot] [l.IsCountablyGenerated]
    (hu : u ∈ ω.floerCylinderSet J Ks Kt B E) {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hlim : TendstoUniformly (fun s t ↦ u (s, t)) x l) :
    Tendsto (fun s ↦ ω.hamiltonianAction H (fun t ↦ u (s, t))) l
      (𝓝 (ω.hamiltonianAction H x)) := by
  have hu' := mem_floerCylinderSet.1 hu
  obtain ⟨M, hM⟩ := exists_forall_norm_fderiv_le_of_mem_floerCylinderSet hcyl (hKs.of_le (by simp))
    (hKt.of_le (by simp)) (hJ.of_le (by simp)) hKsper hKtper hB hJt E
  exact ω.tendsto_hamiltonianAction_slice_of_tendstoUniformly hH.continuous (hu'.1.of_le (by simp))
    (fun s ↦ by simpa using hu'.2.1 s 0) (hM u hu)
    (ω.contDiff_of_hasDerivAt_hamiltonianVectorField (n := 0) (hH.of_le (by simp)) hx)
    (by simpa using periodic_of_tendsto_of_mem_floerCylinderSet hu hlim.tendsto_at 0) hlim

/-- Beyond `R` the action of the loops of a cylinder that converges to the orbit `x` of `H₊` lies
between `A(x) - E` and `A(x)`, for `E ≥ 0`. -/
private theorem hamiltonianAction_slice_mem_Icc_pos (hu : u ∈ ω.floerCylinderSet J Ks Kt B E)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (Hp t) (x t)) t)
    (hlim : TendstoUniformly (fun s t ↦ u (s, t)) x atTop) {s : ℝ} (hs : R < s) :
    ω.hamiltonianAction Hp (fun t ↦ u (s, t)) ∈
      Icc (ω.hamiltonianAction Hp x - max E 0) (ω.hamiltonianAction Hp x) := by
  obtain ⟨hH, -, -, -, hJet⟩ := endData_pos hcyl hKt hJ hKtper hJper hJt
  have hu' := mem_floerCylinderSet.1 hu
  have hA := tendsto_hamiltonianAction_of_mem hcyl hKs hKt hJ hKsper hKtper hB hJt hH hu hx
    hlim
  have hF (z : ℝ × ℝ) (hz : z ∈ Ioi R ×ˢ Icc (0 : ℝ) 1) :=
    (floer_pos hcyl hu (mem_Ioi.1 hz.1).le).1
  have hEn := ω.setLIntegral_floerEnergyDensity_Ici_eq_of_tendsto_hamiltonianAction
    (hH.of_le (by simp)) (hu'.1.of_le (by simp)).contDiffOn (fun s _ t ↦ hu'.2.1 s t)
    (J := fun z ↦ Jp z.2 (u z)) (fun z _ ↦ hJet _ _ (hu'.2.2.1 z)) hF hs hA
  have hmono := ω.monotoneOn_hamiltonianAction_of_floer isOpen_Ioi (hH.of_le (by simp))
    (hu'.1.of_le (by simp)).contDiffOn (fun s _ t ↦ hu'.2.1 s t)
    (J := fun z ↦ Jp z.2 (u z)) (fun z _ ↦ hJet _ _ (hu'.2.2.1 z)) hF
  refine ⟨?_, ge_of_tendsto hA ((eventually_ge_atTop s).mono fun s' h ↦
    hmono hs (hs.trans_le h) h)⟩
  have hle := hEn ▸ setLIntegral_pos_le hcyl hu measurableSet_Ici (Ici_subset_Ici.2 hs.le)
  rcases ENNReal.ofReal_le_ofReal_iff'.1 hle with h | h
  · linarith [le_max_left E 0]
  · linarith [le_max_right E 0]

/-- Below `-R` the action of the loops of a cylinder that converges to the orbit `x` of `H₋` lies
between `A(x)` and `A(x) + E`, for `E ≥ 0`. -/
private theorem hamiltonianAction_slice_mem_Icc_neg (hu : u ∈ ω.floerCylinderSet J Ks Kt B E)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (Hm t) (x t)) t)
    (hlim : TendstoUniformly (fun s t ↦ u (s, t)) x atBot) {s : ℝ} (hs : s < -R) :
    ω.hamiltonianAction Hm (fun t ↦ u (s, t)) ∈
      Icc (ω.hamiltonianAction Hm x) (ω.hamiltonianAction Hm x + max E 0) := by
  obtain ⟨hH, -, -, -, hJet⟩ := endData_neg hcyl hKt hJ hKtper hJper hJt
  have hu' := mem_floerCylinderSet.1 hu
  have hA := tendsto_hamiltonianAction_of_mem hcyl hKs hKt hJ hKsper hKtper hB hJt hH hu hx
    hlim
  have hF (z : ℝ × ℝ) (hz : z ∈ Iio (-R) ×ˢ Icc (0 : ℝ) 1) :=
    (floer_neg hcyl hu (mem_Iio.1 hz.1).le).1
  have hEn := ω.setLIntegral_floerEnergyDensity_Iic_eq_of_tendsto_hamiltonianAction
    (hH.of_le (by simp)) (hu'.1.of_le (by simp)).contDiffOn (fun s _ t ↦ hu'.2.1 s t)
    (J := fun z ↦ Jm z.2 (u z)) (fun z _ ↦ hJet _ _ (hu'.2.2.1 z)) hF hs hA
  have hmono := ω.monotoneOn_hamiltonianAction_of_floer isOpen_Iio (hH.of_le (by simp))
    (hu'.1.of_le (by simp)).contDiffOn (fun s _ t ↦ hu'.2.1 s t)
    (J := fun z ↦ Jm z.2 (u z)) (fun z _ ↦ hJet _ _ (hu'.2.2.1 z)) hF
  refine ⟨le_of_tendsto hA ((eventually_le_atBot s).mono fun s' h ↦
    hmono (lt_of_le_of_lt h hs) hs h), ?_⟩
  have hle := hEn ▸ setLIntegral_neg_le hcyl hu measurableSet_Iic (Iic_subset_Iic.2 hs.le)
  rcases ENNReal.ofReal_le_ofReal_iff'.1 hle with h | h
  · linarith [le_max_left E 0]
  · linarith [le_max_right E 0]

variable {w : ℕ → ℝ × ℝ → V} (hw : ∀ n, w n ∈ ω.floerCylinderSet J Ks Kt B E)
  (hv : v ∈ ω.floerCylinderSet J Ks Kt B E) (hlim : TendstoLocallyUniformly w v atTop)
  (hdlim : TendstoLocallyUniformly (fun n ↦ fderiv ℝ (w n)) (fderiv ℝ v) atTop)
include hw hv hlim hdlim

/-- **The action of the limit orbit at `+∞`.** Let cylinders `w_n` of energy at most `E ≥ 0`,
all converging to the orbit `x` of `H₊` at `+∞`, converge to the cylinder `v` in `C¹` on compact
sets, and let `v` converge to the orbit `y` at `+∞`. Then `A(x) - E ≤ A(y) ≤ A(x)`: the energy lost
at the end is `A(x) - A(y)`. -/
theorem hamiltonianAction_mem_Icc_of_tendstoLocallyUniformly_atTop {x y : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (Hp t) (x t)) t)
    (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hp t) (y t)) t)
    (hwx : ∀ n, TendstoUniformly (fun s t ↦ w n (s, t)) x atTop)
    (hvy : TendstoUniformly (fun s t ↦ v (s, t)) y atTop) :
    ω.hamiltonianAction Hp y ∈
      Icc (ω.hamiltonianAction Hp x - max E 0) (ω.hamiltonianAction Hp x) := by
  have hH := (endData_pos hcyl hKt hJ hKtper hJper hJt).1
  refine isClosed_Icc.mem_of_tendsto (tendsto_hamiltonianAction_of_mem hcyl hKs hKt hJ hKsper hKtper
    hB hJt hH hv hy hvy) ((eventually_gt_atTop R).mono fun s hs ↦ ?_)
  exact isClosed_Icc.mem_of_tendsto
    (ω.tendsto_hamiltonianAction_slice_of_tendstoLocallyUniformly hH.continuous
      (.of_forall fun n ↦ contDiff_of_mem_floerCylinderSet (n := 1) (hw n))
      (contDiff_of_mem_floerCylinderSet (n := 1) hv) hlim hdlim s)
    (.of_forall fun n ↦ hamiltonianAction_slice_mem_Icc_pos hcyl hKs hKt hJ hKsper hKtper hJper hB
      hJt (hw n) hx (hwx n) hs)

/-- **The action of the limit orbit at `-∞`.** The counterpart of
`TauCeti.SymplecticForm.hamiltonianAction_mem_Icc_of_tendstoLocallyUniformly_atTop`: if the `w_n`
converge to the orbit `x` of `H₋` and their limit `v` to the orbit `y` at `-∞`, then
`A(x) ≤ A(y) ≤ A(x) + E`, for `E ≥ 0`. -/
theorem hamiltonianAction_mem_Icc_of_tendstoLocallyUniformly_atBot {x y : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (Hm t) (x t)) t)
    (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hm t) (y t)) t)
    (hwx : ∀ n, TendstoUniformly (fun s t ↦ w n (s, t)) x atBot)
    (hvy : TendstoUniformly (fun s t ↦ v (s, t)) y atBot) :
    ω.hamiltonianAction Hm y ∈
      Icc (ω.hamiltonianAction Hm x) (ω.hamiltonianAction Hm x + max E 0) := by
  have hH := (endData_neg hcyl hKt hJ hKtper hJper hJt).1
  refine isClosed_Icc.mem_of_tendsto (tendsto_hamiltonianAction_of_mem hcyl hKs hKt hJ hKsper hKtper
    hB hJt hH hv hy hvy) ((eventually_lt_atBot (-R)).mono fun s hs ↦ ?_)
  exact isClosed_Icc.mem_of_tendsto
    (ω.tendsto_hamiltonianAction_slice_of_tendstoLocallyUniformly hH.continuous
      (.of_forall fun n ↦ contDiff_of_mem_floerCylinderSet (n := 1) (hw n))
      (contDiff_of_mem_floerCylinderSet (n := 1) hv) hlim hdlim s)
    (.of_forall fun n ↦ hamiltonianAction_slice_mem_Icc_neg hcyl hKs hKt hJ hKsper hKtper hJper hB
      hJt (hw n) hx (hwx n) hs)

/-- **No energy lost at `+∞`.** If the orbits `x` and `y` of
`hamiltonianAction_mem_Icc_of_tendstoLocallyUniformly_atTop` have the same action, then beyond some
`T` all but finitely many of the `w_n` are `δ`-close to `y`. -/
private theorem exists_eventually_forall_norm_sub_le_pos {L : ℝ≥0}
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension Hp))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hp t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hp hL 0 1) (y 0))
    {x y : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (Hp t) (x t)) t)
    (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hp t) (y t)) t)
    (hwx : ∀ n, TendstoUniformly (fun s t ↦ w n (s, t)) x atTop)
    (hvy : TendstoUniformly (fun s t ↦ v (s, t)) y atTop)
    (hA : ω.hamiltonianAction Hp x = ω.hamiltonianAction Hp y) {δ : ℝ} (hδ : 0 < δ) :
    ∃ T, ∀ᶠ n in atTop, ∀ s, T ≤ s → ∀ t ∈ Icc (0 : ℝ) 1, ‖w n (s, t) - y t‖ ≤ δ := by
  obtain ⟨hH, hJe, hHper, hJeper, hJet⟩ := endData_pos hcyl hKt hJ hKtper hJper hJt
  have hAct (u : ℝ × ℝ → V) (hu : u ∈ ω.floerCylinderSet J Ks Kt B E) {x : ℝ → V} :=
    tendsto_hamiltonianAction_of_mem hcyl hKs hKt hJ hKsper hKtper hB hJt hH (l := atTop) hu
      (x := x)
  have hyB := mem_of_tendsto_of_mem_floerCylinderSet hB.isClosed hv hvy.tendsto_at
  have hyper := periodic_of_tendsto_of_mem_floerCylinderSet hv hvy.tendsto_at
  have hwv (s : ℝ) : Tendsto (fun n ↦ w n (s, 0)) atTop (𝓝 (v (s, 0))) :=
    (hlim.tendstoLocallyUniformlyOn (s := univ)).tendsto_at (mem_univ _)
  have hAwv (s : ℝ) := ω.tendsto_hamiltonianAction_slice_of_tendstoLocallyUniformly hH.continuous
    (.of_forall fun n ↦ contDiff_of_mem_floerCylinderSet (n := 1) (hw n))
    (contDiff_of_mem_floerCylinderSet (n := 1) hv) hlim hdlim s
  have h := eventually_eventually_forall_norm_sub_le_and_integral_floerEnergyDensity_le_end
    (l := atTop) (hH.of_le (by simp)) hHper isOpen_univ (hJe.of_le (by simp)).contDiffOn hJeper hB
    (subset_univ _) hJet hL hnd hyper hy hyB (hvy.tendsto_at 0) (hAct v hv hy hvy) (w := w)
    (a₀ := R) (c := fun _ ↦ 0) (.of_forall fun _ ↦ le_rfl)
    (fun n ↦ ((mem_floerCylinderSet.1 (hw n)).1.of_le (by simp)).contDiffOn)
    (fun n s _ t ↦ (mem_floerCylinderSet.1 (hw n)).2.1 s t)
    (fun n s _ t ↦ (mem_floerCylinderSet.1 (hw n)).2.2.1 _)
    (fun n z hz ↦ (floer_pos hcyl (hw n) (mem_Ioi.1 hz.1).le).1)
    (.of_forall fun n ↦ hA ▸ hAct (w n) (hw n) hx (hwx n))
    (.of_forall fun s ↦ by simpa using hwv s) (.of_forall fun s ↦ by simpa using hAwv s) δ hδ
  obtain ⟨T, hT⟩ := h.exists
  exact ⟨T, hT.mono fun n hn s hs t ht ↦
    (hn s).1 (s, t) ⟨⟨by simpa using hs, le_rfl⟩, ht⟩⟩

/-- **No energy lost at `-∞`.** If the orbits `x` and `y` of
`hamiltonianAction_mem_Icc_of_tendstoLocallyUniformly_atBot` have the same action, then below some
`-T` all but finitely many of the `w_n` are `δ`-close to `y`. -/
private theorem exists_eventually_forall_norm_sub_le_neg {L : ℝ≥0}
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension Hm))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hm t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hm hL 0 1) (y 0))
    {x y : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (Hm t) (x t)) t)
    (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hm t) (y t)) t)
    (hwx : ∀ n, TendstoUniformly (fun s t ↦ w n (s, t)) x atBot)
    (hvy : TendstoUniformly (fun s t ↦ v (s, t)) y atBot)
    (hA : ω.hamiltonianAction Hm x = ω.hamiltonianAction Hm y) {δ : ℝ} (hδ : 0 < δ) :
    ∃ T, ∀ᶠ n in atTop, ∀ s, s ≤ -T → ∀ t ∈ Icc (0 : ℝ) 1, ‖w n (s, t) - y t‖ ≤ δ := by
  obtain ⟨hH, hJe, hHper, hJeper, hJet⟩ := endData_neg hcyl hKt hJ hKtper hJper hJt
  have hAct (u : ℝ × ℝ → V) (hu : u ∈ ω.floerCylinderSet J Ks Kt B E) {x : ℝ → V} :=
    tendsto_hamiltonianAction_of_mem hcyl hKs hKt hJ hKsper hKtper hB hJt hH (l := atBot) hu
      (x := x)
  have hyB := mem_of_tendsto_of_mem_floerCylinderSet hB.isClosed hv hvy.tendsto_at
  have hyper := periodic_of_tendsto_of_mem_floerCylinderSet hv hvy.tendsto_at
  have hwv (s : ℝ) : Tendsto (fun n ↦ w n (s, 0)) atTop (𝓝 (v (s, 0))) :=
    (hlim.tendstoLocallyUniformlyOn (s := univ)).tendsto_at (mem_univ _)
  have hAwv (s : ℝ) := ω.tendsto_hamiltonianAction_slice_of_tendstoLocallyUniformly hH.continuous
    (.of_forall fun n ↦ contDiff_of_mem_floerCylinderSet (n := 1) (hw n))
    (contDiff_of_mem_floerCylinderSet (n := 1) hv) hlim hdlim s
  have h := eventually_eventually_forall_norm_sub_le_and_integral_floerEnergyDensity_le_end_atBot
    (l := atTop) (hH.of_le (by simp)) hHper isOpen_univ (hJe.of_le (by simp)).contDiffOn hJeper hB
    (subset_univ _) hJet hL hnd hyper hy hyB (hvy.tendsto_at 0) (hAct v hv hy hvy) (w := w)
    (a₀ := -R) (c := fun _ ↦ 0) (.of_forall fun _ ↦ le_rfl)
    (.of_forall fun n ↦ ((mem_floerCylinderSet.1 (hw n)).1.of_le (by simp)).contDiffOn)
    (.of_forall fun n s _ t ↦ (mem_floerCylinderSet.1 (hw n)).2.1 s t)
    (.of_forall fun n s _ t ↦ (mem_floerCylinderSet.1 (hw n)).2.2.1 _)
    (.of_forall fun n z hz ↦ (floer_neg hcyl (hw n) (mem_Iio.1 hz.1).le).1)
    (.of_forall fun n ↦ hA ▸ hAct (w n) (hw n) hx (hwx n))
    (.of_forall fun s ↦ by simpa using hwv s) (.of_forall fun s ↦ by simpa using hAwv s) δ hδ
  obtain ⟨T, hT⟩ := h.exists
  exact ⟨T, hT.mono fun n hn s hs t ht ↦
    (hn s).1 (s, t) ⟨⟨le_rfl, by simpa using hs⟩, ht⟩⟩

/-- **Without loss of action the convergence is uniform.** Let the Floer data be smooth, of period
one in `t` and cylindrical near the ends, with `J` tamed by `ω` on the compact set `B`, and let the
one-periodic orbits of `H₋` and `H₊` in `B` be nondegenerate. Let `w_n` be Floer cylinders with
values in `B` and energy at most `E`, all from the orbit `x₋` to the orbit `x₊`, that converge in
`C¹` on compact sets to a Floer cylinder `v` from `y₋` to `y₊`. If `A(y₋) = A(x₋)` and
`A(y₊) = A(x₊)`, then `y₋ = x₋`, `y₊ = x₊` and `w_n → v` uniformly on the whole cylinder: no Floer
cylinder breaks off at the ends. -/
theorem eq_and_eq_and_tendstoUniformly_of_hamiltonianAction_eq {Lm Lp : ℝ≥0}
    (hLm : LipschitzWith Lm (ω.timeDependentHamiltonianSuspension Hm))
    (hLp : LipschitzWith Lp (ω.timeDependentHamiltonianSuspension Hp))
    (hndm : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hm t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hm hLm 0 1) (y 0))
    (hndp : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hp t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hp hLp 0 1) (y 0))
    {xm xp ym yp : ℝ → V}
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hm t) (xm t)) t)
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hp t) (xp t)) t)
    (hym : ∀ t, HasDerivAt ym (ω.hamiltonianVectorField (Hm t) (ym t)) t)
    (hyp : ∀ t, HasDerivAt yp (ω.hamiltonianVectorField (Hp t) (yp t)) t)
    (hwm : ∀ n, TendstoUniformly (fun s t ↦ w n (s, t)) xm atBot)
    (hwp : ∀ n, TendstoUniformly (fun s t ↦ w n (s, t)) xp atTop)
    (hvm : TendstoUniformly (fun s t ↦ v (s, t)) ym atBot)
    (hvp : TendstoUniformly (fun s t ↦ v (s, t)) yp atTop)
    (hAm : ω.hamiltonianAction Hm xm = ω.hamiltonianAction Hm ym)
    (hAp : ω.hamiltonianAction Hp xp = ω.hamiltonianAction Hp yp) :
    ym = xm ∧ yp = xp ∧ TendstoUniformly w v atTop := by
  have hpos {δ : ℝ} (hδ : 0 < δ) := exists_eventually_forall_norm_sub_le_pos hcyl hKs hKt hJ hKsper
    hKtper hJper hB hJt hw hv hlim hdlim hLp hndp hxp hyp hwp hvp hAp hδ
  have hneg {δ : ℝ} (hδ : 0 < δ) := exists_eventually_forall_norm_sub_le_neg hcyl hKs hKt hJ hKsper
    hKtper hJper hB hJt hw hv hlim hdlim hLm hndm hxm hym hwm hvm hAm hδ
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  refine ⟨eq_of_apply_zero_eq hLm hxm hym ?_,
    eq_of_apply_zero_eq hLp hxp hyp ?_, ?_⟩
  · refine (eq_of_forall_dist_le fun δ hδ ↦ ?_).symm
    obtain ⟨T, hT⟩ := hneg hδ
    obtain ⟨n, hn⟩ := hT.exists
    rw [dist_eq_norm]
    exact le_of_tendsto (((hwm n).tendsto_at 0).sub_const _).norm
      ((eventually_le_atBot (-T)).mono fun s hs ↦ hn s hs 0 h0)
  · refine (eq_of_forall_dist_le fun δ hδ ↦ ?_).symm
    obtain ⟨T, hT⟩ := hpos hδ
    obtain ⟨n, hn⟩ := hT.exists
    rw [dist_eq_norm]
    exact le_of_tendsto (((hwp n).tendsto_at 0).sub_const _).norm
      ((eventually_ge_atTop T).mono fun s hs ↦ hn s hs 0 h0)
  · exact tendstoUniformly_of_forall_exists_eventually_norm_sub_le hlim
      (fun n s t ↦ (mem_floerCylinderSet.1 (hw n)).2.1 s t) (mem_floerCylinderSet.1 hv).2.1
      (fun δ hδ ↦ hneg hδ) fun δ hδ ↦ hpos hδ

end Limits

/-! ### Decay of the defect -/

/-- **The defect decays where the loops converge to an orbit.** Let `u` be a smooth map with bounded
derivative that solves the Floer equation of `(Jₑ_t, 0, H_t)` on the windows `|s - s₀| < 1`, for
`s₀` eventually along a translation-invariant filter `l`. If its loops converge uniformly along `l`
to a solution `x` of `x' = X_{H_t}(x)`, then the defect `∂t u - X_{H_t}(u)` tends to zero along `l`,
uniformly in `t ∈ [0, 1]`: the derivatives of the translates of `u` converge to the derivative of
the stationary cylinder `(s, t) ↦ x(t)`. -/
private theorem tendstoUniformlyOn_sliceDefect_of_tendstoUniformly {H : ℝ → V → ℝ}
    {Je : ℝ → V → AlmostComplexStructure V} (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H))
    (hJe : ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) {M : ℝ} (hM : ∀ z, ‖fderiv ℝ u z‖ ≤ M) {l : Filter ℝ}
    [l.IsCountablyGenerated] (hl : ∀ a, Tendsto (· + a) l l)
    (hF : ∀ᶠ s₀ in l, ∀ z : ℝ × ℝ, z.1 ∈ Ioo (s₀ - 1) (s₀ + 1) →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Je z.2 (u z))
        (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z : ℝ × ℝ →ₗ[ℝ] V))
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hlim : TendstoUniformly (fun s t ↦ u (s, t)) x l) :
    TendstoUniformlyOn (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t)) u (s, t)) 0 l
      (Icc 0 1) := by
  refine tendstoUniformlyOn_sliceDefect_of_fderiv
    (ω.contDiff_hamiltonianVectorField_uncurry (n := 0) (hH.of_le (by simp))).continuous hx
    hlim.tendstoUniformlyOn (tendstoUniformlyOn_iff_seq_tendstoUniformlyOn.2 fun σ hσ ↦ ?_)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hσ.eventually hF)
  -- The translates `w_n = u(· + (σ_{n + N}, 0))` solve one equation on the window `|s| < 1`.
  set w : ℕ → ℝ × ℝ → V := fun n z ↦ u (z + (σ (n + N), 0))
  have hdw (n : ℕ) (z : ℝ × ℝ) : fderiv ℝ (w n) z = fderiv ℝ u (z + (σ (n + N), 0)) :=
    fderiv_comp_add_right _
  have hconv := (ω.tendstoLocallyUniformlyOn_fderiv_of_floer (Ks := fun _ _ ↦ 0)
    (Kt := fun w ↦ H w.2) (J := fun w ↦ Je w.2) (W := univ) (Ω := Ioo (-1 : ℝ) 1 ×ˢ univ)
    (u := w) (v := fun z ↦ x z.2) isOpen_univ contDiffOn_const
    (contDiff_uncurry_cylindrical (hH.of_le (by simp))).contDiffOn
    ((hJe.of_le (by simp)).comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)).contDiffOn
    (isOpen_Ioo.prod isOpen_univ) (fun _ _ ↦ mem_univ _)
    (fun n ↦ (hu.comp (contDiff_id.add contDiff_const)).contDiffOn) (fun n z hz ↦ ?_)
    (fun C _ _ ↦ ⟨M, fun n z _ ↦ (hdw n z).symm ▸ hM _⟩) fun z _ ↦ ?_).2.1
  · have h := hconv.tendstoUniformlyOn_slice_right (a := (0 : ℝ)) (K := Icc 0 1) isCompact_Icc
      fun t _ ↦ ⟨by simp, mem_univ t⟩
    intro U hU
    rw [← Filter.map_add_atTop_eq_nat N, eventually_map]
    refine (h U hU).mono fun n hn t ht ↦ ?_
    have hxt : fderiv ℝ (fun z : ℝ × ℝ ↦ x z.2) (0, t) =
        (fderiv ℝ x t).comp (ContinuousLinearMap.snd ℝ ℝ ℝ) :=
      ((hx t).differentiableAt.hasFDerivAt.comp (0, t) hasFDerivAt_snd).fderiv
    simpa [hdw, hxt] using hn t ht
  · have hz' := hN (n + N) (Nat.le_add_left N n) (z + (σ (n + N), 0)) (by
      simp only [Prod.fst_add, mem_Ioo]
      exact ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩)
    rw [Prod.snd_add, add_zero] at hz'
    rw [← ω.perturbedFDeriv_comp_add_right] at hz'
    simpa using hz'
  · have h := (hlim.tendsto_at z.2).comp ((hl z.1).comp (hσ.comp (tendsto_add_atTop_nat N)))
    refine h.congr fun n ↦ ?_
    simp only [w, Function.comp_apply]
    congr 1
    ext <;> simp [add_comm]

section Defect

variable (hcyl : ∀ u, IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u)
  (hKs : ContDiff ℝ (⊤ : ℕ∞) (uncurry Ks)) (hKt : ContDiff ℝ (⊤ : ℕ∞) (uncurry Kt))
  (hJ : ContDiff ℝ (⊤ : ℕ∞)
    fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
  (hKsper : ∀ s t, Ks (s, t + 1) = Ks (s, t)) (hKtper : ∀ s t, Kt (s, t + 1) = Kt (s, t))
  (hB : IsCompact B) (hJt : ∀ z, ∀ x ∈ B, ω.Tames (J z x))
include hcyl hKs hKt hJ hKsper hKtper hB hJt

/-- **The defect of a cylinder decays at `+∞`.** If the loops of a Floer cylinder with values in the
compact set `B` and finite energy converge uniformly to an orbit `x` of `H₊` as `s → ∞`, then
`∂t u - X_{H₊_t}(u)` tends to zero as `s → ∞`, uniformly in `t ∈ [0, 1]`. -/
theorem tendstoUniformlyOn_sliceDefect_atTop_of_mem_floerCylinderSet
    (hu : u ∈ ω.floerCylinderSet J Ks Kt B E) {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (Hp t) (x t)) t)
    (hlim : TendstoUniformly (fun s t ↦ u (s, t)) x atTop) :
    TendstoUniformlyOn (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hp t)) u (s, t)) 0
      atTop (Icc 0 1) := by
  obtain ⟨hJe, hH⟩ := (hcyl 0).contDiff_endData_pos hJ hKt
  obtain ⟨M, hM⟩ := exists_forall_norm_fderiv_le_of_mem_floerCylinderSet hcyl (hKs.of_le (by simp))
    (hKt.of_le (by simp)) (hJ.of_le (by simp)) hKsper hKtper hB hJt E
  exact tendstoUniformlyOn_sliceDefect_of_tendstoUniformly hH hJe (mem_floerCylinderSet.1 hu).1
    (hM u hu) (fun a ↦ tendsto_atTop_add_const_right _ a tendsto_id)
    ((eventually_ge_atTop (R + 1)).mono fun s hs z hz ↦
      (floer_pos hcyl hu (by linarith [hz.1])).1) hx hlim

/-- **The defect of a cylinder decays at `-∞`.** If the loops of a Floer cylinder with values in the
compact set `B` and finite energy converge uniformly to an orbit `x` of `H₋` as `s → -∞`, then
`∂t u - X_{H₋_t}(u)` tends to zero as `s → -∞`, uniformly in `t ∈ [0, 1]`. -/
theorem tendstoUniformlyOn_sliceDefect_atBot_of_mem_floerCylinderSet
    (hu : u ∈ ω.floerCylinderSet J Ks Kt B E) {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (Hm t) (x t)) t)
    (hlim : TendstoUniformly (fun s t ↦ u (s, t)) x atBot) :
    TendstoUniformlyOn (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hm t)) u (s, t)) 0
      atBot (Icc 0 1) := by
  obtain ⟨hJe, hH⟩ := (hcyl 0).contDiff_endData_neg hJ hKt
  obtain ⟨M, hM⟩ := exists_forall_norm_fderiv_le_of_mem_floerCylinderSet hcyl (hKs.of_le (by simp))
    (hKt.of_le (by simp)) (hJ.of_le (by simp)) hKsper hKtper hB hJt E
  exact tendstoUniformlyOn_sliceDefect_of_tendstoUniformly hH hJe (mem_floerCylinderSet.1 hu).1
    (hM u hu) (fun a ↦ tendsto_atBot_add_const_right _ a tendsto_id)
    ((eventually_le_atBot (-(R + 1))).mono fun s hs z hz ↦
      (floer_neg hcyl hu (by linarith [hz.2])).1) hx hlim

end Defect

/-! ### Square integrable differences -/

omit [FiniteDimensional ℝ V] in
/-- **Square integrability from a slicewise estimate.** Let `S × [0, 1]` be a part of the cylinder
on which the defect `∂t u - X_t(u)` is square integrable, and suppose that each loop `u(s, ·)` with
`s ∈ S` is at distance at most `C ∫₀¹ ‖∂t u - X_t(u)‖ dt` from the loop `x`. Then `u - x` is square
integrable on `S × [0, 1]`. -/
private theorem integrableOn_norm_sub_sq_of_forall_le {X : ℝ → V → V}
    (hX : Continuous (uncurry X)) (hu : ContDiff ℝ 1 u) {x : ℝ → V} (hx : Continuous x) {S : Set ℝ}
    (hS : MeasurableSet S) {C : ℝ}
    (h : ∀ s ∈ S, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (s, t) - x t‖ ≤ C * ∫ τ in (0 : ℝ)..1, ‖sliceDefect X u (s, τ)‖)
    (hD : ∫⁻ z in S ×ˢ Icc 0 1, ENNReal.ofReal (‖sliceDefect X u z‖ ^ 2) ≠ ⊤) :
    IntegrableOn (fun z ↦ ‖u z - x z.2‖ ^ 2) (S ×ˢ Icc 0 1) := by
  have hDc : Continuous (sliceDefect X u) := by
    rw [funext (sliceDefect_def X u)]
    exact ((hu.continuous_fderiv one_ne_zero).clm_apply continuous_const).sub
      (hX.comp (continuous_snd.prodMk hu.continuous))
  have hc : Continuous fun z : ℝ × ℝ ↦ ‖u z - x z.2‖ ^ 2 :=
    ((hu.continuous.sub (hx.comp continuous_snd)).norm).pow 2
  have hmD : Measurable fun z ↦ ENNReal.ofReal (‖sliceDefect X u z‖ ^ 2) :=
    (hDc.norm.pow 2).measurable.ennreal_ofReal
  refine ⟨hc.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
    (.of_forall fun z ↦ sq_nonneg _)).2 (lt_of_le_of_lt ?_
      (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := C ^ 2)) hD.lt_top))⟩
  -- On each slice, the Cauchy–Schwarz inequality bounds `‖u - x‖²` by `C² ∫₀¹ ‖∂t u - X(u)‖²`.
  have hslice (s : ℝ) (hs : s ∈ S) : ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (‖u (s, t) - x t‖ ^ 2) ≤
      ENNReal.ofReal (C ^ 2) *
        ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (‖sliceDefect X u (s, t)‖ ^ 2) := by
    have hDs : Continuous fun t ↦ ‖sliceDefect X u (s, t)‖ :=
      (hDc.comp (Continuous.prodMk_right s)).norm
    have hint : IntegrableOn (fun t ↦ ‖sliceDefect X u (s, t)‖ ^ 2) (Icc 0 1) :=
      (hDs.pow 2).continuousOn.integrableOn_compact isCompact_Icc
    have hCS := sq_setIntegral_le_measureReal_mul_setIntegral_sq (μ := volume)
      (fun t ↦ ‖sliceDefect X u (s, t)‖) (Icc 0 1) (by simp) hint
    rw [Real.volume_real_Icc_of_le zero_le_one, sub_zero, one_mul, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one] at hCS
    rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun t ↦ sq_nonneg _),
      ← ENNReal.ofReal_mul (sq_nonneg C)]
    refine (setLIntegral_mono measurable_const fun t ht ↦ ENNReal.ofReal_le_ofReal
      (((pow_le_pow_left₀ (norm_nonneg _) (h s hs t ht) 2).trans_eq (mul_pow _ _ 2)).trans
        (mul_le_mul_of_nonneg_left hCS (sq_nonneg C)))).trans ?_
    simp
  rw [Measure.volume_eq_prod, setLIntegral_prod _ hc.measurable.ennreal_ofReal.aemeasurable,
    setLIntegral_prod _ hmD.aemeasurable,
    ← lintegral_const_mul _ (hmD.lintegral_prod_right' (ν := volume.restrict (Icc 0 1)))]
  exact setLIntegral_mono' hS hslice

/-- **Square integrability near a nondegenerate orbit.** Let the loops of the `C¹` map `u` converge
uniformly along `l` to the nondegenerate one-periodic orbit `x`. There is a member `A` of `l` such
that `u - x` is square integrable on `S × [0, 1]` for every measurable `S ⊆ A` over which the defect
of `u` is square integrable. -/
private theorem exists_mem_forall_integrableOn_norm_sub_sq {H : ℝ → V → ℝ}
    (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H)) {L : ℝ≥0}
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H)) (hu : ContDiff ℝ 1 u)
    (huper : ∀ s t, u (s, t + 1) = u (s, t)) {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hnd : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (x 0))
    {l : Filter ℝ} [l.NeBot] (hlim : TendstoUniformly (fun s t ↦ u (s, t)) x l) :
    ∃ A ∈ l, ∀ S ⊆ A, MeasurableSet S → ∫⁻ z in S ×ˢ Icc 0 1, ENNReal.ofReal
        (‖sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t)) u z‖ ^ 2) ≠ ⊤ →
      IntegrableOn (fun z ↦ ‖u z - x z.2‖ ^ 2) (S ×ˢ Icc 0 1) := by
  have hx1 : x 1 = x 0 := tendsto_nhds_unique (hlim.tendsto_at 1)
    ((hlim.tendsto_at 0).congr fun s ↦ by simpa using (huper s 0).symm)
  obtain ⟨δ, hδ, C, -, hC⟩ := ω.exists_forall_norm_sub_le_mul_integral_of_nondegenerate
    (hH.of_le (by simp)) hx hx1
    fun v hv ↦ ω.eq_zero_of_dysonSeriesLeft_apply_eq_self hL (hH.of_le (by simp)) hx hnd hv
  have hX : Continuous (uncurry fun t ↦ ω.hamiltonianVectorField (H t)) :=
    (ω.contDiff_hamiltonianVectorField_uncurry (n := 0) (hH.of_le (by simp))).continuous
  refine ⟨_, Metric.tendstoUniformly_iff.1 hlim δ hδ, fun S hSA hS hD ↦
    integrableOn_norm_sub_sq_of_forall_le hX hu
      (continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt) hS (C := C)
      (fun s hs t ht ↦ ?_) hD⟩
  have h := hC (γ := fun t ↦ u (s, t)) (γ' := fun t ↦ fderiv ℝ u (s, t) (0, 1))
    (((hu.continuous_fderiv one_ne_zero).comp (Continuous.prodMk_right s)).clm_apply
      continuous_const)
    (fun t ↦ hasDerivAt_slice_right (hu.differentiable one_ne_zero _))
    (by simpa using huper s 0)
    (fun t _ ↦ by rw [← dist_eq_norm, dist_comm]; exact (hSA hs t).le) t ht
  simpa only [sliceDefect_def] using h

section SquareIntegrable

variable (hcyl : ∀ u, IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u)
  (hKt : ContDiff ℝ (⊤ : ℕ∞) (uncurry Kt))
  (hJ : ContDiff ℝ (⊤ : ℕ∞)
    fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
  (hKtper : ∀ s t, Kt (s, t + 1) = Kt (s, t)) (hJper : ∀ s t, J (s, t + 1) = J (s, t))
  (hB : IsCompact B) (hJt : ∀ z, ∀ x ∈ B, ω.Tames (J z x))
include hcyl hKt hJ hKtper hJper hB hJt

/-- A cylinder is square integrably close to its limit orbit on a half-cylinder `s > T`. -/
private theorem exists_integrableOn_norm_sub_sq_pos {L : ℝ≥0}
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension Hp)) {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (Hp t) (x t)) t)
    (hnd : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hp hL 0 1) (x 0))
    (hu : u ∈ ω.floerCylinderSet J Ks Kt B E)
    (hlim : TendstoUniformly (fun s t ↦ u (s, t)) x atTop) :
    ∃ T₀, ∀ T ≥ T₀, IntegrableOn (fun z ↦ ‖u z - x z.2‖ ^ 2) (Ioi T ×ˢ Icc 0 1) := by
  obtain ⟨hH, hJe, -, hJeper, hJet⟩ := endData_pos hcyl hKt hJ hKtper hJper hJt
  have hu' := mem_floerCylinderSet.1 hu
  obtain ⟨c, hc, M, hcM⟩ := exists_pos_forall_mul_norm_sq_le_and_norm_le hB
    hJe.continuous.continuousOn hJeper hJet
  obtain ⟨A, hA, h⟩ := exists_mem_forall_integrableOn_norm_sub_sq hH hL (hu'.1.of_le (by simp))
    hu'.2.1 hx hnd hlim
  obtain ⟨T₁, hT₁⟩ := mem_atTop_sets.1 hA
  refine ⟨max T₁ R, fun T hT ↦ h _ (fun s hs ↦ hT₁ s ?_) measurableSet_Ioi ?_⟩
  · exact (le_max_left _ _).trans (hT.trans (mem_Ioi.1 hs).le)
  have hR : Ioi T ⊆ Ici R := fun s hs ↦ (le_max_right _ _).trans (hT.trans (mem_Ioi.1 hs).le)
  exact ω.lintegral_norm_sq_sliceDefect_ne_top (measurableSet_Ioi.prod measurableSet_Icc) hc
    (J := fun z ↦ Jp z.2 (u z)) (fun z _ v ↦ (hcM z.2 _ (hu'.2.2.1 z) v).1)
    (fun z _ v ↦ (hcM z.2 _ (hu'.2.2.1 z) v).2) (fun z hz ↦ (floer_pos hcyl hu (hR hz.1)).1)
    ((setLIntegral_pos_le hcyl hu measurableSet_Ioi hR).trans_lt ENNReal.ofReal_lt_top).ne

/-- A cylinder is square integrably close to its limit orbit on a half-cylinder `s < -T`. -/
private theorem exists_integrableOn_norm_sub_sq_neg {L : ℝ≥0}
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension Hm)) {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (Hm t) (x t)) t)
    (hnd : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hm hL 0 1) (x 0))
    (hu : u ∈ ω.floerCylinderSet J Ks Kt B E)
    (hlim : TendstoUniformly (fun s t ↦ u (s, t)) x atBot) :
    ∃ T₀, ∀ T ≥ T₀, IntegrableOn (fun z ↦ ‖u z - x z.2‖ ^ 2) (Iio (-T) ×ˢ Icc 0 1) := by
  obtain ⟨hH, hJe, -, hJeper, hJet⟩ := endData_neg hcyl hKt hJ hKtper hJper hJt
  have hu' := mem_floerCylinderSet.1 hu
  obtain ⟨c, hc, M, hcM⟩ := exists_pos_forall_mul_norm_sq_le_and_norm_le hB
    hJe.continuous.continuousOn hJeper hJet
  obtain ⟨A, hA, h⟩ := exists_mem_forall_integrableOn_norm_sub_sq hH hL (hu'.1.of_le (by simp))
    hu'.2.1 hx hnd hlim
  obtain ⟨T₁, hT₁⟩ := mem_atBot_sets.1 hA
  refine ⟨max (-T₁) R, fun T hT ↦ h _ (fun s hs ↦ hT₁ s ?_) measurableSet_Iio ?_⟩
  · linarith [mem_Iio.1 hs, (le_max_left (-T₁) R).trans hT]
  have hR : Iio (-T) ⊆ Iic (-R) := fun s hs ↦ by
    simp only [mem_Iic]
    linarith [mem_Iio.1 hs, (le_max_right (-T₁) R).trans hT]
  exact ω.lintegral_norm_sq_sliceDefect_ne_top (measurableSet_Iio.prod measurableSet_Icc) hc
    (J := fun z ↦ Jm z.2 (u z)) (fun z _ v ↦ (hcM z.2 _ (hu'.2.2.1 z) v).1)
    (fun z _ v ↦ (hcM z.2 _ (hu'.2.2.1 z) v).2) (fun z hz ↦ (floer_neg hcyl hu (hR hz.1)).1)
    ((setLIntegral_neg_le hcyl hu measurableSet_Iio hR).trans_lt ENNReal.ofReal_lt_top).ne

/-- **Cylinders with the same ends differ by a square integrable section.** Let the Floer data be
smooth, of period one in `t` and cylindrical near the ends, with `J` tamed by `ω` on the compact set
`B`. If two Floer cylinders with values in `B` and finite energy converge uniformly to the same
nondegenerate one-periodic orbits `x₋` of `H₋` and `x₊` of `H₊`, then their difference is square
integrable on `ℝ × [0, 1]`. Near a nondegenerate orbit the distance of a loop to the orbit is
controlled by its defect `∂t u - X_H(u)`, which is square integrable since the energy is finite. -/
theorem integrableOn_norm_sub_sq_of_mem_floerCylinderSet {Lm Lp : ℝ≥0}
    (hLm : LipschitzWith Lm (ω.timeDependentHamiltonianSuspension Hm))
    (hLp : LipschitzWith Lp (ω.timeDependentHamiltonianSuspension Hp)) {xm xp : ℝ → V}
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hm t) (xm t)) t)
    (hndm : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hm hLm 0 1) (xm 0))
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hp t) (xp t)) t)
    (hndp : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hp hLp 0 1) (xp 0))
    (hu : u ∈ ω.floerCylinderSet J Ks Kt B E) (hv : v ∈ ω.floerCylinderSet J Ks Kt B E)
    (hum : TendstoUniformly (fun s t ↦ u (s, t)) xm atBot)
    (hup : TendstoUniformly (fun s t ↦ u (s, t)) xp atTop)
    (hvm : TendstoUniformly (fun s t ↦ v (s, t)) xm atBot)
    (hvp : TendstoUniformly (fun s t ↦ v (s, t)) xp atTop) :
    IntegrableOn (fun z ↦ ‖u z - v z‖ ^ 2) (univ ×ˢ Icc 0 1) := by
  have hc : Continuous fun z ↦ ‖u z - v z‖ ^ 2 :=
    (((mem_floerCylinderSet.1 hu).1.continuous.sub
      (mem_floerCylinderSet.1 hv).1.continuous).norm).pow 2
  -- Both maps are square integrably close to a common loop on each end.
  have hend {S : Set ℝ} {x : ℝ → V} (h₁ : IntegrableOn (fun z ↦ ‖u z - x z.2‖ ^ 2) (S ×ˢ Icc 0 1))
      (h₂ : IntegrableOn (fun z ↦ ‖v z - x z.2‖ ^ 2) (S ×ˢ Icc 0 1)) :
      IntegrableOn (fun z ↦ ‖u z - v z‖ ^ 2) (S ×ˢ Icc 0 1) := by
    refine ((h₁.add h₂).const_mul 2).mono' hc.aestronglyMeasurable (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply]
    have h := norm_sub_le (u z - x z.2) (v z - x z.2)
    rw [sub_sub_sub_cancel_right] at h
    nlinarith [sq_nonneg (‖u z - x z.2‖ - ‖v z - x z.2‖), norm_nonneg (u z - v z)]
  obtain ⟨T₁, h₁⟩ := exists_integrableOn_norm_sub_sq_pos hcyl hKt hJ hKtper hJper hB hJt hLp
    hxp hndp hu hup
  obtain ⟨T₂, h₂⟩ := exists_integrableOn_norm_sub_sq_pos hcyl hKt hJ hKtper hJper hB hJt hLp
    hxp hndp hv hvp
  obtain ⟨T₃, h₃⟩ := exists_integrableOn_norm_sub_sq_neg hcyl hKt hJ hKtper hJper hB hJt hLm
    hxm hndm hu hum
  obtain ⟨T₄, h₄⟩ := exists_integrableOn_norm_sub_sq_neg hcyl hKt hJ hKtper hJper hB hJt hLm
    hxm hndm hv hvm
  set T := max (max T₁ T₂) (max T₃ T₄)
  have hcover : (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 ⊆
      Iio (-T) ×ˢ Icc 0 1 ∪ Icc (-T) T ×ˢ Icc 0 1 ∪ Ioi T ×ˢ Icc 0 1 := fun z hz ↦ by
    rcases lt_or_ge z.1 (-T) with h | h
    · exact .inl (.inl ⟨h, hz.2⟩)
    · rcases le_or_gt z.1 T with h' | h'
      exacts [.inl (.inr ⟨⟨h, h'⟩, hz.2⟩), .inr ⟨h', hz.2⟩]
  exact (((hend (h₃ T (by simp [T])) (h₄ T (by simp [T]))).union
    (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))).union
      (hend (h₁ T (by simp [T])) (h₂ T (by simp [T])))).mono_set hcover

end SquareIntegrable

end TauCeti.SymplecticForm
