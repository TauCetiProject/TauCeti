/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Action
public import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet
public import TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Asymptotic
public import TauCeti.Geometry.Symplectic.Hamiltonian.TimeDependent
import TauCeti.Analysis.ODE.PeriodicOrbitLimit.Convergence
import TauCeti.Geometry.Symplectic.Floer.Compactness.Limit
import TauCeti.Geometry.Symplectic.Floer.ExponentialDecay.SquareIntegrable
import TauCeti.Geometry.Symplectic.Floer.Pregluing.ThinNeck
import TauCeti.Topology.UniformSpace.UniformConvergence.Periodic

/-!
# The ends of continuation cylinders and of their limits

Let `(V, ω)` be a finite-dimensional symplectic vector space with smooth Floer data that are of
period one in `t` and cylindrical near the ends, with Hamiltonians `H₋` and `H₊` there, and with `J`
tamed by `ω` on a compact set `B`; the periodicity of `J` is assumed only where it is used. Consider
the Floer cylinders with values in `B` and energy at most `E`
(`TauCeti.SymplecticForm.floerCylinderSet`). Where the flows of `H₋` and `H₊` or the nondegeneracy
of their orbits are used, their suspended Hamiltonian vector fields
(`TauCeti.SymplecticForm.timeDependentHamiltonianSuspension`) are assumed globally Lipschitz, a
restriction on the growth of `H₋` and `H₊`. When moreover the one-periodic orbits of `H₋` and `H₊`
in `B` are nondegenerate, this file describes the cylinders near the ends, one at a time and along a
convergent sequence. In the statements about several cylinders, each may solve the Floer equation
for data of its own, as at varying parameters of a family of data, as long as the end data and the
radius are the same.

* **One cylinder.** Beyond the radius of the data it is a Floer half-cylinder of the end data
  (`TauCeti.SymplecticForm.isFloerHalfCylinder_of_mem_floerCylinderSet`). Its loops converge
  uniformly to a one-periodic orbit at each end
  (`TauCeti.SymplecticForm.exists_periodic_tendstoUniformly_atTop_of_mem_floerCylinderSet`,
  `TauCeti.SymplecticForm.exists_periodic_tendstoUniformly_atBot_of_mem_floerCylinderSet`). If one
  point of the loops is known to converge to a point of an orbit, the loops converge uniformly to
  that orbit, nondegenerate or not
  (`TauCeti.SymplecticForm.tendstoUniformly_atTop_of_mem_floerCylinderSet`,
  `TauCeti.SymplecticForm.tendstoUniformly_atBot_of_mem_floerCylinderSet`), and the actions of the
  loops tend to its action
  (`TauCeti.SymplecticForm.tendsto_hamiltonianAction_of_mem_floerCylinderSet`). The defect
  `∂t u - X_{H±}(u)` decays there
  (`TauCeti.SymplecticForm.tendstoUniformlyOn_sliceDefect_atTop_of_mem_floerCylinderSet`,
  `TauCeti.SymplecticForm.tendstoUniformlyOn_sliceDefect_atBot_of_mem_floerCylinderSet`). The
  hypotheses that the linear theory makes on the ends are collected in `TauCeti.SymplecticForm.`
  `isCylindricalNearEnds_and_tendstoUniformlyOn_and_periodic_of_mem_floerCylinderSet`.
* **The orbits of a limit.** Let cylinders `w_n` from `x₋` to `x₊` converge in `C¹` on compact sets
  to a cylinder `v` from `y₋` to `y₊`. On each end, where the data do not depend on `s`, the action
  of the loops increases by the energy, so `A(x₋) ≤ A(y₋) ≤ A(x₋) + E` and
  `A(x₊) - E ≤ A(y₊) ≤ A(x₊)`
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

variable {u₀ : ℝ × ℝ → V} (hcyl : IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u₀)
include hcyl

/-- For `s ≥ R` a cylinder solves the Floer equation of the positive end, with the same energy
density. -/
private theorem floer_pos (hu : u ∈ ω.floerCylinderSet J Ks Kt B E) {z : ℝ × ℝ} (hz : R ≤ z.1) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jp z.2 (u z))
        (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ Hp w.2) u z : ℝ × ℝ →ₗ[ℝ] V) ∧
      ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ Hp w.2) u z = ω.floerEnergyDensity Ks Kt u z :=
  ⟨(hcyl.isComplexLinearMap_perturbedFDeriv_iff_of_le u hz).2
    (isComplexLinearMap_of_mem_floerCylinderSet hu z), hcyl.floerEnergyDensity_eq_of_le u hz⟩

/-- For `s ≤ -R` a cylinder solves the Floer equation of the negative end, with the same energy
density. -/
private theorem floer_neg (hu : u ∈ ω.floerCylinderSet J Ks Kt B E) {z : ℝ × ℝ} (hz : z.1 ≤ -R) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jm z.2 (u z))
        (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ Hm w.2) u z : ℝ × ℝ →ₗ[ℝ] V) ∧
      ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ Hm w.2) u z = ω.floerEnergyDensity Ks Kt u z :=
  ⟨(hcyl.isComplexLinearMap_perturbedFDeriv_iff_of_le_neg u hz).2
    (isComplexLinearMap_of_mem_floerCylinderSet hu z), hcyl.floerEnergyDensity_eq_of_le_neg u hz⟩

/-- The energy of a cylinder over a part of the positive end is at most `E`. -/
private theorem setLIntegral_pos_le (hu : u ∈ ω.floerCylinderSet J Ks Kt B E) {S : Set ℝ}
    (hS : MeasurableSet S) (hSR : S ⊆ Ici R) :
    ∫⁻ z in S ×ˢ Icc 0 1, ENNReal.ofReal
      (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ Hp w.2) u z) ≤ ENNReal.ofReal E := by
  rw [setLIntegral_congr_fun (hS.prod measurableSet_Icc) fun z hz ↦ by
    rw [(floer_pos hcyl hu (hSR hz.1)).2]]
  exact (lintegral_mono_set (prod_mono (subset_univ _) le_rfl)).trans
    (setLIntegral_floerEnergyDensity_le_of_mem_floerCylinderSet hu)

/-- The energy of a cylinder over a part of the negative end is at most `E`. -/
private theorem setLIntegral_neg_le (hu : u ∈ ω.floerCylinderSet J Ks Kt B E) {S : Set ℝ}
    (hS : MeasurableSet S) (hSR : S ⊆ Iic (-R)) :
    ∫⁻ z in S ×ˢ Icc 0 1, ENNReal.ofReal
      (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ Hm w.2) u z) ≤ ENNReal.ofReal E := by
  rw [setLIntegral_congr_fun (hS.prod measurableSet_Icc) fun z hz ↦ by
    rw [(floer_neg hcyl hu (hSR hz.1)).2]]
  exact (lintegral_mono_set (prod_mono (subset_univ _) le_rfl)).trans
    (setLIntegral_floerEnergyDensity_le_of_mem_floerCylinderSet hu)

/-- **The positive end of a cylinder is a half-cylinder.** Beyond `R`, a Floer cylinder with values
in `B` and energy at most `E` whose loops converge uniformly to `x` at `+∞` is a Floer half-cylinder
of the data `(H₊, J₊)` of the positive end. -/
theorem isFloerHalfCylinder_of_mem_floerCylinderSet (hu : u ∈ ω.floerCylinderSet J Ks Kt B E)
    {x : ℝ → V} (hlim : TendstoUniformly (fun s t ↦ u (s, t)) x atTop) :
    ω.IsFloerHalfCylinder Hp Jp B E R x u where
  contDiffOn := (contDiff_of_mem_floerCylinderSet hu).contDiffOn
  periodic s _ := periodic_of_mem_floerCylinderSet hu s
  mem _ _ _ := mem_of_mem_floerCylinderSet hu _
  isComplexLinearMap _ hz := (floer_pos hcyl hu (mem_Ioi.1 hz.1).le).1
  setLIntegral_floerEnergyDensity_le :=
    setLIntegral_pos_le hcyl hu measurableSet_Ioi Ioi_subset_Ici_self
  tendstoUniformly := hlim

end Ends

section DefectIntegral

variable {u₀ : ℝ × ℝ → V} (hcyl : IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u₀)
  (hKt : ContDiff ℝ (⊤ : ℕ∞) (uncurry Kt))
  (hJ : ContDiff ℝ (⊤ : ℕ∞)
    fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
  (hJper : ∀ s t, J (s, t + 1) = J (s, t))
  (hB : IsCompact B) (hJt : ∀ z, ∀ x ∈ B, ω.Tames (J z x))
include hcyl hKt hJ hJper hB hJt

/-- The defect of a cylinder is square integrable over every part of the positive end. -/
private theorem lintegral_norm_sq_sliceDefect_ne_top_pos (hu : u ∈ ω.floerCylinderSet J Ks Kt B E)
    {S : Set ℝ} (hS : MeasurableSet S) (hSR : S ⊆ Ici R) :
    ∫⁻ z in S ×ˢ Icc 0 1, ENNReal.ofReal
      (‖sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hp t)) u z‖ ^ 2) ≠ ⊤ := by
  obtain ⟨c, hc, M, hcM⟩ := exists_pos_forall_mul_norm_sq_le_and_norm_le hB
    (hcyl.contDiff_endData_pos hJ hKt).1.continuous.continuousOn
    (hcyl.periodic_almostComplex_pos hJper) (hcyl.tames_almostComplex_pos hJt)
  exact ω.lintegral_norm_sq_sliceDefect_ne_top (hS.prod measurableSet_Icc) hc
    (J := fun z ↦ Jp z.2 (u z)) (fun z _ v ↦ (hcM z.2 _ (mem_of_mem_floerCylinderSet hu z) v).1)
    (fun z _ v ↦ (hcM z.2 _ (mem_of_mem_floerCylinderSet hu z) v).2)
    (fun z hz ↦ (floer_pos hcyl hu (hSR hz.1)).1)
    ((setLIntegral_pos_le hcyl hu hS hSR).trans_lt ENNReal.ofReal_lt_top).ne

/-- The defect of a cylinder is square integrable over every part of the negative end. -/
private theorem lintegral_norm_sq_sliceDefect_ne_top_neg (hu : u ∈ ω.floerCylinderSet J Ks Kt B E)
    {S : Set ℝ} (hS : MeasurableSet S) (hSR : S ⊆ Iic (-R)) :
    ∫⁻ z in S ×ˢ Icc 0 1, ENNReal.ofReal
      (‖sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hm t)) u z‖ ^ 2) ≠ ⊤ := by
  obtain ⟨c, hc, M, hcM⟩ := exists_pos_forall_mul_norm_sq_le_and_norm_le hB
    (hcyl.contDiff_endData_neg hJ hKt).1.continuous.continuousOn
    (hcyl.periodic_almostComplex_neg hJper) (hcyl.tames_almostComplex_neg hJt)
  exact ω.lintegral_norm_sq_sliceDefect_ne_top (hS.prod measurableSet_Icc) hc
    (J := fun z ↦ Jm z.2 (u z)) (fun z _ v ↦ (hcM z.2 _ (mem_of_mem_floerCylinderSet hu z) v).1)
    (fun z _ v ↦ (hcM z.2 _ (mem_of_mem_floerCylinderSet hu z) v).2)
    (fun z hz ↦ (floer_neg hcyl hu (hSR hz.1)).1)
    ((setLIntegral_neg_le hcyl hu hS hSR).trans_lt ENNReal.ofReal_lt_top).ne

end DefectIntegral

/-! ### Convergence to periodic orbits -/

/-- The limit of the loops `u(s, ·)` of a Floer cylinder along a filter has period one. -/
theorem periodic_of_tendsto_of_mem_floerCylinderSet (hu : u ∈ ω.floerCylinderSet J Ks Kt B E)
    {l : Filter ℝ} [l.NeBot] {x : ℝ → V} (hlim : ∀ t, Tendsto (fun s ↦ u (s, t)) l (𝓝 (x t))) :
    Periodic x 1 := fun t ↦
  tendsto_nhds_unique ((hlim (t + 1)).congr fun s ↦ periodic_of_mem_floerCylinderSet hu s t)
    (hlim t)

/-- The limit of the loops `u(s, ·)` of a Floer cylinder with values in a closed set `B`, along a
filter, stays in `B`. -/
theorem mem_of_tendsto_of_mem_floerCylinderSet (hB : IsClosed B)
    (hu : u ∈ ω.floerCylinderSet J Ks Kt B E) {l : Filter ℝ} [l.NeBot] {x : ℝ → V}
    (hlim : ∀ t, Tendsto (fun s ↦ u (s, t)) l (𝓝 (x t))) (t : ℝ) : x t ∈ B :=
  hB.mem_of_tendsto (hlim t) (.of_forall fun _ ↦ mem_of_mem_floerCylinderSet hu _)

section Limits

variable {u₀ : ℝ × ℝ → V} (hcyl : IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u₀)
  (hKs : ContDiff ℝ (⊤ : ℕ∞) (uncurry Ks)) (hKt : ContDiff ℝ (⊤ : ℕ∞) (uncurry Kt))
  (hJ : ContDiff ℝ (⊤ : ℕ∞)
    fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
  (hKsper : ∀ s t, Ks (s, t + 1) = Ks (s, t)) (hKtper : ∀ s t, Kt (s, t + 1) = Kt (s, t))
  (hJper : ∀ s t, J (s, t + 1) = J (s, t))
  (hB : IsCompact B) (hJt : ∀ z, ∀ x ∈ B, ω.Tames (J z x))
include hcyl hKs hKt hJ hKsper hKtper hJper hB hJt

/-- **A continuation cylinder converges to a periodic orbit at `+∞`.** Let the Floer data be
smooth, of period one in `t` and cylindrical near the ends, with `J` tamed by `ω` on the compact set
`B`. Let the suspended vector field of `H₊` be globally Lipschitz, and let the one-periodic orbits
of `H₊` in `B` be nondegenerate. Then for every Floer cylinder `u` with values in `B` and energy at
most `E` the loops `u(s, ·)` converge uniformly, as `s → ∞`, to a one-periodic orbit of `H₊` in
`B`. -/
theorem exists_periodic_tendstoUniformly_atTop_of_mem_floerCylinderSet {L : ℝ≥0}
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension Hp))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hp t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hp hL 0 1) (y 0))
    (hu : u ∈ ω.floerCylinderSet J Ks Kt B E) :
    ∃ x : ℝ → V, Periodic x 1 ∧ (∀ t, HasDerivAt x (ω.hamiltonianVectorField (Hp t) (x t)) t) ∧
      (∀ t, x t ∈ B) ∧ TendstoUniformly (fun s t ↦ u (s, t)) x atTop := by
  obtain ⟨hJe, hH⟩ := hcyl.contDiff_endData_pos hJ hKt
  have hHper := hcyl.periodic_hamiltonian_pos hKtper
  have hJeper := hcyl.periodic_almostComplex_pos hJper
  have hJet := hcyl.tames_almostComplex_pos hJt
  obtain ⟨M, hM⟩ := exists_forall_norm_fderiv_le_of_mem_floerCylinderSet hcyl (hKs.of_le (by simp))
    (hKt.of_le (by simp)) (hJ.of_le (by simp)) hKsper hKtper hB hJt E
  obtain ⟨c, hc, M', hcM⟩ := exists_pos_forall_mul_norm_sq_le_and_norm_le hB
    hJe.continuous.continuousOn hJeper hJet
  obtain ⟨x, hxper, hx, hlim⟩ := ω.exists_periodic_hasDerivAt_tendstoUniformly_atTop_of_floer
    (a := R) (J := fun z ↦ Jp z.2 (u z)) (hH.of_le (by simp)) hHper
    (contDiff_of_mem_floerCylinderSet hu).contDiffOn
    (fun s _ t ↦ periodic_of_mem_floerCylinderSet hu s t) hB
    (fun s _ t ↦ mem_of_mem_floerCylinderSet hu _) hc
    (fun z _ v ↦ (hcM z.2 _ (mem_of_mem_floerCylinderSet hu z) v).1)
    (fun z _ v ↦ (hcM z.2 _ (mem_of_mem_floerCylinderSet hu z) v).2)
    (fun z hz ↦ (floer_pos hcyl hu (mem_Ioi.1 hz.1).le).1)
    ((setLIntegral_pos_le hcyl hu measurableSet_Ioi Ioi_subset_Ici_self).trans_lt
      ENNReal.ofReal_lt_top).ne (fun z _ ↦ hM u hu z) hL hnd
  exact ⟨x, hxper, hx, mem_of_tendsto_of_mem_floerCylinderSet hB.isClosed hu hlim.tendsto_at, hlim⟩

/-- **A continuation cylinder converges to a periodic orbit at `-∞`.** The counterpart of
`TauCeti.SymplecticForm.exists_periodic_tendstoUniformly_atTop_of_mem_floerCylinderSet` for the
Hamiltonian `H₋` of the negative end, whose suspended vector field is globally Lipschitz and whose
one-periodic orbits in `B` are nondegenerate. -/
theorem exists_periodic_tendstoUniformly_atBot_of_mem_floerCylinderSet {L : ℝ≥0}
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension Hm))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hm t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hm hL 0 1) (y 0))
    (hu : u ∈ ω.floerCylinderSet J Ks Kt B E) :
    ∃ x : ℝ → V, Periodic x 1 ∧ (∀ t, HasDerivAt x (ω.hamiltonianVectorField (Hm t) (x t)) t) ∧
      (∀ t, x t ∈ B) ∧ TendstoUniformly (fun s t ↦ u (s, t)) x atBot := by
  obtain ⟨hJe, hH⟩ := hcyl.contDiff_endData_neg hJ hKt
  have hHper := hcyl.periodic_hamiltonian_neg hKtper
  have hJeper := hcyl.periodic_almostComplex_neg hJper
  have hJet := hcyl.tames_almostComplex_neg hJt
  obtain ⟨M, hM⟩ := exists_forall_norm_fderiv_le_of_mem_floerCylinderSet hcyl (hKs.of_le (by simp))
    (hKt.of_le (by simp)) (hJ.of_le (by simp)) hKsper hKtper hB hJt E
  obtain ⟨c, hc, M', hcM⟩ := exists_pos_forall_mul_norm_sq_le_and_norm_le hB
    hJe.continuous.continuousOn hJeper hJet
  obtain ⟨x, hxper, hx, hlim⟩ := ω.exists_periodic_hasDerivAt_tendstoUniformly_atBot_of_floer
    (a := -R) (J := fun z ↦ Jm z.2 (u z)) (hH.of_le (by simp)) hHper
    (contDiff_of_mem_floerCylinderSet hu).contDiffOn
    (fun s _ t ↦ periodic_of_mem_floerCylinderSet hu s t) hB
    (fun s _ t ↦ mem_of_mem_floerCylinderSet hu _) hc
    (fun z _ v ↦ (hcM z.2 _ (mem_of_mem_floerCylinderSet hu z) v).1)
    (fun z _ v ↦ (hcM z.2 _ (mem_of_mem_floerCylinderSet hu z) v).2)
    (fun z hz ↦ (floer_neg hcyl hu (mem_Iio.1 hz.1).le).1)
    ((setLIntegral_neg_le hcyl hu measurableSet_Iio Iio_subset_Iic_self).trans_lt
      ENNReal.ofReal_lt_top).ne (fun z _ ↦ hM u hu z) hL hnd
  exact ⟨x, hxper, hx, mem_of_tendsto_of_mem_floerCylinderSet hB.isClosed hu hlim.tendsto_at, hlim⟩

/-- **Convergence at one point of the loops suffices, at `+∞`.** Let the Floer data be smooth, of
period one in `t` and cylindrical near the ends, with `J` tamed by `ω` on the compact set `B`, and
let the suspended vector field of `H₊` be globally Lipschitz. If the points `u(s, 0)` of a Floer
cylinder with values in `B` and energy at most `E` converge to `x(0)` as `s → ∞`, for an orbit `x`
of `H₊`, then its loops converge uniformly to `x`. The orbits need not be nondegenerate: every
uniform cluster point of the loops is an orbit through `x(0)`, hence equal to `x`. -/
theorem tendstoUniformly_atTop_of_mem_floerCylinderSet {L : ℝ≥0}
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension Hp))
    (hu : u ∈ ω.floerCylinderSet J Ks Kt B E) {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (Hp t) (x t)) t)
    (hux : Tendsto (fun s ↦ u (s, 0)) atTop (𝓝 (x 0))) :
    TendstoUniformly (fun s t ↦ u (s, t)) x atTop := by
  have hH := (hcyl.contDiff_endData_pos hJ hKt).2
  have hHper := hcyl.periodic_hamiltonian_pos hKtper
  obtain ⟨M, hM⟩ := exists_forall_norm_fderiv_le_of_mem_floerCylinderSet hcyl (hKs.of_le (by simp))
    (hKt.of_le (by simp)) (hJ.of_le (by simp)) hKsper hKtper hB hJt E
  exact tendstoUniformly_atTop_of_tendsto_apply_zero (a := R)
    (X := fun t ↦ ω.hamiltonianVectorField (Hp t)) (contDiff_of_mem_floerCylinderSet hu).contDiffOn
    (fun s _ t ↦ periodic_of_mem_floerCylinderSet hu s t) hB
    (fun s _ t ↦ mem_of_mem_floerCylinderSet hu _)
    (ω.contDiff_hamiltonianVectorField_uncurry (n := 0) (hH.of_le (by simp))).continuous
    (fun v t ↦ by simp only [hHper t])
    (lintegral_norm_sq_sliceDefect_ne_top_pos hcyl hKt hJ hJper hB hJt hu measurableSet_Ioi
      Ioi_subset_Ici_self)
    (fun z _ ↦ hM u hu z)
    (fun y _ hy hy0 ↦ ω.eq_of_hasDerivAt_hamiltonianVectorField_of_apply_eq _ hL hx hy hy0) hux

/-- **Convergence at one point of the loops suffices, at `-∞`.** Let the Floer data be smooth, of
period one in `t` and cylindrical near the ends, with `J` tamed by `ω` on the compact set `B`, and
let the suspended vector field of `H₋` be globally Lipschitz. If the points `u(s, 0)` of a Floer
cylinder with values in `B` and energy at most `E` converge to `x(0)` as `s → -∞`, for an orbit `x`
of `H₋`, then its loops converge uniformly to `x`. The orbits need not be nondegenerate: every
uniform cluster point of the loops is an orbit through `x(0)`, hence equal to `x`. -/
theorem tendstoUniformly_atBot_of_mem_floerCylinderSet {L : ℝ≥0}
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension Hm))
    (hu : u ∈ ω.floerCylinderSet J Ks Kt B E) {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (Hm t) (x t)) t)
    (hux : Tendsto (fun s ↦ u (s, 0)) atBot (𝓝 (x 0))) :
    TendstoUniformly (fun s t ↦ u (s, t)) x atBot := by
  have hH := (hcyl.contDiff_endData_neg hJ hKt).2
  have hHper := hcyl.periodic_hamiltonian_neg hKtper
  obtain ⟨M, hM⟩ := exists_forall_norm_fderiv_le_of_mem_floerCylinderSet hcyl (hKs.of_le (by simp))
    (hKt.of_le (by simp)) (hJ.of_le (by simp)) hKsper hKtper hB hJt E
  exact tendstoUniformly_atBot_of_tendsto_apply_zero (a := -R)
    (X := fun t ↦ ω.hamiltonianVectorField (Hm t)) (contDiff_of_mem_floerCylinderSet hu).contDiffOn
    (fun s _ t ↦ periodic_of_mem_floerCylinderSet hu s t) hB
    (fun s _ t ↦ mem_of_mem_floerCylinderSet hu _)
    (ω.contDiff_hamiltonianVectorField_uncurry (n := 0) (hH.of_le (by simp))).continuous
    (fun v t ↦ by simp only [hHper t])
    (lintegral_norm_sq_sliceDefect_ne_top_neg hcyl hKt hJ hJper hB hJt hu measurableSet_Iio
      Iio_subset_Iic_self)
    (fun z _ ↦ hM u hu z)
    (fun y _ hy hy0 ↦ ω.eq_of_hasDerivAt_hamiltonianVectorField_of_apply_eq _ hL hx hy hy0) hux

omit hJper in
/-- **The action of the loops of a cylinder at its ends.** Let the Floer data be smooth and
cylindrical near the ends, with `Ks` and `Kt` of period one in `t` and `J` tamed by `ω` on the
compact set `B`. If the loops `u(s, ·)` of a Floer cylinder with values in `B` and finite energy
converge uniformly to an orbit `x` of `H`, along `s → ∞` or `s → -∞`, then their actions for `H`
converge to the action of `x`. -/
theorem tendsto_hamiltonianAction_of_mem_floerCylinderSet {H : ℝ → V → ℝ}
    (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H)) {l : Filter ℝ} [l.NeBot] [l.IsCountablyGenerated]
    (hu : u ∈ ω.floerCylinderSet J Ks Kt B E) {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hlim : TendstoUniformly (fun s t ↦ u (s, t)) x l) :
    Tendsto (fun s ↦ ω.hamiltonianAction H (fun t ↦ u (s, t))) l
      (𝓝 (ω.hamiltonianAction H x)) := by
  obtain ⟨M, hM⟩ := exists_forall_norm_fderiv_le_of_mem_floerCylinderSet hcyl (hKs.of_le (by simp))
    (hKt.of_le (by simp)) (hJ.of_le (by simp)) hKsper hKtper hB hJt E
  exact ω.tendsto_hamiltonianAction_slice_of_tendstoUniformly hH.continuous
    (contDiff_of_mem_floerCylinderSet hu)
    (fun s ↦ by simpa using periodic_of_mem_floerCylinderSet hu s 0) (hM u hu)
    (ω.contDiff_of_hasDerivAt_hamiltonianVectorField (n := 0) (hH.of_le (by simp)) hx)
    (by simpa using periodic_of_tendsto_of_mem_floerCylinderSet hu hlim.tendsto_at 0) hlim

omit hJper in
/-- Beyond `R` the action of the loops of a cylinder that converges to the orbit `x` of `H₊` lies
between `A(x) - E` and `A(x)`, for `E ≥ 0`. -/
private theorem hamiltonianAction_slice_mem_Icc_pos (hu : u ∈ ω.floerCylinderSet J Ks Kt B E)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (Hp t) (x t)) t)
    (hlim : TendstoUniformly (fun s t ↦ u (s, t)) x atTop) {s : ℝ} (hs : R < s) :
    ω.hamiltonianAction Hp (fun t ↦ u (s, t)) ∈
      Icc (ω.hamiltonianAction Hp x - max E 0) (ω.hamiltonianAction Hp x) := by
  obtain ⟨-, hH⟩ := hcyl.contDiff_endData_pos hJ hKt
  have hJet := hcyl.tames_almostComplex_pos hJt
  have hA := tendsto_hamiltonianAction_of_mem_floerCylinderSet hcyl hKs hKt hJ hKsper hKtper hB hJt
    hH hu hx hlim
  exact ω.hamiltonianAction_mem_Icc_of_tendsto_hamiltonianAction (hH.of_le (by simp))
    (contDiff_of_mem_floerCylinderSet hu).contDiffOn
    (fun s _ t ↦ periodic_of_mem_floerCylinderSet hu s t)
    (J := fun z ↦ Jp z.2 (u z)) (fun z _ ↦ hJet _ _ (mem_of_mem_floerCylinderSet hu z))
    (fun z hz ↦ (floer_pos hcyl hu (mem_Ioi.1 hz.1).le).1)
    (setLIntegral_pos_le hcyl hu measurableSet_Ioi Ioi_subset_Ici_self) hA hs

omit hJper in
/-- Below `-R` the action of the loops of a cylinder that converges to the orbit `x` of `H₋` lies
between `A(x)` and `A(x) + E`, for `E ≥ 0`. -/
private theorem hamiltonianAction_slice_mem_Icc_neg (hu : u ∈ ω.floerCylinderSet J Ks Kt B E)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (Hm t) (x t)) t)
    (hlim : TendstoUniformly (fun s t ↦ u (s, t)) x atBot) {s : ℝ} (hs : s < -R) :
    ω.hamiltonianAction Hm (fun t ↦ u (s, t)) ∈
      Icc (ω.hamiltonianAction Hm x) (ω.hamiltonianAction Hm x + max E 0) := by
  obtain ⟨-, hH⟩ := hcyl.contDiff_endData_neg hJ hKt
  have hJet := hcyl.tames_almostComplex_neg hJt
  have hA := tendsto_hamiltonianAction_of_mem_floerCylinderSet hcyl hKs hKt hJ hKsper hKtper hB hJt
    hH hu hx hlim
  have hF (z : ℝ × ℝ) (hz : z ∈ Iio (-R) ×ˢ Icc (0 : ℝ) 1) :=
    (floer_neg hcyl hu (mem_Iio.1 hz.1).le).1
  have hEn := ω.setLIntegral_floerEnergyDensity_Iic_eq_of_tendsto_hamiltonianAction
    (hH.of_le (by simp)) (contDiff_of_mem_floerCylinderSet hu).contDiffOn
    (fun s _ t ↦ periodic_of_mem_floerCylinderSet hu s t)
    (J := fun z ↦ Jm z.2 (u z)) (fun z _ ↦ hJet _ _ (mem_of_mem_floerCylinderSet hu z)) hF hs hA
  have hmono := ω.monotoneOn_hamiltonianAction_of_floer isOpen_Iio (hH.of_le (by simp))
    (contDiff_of_mem_floerCylinderSet hu).contDiffOn
    (fun s _ t ↦ periodic_of_mem_floerCylinderSet hu s t)
    (J := fun z ↦ Jm z.2 (u z)) (fun z _ ↦ hJet _ _ (mem_of_mem_floerCylinderSet hu z)) hF
  refine ⟨le_of_tendsto hA ((eventually_le_atBot s).mono fun s' h ↦
    hmono (lt_of_le_of_lt h hs) hs h), ?_⟩
  have hle := hEn ▸ setLIntegral_neg_le hcyl hu measurableSet_Iic (Iic_subset_Iic.2 hs.le)
  rcases ENNReal.ofReal_le_ofReal_iff'.1 hle with h | h
  · linarith [le_max_left E 0]
  · linarith [le_max_right E 0]

end Limits

/-! ### Limits of cylinders for varying data with common ends -/

section Sequences

variable {ι : Type*} {J : ι → ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ι → ℝ × ℝ → V → ℝ}
  {u₀ : ℝ × ℝ → V}
  (hcyl : ∀ i, IsCylindricalNearEnds (J i) (Ks i) (Kt i) Jm Jp Hm Hp R u₀)
  (hKs : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (uncurry (Ks i)))
  (hKt : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (uncurry (Kt i)))
  (hJ : ∀ i, ContDiff ℝ (⊤ : ℕ∞)
    fun p : (ℝ × ℝ) × V ↦ (J i p.1 p.2).toLinearMap.toContinuousLinearMap)
  (hKsper : ∀ i s t, Ks i (s, t + 1) = Ks i (s, t))
  (hKtper : ∀ i s t, Kt i (s, t + 1) = Kt i (s, t))
  (hJper : ∀ i s t, J i (s, t + 1) = J i (s, t))
  (hB : IsCompact B) (hJt : ∀ i z, ∀ x ∈ B, ω.Tames (J i z x)) {c : ℕ → ι} {c₀ : ι}
  {w : ℕ → ℝ × ℝ → V}
  (hw : ∀ n, w n ∈ ω.floerCylinderSet (J (c n)) (Ks (c n)) (Kt (c n)) B E)
  (hv : v ∈ ω.floerCylinderSet (J c₀) (Ks c₀) (Kt c₀) B E)
  (hlim : TendstoLocallyUniformly w v atTop)
  (hdlim : TendstoLocallyUniformly (fun n ↦ fderiv ℝ (w n)) (fderiv ℝ v) atTop)
include hcyl hKs hKt hJ hKsper hKtper hJper hB hJt hw hv hlim hdlim

omit hJper in
/-- **The action of the limit orbit at `+∞`.** Let the Floer data `(J_i, Ks_i, Kt_i)` be smooth and
cylindrical near the ends, with end data and radius independent of `i`, with `Ks_i` and `Kt_i` of
period one in `t` and `J_i` tamed by `ω` on the compact set `B`. Let Floer cylinders `w_n` for the
data at `c_n`, with values in `B` and energy at most `E ≥ 0`, all converging to the orbit `x` of
`H₊` at `+∞`, converge in `C¹` on compact sets to a cylinder `v` for the data at `c₀` with values in
`B`, and let `v` converge to the orbit `y` at `+∞`. Then `A(x) - E ≤ A(y) ≤ A(x)`: the energy lost
at the end is `A(x) - A(y)`. -/
theorem hamiltonianAction_mem_Icc_of_tendstoLocallyUniformly_atTop {x y : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (Hp t) (x t)) t)
    (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hp t) (y t)) t)
    (hwx : ∀ n, TendstoUniformly (fun s t ↦ w n (s, t)) x atTop)
    (hvy : TendstoUniformly (fun s t ↦ v (s, t)) y atTop) :
    ω.hamiltonianAction Hp y ∈
      Icc (ω.hamiltonianAction Hp x - max E 0) (ω.hamiltonianAction Hp x) := by
  have hH := ((hcyl c₀).contDiff_endData_pos (hJ c₀) (hKt c₀)).2
  refine isClosed_Icc.mem_of_tendsto (tendsto_hamiltonianAction_of_mem_floerCylinderSet (hcyl c₀)
    (hKs c₀) (hKt c₀) (hJ c₀) (hKsper c₀) (hKtper c₀) hB (hJt c₀) hH hv hy hvy)
    ((eventually_gt_atTop R).mono fun s hs ↦ ?_)
  exact isClosed_Icc.mem_of_tendsto
    (ω.tendsto_hamiltonianAction_slice_of_tendstoLocallyUniformly hH.continuous
      (.of_forall fun n ↦ contDiff_of_mem_floerCylinderSet (n := 1) (hw n))
      (contDiff_of_mem_floerCylinderSet (n := 1) hv) hlim hdlim s)
    (.of_forall fun n ↦ hamiltonianAction_slice_mem_Icc_pos (hcyl _) (hKs _) (hKt _) (hJ _)
      (hKsper _) (hKtper _) hB (hJt _) (hw n) hx (hwx n) hs)

omit hJper in
/-- **The action of the limit orbit at `-∞`.** The counterpart of
`TauCeti.SymplecticForm.hamiltonianAction_mem_Icc_of_tendstoLocallyUniformly_atTop`, under the same
assumptions on the data and on the cylinders `w_n` and `v` with values in `B`: if the `w_n`
converge to the orbit `x` of `H₋` and their limit `v` to the orbit `y` at `-∞`, then
`A(x) ≤ A(y) ≤ A(x) + E`, for `E ≥ 0`. -/
theorem hamiltonianAction_mem_Icc_of_tendstoLocallyUniformly_atBot {x y : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (Hm t) (x t)) t)
    (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hm t) (y t)) t)
    (hwx : ∀ n, TendstoUniformly (fun s t ↦ w n (s, t)) x atBot)
    (hvy : TendstoUniformly (fun s t ↦ v (s, t)) y atBot) :
    ω.hamiltonianAction Hm y ∈
      Icc (ω.hamiltonianAction Hm x) (ω.hamiltonianAction Hm x + max E 0) := by
  have hH := ((hcyl c₀).contDiff_endData_neg (hJ c₀) (hKt c₀)).2
  refine isClosed_Icc.mem_of_tendsto (tendsto_hamiltonianAction_of_mem_floerCylinderSet (hcyl c₀)
    (hKs c₀) (hKt c₀) (hJ c₀) (hKsper c₀) (hKtper c₀) hB (hJt c₀) hH hv hy hvy)
    ((eventually_lt_atBot (-R)).mono fun s hs ↦ ?_)
  exact isClosed_Icc.mem_of_tendsto
    (ω.tendsto_hamiltonianAction_slice_of_tendstoLocallyUniformly hH.continuous
      (.of_forall fun n ↦ contDiff_of_mem_floerCylinderSet (n := 1) (hw n))
      (contDiff_of_mem_floerCylinderSet (n := 1) hv) hlim hdlim s)
    (.of_forall fun n ↦ hamiltonianAction_slice_mem_Icc_neg (hcyl _) (hKs _) (hKt _) (hJ _)
      (hKsper _) (hKtper _) hB (hJt _) (hw n) hx (hwx n) hs)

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
  obtain ⟨hJe, hH⟩ := (hcyl c₀).contDiff_endData_pos (hJ c₀) (hKt c₀)
  have hHper := (hcyl c₀).periodic_hamiltonian_pos (hKtper c₀)
  have hJeper := (hcyl c₀).periodic_almostComplex_pos (hJper c₀)
  have hJet := (hcyl c₀).tames_almostComplex_pos (hJt c₀)
  have hAct {i : ι} {u : ℝ × ℝ → V} (hu : u ∈ ω.floerCylinderSet (J i) (Ks i) (Kt i) B E)
      {x : ℝ → V} := tendsto_hamiltonianAction_of_mem_floerCylinderSet (hcyl i) (hKs i) (hKt i)
    (hJ i) (hKsper i) (hKtper i) hB (hJt i) hH (l := atTop) hu (x := x)
  have hyB := mem_of_tendsto_of_mem_floerCylinderSet hB.isClosed hv hvy.tendsto_at
  have hyper := periodic_of_tendsto_of_mem_floerCylinderSet hv hvy.tendsto_at
  have hwv (s : ℝ) : Tendsto (fun n ↦ w n (s, 0)) atTop (𝓝 (v (s, 0))) :=
    (hlim.tendstoLocallyUniformlyOn (s := univ)).tendsto_at (mem_univ _)
  have hAwv (s : ℝ) := ω.tendsto_hamiltonianAction_slice_of_tendstoLocallyUniformly hH.continuous
    (.of_forall fun n ↦ contDiff_of_mem_floerCylinderSet (n := 1) (hw n))
    (contDiff_of_mem_floerCylinderSet (n := 1) hv) hlim hdlim s
  have h := eventually_eventually_forall_norm_sub_le_and_integral_floerEnergyDensity_le_end
    (l := atTop) (hH.of_le (by simp)) hHper isOpen_univ (hJe.of_le (by simp)).contDiffOn hJeper hB
    (subset_univ _) hJet hL hnd hyper hy hyB (hvy.tendsto_at 0) (hAct hv hy hvy) (w := w)
    (a₀ := R) (c := fun _ ↦ 0) (.of_forall fun _ ↦ le_rfl)
    (fun n ↦ (contDiff_of_mem_floerCylinderSet (hw n)).contDiffOn)
    (fun n s _ t ↦ periodic_of_mem_floerCylinderSet (hw n) s t)
    (fun n s _ t ↦ mem_of_mem_floerCylinderSet (hw n) _)
    (fun n z hz ↦ (floer_pos (hcyl _) (hw n) (mem_Ioi.1 hz.1).le).1)
    (.of_forall fun n ↦ hA ▸ hAct (hw n) hx (hwx n))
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
  obtain ⟨hJe, hH⟩ := (hcyl c₀).contDiff_endData_neg (hJ c₀) (hKt c₀)
  have hHper := (hcyl c₀).periodic_hamiltonian_neg (hKtper c₀)
  have hJeper := (hcyl c₀).periodic_almostComplex_neg (hJper c₀)
  have hJet := (hcyl c₀).tames_almostComplex_neg (hJt c₀)
  have hAct {i : ι} {u : ℝ × ℝ → V} (hu : u ∈ ω.floerCylinderSet (J i) (Ks i) (Kt i) B E)
      {x : ℝ → V} := tendsto_hamiltonianAction_of_mem_floerCylinderSet (hcyl i) (hKs i) (hKt i)
    (hJ i) (hKsper i) (hKtper i) hB (hJt i) hH (l := atBot) hu (x := x)
  have hyB := mem_of_tendsto_of_mem_floerCylinderSet hB.isClosed hv hvy.tendsto_at
  have hyper := periodic_of_tendsto_of_mem_floerCylinderSet hv hvy.tendsto_at
  have hwv (s : ℝ) : Tendsto (fun n ↦ w n (s, 0)) atTop (𝓝 (v (s, 0))) :=
    (hlim.tendstoLocallyUniformlyOn (s := univ)).tendsto_at (mem_univ _)
  have hAwv (s : ℝ) := ω.tendsto_hamiltonianAction_slice_of_tendstoLocallyUniformly hH.continuous
    (.of_forall fun n ↦ contDiff_of_mem_floerCylinderSet (n := 1) (hw n))
    (contDiff_of_mem_floerCylinderSet (n := 1) hv) hlim hdlim s
  have h := eventually_eventually_forall_norm_sub_le_and_integral_floerEnergyDensity_le_end_atBot
    (l := atTop) (hH.of_le (by simp)) hHper isOpen_univ (hJe.of_le (by simp)).contDiffOn hJeper hB
    (subset_univ _) hJet hL hnd hyper hy hyB (hvy.tendsto_at 0) (hAct hv hy hvy) (w := w)
    (a₀ := -R) (c := fun _ ↦ 0) (.of_forall fun _ ↦ le_rfl)
    (.of_forall fun n ↦ (contDiff_of_mem_floerCylinderSet (hw n)).contDiffOn)
    (.of_forall fun n s _ t ↦ periodic_of_mem_floerCylinderSet (hw n) s t)
    (.of_forall fun n s _ t ↦ mem_of_mem_floerCylinderSet (hw n) _)
    (.of_forall fun n z hz ↦ (floer_neg (hcyl _) (hw n) (mem_Iio.1 hz.1).le).1)
    (.of_forall fun n ↦ hA ▸ hAct (hw n) hx (hwx n))
    (.of_forall fun s ↦ by simpa using hwv s) (.of_forall fun s ↦ by simpa using hAwv s) δ hδ
  obtain ⟨T, hT⟩ := h.exists
  exact ⟨T, hT.mono fun n hn s hs t ht ↦
    (hn s).1 (s, t) ⟨⟨le_rfl, by simpa using hs⟩, ht⟩⟩

/-- **Without loss of action the convergence is uniform.** Let the Floer data `(J_i, Ks_i, Kt_i)` be
smooth, of period one in `t` and cylindrical near the ends, with end data and radius independent of
`i`, and with `J_i` tamed by `ω` on the compact set `B`. Let the suspended vector fields of `H₋` and
`H₊` be globally Lipschitz, and let the one-periodic orbits of `H₋` and `H₊` in `B` be
nondegenerate. Let `w_n` be Floer cylinders for the data at `c_n`, with values in `B` and energy at
most `E`, all from the orbit `x₋` to the orbit `x₊`, that converge in `C¹` on compact sets to a
Floer cylinder `v` for the data at `c₀`, from `y₋` to `y₊`. If `A(y₋) = A(x₋)` and `A(y₊) = A(x₊)`,
then `y₋ = x₋`, `y₊ = x₊` and `w_n → v` uniformly on the whole cylinder: no Floer cylinder breaks
off at the ends. -/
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
  refine ⟨ω.eq_of_hasDerivAt_hamiltonianVectorField_of_apply_eq _ hLm hxm hym (s := 0) ?_,
    ω.eq_of_hasDerivAt_hamiltonianVectorField_of_apply_eq _ hLp hxp hyp (s := 0) ?_, ?_⟩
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
  · exact tendstoUniformly_of_forall_exists_eventually_dist_le one_pos hlim
      (fun n s t ↦ periodic_of_mem_floerCylinderSet (hw n) s t)
      (periodic_of_mem_floerCylinderSet hv)
      (fun δ hδ ↦ by simpa only [dist_eq_norm] using hneg hδ)
      fun δ hδ ↦ by simpa only [dist_eq_norm] using hpos hδ

end Sequences

/-! ### Decay of the defect -/

section Defect

variable {u₀ : ℝ × ℝ → V} (hcyl : IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u₀)
  (hKs : ContDiff ℝ (⊤ : ℕ∞) (uncurry Ks)) (hKt : ContDiff ℝ (⊤ : ℕ∞) (uncurry Kt))
  (hJ : ContDiff ℝ (⊤ : ℕ∞)
    fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
  (hKsper : ∀ s t, Ks (s, t + 1) = Ks (s, t)) (hKtper : ∀ s t, Kt (s, t + 1) = Kt (s, t))
  (hB : IsCompact B) (hJt : ∀ z, ∀ x ∈ B, ω.Tames (J z x))
include hcyl hKs hKt hJ hKsper hKtper hB hJt

/-- **The defect of a cylinder decays at `+∞`.** Let the Floer data be smooth and cylindrical near
the ends, with `Ks` and `Kt` of period one in `t` and `J` tamed by `ω` on the compact set `B`. If
the loops of a Floer cylinder with values in `B` and finite energy converge uniformly to an orbit
`x` of `H₊` as `s → ∞`, then `∂t u - X_{H₊_t}(u)` tends to zero as `s → ∞`, uniformly in
`t ∈ [0, 1]`. -/
theorem tendstoUniformlyOn_sliceDefect_atTop_of_mem_floerCylinderSet
    (hu : u ∈ ω.floerCylinderSet J Ks Kt B E) {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (Hp t) (x t)) t)
    (hlim : TendstoUniformly (fun s t ↦ u (s, t)) x atTop) :
    TendstoUniformlyOn (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hp t)) u (s, t)) 0
      atTop (Icc 0 1) := by
  obtain ⟨hJe, hH⟩ := hcyl.contDiff_endData_pos hJ hKt
  obtain ⟨M, hM⟩ := exists_forall_norm_fderiv_le_of_mem_floerCylinderSet hcyl (hKs.of_le (by simp))
    (hKt.of_le (by simp)) (hJ.of_le (by simp)) hKsper hKtper hB hJt E
  exact tendstoUniformlyOn_sliceDefect_of_tendstoUniformly (hH.of_le (by simp))
    (hJe.of_le (by simp)) (fun a ↦ tendsto_atTop_add_const_right _ a tendsto_id)
    (.of_forall fun _ ↦ (contDiff_of_mem_floerCylinderSet hu).contDiffOn)
    (.of_forall fun _ z _ ↦ hM u hu z)
    ((eventually_ge_atTop (R + 1)).mono fun s hs z hz ↦
      (floer_pos hcyl hu (by linarith [hz.1])).1) hx hlim

/-- **The defect of a cylinder decays at `-∞`.** The counterpart of
`TauCeti.SymplecticForm.tendstoUniformlyOn_sliceDefect_atTop_of_mem_floerCylinderSet`, under the
same assumptions on the data: if the loops of a Floer cylinder with values in `B` and finite energy
converge uniformly to an orbit `x` of `H₋` as `s → -∞`, then
`∂t u - X_{H₋_t}(u)` tends to zero as `s → -∞`, uniformly in `t ∈ [0, 1]`. -/
theorem tendstoUniformlyOn_sliceDefect_atBot_of_mem_floerCylinderSet
    (hu : u ∈ ω.floerCylinderSet J Ks Kt B E) {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (Hm t) (x t)) t)
    (hlim : TendstoUniformly (fun s t ↦ u (s, t)) x atBot) :
    TendstoUniformlyOn (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hm t)) u (s, t)) 0
      atBot (Icc 0 1) := by
  obtain ⟨hJe, hH⟩ := hcyl.contDiff_endData_neg hJ hKt
  obtain ⟨M, hM⟩ := exists_forall_norm_fderiv_le_of_mem_floerCylinderSet hcyl (hKs.of_le (by simp))
    (hKt.of_le (by simp)) (hJ.of_le (by simp)) hKsper hKtper hB hJt E
  exact tendstoUniformlyOn_sliceDefect_of_tendstoUniformly (hH.of_le (by simp))
    (hJe.of_le (by simp)) (fun a ↦ tendsto_atBot_add_const_right _ a tendsto_id)
    (.of_forall fun _ ↦ (contDiff_of_mem_floerCylinderSet hu).contDiffOn)
    (.of_forall fun _ z _ ↦ hM u hu z)
    ((eventually_le_atBot (-(R + 1))).mono fun s hs z hz ↦
      (floer_neg hcyl hu (by linarith [hz.2])).1) hx hlim

/-- **The asymptotic hypotheses of the linear theory hold along a cylinder.** Let the Floer data be
smooth and cylindrical near the ends, with `Ks` and `Kt` of period one in `t` and `J` tamed by `ω`
on the compact set `B`. Let the loops of a Floer cylinder `u` with values in `B` and finite energy
converge uniformly to an orbit `x₋` of `H₋` at `-∞` and to an orbit `x₊` of `H₊` at `+∞`. Then the
data are cylindrical near the ends along `u`, the defects `∂t u - X_{H₋}(u)` and
`∂t u - X_{H₊}(u)` tend to zero at `-∞` and at `+∞`, uniformly in `t ∈ [0, 1]`, and `x₋`, `x₊`,
`H₋` and `H₊` have period one. -/
theorem isCylindricalNearEnds_and_tendstoUniformlyOn_and_periodic_of_mem_floerCylinderSet
    (hu : u ∈ ω.floerCylinderSet J Ks Kt B E) {xm xp : ℝ → V}
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hm t) (xm t)) t)
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hp t) (xp t)) t)
    (hum : TendstoUniformly (fun s t ↦ u (s, t)) xm atBot)
    (hup : TendstoUniformly (fun s t ↦ u (s, t)) xp atTop) :
    IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u ∧
      TendstoUniformlyOn (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hm t)) u (s, t))
        0 atBot (Icc 0 1) ∧
      TendstoUniformlyOn (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hp t)) u (s, t))
        0 atTop (Icc 0 1) ∧
      Periodic xm 1 ∧ Periodic xp 1 ∧ Periodic Hm 1 ∧ Periodic Hp 1 :=
  ⟨isCylindricalNearEnds_of_contDiff hcyl (hJ.of_le (by simp)) (hKs.of_le (by simp))
      (hKt.of_le (by simp)) u,
    tendstoUniformlyOn_sliceDefect_atBot_of_mem_floerCylinderSet hcyl hKs hKt hJ hKsper hKtper hB
      hJt hu hxm hum,
    tendstoUniformlyOn_sliceDefect_atTop_of_mem_floerCylinderSet hcyl hKs hKt hJ hKsper hKtper hB
      hJt hu hxp hup,
    periodic_of_tendsto_of_mem_floerCylinderSet hu hum.tendsto_at,
    periodic_of_tendsto_of_mem_floerCylinderSet hu hup.tendsto_at,
    hcyl.periodic_hamiltonian_neg hKtper, hcyl.periodic_hamiltonian_pos hKtper⟩

end Defect

/-! ### Square integrable differences -/

section SquareIntegrable

variable {u₀ : ℝ × ℝ → V} (hcyl : IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u₀)
  (hKt : ContDiff ℝ (⊤ : ℕ∞) (uncurry Kt))
  (hJ : ContDiff ℝ (⊤ : ℕ∞)
    fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
  (hJper : ∀ s t, J (s, t + 1) = J (s, t))
  (hB : IsCompact B) (hJt : ∀ z, ∀ x ∈ B, ω.Tames (J z x))
include hcyl hKt hJ hJper hB hJt

/-- A cylinder is square integrably close to its limit orbit on a half-cylinder `s > T`. -/
private theorem exists_integrableOn_norm_sub_sq_pos {L : ℝ≥0}
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension Hp)) {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (Hp t) (x t)) t)
    (hnd : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hp hL 0 1) (x 0))
    (hu : u ∈ ω.floerCylinderSet J Ks Kt B E)
    (hlim : TendstoUniformly (fun s t ↦ u (s, t)) x atTop) :
    ∃ T₀, ∀ T ≥ T₀, IntegrableOn (fun z ↦ ‖u z - x z.2‖ ^ 2) (Ioi T ×ˢ Icc 0 1) := by
  have hH := (hcyl.contDiff_endData_pos hJ hKt).2
  obtain ⟨A, hA, h⟩ := exists_mem_forall_integrableOn_norm_sub_sq (hH.of_le (by simp)) hL
    isOpen_univ univ_mem (contDiff_of_mem_floerCylinderSet hu).contDiffOn
    (fun s _ ↦ periodic_of_mem_floerCylinderSet hu s) hx hnd hlim
  obtain ⟨T₁, hT₁⟩ := mem_atTop_sets.1 hA
  refine ⟨max T₁ R, fun T hT ↦ h _ (fun s hs ↦ hT₁ s ?_) measurableSet_Ioi ?_⟩
  · exact (le_max_left _ _).trans (hT.trans (mem_Ioi.1 hs).le)
  have hR : Ioi T ⊆ Ici R := fun s hs ↦ (le_max_right _ _).trans (hT.trans (mem_Ioi.1 hs).le)
  exact lintegral_norm_sq_sliceDefect_ne_top_pos hcyl hKt hJ hJper hB hJt hu measurableSet_Ioi hR

/-- A cylinder is square integrably close to its limit orbit on a half-cylinder `s < -T`. -/
private theorem exists_integrableOn_norm_sub_sq_neg {L : ℝ≥0}
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension Hm)) {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (Hm t) (x t)) t)
    (hnd : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hm hL 0 1) (x 0))
    (hu : u ∈ ω.floerCylinderSet J Ks Kt B E)
    (hlim : TendstoUniformly (fun s t ↦ u (s, t)) x atBot) :
    ∃ T₀, ∀ T ≥ T₀, IntegrableOn (fun z ↦ ‖u z - x z.2‖ ^ 2) (Iio (-T) ×ˢ Icc 0 1) := by
  have hH := (hcyl.contDiff_endData_neg hJ hKt).2
  obtain ⟨A, hA, h⟩ := exists_mem_forall_integrableOn_norm_sub_sq (hH.of_le (by simp)) hL
    isOpen_univ univ_mem (contDiff_of_mem_floerCylinderSet hu).contDiffOn
    (fun s _ ↦ periodic_of_mem_floerCylinderSet hu s) hx hnd hlim
  obtain ⟨T₁, hT₁⟩ := mem_atBot_sets.1 hA
  refine ⟨max (-T₁) R, fun T hT ↦ h _ (fun s hs ↦ hT₁ s ?_) measurableSet_Iio ?_⟩
  · linarith [mem_Iio.1 hs, (le_max_left (-T₁) R).trans hT]
  have hR : Iio (-T) ⊆ Iic (-R) := fun s hs ↦ by
    simp only [mem_Iic]
    linarith [mem_Iio.1 hs, (le_max_right (-T₁) R).trans hT]
  exact lintegral_norm_sq_sliceDefect_ne_top_neg hcyl hKt hJ hJper hB hJt hu measurableSet_Iio hR

end SquareIntegrable

/-- **Cylinders with the same ends differ by a square integrable section.** Let the Floer data
`(J_i, Ks_i, Kt_i)` be smooth, of period one in `t` and cylindrical near the ends, with end data and
radius independent of `i`, and with `J_i` tamed by `ω` on the compact set `B`, and let the suspended
vector fields of `H₋` and `H₊` be globally Lipschitz. If two Floer cylinders, for the data at `i`
and at `j`, with values in `B` and finite energy converge uniformly to the same nondegenerate
one-periodic orbits `x₋` of `H₋` and `x₊` of `H₊`, then their difference is square integrable on
`ℝ × [0, 1]`. Near a nondegenerate orbit the distance of a loop to the orbit is
controlled by its defect `∂t u - X_H(u)`, which is square integrable since the energy is finite. -/
theorem integrableOn_norm_sub_sq_of_mem_floerCylinderSet {ι : Type*} {u₀ : ℝ × ℝ → V}
    {J : ι → ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ι → ℝ × ℝ → V → ℝ}
    (hcyl : ∀ i, IsCylindricalNearEnds (J i) (Ks i) (Kt i) Jm Jp Hm Hp R u₀)
    (hKt : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (uncurry (Kt i)))
    (hJ : ∀ i, ContDiff ℝ (⊤ : ℕ∞)
      fun p : (ℝ × ℝ) × V ↦ (J i p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJper : ∀ i s t, J i (s, t + 1) = J i (s, t)) (hB : IsCompact B)
    (hJt : ∀ i z, ∀ x ∈ B, ω.Tames (J i z x)) {i j : ι} {Lm Lp : ℝ≥0}
    (hLm : LipschitzWith Lm (ω.timeDependentHamiltonianSuspension Hm))
    (hLp : LipschitzWith Lp (ω.timeDependentHamiltonianSuspension Hp)) {xm xp : ℝ → V}
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hm t) (xm t)) t)
    (hndm : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hm hLm 0 1) (xm 0))
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hp t) (xp t)) t)
    (hndp : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hp hLp 0 1) (xp 0))
    (hu : u ∈ ω.floerCylinderSet (J i) (Ks i) (Kt i) B E)
    (hv : v ∈ ω.floerCylinderSet (J j) (Ks j) (Kt j) B E)
    (hum : TendstoUniformly (fun s t ↦ u (s, t)) xm atBot)
    (hup : TendstoUniformly (fun s t ↦ u (s, t)) xp atTop)
    (hvm : TendstoUniformly (fun s t ↦ v (s, t)) xm atBot)
    (hvp : TendstoUniformly (fun s t ↦ v (s, t)) xp atTop) :
    IntegrableOn (fun z ↦ ‖u z - v z‖ ^ 2) (univ ×ˢ Icc 0 1) := by
  have hc : Continuous fun z ↦ ‖u z - v z‖ ^ 2 :=
    (((contDiff_of_mem_floerCylinderSet (n := 0) hu).continuous.sub
      (contDiff_of_mem_floerCylinderSet (n := 0) hv).continuous).norm).pow 2
  -- Both maps are square integrably close to a common loop on each end, so their difference is
  -- square integrable there since `L²` is closed under subtraction.
  have hend {S : Set ℝ} {x : ℝ → V} (hx : Continuous x)
      (h₁ : IntegrableOn (fun z ↦ ‖u z - x z.2‖ ^ 2) (S ×ˢ Icc 0 1))
      (h₂ : IntegrableOn (fun z ↦ ‖v z - x z.2‖ ^ 2) (S ×ˢ Icc 0 1)) :
      IntegrableOn (fun z ↦ ‖u z - v z‖ ^ 2) (S ×ˢ Icc 0 1) := by
    have hL {i : ι} {w : ℝ × ℝ → V} (hw : w ∈ ω.floerCylinderSet (J i) (Ks i) (Kt i) B E)
        (h : IntegrableOn (fun z ↦ ‖w z - x z.2‖ ^ 2) (S ×ˢ Icc 0 1) volume) :
        MemLp (fun z ↦ w z - x z.2) 2 (volume.restrict (S ×ˢ Icc 0 1)) :=
      (memLp_two_iff_integrable_sq_norm (f := fun z ↦ w z - x z.2)
        ((contDiff_of_mem_floerCylinderSet (n := 0) hw).continuous.sub
          (hx.comp continuous_snd)).aestronglyMeasurable).2 h
    simpa only [IntegrableOn, Pi.sub_apply, sub_sub_sub_cancel_right] using
      ((hL hu h₁).sub (hL hv h₂)).integrable_norm_pow two_ne_zero
  obtain ⟨T₁, h₁⟩ := exists_integrableOn_norm_sub_sq_pos (hcyl _) (hKt _) (hJ _) (hJper _) hB
    (hJt _) hLp hxp hndp hu hup
  obtain ⟨T₂, h₂⟩ := exists_integrableOn_norm_sub_sq_pos (hcyl _) (hKt _) (hJ _) (hJper _) hB
    (hJt _) hLp hxp hndp hv hvp
  obtain ⟨T₃, h₃⟩ := exists_integrableOn_norm_sub_sq_neg (hcyl _) (hKt _) (hJ _) (hJper _) hB
    (hJt _) hLm hxm hndm hu hum
  obtain ⟨T₄, h₄⟩ := exists_integrableOn_norm_sub_sq_neg (hcyl _) (hKt _) (hJ _) (hJper _) hB
    (hJt _) hLm hxm hndm hv hvm
  set T := max (max T₁ T₂) (max T₃ T₄)
  have hcover : (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 ⊆
      Iio (-T) ×ˢ Icc 0 1 ∪ Icc (-T) T ×ˢ Icc 0 1 ∪ Ioi T ×ˢ Icc 0 1 := fun z hz ↦ by
    rcases lt_or_ge z.1 (-T) with h | h
    · exact .inl (.inl ⟨h, hz.2⟩)
    · rcases le_or_gt z.1 T with h' | h'
      exacts [.inl (.inr ⟨⟨h, h'⟩, hz.2⟩), .inr ⟨h', hz.2⟩]
  have hxmc : Continuous xm := continuous_iff_continuousAt.2 fun t ↦ (hxm t).continuousAt
  have hxpc : Continuous xp := continuous_iff_continuousAt.2 fun t ↦ (hxp t).continuousAt
  exact (((hend hxmc (h₃ T (by simp [T])) (h₄ T (by simp [T]))).union
    (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))).union
      (hend hxpc (h₁ T (by simp [T])) (h₂ T (by simp [T])))).mono_set hcover

end TauCeti.SymplecticForm
