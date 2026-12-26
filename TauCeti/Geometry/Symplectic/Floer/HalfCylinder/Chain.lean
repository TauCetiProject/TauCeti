/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Relation
public import TauCeti.Geometry.Manifold.MFDeriv.FixedPoint
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.TimeDependent
import TauCeti.Geometry.Symplectic.Floer.Compactness.NoBubbling
import TauCeti.Geometry.Symplectic.Floer.Compactness.NoBubbling.Subsequence
import TauCeti.Geometry.Symplectic.Floer.CylindricalEnd
import TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Basic
import TauCeti.Geometry.Symplectic.Floer.Manifold.Translation
import TauCeti.Geometry.Symplectic.Floer.Pregluing.ThinNeck
import TauCeti.MeasureTheory.Integral.Lebesgue.ReProdIm
import TauCeti.MeasureTheory.Integral.Lebesgue.Strip
import TauCeti.Order.Filter.AtTopBot
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence
import TauCeti.Topology.UniformSpace.UniformConvergence.Shift

/-!
# Chains of Floer trajectories broken off half-cylinders

Let `H` be a smooth one-periodic Hamiltonian on a symplectic vector space `(V, ω)` and `J` a smooth
one-periodic family of almost complex structures, tamed by `ω` on a compact set `K` in which all
one-periodic orbits of `H` are nondegenerate. Let `u_n` be solutions of the Floer equation on the
half-cylinder `(a, ∞) × ℝ`, with values in `K`, of energy at most `E`, all converging to the same
orbit `x` at `s → ∞` (`TauCeti.SymplecticForm.IsFloerHalfCylinder`). These are the ends of a
sequence of solutions on a punctured surface, such as a pair of pants, read in a cylindrical chart.

If the `u_n` converge on the half-cylinder to a solution `v`, the end `y` of `v` need not be `x`.
This file proves that the difference is made up of Floer trajectories: `y` and `x` are joined by a
finite chain of connecting trajectories in `K`, along each of which the action increases strictly
(`TauCeti.SymplecticForm.reflTransGen_isConnectingTrajectory_of_tendsto`). In particular `y = x` if
no trajectory can break off, for instance for reasons of index.

The chain is found one link at a time. The `u_n` pass near `y` at heights `τ_n → ∞`.

* **A link.** If `A_H(y) < A_H(x)`, take a value `c > A_H(y)` below the action of every orbit of
  larger action, and the heights `σ_n` at which the action of `u_n` is `c`. The translates of `u_n`
  by `σ_n` converge along a subsequence to a solution on the whole cylinder with finite energy, that
  is, to a connecting trajectory from an orbit `y₀` to an orbit `y₁`. By the choice of `c`, the
  action of `y₀` is that of `y`, and the action of `y₁` is larger.
* **No neck.** Between the heights `τ_n` and `σ_n` the action hardly changes, so `u_n` stays near a
  single orbit there and `y₀ = y`.
* **Induction.** The `u_n` pass near `y₁` at heights tending to infinity, and fewer orbit actions
  are left in `(A_H(y₁), A_H(x)]`. The orbits in `K` are finite in number, so this ends, with
  `A_H(y) = A_H(x)`, and then `y = x` for the same reason as in the previous step.

## Main definitions

* `TauCeti.SymplecticForm.IsFloerHalfCylinder`: Floer half-cylinders in `K` of bounded energy that
  converge uniformly to a given loop.

## Main results

* `TauCeti.SymplecticForm.IsFloerHalfCylinder.tendsto_hamiltonianAction` and
  `TauCeti.SymplecticForm.IsFloerHalfCylinder.hamiltonianAction_le`: the actions of the loops of a
  half-cylinder increase to the action of its end.
* `TauCeti.SymplecticForm.exists_isConnectingTrajectory_of_lintegral_ne_top`: Floer cylinders of
  finite energy are connecting trajectories.
* `TauCeti.SymplecticForm.reflTransGen_isConnectingTrajectory_of_tendsto`: the chain of connecting
  trajectories from the end of the limit to the common end of the sequence.

## References

* A. Floer, *Morse theory for Lagrangian intersections*, J. Differential Geom. **28** (1988),
  513–547, on the convergence of sequences of trajectories to broken trajectories.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on compactness up to breaking and the behaviour of necks.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the breaking of trajectories at the ends of a punctured surface.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal Manifold

namespace TauCeti.SymplecticForm

/-- `ω.IsFloerHalfCylinder H J K E a x u` says that on the half-cylinder `(a, ∞) × ℝ` the map `u` is
a smooth solution of the Floer equation `∂_s u + J_t(u) (∂_t u - X_{H_t}(u)) = 0`, of period one in
`t`, with values in `K` and with energy at most `E`, whose loops `u(s, ·)` converge uniformly to `x`
as `s → ∞`. Nothing is asked of the values of `u` off the half-cylinder. -/
structure IsFloerHalfCylinder {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (ω : SymplecticForm V) (H : ℝ → V → ℝ)
    (J : ℝ → V → AlmostComplexStructure V) (K : Set V) (E a : ℝ) (x : ℝ → V) (u : ℝ × ℝ → V) :
    Prop where
  /-- The half-cylinder is smooth. -/
  contDiffOn : ContDiffOn ℝ (⊤ : ℕ∞) u (Ioi a ×ˢ univ)
  /-- The loops of the half-cylinder have period one. -/
  periodic : ∀ s, a < s → Periodic (fun t ↦ u (s, t)) 1
  /-- The half-cylinder takes values in `K`. -/
  mem : ∀ s, a < s → ∀ t, u (s, t) ∈ K
  /-- The half-cylinder solves the Floer equation, in the form `(du - X_H ⊗ dt)^{0,1} = 0`. -/
  isComplexLinearMap : ∀ z ∈ Ioi a ×ˢ (univ : Set ℝ),
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u z))
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z : ℝ × ℝ →ₗ[ℝ] V)
  /-- The half-cylinder has energy at most `E`. -/
  setLIntegral_floerEnergyDensity_le : ∫⁻ z in Ioi a ×ˢ Icc 0 1,
    ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) ≤ ENNReal.ofReal E
  /-- The loops converge uniformly to `x` at the end. -/
  tendstoUniformly : TendstoUniformly (fun s t ↦ u (s, t)) x atTop

namespace IsFloerHalfCylinder

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {H : ℝ → V → ℝ} {J : ℝ → V → AlmostComplexStructure V} {K : Set V}
  {E a c : ℝ} {x y : ℝ → V} {u : ℝ × ℝ → V}

/-- A half-cylinder is of class `C^n` for every natural number `n`. -/
theorem contDiffOn_nat (h : ω.IsFloerHalfCylinder H J K E a x u) (n : ℕ) :
    ContDiffOn ℝ n u (Ioi a ×ˢ univ) :=
  h.contDiffOn.of_le (mod_cast le_top)

/-- The end of a half-cylinder in a closed set `K` lies in `K`. -/
theorem end_mem (h : ω.IsFloerHalfCylinder H J K E a x u) (hK : IsClosed K) (t : ℝ) : x t ∈ K :=
  hK.mem_of_tendsto (h.tendstoUniformly.tendsto_at t)
    ((eventually_gt_atTop a).mono fun s hs ↦ h.mem s hs t)

/-- **Translates of half-cylinders are half-cylinders**, with the same end. -/
theorem comp_add_right (h : ω.IsFloerHalfCylinder H J K E a x u) (c : ℝ) :
    ω.IsFloerHalfCylinder H J K E (a - c) x fun z ↦ u (z + (c, 0)) where
  contDiffOn := h.contDiffOn.comp (contDiff_id.add contDiff_const).contDiffOn
    fun z hz ↦ ⟨by simpa [sub_lt_iff_lt_add] using hz.1, mem_univ _⟩
  periodic s hs t := by simpa using h.periodic (s + c) (sub_lt_iff_lt_add.1 hs) t
  mem s hs t := by simpa using h.mem (s + c) (sub_lt_iff_lt_add.1 hs) t
  isComplexLinearMap z hz := isComplexLinearMap_perturbedFDeriv_comp_add_right c z
    (h.isComplexLinearMap _ ⟨by simpa [sub_lt_iff_lt_add] using hz.1, mem_univ _⟩)
  setLIntegral_floerEnergyDensity_le := by
    have hpre : (· + ((c, 0) : ℝ × ℝ)) ⁻¹' (Ioi a ×ˢ Icc (0 : ℝ) 1) =
        Ioi (a - c) ×ˢ Icc 0 1 := by ext; simp [sub_lt_iff_lt_add]
    have hE := ω.constSmooth.lintegral_floerEnergyDensity_comp_add_right (fun _ _ ↦ 0)
      (fun w ↦ H w.2) u (c, 0) (Ioi a ×ˢ Icc 0 1)
    simp only [floerEnergyDensity_constSmooth, hpre, Prod.snd_add, add_zero] at hE
    exact hE.trans_le h.setLIntegral_floerEnergyDensity_le
  tendstoUniformly := by
    simpa [tendstoUniformlyOn_univ] using (tendstoUniformlyOn_atTop_comp_add_const_iff c).2
      (tendstoUniformlyOn_univ.2 h.tendstoUniformly)

/-- The energy of a half-cylinder over a bounded number of periods is bounded: over
`(a, ∞) × [-k, k)` it is at most `2 k E`. -/
private theorem setLIntegral_le_mul (h : ω.IsFloerHalfCylinder H J K E a x u)
    (hHper : Periodic H 1) (k : ℕ) :
    ∫⁻ z in Ioi a ×ˢ Ico (-(k : ℝ)) k,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) ≤
      ENNReal.ofReal ((2 * k : ℕ) * E) := by
  classical
  have ho : IsOpen (Ioi a ×ˢ (univ : Set ℝ)) := isOpen_Ioi.prod isOpen_univ
  -- Extended by a constant, the half-cylinder is periodic on the plane.
  set v : ℝ × ℝ → V := (Ioi a ×ˢ (univ : Set ℝ)).piecewise u 0
  have hv (z : ℝ × ℝ) (hz : z ∈ Ioi a ×ˢ (univ : Set ℝ)) : v =ᶠ[𝓝 z] u :=
    eventuallyEq_of_mem (ho.mem_nhds hz) fun w hw ↦ piecewise_eq_of_mem _ _ _ hw
  have hvper : Periodic v ((0 : ℝ), (1 : ℝ)) := by
    rintro ⟨s, t⟩
    by_cases hs : a < s
    · simpa [v, piecewise, hs] using h.periodic s hs t
    · simp [v, hs]
  have hg : Periodic (fun z ↦ ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
      (fun w ↦ H w.2) v z)) ((0 : ℝ), (1 : ℝ)) := fun z ↦ congrArg ENNReal.ofReal
    (ω.periodic_floerEnergyDensity (fun _ ↦ rfl) (fun ⟨s, t⟩ ↦ by simpa using hHper t) hvper z)
  have heq (S : Set ℝ) (hS : MeasurableSet S) : ∫⁻ z in Ioi a ×ˢ S,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) =
        ∫⁻ z in Ioi a ×ˢ S,
          ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) v z) :=
    setLIntegral_congr_fun (measurableSet_Ioi.prod hS) fun z hz ↦ by
      rw [ω.floerEnergyDensity_congr_of_eventuallyEq _ _ (hv z ⟨hz.1, mem_univ _⟩)]
  rw [heq _ measurableSet_Ico, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  refine (hg.setLIntegral_prod_le_natCast_mul_of_subset_Ico measurableSet_Ioi (n := -k)
    (k := 2 * k) fun t ht ↦ ⟨by simpa using ht.1, ?_⟩).trans ?_
  · push_cast
    linarith [ht.2]
  · rw [← heq _ measurableSet_Icc]
    gcongr
    exact h.setLIntegral_floerEnergyDensity_le

section Data

variable {L : ℝ≥0} (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H)) (hHper : Periodic H 1)
  (hJ : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
  (hJper : Periodic J 1) (hK : IsCompact K) (hJt : ∀ t, ∀ x ∈ K, ω.Tames (J t x))
include hH hHper hJ hK hJt

/-- **Convergence on a fixed half-cylinder.** Half-cylinders with energy at most `E` in a compact
set, all defined on `(b, ∞) × ℝ`, have a subsequence converging in `C¹`, locally uniformly there, to
a smooth solution of the Floer equation with energy at most `E`. -/
private theorem exists_subseq_tendstoLocallyUniformlyOn_fderiv {w : ℕ → ℝ × ℝ → V} {α : ℕ → ℝ}
    {b : ℝ} (hw : ∀ n, ω.IsFloerHalfCylinder H J K E (α n) x (w n)) (hα : ∀ n, α n ≤ b) :
    ∃ θ : ℕ → ℕ, StrictMono θ ∧ ∃ v : ℝ × ℝ → V, ContDiffOn ℝ (⊤ : ℕ∞) v (Ioi b ×ˢ univ) ∧
      (∀ z ∈ Ioi b ×ˢ (univ : Set ℝ),
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (v z))
          (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) v z : ℝ × ℝ →ₗ[ℝ] V)) ∧
      ∫⁻ z in Ioi b ×ˢ Icc 0 1, ENNReal.ofReal
        (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) v z) ≤ ENNReal.ofReal E ∧
      TendstoLocallyUniformlyOn (fun n ↦ w (θ n)) v atTop (Ioi b ×ˢ univ) ∧
      TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (w (θ n))) (fderiv ℝ v) atTop
        (Ioi b ×ˢ univ) := by
  have hHz : ContDiff ℝ (⊤ : ℕ∞) (uncurry fun z : ℝ × ℝ ↦ H z.2) := contDiff_uncurry_cylindrical hH
  have hJz : ContDiff ℝ (⊤ : ℕ∞) fun p : (ℝ × ℝ) × V ↦
      (J p.1.2 p.2).toLinearMap.toContinuousLinearMap :=
    hJ.comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)
  have hsub (n : ℕ) : Ioi b ×ˢ (univ : Set ℝ) ⊆ Ioi (α n) ×ˢ univ :=
    prod_mono (Ioi_subset_Ioi (hα n)) subset_rfl
  obtain ⟨θ, v, hθ, hv, -, hvfl, hvE, hconv, hdconv⟩ :=
    ω.exists_subseq_tendstoLocallyUniformlyOn_fderiv_of_setLIntegral_floerEnergyDensity_le
      (Ks := fun _ _ ↦ 0) (Kt := fun z ↦ H z.2) (J := fun z ↦ J z.2)
      (isOpen_Ioi.prod isOpen_univ) hK contDiffOn_const hHz.contDiffOn hJz.contDiffOn
      (fun z _ x hx ↦ hJt z.2 x hx) (u := w) (fun n ↦ ((hw n).contDiffOn_nat 1).mono (hsub n))
      (fun n z hz ↦ (hw n).mem z.1 (hsub n hz).1 z.2)
      (fun n z hz ↦ (hw n).isComplexLinearMap z (hsub n hz)) fun C hCU hC ↦ by
        obtain ⟨r, hr⟩ := hC.isBounded.subset_closedBall (0 : ℝ × ℝ)
        obtain ⟨k, hk⟩ := exists_nat_gt r
        refine ⟨(2 * k : ℕ) * E, fun n ↦ (lintegral_mono_set fun z hz ↦ ?_).trans
          ((hw n).setLIntegral_le_mul hHper k)⟩
        have hz2 := abs_le.1 ((norm_snd_le z).trans (mem_closedBall_zero_iff.1 (hr hz)))
        exact ⟨(hsub n (hCU hz)).1, by linarith [hz2.1], by linarith [hz2.2]⟩
  refine ⟨θ, hθ, v, hv, hvfl, (hvE _ (prod_mono subset_rfl (subset_univ _))
    (measurableSet_Ioi.prod measurableSet_Icc)).trans
    (liminf_le_of_frequently_le' (.of_forall fun n ↦ ?_)), hconv, hdconv⟩
  exact (lintegral_mono_set (prod_mono (Ioi_subset_Ioi (hα _)) subset_rfl)).trans
    (hw _).setLIntegral_floerEnergyDensity_le

/-- **Convergence on all half-cylinders at once.** If half-cylinders with energy at most `E` in a
compact set are eventually defined on `(-j, ∞) × ℝ` for every `j`, one subsequence converges in
`C¹`, locally uniformly on each `(-j, ∞) × ℝ`, to a smooth solution of the Floer equation there with
energy at most `E`. -/
private theorem exists_subseq_forall_tendstoLocallyUniformlyOn_fderiv {w : ℕ → ℝ × ℝ → V}
    {α : ℕ → ℝ} (hw : ∀ n, ω.IsFloerHalfCylinder H J K E (α n) x (w n))
    (hα : ∀ j : ℕ, ∀ᶠ n in atTop, α n ≤ -j) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ j : ℕ, ∃ v : ℝ × ℝ → V,
      ContDiffOn ℝ (⊤ : ℕ∞) v (Ioi (-(j : ℝ)) ×ˢ univ) ∧
      (∀ z ∈ Ioi (-(j : ℝ)) ×ˢ (univ : Set ℝ),
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (v z))
          (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) v z : ℝ × ℝ →ₗ[ℝ] V)) ∧
      ∫⁻ z in Ioi (-(j : ℝ)) ×ˢ Icc 0 1, ENNReal.ofReal
        (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) v z) ≤ ENNReal.ofReal E ∧
      TendstoLocallyUniformlyOn (fun n ↦ w (φ n)) v atTop (Ioi (-(j : ℝ)) ×ˢ univ) ∧
      TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (w (φ n))) (fderiv ℝ v) atTop
        (Ioi (-(j : ℝ)) ×ˢ univ) := by
  obtain ⟨φ, hφ, hP⟩ := extraction_forall_of_antitone
    (P := fun (j : ℕ) l ↦ ∃ v : ℝ × ℝ → V, ContDiffOn ℝ (⊤ : ℕ∞) v (Ioi (-(j : ℝ)) ×ˢ univ) ∧
      (∀ z ∈ Ioi (-(j : ℝ)) ×ˢ (univ : Set ℝ),
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (v z))
          (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) v z : ℝ × ℝ →ₗ[ℝ] V)) ∧
      ∫⁻ z in Ioi (-(j : ℝ)) ×ˢ Icc 0 1, ENNReal.ofReal
        (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) v z) ≤ ENNReal.ofReal E ∧
      TendstoLocallyUniformlyOn w v l (Ioi (-(j : ℝ)) ×ˢ univ) ∧
      TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (w n)) (fderiv ℝ v) l (Ioi (-(j : ℝ)) ×ˢ univ))
    (fun j l l' hl ⟨v, h₁, h₂, h₃, h₄, h₅⟩ ↦ ⟨v, h₁, h₂, h₃,
      h₄.comp_tendsto (tendsto_id'.2 hl), h₅.comp_tendsto (tendsto_id'.2 hl)⟩)
    fun j ψ hψ ↦ by
      obtain ⟨N, hN⟩ := eventually_atTop.1 (hψ.tendsto_atTop.eventually (hα j))
      obtain ⟨θ, hθ, v, hv, hvfl, hvE, hconv, hdconv⟩ :=
        exists_subseq_tendstoLocallyUniformlyOn_fderiv hH hHper hJ hK hJt
          (fun n ↦ hw (ψ (n + N))) fun n ↦ hN (n + N) (Nat.le_add_left N n)
      exact ⟨(· + N) ∘ θ, fun _ _ h ↦ Nat.add_lt_add_right (hθ h) N, v, hv, hvfl, hvE,
        tendstoLocallyUniformlyOn_map_iff.2 hconv, tendstoLocallyUniformlyOn_map_iff.2 hdconv⟩
  exact ⟨φ, hφ, fun j ↦ (hP j).imp fun v ⟨h₁, h₂, h₃, h₄, h₅⟩ ↦ ⟨h₁, h₂, h₃,
    tendstoLocallyUniformlyOn_map_iff.1 h₄, tendstoLocallyUniformlyOn_map_iff.1 h₅⟩⟩

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] hH hHper hJ hK hJt in
/-- An integral over the strip `ℝ × [0, 1]` is bounded by a common bound of the integrals over the
half-strips `(-j, ∞) × [0, 1]`. -/
private theorem setLIntegral_univ_prod_Icc_le {f : ℝ × ℝ → ℝ≥0∞} {C : ℝ≥0∞}
    (h : ∀ j : ℕ, ∫⁻ z in Ioi (-(j : ℝ)) ×ˢ Icc 0 1, f z ≤ C) :
    ∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1, f z ≤ C := by
  refine le_of_tendsto' (tendsto_setLIntegral_Icc_neg_prod _ _ f) fun j ↦
    (lintegral_mono_set (prod_mono (fun s hs ↦ ?_) subset_rfl)).trans (h (j + 1))
  rw [mem_Ioi, Nat.cast_succ]
  linarith [hs.1]

/-- **Translates of half-cylinders converge to a cylinder.** Half-cylinders with energy at most `E`
in a compact set, read at heights `σ_n → ∞`, have a subsequence converging in `C¹`, locally
uniformly on the plane, to a smooth Floer cylinder with energy at most `E`. -/
private theorem exists_subseq_tendstoLocallyUniformly_comp_add {u : ℕ → ℝ × ℝ → V}
    (hu : ∀ n, ω.IsFloerHalfCylinder H J K E a x (u n)) {σ : ℕ → ℝ} (hσ : Tendsto σ atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : ℝ × ℝ → V, ContDiff ℝ (⊤ : ℕ∞) g ∧
      (∀ s, Periodic (fun t ↦ g (s, t)) 1) ∧ (∀ z, g z ∈ K) ∧
      (∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (g z))
        (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) g z : ℝ × ℝ →ₗ[ℝ] V)) ∧
      ∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1, ENNReal.ofReal
        (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) g z) ≤ ENNReal.ofReal E ∧
      TendstoLocallyUniformly (fun n z ↦ u (φ n) (z + (σ (φ n), 0))) g atTop ∧
      TendstoLocallyUniformly (fun n z ↦ fderiv ℝ (u (φ n)) (z + (σ (φ n), 0))) (fderiv ℝ g)
        atTop := by
  set U : ℕ → Set (ℝ × ℝ) := fun j ↦ Ioi (-(j : ℝ)) ×ˢ univ
  set w : ℕ → ℝ × ℝ → V := fun n z ↦ u n (z + (σ n, 0))
  have hUo (j : ℕ) : IsOpen (U j) := isOpen_Ioi.prod isOpen_univ
  have hU : ⋃ j, U j = univ := iUnion_eq_univ_iff.2 fun z ↦ by
    obtain ⟨j, hj⟩ := exists_nat_gt (-z.1)
    exact ⟨j, by simp only [U, mem_prod, mem_Ioi, mem_univ, and_true]; linarith⟩
  have hw (j : ℕ) : ∀ᶠ n in atTop, a - σ n ≤ -j :=
    (hσ.eventually_ge_atTop (a + j)).mono fun n hn ↦ by linarith
  obtain ⟨φ, hφ, hP⟩ := exists_subseq_forall_tendstoLocallyUniformlyOn_fderiv hH hHper hJ hK hJt
    (fun n ↦ (hu n).comp_add_right (σ n)) hw
  choose v hv hvfl hvE hconv hdconv using hP
  obtain ⟨g, hg, hgconv⟩ := exists_tendstoLocallyUniformlyOn_iUnion hUo hconv
  have hgv (j : ℕ) (z) (hz : z ∈ U j) : g =ᶠ[𝓝 z] v j :=
    eventuallyEq_of_mem ((hUo j).mem_nhds hz) (hg j)
  have hcov (z : ℝ × ℝ) : ∃ j, z ∈ U j := mem_iUnion.1 (hU ▸ mem_univ z)
  have hgconv' : TendstoLocallyUniformly (fun n ↦ w (φ n)) g atTop := by
    rw [← tendstoLocallyUniformlyOn_univ, ← hU]
    exact hgconv
  have hdg : TendstoLocallyUniformly (fun n ↦ fderiv ℝ (w (φ n))) (fderiv ℝ g) atTop := by
    rw [← tendstoLocallyUniformlyOn_univ, ← hU]
    exact tendstoLocallyUniformlyOn_iUnion hUo fun j ↦
      (hdconv j).congr_right fun z hz ↦ (hgv j z hz).fderiv_eq.symm
  have hlim (z : ℝ × ℝ) : Tendsto (fun n ↦ w (φ n) z) atTop (𝓝 (g z)) := hgconv'.tendsto_at z
  have hev (z : ℝ × ℝ) : ∀ᶠ n in atTop, a - σ (φ n) < z.1 := by
    obtain ⟨j, hj⟩ := hcov z
    exact (hφ.tendsto_atTop.eventually (hw j)).mono fun n hn ↦ hn.trans_lt hj.1
  refine ⟨φ, hφ, g, contDiff_iff_contDiffAt.2 fun z ↦ ?_, fun s t ↦ ?_, fun z ↦ ?_, fun z ↦ ?_, ?_,
    hgconv', hdg.congr fun n z ↦ fderiv_comp_add_right _⟩
  · obtain ⟨j, hj⟩ := hcov z
    exact ((hv j).contDiffAt ((hUo j).mem_nhds hj)).congr_of_eventuallyEq (hgv j z hj)
  · refine tendsto_nhds_unique (hlim (s, t + 1)) ((hlim (s, t)).congr' ?_)
    exact (hev (s, t)).mono fun n hn ↦ (((hu (φ n)).comp_add_right _).periodic s hn t).symm
  · exact hK.isClosed.mem_of_tendsto (hlim z)
      ((hev z).mono fun n hn ↦ ((hu (φ n)).comp_add_right _).mem z.1 hn z.2)
  · obtain ⟨j, hj⟩ := hcov z
    rw [ω.perturbedFDeriv_congr_of_eventuallyEq _ _ (hgv j z hj), hg j hj]
    exact hvfl j z hj
  · refine setLIntegral_univ_prod_Icc_le fun j ↦ (lintegral_congr_ae ?_).trans_le (hvE j)
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Icc)] with z hz
    rw [ω.floerEnergyDensity_congr_of_eventuallyEq _ _ (hgv j z ⟨hz.1, mem_univ _⟩)]

/-- The actions of the loops of a half-cylinder tend to the action of its end. -/
theorem tendsto_hamiltonianAction (hJper : Periodic J 1)
    (h : ω.IsFloerHalfCylinder H J K E a x u) :
    Tendsto (fun s ↦ ω.hamiltonianAction H (fun t ↦ u (s, t))) atTop
      (𝓝 (ω.hamiltonianAction H x)) := by
  obtain ⟨c, hc, M, hcM⟩ :=
    exists_pos_forall_mul_norm_sq_le_and_norm_le hK hJ.continuous.continuousOn hJper hJt
  obtain ⟨x', -, -, ⟨σ, -, hσ, hσx⟩, hA⟩ :=
    exists_periodic_hasDerivAt_tendsto_hamiltonianAction_of_floer (J := fun z ↦ J z.2 (u z))
      (hH.of_le (by simp)) hHper (h.contDiffOn_nat 2) h.periodic hK h.mem hc
      (fun z hz v ↦ (hcM z.2 _ (h.mem z.1 hz.1 z.2) v).1)
      (fun z hz v ↦ (hcM z.2 _ (h.mem z.1 hz.1 z.2) v).2)
      (fun z hz ↦ h.isComplexLinearMap z ⟨hz.1, mem_univ _⟩)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h.setLIntegral_floerEnergyDensity_le)
  obtain rfl : x = x' := funext fun t ↦
    tendsto_nhds_unique ((h.tendstoUniformly.tendsto_at t).comp hσ) (hσx.tendsto_at t)
  exact hA

omit [FiniteDimensional ℝ V] hHper hJ hK in
/-- The action increases along a half-cylinder. -/
theorem monotoneOn_hamiltonianAction [FiniteDimensional ℝ V]
    (h : ω.IsFloerHalfCylinder H J K E a x u) :
    MonotoneOn (fun s ↦ ω.hamiltonianAction H (fun t ↦ u (s, t))) (Ioi a) :=
  ω.monotoneOn_hamiltonianAction_of_floer (J := fun z ↦ J z.2 (u z)) isOpen_Ioi
    (hH.of_le (by simp)) (h.contDiffOn_nat 2) h.periodic
    (fun z hz ↦ hJt _ _ (h.mem z.1 hz.1 z.2)) fun z hz ↦ h.isComplexLinearMap z ⟨hz.1, mem_univ _⟩

/-- The actions of the loops of a half-cylinder are at most the action of its end. -/
theorem hamiltonianAction_le (hJper : Periodic J 1) (h : ω.IsFloerHalfCylinder H J K E a x u)
    {s : ℝ} (hs : a < s) :
    ω.hamiltonianAction H (fun t ↦ u (s, t)) ≤ ω.hamiltonianAction H x :=
  ge_of_tendsto (h.tendsto_hamiltonianAction hH hHper hJ hK hJt hJper)
    ((eventually_ge_atTop s).mono fun _ hs' ↦
      h.monotoneOn_hamiltonianAction hH hJt hs (hs.trans_le hs') hs')

/-- A half-cylinder takes every action between that of one of its loops and that of its end. -/
private theorem exists_hamiltonianAction_eq (hJper : Periodic J 1)
    (h : ω.IsFloerHalfCylinder H J K E a x u) {s c : ℝ} (hs : a < s)
    (hsc : ω.hamiltonianAction H (fun t ↦ u (s, t)) ≤ c) (hcx : c < ω.hamiltonianAction H x) :
    ∃ σ, a < σ ∧ ω.hamiltonianAction H (fun t ↦ u (σ, t)) = c := by
  -- The parametrization `r ↦ a + exp r` of `(a, ∞)` makes the half-cylinder a map on the plane.
  have hexp : ContDiff ℝ 1 fun z : ℝ × ℝ ↦ (a + Real.exp z.1, z.2) :=
    (contDiff_const.add (Real.contDiff_exp.comp contDiff_fst)).prodMk contDiff_snd
  have hcont : Continuous fun r ↦ ω.hamiltonianAction H (fun t ↦ u (a + Real.exp r, t)) :=
    ω.continuous_hamiltonianAction_slice hH.continuous
      (u := fun z ↦ u (a + Real.exp z.1, z.2)) (contDiffOn_univ.1
        ((h.contDiffOn_nat 1).comp hexp.contDiffOn fun z _ ↦
          ⟨by simpa using Real.exp_pos z.1, mem_univ _⟩))
  have htop : Tendsto (fun r ↦ ω.hamiltonianAction H (fun t ↦ u (a + Real.exp r, t))) atTop
      (𝓝 (ω.hamiltonianAction H x)) :=
    (h.tendsto_hamiltonianAction hH hHper hJ hK hJt hJper).comp
      (tendsto_atTop_add_const_left _ a Real.tendsto_exp_atTop)
  obtain ⟨r, hr⟩ := mem_range_of_exists_le_of_exists_ge hcont
    ⟨Real.log (s - a), by simpa [Real.exp_log (sub_pos.2 hs)] using hsc⟩
    ((htop.eventually (lt_mem_nhds hcx)).exists.imp fun _ h ↦ h.le)
  exact ⟨_, by simpa using Real.exp_pos r, hr⟩

end Data

/-- **Heights escaping along a limit.** If monotone functions `α_n` converge pointwise to `β` and
maps `p_n` to `q`, at all large heights, and `β` tends to `A` and `q` to `x₀` at infinity, then
along suitable heights `ρ_n → ∞` the points `p_n(ρ_n)` tend to `x₀` and `α_n(ρ_n + r)` to `A` for
every `r`. -/
private theorem exists_tendsto_atTop_of_tendsto {X : Type*} [PseudoMetricSpace X]
    {p : ℕ → ℝ → X} {q : ℝ → X} {α : ℕ → ℝ → ℝ} {β : ℝ → ℝ} {x₀ : X} {A b : ℝ}
    (hp : ∀ s, b < s → Tendsto (fun n ↦ p n s) atTop (𝓝 (q s)))
    (hα : ∀ s, b < s → Tendsto (fun n ↦ α n s) atTop (𝓝 (β s)))
    (hmono : ∀ᶠ n in atTop, MonotoneOn (α n) (Ioi b)) (hq : Tendsto q atTop (𝓝 x₀))
    (hβ : Tendsto β atTop (𝓝 A)) :
    ∃ ρ : ℕ → ℝ, Tendsto ρ atTop atTop ∧ Tendsto (fun n ↦ p n (ρ n)) atTop (𝓝 x₀) ∧
      ∀ r, Tendsto (fun n ↦ α n (ρ n + r)) atTop (𝓝 A) := by
  -- Compare with the limits at the heights `|b| + 1 + m`, `+ 2 m` and `+ 3 m`.
  set h : ℕ → ℕ → ℝ := fun i m ↦ |b| + 1 + i * m
  have hh (i m : ℕ) : b < h i m := by
    have : (0 : ℝ) ≤ i * m := by positivity
    linarith [le_abs_self b]
  have hht (i : ℕ) (hi : 0 < i) : Tendsto (h i) atTop atTop :=
    tendsto_atTop_add_const_left _ _
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity : (0 : ℝ) < i))
  have hε : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hpos (m : ℕ) : 0 < 1 / ((m : ℝ) + 1) := Nat.one_div_pos_of_nat
  obtain ⟨κ, hκ, hκP⟩ := exists_tendsto_atTop_of_forall_eventually
    (P := fun m n ↦ dist (p n (h 2 m)) (q (h 2 m)) < 1 / ((m : ℝ) + 1) ∧
      dist (α n (h 1 m)) (β (h 1 m)) < 1 / ((m : ℝ) + 1) ∧
      dist (α n (h 3 m)) (β (h 3 m)) < 1 / ((m : ℝ) + 1)) fun m ↦
    ((hp _ (hh 2 m)).eventually (Metric.ball_mem_nhds _ (hpos m))).and
      (((hα _ (hh 1 m)).eventually (Metric.ball_mem_nhds _ (hpos m))).and
        ((hα _ (hh 3 m)).eventually (Metric.ball_mem_nhds _ (hpos m))))
  have hεκ := hε.comp hκ
  have hlim (i : ℕ) (hi : 0 < i)
      (hd : ∀ᶠ n in atTop, dist (α n (h i (κ n))) (β (h i (κ n))) < 1 / ((κ n : ℝ) + 1)) :
      Tendsto (fun n ↦ α n (h i (κ n))) atTop (𝓝 A) :=
    (hβ.comp ((hht i hi).comp hκ)).congr_dist
      (squeeze_zero' (.of_forall fun _ ↦ dist_nonneg)
        (hd.mono fun n hn ↦ by simpa [dist_comm] using hn.le) hεκ)
  refine ⟨fun n ↦ h 2 (κ n), (hht 2 two_pos).comp hκ,
    (hq.comp ((hht 2 two_pos).comp hκ)).congr_dist
      (squeeze_zero' (.of_forall fun _ ↦ dist_nonneg)
        (hκP.mono fun n hn ↦ by simpa [dist_comm] using hn.1.le) hεκ), fun r ↦ ?_⟩
  have hκr : ∀ᶠ n in atTop, |r| ≤ κ n :=
    (tendsto_natCast_atTop_atTop.comp hκ).eventually_ge_atTop |r|
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlim 1 one_pos (hκP.mono fun _ h ↦ h.2.1))
    (hlim 3 three_pos (hκP.mono fun _ h ↦ h.2.2)) ?_ ?_
  all_goals
    filter_upwards [hmono, hκr] with n hn hr
    have hr' := abs_le.1 hr
    have h₁ := hh 1 (κ n)
    simp only [h, Nat.cast_one, Nat.cast_ofNat] at h₁ ⊢
    exact hn (mem_Ioi.2 (by linarith)) (mem_Ioi.2 (by linarith)) (by linarith)

end IsFloerHalfCylinder

section Chain

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {H : ℝ → V → ℝ} {J : ℝ → V → AlmostComplexStructure V} {K : Set V}
  {E a : ℝ} {x y : ℝ → V} {L : ℝ≥0}
  (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H)) (hHper : Periodic H 1)
  (hJ : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
  (hJper : Periodic J 1) (hK : IsCompact K) (hJt : ∀ t, ∀ x ∈ K, ω.Tames (J t x))
  (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
  (hnd : ∀ y : ℝ → V, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ K) →
    IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
include hH hHper hJ hJper hK hJt hL hnd

/-- **Finite-energy Floer cylinders are connecting trajectories.** A smooth solution of the Floer
equation on the plane, of period one in `t`, with values in a compact set `K` in which all
one-periodic orbits are nondegenerate, and of finite energy, is a connecting trajectory between two
one-periodic orbits. -/
theorem exists_isConnectingTrajectory_of_lintegral_ne_top {g : ℝ × ℝ → V}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hgper : ∀ s, Periodic (fun t ↦ g (s, t)) 1) (hgK : ∀ z, g z ∈ K)
    (hgfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (g z))
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) g z : ℝ × ℝ →ₗ[ℝ] V))
    (hgE : ∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1, ENNReal.ofReal
      (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) g z) ≠ ⊤) :
    ∃ y₀ y₁ : ℝ → V, (∀ t, HasDerivAt y₀ (ω.hamiltonianVectorField (H t) (y₀ t)) t) ∧
      (∀ t, HasDerivAt y₁ (ω.hamiltonianVectorField (H t) (y₁ t)) t) ∧
      ω.IsConnectingTrajectory H J K y₀ y₁ g := by
  obtain ⟨C, hC⟩ := ω.exists_forall_norm_fderiv_le_of_setLIntegral_floerEnergyDensity_le
    (hH.of_le (by simp)) hHper (hJ.of_le (by simp)) hK hJt (∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) g z)).toReal
  replace hC := hC hg (fun s t ↦ hgper s t) hgfl hgK (ENNReal.ofReal_toReal hgE).ge
  obtain ⟨c, hc, M, hcM⟩ :=
    exists_pos_forall_mul_norm_sq_le_and_norm_le hK hJ.continuous.continuousOn hJper hJt
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by simp)
  obtain ⟨y₁, -, hy₁, hlim₁⟩ := ω.exists_periodic_hasDerivAt_tendstoUniformly_atTop_of_floer
    (a := 0) (J := fun z ↦ J z.2 (g z)) (hH.of_le (by simp)) hHper hg1.contDiffOn
    (fun s _ ↦ hgper s) hK (fun _ _ _ ↦ hgK _) hc (fun z _ v ↦ (hcM z.2 _ (hgK z) v).1)
    (fun z _ v ↦ (hcM z.2 _ (hgK z) v).2) (fun z _ ↦ hgfl z)
    (ne_top_of_le_ne_top hgE (lintegral_mono_set (prod_mono (subset_univ _) subset_rfl)))
    (fun z _ ↦ hC z) hL hnd
  obtain ⟨y₀, -, hy₀, hlim₀⟩ := ω.exists_periodic_hasDerivAt_tendstoUniformly_atBot_of_floer
    (a := 0) (J := fun z ↦ J z.2 (g z)) (hH.of_le (by simp)) hHper hg1.contDiffOn
    (fun s _ ↦ hgper s) hK (fun _ _ _ ↦ hgK _) hc (fun z _ v ↦ (hcM z.2 _ (hgK z) v).1)
    (fun z _ v ↦ (hcM z.2 _ (hgK z) v).2) (fun z _ ↦ hgfl z)
    (ne_top_of_le_ne_top hgE (lintegral_mono_set (prod_mono (subset_univ _) subset_rfl)))
    (fun z _ ↦ hC z) hL hnd
  exact ⟨y₀, y₁, hy₀, hy₁, hg, hgper, hgK, hgfl, hgE, hlim₀, hlim₁⟩

/-- **A neck of vanishing action runs along one orbit.** Suppose that the half-cylinders `u_n` pass
near the orbit `y` at the heights `τ_n → ∞`, with actions near `A_H(y)` in every bounded window
there. If for all `ε, ρ > 0` there are later heights `b_n` at which the action exceeds `A_H(y)` by
less than `ε`, and with `u_n(b_n - ρ, 0)` within `ε` of `z(0)` for an orbit `z`, then `z = y`. -/
private theorem eq_of_neck {u : ℕ → ℝ × ℝ → V} (hu : ∀ n, ω.IsFloerHalfCylinder H J K E a x (u n))
    (hyper : Periodic y 1) (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t)
    (hyK : ∀ t, y t ∈ K) {τ : ℕ → ℝ} (hτ : Tendsto τ atTop atTop)
    (huy : Tendsto (fun n ↦ u n (τ n, 0)) atTop (𝓝 (y 0)))
    (hAy : ∀ r, Tendsto (fun n ↦ ω.hamiltonianAction H (fun t ↦ u n (τ n + r, t))) atTop
      (𝓝 (ω.hamiltonianAction H y)))
    {z : ℝ → V} (hzper : Periodic z 1)
    (hz : ∀ t, HasDerivAt z (ω.hamiltonianVectorField (H t) (z t)) t)
    (hb : ∀ ε > 0, ∀ ρ > 0, ∃ b : ℕ → ℝ, ∀ᶠ n in atTop, τ n ≤ b n - ρ ∧
      ω.hamiltonianAction H (fun t ↦ u n (b n, t)) < ω.hamiltonianAction H y + ε ∧
      dist (u n (b n - ρ, 0)) (z 0) < ε) : z = y := by
  obtain ⟨ε, hε, hiso⟩ :=
    ω.exists_pos_forall_eq_of_isNondegenerateFixedPt hL hy (hnd y hyper hy hyK)
  obtain ⟨δ, hδ, ρ, hρ, η, hη, hneck⟩ :=
    exists_pos_forall_norm_sub_le_and_integral_floerEnergyDensity_le (hH.of_le (by simp)) hHper
      isOpen_univ (hJ.of_le (by simp)).contDiffOn hJper hK (subset_univ _) hJt hL hnd hyper hy hyK
      (half_pos hε)
  obtain ⟨b, hb⟩ := hb (min (δ / 2) (ε / 2)) (by positivity) ρ hρ
  obtain ⟨n, ⟨hτb, hAb, hbz⟩, haτ, hyτ, hAτ⟩ := (hb.and ((hτ.eventually_gt_atTop (a + ρ)).and
    ((huy.eventually (Metric.ball_mem_nhds _ hη)).and ((hAy (-ρ)).eventually
      (lt_mem_nhds (sub_lt_self _ (half_pos hδ))))))).exists
  have h := (hneck isOpen_Ioi ordConnected_Ioi ((hu n).contDiffOn_nat 3) (hu n).periodic (hu n).mem
    (fun w hw ↦ (hu n).isComplexLinearMap w ⟨hw.1, mem_univ _⟩) (a := τ n - ρ) (b := b n)
    (fun s hs ↦ mem_Ioi.2 (by linarith [hs.1])) (by linarith)
    (by rw [← sub_eq_add_neg] at hAτ; linarith [min_le_left (δ / 2) (ε / 2)]) (τ n)
    ⟨by linarith, hτb⟩ hyτ (c := b n - ρ) (d := b n - ρ) (by linarith) le_rfl).1
    (b n - ρ, 0) ⟨⟨le_rfl, le_rfl⟩, le_rfl, zero_le_one⟩
  refine hiso z hzper hz ?_
  rw [← dist_eq_norm] at h
  linarith [dist_triangle_left (z 0) (y 0) (u n (b n - ρ, 0)), min_le_right (δ / 2) (ε / 2)]

omit hH hHper hJ hJper hJt in
/-- **A level just above an orbit.** There is a value `c > A_H(y)` below the action of every orbit
in `K` whose action exceeds `A_H(y)`. -/
private theorem exists_lt_forall_lt_hamiltonianAction (y : ℝ → V) :
    ∃ c, ω.hamiltonianAction H y < c ∧ ∀ z : ℝ → V, Periodic z 1 →
      (∀ t, HasDerivAt z (ω.hamiltonianVectorField (H t) (z t)) t) → (∀ t, z t ∈ K) →
      ω.hamiltonianAction H y < ω.hamiltonianAction H z → c < ω.hamiltonianAction H z := by
  have hfin := (ω.finite_setOf_periodic_hasDerivAt_of_isNondegenerateFixedPt hL hK hnd).image
    (ω.hamiltonianAction H)
  obtain ⟨c, hc, hyc⟩ := (((eventually_all_finite hfin).2 fun b _ ↦ (show
    ∀ᶠ c in 𝓝[>] ω.hamiltonianAction H y, ω.hamiltonianAction H y < b → c < b from by
      by_cases hb : ω.hamiltonianAction H y < b
      · exact (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hb)).mono fun _ h _ ↦ h
      · exact .of_forall fun _ h ↦ (hb h).elim)).and self_mem_nhdsWithin).exists
  exact ⟨c, hyc, fun z hzper hz hzK h ↦ hc _ ⟨z, ⟨hzper, hz, hzK⟩, rfl⟩ h⟩

omit hnd hL in
/-- **Heights of a given action.** If the half-cylinders `u_n` with end `x` have actions near `A` in
every bounded window around the heights `τ_n → ∞`, and `A < c < A_H(x)`, then for large `n` they
have action `c` at heights `σ_n` with `σ_n - τ_n → ∞`. -/
private theorem exists_eventually_hamiltonianAction_eq {u : ℕ → ℝ × ℝ → V}
    (hu : ∀ n, ω.IsFloerHalfCylinder H J K E a x (u n)) {τ : ℕ → ℝ} (hτ : Tendsto τ atTop atTop)
    {A c : ℝ} (hA : ∀ r, Tendsto (fun n ↦ ω.hamiltonianAction H (fun t ↦ u n (τ n + r, t))) atTop
      (𝓝 A)) (hAc : A < c) (hcx : c < ω.hamiltonianAction H x) :
    ∃ σ : ℕ → ℝ, (∀ᶠ n in atTop, ω.hamiltonianAction H (fun t ↦ u n (σ n, t)) = c) ∧
      ∀ r, ∀ᶠ n in atTop, τ n + r < σ n := by
  have hσ : ∀ᶠ n in atTop, ∃ σ, a < σ ∧ ω.hamiltonianAction H (fun t ↦ u n (σ, t)) = c := by
    filter_upwards [hτ.eventually_gt_atTop a, (hA 0).eventually (gt_mem_nhds hAc)] with n hn hAn
    rw [add_zero] at hAn
    exact (hu n).exists_hamiltonianAction_eq hH hHper hJ hK hJt hJper hn hAn.le hcx
  obtain ⟨σ, hσ⟩ := hσ.choice
  refine ⟨σ, hσ.mono fun _ h ↦ h.2, fun r ↦ ?_⟩
  filter_upwards [hσ, (hA r).eventually (gt_mem_nhds hAc), hτ.eventually_gt_atTop (a - r)]
    with n hn hAn hτn
  by_contra! h
  exact (hn.2.ge.trans ((hu n).monotoneOn_hamiltonianAction hH hJt hn.1
    (mem_Ioi.2 (by linarith)) h)).not_gt hAn

/-- **Translates of half-cylinders converge to a connecting trajectory.** Read at heights
`σ_n → ∞`, a subsequence of the half-cylinders `u_n` converges, together with the actions of its
loops, to a connecting trajectory between one-periodic orbits. -/
private theorem exists_subseq_isConnectingTrajectory {u : ℕ → ℝ × ℝ → V}
    (hu : ∀ n, ω.IsFloerHalfCylinder H J K E a x (u n)) {σ : ℕ → ℝ} (hσ : Tendsto σ atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (y₀ y₁ : ℝ → V) (g : ℝ × ℝ → V),
      (∀ t, HasDerivAt y₀ (ω.hamiltonianVectorField (H t) (y₀ t)) t) ∧
      (∀ t, HasDerivAt y₁ (ω.hamiltonianVectorField (H t) (y₁ t)) t) ∧
      ω.IsConnectingTrajectory H J K y₀ y₁ g ∧
      (∀ s, Tendsto (fun n ↦ u (φ n) (s + σ (φ n), 0)) atTop (𝓝 (g (s, 0)))) ∧
      ∀ s, Tendsto (fun n ↦ ω.hamiltonianAction H (fun t ↦ u (φ n) (s + σ (φ n), t))) atTop
        (𝓝 (ω.hamiltonianAction H (fun t ↦ g (s, t)))) := by
  obtain ⟨φ, hφ, g, hg, hgper, hgK, hgfl, hgE, hconv, hdconv⟩ :=
    IsFloerHalfCylinder.exists_subseq_tendstoLocallyUniformly_comp_add hH hHper hJ hK hJt hu hσ
  obtain ⟨y₀, y₁, hy₀, hy₁, hgc⟩ := exists_isConnectingTrajectory_of_lintegral_ne_top hH hHper hJ
    hJper hK hJt hL hnd hg hgper hgK hgfl (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hgE)
  refine ⟨φ, hφ, y₀, y₁, g, hy₀, hy₁, hgc, fun s ↦ by simpa using hconv.tendsto_at (s, 0),
    fun s ↦ ?_⟩
  exact ω.tendsto_hamiltonianAction_comp_add hH.continuous
    (((hσ.comp hφ.tendsto_atTop).eventually_ge_atTop (a - s + 1)).mono fun n hn ↦
      ((hu (φ n)).contDiffOn_nat 1).mono (prod_mono
        (Ioi_subset_Ioi (by simp only [comp_apply] at hn; linarith)) subset_rfl))
    (hg.of_le (by simp)) hconv hdconv

/-- **No neck between consecutive cylinders.** Suppose that the half-cylinders `u_n` pass near the
orbit `y` at the heights `τ_n → ∞`, with actions near `A_H(y)` in every bounded window there, and
that at heights `σ_n` with `σ_n - τ_n → ∞` they converge to a connecting trajectory `g` starting at
`y₀`. If `y₀` and `y` have the same action, then `y₀ = y`. -/
private theorem eq_of_tendsto_comp_add {u : ℕ → ℝ × ℝ → V}
    (hu : ∀ n, ω.IsFloerHalfCylinder H J K E a x (u n))
    (hyper : Periodic y 1) (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t)
    (hyK : ∀ t, y t ∈ K) {τ : ℕ → ℝ} (hτ : Tendsto τ atTop atTop)
    (huy : Tendsto (fun n ↦ u n (τ n, 0)) atTop (𝓝 (y 0)))
    (hAy : ∀ r, Tendsto (fun n ↦ ω.hamiltonianAction H (fun t ↦ u n (τ n + r, t))) atTop
      (𝓝 (ω.hamiltonianAction H y))) {σ : ℕ → ℝ} (hτσ : ∀ r, ∀ᶠ n in atTop, τ n + r < σ n)
    {y₀ y₁ : ℝ → V} {g : ℝ × ℝ → V}
    (hy₀ : ∀ t, HasDerivAt y₀ (ω.hamiltonianVectorField (H t) (y₀ t)) t)
    (hg : ω.IsConnectingTrajectory H J K y₀ y₁ g)
    (hgu : ∀ s, Tendsto (fun n ↦ u n (s + σ n, 0)) atTop (𝓝 (g (s, 0))))
    (hAg : ∀ s, Tendsto (fun n ↦ ω.hamiltonianAction H (fun t ↦ u n (s + σ n, t))) atTop
      (𝓝 (ω.hamiltonianAction H (fun t ↦ g (s, t)))))
    (hA : ω.hamiltonianAction H y₀ = ω.hamiltonianAction H y) : y₀ = y := by
  have hA₀ := hg.tendsto_hamiltonianAction_atBot (hH.of_le (by simp)) hHper (hJ.of_le (by simp)) hK
    hJt hy₀
  refine eq_of_neck hH hHper hJ hJper hK hJt hL hnd hu hyper hy hyK hτ huy hAy hg.left_periodic hy₀
    fun ε hε ρ _ ↦ ?_
  obtain ⟨s, hsA, hsy⟩ := ((hA₀.eventually (gt_mem_nhds (hA.trans_lt (lt_add_of_pos_right _ hε)))
    ).and (((hg.tendstoUniformly_atBot.tendsto_at 0).comp
      (tendsto_atBot_add_const_right _ (-ρ) tendsto_id)).eventually
        (Metric.ball_mem_nhds _ hε))).exists
  refine ⟨fun n ↦ s + σ n, ?_⟩
  filter_upwards [hτσ (ρ - s), (hAg s).eventually (gt_mem_nhds hsA),
    (hgu (s + -ρ)).eventually (Metric.isOpen_ball.mem_nhds hsy)] with n h₁ h₂ h₃
  refine ⟨by linarith, h₂, ?_⟩
  rwa [show s + σ n - ρ = s + -ρ + σ n by ring]

omit hJper hL hnd in
/-- The actions of the loops of a connecting trajectory lie between those of its two ends. -/
private theorem hamiltonianAction_mem_Icc_of_isConnectingTrajectory {y₀ y₁ : ℝ → V}
    {g : ℝ × ℝ → V} (hy₀ : ∀ t, HasDerivAt y₀ (ω.hamiltonianVectorField (H t) (y₀ t)) t)
    (hy₁ : ∀ t, HasDerivAt y₁ (ω.hamiltonianVectorField (H t) (y₁ t)) t)
    (hg : ω.IsConnectingTrajectory H J K y₀ y₁ g) (s : ℝ) :
    ω.hamiltonianAction H (fun t ↦ g (s, t)) ∈
      Icc (ω.hamiltonianAction H y₀) (ω.hamiltonianAction H y₁) := by
  have hmono := ω.monotone_hamiltonianAction_of_floer (J := fun z ↦ J z.2 (g z))
    (hH.of_le (by simp)) (hg.contDiff.of_le (by simp)) hg.periodic
    (fun z _ ↦ hJt _ _ (hg.mem z)) fun z _ ↦ hg.isComplexLinearMap z
  exact ⟨hmono.le_of_tendsto (hg.tendsto_hamiltonianAction_atBot (hH.of_le (by simp)) hHper
    (hJ.of_le (by simp)) hK hJt hy₀) s, hmono.ge_of_tendsto (hg.tendsto_hamiltonianAction_atTop
    (hH.of_le (by simp)) hHper (hJ.of_le (by simp)) hK hJt hy₁) s⟩

/-- **One link of the chain.** Suppose that the half-cylinders `u_n` with end `x` pass near the
orbit `y` at the heights `τ_n → ∞`, with actions near `A_H(y)` in every bounded window there. If
`A_H(y) < A_H(x)`, a nonstationary connecting trajectory from `y` to an orbit `y₁` breaks off, and
along a subsequence the half-cylinders pass near `y₁` in the same sense. -/
private theorem exists_isConnectingTrajectory_of_lt {u : ℕ → ℝ × ℝ → V}
    (hu : ∀ n, ω.IsFloerHalfCylinder H J K E a x (u n)) (hxper : Periodic x 1)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hyper : Periodic y 1) (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t)
    (hyK : ∀ t, y t ∈ K) {τ : ℕ → ℝ} (hτ : Tendsto τ atTop atTop)
    (huy : Tendsto (fun n ↦ u n (τ n, 0)) atTop (𝓝 (y 0)))
    (hAy : ∀ r, Tendsto (fun n ↦ ω.hamiltonianAction H (fun t ↦ u n (τ n + r, t))) atTop
      (𝓝 (ω.hamiltonianAction H y)))
    (hlt : ω.hamiltonianAction H y < ω.hamiltonianAction H x) :
    ∃ y₁ : ℝ → V, (∀ t, HasDerivAt y₁ (ω.hamiltonianVectorField (H t) (y₁ t)) t) ∧
      (∃ w, ω.IsConnectingTrajectory H J K y y₁ w) ∧
      ω.hamiltonianAction H y < ω.hamiltonianAction H y₁ ∧
      ω.hamiltonianAction H y₁ ≤ ω.hamiltonianAction H x ∧
      ∃ (φ : ℕ → ℕ) (τ' : ℕ → ℝ), Tendsto τ' atTop atTop ∧
        Tendsto (fun n ↦ u (φ n) (τ' n, 0)) atTop (𝓝 (y₁ 0)) ∧
        ∀ r, Tendsto (fun n ↦ ω.hamiltonianAction H (fun t ↦ u (φ n) (τ' n + r, t))) atTop
          (𝓝 (ω.hamiltonianAction H y₁)) := by
  have hmono (n : ℕ) := (hu n).monotoneOn_hamiltonianAction hH hJt
  have hle (n : ℕ) {s : ℝ} (hs : a < s) := (hu n).hamiltonianAction_le hH hHper hJ hK hJt hJper hs
  obtain ⟨c, hyc, hreg⟩ := exists_lt_forall_lt_hamiltonianAction hK hL hnd y
  -- The half-cylinders have action `c` at heights `σ_n`, infinitely far above `τ_n`.
  obtain ⟨σ, hσ, hτσ⟩ := exists_eventually_hamiltonianAction_eq hH hHper hJ hJper hK hJt hu hτ hAy
    hyc (hreg x hxper hx ((hu 0).end_mem hK.isClosed) hlt)
  have hσt : Tendsto σ atTop atTop :=
    tendsto_atTop_mono' _ ((hτσ 0).mono fun n hn ↦ by simpa using hn.le) hτ
  obtain ⟨φ, hφ, y₀, y₁, g, hy₀, hy₁, hgc, hgu, hAg⟩ :=
    exists_subseq_isConnectingTrajectory hH hHper hJ hJper hK hJt hL hnd hu hσt
  have hφt := hφ.tendsto_atTop
  have hA₀ := hgc.tendsto_hamiltonianAction_atBot (hH.of_le (by simp)) hHper (hJ.of_le (by simp)) hK
    hJt hy₀
  have hA₁ := hgc.tendsto_hamiltonianAction_atTop (hH.of_le (by simp)) hHper (hJ.of_le (by simp)) hK
    hJt hy₁
  have hgc₀ : ω.hamiltonianAction H (fun t ↦ g (0, t)) = c :=
    tendsto_nhds_unique (hAg 0) (tendsto_const_nhds.congr' ((hφt.eventually hσ).mono fun n hn ↦ by
      simpa using hn.symm))
  obtain ⟨hle₀, hle₁⟩ := hgc₀ ▸
    hamiltonianAction_mem_Icc_of_isConnectingTrajectory hH hHper hJ hK hJt hy₀ hy₁ hgc 0
  -- The action of `g` is at least that of `y` and at most that of `x`.
  have hyg (s : ℝ) : ω.hamiltonianAction H y ≤ ω.hamiltonianAction H (fun t ↦ g (s, t)) := by
    refine le_of_tendsto_of_tendsto ((hAy 0).comp hφt) (hAg s) ?_
    filter_upwards [hφt.eventually (hτσ (-s)), (hτ.comp hφt).eventually_gt_atTop a] with n hn hτn
    simp only [comp_apply, add_zero] at hτn ⊢
    exact hmono (φ n) hτn (mem_Ioi.2 (by linarith)) (by linarith)
  have hy₁c : c < ω.hamiltonianAction H y₁ :=
    hreg _ hgc.right_periodic hy₁ (hgc.right_mem hK.isClosed) (hyc.trans_le hle₁)
  have hy₀A : ω.hamiltonianAction H y₀ = ω.hamiltonianAction H y := by
    refine (ge_of_tendsto' hA₀ hyg).antisymm' (not_lt.1 fun h ↦ ?_)
    exact (hreg _ hgc.left_periodic hy₀ (hgc.left_mem hK.isClosed) h).not_ge hle₀
  -- The neck between `y` and `g` has vanishing action, so `g` starts at `y`.
  obtain rfl : y₀ = y := eq_of_tendsto_comp_add hH hHper hJ hJper hK hJt hL hnd
    (fun n ↦ hu (φ n)) hyper hy hyK (hτ.comp hφt) (huy.comp hφt) (fun r ↦ (hAy r).comp hφt)
    (fun r ↦ hφt.eventually (hτσ r)) hy₀ hgc hgu hAg hy₀A
  -- New heights, at which the half-cylinders pass near `y₁`.
  obtain ⟨ρ, hρ, hρy, hρA⟩ := IsFloerHalfCylinder.exists_tendsto_atTop_of_tendsto (b := a)
    (p := fun n s ↦ u (φ n) (s + σ (φ n), 0)) (q := fun s ↦ g (s, 0))
    (α := fun n s ↦ ω.hamiltonianAction H (fun t ↦ u (φ n) (s + σ (φ n), t)))
    (fun s _ ↦ hgu s) (fun s _ ↦ hAg s)
    (((hσt.comp hφt).eventually_ge_atTop 0).mono fun n hn s hs s' hs' hss' ↦
      hmono (φ n) (mem_Ioi.2 (by simp only [comp_apply] at hn; linarith [mem_Ioi.1 hs]))
        (mem_Ioi.2 (by simp only [comp_apply] at hn; linarith [mem_Ioi.1 hs'])) (by linarith))
    (hgc.tendstoUniformly_atTop.tendsto_at 0) hA₁
  refine ⟨y₁, hy₁, ⟨g, hgc⟩, hyc.trans hy₁c, ?_, φ, fun n ↦ ρ n + σ (φ n),
    hρ.atTop_add_atTop (hσt.comp hφt), hρy, fun r ↦ ?_⟩
  · refine le_of_tendsto' hA₁ fun s ↦ le_of_tendsto (hAg s) ?_
    exact ((hσt.comp hφt).eventually_gt_atTop (a - s)).mono fun n hn ↦
      hle (φ n) (by simp only [comp_apply] at hn; linarith)
  · exact (hρA r).congr fun n ↦ by rw [add_right_comm]

/-- **Chains of Floer trajectories broken off half-cylinders.** Let `H` be smooth and one-periodic,
with globally Lipschitz suspended Hamiltonian vector field, so that its evolution is defined, and
let `J` be smooth, one-periodic and tamed by `ω` on the compact set `K`, in which all one-periodic
orbits of `H` are nondegenerate.

Let `u_n` be Floer half-cylinders on `(a, ∞) × ℝ` in `K`, of energy at most `E`, all converging to
the same one-periodic orbit `x` at `s → ∞`. Suppose that at every height `s > a` the points
`u_n(s, 0)` and the actions of the loops `u_n(s, ·)` converge to those of a map `v`, and that as
`s → ∞` the points `v(s, 0)` and the actions of the loops `v(s, ·)` tend to those of a one-periodic
orbit `y` in `K`. Then `y` and `x` are joined by a finite, possibly empty, chain of connecting
trajectories in `K` between one-periodic orbits, along each of which the action increases
strictly. -/
theorem reflTransGen_isConnectingTrajectory_of_tendsto {u : ℕ → ℝ × ℝ → V}
    (hu : ∀ n, ω.IsFloerHalfCylinder H J K E a x (u n)) (hxper : Periodic x 1)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) {v : ℝ × ℝ → V}
    (hyper : Periodic y 1) (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t)
    (hyK : ∀ t, y t ∈ K)
    (huv : ∀ s, a < s → Tendsto (fun n ↦ u n (s, 0)) atTop (𝓝 (v (s, 0))))
    (hAuv : ∀ s, a < s → Tendsto (fun n ↦ ω.hamiltonianAction H (fun t ↦ u n (s, t))) atTop
      (𝓝 (ω.hamiltonianAction H (fun t ↦ v (s, t)))))
    (hvy : Tendsto (fun s ↦ v (s, 0)) atTop (𝓝 (y 0)))
    (hAvy : Tendsto (fun s ↦ ω.hamiltonianAction H (fun t ↦ v (s, t))) atTop
      (𝓝 (ω.hamiltonianAction H y))) :
    Relation.ReflTransGen (fun y₀ y₁ : ℝ → V ↦
      (∀ t, HasDerivAt y₀ (ω.hamiltonianVectorField (H t) (y₀ t)) t) ∧
      (∀ t, HasDerivAt y₁ (ω.hamiltonianVectorField (H t) (y₁ t)) t) ∧
      ω.hamiltonianAction H y₀ < ω.hamiltonianAction H y₁ ∧
      ∃ w, ω.IsConnectingTrajectory H J K y₀ y₁ w) y x := by
  -- The half-cylinders pass near `y` at heights tending to infinity.
  obtain ⟨τ, hτ, huy, hAy⟩ := IsFloerHalfCylinder.exists_tendsto_atTop_of_tendsto (b := a)
    (p := fun n s ↦ u n (s, 0)) (α := fun n s ↦ ω.hamiltonianAction H (fun t ↦ u n (s, t))) huv
    hAuv (.of_forall fun n ↦ (hu n).monotoneOn_hamiltonianAction hH hJt) hvy hAvy
  clear huv hAuv hvy hAvy
  have hfin := (ω.finite_setOf_periodic_hasDerivAt_of_isNondegenerateFixedPt hL hK hnd).image
    (ω.hamiltonianAction H)
  set Λ := ω.hamiltonianAction H '' {x : ℝ → V | Periodic x 1 ∧
    (∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) ∧ ∀ t, x t ∈ K}
  -- Induct on the number of orbit actions in `(A_H(y), A_H(x)]`.
  induction hm : (Λ ∩ Ioc (ω.hamiltonianAction H y) (ω.hamiltonianAction H x)).ncard
    using Nat.strong_induction_on generalizing u y τ with
  | ind m ih =>
  have hyx : ω.hamiltonianAction H y ≤ ω.hamiltonianAction H x := by
    refine le_of_tendsto (hAy 0) ((hτ.eventually_gt_atTop a).mono fun n hn ↦ ?_)
    rw [add_zero]
    exact (hu n).hamiltonianAction_le hH hHper hJ hK hJt hJper hn
  rcases hyx.eq_or_lt with heq | hlt
  · -- No action is left, so the end is `y`.
    suffices x = y by rw [this]
    refine eq_of_neck hH hHper hJ hJper hK hJt hL hnd hu hyper hy hyK hτ huy hAy hxper hx
      fun ε hε ρ hρ ↦ ?_
    have hex (n : ℕ) : ∃ b, a < b - ρ ∧ τ n ≤ b - ρ ∧ dist (u n (b - ρ, 0)) (x 0) < ε := by
      obtain ⟨s, hs⟩ := ((eventually_gt_atTop a).and ((eventually_ge_atTop (τ n)).and
        (((hu n).tendstoUniformly.tendsto_at 0).eventually (Metric.ball_mem_nhds _ hε)))).exists
      exact ⟨s + ρ, by simpa using hs⟩
    choose b hab hτb hbx using hex
    refine ⟨b, .of_forall fun n ↦ ⟨hτb n, ?_, hbx n⟩⟩
    linarith [(hu n).hamiltonianAction_le hH hHper hJ hK hJt hJper (s := b n) (by linarith [hab n])]
  · obtain ⟨y₁, hy₁, ⟨w, hw⟩, hyy₁, hy₁x, φ, τ', hτ', huy₁, hAy₁⟩ :=
      exists_isConnectingTrajectory_of_lt hH hHper hJ hJper hK hJt hL hnd hu hxper hx hyper hy hyK
        hτ huy hAy hlt
    refine .head ⟨hy, hy₁, hyy₁, w, hw⟩ (ih _ ?_ (fun n ↦ hu (φ n)) hw.right_periodic hy₁
      (hw.right_mem hK.isClosed) _ hτ' huy₁ hAy₁ rfl)
    rw [← hm]
    refine Set.ncard_lt_ncard (ssubset_iff_exists.2 ⟨inter_subset_inter_right _
      (Ioc_subset_Ioc_left hyy₁.le), _, ⟨⟨y₁, ⟨hw.right_periodic, hy₁, hw.right_mem hK.isClosed⟩,
        rfl⟩, hyy₁, hy₁x⟩, fun h ↦ h.2.1.false⟩) (hfin.inter_of_left _)

end Chain

end TauCeti.SymplecticForm
