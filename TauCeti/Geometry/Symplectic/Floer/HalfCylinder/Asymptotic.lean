/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Basic
import TauCeti.Geometry.Symplectic.Floer.CylindricalEnd
import TauCeti.Geometry.Symplectic.Floer.Energy
import TauCeti.Geometry.Symplectic.Floer.Manifold.Translation
import TauCeti.Topology.UniformSpace.UniformConvergence.Shift

/-!
# Floer half-cylinders asymptotic to a loop

Let `H` be a `C¹` one-periodic Hamiltonian on a symplectic vector space `(V, ω)` and `J` a
continuous one-periodic family of almost complex structures, tamed by `ω` on a compact set `K`. This
file introduces the solutions `u` of the Floer equation on a half-cylinder `(a, ∞) × ℝ`, with values
in `K` and energy at most `E`, whose loops `u(s, ·)` converge uniformly to a loop `x` as `s → ∞`
(`TauCeti.SymplecticForm.IsFloerHalfCylinder`). These are the ends of solutions on a punctured
surface, such as a pair of pants, read in a cylindrical chart.

The loop `x` is then a one-periodic orbit of `H`, and the actions of the loops of `u` increase to
its action. This is the input of the breaking analysis of
`TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Chain`.

## Main definitions

* `TauCeti.SymplecticForm.IsFloerHalfCylinder`: Floer half-cylinders in `K` of bounded energy that
  converge uniformly to a given loop.

## Main results

* `TauCeti.SymplecticForm.IsFloerHalfCylinder.mono` and
  `TauCeti.SymplecticForm.IsFloerHalfCylinder.congr`: half-cylinders restrict to shorter ones, and
  only depend on their values on the half-cylinder.
* `TauCeti.SymplecticForm.IsFloerHalfCylinder.comp_add_right`: translates of half-cylinders are
  half-cylinders.
* `TauCeti.SymplecticForm.IsFloerHalfCylinder.end_periodic` and
  `TauCeti.SymplecticForm.IsFloerHalfCylinder.end_hasDerivAt`: the end of a half-cylinder is a
  one-periodic orbit.
* `TauCeti.SymplecticForm.IsFloerHalfCylinder.tendsto_hamiltonianAction` and
  `TauCeti.SymplecticForm.IsFloerHalfCylinder.hamiltonianAction_le`: the actions of the loops of a
  half-cylinder increase to the action of its end.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1, on finite-energy solutions and their asymptotic orbits.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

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

section NormedSpace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {H : ℝ → V → ℝ} {J : ℝ → V → AlmostComplexStructure V} {K : Set V}
  {E a : ℝ} {x : ℝ → V} {u : ℝ × ℝ → V}

/-- A half-cylinder is of class `C^n` for every natural number `n`. -/
theorem contDiffOn_nat (h : ω.IsFloerHalfCylinder H J K E a x u) (n : ℕ) :
    ContDiffOn ℝ n u (Ioi a ×ˢ univ) :=
  h.contDiffOn.of_le (mod_cast le_top)

/-- The end of a half-cylinder in a closed set `K` lies in `K`. -/
theorem end_mem (h : ω.IsFloerHalfCylinder H J K E a x u) (hK : IsClosed K) (t : ℝ) : x t ∈ K :=
  hK.mem_of_tendsto (h.tendstoUniformly.tendsto_at t)
    ((eventually_gt_atTop a).mono fun s hs ↦ h.mem s hs t)

/-- The end of a half-cylinder has period one. -/
theorem end_periodic (h : ω.IsFloerHalfCylinder H J K E a x u) : Periodic x 1 := fun t ↦
  tendsto_nhds_unique (h.tendstoUniformly.tendsto_at (t + 1))
    ((h.tendstoUniformly.tendsto_at t).congr' ((eventually_gt_atTop a).mono
      fun s hs ↦ (h.periodic s hs t).symm))

/-- A half-cylinder restricts to a shorter half-cylinder, in a larger set, with a larger energy
bound. -/
theorem mono (h : ω.IsFloerHalfCylinder H J K E a x u) {K' : Set V} {E' a' : ℝ} (hK : K ⊆ K')
    (hE : E ≤ E') (ha : a ≤ a') : ω.IsFloerHalfCylinder H J K' E' a' x u where
  contDiffOn := h.contDiffOn.mono (prod_mono (Ioi_subset_Ioi ha) subset_rfl)
  periodic s hs := h.periodic s (ha.trans_lt hs)
  mem s hs t := hK (h.mem s (ha.trans_lt hs) t)
  isComplexLinearMap z hz := h.isComplexLinearMap z ⟨ha.trans_lt hz.1, mem_univ _⟩
  setLIntegral_floerEnergyDensity_le :=
    (lintegral_mono_set (prod_mono (Ioi_subset_Ioi ha) subset_rfl)).trans
      (h.setLIntegral_floerEnergyDensity_le.trans (ENNReal.ofReal_le_ofReal hE))
  tendstoUniformly := h.tendstoUniformly

/-- Being a half-cylinder over `(a, ∞) × ℝ` only depends on the values there. -/
theorem congr (h : ω.IsFloerHalfCylinder H J K E a x u) {v : ℝ × ℝ → V}
    (huv : EqOn u v (Ioi a ×ˢ univ)) : ω.IsFloerHalfCylinder H J K E a x v := by
  have ho : IsOpen (Ioi a ×ˢ (univ : Set ℝ)) := isOpen_Ioi.prod isOpen_univ
  have hgerm (z : ℝ × ℝ) (hz : z ∈ Ioi a ×ˢ (univ : Set ℝ)) : u =ᶠ[𝓝 z] v :=
    eventuallyEq_of_mem (ho.mem_nhds hz) huv
  have hs (s : ℝ) (hs : a < s) (t : ℝ) : u (s, t) = v (s, t) := huv ⟨hs, mem_univ t⟩
  refine ⟨h.contDiffOn.congr huv.symm, fun s hs' t ↦ ?_, fun s hs' t ↦ hs s hs' t ▸ h.mem s hs' t,
    fun z hz ↦ ?_, ?_, ?_⟩
  · simpa [hs s hs'] using h.periodic s hs' t
  · rw [← huv hz, ← ω.perturbedFDeriv_congr_of_eventuallyEq _ _ (hgerm z hz)]
    exact h.isComplexLinearMap z hz
  · refine (setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Icc)
      fun z hz ↦ ?_).trans_le h.setLIntegral_floerEnergyDensity_le
    rw [ω.floerEnergyDensity_congr_of_eventuallyEq _ _ (hgerm z ⟨hz.1, mem_univ _⟩)]
  · exact tendstoUniformlyOn_univ.1 ((tendstoUniformlyOn_univ.2 h.tendstoUniformly).congr
      ((eventually_gt_atTop a).mono fun s hs' t _ ↦ hs s hs' t))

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

/-- The action increases along a half-cylinder. -/
theorem monotoneOn_hamiltonianAction (h : ω.IsFloerHalfCylinder H J K E a x u)
    (hH : ContDiff ℝ 1 (uncurry H)) (hJt : ∀ t, ∀ x ∈ K, ω.Tames (J t x)) :
    MonotoneOn (fun s ↦ ω.hamiltonianAction H (fun t ↦ u (s, t))) (Ioi a) :=
  ω.monotoneOn_hamiltonianAction_of_floer (J := fun z ↦ J z.2 (u z)) isOpen_Ioi hH
    (h.contDiffOn_nat 2) h.periodic (fun z hz ↦ hJt _ _ (h.mem z.1 hz.1 z.2))
    fun z hz ↦ h.isComplexLinearMap z ⟨hz.1, mem_univ _⟩

end NormedSpace

section Data

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {H : ℝ → V → ℝ} {J : ℝ → V → AlmostComplexStructure V} {K : Set V}
  {E a : ℝ} {x : ℝ → V} {u : ℝ × ℝ → V}
  (hH : ContDiff ℝ 1 (uncurry H)) (hHper : Periodic H 1)
  (hJ : Continuous fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
  (hJper : Periodic J 1) (hK : IsCompact K) (hJt : ∀ t, ∀ x ∈ K, ω.Tames (J t x))
include hH hHper hJ hK hJt

/-- The end of a half-cylinder is an orbit, and the actions of its loops tend to the action of the
end. -/
private theorem hasDerivAt_and_tendsto_hamiltonianAction (hJper : Periodic J 1)
    (h : ω.IsFloerHalfCylinder H J K E a x u) :
    (∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) ∧
      Tendsto (fun s ↦ ω.hamiltonianAction H (fun t ↦ u (s, t))) atTop
        (𝓝 (ω.hamiltonianAction H x)) := by
  obtain ⟨c, hc, M, hcM⟩ :=
    exists_pos_forall_mul_norm_sq_le_and_norm_le hK hJ.continuousOn hJper hJt
  obtain ⟨x', -, hx', ⟨σ, -, hσ, hσx⟩, hA⟩ :=
    exists_periodic_hasDerivAt_tendsto_hamiltonianAction_of_floer (J := fun z ↦ J z.2 (u z))
      hH hHper (h.contDiffOn_nat 2) h.periodic hK h.mem hc
      (fun z hz v ↦ (hcM z.2 _ (h.mem z.1 hz.1 z.2) v).1)
      (fun z hz v ↦ (hcM z.2 _ (h.mem z.1 hz.1 z.2) v).2)
      (fun z hz ↦ h.isComplexLinearMap z ⟨hz.1, mem_univ _⟩)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h.setLIntegral_floerEnergyDensity_le)
  obtain rfl : x = x' := funext fun t ↦
    tendsto_nhds_unique ((h.tendstoUniformly.tendsto_at t).comp hσ) (hσx.tendsto_at t)
  exact ⟨hx', hA⟩

/-- **The end of a half-cylinder is an orbit**: it solves Hamilton's equation. It has period one by
`TauCeti.SymplecticForm.IsFloerHalfCylinder.end_periodic`. -/
theorem end_hasDerivAt (hJper : Periodic J 1) (h : ω.IsFloerHalfCylinder H J K E a x u) (t : ℝ) :
    HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t :=
  (h.hasDerivAt_and_tendsto_hamiltonianAction hH hHper hJ hK hJt hJper).1 t

/-- The actions of the loops of a half-cylinder tend to the action of its end. -/
theorem tendsto_hamiltonianAction (hJper : Periodic J 1)
    (h : ω.IsFloerHalfCylinder H J K E a x u) :
    Tendsto (fun s ↦ ω.hamiltonianAction H (fun t ↦ u (s, t))) atTop
      (𝓝 (ω.hamiltonianAction H x)) :=
  (h.hasDerivAt_and_tendsto_hamiltonianAction hH hHper hJ hK hJt hJper).2

/-- The actions of the loops of a half-cylinder are at most the action of its end. -/
theorem hamiltonianAction_le (hJper : Periodic J 1) (h : ω.IsFloerHalfCylinder H J K E a x u)
    {s : ℝ} (hs : a < s) :
    ω.hamiltonianAction H (fun t ↦ u (s, t)) ≤ ω.hamiltonianAction H x :=
  (ω.hamiltonianAction_mem_Icc_of_tendsto_hamiltonianAction (J := fun z ↦ J z.2 (u z)) hH
    (h.contDiffOn_nat 2) h.periodic
    (fun z hz ↦ hJt _ _ (h.mem z.1 hz.1 z.2)) (fun z hz ↦ h.isComplexLinearMap z ⟨hz.1, mem_univ _⟩)
    h.setLIntegral_floerEnergyDensity_le (h.tendsto_hamiltonianAction hH hHper hJ hK hJt hJper)
    hs).2

end Data

end IsFloerHalfCylinder

end TauCeti.SymplecticForm
