/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Action
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Geometry.Symplectic.Floer.Manifold.Translation

/-!
# Floer necks

Let `H` be a time-dependent Hamiltonian on a symplectic vector space `(V, ω)` and `J` a
time-dependent family of almost complex structures. A *Floer neck* over a set `S` of heights is a
smooth solution `u` of the Floer equation on `S × ℝ`, of period one in `t`, with values in a set `K`
and energy at most `E` (`TauCeti.SymplecticForm.IsFloerNeck`). For `S = (a, b)` this is a finite
cylinder, as in the neck along which two punctured surfaces are plumbed, and for `S = (a, ∞)` it is
a half-cylinder, as at an end of a punctured surface.

The definition is meant for open `S`. Only then does it depend on the values of `u` over `S × ℝ`
alone (`TauCeti.SymplecticForm.IsFloerNeck.congr`): the equation and the energy are stated with the
full derivative of `u`, which at a height of `S` that is not interior sees values of `u` off `S`.

The compactness of sequences of necks is in
`TauCeti.Geometry.Symplectic.Floer.Cylinder.Neck.Compactness`.

## Main definitions

* `TauCeti.SymplecticForm.IsFloerNeck`: Floer solutions over a set of heights.

## Main results

* `TauCeti.SymplecticForm.IsFloerNeck.mono` and `TauCeti.SymplecticForm.IsFloerNeck.congr`: necks
  restrict to fewer heights, and over an open set of heights only depend on their values there.
* `TauCeti.SymplecticForm.IsFloerNeck.comp_add_right`: translates of necks are necks.
* `TauCeti.SymplecticForm.IsFloerNeck.monotoneOn_hamiltonianAction` and
  `TauCeti.SymplecticForm.IsFloerNeck.exists_hamiltonianAction_eq`: the action increases along a
  neck and takes all intermediate values.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on compactness up to breaking and the behaviour of necks.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on necks between punctured surfaces.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace TauCeti.SymplecticForm

/-- `ω.IsFloerNeck H J K E S u` says that over the set `S` of heights, that is, on `S × ℝ`, the map
`u` is a smooth solution of the Floer equation `∂_s u + J_t(u) (∂_t u - X_{H_t}(u)) = 0`, of period
one in `t`, with values in `K` and with energy at most `E`.

The definition is meant for open `S`, and then nothing is asked of the values of `u` at other
heights (`TauCeti.SymplecticForm.IsFloerNeck.congr`). The derivative in the equation and in the
energy is the full derivative of `u`, so at a height of `S` that is not interior, such as an end of
`S = [a, b]`, it also depends on `u` off `S × ℝ`. -/
structure IsFloerNeck {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (ω : SymplecticForm V) (H : ℝ → V → ℝ)
    (J : ℝ → V → AlmostComplexStructure V) (K : Set V) (E : ℝ) (S : Set ℝ) (u : ℝ × ℝ → V) :
    Prop where
  /-- The neck is smooth. -/
  contDiffOn : ContDiffOn ℝ (⊤ : ℕ∞) u (S ×ˢ univ)
  /-- The loops of the neck have period one. -/
  periodic : ∀ s ∈ S, Periodic (fun t ↦ u (s, t)) 1
  /-- The neck takes values in `K`. -/
  mem : ∀ s ∈ S, ∀ t, u (s, t) ∈ K
  /-- The neck solves the Floer equation, in the form `(du - X_H ⊗ dt)^{0,1} = 0`. -/
  isComplexLinearMap : ∀ z ∈ S ×ˢ (univ : Set ℝ),
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u z))
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z : ℝ × ℝ →ₗ[ℝ] V)
  /-- The neck has energy at most `E`. -/
  setLIntegral_floerEnergyDensity_le : ∫⁻ z in S ×ˢ Icc 0 1,
    ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) ≤ ENNReal.ofReal E

namespace IsFloerNeck

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {H : ℝ → V → ℝ} {J : ℝ → V → AlmostComplexStructure V} {K : Set V}
  {E : ℝ} {S : Set ℝ} {u : ℝ × ℝ → V}

/-- A neck is of class `C^n` for every natural number `n`. -/
theorem contDiffOn_nat (h : ω.IsFloerNeck H J K E S u) (n : ℕ) :
    ContDiffOn ℝ n u (S ×ˢ univ) :=
  h.contDiffOn.of_le (mod_cast le_top)

/-- A neck restricts to a neck over fewer heights, in a larger set, with a larger energy bound. -/
theorem mono (h : ω.IsFloerNeck H J K E S u) {K' : Set V} {E' : ℝ} {S' : Set ℝ} (hK : K ⊆ K')
    (hE : E ≤ E') (hS : S' ⊆ S) : ω.IsFloerNeck H J K' E' S' u where
  contDiffOn := h.contDiffOn.mono (prod_mono hS subset_rfl)
  periodic s hs := h.periodic s (hS hs)
  mem s hs t := hK (h.mem s (hS hs) t)
  isComplexLinearMap z hz := h.isComplexLinearMap z ⟨hS hz.1, hz.2⟩
  setLIntegral_floerEnergyDensity_le :=
    (lintegral_mono_set (prod_mono hS subset_rfl)).trans
      (h.setLIntegral_floerEnergyDensity_le.trans (ENNReal.ofReal_le_ofReal hE))

/-- Being a neck over an open set `S` of heights only depends on the values on `S × ℝ`. -/
theorem congr (h : ω.IsFloerNeck H J K E S u) (hS : IsOpen S) {v : ℝ × ℝ → V}
    (huv : EqOn u v (S ×ˢ univ)) : ω.IsFloerNeck H J K E S v := by
  have hgerm (z : ℝ × ℝ) (hz : z ∈ S ×ˢ (univ : Set ℝ)) : u =ᶠ[𝓝 z] v :=
    eventuallyEq_of_mem ((hS.prod isOpen_univ).mem_nhds hz) huv
  have hs (s : ℝ) (hs : s ∈ S) (t : ℝ) : u (s, t) = v (s, t) := huv ⟨hs, mem_univ t⟩
  refine ⟨h.contDiffOn.congr huv.symm, fun s hs' t ↦ ?_, fun s hs' t ↦ hs s hs' t ▸ h.mem s hs' t,
    fun z hz ↦ ?_, ?_⟩
  · simpa [hs s hs'] using h.periodic s hs' t
  · rw [← huv hz, ← ω.perturbedFDeriv_congr_of_eventuallyEq _ _ (hgerm z hz)]
    exact h.isComplexLinearMap z hz
  · refine (setLIntegral_congr_fun (hS.measurableSet.prod measurableSet_Icc)
      fun z hz ↦ ?_).trans_le h.setLIntegral_floerEnergyDensity_le
    rw [ω.floerEnergyDensity_congr_of_eventuallyEq _ _ (hgerm z ⟨hz.1, mem_univ _⟩)]

/-- **Translates of necks are necks.** -/
theorem comp_add_right (h : ω.IsFloerNeck H J K E S u) (c : ℝ) :
    ω.IsFloerNeck H J K E ((· + c) ⁻¹' S) fun z ↦ u (z + (c, 0)) where
  contDiffOn := h.contDiffOn.comp (contDiff_id.add contDiff_const).contDiffOn
    fun _ hz ↦ ⟨hz.1, mem_univ _⟩
  periodic s hs t := by simpa using h.periodic (s + c) hs t
  mem s hs t := by simpa using h.mem (s + c) hs t
  isComplexLinearMap z hz := isComplexLinearMap_perturbedFDeriv_comp_add_right c z
    (h.isComplexLinearMap _ ⟨hz.1, mem_univ _⟩)
  setLIntegral_floerEnergyDensity_le := by
    have hpre : (· + ((c, 0) : ℝ × ℝ)) ⁻¹' (S ×ˢ Icc (0 : ℝ) 1) =
        ((· + c) ⁻¹' S) ×ˢ Icc 0 1 := by ext; simp
    have hE := ω.constSmooth.lintegral_floerEnergyDensity_comp_add_right (fun _ _ ↦ 0)
      (fun w ↦ H w.2) u (c, 0) (S ×ˢ Icc 0 1)
    simp only [floerEnergyDensity_constSmooth, hpre, Prod.snd_add, add_zero] at hE
    exact hE.trans_le h.setLIntegral_floerEnergyDensity_le

/-- The action increases along a neck over an open interval, if `H` is `C¹` and `J` is tamed by `ω`
on `K`. -/
theorem monotoneOn_hamiltonianAction [S.OrdConnected] (h : ω.IsFloerNeck H J K E S u)
    (hS : IsOpen S) (hH : ContDiff ℝ 1 (uncurry H)) (hJt : ∀ t, ∀ x ∈ K, ω.Tames (J t x)) :
    MonotoneOn (fun s ↦ ω.hamiltonianAction H (fun t ↦ u (s, t))) S :=
  ω.monotoneOn_hamiltonianAction_of_floer (J := fun z ↦ J z.2 (u z)) hS hH
    (h.contDiffOn_nat 2) h.periodic (fun z hz ↦ hJt _ _ (h.mem z.1 hz.1 z.2))
    fun z hz ↦ h.isComplexLinearMap z ⟨hz.1, mem_univ _⟩

/-- A neck over an interval takes every action between those of two of its loops. -/
theorem exists_hamiltonianAction_eq [hSc : S.OrdConnected] (h : ω.IsFloerNeck H J K E S u)
    (hH : Continuous (uncurry H)) {s s' c : ℝ} (hs : s ∈ S) (hs' : s' ∈ S)
    (hsc : ω.hamiltonianAction H (fun t ↦ u (s, t)) ≤ c)
    (hcs' : c ≤ ω.hamiltonianAction H (fun t ↦ u (s', t))) :
    ∃ σ ∈ S, ω.hamiltonianAction H (fun t ↦ u (σ, t)) = c := by
  -- A smooth step from `s` to `s'` makes the neck a map on the plane.
  set γ : ℝ → ℝ := fun r ↦ s + Real.smoothTransition r * (s' - s)
  have hγS (r : ℝ) : γ r ∈ S := hSc.uIcc_subset hs hs' (by
    rw [← segment_eq_uIcc]
    exact ⟨1 - Real.smoothTransition r, Real.smoothTransition r,
      sub_nonneg.2 (Real.smoothTransition.le_one r), Real.smoothTransition.nonneg r, by ring,
      by simp only [γ, smul_eq_mul]; ring⟩)
  have hγ : ContDiff ℝ 1 fun z : ℝ × ℝ ↦ (γ z.1, z.2) :=
    (contDiff_const.add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      contDiff_const)).prodMk contDiff_snd
  have hcont : Continuous fun r ↦ ω.hamiltonianAction H (fun t ↦ u (γ r, t)) :=
    ω.continuous_hamiltonianAction_slice hH (u := fun z ↦ u (γ z.1, z.2))
      (contDiffOn_univ.1 ((h.contDiffOn_nat 1).comp hγ.contDiffOn fun z _ ↦
        ⟨hγS z.1, mem_univ _⟩))
  obtain ⟨r, hr⟩ := mem_range_of_exists_le_of_exists_ge hcont
    ⟨0, by simpa [γ] using hsc⟩ ⟨1, by simpa [γ] using hcs'⟩
  exact ⟨γ r, hγS r, hr⟩

end IsFloerNeck

end TauCeti.SymplecticForm
