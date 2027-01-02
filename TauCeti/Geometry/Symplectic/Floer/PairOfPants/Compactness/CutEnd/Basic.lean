/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Asymptotic
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Orbit
import TauCeti.Geometry.Symplectic.Floer.Manifold.Regularity
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Pullback

/-!
# Floer solutions on a pair of pants below a height of one end

On the pair of pants `S = ℂ ∖ {0, 1}`, in the real coordinates `ℝ × ℝ ≃ ℂ`, let `K` be a smooth
perturbation which is `H_r(t) dt` beyond a height `T₀` on every end `r`, and let `J(z, x)` be smooth
almost complex structures on a symplectic vector space `V`, which beyond `T₀` on the end `r`, read
in the positive end chart `φ'_r` (`TauCeti.Floer.positiveEndChart`), are `J_r(t, x)`.

This file defines the solutions of the Floer equation on the part of `S` below some height `a` of
one end `p` (`TauCeti.SymplecticForm.IsFloerPairOfPantsBelow`). In the chart `φ'_p` such a solution
is a Floer neck over the heights between `T₀` and `a`, and in the chart of every other end along
which it converges it is a Floer half-cylinder. A Floer pair of pants on all of `S` is a solution
below every height
(`TauCeti.SymplecticForm.IsFloerPairOfPantsBelow.of_mem_floerPairsOfPants`), so its ends are
described by the same results. Limits of solutions as the height of the cut tends to infinity are in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.CutEnd`.

## Main definitions

* `TauCeti.SymplecticForm.IsFloerPairOfPantsBelow`: solutions of the Floer equation on the part of
  the pair of pants below a height of one end.

## Main results

In the namespace `TauCeti.SymplecticForm.IsFloerPairOfPantsBelow`:

* `congr`: being a solution only depends on the values on the part of `S` below the height.
* `contDiffOn`: the solutions are of class `C^ℓ` for structures of class `C^ℓ` and a perturbation of
  class `C^{ℓ + 1}`.
* `isFloerNeck_comp_positiveEndChart` and `isFloerHalfCylinder_comp_positiveEndChart`: the ends are
  Floer necks and half-cylinders.
* `tendsto_comp_positiveEndChart_and_tendsto_hamiltonianAction`: under locally uniform `C¹`
  convergence, the loops converge along the ends, also in action.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on solutions on surfaces with long necks.
-/

public section

open Filter Set Function Topology MeasureTheory TauCeti.ThricePuncturedSphere TauCeti.Floer

namespace TauCeti.SymplecticForm

/-- `ω.IsFloerPairOfPantsBelow K J B E p a u` says that on the part of the pair of pants
`S = ℂ ∖ {0, 1}` below the height `a` of the end `p`, the map `u` is a `C¹` solution of the Floer
equation `(du - X_K)^{0,1} = 0` for the almost complex structures `J(z, u)`, with values in `B` and
energy at most `E`. Nothing is asked of `u` elsewhere
(`TauCeti.SymplecticForm.IsFloerPairOfPantsBelow.congr`), and no convergence is asked along the two
other ends, which lie entirely in this part of `S` if `a > 0`. -/
structure IsFloerPairOfPantsBelow {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (ω : SymplecticForm V) (K : ℂ → V → ℂ →L[ℝ] ℝ)
    (J : ℝ × ℝ → V → AlmostComplexStructure V) (B : Set V) (E : ℝ) (p : Puncture) (a : ℝ)
    (u : ℝ × ℝ → V) : Prop where
  /-- The solution is `C¹`. -/
  contDiffOn_one : ContDiffOn ℝ 1 u
    (thricePuncturedSphereReal ∩ (fun z ↦ (positiveEndCoord p z).1) ⁻¹' Iio a)
  /-- The solution takes values in `B`. -/
  mapsTo : MapsTo u (thricePuncturedSphereReal ∩ (fun z ↦ (positiveEndCoord p z).1) ⁻¹' Iio a) B
  /-- The solution solves the Floer equation. -/
  isComplexLinearMap : ∀ z ∈ thricePuncturedSphereReal ∩
      (fun z ↦ (positiveEndCoord p z).1) ⁻¹' Iio a,
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
      (ω.perturbedFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z : ℝ × ℝ →ₗ[ℝ] V)
  /-- The solution has energy at most `E`. -/
  setLIntegral_floerEnergyDensity_le : ∫⁻ z in thricePuncturedSphereReal ∩
      (fun z ↦ (positiveEndCoord p z).1) ⁻¹' Iio a, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z) ≤ ENNReal.ofReal E

namespace IsFloerPairOfPantsBelow

section NormedSpace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {K : ℂ → V → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → V → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → V → AlmostComplexStructure V} {B : Set V} {E a : ℝ} {p r : Puncture}
  {u : ℝ × ℝ → V}

/-- A solution below the height `a` is one below every smaller height, with values in every larger
set and with every larger energy bound. -/
theorem mono (h : ω.IsFloerPairOfPantsBelow K J B E p a u) {B' : Set V} {E' a' : ℝ} (hB : B ⊆ B')
    (hE : E ≤ E') (ha : a' ≤ a) : ω.IsFloerPairOfPantsBelow K J B' E' p a' u := by
  have hU : thricePuncturedSphereReal ∩ (fun z ↦ (positiveEndCoord p z).1) ⁻¹' Iio a' ⊆
      thricePuncturedSphereReal ∩ (fun z ↦ (positiveEndCoord p z).1) ⁻¹' Iio a :=
    inter_subset_inter_right _ (preimage_mono (Iio_subset_Iio ha))
  exact ⟨h.contDiffOn_one.mono hU, (h.mapsTo.mono_left hU).mono_right hB,
    fun z hz ↦ h.isComplexLinearMap z (hU hz), (lintegral_mono_set hU).trans
      (h.setLIntegral_floerEnergyDensity_le.trans (ENNReal.ofReal_le_ofReal hE))⟩

/-- **A solution below a height is a map on the part of `S` below it.** A map which agrees there
with a solution is a solution. -/
theorem congr (h : ω.IsFloerPairOfPantsBelow K J B E p a u) {v : ℝ × ℝ → V}
    (huv : EqOn u v
      (thricePuncturedSphereReal ∩ (fun z ↦ (positiveEndCoord p z).1) ⁻¹' Iio a)) :
    ω.IsFloerPairOfPantsBelow K J B E p a v := by
  have hO := isOpen_fst_positiveEndCoord_lt p a
  have hgerm {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal ∩
      (fun z ↦ (positiveEndCoord p z).1) ⁻¹' Iio a) : u =ᶠ[𝓝 z] v :=
    eventuallyEq_of_mem (hO.mem_nhds hz) huv
  refine ⟨h.contDiffOn_one.congr huv.symm, h.mapsTo.congr huv, fun z hz ↦ ?_, ?_⟩
  · rw [← huv hz, ← ω.perturbedFDeriv_congr_of_eventuallyEq _ _ (hgerm hz)]
    exact h.isComplexLinearMap z hz
  · refine (setLIntegral_congr_fun hO.measurableSet fun z hz ↦ ?_).trans_le
      h.setLIntegral_floerEnergyDensity_le
    rw [ω.floerEnergyDensity_congr_of_eventuallyEq _ _ (hgerm hz)]

/-- **Elliptic regularity.** If `J(z, x)` is of class `C^ℓ` and the perturbation of class
`C^{ℓ + 1}` on `S × V`, `ℓ ≤ ∞`, then a solution below a height is of class `C^ℓ` there. -/
theorem contDiffOn {ℓ : ℕ∞}
    (hKs : ContDiffOn ℝ (ℓ + 1) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (thricePuncturedSphereReal ×ˢ univ))
    (hKt : ContDiffOn ℝ (ℓ + 1)
      (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ : ContDiffOn ℝ ℓ
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    (h : ω.IsFloerPairOfPantsBelow K J B E p a u) :
    ContDiffOn ℝ ℓ u
      (thricePuncturedSphereReal ∩ (fun z ↦ (positiveEndCoord p z).1) ⁻¹' Iio a) := by
  have hU : (thricePuncturedSphereReal ∩ (fun z ↦ (positiveEndCoord p z).1) ⁻¹' Iio a) ×ˢ
      (univ : Set V) ⊆ thricePuncturedSphereReal ×ˢ univ := prod_mono inter_subset_left subset_rfl
  have hO := isOpen_fst_positiveEndCoord_lt p a
  exact ω.contDiffOn_of_isComplexLinearMap_perturbedFDeriv hO (hO.prod isOpen_univ) (hJ.mono hU)
    (hKs.mono hU) (hKt.mono hU) (fun _ hz ↦ ⟨hz, mem_univ _⟩) h.contDiffOn_one h.isComplexLinearMap

/-- The part of the end `r` over a set `I` of positive heights lies below the height `a > 0` of the
end `p`, if `r ≠ p` or the heights in `I` are less than `a`. -/
private theorem positiveEndChart_mem {I : Set ℝ} (ha : 0 < a) (hI₀ : I ⊆ Ioi 0)
    (hIa : r = p → I ⊆ Iio a) {ζ : ℝ × ℝ} (hζ : ζ.1 ∈ I) :
    positiveEndChart r ζ ∈
      thricePuncturedSphereReal ∩ (fun z ↦ (positiveEndCoord p z).1) ⁻¹' Iio a := by
  refine ⟨positiveEndChart_mem_thricePuncturedSphereReal (hI₀ hζ), ?_⟩
  rw [mem_preimage, mem_Iio]
  rcases eq_or_ne r p with rfl | hr
  · rw [fst_positiveEndCoord_positiveEndChart]
    exact hIa rfl hζ
  · exact (positiveEndChart_mem_and_fst_positiveEndCoord_nonpos hr (hI₀ hζ)).2.trans_lt ha

/-- **The loops of solutions converge along the ends.** Let `u_n` be solutions below heights
`a_n → ∞` of the end `p`, which converge in `C¹`, locally uniformly on `S`, to a `C¹` map `v`. Then
at every height `s > 0` of every end `r`, including `p`, the loops `u_n(φ'_r(s, ·))` converge to
`v(φ'_r(s, ·))`, at `t = 0` and in action, for every continuous Hamiltonian. -/
theorem tendsto_comp_positiveEndChart_and_tendsto_hamiltonianAction {a : ℕ → ℝ}
    {u : ℕ → ℝ × ℝ → V} {v : ℝ × ℝ → V}
    (hu : ∀ n, ω.IsFloerPairOfPantsBelow K J B E p (a n) (u n)) (ha : Tendsto a atTop atTop)
    (hv : ContDiffOn ℝ 1 v thricePuncturedSphereReal)
    (huv : TendstoLocallyUniformlyOn u v atTop thricePuncturedSphereReal)
    (hduv : TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (u n)) (fderiv ℝ v) atTop
      thricePuncturedSphereReal) {G : ℝ → V → ℝ} (hG : Continuous (uncurry G)) (r : Puncture)
    {s : ℝ} (hs : 0 < s) :
    Tendsto (fun n ↦ (u n ∘ positiveEndChart r) (s, 0)) atTop
        (𝓝 ((v ∘ positiveEndChart r) (s, 0))) ∧
      Tendsto (fun n ↦ ω.hamiltonianAction G (fun t ↦ (u n ∘ positiveEndChart r) (s, t))) atTop
        (𝓝 (ω.hamiltonianAction G (fun t ↦ (v ∘ positiveEndChart r) (s, t)))) := by
  have hU : thricePuncturedSphereReal ∩ (fun z ↦ (positiveEndCoord p z).1) ⁻¹' Iio (s + 1) ⊆
      thricePuncturedSphereReal := inter_subset_left
  exact ω.tendsto_comp_and_tendsto_hamiltonianAction_of_tendstoLocallyUniformlyOn hG
    (isOpen_fst_positiveEndCoord_lt p (s + 1)) (hv.mono hU)
    ((ha.eventually_ge_atTop (s + 1)).mono fun n hn ↦
      ((hu n).mono subset_rfl le_rfl hn).contDiffOn_one) (huv.mono hU) (hduv.mono hU)
    (O := Ioo 0 (s + 1) ×ˢ univ) (isOpen_Ioo.prod isOpen_univ)
    (contDiff_positiveEndChart r 1).contDiffOn
    (fun ζ hζ ↦ positiveEndChart_mem (by linarith) Ioo_subset_Ioi_self
      (fun _ ↦ Ioo_subset_Iio_self) hζ.1) fun t _ ↦ ⟨⟨hs, by linarith⟩, mem_univ t⟩

section Smooth

variable
  (hKs : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
    (thricePuncturedSphereReal ×ˢ univ))
  (hKt : ContDiffOn ℝ (⊤ : ℕ∞)
    (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
    (thricePuncturedSphereReal ×ˢ univ))
  (hJ : ContDiffOn ℝ (⊤ : ℕ∞)
    (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (thricePuncturedSphereReal ×ˢ univ))
include hKs hKt hJ

/-- **The ends of a solution are Floer necks.** Let `K` and `J` be smooth on `S × V`, for
`S = ℂ ∖ {0, 1}`. Let `K` be `H_r(t) dt` beyond the height `T₀` of the end `r`, for `H_r` of period
one, and let `J` be `J_r(t, x)` there, in the positive end chart `φ'_r`. Let `u` be a solution below
the height `a > 0` of the end `p`, and let `I` be an open set of positive heights beyond `T₀`, which
for `r = p` are less than `a`. Then `u ∘ φ'_r` is a Floer neck over `I` for the end Hamiltonian
`H'_r` and the structures `J_r`. -/
theorem isFloerNeck_comp_positiveEndChart (h : ω.IsFloerPairOfPantsBelow K J B E p a u)
    (hKH : ∀ w x, T₀ ≤ r.endSign * (r.endCoord w).re →
      K w x = H r (r.endCoord w).im x • r.endAngularForm w)
    (hH : Periodic (H r) 1) {Je : ℝ → V → AlmostComplexStructure V}
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart r ζ) = Je ζ.2) (ha : 0 < a) {I : Set ℝ}
    (hI : IsOpen I) (hI₀ : I ⊆ Ioi (max T₀ 0)) (hIa : r = p → I ⊆ Iio a) :
    ω.IsFloerNeck (positiveEndHamiltonian H r) Je B E I (u ∘ positiveEndChart r) := by
  have hmem {ζ : ℝ × ℝ} (hζ : ζ.1 ∈ I) := positiveEndChart_mem ha
    (hI₀.trans (Ioi_subset_Ioi (le_max_right _ _))) hIa hζ
  have hT {s : ℝ} (hs : s ∈ I) : T₀ ≤ s := (le_max_left _ _).trans (le_of_lt (hI₀ hs))
  have hHs : ContDiff ℝ 1 (uncurry (H r)) :=
    contDiff_uncurry_of_forall_eq_smul_endAngularForm hKH hH (hKs.of_le (by simp))
      (hKt.of_le (by simp))
  have hHd (t : ℝ) : Differentiable ℝ (H r t) :=
    (hHs.differentiable (by simp)).comp (differentiable_const t |>.prodMk differentiable_id)
  have hd {ζ : ℝ × ℝ} (hζ : ζ.1 ∈ I) : DifferentiableAt ℝ u (positiveEndChart r ζ) :=
    (h.contDiffOn_one.differentiableOn one_ne_zero).differentiableAt
      ((isOpen_fst_positiveEndCoord_lt p a).mem_nhds (hmem hζ))
  refine ⟨(contDiffOn (hKs.of_le (by simp)) (hKt.of_le (by simp)) hJ h).comp
      (contDiff_positiveEndChart r _).contDiffOn fun ζ hζ ↦ hmem hζ.1,
    fun s _ t ↦ by simp only [comp_apply, positiveEndChart_add_one],
    fun s hs t ↦ h.mapsTo (hmem (ζ := (s, t)) hs), fun ζ hζ ↦ ?_, ?_⟩
  · rw [← hJeq ζ (hT hζ.1)]
    exact isComplexLinearMap_perturbedFDeriv_comp_positiveEndChart hKH hH hHd (hT hζ.1) (hd hζ.1)
      (h.isComplexLinearMap _ (hmem hζ.1))
  · -- The closed band differs from the half-open one by a null set.
    have hae : (I ×ˢ Icc (0 : ℝ) 1 : Set (ℝ × ℝ)) =ᵐ[volume] I ×ˢ Ico 0 1 := by
      rw [Measure.volume_eq_prod]
      exact Measure.set_prod_ae_eq Filter.EventuallyEqSet.rfl Ico_ae_eq_Icc.symm
    rw [setLIntegral_congr hae]
    refine le_trans ?_ h.setLIntegral_floerEnergyDensity_le
    simpa only [floerEnergyDensity_constSmooth] using
      SmoothTwoForm.setLIntegral_floerEnergyDensity_comp_positiveEndChart_le_of_subset_of_isOpen
        (ω := ω.constSmooth) r hKH hH (fun t ↦ (hHd t).mdifferentiable)
        (isOpen_fst_positiveEndCoord_lt p a)
        (h.contDiffOn_one.differentiableOn one_ne_zero).mdifferentiableOn (le_max_left _ _)
        (s := I ×ˢ Ico 0 1) (fun ζ hζ ↦ hmem hζ.1) (hI.measurableSet.prod measurableSet_Ico)
        (t₀ := 0) (by rw [zero_add]; exact prod_mono hI₀ subset_rfl)

/-- **The uncut ends of a solution are Floer half-cylinders.** Let the data be as in
`TauCeti.SymplecticForm.IsFloerPairOfPantsBelow.isFloerNeck_comp_positiveEndChart`, and let `u` be a
solution below the height `a > 0` of the end `p`, whose loops along the end `r ≠ p` converge
uniformly to a loop `x`. Then `u ∘ φ'_r` is a Floer half-cylinder with the end `x`. -/
theorem isFloerHalfCylinder_comp_positiveEndChart (h : ω.IsFloerPairOfPantsBelow K J B E p a u)
    (hKH : ∀ w x, T₀ ≤ r.endSign * (r.endCoord w).re →
      K w x = H r (r.endCoord w).im x • r.endAngularForm w)
    (hH : Periodic (H r) 1) {Je : ℝ → V → AlmostComplexStructure V}
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart r ζ) = Je ζ.2) (ha : 0 < a) (hr : r ≠ p)
    {x : ℝ → V} (hux : TendstoUniformly (fun s t ↦ (u ∘ positiveEndChart r) (s, t)) x atTop) :
    ω.IsFloerHalfCylinder (positiveEndHamiltonian H r) Je B E (max T₀ 0) x
      (u ∘ positiveEndChart r) :=
  ⟨h.isFloerNeck_comp_positiveEndChart hKs hKt hJ hKH hH hJeq ha isOpen_Ioi subset_rfl
    fun h ↦ (hr h).elim, hux⟩

end Smooth

end NormedSpace

end IsFloerPairOfPantsBelow

end TauCeti.SymplecticForm
