/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Product.Basic
import TauCeti.Geometry.Symplectic.Floer.Compactness.NoBubbling.Exhaustion
import TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Chain
import TauCeti.Geometry.Symplectic.Floer.Manifold.Regularity
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Convergence
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Pullback

/-!
# Floer pairs of pants with one end cut at a finite height

On the pair of pants `S = ℂ ∖ {0, 1}`, in the real coordinates `ℝ × ℝ ≃ ℂ`, let `K` be a smooth
perturbation which is `H_r(t) dt` beyond a height `T₀` on every end `r`, and let `J(z, x)` be smooth
almost complex structures on a symplectic vector space `V`, which beyond `T₀` on the end `r`, read
in the positive end chart `φ'_r` (`TauCeti.Floer.positiveEndChart`), are `J_r(t, x)`.

When a surface is glued from `S` and another surface along a neck attached to the end `p`, a
solution of the Floer equation on the glued surface restricts to a solution on the part of `S` below
some height `a` of the end `p` (`TauCeti.SymplecticForm.IsFloerPairOfPantsBelow`), and `a → ∞` as
the neck gets long. This file studies such solutions, with values in a compact set `B` on which `J`
is tamed by `ω`.

* **Necks and ends.** In the chart `φ'_p` the solution is a Floer neck over the heights between
  `T₀` and `a`, and in the chart of every other end `r` it is a Floer half-cylinder
  (`TauCeti.SymplecticForm.IsFloerPairOfPantsBelow.isFloerNeck_comp_positiveEndChart`).
* **Limits.** Let `a_n → ∞`, and let `u_n` be solutions below the heights `a_n`, of energy at most
  `E`. A subsequence converges in `C¹`, locally uniformly on `S`, to a Floer pair of pants `v` on
  all of `S`. No energy concentrates at a point: `ω` is exact on `V`, so there are no nonconstant
  holomorphic spheres in `B`. If the one-periodic orbits of the end Hamiltonians in `B` are
  nondegenerate, then `v` converges to such an orbit along every end, including `p`.
* **Breaking.** If the `u_n` all converge to the orbit `x` along an end `r ≠ p`, and `v` converges
  to `y`, then `y` and `x` are joined by a finite chain of connecting trajectories in `B`, along
  each of which the action increases strictly.

## Main definitions

* `TauCeti.SymplecticForm.IsFloerPairOfPantsBelow`: solutions of the Floer equation on the part of
  the pair of pants below a height of one end.

## Main results

In the namespace `TauCeti.SymplecticForm.IsFloerPairOfPantsBelow`:

* `isFloerNeck_comp_positiveEndChart` and `isFloerHalfCylinder_comp_positiveEndChart`: the ends are
  Floer necks and half-cylinders.
* `exists_subseq_tendstoLocallyUniformlyOn_fderiv`: compactness as the height of the cut tends to
  infinity.
* `reflTransGen_isActionIncreasingConnection`: the trajectories broken off at the other ends.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the compactness of solutions on surfaces with long necks.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6
  (compactness on a noncompact domain, through an exhaustion).
-/

public section

open Filter Set Function Topology MeasureTheory TauCeti.ThricePuncturedSphere TauCeti.Floer
open scoped NNReal Manifold

namespace TauCeti.SymplecticForm

/-- `ω.IsFloerPairOfPantsBelow K J B E p a u` says that on the part of the pair of pants
`S = ℂ ∖ {0, 1}` below the height `a` of the end `p`, the map `u` is a `C¹` solution of the Floer
equation `(du - X_K)^{0,1} = 0` for the almost complex structures `J(z, u)`, with values in `B` and
energy at most `E`. Nothing is asked of `u` elsewhere, and no convergence is asked along the two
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

/-- A Floer pair of pants restricts to a solution below every height of every end. -/
theorem of_mem_floerPairsOfPants {b : Puncture → ℝ} (hu : u ∈ ω.floerPairsOfPants K J H B E b)
    (p : Puncture) (a : ℝ) : ω.IsFloerPairOfPantsBelow K J B E p a u where
  contDiffOn_one := (contDiffOn_one_of_mem_floerPairsOfPants hu).mono inter_subset_left
  mapsTo := (mapsTo_of_mem_floerPairsOfPants hu).mono_left inter_subset_left
  isComplexLinearMap _ hz := isComplexLinearMap_of_mem_floerPairsOfPants hu hz.1
  setLIntegral_floerEnergyDensity_le := (lintegral_mono_set inter_subset_left).trans
    (setLIntegral_floerEnergyDensity_le_of_mem_floerPairsOfPants hu)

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

/-- **Elliptic regularity.** For smooth data a solution below a height is smooth there. -/
theorem contDiffOn (h : ω.IsFloerPairOfPantsBelow K J B E p a u) :
    ContDiffOn ℝ (⊤ : ℕ∞) u
      (thricePuncturedSphereReal ∩ (fun z ↦ (positiveEndCoord p z).1) ⁻¹' Iio a) := by
  have hU : (thricePuncturedSphereReal ∩ (fun z ↦ (positiveEndCoord p z).1) ⁻¹' Iio a) ×ˢ
      (univ : Set V) ⊆ thricePuncturedSphereReal ×ˢ univ := prod_mono inter_subset_left subset_rfl
  have hO := isOpen_fst_positiveEndCoord_lt p a
  exact ω.contDiffOn_of_isComplexLinearMap_perturbedFDeriv hO (hO.prod isOpen_univ) (hJ.mono hU)
    (hKs.mono hU) (hKt.mono hU) (fun _ hz ↦ ⟨hz, mem_univ _⟩) h.contDiffOn_one h.isComplexLinearMap

/-- **The ends of a solution are Floer necks.** Let `K` be `H_r(t) dt` beyond the height `T₀` of the
end `r`, for `H_r` of period one, and let `J` be `J_r(t, x)` there, in the positive end chart
`φ'_r`. Let `u` be a solution below the height `a > 0` of the end `p`, and let `I` be an open set of
positive heights beyond `T₀`, which for `r = p` are less than `a`. Then `u ∘ φ'_r` is a Floer neck
over `I` for the end Hamiltonian `H'_r` and the structures `J_r`. -/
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
  refine ⟨(h.contDiffOn hKs hKt hJ).comp (contDiff_positiveEndChart r _).contDiffOn
      fun ζ hζ ↦ hmem hζ.1, fun s _ t ↦ by simp only [comp_apply, positiveEndChart_add_one],
    fun s hs t ↦ h.mapsTo (hmem (ζ := (s, t)) hs), fun ζ hζ ↦ ?_, ?_⟩
  · rw [← hJeq ζ (hT hζ.1)]
    exact isComplexLinearMap_perturbedFDeriv_comp_positiveEndChart hKH hH hHd (hT hζ.1) (hd hζ.1)
      (h.isComplexLinearMap _ (hmem hζ.1))
  · -- The closed band differs from the half-open one, where the chart is injective, by a null set.
    have hae : (I ×ˢ Icc (0 : ℝ) 1 : Set (ℝ × ℝ)) =ᵐ[volume] I ×ˢ Ico 0 1 := by
      rw [Measure.volume_eq_prod]
      exact Measure.set_prod_ae_eq Filter.EventuallyEqSet.rfl Ico_ae_eq_Icc.symm
    rw [setLIntegral_congr hae, ← lintegral_ofReal_image_eq_lintegral_ofReal_of_eq_abs_det_mul
      (hI.measurableSet.prod measurableSet_Ico)
      ((injOn_positiveEndChart r 0).mono (prod_mono (subset_univ _) (by rw [zero_add])))
      (fun ζ _ ↦ (contDiff_positiveEndChart r 1).differentiable one_ne_zero ζ) fun ζ hζ ↦ ?_]
    · refine (lintegral_mono_set ?_).trans h.setLIntegral_floerEnergyDensity_le
      rintro _ ⟨ζ, hζ, rfl⟩
      exact hmem hζ.1
    · rw [abs_of_pos (det_fderiv_positiveEndChart_pos r ζ)]
      simpa only [floerEnergyDensity_constSmooth] using
        SmoothTwoForm.floerEnergyDensity_comp_positiveEndChart (ω := ω.constSmooth) hKH hH
          (fun t ↦ (hHd t).mdifferentiable) (hT hζ.1) (hd hζ.1).mdifferentiableAt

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

section Limits

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {K : ℂ → V → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → V → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → V → AlmostComplexStructure V} {B : Set V} {E : ℝ} {p r : Puncture}
  {a : ℕ → ℝ} {u : ℕ → ℝ × ℝ → V} {v : ℝ × ℝ → V}

/-- **The loops of solutions converge along the ends.** Let `u_n` be solutions below heights
`a_n → ∞` of the end `p`, which converge in `C¹`, locally uniformly on `S`, to a `C¹` map `v`. Then
at every height `s > 0` of every end `r`, including `p`, the loops `u_n(φ'_r(s, ·))` converge to
`v(φ'_r(s, ·))`, at `t = 0` and in action, for every continuous Hamiltonian. -/
theorem tendsto_comp_positiveEndChart_and_tendsto_hamiltonianAction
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

variable
  (hKs : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
    (thricePuncturedSphereReal ×ˢ univ))
  (hKt : ContDiffOn ℝ (⊤ : ℕ∞)
    (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
    (thricePuncturedSphereReal ×ˢ univ))
  (hJ : ContDiffOn ℝ (⊤ : ℕ∞)
    (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (thricePuncturedSphereReal ×ˢ univ))
  (hB : IsCompact B)
include hKs hKt hJ hB

/-- **Compactness of solutions with an end cut higher and higher.** Let the data `(K, J)` be smooth
on `S × V`, for `S = ℂ ∖ {0, 1}`, with `J(z, x)` tamed by `ω` for `z ∈ S` and `x` in the compact set
`B`. Let `K` be `H_r(t) dt` beyond the height `T₀` of every end `r`, for `H_r` of period one, and
let `J` be `J_r(t, x)` there, in the positive end chart. Suppose that the suspended Hamiltonian
vector fields of the end Hamiltonians `H'_r` are globally Lipschitz, and that their one-periodic
orbits in `B` are nondegenerate.

Let `u_n` be solutions in `B` below the height `a_n` of the end `p`, of energy at most `E`, with
`a_n → ∞`. Then a subsequence converges in `C¹`, locally uniformly on `S`, to a smooth solution `v`
on `S`, with values in `B` and energy at most `E`, which converges along every end to a one-periodic
orbit in `B`, uniformly and in action. -/
theorem exists_subseq_tendstoLocallyUniformlyOn_fderiv
    (hKH : ∀ r w x, T₀ ≤ r.endSign * (r.endCoord w).re →
      K w x = H r (r.endCoord w).im x • r.endAngularForm w)
    (hH : ∀ r, Periodic (H r) 1)
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x ∈ B, ω.Tames (J z x))
    {Je : Puncture → ℝ → V → AlmostComplexStructure V}
    (hJeq : ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart r ζ) = Je r ζ.2)
    {L : Puncture → ℝ≥0} (hL : ∀ r, LipschitzWith (L r)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H r)))
    (hnd : ∀ r, ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y t)) t) →
      (∀ t, y t ∈ B) → IsNondegenerateFixedPt 𝓘(ℝ, V)
        (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H r) (hL r) 0 1) (y 0))
    (hu : ∀ n, ω.IsFloerPairOfPantsBelow K J B E p (a n) (u n)) (ha : Tendsto a atTop atTop) :
    ∃ (φ : ℕ → ℕ) (y : ∀ r, ω.periodicOrbitsIn (H r) B) (v : ℝ × ℝ → V), StrictMono φ ∧
      v ∈ ω.floerPairsOfPantsWithEnds K J positiveEndChart y ∧
      ContDiffOn ℝ (⊤ : ℕ∞) v thricePuncturedSphereReal ∧
      ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) v z) ≤ ENNReal.ofReal E ∧
      TendstoLocallyUniformlyOn (fun n ↦ u (φ n)) v atTop thricePuncturedSphereReal ∧
      TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (u (φ n))) (fderiv ℝ v) atTop
        thricePuncturedSphereReal := by
  set U : ℕ → Set (ℝ × ℝ) := fun j ↦
    thricePuncturedSphereReal ∩ (fun z ↦ (positiveEndCoord p z).1) ⁻¹' Iio j
  have hU : ⋃ j, U j = thricePuncturedSphereReal := by
    refine subset_antisymm (iUnion_subset fun _ ↦ inter_subset_left) fun z hz ↦ ?_
    obtain ⟨j, hj⟩ := exists_nat_gt (positiveEndCoord p z).1
    exact mem_iUnion.2 ⟨j, hz, hj⟩
  have hmono : Monotone U := fun i j hij ↦
    inter_subset_inter_right _ (preimage_mono (Iio_subset_Iio (mod_cast hij)))
  have hev (j : ℕ) : ∀ᶠ n in atTop, ω.IsFloerPairOfPantsBelow K J B E p j (u n) :=
    (ha.eventually_ge_atTop j).mono fun n hn ↦ (hu n).mono subset_rfl le_rfl hn
  obtain ⟨φ, v, hφ, hv, hvB, hvfl, hvE, hconv, hdconv⟩ :=
    ω.exists_subseq_tendstoLocallyUniformlyOn_fderiv_iUnion (U := U) (J := J)
      (Ks := fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (Kt := fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
      (fun j ↦ isOpen_fst_positiveEndCoord_lt p j) hmono hB (hU ▸ hKs) (hU ▸ hKt) (hU ▸ hJ)
      (hU ▸ hJt) (fun j ↦ (hev j).mono fun n h ↦ h.contDiffOn_one)
      (fun j ↦ (hev j).mono fun n h ↦ h.mapsTo)
      (fun j ↦ (hev j).mono fun n h ↦ h.isComplexLinearMap) (E := fun _ ↦ E)
      fun j ↦ (hev j).mono fun n h ↦ h.setLIntegral_floerEnergyDensity_le
  have hvE := hvE _ subset_rfl (hU ▸ isOpen_thricePuncturedSphereReal.measurableSet)
    (ENNReal.ofReal E) fun j ↦ (hev j).mono fun n h ↦
      (lintegral_mono_set inter_subset_right).trans h.setLIntegral_floerEnergyDensity_le
  rw [hU] at hv hvB hvfl hvE hconv hdconv
  -- The limit has finite energy, so it converges along its ends.
  choose y hyp hy hyB hvy hAy using fun r ↦
    (exists_tendstoUniformly_comp_positiveEndChart_and_norm_fderiv_le (hKH r) (hH r)
      (contDiff_uncurry_of_forall_eq_smul_endAngularForm (hKH r) (hH r) (hKs.of_le (by simp))
        (hKt.of_le (by simp))) isOpen_univ
      (contDiff_toContinuousLinearMap_of_forall_positiveEndChart_eq (n := 2)
        (hJ.of_le (by simp)) (hJeq r)).contDiffOn hB (subset_univ _)
      (forall_apply_of_forall_positiveEndChart_eq ω.Tames hJt (hJeq r)) (hJeq r) (hL r) (hnd r)
      (hv.of_le (by simp)) hvB hvfl (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hvE)).1
  let y' (r : Puncture) : ω.periodicOrbitsIn (H r) B :=
    (positiveEndOrbitEquiv r).symm ⟨y r, mem_periodicOrbitsIn.2 ⟨hyp r, hy r, hyB r⟩⟩
  have hy' (r : Puncture) : (fun t ↦ (y' r).val (r.endSign * t)) = y r := by
    rw [← coe_positiveEndOrbitEquiv_apply, Equiv.apply_symm_apply]
  refine ⟨φ, y', v, hφ, mem_floerPairsOfPantsWithEnds.2 ⟨hv.of_le (by simp), hvB, hvfl,
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hvE, fun r ↦ ?_⟩, hv, hvE, hconv, hdconv⟩
  rw [hy' r]
  exact ⟨hAy r, hvy r⟩

/-- **Breaking at the uncut ends.** Let the data `(K, J)`, with the end Hamiltonian `H'_r` and the
structures `J_r` at an end `r ≠ p`, be as in
`TauCeti.SymplecticForm.IsFloerPairOfPantsBelow.exists_subseq_tendstoLocallyUniformlyOn_fderiv`, and
let `u_n` be solutions below heights `a_n → ∞` of the end `p`, of energy at most `E`, whose loops
along `r` all converge uniformly to the same loop `x`. Suppose that they converge in `C¹`, locally
uniformly on `S`, to a Floer pair of pants `v` with the ends `y`. Then the end `y_r` of `v`, read in
the positive end chart, and `x` are joined by a finite, possibly empty, chain of connecting
trajectories in `B` for `(H'_r, J_r)`, along each of which the action increases strictly. -/
theorem reflTransGen_isActionIncreasingConnection
    (hKH : ∀ w x, T₀ ≤ r.endSign * (r.endCoord w).re →
      K w x = H r (r.endCoord w).im x • r.endAngularForm w)
    (hH : Periodic (H r) 1) {Je : ℝ → V → AlmostComplexStructure V}
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x ∈ B, ω.Tames (J z x))
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart r ζ) = Je ζ.2)
    {L : ℝ≥0}
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H r)))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y t)) t) →
      (∀ t, y t ∈ B) → IsNondegenerateFixedPt 𝓘(ℝ, V)
        (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H r) hL 0 1) (y 0))
    (hu : ∀ n, ω.IsFloerPairOfPantsBelow K J B E p (a n) (u n)) (ha : Tendsto a atTop atTop)
    (hr : r ≠ p) {y : ∀ r, ω.periodicOrbitsIn (H r) B}
    (hv : v ∈ ω.floerPairsOfPantsWithEnds K J positiveEndChart y)
    (huv : TendstoLocallyUniformlyOn u v atTop thricePuncturedSphereReal)
    (hduv : TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (u n)) (fderiv ℝ v) atTop
      thricePuncturedSphereReal) {x : ℝ → V}
    (hux : ∀ n, TendstoUniformly (fun s t ↦ (u n ∘ positiveEndChart r) (s, t)) x atTop) :
    Relation.ReflTransGen (ω.IsActionIncreasingConnection (positiveEndHamiltonian H r) Je B)
      (fun t ↦ (y r).val (r.endSign * t)) x := by
  obtain ⟨hv, -, -, -, hvy⟩ := mem_floerPairsOfPantsWithEnds.1 hv
  replace hvy := hvy r
  rw [← coe_positiveEndOrbitEquiv_apply] at hvy ⊢
  let yr := positiveEndOrbitEquiv r (y r)
  have hHe := contDiff_uncurry_positiveEndHamiltonian
    (contDiff_uncurry_of_forall_eq_smul_endAngularForm hKH hH hKs hKt)
  -- Only the solutions with `a_n > 0` matter.
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ha.eventually_gt_atTop 0)
  have hsh := tendsto_add_atTop_nat N
  have hlim {s : ℝ} (hs : max T₀ 0 < s) :=
    tendsto_comp_positiveEndChart_and_tendsto_hamiltonianAction hu ha hv huv hduv hHe.continuous r
      ((le_max_right _ _).trans_lt hs)
  exact SymplecticForm.reflTransGen_isActionIncreasingConnection_of_tendsto hHe
    (periodic_positiveEndHamiltonian hH)
    (contDiff_toContinuousLinearMap_of_forall_positiveEndChart_eq hJ hJeq)
    (periodic_of_forall_positiveEndChart_eq r hJeq) hB
    (forall_apply_of_forall_positiveEndChart_eq ω.Tames hJt hJeq) hL hnd
    (fun n ↦ (hu (n + N)).isFloerHalfCylinder_comp_positiveEndChart hKs hKt hJ hKH hH hJeq
      (hN _ (Nat.le_add_left N n)) hr (hux _))
    (periodicOrbitsIn.periodic yr) (periodicOrbitsIn.hasDerivAt yr) (periodicOrbitsIn.apply_mem yr)
    (fun s hs ↦ (hlim hs).1.comp hsh) (fun s hs ↦ (hlim hs).2.comp hsh)
    (hvy.2.tendsto_at 0) hvy.1

end Limits

end IsFloerPairOfPantsBelow

end TauCeti.SymplecticForm
