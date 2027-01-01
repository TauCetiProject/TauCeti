/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet
public import TauCeti.Geometry.Symplectic.Floer.Cylinder.Neck.Basic
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.PrescribedAction
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Continuation.Concatenation.Basic
import TauCeti.Geometry.Symplectic.Floer.Compactness.NoBubbling.Exhaustion
import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Exhaustion
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Integral
import TauCeti.MeasureTheory.Function.Jacobian.Plane

/-!
# Limits of pairs of pants with longer and longer cylinders at an end

Let `(K, J)` be Floer data on the pair of pants `Σ = ℂ ∖ {0, 1}` and `(D, J')` a homotopy of Floer
data on the cylinder which starts at the datum of the end `q`, and concatenate them at `q` with the
homotopy centred at the height `2R` (`TauCeti.Floer.endConcatPerturbation`,
`TauCeti.Floer.endConcat`). Let `u_n` be Floer pairs of pants with values in a compact set `B`, on
which the almost complex structures are tamed by `ω`, of bounded energy, for these data with
`R = R_n → ∞`.

On every compact subset of `Σ` the data are `(K, J)` for large `n`, so a subsequence converges to a
solution for `(K, J)`. In the positive end chart of `q` translated by `2R_n`, the `u_n` solve the
Floer equation of `(D, J')` over heights `s > -2R_n + const`, so a subsequence converges to a
solution for `(D, J')` on the whole cylinder. The convergence is locally uniform with first
derivatives. The energy of each limit is at most the bound on the energy of the `u_n`, but
the limits need not have the ends of the `u_n`. What is lost at the ends and in between is described
in `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Continuation.Concatenation.Compactness`.

## Main results

All in the namespace `TauCeti.SymplecticForm`:

* The long cylinder solves the Floer equation of the homotopy:
  `isComplexLinearMap_perturbedFDeriv_comp_positiveEndChart_add_of_mem_floerPairsOfPants_endConcat`
* Its energy is at most the energy bound `E` of the pair of pants:
  `setLIntegral_floerEnergyDensity_comp_positiveEndChart_add_le_of_mem_floerPairsOfPants_endConcat`
* It is a Floer neck over the heights at which the homotopy is stationary:
  `isFloerNeck_comp_positiveEndChart_add_of_mem_floerPairsOfPants_endConcat`
* Solutions for the concatenated data are smooth:
  `contDiffOn_of_mem_floerPairsOfPants_endConcat`
* The limit on the pair of pants:
  `exists_subseq_tendstoLocallyUniformlyOn_of_mem_floerPairsOfPants_endConcat`
* The limit on the cylinder, by
  `TauCeti.SymplecticForm.exists_subseq_tendstoLocallyUniformly_mem_floerCylinderSet`:
  `exists_subseq_tendstoLocallyUniformly_comp_positiveEndChart_of_mem_floerPairsOfPants_endConcat`

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on compactness when a cylindrical neck of a surface is stretched.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), 143–229, Section 3.4, on the composition of continuation maps.
-/

public section

open Filter Function MeasureTheory Set Topology TauCeti.ThricePuncturedSphere
open TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal NNReal

namespace TauCeti.SymplecticForm

open Floer

section Translate

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {B : Set V} {q : Puncture} {K : ℂ → V → ℂ →L[ℝ] ℝ}
  {J : ℝ × ℝ → V → AlmostComplexStructure V} {D : ℝ × ℝ → V → ℝ}
  {Jc : ℝ × ℝ → V → AlmostComplexStructure V} {G H : Puncture → ℝ → V → ℝ}
  {Je : ℝ → V → AlmostComplexStructure V} {T₀ R S E : ℝ} {a : Puncture → ℝ} {u : ℝ × ℝ → V}
  (hKG : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
    K w x = G q (q.endCoord w).im x • q.endAngularForm w)
  (hDm : ∀ ζ : ℝ × ℝ, ζ.1 ≤ -S → D ζ = positiveEndHamiltonian G q ζ.2)
  (hDper : ∀ s t, D (s, t + 1) = D (s, t))
  (hS : S ≤ R)
  (hu : u ∈ ω.floerPairsOfPants (endConcatPerturbation q K D R) (endConcat q J Jc R) H B E a)
include hKG hDm hDper hS hu

/-- **The long cylinder solves the Floer equation of the homotopy.** Read in the positive end chart
of `q` translated by `2R`, a Floer pair of pants for the concatenated data solves the Floer equation
of the data `(D, Jc)` on the cylinder, at the heights `s` with `s + 2R > max T₀ 0`. -/
theorem
    isComplexLinearMap_perturbedFDeriv_comp_positiveEndChart_add_of_mem_floerPairsOfPants_endConcat
    (hJe : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart q ζ) = Je ζ.2)
    (hJcm : ∀ ζ : ℝ × ℝ, ζ.1 ≤ -S → Jc ζ = Je ζ.2)
    (hJcper : ∀ s t, Jc (s, t + 1) = Jc (s, t)) {ζ : ℝ × ℝ} (hζ : max T₀ 0 < ζ.1 + 2 * R)
    (hP : ∀ v, DifferentiableAt ℝ (fun x ↦ endConcatPerturbation q K D R
      (Complex.equivRealProdCLM.symm (positiveEndChart q (ζ + (2 * R, 0)))) x v)
      (u (positiveEndChart q (ζ + (2 * R, 0))))) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (Jc ζ (u (positiveEndChart q (ζ + (2 * R, 0)))))
      (ω.perturbedFDeriv (fun _ _ ↦ 0) D (fun ζ ↦ u (positiveEndChart q (ζ + (2 * R, 0)))) ζ :
        ℝ × ℝ →ₗ[ℝ] V) := by
  obtain ⟨hT, h0⟩ := max_lt_iff.1 hζ
  have hmem : positiveEndChart q (ζ + (2 * R, 0)) ∈ thricePuncturedSphereReal :=
    positiveEndChart_mem_thricePuncturedSphereReal (by simpa using h0)
  have hψ := hasFDerivAt_positiveEndChart_add q (2 * R, 0) ζ
  have h := ω.isComplexLinearMap_perturbedFDeriv_perturbationPullback
    (φ := fun ζ ↦ positiveEndChart q (ζ + (2 * R, 0))) hψ.differentiableAt
    (differentiableAt_of_mem_floerPairsOfPants hu hmem) (hP 1) (hP Complex.I)
    (hψ.fderiv ▸ isComplexLinearMap_fderiv_positiveEndChart q _)
    (isComplexLinearMap_of_mem_floerPairsOfPants hu hmem)
  rw [endConcat_positiveEndChart_add hJe hJcm hJcper hS hζ, ω.perturbedFDeriv_congr _
    (Ks' := fun _ _ ↦ 0) (Kt' := D)
    (perturbationPullback_endConcatPerturbation_stdComplexLineReal hKG hDm hDper hS hT.le)
    (perturbationPullback_endConcatPerturbation_stdComplexLineImag hKG hDm hDper hS hT.le)] at h
  exact h

/-- The energy of the long cylinder, for the homotopy `D`, over a band of heights lying on the end
is at most the energy bound `E` of the pair of pants. -/
theorem
    setLIntegral_floerEnergyDensity_comp_positiveEndChart_add_le_of_mem_floerPairsOfPants_endConcat
    (hP : ∀ z ∈ thricePuncturedSphereReal, ∀ x v, DifferentiableAt ℝ
      (fun x ↦ endConcatPerturbation q K D R (Complex.equivRealProdCLM.symm z) x v) x)
    {T : Set ℝ} (hTm : MeasurableSet T) (hT : ∀ s ∈ T, max T₀ 0 < s + 2 * R) :
    ∫⁻ ζ in T ×ˢ Icc 0 1, ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) D
      (fun ζ ↦ u (positiveEndChart q (ζ + (2 * R, 0)))) ζ) ≤ ENNReal.ofReal E := by
  have hmem {ζ : ℝ × ℝ} (hζ : ζ.1 ∈ T) :
      positiveEndChart q (ζ + (2 * R, 0)) ∈ thricePuncturedSphereReal :=
    positiveEndChart_mem_thricePuncturedSphereReal
      (by simpa using (le_max_right _ _).trans_lt (hT _ hζ))
  have hψ (ζ : ℝ × ℝ) := hasFDerivAt_positiveEndChart_add q (2 * R, 0) ζ
  -- The closed band differs from the half-open one by a null set.
  have hae : (T ×ˢ Icc (0 : ℝ) 1 : Set (ℝ × ℝ)) =ᵐ[volume] T ×ˢ Ico 0 1 := by
    rw [Measure.volume_eq_prod]
    exact Measure.set_prod_ae_eq Filter.EventuallyEqSet.rfl Ico_ae_eq_Icc.symm
  have hE (ζ) (hζ : ζ ∈ T ×ˢ Ico (0 : ℝ) 1) : ω.floerEnergyDensity (fun _ _ ↦ 0) D
      (fun ζ ↦ u (positiveEndChart q (ζ + (2 * R, 0)))) ζ =
        |(fderiv ℝ (fun ζ ↦ positiveEndChart q (ζ + (2 * R, 0))) ζ).det| * ω.floerEnergyDensity
          (fun z x ↦ endConcatPerturbation q K D R (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ endConcatPerturbation q K D R (Complex.equivRealProdCLM.symm z) x Complex.I) u
          (positiveEndChart q (ζ + (2 * R, 0))) := by
    have hζT := ((le_max_left _ _).trans_lt (hT _ hζ.1)).le
    rw [abs_of_pos ((hψ ζ).fderiv ▸ det_fderiv_positiveEndChart_pos q _),
      ← ω.floerEnergyDensity_perturbationPullback (hψ ζ).differentiableAt
        (differentiableAt_of_mem_floerPairsOfPants hu (hmem hζ.1)) (hP _ (hmem hζ.1) _ 1)
        (hP _ (hmem hζ.1) _ Complex.I), ω.floerEnergyDensity_congr_perturbation _
      (Ks' := fun _ _ ↦ 0) (Kt' := D)
      (perturbationPullback_endConcatPerturbation_stdComplexLineReal hKG hDm hDper hS hζT)
      (perturbationPullback_endConcatPerturbation_stdComplexLineImag hKG hDm hDper hS hζT)]
    simp only [comp_def]
  rw [setLIntegral_congr hae, ← lintegral_ofReal_image_eq_lintegral_ofReal_of_eq_abs_det_mul
    (hTm.prod measurableSet_Ico) ((injOn_positiveEndChart_add q (2 * R) 0).mono
      (prod_mono (subset_univ _) (by rw [zero_add]))) (fun ζ _ ↦ (hψ ζ).differentiableAt) hE]
  refine (lintegral_mono_set ?_).trans
    (setLIntegral_floerEnergyDensity_le_of_mem_floerPairsOfPants hu)
  rintro _ ⟨ζ, hζ, rfl⟩
  exact hmem hζ.1

end Translate

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {B : Set V} {q : Puncture} {K : ℂ → V → ℂ →L[ℝ] ℝ}
  {J : ℝ × ℝ → V → AlmostComplexStructure V} {D : ℝ × ℝ → V → ℝ}
  {Jc : ℝ × ℝ → V → AlmostComplexStructure V} {G H : Puncture → ℝ → V → ℝ}
  {Je : ℝ → V → AlmostComplexStructure V} {T₀ S : ℝ}

variable
  (hKG : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
    K w x = G q (q.endCoord w).im x • q.endAngularForm w)
  (hJe : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart q ζ) = Je ζ.2)
  (hKs : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
    (thricePuncturedSphereReal ×ˢ univ))
  (hKt : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
    (thricePuncturedSphereReal ×ˢ univ))
  (hJ : ContDiffOn ℝ (⊤ : ℕ∞)
    (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (thricePuncturedSphereReal ×ˢ univ))
  (hD : ContDiff ℝ (⊤ : ℕ∞) (uncurry D))
  (hJc : ContDiff ℝ (⊤ : ℕ∞)
    fun p : (ℝ × ℝ) × V ↦ (Jc p.1 p.2).toLinearMap.toContinuousLinearMap)
  (hDper : ∀ s t, D (s, t + 1) = D (s, t)) (hJcper : ∀ s t, Jc (s, t + 1) = Jc (s, t))
  (hDm : ∀ ζ : ℝ × ℝ, ζ.1 ≤ -S → D ζ = positiveEndHamiltonian G q ζ.2)
  (hJcm : ∀ ζ : ℝ × ℝ, ζ.1 ≤ -S → Jc ζ = Je ζ.2) (hB : IsCompact B)
  (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x ∈ B, ω.Tames (J z x))
  (hJct : ∀ z, ∀ x ∈ B, ω.Tames (Jc z x))

include hKG hKs hKt hD hDper hDm

omit [FiniteDimensional ℝ V] in
/-- The concatenated perturbation is differentiable in the target point. -/
private theorem differentiableAt_endConcatPerturbation {R : ℝ} (hT : max T₀ 0 < R) (hS : S ≤ R)
    (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal) (x : V) (v : ℂ) : DifferentiableAt ℝ
      (fun x ↦ endConcatPerturbation q K D R (Complex.equivRealProdCLM.symm z) x v) x := by
  have hTR := (max_lt_iff.1 hT).1
  exact ((contDiffAt_uncurry_perturbation (n := 1)
    ((contDiffOn_uncurry_endConcatPerturbation hKs hD hDper hKG hDm hTR hS).of_le (by simp))
    ((contDiffOn_uncurry_endConcatPerturbation hKt hD hDper hKG hDm hTR hS).of_le (by simp))
    z hz x v).comp (f := fun x ↦ (z, x)) x
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt one_ne_zero

section

include hJe hJ hJc hJcper hJcm

/-- Floer pairs of pants for the concatenated data are smooth on the pair of pants `Σ`. -/
theorem contDiffOn_of_mem_floerPairsOfPants_endConcat {R : ℝ} (hT : max T₀ 0 < R)
    (hS : S ≤ R) {E : ℝ} {a : Puncture → ℝ} {u : ℝ × ℝ → V}
    (hu : u ∈ ω.floerPairsOfPants (endConcatPerturbation q K D R) (endConcat q J Jc R) H B E a) :
    ContDiffOn ℝ (⊤ : ℕ∞) u thricePuncturedSphereReal := by
  have hTR := (max_lt_iff.1 hT).1
  exact contDiffOn_of_mem_floerPairsOfPants (ℓ := ⊤)
    (contDiffOn_uncurry_endConcatPerturbation hKs hD hDper hKG hDm hTR hS)
    (contDiffOn_uncurry_endConcatPerturbation hKt hD hDper hKG hDm hTR hS)
    (contDiffOn_toContinuousLinearMap_endConcat hJ hJc hJcper hJe hJcm hT hS) hu

/-- **The long cylinder is a Floer neck where the homotopy is stationary.** Over an open set `T` of
heights of the long cylinder at which the homotopy is a constant datum `(H₁, J₁)`, a Floer pair of
pants for the concatenated data is a Floer neck for `(H₁, J₁)`. -/
theorem isFloerNeck_comp_positiveEndChart_add_of_mem_floerPairsOfPants_endConcat {R : ℝ}
    (hRT : max T₀ 0 < R) (hRS : S ≤ R) {E : ℝ} {a : Puncture → ℝ} {u : ℝ × ℝ → V}
    (hu : u ∈ ω.floerPairsOfPants (endConcatPerturbation q K D R) (endConcat q J Jc R) H B E a)
    {T : Set ℝ} (hTo : IsOpen T) (hT : ∀ s ∈ T, max T₀ 0 < s + 2 * R) {H₁ : ℝ → V → ℝ}
    {J₁ : ℝ → V → AlmostComplexStructure V} (hD₁ : ∀ ζ : ℝ × ℝ, ζ.1 ∈ T → D ζ = H₁ ζ.2)
    (hJ₁ : ∀ ζ : ℝ × ℝ, ζ.1 ∈ T → Jc ζ = J₁ ζ.2) :
    ω.IsFloerNeck H₁ J₁ B E T fun ζ ↦ u (positiveEndChart q (ζ + (2 * R, 0))) := by
  have hP := differentiableAt_endConcatPerturbation hKG hKs hKt hD hDper hDm hRT hRS
  have hmem (ζ : ℝ × ℝ) (hζ : ζ.1 ∈ T) :
      positiveEndChart q (ζ + (2 * R, 0)) ∈ thricePuncturedSphereReal :=
    positiveEndChart_mem_thricePuncturedSphereReal
      (by simpa using (le_max_right _ _).trans_lt (hT _ hζ))
  have hF (ζ : ℝ × ℝ) (hζ : ζ.1 ∈ T) :=
    isComplexLinearMap_perturbedFDeriv_comp_positiveEndChart_add_of_mem_floerPairsOfPants_endConcat
      hKG hDm hDper hRS hu hJe hJcm hJcper (hT _ hζ) (hP _ (hmem ζ hζ) _)
  have hE :=
    setLIntegral_floerEnergyDensity_comp_positiveEndChart_add_le_of_mem_floerPairsOfPants_endConcat
      hKG hDm hDper hRS hu hP hTo.measurableSet hT
  refine ⟨(contDiffOn_of_mem_floerPairsOfPants_endConcat hKG hJe hKs hKt hJ hD hJc hDper hJcper hDm
      hJcm hRT hRS hu).comp ((contDiff_positiveEndChart q _).comp
        (contDiff_id.add contDiff_const)).contDiffOn fun ζ hζ ↦ hmem ζ hζ.1,
    fun s _ t ↦ by simp [positiveEndChart_add_one],
    fun s hs t ↦ mapsTo_of_mem_floerPairsOfPants hu (hmem (s, t) hs), fun ζ hζ ↦ ?_, ?_⟩
  · have h := hF ζ hζ.1
    rwa [hJ₁ ζ hζ.1, ω.perturbedFDeriv_congr _ (Ks' := fun _ _ ↦ 0)
      (Kt' := fun ζ ↦ H₁ ζ.2) rfl (hD₁ ζ hζ.1)] at h
  · refine (setLIntegral_congr_fun (hTo.measurableSet.prod measurableSet_Icc)
      fun ζ hζ ↦ ?_).trans_le hE
    rw [ω.floerEnergyDensity_congr_perturbation _ (Ks' := fun _ _ ↦ 0) (Kt' := D) rfl
      (hD₁ ζ hζ.1).symm]

end

omit [FiniteDimensional ℝ V] hKs hKt hD hDper in
include hJe hJcm in
/-- Below a fixed height `c` the concatenated data are `(K, J)` once the neck is long enough. -/
private theorem eventually_forall_endConcat_eq {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (c : ℝ) : ∀ᶠ n in atTop, ∀ z, (positiveEndCoord q z).1 < c →
      endConcat q J Jc (R n) z = J z ∧
      endConcatPerturbation q K D (R n) (Complex.equivRealProdCLM.symm z) =
        K (Complex.equivRealProdCLM.symm z) := by
  filter_upwards [hR.eventually_ge_atTop ((c + S) / 2), hR.eventually_gt_atTop (max T₀ 0)]
    with n hn hRT z hz
  exact ⟨endConcat_of_le_sub hJe hJcm hRT (by linarith),
    endConcatPerturbation_of_le_sub hKG hDm
      ((le_max_left _ _).trans hRT.le) (by rw [← fst_positiveEndCoord]; linarith)⟩

omit hD hDper in
include hJe hJcm hJ hB in
/-- **The limit on the pair of pants.** Floer pairs of pants of bounded energy for the data with
longer and longer necks, with values in a compact set `B` on which the almost complex structures are
tamed by `ω`, subconverge on `Σ`, locally uniformly with first derivatives, to a solution for
`(K, J)`. -/
theorem exists_subseq_tendstoLocallyUniformlyOn_of_mem_floerPairsOfPants_endConcat
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x ∈ B, ω.Tames (J z x)) {R : ℕ → ℝ}
    (hR : Tendsto R atTop atTop) {E : ℝ} {a : Puncture → ℝ} {u : ℕ → ℝ × ℝ → V}
    (hu : ∀ n, u n ∈ ω.floerPairsOfPants (endConcatPerturbation q K D (R n))
      (endConcat q J Jc (R n)) H B E a) :
    ∃ (φ : ℕ → ℕ) (v : ℝ × ℝ → V), StrictMono φ ∧
      ContDiffOn ℝ (⊤ : ℕ∞) v thricePuncturedSphereReal ∧ MapsTo v thricePuncturedSphereReal B ∧
      (∀ z ∈ thricePuncturedSphereReal, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J z (v z)) (ω.perturbedFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) v z : ℝ × ℝ →ₗ[ℝ] V)) ∧
      ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) v z) ≤ ENNReal.ofReal E ∧
      TendstoLocallyUniformlyOn (fun n ↦ u (φ n)) v atTop thricePuncturedSphereReal ∧
      TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (u (φ n))) (fderiv ℝ v) atTop
        thricePuncturedSphereReal := by
  set U : ℕ → Set (ℝ × ℝ) := fun j ↦ thricePuncturedSphereReal ∩ {z | (positiveEndCoord q z).1 < j}
  have hU : ⋃ j, U j = thricePuncturedSphereReal := by
    refine (iUnion_subset fun j ↦ inter_subset_left).antisymm fun z hz ↦ ?_
    obtain ⟨j, hj⟩ := exists_nat_gt (positiveEndCoord q z).1
    exact mem_iUnion.2 ⟨j, hz, hj⟩
  have hUo (j : ℕ) : IsOpen (U j) := isOpen_fst_positiveEndCoord_lt q j
  have hmono : Monotone U := fun i j hij z hz ↦
    ⟨hz.1, (show _ < (i : ℝ) from hz.2).trans_le (Nat.cast_le.2 hij)⟩
  -- Below a fixed height the concatenated data are `(K, J)` for large `n`.
  have hdata (j : ℕ) : ∀ᶠ n in atTop, ∀ z ∈ U j, endConcat q J Jc (R n) z = J z ∧
      endConcatPerturbation q K D (R n) (Complex.equivRealProdCLM.symm z) =
        K (Complex.equivRealProdCLM.symm z) := by
    filter_upwards [eventually_forall_endConcat_eq hKG hJe hDm hJcm hR j] with n hn z hz
    exact hn z hz.2
  have hE (j : ℕ) {T : Set (ℝ × ℝ)} (hT : MeasurableSet T) (hTU : T ⊆ U j) : ∀ᶠ n in atTop,
      ∫⁻ z in T, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) (u n) z) ≤
      ENNReal.ofReal E := by
    filter_upwards [hdata j] with n hn
    refine (setLIntegral_congr_fun hT fun z hz ↦ ?_).trans_le ((lintegral_mono_set
      (hTU.trans inter_subset_left)).trans
        (setLIntegral_floerEnergyDensity_le_of_mem_floerPairsOfPants (hu n)))
    rw [ω.floerEnergyDensity_congr_perturbation (u n)
      (Ks' := fun z x ↦ endConcatPerturbation q K D (R n) (Complex.equivRealProdCLM.symm z) x 1)
      (Kt' := fun z x ↦
        endConcatPerturbation q K D (R n) (Complex.equivRealProdCLM.symm z) x Complex.I)
      (by simp only [(hn z (hTU hz)).2]) (by simp only [(hn z (hTU hz)).2])]
  obtain ⟨φ, v, hφ, hv, hvB, hvF, hvE, hconv, hdconv⟩ :=
    ω.exists_subseq_tendstoLocallyUniformlyOn_fderiv_iUnion (J := J) (u := u) (E := fun _ ↦ E)
      hUo hmono hB (hU ▸ hKs) (hU ▸ hKt) (hU ▸ hJ) (hU ▸ hJt)
      (fun j ↦ .of_forall fun n ↦
        (contDiffOn_one_of_mem_floerPairsOfPants (hu n)).mono inter_subset_left)
      (fun j ↦ .of_forall fun n ↦ (mapsTo_of_mem_floerPairsOfPants (hu n)).mono_left
        inter_subset_left)
      (fun j ↦ (hdata j).mono fun n hn z hz ↦ by
        have h := isComplexLinearMap_of_mem_floerPairsOfPants (hu n) hz.1
        rwa [(hn z hz).1, ω.perturbedFDeriv_congr (u n)
          (Ks' := fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (Kt' := fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
          (by simp only [(hn z hz).2]) (by simp only [(hn z hz).2])] at h)
      fun j ↦ hE j (hUo j).measurableSet subset_rfl
  rw [hU] at hv hvB hvF hvE hconv hdconv
  have hSm := isOpen_thricePuncturedSphereReal.measurableSet
  exact ⟨φ, v, hφ, hv, hvB, hvF, hvE _ subset_rfl hSm _ fun j ↦
    hE j (hSm.inter (hUo j).measurableSet) inter_subset_right, hconv, hdconv⟩

include hJe hJc hJcper hJcm hB in
/-- **The limit on the cylinder.** Read in the end chart translated by `2R`, Floer pairs of pants of
bounded energy for the data with longer and longer necks, with values in a compact set `B` on which
the almost complex structures are tamed by `ω`, subconverge on the plane, locally uniformly with
first derivatives, to a Floer cylinder for the homotopy `(D, Jc)`. -/
theorem
    exists_subseq_tendstoLocallyUniformly_comp_positiveEndChart_of_mem_floerPairsOfPants_endConcat
    (hJct : ∀ z, ∀ x ∈ B, ω.Tames (Jc z x)) {R : ℕ → ℝ}
    (hR : Tendsto R atTop atTop) {E : ℝ} {a : Puncture → ℝ} {u : ℕ → ℝ × ℝ → V}
    (hu : ∀ n, u n ∈ ω.floerPairsOfPants (endConcatPerturbation q K D (R n))
      (endConcat q J Jc (R n)) H B E a) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v ∈ ω.floerCylinderSet Jc (fun _ _ ↦ 0) D B E,
      TendstoLocallyUniformly (fun n ζ ↦ u (φ n) (positiveEndChart q (ζ + (2 * R (φ n), 0)))) v
        atTop ∧
      TendstoLocallyUniformly (fun n ↦ fderiv ℝ fun ζ ↦
        u (φ n) (positiveEndChart q (ζ + (2 * R (φ n), 0)))) (fderiv ℝ v) atTop := by
  have hmem {n : ℕ} {ζ : ℝ × ℝ} (hζ : max T₀ 0 < ζ.1 + 2 * R n) :
      positiveEndChart q (ζ + (2 * R n, 0)) ∈ thricePuncturedSphereReal :=
    positiveEndChart_mem_thricePuncturedSphereReal
      (by simpa using (le_max_right _ _).trans_lt hζ)
  -- For large `n` the window `(-j, j) × ℝ` lies on the long cylinder.
  refine exists_subseq_tendstoLocallyUniformly_mem_floerCylinderSet (Ks := fun _ _ ↦ 0)
    (w := fun n ζ ↦ u n (positiveEndChart q (ζ + (2 * R n, 0)))) contDiff_const hD hJc hB hJct
    (fun _ _ ↦ rfl) hDper fun j ↦ ?_
  filter_upwards [hR.eventually_ge_atTop (j : ℝ), hR.eventually_gt_atTop (max T₀ 0),
    hR.eventually_ge_atTop S] with n hn hRT hRS
  have hP := differentiableAt_endConcatPerturbation hKG hKs hKt hD hDper hDm hRT hRS
  have hlong (s : ℝ) (hs : s ∈ Ioo (-(j : ℝ)) j) : max T₀ 0 < s + 2 * R n := by
    linarith [hs.1]
  have hF (ζ : ℝ × ℝ) (hζ : ζ.1 ∈ Ioo (-(j : ℝ)) j) :=
    isComplexLinearMap_perturbedFDeriv_comp_positiveEndChart_add_of_mem_floerPairsOfPants_endConcat
      hKG hDm hDper hRS (hu n) hJe hJcm hJcper (hlong _ hζ) (hP _ (hmem (hlong _ hζ)) _)
  exact ⟨(contDiffOn_one_of_mem_floerPairsOfPants (hu n)).comp
      ((contDiff_positiveEndChart q 1).comp (contDiff_id.add contDiff_const)).contDiffOn
        fun ζ hζ ↦ hmem (hlong _ hζ.1),
    fun s _ t ↦ by simp [positiveEndChart_add_one],
    fun ζ hζ ↦ mapsTo_of_mem_floerPairsOfPants (hu n) (hmem (hlong _ hζ.1)),
    fun ζ hζ ↦ hF ζ hζ.1,
    setLIntegral_floerEnergyDensity_comp_positiveEndChart_add_le_of_mem_floerPairsOfPants_endConcat
      hKG hDm hDper hRS (hu n) hP measurableSet_Ioo hlong⟩

end TauCeti.SymplecticForm
