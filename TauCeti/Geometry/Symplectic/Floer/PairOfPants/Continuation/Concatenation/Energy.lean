/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.PrescribedAction
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Continuation.Concatenation.Basic
import TauCeti.Geometry.Symplectic.Floer.Continuation.Homotopy
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Curvature.Cylindrical
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Integral
import TauCeti.MeasureTheory.Function.Jacobian.Plane

/-!
# The energy of pairs of pants with a long continuation cylinder at an end

Let `(K, J)` be Floer data on the pair of pants `Σ = ℂ ∖ {0, 1}` with Hamiltonians `G_r` at the
ends, and let `(D, J')` be a homotopy of Floer data on the cylinder which starts at the datum of the
end `q`. Concatenate them with a neck of length about `2R`
(`TauCeti.Floer.endConcatPerturbation`, `TauCeti.Floer.endConcat`).

The energy of a Floer pair of pants is determined by the actions of its ends and the integral of the
curvature of the perturbation along it. The curvature of the concatenated perturbation vanishes on
the neck. Below the neck it is the curvature of `K`, and beyond it, in the translated end chart, it
is `∂_s D`, which vanishes outside `|s| ≤ S`. Both integrals are bounded over a compact set `B` of
values, and neither bound depends on `R`. So the solutions in `B` with ends of given action satisfy
one energy bound for all `R`, which is what compactness as `R → ∞` requires.

## Main results

* `TauCeti.SymplecticForm.setIntegral_hamiltonianCurvature_endConcatPerturbation`: the integrated
  curvature of the concatenation is that of `K` plus the integral of `∂_s D`.
* `TauCeti.SymplecticForm.exists_neg_setIntegral_hamiltonianCurvature_endConcatPerturbation_le`:
  it is bounded below, uniformly in `R`, along maps to a compact set.
* `TauCeti.SymplecticForm.exists_forall_floerPairsOfPants_endConcat_subset`: the energy of the
  solutions in a compact set is bounded uniformly in `R`.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the energy of solutions on surfaces with cylindrical ends.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), 143–229, Section 3.4, on the energy of solutions for a homotopy of data.
-/

public section

open Filter Function MeasureTheory Set Topology TauCeti.ThricePuncturedSphere
open TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal NNReal

namespace TauCeti.SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {B : Set V} {q : Puncture} {K : ℂ → V → ℂ →L[ℝ] ℝ}
  {J : ℝ × ℝ → V → AlmostComplexStructure V} {D : ℝ × ℝ → V → ℝ}
  {Jc : ℝ × ℝ → V → AlmostComplexStructure V} {G H : Puncture → ℝ → V → ℝ}
  {T₀ R S : ℝ}

/-- The part of the pair of pants above the height `R` on the end `q` is the image of the band
`(-R, ∞) × [0, 1)` under the positive end chart translated by `2R`. -/
private theorem mem_image_positiveEndChart_add {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal)
    (hR : R < (positiveEndCoord q z).1) :
    z ∈ (fun ζ ↦ positiveEndChart q (ζ + (2 * R, 0))) '' (Ioi (-R) ×ˢ Ico 0 1) := by
  refine ⟨endBandCoord q z - (2 * R, 0), ⟨?_, ?_⟩, ?_⟩
  · simp only [mem_Ioi, Prod.fst_sub, endBandCoord_apply]
    linarith
  · simpa using (endBandCoord_mem q z).2
  · simpa using positiveEndChart_endBandCoord q
      (ne_endCenter (mem_thricePuncturedSphereReal_iff.1 hz) q)

/-- **The integrated curvature of the concatenated perturbation.** Let `K` be `G_q(t) dt` beyond the
height `T₀` of the end `q` and let `D` be the end datum of `G_q` for `s ≤ -S`. Along a map `u` the
integral over the pair of pants of the curvature of the concatenation of `K` and `D` is that of the
curvature of `K` plus the integral of `∂_s D` over the band `(-R, ∞) × [0, 1)` along `u`, read in
the positive end chart translated by `2R`. -/
theorem setIntegral_hamiltonianCurvature_endConcatPerturbation (ω : SymplecticForm V)
    (hKd : ∀ z ∈ thricePuncturedSphereReal, ∀ x v, DifferentiableAt ℝ
      (fun z ↦ K (Complex.equivRealProdCLM.symm z) x v) z)
    (hPd : ∀ z ∈ thricePuncturedSphereReal, ∀ x v, DifferentiableAt ℝ
      (fun z ↦ endConcatPerturbation q K D R (Complex.equivRealProdCLM.symm z) x v) z)
    (hKG : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = G q (q.endCoord w).im x • q.endAngularForm w)
    (hDper : ∀ s t, D (s, t + 1) = D (s, t))
    (hDm : ∀ ζ : ℝ × ℝ, ζ.1 ≤ -S → D ζ = positiveEndHamiltonian G q ζ.2) (hT : max T₀ 0 < R)
    (hS : S < R) {u : ℝ × ℝ → V}
    (hKi : IntegrableOn (fun z ↦ ω.hamiltonianCurvature
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z))
      thricePuncturedSphereReal)
    (hPi : IntegrableOn (fun z ↦ ω.hamiltonianCurvature
      (fun z x ↦ endConcatPerturbation q K D R (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ endConcatPerturbation q K D R (Complex.equivRealProdCLM.symm z) x Complex.I)
      z (u z)) thricePuncturedSphereReal) :
    ∫ z in thricePuncturedSphereReal, ω.hamiltonianCurvature
        (fun z x ↦ endConcatPerturbation q K D R (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ endConcatPerturbation q K D R (Complex.equivRealProdCLM.symm z) x Complex.I)
        z (u z) =
      (∫ z in thricePuncturedSphereReal, ω.hamiltonianCurvature
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z)) +
      ∫ ζ in Ioi (-R) ×ˢ Ico 0 1, fderiv ℝ
        (fun ξ ↦ D ξ (u (positiveEndChart q (ζ + (2 * R, 0))))) ζ stdComplexLineReal := by
  have hTR := (max_lt_iff.1 hT).1
  -- At the height `-S` the family `D` is the end datum of `G_q`, so `G_q` has period one.
  have hG : Periodic (G q) 1 :=
    periodic_of_forall_eq_positiveEndHamiltonian hDper fun t ↦ hDm (-S, t) le_rfl
  set ψ : ℝ × ℝ → ℝ × ℝ := fun ζ ↦ positiveEndChart q (ζ + (2 * R, 0))
  have hs : MeasurableSet (Ioi (-R) ×ˢ Ico (0 : ℝ) 1) := measurableSet_Ioi.prod measurableSet_Ico
  have hψd (ζ : ℝ × ℝ) : HasFDerivAt ψ (fderiv ℝ (positiveEndChart q) (ζ + (2 * R, 0))) ζ :=
    hasFDerivAt_positiveEndChart_add q _ ζ
  have hdet (ζ : ℝ × ℝ) : 0 < (fderiv ℝ ψ ζ).det :=
    (hψd ζ).fderiv ▸ det_fderiv_positiveEndChart_pos q _
  have hinj : InjOn ψ (Ioi (-R) ×ˢ Ico 0 1) :=
    (injOn_positiveEndChart_add q (2 * R) 0).mono (prod_mono (subset_univ _) (by rw [zero_add]))
  have hζT {ζ : ℝ × ℝ} (hζ : ζ ∈ Ioi (-R) ×ˢ Ico (0 : ℝ) 1) : max T₀ 0 < ζ.1 + 2 * R := by
    linarith [mem_Ioi.1 hζ.1]
  have hψS : ψ '' (Ioi (-R) ×ˢ Ico 0 1) ⊆ thricePuncturedSphereReal := by
    rintro _ ⟨ζ, hζ, rfl⟩
    exact positiveEndChart_mem_thricePuncturedSphereReal
      (by simpa using (le_max_right _ _).trans_lt (hζT hζ))
  have hψm := measurable_image_of_fderivWithin hs (fun ζ _ ↦ (hψd ζ).hasFDerivWithinAt) hinj
  rw [← integral_image_eq_integral_of_eq_abs_det_smul hs hinj
    (g := fun z ↦ ω.hamiltonianCurvature
      (fun z x ↦ endConcatPerturbation q K D R (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ endConcatPerturbation q K D R (Complex.equivRealProdCLM.symm z) x Complex.I)
      z (u z)) (fun ζ _ ↦ (hψd ζ).differentiableAt) fun ζ hζ ↦ by
        rw [abs_of_pos (hdet ζ), smul_eq_mul]
        exact (ω.det_mul_hamiltonianCurvature_endConcatPerturbation hKG hDm hDper hS.le
          ((le_max_left _ _).trans_lt (hζT hζ)) _ (hPd _ (hψS (mem_image_of_mem _ hζ)) _)).symm,
    ← sub_eq_iff_eq_add', ← integral_sub hPi hKi, ← inter_eq_right.2 hψS,
    ← setIntegral_indicator hψm]
  refine setIntegral_congr_fun isOpen_thricePuncturedSphereReal.measurableSet fun z hz ↦ ?_
  by_cases hzψ : z ∈ ψ '' (Ioi (-R) ×ˢ Ico 0 1)
  · obtain ⟨ζ, hζ, rfl⟩ := hzψ
    rw [indicator_of_mem (mem_image_of_mem _ hζ), sub_eq_self]
    -- There `K` is the end datum, whose curvature vanishes.
    have hK := endConcatPerturbation_positiveEndHamiltonian hKG hTR.le
    have h := ω.det_mul_hamiltonianCurvature_endConcatPerturbation (R := R)
      (D := fun ζ ↦ positiveEndHamiltonian G q ζ.2) hKG (fun _ _ ↦ rfl)
      (fun _ t ↦ periodic_positiveEndHamiltonian hG t) le_rfl
      ((le_max_left _ _).trans_lt (hζT hζ)) (u (ψ ζ))
      (by rw [hK]; exact hKd _ (hψS (mem_image_of_mem _ hζ)) _)
    rw [hK, ← hamiltonianCurvature_zero_left ω, hamiltonianCurvature_cylindrical] at h
    exact (mul_eq_zero.1 h).resolve_left (hdet ζ).ne'
  · rw [indicator_of_notMem hzψ, sub_eq_zero]
    refine congrFun (ω.hamiltonianCurvature_endConcatPerturbation_of_lt_sub hKG hDm hTR.le hz ?_) _
    by_contra! h
    exact hzψ (mem_image_positiveEndChart_add hz (by linarith))

omit [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
/-- The integral of `-∂_s D` over the band `(-R, ∞) × [0, 1)`, along a map to a set over which
`-∂_s D` is bounded by a nonnegative integrable function `b`, is at most the integral of `b`. -/
private theorem neg_setIntegral_fderiv_le {b : ℝ × ℝ → ℝ} (hb : Integrable b) (hb0 : ∀ ζ, 0 ≤ b ζ)
    (hDb : ∀ ζ : ℝ × ℝ, ζ.2 ∈ Icc (0 : ℝ) 1 → ∀ x ∈ B,
      -fderiv ℝ (fun ξ ↦ D ξ x) ζ stdComplexLineReal ≤ b ζ) (hR : 0 < R) {u : ℝ × ℝ → V}
    (huB : MapsTo u thricePuncturedSphereReal B) :
    -∫ ζ in Ioi (-R) ×ˢ Ico 0 1, fderiv ℝ
      (fun ξ ↦ D ξ (u (positiveEndChart q (ζ + (2 * R, 0))))) ζ stdComplexLineReal ≤ ∫ ζ, b ζ := by
  have hs : MeasurableSet (Ioi (-R) ×ˢ Ico (0 : ℝ) 1) := measurableSet_Ioi.prod measurableSet_Ico
  rw [← integral_neg]
  refine le_trans ?_ (setIntegral_le_integral (s := Ioi (-R) ×ˢ Ico (0 : ℝ) 1) hb (.of_forall hb0))
  by_cases hi : IntegrableOn (fun ζ ↦ -fderiv ℝ
      (fun ξ ↦ D ξ (u (positiveEndChart q (ζ + (2 * R, 0))))) ζ stdComplexLineReal)
      (Ioi (-R) ×ˢ Ico 0 1)
  · refine setIntegral_mono_on hi hb.integrableOn hs fun ζ hζ ↦ hDb ζ ⟨hζ.2.1, hζ.2.2.le⟩ _
      (huB (positiveEndChart_mem_thricePuncturedSphereReal ?_))
    have := mem_Ioi.1 hζ.1
    simp only [Prod.fst_add]
    linarith
  · rw [integral_undef hi]
    exact setIntegral_nonneg hs fun ζ _ ↦ hb0 ζ

omit [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
/-- The end Hamiltonians `H_r` of the concatenation have period one: `H_q` because the family `D`
of period one in `t` is its end datum for `s ≥ S`, and `H_r = G_r` for `r ≠ q`. -/
private theorem periodic_of_forall_ne_eq {H : Puncture → ℝ → V → ℝ} (hG : ∀ r, Periodic (G r) 1)
    (hGH : ∀ r ≠ q, H r = G r) (hDper : ∀ s t, D (s, t + 1) = D (s, t))
    (hDp : ∀ ζ : ℝ × ℝ, S ≤ ζ.1 → D ζ = positiveEndHamiltonian H q ζ.2) (r : Puncture) :
    Periodic (H r) 1 := by
  obtain rfl | hr := eq_or_ne r q
  · exact periodic_of_forall_eq_positiveEndHamiltonian hDper fun t ↦ hDp (S, t) le_rfl
  · exact hGH r hr ▸ hG r

/-- **The integrated curvature of the concatenated perturbations is bounded below uniformly in
`R`.** For a compact set `B` there is a `C` such that, for all `R` larger than `T₀`, `0` and `|S|`,
the integral over `Σ` of the curvature of the concatenated perturbation along any continuous map to
`B` is at least `-C`. -/
theorem exists_neg_setIntegral_hamiltonianCurvature_endConcatPerturbation_le
    (ω : SymplecticForm V)
    (hKG : ∀ r w x, T₀ ≤ r.endSign * (r.endCoord w).re →
      K w x = G r (r.endCoord w).im x • r.endAngularForm w)
    (hG : ∀ r, Periodic (G r) 1) (hGH : ∀ r ≠ q, H r = G r)
    (hKs : ContDiffOn ℝ 1 (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (thricePuncturedSphereReal ×ˢ univ))
    (hKt : ContDiffOn ℝ 1 (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
      (thricePuncturedSphereReal ×ˢ univ))
    (hD : ContDiff ℝ 1 (uncurry D)) (hDper : ∀ s t, D (s, t + 1) = D (s, t))
    (hDm : ∀ ζ : ℝ × ℝ, ζ.1 ≤ -S → D ζ = positiveEndHamiltonian G q ζ.2)
    (hDp : ∀ ζ : ℝ × ℝ, S ≤ ζ.1 → D ζ = positiveEndHamiltonian H q ζ.2) (hB : IsCompact B) :
    ∃ C, ∀ R, max T₀ 0 < R → |S| < R → ∀ u : ℝ × ℝ → V,
      ContinuousOn u thricePuncturedSphereReal → MapsTo u thricePuncturedSphereReal B →
      -∫ z in thricePuncturedSphereReal, ω.hamiltonianCurvature
        (fun z x ↦ endConcatPerturbation q K D R (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ endConcatPerturbation q K D R (Complex.equivRealProdCLM.symm z) x Complex.I)
        z (u z) ≤ C := by
  have hHper := periodic_of_forall_ne_eq hG hGH hDper hDp
  have hGs (r : Puncture) : ContDiff ℝ 1 (uncurry (G r)) :=
    contDiff_uncurry_of_forall_eq_smul_endAngularForm (hKG r) (hG r) hKs hKt
  have hKd := contDiffAt_uncurry_perturbation hKs hKt
  have hslice {P : ℂ → V → ℂ →L[ℝ] ℝ} (hP : ∀ z ∈ thricePuncturedSphereReal, ∀ x v, ContDiffAt ℝ 1
      (uncurry fun z x ↦ P (Complex.equivRealProdCLM.symm z) x v) (z, x)) (z)
      (hz : z ∈ thricePuncturedSphereReal) (x v) :
      DifferentiableAt ℝ (fun z ↦ P (Complex.equivRealProdCLM.symm z) x v) z :=
    ((hP z hz x v).comp (f := fun z ↦ (z, x)) z
      (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt one_ne_zero
  obtain ⟨A, -, hKA⟩ :=
    ω.exists_abs_setIntegral_hamiltonianCurvature_le_of_eq_smul_endAngularForm hKd hKG hG hGs hB
  obtain ⟨b, hb, hb0, hDb⟩ := exists_integrable_neg_fderiv_le hD hDm hDp hB
  refine ⟨A + ∫ ζ, b ζ, fun R hT hS u hu huB ↦ ?_⟩
  obtain ⟨hTR, h0⟩ := max_lt_iff.1 hT
  obtain ⟨hRS, hSR⟩ := abs_lt.1 hS
  -- The concatenated perturbation is `C¹` and cylindrical at the ends.
  have hPs := contDiffOn_uncurry_endConcatPerturbation hKs hD hDper (hKG q) hDm hTR hSR.le
  have hPt := contDiffOn_uncurry_endConcatPerturbation hKt hD hDper (hKG q) hDm hTR hSR.le
  have hPd := contDiffAt_uncurry_perturbation hPs hPt
  have hPH (r : Puncture) (w : ℂ) (x : V) := endConcatPerturbation_eq_smul_endAngularForm_of_le
    hKG hDp hGH h0 hRS.le r (w := w) x
  rw [ω.setIntegral_hamiltonianCurvature_endConcatPerturbation (hslice hKd) (hslice hPd) (hKG q)
    hDper hDm hT hSR
    (ω.integrableOn_hamiltonianCurvature_of_eq_smul_endAngularForm hKd hKG hG hGs hu)
    (ω.integrableOn_hamiltonianCurvature_of_eq_smul_endAngularForm hPd hPH hHper
      (fun r ↦ contDiff_uncurry_of_forall_eq_smul_endAngularForm (hPH r) (hHper r) hPs hPt) hu),
    neg_add]
  exact add_le_add ((neg_le_abs _).trans (hKA u huB)) (neg_setIntegral_fderiv_le hb hb0 hDb h0 huB)

/-- **The energy of pairs of pants with a long cylinder at an end is bounded uniformly in `R`.** Let
`(K, J)` be Floer data on `Σ = ℂ ∖ {0, 1}` with Hamiltonians `G_r` beyond the height `T₀` of the
ends, and let `(D, Jc)` be a homotopy on the cylinder which is the datum of the end `q` for
`s ≤ -S`, and whose Hamiltonian `D` is the end datum of `H_q` for `s ≥ S`. For `r ≠ q` put
`H_r = G_r`. Let all almost complex
structures be tamed by `ω` on the compact set `B`, and let `a` be a family of three numbers. Then
there is an `E` such that, for all `R` larger than `T₀`, `0` and `|S|`, every finite-energy Floer
pair of pants in `B` for the concatenated data, with ends of action `a_r`, has energy at most
`E`. -/
theorem exists_forall_floerPairsOfPants_endConcat_subset
    {Je : ℝ → V → AlmostComplexStructure V}
    (hKG : ∀ r w x, T₀ ≤ r.endSign * (r.endCoord w).re →
      K w x = G r (r.endCoord w).im x • r.endAngularForm w)
    (hG : ∀ r, Periodic (G r) 1) (hGH : ∀ r ≠ q, H r = G r)
    (hJe : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart q ζ) = Je ζ.2)
    (hKs : ContDiffOn ℝ 3 (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (thricePuncturedSphereReal ×ˢ univ))
    (hKt : ContDiffOn ℝ 3 (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ : ContDiffOn ℝ 2 (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    (hD : ContDiff ℝ 3 (uncurry D))
    (hJc : ContDiff ℝ 2 fun p : (ℝ × ℝ) × V ↦ (Jc p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hDper : ∀ s t, D (s, t + 1) = D (s, t)) (hJcper : ∀ s t, Jc (s, t + 1) = Jc (s, t))
    (hDm : ∀ ζ : ℝ × ℝ, ζ.1 ≤ -S → D ζ = positiveEndHamiltonian G q ζ.2)
    (hDp : ∀ ζ : ℝ × ℝ, S ≤ ζ.1 → D ζ = positiveEndHamiltonian H q ζ.2)
    (hJcm : ∀ ζ : ℝ × ℝ, ζ.1 ≤ -S → Jc ζ = Je ζ.2) (hB : IsCompact B)
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x ∈ B, ω.Tames (J z x))
    (hJct : ∀ z, ∀ x ∈ B, ω.Tames (Jc z x)) (a : Puncture → ℝ) :
    ∃ E, ∀ R, max T₀ 0 < R → |S| < R → ∀ E',
      ω.floerPairsOfPants (endConcatPerturbation q K D R) (endConcat q J Jc R) H B E' a ⊆
        ω.floerPairsOfPants (endConcatPerturbation q K D R) (endConcat q J Jc R) H B E a := by
  have hHper := periodic_of_forall_ne_eq hG hGH hDper hDp
  obtain ⟨C, hC⟩ := ω.exists_neg_setIntegral_hamiltonianCurvature_endConcatPerturbation_le
    hKG hG hGH (hKs.of_le (by norm_num)) (hKt.of_le (by norm_num)) (hD.of_le (by norm_num)) hDper
    hDm hDp hB
  refine ⟨∑ r, a r + C, fun R hT hS E' u hu ↦ ?_⟩
  obtain ⟨hTR, h0⟩ := max_lt_iff.1 hT
  obtain ⟨hRS, hSR⟩ := abs_lt.1 hS
  have hPt : ∀ z ∈ thricePuncturedSphereReal, ∀ x ∈ B, ω.Tames (endConcat q J Jc R z x) :=
    fun z hz ↦ endConcat_induction (P := fun j : V → AlmostComplexStructure V ↦
      ∀ x ∈ B, ω.Tames (j x)) hJt hJct q R hz
  obtain ⟨hi, hE⟩ := integrableOn_and_setIntegral_floerEnergyDensity_eq_of_mem_floerPairsOfPants
    (fun r w x ↦ endConcatPerturbation_eq_smul_endAngularForm_of_le hKG hDp hGH h0 hRS.le r x)
    hHper hPt (contDiffOn_uncurry_endConcatPerturbation hKs hD hDper (hKG q) hDm hTR hSR.le)
    (contDiffOn_uncurry_endConcatPerturbation hKt hD hDper (hKG q) hDm hTR hSR.le)
    (contDiffOn_toContinuousLinearMap_endConcat hJ hJc hJcper hJe hJcm hT hSR.le) hu
  refine mem_floerPairsOfPants.2 ⟨contDiffOn_one_of_mem_floerPairsOfPants hu,
    mapsTo_of_mem_floerPairsOfPants hu, fun _ ↦ isComplexLinearMap_of_mem_floerPairsOfPants hu, ?_,
    tendsto_hamiltonianAction_of_mem_floerPairsOfPants hu⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_restrict_of_forall_mem
    isOpen_thricePuncturedSphereReal.measurableSet fun z hz ↦ ω.floerEnergyDensity_nonneg
      (hPt z hz _ (mapsTo_of_mem_floerPairsOfPants hu hz))
      (isComplexLinearMap_of_mem_floerPairsOfPants hu hz)), hE, sub_eq_add_neg]
  exact ENNReal.ofReal_le_ofReal (by
    gcongr
    exact hC R hT hS u (contDiffOn_one_of_mem_floerPairsOfPants hu).continuousOn
      (mapsTo_of_mem_floerPairsOfPants hu))

end TauCeti.SymplecticForm
