/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Chart
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.AlmostComplex.Manifold.Capping
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Chart
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.AlmostComplex.Manifold.Chart

/-!
# Almost complex structures for the capping family

The capping family plumbs the negative plane into the input end `1` of the pair of pants
`S = ℂ ∖ {0, 1}` along necks of length `L > 4`. Its member at `L` is a Floer equation on the capped
plane `ℂ ∖ {0}`, and the domain-dependent almost complex structures `J_L` of the family are made of
structures `J^b` on `S` and `J^a` on the plane: in the middle of the neck, where the end `1` has
height `L / 2`, they change from `J^b` to `J^a`, read through the plumbing map
`ψ_L(w) = 1 + f_L w`.

This file records these conditions as a predicate, `TauCeti.Floer.IsCappingStructure`. The
regularity and the tameness of `J^a` and `J^b` are not part of it: every point of the plane and of
`S` lies on the corresponding side of the neck once `L` is large, so they follow from those of the
`J_L`. The structures `TauCeti.SmoothTwoForm.Compatible.cappingAlmostComplex` built from tame end
structures of period one satisfy the predicate, so it is not vacuous; the predicate also allows the
perturbations of these which a transversality argument makes over the compact parts of `S` and of
the plane.

## Main definitions

* `TauCeti.Floer.IsCappingStructure`: the conditions on the structures of the capping family.

## Main results

* `TauCeti.Floer.IsCappingStructure.contDiffOn_pants` and
  `TauCeti.Floer.IsCappingStructure.contDiffOn_plane`: the structures `J^b` and `J^a` are smooth in
  the charts of `M`.
* `TauCeti.Floer.IsCappingStructure.tames_pants` and
  `TauCeti.Floer.IsCappingStructure.tames_plane`: they are tame.
* `TauCeti.Floer.IsCappingStructure.apply_endChart_zero` and
  `TauCeti.Floer.IsCappingStructure.apply_endChart_inf`: the structures `J_L` on the ends of the
  capped plane.
* `TauCeti.SmoothTwoForm.Compatible.exists_isCappingStructure_cappingAlmostComplex`: the capping
  structures built from end structures satisfy the conditions.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  perturbed planes of the PSS maps and the unit of the pair-of-pants product.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on capping inputs of the pair of pants.
-/

public section

open Bundle Complex Filter Function Set Topology TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open TauCeti.Complex (realChart)
open scoped Manifold

namespace TauCeti.Floer

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M}

/-- **The almost complex structures of the capping family.** For each neck length `L > 4`, the
structures `J_L(z)` are smooth and tamed by `ω` over the capped plane `ℂ ∖ {0}`. On the pair of
pants, up to the height `L / 2` of the end `1`, they are structures `J^b(z)` which do not depend on
`L`, and on the rest of the capped plane, read through the plumbing map, they are structures
`J^a(w)` on the plane which do not depend on `L`. At the points `(s, t)`, `s ≥ T₀`, of the positive
end chart of each end `r` of the pair of pants, `J^b` is `J_r(t)`; on the end `∞` this chart
reverses the angle. All points are in real coordinates. -/
structure IsCappingStructure (hω : ω.IsNondegenerate)
    (J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x))
    (Ja Jb : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x))
    (Jr : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)) (T₀ : ℝ) :
    Prop where
  /-- The structures `J_L` are smooth in the charts of `M`. -/
  contDiffOn : ∀ ⦃L⦄, 4 < L → ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α (J L))
    ((movingEndsDomain fun _ : Unit ↦ 0) ×ˢ (extChartAt I α).target)
  /-- The structures `J_L` are tamed by `ω`. -/
  tames : ∀ ⦃L⦄, 4 < L → ∀ z ∈ movingEndsDomain fun _ : Unit ↦ 0, ∀ x,
    (hω.symplecticFormAt x).Tames (J L z x)
  /-- Up to the middle of the neck, `J_L` is the structure `J^b` of the pair of pants. -/
  eq_pants : ∀ ⦃L⦄, 4 < L → ∀ z ∈ thricePuncturedSphereReal, (positiveEndCoord one z).1 ≤ L / 2 →
    J L z = Jb z
  /-- From the middle of the neck on, `J_L` is the structure `J^a` of the plane. -/
  eq_plane : ∀ ⦃L⦄, 4 < L → ∀ w, (positiveEndCoord inf w).1 ≤ L / 2 →
    J L (realChart (one.plumbingMap L) w) = Ja w
  /-- On the ends of the pair of pants, `J^b` depends only on the angle. -/
  apply_positiveEndChart : ∀ r s t, T₀ ≤ s → Jb (positiveEndChart r (s, t)) = Jr r t

/-- Up to the height `L / 2` of its end, the plane is sent into the capped plane `ℂ ∖ {0}` by the
plumbing map: `plumbingMap_ne_zero_of_endSign_mul_re_endCoord_le` in real coordinates. -/
private theorem realChart_plumbingMap_one_mem {L : ℝ} (hL : 4 < L) {w : ℝ × ℝ}
    (hw : (positiveEndCoord inf w).1 ≤ L / 2) :
    realChart (one.plumbingMap L) w ∈ movingEndsDomain fun _ : Unit ↦ 0 := by
  rintro -
  rw [TauCeti.Complex.realChart_apply, ContinuousLinearEquiv.symm_apply_apply]
  exact plumbingMap_ne_zero_of_endSign_mul_re_endCoord_le (by linarith)
    (by rwa [fst_positiveEndCoord] at hw)

namespace IsCappingStructure

variable {hω : ω.IsNondegenerate}
  {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {Ja Jb : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {Jr : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {T₀ : ℝ}
  (h : IsCappingStructure hω J Ja Jb Jr T₀)

include h

/-- The structures `J^b` on the pair of pants are tamed by `ω`. -/
theorem tames_pants {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal) (x : M) :
    (hω.symplecticFormAt x).Tames (Jb z x) := by
  have hL : 4 < max 5 (2 * (positiveEndCoord one z).1) := (by norm_num : (4 : ℝ) < 5).trans_le
    (le_max_left _ _)
  rw [← h.eq_pants hL z hz (by linarith [le_max_right 5 (2 * (positiveEndCoord one z).1)])]
  exact h.tames hL z (fun _ ↦ hz.1) x

/-- The structures `J^a` on the plane are tamed by `ω`. -/
theorem tames_plane (w : ℝ × ℝ) (x : M) : (hω.symplecticFormAt x).Tames (Ja w x) := by
  have hL : 4 < max 5 (2 * (positiveEndCoord inf w).1) := (by norm_num : (4 : ℝ) < 5).trans_le
    (le_max_left _ _)
  have hw : (positiveEndCoord inf w).1 ≤ max 5 (2 * (positiveEndCoord inf w).1) / 2 := by
    linarith [le_max_right 5 (2 * (positiveEndCoord inf w).1)]
  rw [← h.eq_plane hL w hw]
  exact h.tames hL _ (realChart_plumbingMap_one_mem hL hw) x

/-- The structures `J^b` are smooth over the pair of pants, in the charts of `M`. -/
theorem contDiffOn_pants (α : M) : ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α Jb)
    (thricePuncturedSphereReal ×ˢ (extChartAt I α).target) := by
  refine contDiffOn_of_locally_contDiffOn fun p hp ↦ ?_
  have hL : 4 < max 5 (2 * ((positiveEndCoord one p.1).1 + 1)) :=
    (by norm_num : (4 : ℝ) < 5).trans_le (le_max_left _ _)
  have hL' := le_max_right 5 (2 * ((positiveEndCoord one p.1).1 + 1))
  refine ⟨_, (isOpen_fst_positiveEndCoord_lt one
    (max 5 (2 * ((positiveEndCoord one p.1).1 + 1)) / 2)).prod isOpen_univ,
    ⟨⟨hp.1, show _ < _ by linarith⟩, mem_univ _⟩, ?_⟩
  have hS : thricePuncturedSphereReal ⊆ movingEndsDomain fun _ : Unit ↦ 0 := fun _ hz _ ↦ hz.1
  refine ((h.contDiffOn hL α).mono (inter_subset_left.trans (Set.prod_mono_left hS))).congr
    fun q hq ↦ ContinuousLinearMap.ext fun v ↦ ?_
  rw [almostComplexInChartAt_apply, almostComplexInChartAt_apply,
    h.eq_pants hL q.1 hq.1.1 (le_of_lt hq.2.1.2)]

/-- The structures `J^a` are smooth over the plane, in the charts of `M`. -/
theorem contDiffOn_plane (α : M) : ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α Ja)
    (univ ×ˢ (extChartAt I α).target) := by
  refine contDiffOn_of_locally_contDiffOn fun p _ ↦ ?_
  -- On the disc of radius `2 exp (2πR)` the height of the end is at most `R`.
  set R := max 3 ‖equivRealProdCLM.symm p.1‖
  have hR : 4 < 2 * R := by linarith [le_max_left 3 ‖equivRealProdCLM.symm p.1‖]
  have hpR : ‖equivRealProdCLM.symm p.1‖ < 2 * Real.exp (2 * Real.pi * R) := by
    have h₁ := Real.add_one_le_exp (2 * Real.pi * R)
    have h₂ := le_max_right 3 ‖equivRealProdCLM.symm p.1‖
    nlinarith [Real.two_le_pi]
  have hle {w : ℝ × ℝ} (hw : ‖equivRealProdCLM.symm w‖ < 2 * Real.exp (2 * Real.pi * R)) :
      (positiveEndCoord inf w).1 ≤ 2 * R / 2 := by
    rw [fst_positiveEndCoord]
    exact endSign_mul_re_endCoord_inf_le (by linarith) le_rfl hw.le
  refine ⟨{w | ‖equivRealProdCLM.symm w‖ < 2 * Real.exp (2 * Real.pi * R)} ×ˢ univ,
    (isOpen_lt equivRealProdCLM.symm.continuous.norm continuous_const).prod isOpen_univ,
    ⟨hpR, mem_univ _⟩, ?_⟩
  have hmaps : MapsTo (fun q : (ℝ × ℝ) × E ↦ (realChart (one.plumbingMap (2 * R)) q.1, q.2))
      (univ ×ˢ (extChartAt I α).target ∩
        {w | ‖equivRealProdCLM.symm w‖ < 2 * Real.exp (2 * Real.pi * R)} ×ˢ univ)
      ((movingEndsDomain fun _ : Unit ↦ 0) ×ˢ (extChartAt I α).target) := fun q hq ↦
    ⟨realChart_plumbingMap_one_mem hR (hle hq.2.1), hq.1.2⟩
  refine (contDiffOn_almostComplexInChartAt_comp (h.contDiffOn hR α)
    (contDiff_realChart_plumbingMap one (2 * R)) hmaps).congr fun q hq ↦
      ContinuousLinearMap.ext fun v ↦ ?_
  rw [almostComplexInChartAt_apply, almostComplexInChartAt_apply, h.eq_plane hR q.1 (hle hq.2.1)]

/-- On the input end `0` of the capped plane, `J_L` is `J_0(t)`. -/
theorem apply_endChart_zero {L : ℝ} (hL : 4 < L) {s : ℝ} (hs : max T₀ 1 ≤ s) (t : ℝ) :
    J L (endChart zero (s, t)) = Jr zero t := by
  have hz := positiveEndChart_mem_and_fst_positiveEndCoord_nonpos (show zero ≠ one by decide)
    (ζ := (s, t)) (zero_lt_one.trans_le ((le_max_right _ _).trans hs))
  rw [← h.apply_positiveEndChart zero s t ((le_max_left _ _).trans hs),
    ← h.eq_pants hL _ hz.1 (by linarith [hz.2]), positiveEndChart_of_endSign_eq_one endSign_zero]

/-- On the output end of the capped plane, `J_L` is `J_∞(-t)`. -/
theorem apply_endChart_inf {L : ℝ} (hL : 4 < L) {s : ℝ} (hs : max T₀ 1 ≤ s) (t : ℝ) :
    J L (endChart inf (-s, t)) = Jr inf (-t) := by
  have hz := positiveEndChart_mem_and_fst_positiveEndCoord_nonpos (show inf ≠ one by decide)
    (ζ := (s, -t)) (zero_lt_one.trans_le ((le_max_right _ _).trans hs))
  rw [← h.apply_positiveEndChart inf s (-t) ((le_max_left _ _).trans hs),
    ← h.eq_pants hL _ hz.1 (by linarith [hz.2]), positiveEndChart_inf, neg_neg]

end IsCappingStructure

end TauCeti.Floer

namespace TauCeti.SmoothTwoForm.Compatible

open Floer

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I (⊤ : ℕ∞) M] {σ : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M}

/-- **The capping structures of smooth end structures.** For end structures `J_r(t)` tamed by `σ`,
of period one in `t` and smooth on `ℝ × M`, the capping structures relative to a compatible base
structure `J₀` satisfy the conditions of `TauCeti.Floer.IsCappingStructure`. On the plane they are
the negative plane structures, on the pair of pants the pair-of-pants structures, and on the ends
beyond the height `2` the structures `J_r(± t)`. -/
theorem exists_isCappingStructure_cappingAlmostComplex (h₀ : σ.Compatible J₀)
    (Jr : Puncture → ℝ → SmoothAlmostComplexStructure I M) (hJ : ∀ r t, σ.Tames (Jr r t))
    (hJp : ∀ r, Periodic (Jr r) 1)
    (hJs : ∀ r, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) (⊤ : ℕ∞)
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((Jr r p.1).toEndomorphism p.2))) :
    ∃ Jb : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x),
      (∀ z (hz : z ∈ thricePuncturedSphereReal), Jb z = (h₀.pairOfPantsAlmostComplex Jr hJ
        ⟨equivRealProdCLM.symm z, hz⟩).almostComplexStructureAt) ∧
      IsCappingStructure h₀.isNondegenerate
        (fun L z ↦ (h₀.cappingAlmostComplex Jr hJ one L
          (equivRealProdCLM.symm z)).almostComplexStructureAt)
        (fun w ↦ (h₀.negativePlaneAlmostComplex (Jr one) (hJ one)
          (equivRealProdCLM.symm w)).almostComplexStructureAt) Jb
        (fun r t ↦ (Jr r (r.endSign * t)).almostComplexStructureAt) 2 := by
  obtain ⟨Jb, hJb, -, -⟩ :=
    h₀.exists_eq_pairOfPantsAlmostComplex hJ hJp fun r ↦ (hJs r).of_le (by norm_cast)
  refine ⟨Jb, hJb, ?_, ?_, ?_, ?_, ?_⟩
  · intro L hL α
    refine contDiffOn_almostComplexInChartAt_almostComplexStructureAt (n := ⊤)
      (J := fun z : ℝ × ℝ ↦ h₀.cappingAlmostComplex Jr hJ one L (equivRealProdCLM.symm z))
      (fun z hz x ↦ ?_) α
    let U : TopologicalSpace.Opens ((ℝ × ℝ) × M) :=
      ⟨(movingEndsDomain fun _ : Unit ↦ 0) ×ˢ univ, (isOpen_movingEndsDomain _).prod isOpen_univ⟩
    have hU := h₀.contMDiff_cappingAlmostComplex Jr hJ (n := (⊤ : ℕ∞)) hJp hJs (q := one) (by simp)
      (ℓ := fun _ : U ↦ L) (f := fun q : U ↦ equivRealProdCLM.symm q.val.1)
      (b := fun q : U ↦ q.val.2) contMDiff_const
      ((equivRealProdCLM.symm.contDiff.contMDiff.comp contMDiff_fst).comp contMDiff_subtypeVal)
      (contMDiff_snd.comp contMDiff_subtypeVal) (fun _ ↦ hL)
      fun q ↦ eq_endCenter_one_or_of_ne_zero (q.property.1 ())
    exact contMDiffAt_subtype_iff (U := U) (x := ⟨(z, x), hz, trivial⟩) |>.mp (hU _)
  · exact fun L _ z _ x ↦ h₀.isNondegenerate.tames_iff.1 (h₀.tames_cappingAlmostComplex Jr hJ _) x
  · intro L hL z hz hle
    rw [fst_positiveEndCoord, endSign_one, one_mul] at hle
    have hψ : equivRealProdCLM.symm z ≠ one.plumbingMap L 1 := fun e ↦ by
      have := lt_re_endCoord_plumbingMap_one one L
      rw [← e] at this
      linarith
    rw [hJb z hz, h₀.cappingAlmostComplex_of_re_endCoord_le Jr hJ (by decide) ⟨hz, hψ⟩
      (by linarith)]
  · intro L hL w hw
    have hmem := realChart_plumbingMap_one_mem hL hw ()
    simp only [TauCeti.Complex.realChart_apply, ContinuousLinearEquiv.symm_apply_apply] at hmem ⊢
    rcases eq_or_ne (equivRealProdCLM.symm w) 0 with h | h
    · rw [h, plumbingMap_zero, endCenter_one, cappingAlmostComplex_one,
        negativePlaneAlmostComplex_eq_of_norm_le _ _ _ (by rw [norm_zero]; positivity)]
    · rw [fst_positiveEndCoord, endSign_inf] at hw
      refine congrArg _ (h₀.cappingAlmostComplex_plumbingMap Jr hJ (by decide) ⟨hmem, fun e ↦ h ?_⟩
        (by linarith))
      rw [← endCenter_one, ← plumbingMap_zero one L] at e
      exact plumbingMap_injective one L e
  · intro r s t hs
    have hS := positiveEndChart_mem_thricePuncturedSphereReal (q := r) (z := (s, t))
      (by simp only; linarith)
    rw [hJb _ hS, h₀.pairOfPantsAlmostComplex_positiveEndChart Jr hJ (hJp r) hs hS]

end TauCeti.SmoothTwoForm.Compatible
