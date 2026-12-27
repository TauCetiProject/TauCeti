/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Capping
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Manifold
import TauCeti.Geometry.Symplectic.Floer.Compactness.FormIntegral
import TauCeti.Geometry.Symplectic.Floer.Manifold.Pullback
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Capping.LongNeck
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Manifold
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.OffFinset
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.FormIntegral
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Pregluing

/-!
# Closed two-forms over the capping families at bounded energy

The unit property of the pair-of-pants product is proved with the *capping families*: plumbing the
negative PSS plane with Hamiltonian `H_q` into an input end `q ≠ ∞` of the pair of pants
`S = ℂ ∖ {0, 1}` with Hamiltonians `H`, along a neck of length `L > 4`, gives the datum
`K_L = TauCeti.Floer.plumbedPerturbation (Pi.single ∞ H_q) H q L`. This file shows that the energy
of a solution `u` of the Floer equation of `K_L` controls the integral of every closed two-form `φ`
along `u`, uniformly in the neck length: for every `E` there is a constant `B` with
`‖∫_{S_R} u^* φ‖ ≤ B` for all `L > 4`, all solutions `u` of energy at most `E` and all truncations
`S_R` of `S`.

The parameter space `(4, ∞)` of the family is not compact, and as `L → ∞` the capped surface breaks
into the pair of pants and the plane. So the bound does not follow from one for parameters in a
compact set. Write `s` for the height on the end `q`. For a height `T` independent of `L`, a
truncation is cut into parts of the following kinds.

* **The pair of pants.** On the part `s ≤ L/2` of `S_T` the datum is the pair-of-pants datum of `H`,
  and `S_T` is a compact subset of `S`.
* **The plane.** The part `s ≥ max (L/2) (L - T)` is the image under the plumbing chart `ψ_L` of a
  part of the disc `‖w‖ ≤ 2 exp (2πT)` of the plane, where `u ∘ ψ_L` solves the Floer equation of
  the negative plane datum of `H_q`.
* **The neck.** The part `T < s ≤ L - T` is a Floer cylinder of `H_q(t) dt`.
* **The other ends.** Beyond the height `T` the two other ends are Floer cylinders of `H_r(t) dt`.

On the first two parts the data do not depend on `L`, and the integral over a part of a compact set
is bounded in terms of the energy
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_norm_setIntegral_le_of_floer_of_isCompact`).
Over the cylinders the integral is bounded independently of their length
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_norm_setIntegral_annulus_le_of_floer_of_lt`).

The solutions are only assumed to be defined on `S`. Beyond the height `L` of the capped end the
datum vanishes, and its Hamiltonian `0` has no isolated orbits, so the bound for cylindrical ends
with isolated orbits does not apply there. Reading that end in the plane avoids it.

## Main results

In the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`:

* `exists_forall_norm_setIntegral_plumbedPerturbation_single_inf_le_of_floer`: the integral of a
  closed two-form over the truncations of a solution of a capping family is bounded in terms of the
  energy, uniformly in the neck length.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS, 2012,
  Section 8.1 (the energy of solutions of the inhomogeneous equation).
-/

public section

open Filter Function MeasureTheory Set Topology TauCeti.ThricePuncturedSphere
open TauCeti.Complex (realChart)
open scoped ENNReal Manifold

namespace TauCeti.SmoothTwoForm

open Floer TauCeti.ThricePuncturedSphere.Puncture

variable {E HM M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace HM]
  {I : ModelWithCorners ℝ E HM} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I (⊤ : ℕ∞) M]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {ω : SmoothTwoForm I M} {φ : RoughForm I M G 2}
  {H : Puncture → ℝ → M → ℝ} {q : Puncture} {L : ℝ}

/-- At heights at most `L - 2` on the end `q`, the perturbed derivative and the energy density of a
map for the capping datum `K_L` are those for the pair-of-pants datum of `H`. -/
private theorem perturbedMFDeriv_and_floerEnergyDensity_plumbedPerturbation_eq
    (ω : SmoothTwoForm I M) (hq : q ≠ inf) (u : ℝ × ℝ → M) {z : ℝ × ℝ}
    (hz : (positiveEndCoord q z).1 ≤ L - 2) :
    ω.perturbedMFDeriv
        (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
          (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
          (Complex.equivRealProdCLM.symm z) x Complex.I) u z =
      ω.perturbedMFDeriv
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u z ∧
    ω.floerEnergyDensity
        (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
          (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
          (Complex.equivRealProdCLM.symm z) x Complex.I) u z =
      ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z := by
  rw [fst_positiveEndCoord, endSign_eq_one hq, one_mul] at hz
  have h (v : ℂ) : (fun x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
      (Complex.equivRealProdCLM.symm z) x v) =
        fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x v :=
    funext fun x ↦ by rw [plumbedPerturbation_of_re_endCoord_le hq (by simp) hz]
  exact ⟨ω.perturbedMFDeriv_congr_perturbation u (h 1) (h Complex.I),
    ω.floerEnergyDensity_congr_perturbation u (h 1) (h Complex.I)⟩

/-- **The energy density in the plumbing chart.** Outside the circle `s_∞ = -L/2` of the end of the
plane, the energy density of `u ∘ ψ_L` for the negative plane datum of `H_q` is the Jacobian of the
plumbing chart `ψ_L` times the energy density of `u` for the capping datum `K_L`. -/
private theorem floerEnergyDensity_comp_realChart_plumbingMap_single_inf (ω : SmoothTwoForm I M)
    (hq : q ≠ inf) (hH : ∀ r, Periodic (H r) 1)
    (hHs : ∀ r, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry (H r))) (hL : 4 < L) {u : ℝ × ℝ → M}
    {w : ℝ × ℝ} (hw : inf.endSign * (inf.endCoord (Complex.equivRealProdCLM.symm w)).re ≤ L / 2)
    (hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (realChart (q.plumbingMap L) w)) :
    ω.floerEnergyDensity
        (fun z x ↦ negativePlanePerturbation (H q) (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ negativePlanePerturbation (H q) (Complex.equivRealProdCLM.symm z) x Complex.I)
        (u ∘ realChart (q.plumbingMap L)) w =
      (fderiv ℝ (realChart (q.plumbingMap L)) w).det * ω.floerEnergyDensity
        (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
          (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
          (Complex.equivRealProdCLM.symm z) x Complex.I)
        u (realChart (q.plumbingMap L) w) := by
  have htgt (v : ℂ) := mdifferentiableAt_plumbedPerturbation_single_inf hq hH hHs hL
    (equivRealProdCLM_symm_realChart_plumbingMap_eq_endCenter_or hq (by linarith) hw) v
    (u (realChart (q.plumbingMap L) w))
  rw [← ω.floerEnergyDensity_perturbationPullback
    ((contDiff_realChart_plumbingMap q L (n := 1)).differentiable one_ne_zero w) hu (htgt 1)
    (htgt Complex.I)]
  exact ω.floerEnergyDensity_congr_perturbation _
    (funext fun x ↦ by
      rw [perturbationPullback_realChart_plumbedPerturbation_single_inf hq hL hw,
        equivRealProdCLM_symm_stdComplexLineReal])
    (funext fun x ↦ by
      rw [perturbationPullback_realChart_plumbedPerturbation_single_inf hq hL hw,
        equivRealProdCLM_symm_stdComplexLineImag])

/-- **The neck of a solution of the capping family.** Let `u` solve the Floer equation of the
capping datum `K_L` for structures `J` which are `J_q(t)` on the part `a < s < L - a` of the end
`q`, where `a ≥ 2`. Then in the end chart of `q` this part is a Floer cylinder of `H_q(t) dt` and
`J_q(t)`, with energy at most that of `u`. -/
private theorem isComplexLinearMap_and_setLIntegral_le_comp_positiveEndChart_neck (hq : q ≠ inf)
    (hH : Periodic (H q) 1) (hHd : ∀ t, MDifferentiable I 𝓘(ℝ) (H q t))
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {a : ℝ} (ha : 2 ≤ a)
    (hJ : ∀ ζ : ℝ × ℝ, a < ζ.1 → ζ.1 < L - a → J (positiveEndChart q ζ) = Jq ζ.2)
    {u : ℝ × ℝ → M} (hu : MDifferentiableOn 𝓘(ℝ, ℝ × ℝ) I u thricePuncturedSphereReal)
    (hfl : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z)) (ω.perturbedMFDeriv
        (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
          (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
          (Complex.equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap) :
    (∀ ζ : ℝ × ℝ, a < ζ.1 → ζ.1 < L - a → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (Jq ζ.2 ((u ∘ positiveEndChart q) ζ))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
        (u ∘ positiveEndChart q) ζ).toLinearMap) ∧
    ∫⁻ z in Ioo a (L - a) ×ˢ Icc 0 1, ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ positiveEndHamiltonian H q w.2) (u ∘ positiveEndChart q) z) ≤
      ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
          (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
          (Complex.equivRealProdCLM.symm z) x Complex.I) u z) := by
  have hS (ζ : ℝ × ℝ) (hζ : a < ζ.1) : positiveEndChart q ζ ∈ thricePuncturedSphereReal :=
    positiveEndChart_mem_thricePuncturedSphereReal (by linarith)
  -- On the neck the capping datum is the pair-of-pants datum, which is `H_q(t) dt` there.
  have hK (ζ : ℝ × ℝ) (hζ : ζ.1 < L - a) :=
    perturbedMFDeriv_and_floerEnergyDensity_plumbedPerturbation_eq (H := H) (L := L) ω hq u
      (z := positiveEndChart q ζ) (by rw [fst_positiveEndCoord_positiveEndChart]; linarith)
  have hKH (w : ℂ) (x : M) (hw : 2 ≤ q.endSign * (q.endCoord w).re) :=
    pairOfPantsPerturbation_eq_smul_endAngularForm (H := H) hw x
  refine ⟨fun ζ hζ hζ' ↦ ?_, ?_⟩
  · have h := hfl _ (hS ζ hζ)
    rw [(hK ζ hζ').1, hJ ζ hζ hζ'] at h
    exact isComplexLinearMap_perturbedMFDeriv_comp_positiveEndChart hKH hH hHd (by linarith)
      (hu.mdifferentiableAt (isOpen_thricePuncturedSphereReal.mem_nhds (hS ζ hζ))) h
  · -- The closed band differs from the open one by a null set.
    have hae : (Ioo a (L - a) ×ˢ Icc (0 : ℝ) 1 : Set (ℝ × ℝ)) =ᵐ[volume]
        Ioo a (L - a) ×ˢ Ioo 0 1 := by
      rw [Measure.volume_eq_prod]
      exact Measure.set_prod_ae_eq Filter.EventuallyEqSet.rfl Ioo_ae_eq_Icc.symm
    have hm : MeasurableSet (Ioo a (L - a) ×ˢ Ioo (0 : ℝ) 1) :=
      measurableSet_Ioo.prod measurableSet_Ioo
    rw [setLIntegral_congr hae,
      setLIntegral_floerEnergyDensity_comp_positiveEndChart_eq_of_subset q hKH hH hHd hu hm
        (t₀ := 0) (prod_mono (fun s hs ↦ (max_le ha (by linarith)).trans_lt hs.1)
          (by rw [zero_add]))]
    have hinj : InjOn (positiveEndChart q) (Ioo a (L - a) ×ˢ Ioo (0 : ℝ) 1) :=
      (injOn_positiveEndChart q 0).mono (prod_mono (subset_univ _)
        (by rw [zero_add]; exact Ioo_subset_Ico_self))
    have hmi : MeasurableSet (positiveEndChart q '' (Ioo a (L - a) ×ˢ Ioo (0 : ℝ) 1)) :=
      hm.image_of_continuousOn_injOn (contDiff_positiveEndChart q 0).continuous.continuousOn hinj
    refine (setLIntegral_congr_fun hmi ?_).trans_le (lintegral_mono_set ?_)
    · rintro _ ⟨ζ, hζ, rfl⟩
      simp only [(hK ζ hζ.1.2).2]
    · rintro _ ⟨ζ, hζ, rfl⟩
      exact hS ζ hζ.1.1

omit [IsManifold I (⊤ : ℕ∞) M] in
/-- **The capping structures along the neck.** Let the structures `J_L` be `J^b` on the part
`s ≤ L/2` of the end `q` and `J^a` in the plumbing chart on the part `s ≥ L/2`, for all `L > 4`, and
let `J^b` be `J_q(t)` beyond the height `T₀` of the end `q`. Then `J_L` is `J_q(t)` on the part
`max T₀ 3 ≤ s ≤ L - max T₀ 3`: the two structures agree along the circles `s = L/2`, so `J^a` is
`J_q(t)` far out on the end of the plane. -/
private theorem cappingStructure_positiveEndChart_eq (hq : q ≠ inf)
    {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Ja Jb : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJb : ∀ L, 4 < L → ∀ z ∈ thricePuncturedSphereReal, (positiveEndCoord q z).1 ≤ L / 2 →
      J L z = Jb z)
    (hJa : ∀ L, 4 < L → ∀ w, realChart (q.plumbingMap L) w ∈ thricePuncturedSphereReal →
      (positiveEndCoord inf w).1 ≤ L / 2 → J L (realChart (q.plumbingMap L) w) = Ja w)
    {T₀ : ℝ} {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ s t x, T₀ ≤ s → Jb (positiveEndChart q (s, t)) x = Jq t x) (hL : 4 < L)
    {ζ : ℝ × ℝ} (hζ : max T₀ 3 ≤ ζ.1) (hζL : ζ.1 ≤ L - max T₀ 3) :
    J L (positiveEndChart q ζ) = Jq ζ.2 := by
  have h₃ := le_max_right T₀ 3
  have hS {s t : ℝ} (hs : max T₀ 3 ≤ s) : positiveEndChart q (s, t) ∈ thricePuncturedSphereReal :=
    positiveEndChart_mem_thricePuncturedSphereReal (by simp only; linarith)
  have hb {L s t : ℝ} (hs : max T₀ 3 ≤ s) (hsL : s ≤ L / 2) :
      J L (positiveEndChart q (s, t)) = Jq t := by
    rw [hJb L (by linarith) _ (hS hs) (by rwa [fst_positiveEndCoord_positiveEndChart])]
    exact funext fun x ↦ hJe s t x ((le_max_left _ _).trans hs)
  -- In the plumbing chart of neck length `l`, the height `s` of the end `q` is the height `l - s`
  -- of the end of the plane.
  have ha {l s t : ℝ} (hl : 4 < l) (hs : max T₀ 3 ≤ s) (hsl : l / 2 ≤ s) :
      J l (positiveEndChart q (s, t)) = Ja (positiveEndChart inf (l - s, -t)) := by
    have h : positiveEndChart q (s, t) =
        realChart (q.plumbingMap l) (positiveEndChart inf (l - s, -t)) := by
      rw [positiveEndChart_of_endSign_eq_one (endSign_eq_one hq), positiveEndChart_inf,
        ← endChart_add_eq_realChart_plumbingMap]
      simp
    rw [h]
    refine hJa l hl _ (h ▸ hS hs) ?_
    rw [fst_positiveEndCoord_positiveEndChart]
    linarith
  rcases le_total ζ.1 (L / 2) with h | h
  · exact hb hζ h
  · -- The value of `J^a` is read off from the neck length `2 (L - s)`.
    have hs : max T₀ 3 ≤ L - ζ.1 := by linarith
    refine (ha (t := ζ.2) hL hζ h).trans ?_
    rw [← hb (L := 2 * (L - ζ.1)) (t := ζ.2) hs (by linarith), ha (by linarith) hs (by linarith)]
    congr 3
    ring

/-- **Heights in the plumbing chart.** If `ψ_L(w)` lies on the pair of pants, then `w` is not the
pole of the plane, and the height of `ψ_L(w)` on the end `q` is `L` minus the height of `w` on the
end of the plane. -/
private theorem fst_positiveEndCoord_realChart_plumbingMap {q : Puncture} {L : ℝ} (hq : q ≠ inf)
    {w : ℝ × ℝ} (hw : realChart (q.plumbingMap L) w ∈ thricePuncturedSphereReal) :
    Complex.equivRealProdCLM.symm w ≠ 0 ∧
      (positiveEndCoord q (realChart (q.plumbingMap L) w)).1 =
        (inf.endCoord (Complex.equivRealProdCLM.symm w)).re + L := by
  have hw₀ : Complex.equivRealProdCLM.symm w ≠ 0 := fun h ↦ by
    refine ne_endCenter (mem_thricePuncturedSphereReal_iff.1 hw) q ?_
    rw [TauCeti.Complex.equivRealProdCLM_symm_realChart, h, plumbingMap_zero]
  refine ⟨hw₀, ?_⟩
  rw [fst_positiveEndCoord, endSign_eq_one hq, one_mul,
    TauCeti.Complex.equivRealProdCLM_symm_realChart, re_endCoord_plumbingMap q L hw₀]

omit [IsManifold I (⊤ : ℕ∞) M] in
/-- **The change of variables by the plumbing chart.** The integral of `u^* φ` over `A` is that of
`(u ∘ ψ_L)^* φ` over `ψ_L⁻¹(A)`. -/
private theorem setIntegral_apply_mfderiv_eq_comp_realChart_plumbingMap {u : ℝ × ℝ → M}
    {A : Set (ℝ × ℝ)} (hA : MeasurableSet A)
    (hu : ∀ w, realChart (q.plumbingMap L) w ∈ A →
      MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (realChart (q.plumbingMap L) w)) :
    ∫ z in A, φ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)] =
      ∫ w in realChart (q.plumbingMap L) ⁻¹' A, φ ((u ∘ realChart (q.plumbingMap L)) w)
        ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ realChart (q.plumbingMap L)) w (1, 0),
          mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ realChart (q.plumbingMap L)) w (0, 1)] := by
  have hψ : ContDiff ℝ 1 (realChart (q.plumbingMap L)) := contDiff_realChart_plumbingMap q L
  have hψd (w : ℝ × ℝ) := (hψ.differentiable one_ne_zero w).hasFDerivAt
  conv_lhs => rw [← image_preimage_eq A (rightInverse_realChart_plumbingMap q L).surjective]
  refine integral_image_eq_integral_of_eq_abs_det_smul (hA.preimage hψ.continuous.measurable)
    (TauCeti.Complex.realChart_injective (q.plumbingMap_injective L)).injOn
    (fun w _ ↦ (hψd w).differentiableAt) fun w hw ↦ ?_
  rw [abs_of_nonneg (det_fderiv_realChart_plumbingMap_nonneg q L w)]
  exact ((mpullback_apply_pair (u ∘ realChart (q.plumbingMap L)) φ w _ _).symm.trans
    (mpullback_comp_apply_eq_det_smul φ (hψd w) (hu w hw))).trans
      (congrArg _ (mpullback_apply_pair u φ _ _ _))

/-- **The decomposition of a truncation along the capping family.** Let `f` be integrable over
the truncations of the pair of pants, and `T ≥ 0`. Suppose that the integrals of `f` over the
parts `s ≤ L/2` of the end `q` in the truncations `S_R`, `R ≤ T`, are at most `B₁` in norm, those
over parts of `s ≥ max (L/2) (L - T)` at most `B₂`, those over the parts `T < s ≤ L - T` of
truncations at most `B₃`, and those over the annuli beyond `T` of an end `r ≠ q` at most `B₄ r`.
Then the integrals of `f` over all truncations are bounded in terms of these constants, whatever
`L` is. -/
private theorem norm_setIntegral_preimage_truncation_le_of_capping {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ × ℝ → F} {q : Puncture} {L T : ℝ} (hT : 0 ≤ T)
    (hf : ∀ R, IntegrableOn f (Complex.equivRealProdCLM.symm ⁻¹' truncation R)) {B₁ B₂ B₃ : ℝ}
    {B₄ : Puncture → ℝ} (hB₃ : 0 ≤ B₃) (hB₄ : ∀ r, 0 ≤ B₄ r)
    (h₁ : ∀ R ≤ T, ‖∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation R ∩
      {z | (positiveEndCoord q z).1 ≤ L / 2}, f z‖ ≤ B₁)
    (h₂ : ∀ ⦃A : Set (ℝ × ℝ)⦄, MeasurableSet A → A ⊆ thricePuncturedSphereReal →
      (∀ z ∈ A, L / 2 ≤ (positiveEndCoord q z).1) → (∀ z ∈ A, L - T ≤ (positiveEndCoord q z).1) →
      ‖∫ z in A, f z‖ ≤ B₂)
    (h₃ : ∀ R, ‖∫ z in (Complex.equivRealProdCLM.symm ⁻¹' truncation R ∩
      {z | T < (positiveEndCoord q z).1}) ∩ {z | (positiveEndCoord q z).1 ≤ L - T}, f z‖ ≤ B₃)
    (h₄ : ∀ r, r ≠ q → ∀ R, T ≤ R → ‖∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation R ∩
      {z | T < (positiveEndCoord r z).1}, f z‖ ≤ B₄ r) (R : ℝ) :
    ‖∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation R, f z‖ ≤
      max (B₁ + B₂) (B₁ + B₂ + ∑ r, (B₃ + |B₂| + B₄ r)) := by
  have hTm (R : ℝ) := (isCompact_preimage_truncation R).measurableSet
  have hTS (R : ℝ) := preimage_truncation_subset_thricePuncturedSphereReal R
  have hle (b : ℝ) : MeasurableSet {z | (positiveEndCoord q z).1 ≤ b} :=
    measurableSet_le (measurable_positiveEndCoord q).fst measurable_const
  refine norm_setIntegral_preimage_truncation_le hT hf (fun R hR ↦ ?_) (fun r R hR ↦ ?_) R
  · -- The truncation splits at the middle circle `s = L/2` of the neck.
    rw [← integral_inter_add_sdiff (hle (L / 2)) (hf R)]
    refine norm_add_le_of_le (h₁ R hR) (h₂ ((hTm R).diff (hle _)) (sdiff_subset.trans (hTS R))
      (fun z hz ↦ (not_le.1 hz.2).le) fun z hz ↦ ?_)
    have hz₂ : L / 2 < (positiveEndCoord q z).1 := not_le.1 hz.2
    linarith [(mem_preimage_truncation_iff.1 hz.1).2 q]
  rcases eq_or_ne r q with rfl | hrq
  · -- The annuli of the end `q` consist of the neck and a part on the plane.
    have hm : MeasurableSet (Complex.equivRealProdCLM.symm ⁻¹' truncation R ∩
        {z | T < (positiveEndCoord r z).1}) :=
      (hTm R).inter (measurableSet_lt measurable_const (measurable_positiveEndCoord r).fst)
    rw [← integral_inter_add_sdiff (hle (L - T)) ((hf R).mono_set inter_subset_left)]
    refine (norm_add_le_of_le (h₃ R) ((h₂ (hm.diff (hle _))
      (sdiff_subset.trans (inter_subset_left.trans (hTS R))) (fun z hz ↦ ?_)
        fun z hz ↦ (not_le.1 hz.2).le).trans (le_abs_self B₂))).trans
          (le_add_of_nonneg_right (hB₄ r))
    have hz₁ : T < (positiveEndCoord r z).1 := hz.1.2
    have hz₂ : L - T < (positiveEndCoord r z).1 := not_le.1 hz.2
    linarith
  · exact (h₄ r hrq R hR).trans (le_add_of_nonneg_left (add_nonneg hB₃ (abs_nonneg _)))

variable [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M]

namespace IsNondegenerate

/-- **The bound on the pair of pants.** The integrals of a continuous two-form along solutions of
the capping family of energy at most `E₀`, over the parts `s ≤ L/2` of the truncation `S_T`, are
bounded uniformly in the neck length `L > 4`: the datum is the pair-of-pants datum there. -/
private theorem exists_forall_norm_setIntegral_capping_pants_le (hω : ω.IsNondegenerate)
    (hφ : IsSmoothForm I 0 φ) (hq : q ≠ inf) (hH : ∀ r, Periodic (H r) 1)
    (hHs : ∀ r, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 3 (uncurry (H r)))
    {Jb : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJb : ∀ α, ContinuousOn (almostComplexInChartAt I α Jb)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJbt : ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hω.symplecticFormAt x).Tames (Jb z x))
    (E₀ T : ℝ) :
    ∃ B, ∀ L, 4 < L → ∀ ⦃u : ℝ × ℝ → M⦄,
      MDifferentiableOn 𝓘(ℝ, ℝ × ℝ) I u thricePuncturedSphereReal →
      ∀ ⦃A : Set (ℝ × ℝ)⦄, MeasurableSet A →
      A ⊆ Complex.equivRealProdCLM.symm ⁻¹' truncation T →
      (∀ z ∈ A, (positiveEndCoord q z).1 ≤ L / 2) →
      (∀ z ∈ A, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jb z (u z))
        (ω.perturbedMFDeriv
          (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
            (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
            (Complex.equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap) →
      ∫⁻ z in A, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
          (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
          (Complex.equivRealProdCLM.symm z) x Complex.I) u z) ≤ ENNReal.ofReal E₀ →
      ‖∫ z in A, φ (u z)
        ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)]‖ ≤ B := by
  have hTS := preimage_truncation_subset_thricePuncturedSphereReal T
  have hX (v : ℂ) (α : M) := continuousOn_hamiltonianVectorFieldInChartAt_uncurry_const (R := Unit)
    (T := (univ ×ˢ (Complex.equivRealProdCLM.symm ⁻¹' truncation T)) ×ˢ (extChartAt I α).target)
    (hω.contDiffOn_hamiltonianVectorFieldInChartAt_pairOfPantsPerturbation hH hHs v α).continuousOn
    fun p hp ↦ ⟨hTS hp.1.2, hp.2⟩
  obtain ⟨B, hB⟩ := hω.exists_forall_norm_setIntegral_le_of_floer_of_isCompact hφ
    (isCompact_univ.prod (isCompact_preimage_truncation T)) (hX 1) (hX Complex.I)
    (J := fun (_ : Unit) ↦ Jb) (fun α ↦ continuousOn_almostComplexInChartAt_uncurry_const
      (hJb α) fun p hp ↦ ⟨hTS hp.1.2, hp.2⟩) (fun p hp ↦ hJbt _ (hTS hp.2)) E₀
  refine ⟨B, fun L hL u hu A hA hAT hAL hfl hE ↦ hB (p := ()) hA (fun z hz ↦ ⟨mem_univ _, hAT hz⟩)
    (fun z hz ↦ hu.mdifferentiableAt (isOpen_thricePuncturedSphereReal.mem_nhds (hTS (hAT hz))))
    (fun z hz ↦ ?_) ?_⟩
  · rw [← (perturbedMFDeriv_and_floerEnergyDensity_plumbedPerturbation_eq (H := H) (L := L) ω hq u
      ((hAL z hz).trans (by linarith))).1]
    exact hfl z hz
  · refine (setLIntegral_congr_fun hA fun z hz ↦ ?_).trans_le hE
    simp only [(perturbedMFDeriv_and_floerEnergyDensity_plumbedPerturbation_eq (H := H) (L := L)
      ω hq u ((hAL z hz).trans (by linarith))).2]

/-- **The bound on the plane.** The integrals of a continuous two-form along solutions of the
capping family of energy at most `E₀`, over the parts `s ≥ max (L/2) (L - T)` of the end `q`, are
bounded uniformly in the neck length `L > 4`: in the plumbing chart these are parts of a fixed disc
of the plane, where the datum is the negative plane datum. -/
private theorem exists_forall_norm_setIntegral_capping_plane_le (hω : ω.IsNondegenerate)
    (hφ : IsSmoothForm I 0 φ) (hq : q ≠ inf) (hH : ∀ r, Periodic (H r) 1)
    (hHs : ∀ r, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 3 (uncurry (H r)))
    {Ja : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJa : ∀ α, ContinuousOn (almostComplexInChartAt I α Ja) (univ ×ˢ (extChartAt I α).target))
    (hJat : ∀ w x, (hω.symplecticFormAt x).Tames (Ja w x)) (E₀ T : ℝ) :
    ∃ B, ∀ L, 4 < L → ∀ ⦃u : ℝ × ℝ → M⦄,
      MDifferentiableOn 𝓘(ℝ, ℝ × ℝ) I u thricePuncturedSphereReal →
      ∀ ⦃A : Set (ℝ × ℝ)⦄, MeasurableSet A → A ⊆ thricePuncturedSphereReal →
      (∀ z ∈ A, L / 2 ≤ (positiveEndCoord q z).1) → (∀ z ∈ A, L - T ≤ (positiveEndCoord q z).1) →
      (∀ w, realChart (q.plumbingMap L) w ∈ A → (positiveEndCoord inf w).1 ≤ L / 2 →
        IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (Ja w (u (realChart (q.plumbingMap L) w)))
        (ω.perturbedMFDeriv
          (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
            (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
            (Complex.equivRealProdCLM.symm z) x Complex.I)
          u (realChart (q.plumbingMap L) w)).toLinearMap) →
      ∫⁻ z in A, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
          (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
          (Complex.equivRealProdCLM.symm z) x Complex.I) u z) ≤ ENNReal.ofReal E₀ →
      ‖∫ z in A, φ (u z)
        ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)]‖ ≤ B := by
  -- The disc `‖w‖ ≤ 2 exp (2πT)` of the plane.
  set D : Set (ℝ × ℝ) :=
    Complex.equivRealProdCLM.symm ⁻¹' Metric.closedBall 0 (2 * Real.exp (2 * Real.pi * T))
  have hD : IsCompact D := Complex.equivRealProdCLM.symm.toHomeomorph.isCompact_preimage.2
    (isCompact_closedBall _ _)
  have hX (v : ℂ) (α : M) := continuousOn_hamiltonianVectorFieldInChartAt_uncurry_const (R := Unit)
    (T := (univ ×ˢ D) ×ˢ (extChartAt I α).target)
    (hω.contDiffOn_hamiltonianVectorFieldInChartAt_negativePlanePerturbation (hH q) (hHs q) v
      α).continuousOn fun p hp ↦ ⟨mem_univ _, hp.2⟩
  obtain ⟨B, hB⟩ := hω.exists_forall_norm_setIntegral_le_of_floer_of_isCompact hφ
    (isCompact_univ.prod hD) (hX 1) (hX Complex.I)
    (J := fun (_ : Unit) ↦ Ja) (fun α ↦ continuousOn_almostComplexInChartAt_uncurry_const
      (hJa α) fun p hp ↦ ⟨mem_univ _, hp.2⟩) (fun p _ ↦ hJat _) E₀
  refine ⟨B, fun L hL u hu A hA hAS hAL hAT hfl hE ↦ ?_⟩
  have hHs₁ (r : Puncture) := (hHs r).of_le (show (1 : WithTop ℕ∞) ≤ 3 by norm_num)
  set ψ := realChart (q.plumbingMap L)
  have hψ : ContDiff ℝ 1 ψ := contDiff_realChart_plumbingMap q L
  have hψd (w : ℝ × ℝ) : DifferentiableAt ℝ ψ w := hψ.differentiable one_ne_zero w
  have hinj : InjOn ψ (ψ ⁻¹' A) :=
    (TauCeti.Complex.realChart_injective (q.plumbingMap_injective L)).injOn
  have hAm : MeasurableSet (ψ ⁻¹' A) := hA.preimage hψ.continuous.measurable
  have himg : ψ '' (ψ ⁻¹' A) = A :=
    image_preimage_eq A (rightInverse_realChart_plumbingMap q L).surjective
  have hht (w : ℝ × ℝ) (hw : ψ w ∈ A) := fst_positiveEndCoord_realChart_plumbingMap hq (hAS hw)
  have hwL (w : ℝ × ℝ) (hw : ψ w ∈ A) :
      inf.endSign * (inf.endCoord (Complex.equivRealProdCLM.symm w)).re ≤ L / 2 := by
    rw [endSign_inf, neg_one_mul]
    linarith [hAL _ hw, (hht w hw).2]
  have hud (w : ℝ × ℝ) (hw : ψ w ∈ A) : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (ψ w) :=
    hu.mdifferentiableAt (isOpen_thricePuncturedSphereReal.mem_nhds (hAS hw))
  have hdet (w : ℝ × ℝ) : |(fderiv ℝ ψ w).det| = (fderiv ℝ ψ w).det :=
    abs_of_nonneg (det_fderiv_realChart_plumbingMap_nonneg q L w)
  -- The integral of `u^* φ` over `A` is that of `(u ∘ ψ)^* φ` over `ψ⁻¹(A)`, a part of the disc.
  rw [setIntegral_apply_mfderiv_eq_comp_realChart_plumbingMap hA hud]
  refine hB (p := ()) hAm (fun w hw ↦ ⟨mem_univ _, ?_⟩)
    (fun w hw ↦ (hud w hw).comp w (hψd w).mdifferentiableAt)
    (fun w hw ↦ ω.isComplexLinearMap_perturbedMFDeriv_comp_realChart_plumbingMap_single_inf hq hH
      hHs₁ hL (hwL w hw) (hud w hw) (hfl w hw (by rw [fst_positiveEndCoord]; exact hwL w hw))) ?_
  · rw [mem_preimage, mem_closedBall_zero_iff, ← not_lt, ← lt_neg_re_endCoord_inf_iff (hht w hw).1]
    linarith [hAT _ hw, (hht w hw).2]
  · rw [← lintegral_ofReal_image_eq_lintegral_ofReal_of_eq_abs_det_mul hAm hinj
      (fun w _ ↦ hψd w) fun w hw ↦ ?_, himg]
    · exact hE
    · rw [hdet]
      exact ω.floerEnergyDensity_comp_realChart_plumbingMap_single_inf hq hH hHs₁ hL (hwL w hw)
        (hud w hw)

/-- **The bound on the neck.** The integrals of a closed two-form along solutions of the capping
family of energy at most `E₀`, over the parts `T < s ≤ L - T` of the end `q` and of a truncation,
for `T = a + 1`, are bounded uniformly in the neck length `L`, if the structures are `J_q(t)` for
`a < s < L - a`: these are annuli in a Floer cylinder of `H_q(t) dt`. -/
private theorem exists_forall_norm_setIntegral_capping_neck_le (hω : ω.IsNondegenerate)
    (hφ : IsSmoothForm I 1 φ) (hdφ : mextDeriv φ = 0) (hq : q ≠ inf) (hH : Periodic (H q) 1)
    (hHs : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 3 (uncurry (H q)))
    {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ Jq z.2)
      (univ ×ˢ (extChartAt I α).target))
    (hJp : Periodic Jq 1) (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x))
    (hiso : ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      ∀ᶠ p in 𝓝 (y 0), ∀ y' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
        y' 0 = p → y' = y) (E₀ : ℝ) {a : ℝ} (ha : 2 ≤ a) :
    ∃ B, 0 ≤ B ∧ ∀ ⦃L : ℝ⦄ ⦃J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄,
      (∀ ζ : ℝ × ℝ, a < ζ.1 → ζ.1 < L - a → J (positiveEndChart q ζ) = Jq ζ.2) →
      ∀ ⦃u : ℝ × ℝ → M⦄, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u thricePuncturedSphereReal →
      (∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z)) (ω.perturbedMFDeriv
          (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
            (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
            (Complex.equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap) →
      ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
          (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
          (Complex.equivRealProdCLM.symm z) x Complex.I) u z) ≤ ENNReal.ofReal E₀ →
      ∀ R, ‖∫ z in (Complex.equivRealProdCLM.symm ⁻¹' truncation R ∩
          {z | a + 1 < (positiveEndCoord q z).1}) ∩ {z | (positiveEndCoord q z).1 ≤ L - (a + 1)},
        φ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)]‖ ≤ B := by
  have : IsManifold I 1 M := IsManifold.of_le (n := (⊤ : ℕ∞)) (by simp)
  obtain ⟨B, hB⟩ := hω.exists_forall_norm_setIntegral_annulus_le_of_floer_of_lt hφ hdφ q hH hHs hJ
    hJp hJt hiso E₀
  refine ⟨max B 0, le_max_right _ _, fun L J hJL u hu hfl hE R ↦ ?_⟩
  -- The part of the neck lies in the truncation at the height `min R (L - T)`.
  have hset : (Complex.equivRealProdCLM.symm ⁻¹' truncation R ∩
      {z | a + 1 < (positiveEndCoord q z).1}) ∩ {z | (positiveEndCoord q z).1 ≤ L - (a + 1)} =
        Complex.equivRealProdCLM.symm ⁻¹' truncation (min R (L - (a + 1))) ∩
          {z | a + 1 < (positiveEndCoord q z).1} := by
    ext z
    simp only [mem_inter_iff, mem_preimage_truncation_iff, mem_ofPred_eq, le_min_iff]
    refine ⟨fun ⟨⟨⟨hz, hR⟩, hT⟩, hL⟩ ↦ ⟨⟨hz, fun r ↦ ⟨hR r, ?_⟩⟩, hT⟩,
      fun ⟨⟨hz, h⟩, hT⟩ ↦ ⟨⟨⟨hz, fun r ↦ (h r).1⟩, hT⟩, (h q).2⟩⟩
    rcases eq_or_ne q r with rfl | hr
    · exact hL
    · linarith [fst_positiveEndCoord_nonpos_of_ne hr (z := z) (by linarith)]
  rw [hset]
  rcases le_or_gt (a + 1) (min R (L - (a + 1))) with h | h
  · obtain ⟨h₁, h₂⟩ := isComplexLinearMap_and_setLIntegral_le_comp_positiveEndChart_neck (ω := ω) hq
      hH (fun t ↦ (hHs.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable three_ne_zero) ha
      hJL (hu.mdifferentiableOn three_ne_zero) hfl
    exact (hB hu (by linarith) h₁ (h₂.trans hE) (lt_add_one a) h
      ((min_le_right _ _).trans_lt (by linarith))).trans (le_max_left _ _)
  · have hempty : Complex.equivRealProdCLM.symm ⁻¹' truncation (min R (L - (a + 1))) ∩
        {z | a + 1 < (positiveEndCoord q z).1} = ∅ := eq_empty_of_forall_notMem fun z hz ↦
      (((mem_preimage_truncation_iff.1 hz.1).2 q).trans_lt h).not_gt hz.2
    rw [hempty, setIntegral_empty, norm_zero]
    exact le_max_right _ _

/-- **The bound on the other ends.** The integrals of a closed two-form along solutions of the
capping family of energy at most `E₀`, over the annuli beyond the height `a + 1` of an end `r ≠ q`,
are bounded uniformly in the neck length `L ≥ 0`: beyond the height `2` the datum is `H_r(t) dt`. -/
private theorem exists_forall_norm_setIntegral_capping_end_le (hω : ω.IsNondegenerate)
    (hφ : IsSmoothForm I 1 φ) (hdφ : mextDeriv φ = 0) (hq : q ≠ inf) (r : Puncture)
    (hH : Periodic (H r) 1) (hHs : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 3 (uncurry (H r)))
    {Jr : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ Jr z.2)
      (univ ×ˢ (extChartAt I α).target))
    (hJp : Periodic Jr 1) (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (Jr t x))
    (hiso : ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H r t)) 1,
      ∀ᶠ p in 𝓝 (y 0), ∀ y' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H r t)) 1,
        y' 0 = p → y' = y) (E₀ : ℝ) {a : ℝ} (ha : 2 ≤ a) :
    ∃ B, 0 ≤ B ∧ ∀ ⦃L : ℝ⦄, 0 ≤ L → r ≠ q →
      ∀ ⦃J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄,
      (∀ ζ : ℝ × ℝ, a < ζ.1 → J (positiveEndChart r ζ) = Jr ζ.2) →
      ∀ ⦃u : ℝ × ℝ → M⦄, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u thricePuncturedSphereReal →
      (∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z)) (ω.perturbedMFDeriv
          (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
            (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
            (Complex.equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap) →
      ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
          (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
          (Complex.equivRealProdCLM.symm z) x Complex.I) u z) ≤ ENNReal.ofReal E₀ →
      ∀ R, a + 1 ≤ R → ‖∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation R ∩
          {z | a + 1 < (positiveEndCoord r z).1},
        φ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)]‖ ≤ B := by
  obtain ⟨B, hB⟩ := hω.exists_forall_norm_setIntegral_annulus_le_of_floer hφ hdφ r hH hHs hJ hJp hJt
    hiso E₀
  refine ⟨max B 0, le_max_right _ _, fun L hL hrq J hJr u hu hfl hE R hR ↦ ?_⟩
  obtain ⟨h₁, h₂⟩ := isComplexLinearMap_and_setLIntegral_le_comp_positiveEndChart_of_eventuallyEq
    (ω := ω) (q := r) (T₀ := 2) (v := u)
    (fun w x hw ↦ plumbedPerturbation_eq_smul_endAngularForm_of_ne (Ha := Pi.single inf (H q))
      hq hL hrq hw x) hH
    (fun t ↦ (hHs.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable three_ne_zero)
    isOpen_thricePuncturedSphereReal (hu.mdifferentiableOn three_ne_zero) ha
    (fun ζ hζ ↦ positiveEndChart_mem_thricePuncturedSphereReal (by linarith)) hJr hfl
    fun _ _ ↦ .rfl
  exact (hB hu (by linarith) h₁ (h₂.trans hE) (lt_add_one a) hR).trans (le_max_left _ _)

/-- **Closed two-forms over the capping families at bounded energy.** Let `ω` be a nondegenerate
two-form on a closed manifold `M`, let `H_r` be `C³` Hamiltonians of period one whose one-periodic
orbits are isolated, and let `K_L`, `L > 4`, be the data of the capping family which plumbs the
negative plane with Hamiltonian `H_q` into the input end `q` of the pair of pants with Hamiltonians
`H`. Let `J_L` be structures which on the part `s ≤ L/2` of the end `q` and off that end are `C²`
structures `J^b` on the pair of pants, and on the part `s ≥ L/2`, read in the plumbing chart, are
continuous structures `J^a` on the plane, both tamed by `ω`; on every end of the pair of pants let
`J^b` be `J_r(t)` beyond the height `T₀`. The capping structures
`TauCeti.SmoothTwoForm.Compatible.cappingAlmostComplex` are of this form, with the pair-of-pants and
the negative plane structures as `J^b` and `J^a`
(`TauCeti.SmoothTwoForm.Compatible.cappingAlmostComplex_of_re_endCoord_le`,
`TauCeti.SmoothTwoForm.Compatible.cappingAlmostComplex_plumbingMap`).

Then for every closed `C¹` two-form `φ` on `M` and every `E₀` there is a constant `B` such that
`‖∫_{S_R} u^* φ‖ ≤ B` for every neck length `L > 4`, every solution `u` of the Floer equation
`(du - X_{K_L})^{0,1} = 0` for `J_L` on `S` of energy at most `E₀`, and every truncation `S_R`. -/
theorem exists_forall_norm_setIntegral_plumbedPerturbation_single_inf_le_of_floer
    (hω : ω.IsNondegenerate) (hφ : IsSmoothForm I 1 φ) (hdφ : mextDeriv φ = 0) (hq : q ≠ inf)
    (hH : ∀ r, Periodic (H r) 1) (hHs : ∀ r, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 3 (uncurry (H r)))
    {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Ja Jb : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJa : ∀ α, ContinuousOn (almostComplexInChartAt I α Ja) (univ ×ˢ (extChartAt I α).target))
    (hJat : ∀ w x, (hω.symplecticFormAt x).Tames (Ja w x))
    (hJb : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jb)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJbt : ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hω.symplecticFormAt x).Tames (Jb z x))
    (hJJb : ∀ L, 4 < L → ∀ z ∈ thricePuncturedSphereReal, (positiveEndCoord q z).1 ≤ L / 2 →
      J L z = Jb z)
    (hJJa : ∀ L, 4 < L → ∀ w, realChart (q.plumbingMap L) w ∈ thricePuncturedSphereReal →
      (positiveEndCoord inf w).1 ≤ L / 2 → J L (realChart (q.plumbingMap L) w) = Ja w)
    {T₀ : ℝ} {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ r s t x, T₀ ≤ s → Jb (positiveEndChart r (s, t)) x = Jq r t x)
    (hiso : ∀ r, ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H r t)) 1,
      ∀ᶠ p in 𝓝 (y 0), ∀ y' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H r t)) 1,
        y' 0 = p → y' = y) (E₀ : ℝ) :
    ∃ B, ∀ L, 4 < L → ∀ ⦃u : ℝ × ℝ → M⦄,
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u thricePuncturedSphereReal →
      (∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J L z (u z)) (ω.perturbedMFDeriv
          (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
            (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
            (Complex.equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap) →
      ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
          (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
          (Complex.equivRealProdCLM.symm z) x Complex.I) u z) ≤ ENNReal.ofReal E₀ →
      ∀ R, ‖∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation R,
        φ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)]‖ ≤ B := by
  have : IsManifold I 1 M := IsManifold.of_le (n := (⊤ : ℕ∞)) (by simp)
  have hφ₀ : IsSmoothForm I 0 φ := hφ.of_le (by norm_num)
  set a := max T₀ 3
  have ha : 3 ≤ a := le_max_right _ _
  -- The end structures are those of `J^b` along the circles at the height `a`.
  have hmem (r : Puncture) (t : ℝ) : positiveEndChart r (a, t) ∈ thricePuncturedSphereReal :=
    positiveEndChart_mem_thricePuncturedSphereReal (by simp only; linarith)
  have hJq (r : Puncture) (t : ℝ) (x : M) : Jb (positiveEndChart r (a, t)) x = Jq r t x :=
    hJe r a t x (le_max_left _ _)
  have hJqs (r : Puncture) := contDiffOn_almostComplexInChartAt_of_contDiff_comp hJb
    ((contDiff_positiveEndChart r 2).comp (contDiff_const.prodMk contDiff_id)) (hmem r) (hJq r)
  have hJqp (r : Puncture) : Periodic (Jq r) 1 := fun t ↦ funext fun x ↦ by
    rw [← hJq, ← hJq, positiveEndChart_add_one]
  have hJqt (r : Puncture) (t : ℝ) (x : M) : (hω.symplecticFormAt x).Tames (Jq r t x) :=
    hJq r t x ▸ hJbt _ (hmem r t) x
  obtain ⟨B₁, hB₁⟩ := hω.exists_forall_norm_setIntegral_capping_pants_le hφ₀ hq hH hHs
    (fun α ↦ (hJb α).continuousOn) hJbt E₀ (a + 1)
  obtain ⟨B₂, hB₂⟩ := hω.exists_forall_norm_setIntegral_capping_plane_le hφ₀ hq hH hHs hJa hJat E₀
    (a + 1)
  obtain ⟨B₃, hB₃₀, hB₃⟩ := hω.exists_forall_norm_setIntegral_capping_neck_le hφ hdφ hq (hH q)
    (hHs q) (hJqs q) (hJqp q) (hJqt q) (hiso q) E₀ (a := a) (by linarith)
  choose B₄ hB₄₀ hB₄ using fun r ↦ hω.exists_forall_norm_setIntegral_capping_end_le hφ hdφ hq r
    (hH r) (hHs r) (hJqs r) (hJqp r) (hJqt r) (hiso r) E₀ (a := a) (by linarith)
  refine ⟨max (B₁ + B₂) (B₁ + B₂ + ∑ r, (B₃ + |B₂| + B₄ r)), fun L hL u hu hfl hE ↦ ?_⟩
  have hud := hu.mdifferentiableOn three_ne_zero
  have hTS (R : ℝ) := preimage_truncation_subset_thricePuncturedSphereReal R
  refine norm_setIntegral_preimage_truncation_le_of_capping (q := q) (L := L) (T := a + 1)
    (by linarith)
    (integrableOn_preimage_truncation_apply_mfderiv hφ₀ (hu.of_le (by norm_num))) hB₃₀ hB₄₀
    (fun R hR ↦ ?_) (fun A hA hAS hAL hAT ↦ ?_) (fun R ↦ ?_) fun r hrq R hR ↦ ?_
  · exact hB₁ L hL hud ((isCompact_preimage_truncation R).measurableSet.inter
      (measurableSet_le (measurable_positiveEndCoord q).fst measurable_const))
      (fun z hz ↦ truncation_mono hR hz.1) (fun z hz ↦ hz.2)
      (fun z hz ↦ by rw [← hJJb L hL z (hTS R hz.1) hz.2]; exact hfl z (hTS R hz.1))
      ((lintegral_mono_set (inter_subset_left.trans (hTS R))).trans hE)
  · exact hB₂ L hL hud hA hAS hAL hAT
      (fun w hw hwL ↦ by rw [← hJJa L hL w (hAS hw) hwL]; exact hfl _ (hAS hw))
      ((lintegral_mono_set hAS).trans hE)
  · exact hB₃ (fun ζ h₁ h₂ ↦ cappingStructure_positiveEndChart_eq hq hJJb hJJa (hJe q) hL h₁.le
      h₂.le) hu hfl hE R
  · -- The other ends do not meet the end `q`.
    refine hB₄ r (by linarith) hrq (fun ζ hζ ↦ ?_) hu hfl hE R hR
    have h := fst_positiveEndCoord_nonpos_of_ne hrq (z := positiveEndChart r ζ)
      (by rw [fst_positiveEndCoord_positiveEndChart]; linarith)
    rw [hJJb L hL _ (positiveEndChart_mem_thricePuncturedSphereReal (by linarith)) (by linarith)]
    exact funext fun x ↦ hJe r ζ.1 ζ.2 x ((le_max_left _ _).trans hζ.le)

end IsNondegenerate

end TauCeti.SmoothTwoForm
