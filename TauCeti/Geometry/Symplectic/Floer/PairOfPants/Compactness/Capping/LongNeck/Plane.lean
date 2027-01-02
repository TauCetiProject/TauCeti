/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Capping.LongNeck
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LongNeck.Plane
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import TauCeti.Analysis.Complex.EquivRealProd
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Capping.End
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Output
import TauCeti.Analysis.SpecialFunctions.SmoothLowerTruncation
import TauCeti.Geometry.Symplectic.Floer.Manifold.Germ
import TauCeti.Geometry.Symplectic.Floer.Manifold.Pullback
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence.Congr

/-!
# Compactness on the inserted plane of the capping families

The unit property of the pair-of-pants product is proved with the *capping families*: plumbing the
negative PSS plane with Hamiltonian `H_q` into an input end `q ∈ {0, 1}` of the pair of pants
`S = ℂ ∖ {0, 1}` with Hamiltonians `H_0`, `H_1`, `H_∞`, along a neck of length `L`, gives the datum
`K_L = TauCeti.Floer.plumbedPerturbation (Pi.single ∞ H_q) H q L` on the capped cylinder
`ℂ ∖ {c_q'}`, where `q'` is the other input. As `L → ∞` the capped cylinder breaks into the pair of
pants and the inserted plane, read through the plumbing chart `ψ_L` of the end `q`.
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Capping.LongNeck.Global` proves that
the solutions converge on the whole inserted plane off a set of bubbling points meeting every
compact set in finitely many points; its energy thresholds depend on the compact set, so it does
not bound the number of bubbling points. This file reads the inserted plane in the end coordinates
`z = (s, t)` of its end at `∞`, through the end chart `φ_∞` of that end (`TauCeti.Floer.endChart`),
and shows that there the bubbling points are finitely many up to the period in `t`, with a
threshold that depends only on the data.

* **The data in end coordinates.** By
  `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Capping.End`, the negative plane datum of `H`
  pulls back along `φ_∞` to the datum `β(-s - 1) H(t) dt` of the negative PSS plane in its end
  coordinates (`TauCeti.Floer.perturbationPullback_endChart_inf_negativePlanePerturbation`, with
  `TauCeti.Floer.PSSPlane.endComponent`). Since `φ_∞` is holomorphic, a solution of the plane
  equation read through `φ_∞` solves the equation of these data
  (`isComplexLinearMap_perturbedMFDeriv_comp_endChart_inf_negativePlanePerturbation` in the
  namespace `TauCeti.SmoothTwoForm`), and its energy density is the Jacobian of `φ_∞` times that of
  the solution (`floerEnergyDensity_comp_endChart_inf_negativePlanePerturbation` in the same
  namespace), so on a band of angular width one the energy over a region is the energy over its
  image (`integral_floerEnergyDensity_image_endChart_inf_negativePlanePerturbation` in the
  namespace `TauCeti.SmoothTwoForm`).
* **The capping family in end coordinates.** On the disc `‖w‖ ≤ 2 exp (2π (L - 2)/2)` of the plane,
  which `ψ_L` carries into the capped cylinder, `u ∘ ψ_L` solves the equation of the negative plane
  datum (`isComplexLinearMap_perturbedMFDeriv_comp_realChart_plumbingMap_single_inf` in the
  namespace `TauCeti.SmoothTwoForm`) with energy at most that of `u`. In end coordinates this disc
  is the half-cylinder `s ≥ -(L - 2)/2`. So the readings `wₖ = uₖ ∘ ψ_{Lₖ} ∘ φ_∞` of solutions
  `uₖ` of the capping family with `Lₖ → ∞` solve the plane equation in end coordinates on
  half-cylinders that exhaust the cylinder, with energy at most the energy bound of the `uₖ` on the
  half-strips.

Compactness on half-cylinders for the fixed plane data, whose threshold does not depend on the
translation
(`exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_translates_negative_endComponent` in
the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`), then gives a subsequence converging on the
whole cylinder of end coordinates off the translates `Z + (0, n)` of a finite set `Z` of the strip,
with `#Z * δ ≤ E₀`
(`exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_translates_capping_plane` in the
same namespace). The theorem for the plane data asks for maps that are smooth on the whole
cylinder, while `wₖ` is only smooth on its half-cylinder, since the plane meets the other input
`c_q'` beyond it. It is therefore applied to `wₖ` precomposed with a smooth truncation of the
longitudinal coordinate (`TauCeti.smoothLowerTruncation`), which agrees with `wₖ` near the
half-cylinder; since the half-cylinders eventually contain every region bounded below, the
conclusions hold for `wₖ` itself, with the bound on the energy densities over a compact set holding
for all large `k`.

This is the counterpart for the capping families of
`exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_translates_cappedComparison_plane`, for
the PSS plane pieces of the comparison family.

**Regularity and energy of the limit.** For smooth solutions, the regularity and energy theorem for
the fixed plane data on half-cylinders
(`exists_pos_forall_tendsto_setIntegral_ball_off_translates_negative_endComponent` in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`) applies to the same truncated readings. Along one
subsequence the limit `v` is then `C¹` off the translates of `Z`, the readings converge to it in
`C¹` in the charts of `M`, it solves there the Floer equation of the negative PSS plane datum of
`H_q` for the negative plane structure, its energy density is integrable over the strip, every
point of `Z` carries a mass at least `δ`, and the energy of `v` and the masses together are at most
`E₀` (`exists_pos_forall_tendsto_setIntegral_ball_off_translates_capping_plane` in the same
namespace). The readings and their truncations agree beyond a height that tends to `-∞` along the
sequence, which carries each conclusion over to the readings themselves.

**The orbit at the end of the limit.** Towards the neck, `s → -∞`, the plane datum is `H_q(t) dt`
with the end structures `J_q(t)`. A finite-energy solution of this kind converges along its whole
end to a `1`-periodic orbit when the orbits of the end Hamiltonian are nondegenerate
(`exists_mem_periodicSolutions_tendstoUniformly_atBot_of_floer_negative_endComponent` in the same
namespace). So, for `C⁴` Hamiltonians with nondegenerate orbits and `C³` end structures, the limit
on the inserted plane converges as `s → -∞`, uniformly in `t`, to an orbit of `H_q`
(`exists_pos_forall_tendstoUniformly_atBot_off_translates_capping_plane` in the same namespace):
the asymptotic orbit of the inserted plane of the broken configuration. These are the counterparts
for the capping families of
`exists_pos_forall_tendsto_setIntegral_ball_off_translates_cappedComparison_plane` and of the orbit
part of `exists_pos_forall_tendstoUniformly_atBot_and_isBubbleTree_cappedComparison_plane`, whose
bubble trees at the bubbling points have no counterpart here.

The pole `0` of the inserted plane is not a point of its end coordinates, and it is not treated
here; nor are the bubbles at the points of `Z`. The Floer cylinders that break off along the neck
between the end orbit of the plane limit and the end orbit of the pair-of-pants limit at `q` are
those of the plumbed datum, with `Pi.single ∞ H_q` as inserted Hamiltonians
(`exists_pos_forall_exists_mem_periodicSolutions_subseq_off_translates_plumbedPerturbation_neck`
in the same namespace), with the capping structures along the neck given by
`TauCeti.SmoothTwoForm.Compatible.cappingAlmostComplex_positiveEndChart`.

## Main results

In the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`:

* `exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_translates_capping_plane`: at the
  long-neck end of a capping family, the inserted plane read in its end coordinates has finitely
  many bubbling points up to the period, with a threshold depending only on the data.
* `exists_pos_forall_tendsto_setIntegral_ball_off_translates_capping_plane`: for smooth solutions,
  the limit on the inserted plane is a `C¹` solution of finite energy off these points, with masses
  at the bubbling points accounting for the energy.
* `exists_pos_forall_tendstoUniformly_atBot_off_translates_capping_plane`: for nondegenerate
  orbits, the limit converges to a `1`-periodic orbit of `H_q` along the end facing the neck.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6
  (bubbling off finitely many points on a noncompact domain).
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1, on the convergence of finite-energy Floer solutions to periodic
  orbits at ends with nondegenerate orbits.
-/

public section

open Bundle Complex Filter Function MeasureTheory Metric Set Topology
open TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open TauCeti.Complex (realChart)
open scoped Manifold NNReal Real

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {q : Puncture} {Hb : Puncture → ℝ → M → ℝ}
  {J₀ : SmoothAlmostComplexStructure I M} {e : M → F}

/-! ### The inserted plane in end coordinates -/

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] in
/-- A `C¹` map `u` on the capped cylinder is differentiable at the image under `ψ_L ∘ φ_∞` of every
point `(s, t)` of the end at `∞` with `s ≥ -L/2`, and so is `u ∘ ψ_L` at its image under `φ_∞`. -/
private theorem mdifferentiableAt_realChart_plumbingMap_endChart_inf (hq : q ≠ inf) {L : ℝ}
    (hL : 4 < L) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u {z | equivRealProdCLM.symm z = q.endCenter ∨
      equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1})
    {z : ℝ × ℝ} (hz : -(L / 2) ≤ z.1) :
    MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (realChart (q.plumbingMap L) (endChart inf z)) ∧
      MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (u ∘ realChart (q.plumbingMap L)) (endChart inf z) := by
  have hψP := equivRealProdCLM_symm_realChart_plumbingMap_eq_endCenter_or (L := L) hq
    (by linarith) (w := endChart inf z) (by rw [endSign_mul_re_endCoord_endChart_inf]; linarith)
  have hud : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (realChart (q.plumbingMap L) (endChart inf z)) :=
    (hu.contMDiffAt ((isOpen_setOf_eq_endCenter_or_ne_zero_and_ne_one q).mem_nhds
      hψP)).mdifferentiableAt one_ne_zero
  exact ⟨hud, hud.comp _ ((contDiff_realChart_plumbingMap q L (n := 1)).differentiable
    one_ne_zero _).mdifferentiableAt⟩

omit [I.Boundaryless] [CompactSpace M] in
/-- **The capping family on the inserted plane, in end coordinates.** Let `u` solve the Floer
equation of the capping datum `K_L`, `L > 4`, on the capped cylinder for structures `Jk` which on
the image under the plumbing chart `ψ_L` of the disc `‖w‖ ≤ 2 exp (2π (L - 2)/2)` of the plane are
the negative plane structures of the end family `Jq`. At a point `z = (s, t)` of the end at `∞` with
`s ≥ -(L - 2)/2`, the map `u ∘ ψ_L ∘ φ_∞` solves the Floer equation of the negative PSS plane datum
of `Hb q` in its end coordinates, for the negative plane structure at `φ_∞(z)`. -/
private theorem isComplexLinearMap_comp_endChart_inf_capping (h₀ : ω.Compatible J₀)
    (hq : q ≠ inf) {Jq : ℝ → SmoothAlmostComplexStructure I M} (hJq : ∀ t, ω.Tames (Jq t))
    (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (Hb r))) {L : ℝ} (hL : 4 < L)
    {u : ℝ × ℝ → M} (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u {z | equivRealProdCLM.symm z = q.endCenter ∨
      equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1})
    {Jk : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hfl : ∀ z, equivRealProdCLM.symm z = q.endCenter ∨
        equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jk z (u z))
        (ω.perturbedMFDeriv
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q L
            (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q L
            (equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap)
    (hJk : ∀ w, ‖equivRealProdCLM.symm w‖ ≤ 2 * Real.exp (2 * π * ((L - 2) / 2)) →
      Jk (realChart (q.plumbingMap L) w) =
        (h₀.negativePlaneAlmostComplex Jq hJq (equivRealProdCLM.symm w)).almostComplexStructureAt)
    {z : ℝ × ℝ} (hz : -((L - 2) / 2) ≤ z.1) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      ((h₀.negativePlaneAlmostComplex Jq hJq
        (inf.cylindricalEndLift (equivRealProdCLM.symm z))).almostComplexStructureAt
          (u (realChart (q.plumbingMap L) (endChart inf z))))
      (ω.perturbedMFDeriv (PSSPlane.negative.endComponent (Hb q) 1)
        (PSSPlane.negative.endComponent (Hb q) Complex.I)
        (fun z ↦ u (realChart (q.plumbingMap L) (endChart inf z))) z).toLinearMap := by
  have hwL : inf.endSign * (inf.endCoord (equivRealProdCLM.symm (endChart inf z))).re ≤ L / 2 := by
    rw [endSign_mul_re_endCoord_endChart_inf]
    linarith
  have hψP := equivRealProdCLM_symm_realChart_plumbingMap_eq_endCenter_or hq (by linarith) hwL
  obtain ⟨hud, hud'⟩ := mdifferentiableAt_realChart_plumbingMap_endChart_inf hq hL hu
    (z := z) (by linarith)
  -- On the plane the structure is the negative plane structure, at the point `φ_∞(z)`.
  have h := hfl _ hψP
  rw [hJk _ (norm_equivRealProdCLM_symm_endChart_inf_le hz), equivRealProdCLM_symm_endChart] at h
  -- Read the capping datum on the plane, then the plane datum in end coordinates.
  have hplane := ω.isComplexLinearMap_perturbedMFDeriv_comp_realChart_plumbingMap_single_inf hq hHb
    hHbs hL hwL hud h
  exact ω.isComplexLinearMap_perturbedMFDeriv_comp_endChart_inf_negativePlanePerturbation (hHb q)
    (hHbs q) hud' hplane

omit [I.Boundaryless] [CompactSpace M] in
/-- **The energy of the inserted plane in end coordinates.** For a `C¹` map `u` on the capped
cylinder whose Floer energy for the capping datum `K_L`, `L > 4`, is at most `E₀`, the energy
density of `u ∘ ψ_L ∘ φ_∞` for the negative PSS plane datum of `Hb q` in end coordinates is
integrable over the half-strip `[σ, ∞) × [0, 1)`, for `σ ≥ -(L - 2)/2`, with integral at most
`E₀`. -/
private theorem integrableOn_and_setIntegral_comp_endChart_inf_capping_le
    (hω : ω.IsNondegenerate) (hq : q ≠ inf) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (Hb r))) {L : ℝ} (hL : 4 < L)
    {σ : ℝ} (hσ : -((L - 2) / 2) ≤ σ) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u {z | equivRealProdCLM.symm z = q.endCenter ∨
      equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1})
    {E₀ : ℝ≥0} (hE : ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q L
        (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q L
        (equivRealProdCLM.symm z) x Complex.I) u z) ≤ E₀) :
    IntegrableOn (ω.floerEnergyDensity (PSSPlane.negative.endComponent (Hb q) 1)
      (PSSPlane.negative.endComponent (Hb q) Complex.I)
      (fun z ↦ u (realChart (q.plumbingMap L) (endChart inf z)))) (Ici σ ×ˢ Ico 0 1) ∧
    ∫ z in Ici σ ×ˢ Ico 0 1, ω.floerEnergyDensity (PSSPlane.negative.endComponent (Hb q) 1)
      (PSSPlane.negative.endComponent (Hb q) Complex.I)
      (fun z ↦ u (realChart (q.plumbingMap L) (endChart inf z))) z ≤ E₀ := by
  have hΩm : MeasurableSet (Ici σ ×ˢ Ico (0 : ℝ) 1) := measurableSet_Ici.prod measurableSet_Ico
  have hΩb : Ici σ ×ˢ Ico (0 : ℝ) 1 ⊆ univ ×ˢ Ico 0 (0 + 1) := by
    rw [zero_add]
    exact prod_mono (subset_univ _) subset_rfl
  have hinj := (injOn_endChart_univ_prod_Ico inf 0).mono hΩb
  have hud (z : ℝ × ℝ) (hz : z ∈ Ici σ ×ˢ Ico (0 : ℝ) 1) :=
    (mdifferentiableAt_realChart_plumbingMap_endChart_inf hq hL hu (z := z)
      (by linarith [hz.1.out])).2
  -- The image of the half-strip is a measurable part of the disc `‖w‖ ≤ 2 exp (2π (L - 2)/2)`.
  have hΩD : endChart inf '' (Ici σ ×ˢ Ico (0 : ℝ) 1) ⊆
      {w | ‖equivRealProdCLM.symm w‖ ≤ 2 * Real.exp (2 * π * ((L - 2) / 2))} := by
    rintro _ ⟨z, hz, rfl⟩
    exact norm_equivRealProdCLM_symm_endChart_inf_le (hσ.trans hz.1)
  obtain ⟨hint, hle⟩ :=
    hω.integrableOn_and_setIntegral_floerEnergyDensity_comp_realChart_plumbingMap_le hq hHb hHbs hL
      (isCompact_setOf_norm_equivRealProdCLM_symm_le _)
      (hΩm.image_of_continuousOn_injOn (contDiff_endChart inf 0).continuous.continuousOn hinj)
      hΩD (fun w hw ↦ endSign_mul_re_endCoord_inf_le (by linarith) (by linarith) hw) hu hE
  -- Its energy is the energy of the reading over the half-strip.
  rw [ω.integral_floerEnergyDensity_image_endChart_inf_negativePlanePerturbation (hHb q) (hHbs q)
    hΩm hΩb hud] at hle
  refine ⟨((volume.prod volume).integrableOn_image_iff_of_eq_abs_det_smul hΩm hinj
    (fun z _ ↦ ((contDiff_endChart inf 1).differentiable one_ne_zero z).hasFDerivAt
      |>.hasFDerivWithinAt) fun z hz ↦ ?_).1 hint, hle⟩
  rw [abs_of_nonneg (det_fderiv_endChart_nonneg inf z), smul_eq_mul]
  exact ω.floerEnergyDensity_comp_endChart_inf_negativePlanePerturbation (hHb q) (hHbs q) (hud z hz)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace G]
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M]
  [CompactSpace M] in
/-- Beyond the height `1 - L/2` the truncation `s ↦ smoothLowerTruncation (-L/2) (1 - L/2) s` of
the longitudinal coordinate is the identity, so near every such point the truncated reading of a map
`u` on the inserted plane agrees with its reading `u ∘ ψ_L ∘ φ_∞`. -/
private theorem truncated_eventuallyEq_of_lt {L : ℝ} {u : ℝ × ℝ → M} {z : ℝ × ℝ}
    (hz : -(L / 2) + 1 < z.1) :
    (fun z : ℝ × ℝ ↦ u (realChart (q.plumbingMap L)
      (endChart inf (smoothLowerTruncation (-(L / 2)) (-(L / 2) + 1) z.1, z.2)))) =ᶠ[𝓝 z]
      fun z ↦ u (realChart (q.plumbingMap L) (endChart inf z)) := by
  filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hz] with y hy
  rw [smoothLowerTruncation_of_right_le (by linarith) (le_of_lt hy)]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace G]
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M]
  [CompactSpace M] in
/-- Along neck lengths `Lₙ → ∞`, the truncated readings of maps `uₙ` on the inserted plane
eventually agree with their readings near every point of a given disc. -/
private theorem eventually_forall_mem_ball_truncated_eventuallyEq {L : ℕ → ℝ}
    (hL : Tendsto L atTop atTop) (u : ℕ → ℝ × ℝ → M) (z : ℝ × ℝ) (ε : ℝ) :
    ∀ᶠ n in atTop, ∀ y ∈ ball z ε,
      (fun z : ℝ × ℝ ↦ u n (realChart (q.plumbingMap (L n))
        (endChart inf (smoothLowerTruncation (-(L n / 2)) (-(L n / 2) + 1) z.1, z.2)))) =ᶠ[𝓝 y]
        fun z ↦ u n (realChart (q.plumbingMap (L n)) (endChart inf z)) := by
  filter_upwards [hL.eventually_gt_atTop (2 - 2 * (z.1 - ε))] with n hn y hy
  refine truncated_eventuallyEq_of_lt ?_
  rw [← ball_prod_same, mem_prod, Real.ball_eq_Ioo] at hy
  linarith [hy.1.1]

omit [I.Boundaryless] [CompactSpace M] in
/-- **The truncated readings of the inserted plane.** Let `u` be a `Cⁿ` solution, `n ≥ 1`, of the
Floer equation of the capping datum `K_L`, `L > 4`, on the capped cylinder, for structures `Jk`
which on the image under `ψ_L` of the disc `‖w‖ ≤ 2 exp (2π (L - 2)/2)` are the negative plane
structures of `Jq`, and with Floer energy at most `E₀`. Read it on the inserted plane in end
coordinates, `w = u ∘ ψ_L ∘ φ_∞`, after truncating the longitudinal coordinate below `-L/2` by
`s ↦ smoothLowerTruncation (-L/2) (1 - L/2) s`. The truncated reading `w'` is `Cⁿ` on the whole
cylinder and of period one in `t`, and on the half-cylinder `s ≥ 2 - L/2` it solves the Floer
equation of the negative PSS plane datum of `Hb q` in end coordinates, with integrable energy
density and energy at most `E₀` over the half-strip `[2 - L/2, ∞) × [0, 1)`. It agrees with `w`
near every point with `s > 1 - L/2` (`truncated_eventuallyEq_of_lt`). -/
private theorem truncated_capping_plane (hω : ω.IsNondegenerate) (h₀ : ω.Compatible J₀)
    (hq : q ≠ inf) {Jq : ℝ → SmoothAlmostComplexStructure I M} (hJq : ∀ t, ω.Tames (Jq t))
    (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (Hb r))) {L : ℝ} (hL : 4 < L)
    {n : ℕ∞} (hn : 1 ≤ n) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I n u {z | equivRealProdCLM.symm z = q.endCenter ∨
      equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1})
    {Jk : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hfl : ∀ z, equivRealProdCLM.symm z = q.endCenter ∨
        equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jk z (u z))
        (ω.perturbedMFDeriv
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q L
            (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q L
            (equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap)
    (hJk : ∀ w, ‖equivRealProdCLM.symm w‖ ≤ 2 * Real.exp (2 * π * ((L - 2) / 2)) →
      Jk (realChart (q.plumbingMap L) w) =
        (h₀.negativePlaneAlmostComplex Jq hJq (equivRealProdCLM.symm w)).almostComplexStructureAt)
    {E₀ : ℝ≥0} (hE : ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q L
        (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q L
        (equivRealProdCLM.symm z) x Complex.I) u z) ≤ E₀) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I n (fun z : ℝ × ℝ ↦ u (realChart (q.plumbingMap L)
      (endChart inf (smoothLowerTruncation (-(L / 2)) (-(L / 2) + 1) z.1, z.2)))) ∧
    (∀ s t : ℝ, u (realChart (q.plumbingMap L)
        (endChart inf (smoothLowerTruncation (-(L / 2)) (-(L / 2) + 1) s, t + 1))) =
      u (realChart (q.plumbingMap L)
        (endChart inf (smoothLowerTruncation (-(L / 2)) (-(L / 2) + 1) s, t)))) ∧
    (∀ z : ℝ × ℝ, -(L / 2) + 2 ≤ z.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      ((h₀.negativePlaneAlmostComplex Jq hJq
        (inf.cylindricalEndLift (equivRealProdCLM.symm z))).almostComplexStructureAt
          (u (realChart (q.plumbingMap L)
            (endChart inf (smoothLowerTruncation (-(L / 2)) (-(L / 2) + 1) z.1, z.2)))))
      (ω.perturbedMFDeriv (PSSPlane.negative.endComponent (Hb q) 1)
        (PSSPlane.negative.endComponent (Hb q) Complex.I)
        (fun z : ℝ × ℝ ↦ u (realChart (q.plumbingMap L)
          (endChart inf (smoothLowerTruncation (-(L / 2)) (-(L / 2) + 1) z.1, z.2))))
        z).toLinearMap) ∧
    IntegrableOn (ω.floerEnergyDensity (PSSPlane.negative.endComponent (Hb q) 1)
      (PSSPlane.negative.endComponent (Hb q) Complex.I)
      (fun z : ℝ × ℝ ↦ u (realChart (q.plumbingMap L)
        (endChart inf (smoothLowerTruncation (-(L / 2)) (-(L / 2) + 1) z.1, z.2)))))
      (Ici (-(L / 2) + 2) ×ˢ Ico 0 1) ∧
    ∫ z in Ici (-(L / 2) + 2) ×ˢ Ico 0 1, ω.floerEnergyDensity
      (PSSPlane.negative.endComponent (Hb q) 1) (PSSPlane.negative.endComponent (Hb q) Complex.I)
      (fun z : ℝ × ℝ ↦ u (realChart (q.plumbingMap L)
        (endChart inf (smoothLowerTruncation (-(L / 2)) (-(L / 2) + 1) z.1, z.2)))) z ≤ E₀ := by
  have hu₁ := hu.of_le (m := 1) (by exact_mod_cast hn)
  -- Beyond the height `1 - L/2` the truncation is the identity.
  have heq (z : ℝ × ℝ) (hz : -(L / 2) + 1 < z.1) :=
    truncated_eventuallyEq_of_lt (q := q) (u := u) hz
  have hΩm : MeasurableSet (Ici (-(L / 2) + 2) ×ˢ Ico (0 : ℝ) 1) :=
    measurableSet_Ici.prod measurableSet_Ico
  have hden (z : ℝ × ℝ) (hz : z ∈ Ici (-(L / 2) + 2) ×ˢ Ico (0 : ℝ) 1) :=
    ω.floerEnergyDensity_congr_of_eventuallyEq (PSSPlane.negative.endComponent (Hb q) 1)
      (PSSPlane.negative.endComponent (Hb q) Complex.I) (heq z (by linarith [hz.1.out]))
  obtain ⟨hint, hle⟩ := integrableOn_and_setIntegral_comp_endChart_inf_capping_le hω hq hHb hHbs hL
    (σ := -(L / 2) + 2) (by linarith) hu₁ hE
  refine ⟨?_, fun s t ↦ by rw [endChart_add_one], fun z hz ↦ ?_,
    hint.congr_fun (fun z hz ↦ (hden z hz).symm) hΩm,
    (setIntegral_congr_fun hΩm hden).trans_le hle⟩
  · -- The truncated chart maps the whole cylinder into the capped cylinder.
    refine hu.comp_contMDiff (g := u) (f := fun z : ℝ × ℝ ↦ realChart (q.plumbingMap L)
      (endChart inf (smoothLowerTruncation (-(L / 2)) (-(L / 2) + 1) z.1, z.2)))
      (((contDiff_realChart_plumbingMap q L).comp ((contDiff_endChart inf n).comp
        (((contDiff_smoothLowerTruncation _ _).comp contDiff_fst).prodMk contDiff_snd))).contMDiff)
      fun z ↦ equivRealProdCLM_symm_realChart_plumbingMap_eq_endCenter_or (L := L) hq
        (by linarith) ?_
    rw [endSign_mul_re_endCoord_endChart_inf]
    linarith [le_smoothLowerTruncation (by linarith : -(L / 2) ≤ -(L / 2) + 1) z.1]
  · exact ω.isComplexLinearMap_perturbedMFDeriv_of_eventuallyEq _ _ (heq z (by linarith))
      (isComplexLinearMap_comp_endChart_inf_capping h₀ hq hJq hHb hHbs hL hu₁ hfl hJk
        (by linarith))

/-! ### Compactness on the inserted plane -/

/-- **Compactness on the whole inserted plane at the long-neck end of a capping family, in a closed
manifold.** Let `ω` be a nondegenerate two-form on a closed manifold `M`, let `J₀` be
`ω`-compatible, let `Hb` be period-one `C³` Hamiltonians, and let `K_L` be the capping datum
obtained by plumbing the negative plane with Hamiltonian `Hb q` into the input end `q ∈ {0, 1}` of
the pair of pants with Hamiltonians `Hb`, along a neck of length `L`, with plumbing chart `ψ_L`.
Let `Jq(t)` be `ω`-tame end structures of period one which are `C²` on `ℝ × M`, and `e : M → F` an
injective `C¹` map into a normed space. There is a threshold `δ > 0` with the following property.
Let `uₖ` be `C³` maps on the capped cylinder `ℂ ∖ {c_q'}` of the other input `q'` solving the Floer
equation of `K_{Lₖ}` there for structures `Jₖ`, with `Lₖ > 4`, `Lₖ → ∞` and Floer energy at most
`E₀`, where on the image under `ψ_{Lₖ}` of the disc `‖w‖ ≤ 2 exp (2π (Lₖ - 2)/2)` of the plane
the structures are the negative plane structures of `Jq`. Read the inserted plane in the end
coordinates of its end at `∞`, `wₖ = uₖ ∘ ψ_{Lₖ} ∘ φ_∞`. Then there are a subsequence `φ`, a finite
set `Z` in the strip `ℝ × [0, 1)` with `#Z * δ ≤ E₀` and a map `v` of period one in `t`, continuous
off the translates `Z + (0, n)` of `Z`, such that along `φ`

* every disc about a point of `Z` eventually carries energy of `w_{φ n}` at least `δ` for the
  negative PSS plane datum of `Hb q` in its end coordinates;
* on every compact set disjoint from the translates of `Z` these energy densities are eventually
  uniformly bounded;
* the `w_{φ n}` converge to `v` on the whole cylinder off the translates of `Z`, locally uniformly
  after applying `e` and pointwise in `M`.

So the inserted plane, its pole excluded, has finitely many bubbling points up to the period in
`t`, and the threshold depends only on the data, not on the neck lengths. -/
theorem exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_translates_capping_plane
    (hω : ω.IsNondegenerate) (h₀ : ω.Compatible J₀) (hq : q ≠ inf)
    {Jq : ℝ → SmoothAlmostComplexStructure I M} (hJq : ∀ t, ω.Tames (Jq t))
    (hJqp : Periodic Jq 1)
    (hJqs : ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((Jq p.1).toEndomorphism p.2)))
    (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Hb r)))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > (0 : ℝ), ∀ ⦃L : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃Jk : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃E₀ : ℝ≥0⦄,
      Tendsto L atTop atTop → (∀ k, 4 < L k) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) {z | equivRealProdCLM.symm z = q.endCenter ∨
        equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1}) →
      (∀ k z, equivRealProdCLM.symm z = q.endCenter ∨
          equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1 →
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jk k z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
              (equivRealProdCLM.symm z) x Complex.I) (u k) z).toLinearMap) →
      (∀ k w, ‖equivRealProdCLM.symm w‖ ≤ 2 * Real.exp (2 * π * ((L k - 2) / 2)) →
        Jk k (realChart (q.plumbingMap (L k)) w) =
          (h₀.negativePlaneAlmostComplex Jq hJq
            (equivRealProdCLM.symm w)).almostComplexStructureAt) →
      (∀ k, ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
            (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
            (equivRealProdCLM.symm z) x Complex.I) (u k) z) ≤ E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ (Z.card : ℝ) * δ ≤ E₀ ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε, ω.floerEnergyDensity
          (PSSPlane.negative.endComponent (Hb q) 1)
          (PSSPlane.negative.endComponent (Hb q) Complex.I)
          (fun z ↦ u (φ n) (realChart (q.plumbingMap (L (φ n))) (endChart inf z))) y) ∧
        (∀ C, IsCompact C → C ⊆ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} →
          ∃ A, ∀ᶠ n in atTop, ∀ y ∈ C, ω.floerEnergyDensity
            (PSSPlane.negative.endComponent (Hb q) 1)
            (PSSPlane.negative.endComponent (Hb q) Complex.I)
            (fun z ↦ u (φ n) (realChart (q.plumbingMap (L (φ n))) (endChart inf z))) y ≤ A) ∧
        ContinuousOn v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn
          (fun n z ↦ e (u (φ n) (realChart (q.plumbingMap (L (φ n))) (endChart inf z))))
          (e ∘ v) atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        ∀ z ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          Tendsto (fun n ↦ u (φ n) (realChart (q.plumbingMap (L (φ n))) (endChart inf z))) atTop
            (𝓝 (v z)) := by
  -- Compactness for the fixed plane data, with the end family `Jq` and the Hamiltonian `Hb q`.
  obtain ⟨δ, hδ, hconv⟩ :=
    exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_translates_negative_endComponent
      hω h₀ hJq hJqp hJqs (hHb q) (hHbs q) he he_inj
  refine ⟨δ, hδ, fun L u Jk E₀ hL hL4 hu hfl hJk hE ↦ ?_⟩
  -- Apply it to the truncated readings on the half-cylinders `s ≥ 2 - Lₖ/2`.
  have htr (k : ℕ) := truncated_capping_plane hω h₀ hq hJq hHb
    (fun r ↦ (hHbs r).of_le (by norm_num)) (hL4 k) (by norm_num) (hu k) (hfl k) (hJk k) (hE k)
  obtain ⟨φ, Z, v, hφ, hZ, hcard, hconc, hbd, hvc, hvper, hlim, hpt⟩ := hconv
    (σ := fun k ↦ -(L k / 2) + 2)
    (w := fun k z ↦ u k (realChart (q.plumbingMap (L k))
      (endChart inf (smoothLowerTruncation (-(L k / 2)) (-(L k / 2) + 1) z.1, z.2))))
    (E₀ := E₀) (tendsto_atBot.2 fun b ↦ (hL.eventually_ge_atTop (4 - 2 * b)).mono fun k hk ↦ by
      linarith) (fun k ↦ (htr k).1) (fun k ↦ (htr k).2.1) (fun k ↦ (htr k).2.2.1)
    (fun k ↦ (htr k).2.2.2.1) (fun k ↦ (htr k).2.2.2.2)
  -- Along the subsequence the truncated readings eventually agree with the readings near every
  -- point of any given disc.
  have hagree := eventually_forall_mem_ball_truncated_eventuallyEq (q := q)
    (L := fun n ↦ L (φ n)) (hL.comp hφ.tendsto_atTop) fun n ↦ u (φ n)
  refine ⟨φ, Z, v, hφ, hZ, hcard, fun z hz ε hε ↦ ?_, fun C hC hCZ ↦ ?_, hvc, hvper, ?_,
    fun z hz ↦ ?_⟩
  · filter_upwards [hconc z hz ε hε, hagree z ε] with n hn hn'
    exact hn.trans_eq (setIntegral_congr_fun measurableSet_ball fun y hy ↦
      ω.floerEnergyDensity_congr_of_eventuallyEq _ _ (hn' y hy))
  · obtain ⟨A, hA⟩ := hbd C hC hCZ
    obtain ⟨r, hr⟩ := hC.isBounded.subset_ball 0
    refine ⟨A, ?_⟩
    filter_upwards [hagree 0 r] with n hn y hy
    rw [← ω.floerEnergyDensity_congr_of_eventuallyEq _ _ (hn y (hr hy))]
    exact hA n y hy
  · exact hlim.congr_eventually_eqOn fun x _ ↦ ⟨ball x 1,
      mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x one_pos), (hagree x 1).mono fun n hn y hy ↦
        congrArg e (hn y hy).eq_of_nhds⟩
  · exact (hpt z hz).congr' ((hagree z 1).mono fun n hn ↦
      (hn z (mem_ball_self one_pos)).eq_of_nhds)

/-! ### Regularity, energy and the end orbit of the limit on the inserted plane -/

/-- **Regularity and energy of the limit on the whole inserted plane at the long-neck end of a
capping family, in a closed manifold.** Under the hypotheses of
`exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_translates_capping_plane`, there is a
threshold `δ > 0` with the following property. Let `uₖ` be smooth maps on the capped cylinder
`ℂ ∖ {c_q'}` of the other input `q'` solving the Floer equation of `K_{Lₖ}` there for structures
`Jₖ`, with `Lₖ > 4`, `Lₖ → ∞` and Floer energy at most `E₀`, where on the image under `ψ_{Lₖ}` of
the disc `‖w‖ ≤ 2 exp (2π (Lₖ - 2)/2)` of the plane the structures are the negative plane
structures of `Jq`, and read the inserted plane in end coordinates, `wₖ = uₖ ∘ ψ_{Lₖ} ∘ φ_∞`. Then
there are a subsequence `φ`, a finite set `Z` in the strip `ℝ × [0, 1)` with `#Z * δ ≤ E₀`, a map
`v` of period one in `t` and masses `m` such that, along `φ`, writing `G` for the complement of the
translates `Z + (0, n)` of `Z`, the conclusions of the compactness theorem hold, and

* `v` is `C¹` on `G`, the `w_{φ n}` converge to it in `C¹` in the charts of `M`, and it solves on
  the whole of `G` the Floer equation of the negative PSS plane datum of `Hb q`, in its end
  coordinates, for the negative plane structure of `Jq`;
* the energy density of `v` for these data is integrable over the whole strip `ℝ × [0, 1)`;
* every point `z ∈ Z` carries a mass `m z ≥ δ`: for every small `ε > 0` the energy of `w_{φ n}`
  over the disc `B_ε(z)` converges to `m z` plus the energy of `v` over the punctured disc;
* the energy of `v` over the strip and the masses together are at most `E₀`.

So the limit on the inserted plane, its pole excluded, is a `C¹` solution of the plane equation of
finite energy off finitely many bubbling points up to the period in `t`, and no energy is created
on it. -/
theorem exists_pos_forall_tendsto_setIntegral_ball_off_translates_capping_plane
    (hω : ω.IsNondegenerate) (h₀ : ω.Compatible J₀) (hq : q ≠ inf)
    {Jq : ℝ → SmoothAlmostComplexStructure I M} (hJq : ∀ t, ω.Tames (Jq t))
    (hJqp : Periodic Jq 1)
    (hJqs : ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((Jq p.1).toEndomorphism p.2)))
    (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Hb r)))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > (0 : ℝ), ∀ ⦃L : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃Jk : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃E₀ : ℝ≥0⦄,
      Tendsto L atTop atTop → (∀ k, 4 < L k) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)
        {z | equivRealProdCLM.symm z = q.endCenter ∨
          equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1}) →
      (∀ k z, equivRealProdCLM.symm z = q.endCenter ∨
          equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1 →
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jk k z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
              (equivRealProdCLM.symm z) x Complex.I) (u k) z).toLinearMap) →
      (∀ k w, ‖equivRealProdCLM.symm w‖ ≤ 2 * Real.exp (2 * π * ((L k - 2) / 2)) →
        Jk k (realChart (q.plumbingMap (L k)) w) =
          (h₀.negativePlaneAlmostComplex Jq hJq
            (equivRealProdCLM.symm w)).almostComplexStructureAt) →
      (∀ k, ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
            (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
            (equivRealProdCLM.symm z) x Complex.I) (u k) z) ≤ E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ (Z.card : ℝ) * δ ≤ E₀ ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε, ω.floerEnergyDensity
          (PSSPlane.negative.endComponent (Hb q) 1)
          (PSSPlane.negative.endComponent (Hb q) Complex.I)
          (fun z ↦ u (φ n) (realChart (q.plumbingMap (L (φ n))) (endChart inf z))) y) ∧
        (∀ C, IsCompact C → C ⊆ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} →
          ∃ A, ∀ᶠ n in atTop, ∀ y ∈ C, ω.floerEnergyDensity
            (PSSPlane.negative.endComponent (Hb q) 1)
            (PSSPlane.negative.endComponent (Hb q) Complex.I)
            (fun z ↦ u (φ n) (realChart (q.plumbingMap (L (φ n))) (endChart inf z))) y ≤ A) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn
          (fun n z ↦ e (u (φ n) (realChart (q.plumbingMap (L (φ n))) (endChart inf z))))
          (e ∘ v) atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ z ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          Tendsto (fun n ↦ u (φ n) (realChart (q.plumbingMap (L (φ n))) (endChart inf z))) atTop
            (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘
            fun z ↦ u (φ n) (realChart (q.plumbingMap (L (φ n))) (endChart inf z))))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          ({y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ)
            ((h₀.negativePlaneAlmostComplex Jq hJq
              (inf.cylindricalEndLift (equivRealProdCLM.symm y))).almostComplexStructureAt (v y))
            (ω.perturbedMFDeriv (PSSPlane.negative.endComponent (Hb q) 1)
              (PSSPlane.negative.endComponent (Hb q) Complex.I) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (PSSPlane.negative.endComponent (Hb q) 1)
          (PSSPlane.negative.endComponent (Hb q) Complex.I) v) (univ ×ˢ Ico 0 1) ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, ω.floerEnergyDensity
            (PSSPlane.negative.endComponent (Hb q) 1)
            (PSSPlane.negative.endComponent (Hb q) Complex.I)
            (fun z ↦ u (φ n) (realChart (q.plumbingMap (L (φ n))) (endChart inf z))) y) atTop
          (𝓝 (m z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity
            (PSSPlane.negative.endComponent (Hb q) 1)
            (PSSPlane.negative.endComponent (Hb q) Complex.I) v y))) ∧
        (∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (PSSPlane.negative.endComponent (Hb q) 1)
          (PSSPlane.negative.endComponent (Hb q) Complex.I) v y) + ∑ z ∈ Z, m z ≤ E₀ := by
  -- Regularity and energy for the fixed plane data, with the end family `Jq` and `Hb q`.
  obtain ⟨δ, hδ, hconv⟩ :=
    exists_pos_forall_tendsto_setIntegral_ball_off_translates_negative_endComponent
      hω h₀ hJq hJqp hJqs (hHb q) (hHbs q) he he_inj
  refine ⟨δ, hδ, fun L u Jk E₀ hL hL4 hu hfl hJk hE ↦ ?_⟩
  -- Apply it to the truncated readings on the half-cylinders `s ≥ 2 - Lₖ/2`.
  have htr (k : ℕ) := truncated_capping_plane hω h₀ hq hJq hHb
    (fun r ↦ (hHbs r).of_le (by norm_num)) (hL4 k) le_top (hu k) (hfl k) (hJk k) (hE k)
  obtain ⟨φ, Z, v, m, hφ, hZ, hcard, hconc, hbd, hv, hvper, hlim, hpt, hder, hvfl, hint, hm,
    hmass, hEv⟩ := hconv
    (σ := fun k ↦ -(L k / 2) + 2)
    (w := fun k z ↦ u k (realChart (q.plumbingMap (L k))
      (endChart inf (smoothLowerTruncation (-(L k / 2)) (-(L k / 2) + 1) z.1, z.2))))
    (E₀ := E₀) (tendsto_atBot.2 fun b ↦ (hL.eventually_ge_atTop (4 - 2 * b)).mono fun k hk ↦ by
      linarith) (fun k ↦ (htr k).1) (fun k ↦ (htr k).2.1) (fun k ↦ (htr k).2.2.1)
    (fun k ↦ (htr k).2.2.2.1) (fun k ↦ (htr k).2.2.2.2)
  -- Along the subsequence the truncated readings eventually agree with the readings near every
  -- point of any given disc, so their energies over the disc eventually agree.
  have hagree := eventually_forall_mem_ball_truncated_eventuallyEq (q := q)
    (L := fun n ↦ L (φ n)) (hL.comp hφ.tendsto_atTop) fun n ↦ u (φ n)
  have hdisc (z : ℝ × ℝ) (ε : ℝ) : ∀ᶠ n in atTop, ∫ y in ball z ε, ω.floerEnergyDensity
      (PSSPlane.negative.endComponent (Hb q) 1) (PSSPlane.negative.endComponent (Hb q) Complex.I)
      (fun z ↦ u (φ n) (realChart (q.plumbingMap (L (φ n)))
        (endChart inf (smoothLowerTruncation (-(L (φ n) / 2)) (-(L (φ n) / 2) + 1) z.1,
          z.2)))) y =
      ∫ y in ball z ε, ω.floerEnergyDensity (PSSPlane.negative.endComponent (Hb q) 1)
        (PSSPlane.negative.endComponent (Hb q) Complex.I)
        (fun z ↦ u (φ n) (realChart (q.plumbingMap (L (φ n))) (endChart inf z))) y :=
    (hagree z ε).mono fun n hn ↦ setIntegral_congr_fun measurableSet_ball fun y hy ↦
      ω.floerEnergyDensity_congr_of_eventuallyEq _ _ (hn y hy)
  refine ⟨φ, Z, v, m, hφ, hZ, hcard, fun z hz ε hε ↦ ?_, fun C hC hCZ ↦ ?_, hv, hvper, ?_,
    fun z hz ↦ ?_, fun α ↦ ?_, hvfl, hint, hm, fun z hz ↦ ?_, hEv⟩
  · filter_upwards [hconc z hz ε hε, hdisc z ε] with n hn hn'
    exact hn.trans_eq hn'
  · obtain ⟨A, hA⟩ := hbd C hC hCZ
    obtain ⟨r, hr⟩ := hC.isBounded.subset_ball 0
    refine ⟨A, ?_⟩
    filter_upwards [hagree 0 r] with n hn y hy
    rw [← ω.floerEnergyDensity_congr_of_eventuallyEq _ _ (hn y (hr hy))]
    exact hA n y hy
  · exact hlim.congr_eventually_eqOn fun x _ ↦ ⟨ball x 1,
      mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x one_pos), (hagree x 1).mono fun n hn y hy ↦
        congrArg e (hn y hy).eq_of_nhds⟩
  · exact (hpt z hz).congr' ((hagree z 1).mono fun n hn ↦
      (hn z (mem_ball_self one_pos)).eq_of_nhds)
  · exact (hder α).congr_eventually_eqOn fun x _ ↦ ⟨ball x 1,
      mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x one_pos), (hagree x 1).mono fun n hn y hy ↦
        ((hn y hy).fun_comp (extChartAt I α)).fderiv_eq⟩
  · filter_upwards [hmass z hz] with ε hε
    exact hε.congr' (hdisc z ε)

/-- **The limit on the inserted plane converges to an orbit along its end.** Under the hypotheses
of `exists_pos_forall_tendsto_setIntegral_ball_off_translates_capping_plane`, let moreover `Hb q`
be `C⁴` with all `1`-periodic orbits nondegenerate, let the end structures `Jq(t)` be `C³` on
`ℝ × M`, and let `e` be a `C¹` injective map with injective differential into a finite-dimensional
normed space, such as a Whitney embedding. There is a threshold `δ > 0` such that, for solutions
`uₖ` of the capping family as in that theorem, there are a subsequence `φ`, a finite set `Z`, a map
`v` and masses `m` with all the conclusions of that theorem along `φ`, and a `1`-periodic orbit `x`
of `Hb q` such that the loops `t ↦ v(s, t)` converge to `x` as `s → -∞`, pointwise in `M` and
uniformly after applying `e`.

So the limit on the inserted plane is asymptotic, at its end facing the neck, to an orbit of the
Hamiltonian `Hb q` of the capped input end `q`. -/
theorem exists_pos_forall_tendstoUniformly_atBot_off_translates_capping_plane
    [FiniteDimensional ℝ F] (hω : ω.IsNondegenerate) (h₀ : ω.Compatible J₀) (hq : q ≠ inf)
    {Jq : ℝ → SmoothAlmostComplexStructure I M} (hJq : ∀ t, ω.Tames (Jq t))
    (hJqp : Periodic Jq 1)
    (hJqs : ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 3
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((Jq p.1).toEndomorphism p.2)))
    (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Hb r)))
    (hHqs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (Hb q)))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ p, Injective (mvfderiv I e p))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hb q t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (Hb q t)) 0 1) (x 0)) :
    ∃ δ > (0 : ℝ), ∀ ⦃L : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃Jk : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃E₀ : ℝ≥0⦄,
      Tendsto L atTop atTop → (∀ k, 4 < L k) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)
        {z | equivRealProdCLM.symm z = q.endCenter ∨
          equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1}) →
      (∀ k z, equivRealProdCLM.symm z = q.endCenter ∨
          equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1 →
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jk k z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
              (equivRealProdCLM.symm z) x Complex.I) (u k) z).toLinearMap) →
      (∀ k w, ‖equivRealProdCLM.symm w‖ ≤ 2 * Real.exp (2 * π * ((L k - 2) / 2)) →
        Jk k (realChart (q.plumbingMap (L k)) w) =
          (h₀.negativePlaneAlmostComplex Jq hJq
            (equivRealProdCLM.symm w)).almostComplexStructureAt) →
      (∀ k, ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
            (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
            (equivRealProdCLM.symm z) x Complex.I) (u k) z) ≤ E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ (Z.card : ℝ) * δ ≤ E₀ ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε, ω.floerEnergyDensity
          (PSSPlane.negative.endComponent (Hb q) 1)
          (PSSPlane.negative.endComponent (Hb q) Complex.I)
          (fun z ↦ u (φ n) (realChart (q.plumbingMap (L (φ n))) (endChart inf z))) y) ∧
        (∀ C, IsCompact C → C ⊆ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} →
          ∃ A, ∀ᶠ n in atTop, ∀ y ∈ C, ω.floerEnergyDensity
            (PSSPlane.negative.endComponent (Hb q) 1)
            (PSSPlane.negative.endComponent (Hb q) Complex.I)
            (fun z ↦ u (φ n) (realChart (q.plumbingMap (L (φ n))) (endChart inf z))) y ≤ A) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn
          (fun n z ↦ e (u (φ n) (realChart (q.plumbingMap (L (φ n))) (endChart inf z))))
          (e ∘ v) atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ z ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          Tendsto (fun n ↦ u (φ n) (realChart (q.plumbingMap (L (φ n))) (endChart inf z))) atTop
            (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘
            fun z ↦ u (φ n) (realChart (q.plumbingMap (L (φ n))) (endChart inf z))))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          ({y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ)
            ((h₀.negativePlaneAlmostComplex Jq hJq
              (inf.cylindricalEndLift (equivRealProdCLM.symm y))).almostComplexStructureAt (v y))
            (ω.perturbedMFDeriv (PSSPlane.negative.endComponent (Hb q) 1)
              (PSSPlane.negative.endComponent (Hb q) Complex.I) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (PSSPlane.negative.endComponent (Hb q) 1)
          (PSSPlane.negative.endComponent (Hb q) Complex.I) v) (univ ×ˢ Ico 0 1) ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, ω.floerEnergyDensity
            (PSSPlane.negative.endComponent (Hb q) 1)
            (PSSPlane.negative.endComponent (Hb q) Complex.I)
            (fun z ↦ u (φ n) (realChart (q.plumbingMap (L (φ n))) (endChart inf z))) y) atTop
          (𝓝 (m z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity
            (PSSPlane.negative.endComponent (Hb q) 1)
            (PSSPlane.negative.endComponent (Hb q) Complex.I) v y))) ∧
        (∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (PSSPlane.negative.endComponent (Hb q) 1)
          (PSSPlane.negative.endComponent (Hb q) Complex.I) v y) + ∑ z ∈ Z, m z ≤ E₀ ∧
        ∃ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hb q t)) 1,
          TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x) atBot ∧
            ∀ t, Tendsto (fun s ↦ v (s, t)) atBot (𝓝 (x t)) := by
  obtain ⟨δ, hδ, hconv⟩ := exists_pos_forall_tendsto_setIntegral_ball_off_translates_capping_plane
    hω h₀ hq hJq hJqp (hJqs.of_le (by norm_num)) hHb hHbs he he_inj
  refine ⟨δ, hδ, fun L u Jk E₀ hL hL4 hu hfl hJk hE ↦ ?_⟩
  obtain ⟨φ, Z, v, m, hφ, hZ, hcard, hconc, hbd, hv, hvper, hlim, hpt, hder, hvfl, hint, hm,
    hmass, hEv⟩ := hconv hL hL4 hu hfl hJk hE
  -- The limit solves the plane equation of `Hb q` and `Jq` off the translates of `Z`, with finite
  -- energy, so it converges to an orbit along the end of the plane.
  exact ⟨φ, Z, v, m, hφ, hZ, hcard, hconc, hbd, hv, hvper, hlim, hpt, hder, hvfl, hint, hm, hmass,
    hEv, exists_mem_periodicSolutions_tendstoUniformly_atBot_of_floer_negative_endComponent hω h₀
      hJq hJqp hJqs (hHb q) hHqs he he_inj hde hnd hv hvper hvfl hint⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
