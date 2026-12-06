/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Positive
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Defs
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Neck
import TauCeti.Analysis.Complex.ThricePuncturedSphere.Plumbing.Clamp
import TauCeti.Geometry.Symplectic.Floer.Compactness.Manifold
import TauCeti.Geometry.Symplectic.Floer.Manifold.Germ
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Pullback
import TauCeti.Geometry.Symplectic.Floer.Tameness

/-!
# Floer cylinders breaking off along the neck of plumbed four-punctured spheres

Plumb the output end at `∞` of a pair of pants `S'`, with Hamiltonians `Ha`, into the input end
`q ≠ ∞` of a pair of pants `S`, with Hamiltonians `Hb q = Ha ∞`, along a neck of length `L`. The
result is the four-punctured sphere `Σ_L = ℂ ∖ {0, 1, ψ_L(1)}`, for the plumbing map
`ψ_L = TauCeti.ThricePuncturedSphere.Puncture.plumbingMap q L`, with the plumbed perturbation
`TauCeti.Floer.plumbedPerturbation`. As `L → ∞` these domains break into the two pairs of pants:
this is the broken-product end of the one-parameter family of four-punctured spheres behind the
associativity of the pair-of-pants product. Between the two pieces lies the neck: in the positive
end chart `φ'_q` of the end `q` of `S` (`TauCeti.Floer.positiveEndChart`), the band
`2 ≤ s ≤ L - 2`, on which the plumbed perturbation is the cylindrical datum `H_q(t) dt` of
`H_q = Hb q` (`TauCeti.Floer.plumbedPerturbation_of_re_endCoord_le`).

This file shows that solutions on `Σ_L` break off a Floer cylinder of `H_q` along the neck. Let `ω`
be a nondegenerate two-form on a compact boundaryless manifold `M`, such as a closed symplectic
manifold, and let `uₖ` be smooth solutions on `Σ_{Lₖ}` of the Floer equation of the plumbed
perturbation, for structures equal to `J_t` along the necks, with Floer energy at most `E₀`. Read
the neck at heights `ρₖ → ∞` with `Lₖ - ρₖ → ∞`: `vₖ(z) = uₖ(φ'_q(z + (ρₖ, 0)))`. Then a
subsequence converges in `C¹`, off the translates `Z + (0, n)` of a finite set `Z` with
`#Z * δ ≤ E₀`, to a `C¹` Floer cylinder of `H_q(t) dt` and `J_t` of energy at most `E₀`, which
runs from a `1`-periodic orbit `x₋` of `H_q` at `s → -∞` to one `x₊` at `s → ∞` when these orbits
are nondegenerate. This is, in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`,
`exists_pos_forall_exists_mem_periodicSolutions_subseq_off_translates_plumbedPerturbation_neck`.

**The proof.** The theorem for Floer solutions on long necks
(`exists_pos_forall_exists_mem_periodicSolutions_subseq_off_translates_Icc_cylindrical`) asks for
maps which are smooth on the whole cylinder, but `vₖ` is not: going down the end, `φ'_q` reaches
the other punctures of `S`, and going up, it reaches the extra puncture `ψ_{Lₖ}(1)` deep in the end
`q`. So `uₖ` is first composed with two radial clamps about the center `c_q` of the end, the first
pulling the part `s_q ≤ 1` of the plane onto the circle `s_q = 1`, the second pushing the disc
`s_q ≥ Lₖ - 1`, which contains `ψ_{Lₖ}(1)`, onto the circle `s_q = Lₖ - 1`
(`TauCeti.radialClamp`). The clamped map is smooth off `c_q`, which `φ'_q` never reaches, and it is
`uₖ` near every point of the open neck `2 < s_q < Lₖ - 2`. There it solves the Floer equation of
the receiving pair of pants, so the readings of the ends of Floer pairs of pants
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Pullback`) apply to it, and its energy over
the neck is that of `uₖ`.

Matching `x₋` and `x₊` with the asymptotic orbits of
the two limit pairs of pants, choosing the heights so that no energy is lost between the levels,
and the bubbles at the points of `Z` are not treated here.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the associativity of the pair-of-pants product.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on Floer breaking.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6
  (bubbling off finitely many points).
-/

public section

open Complex Filter Function MeasureTheory Set Topology
open TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open TauCeti.Complex (realChart)
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {q : Puncture} {Ha Hb : Puncture → ℝ → M → ℝ}
  {e : M → F}

/-! ### The neck clamp -/

/-- The neck clamp of the plumbed sphere, in real coordinates: the radial clamp about `c_q` which
pulls the part `s_q ≤ 1` of the plane onto the circle `s_q = 1` and is the identity on `s_q ≥ 2`,
followed by the radial clamp about `c_q` which pushes the disc `s_q ≥ L - 1`, containing `ψ(1)`,
onto the circle `s_q = L - 1` and is the identity on `s_q ≤ L - 2`. -/
private noncomputable def neckClamp (q : Puncture) (L : ℝ) : ℝ × ℝ → ℝ × ℝ :=
  realChart (radialClamp q.endCenter (q.endRadius (L - 1)) (q.endRadius (L - 2)) ∘
    radialClamp q.endCenter (q.endRadius 1) (q.endRadius 2))

/-- The first clamp of the neck clamp moves every point `w ≠ c_q` into the punctured disc of
radius `r(1)` about `c_q`, `r(1)` the radius of the circle `s_q = 1`. -/
private theorem pos_and_le_norm_radialClamp_sub_endCenter {w : ℂ} (hw : w ≠ q.endCenter) :
    0 < ‖radialClamp q.endCenter (q.endRadius 1) (q.endRadius 2) w - q.endCenter‖ ∧
      ‖radialClamp q.endCenter (q.endRadius 1) (q.endRadius 2) w - q.endCenter‖ ≤
        q.endRadius 1 := by
  have h21 : q.endRadius 2 < q.endRadius 1 := (q.endRadius_lt_endRadius_iff).2 one_lt_two
  have hd : 0 < ‖w - q.endCenter‖ := norm_pos_iff.2 (sub_ne_zero.2 hw)
  -- The clamped distance lies between `‖w - c_q‖` and `r(1)`, and is `r(1)` beyond `r(1)`.
  have hg : 0 < smoothLowerTruncation (q.endRadius 1) (q.endRadius 2) ‖w - q.endCenter‖ ∧
      smoothLowerTruncation (q.endRadius 1) (q.endRadius 2) ‖w - q.endCenter‖ ≤
        q.endRadius 1 := by
    rcases le_or_gt ‖w - q.endCenter‖ (q.endRadius 1) with h | h
    · have hm := uIcc_of_ge h ▸
        smoothLowerTruncation_mem_uIcc (q.endRadius 1) (q.endRadius 2) ‖w - q.endCenter‖
      exact ⟨hd.trans_le hm.1, hm.2⟩
    · rw [smoothLowerTruncation_of_div_nonpos
        (div_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))]
      exact ⟨q.endRadius_pos 1, le_rfl⟩
  rw [norm_radialClamp_sub_of_pos hw hg.1]
  exact hg

/-- The neck clamp sends every point other than `c_q` into the plumbed four-punctured sphere. -/
private theorem neckClamp_mem_plumbedSphere (hq : q ≠ inf) {L : ℝ} (hL : 2 < L) {z : ℝ × ℝ}
    (hz : equivRealProdCLM.symm z ≠ q.endCenter) :
    (equivRealProdCLM.symm (neckClamp q L z) ≠ 0 ∧ equivRealProdCLM.symm (neckClamp q L z) ≠ 1) ∧
      equivRealProdCLM.symm (neckClamp q L z) ≠ q.plumbingMap L 1 := by
  obtain ⟨h0, h1⟩ := pos_and_le_norm_radialClamp_sub_endCenter hz
  rw [neckClamp, TauCeti.Complex.equivRealProdCLM_symm_realChart, comp_apply]
  exact radialClamp_mem_plumbedSphere hq le_rfl ((q.endRadius_lt_endRadius_iff).2 (by linarith))
    (endRadius_lt_half hq (by linarith))
    (ne_zero_and_ne_one_of_norm_sub_endCenter_lt hq (sub_ne_zero.1 (norm_pos_iff.1 h0))
      (h1.trans_lt ((endRadius_lt_half hq one_pos).trans (by norm_num))))

/-- The neck clamp is smooth away from `c_q`. -/
private theorem contDiffAt_neckClamp {L : ℝ} {n : ℕ∞} {z : ℝ × ℝ}
    (hz : equivRealProdCLM.symm z ≠ q.endCenter) : ContDiffAt ℝ n (neckClamp q L) z :=
  TauCeti.Complex.contDiffAt_realChart_of_real ((contDiffAt_radialClamp _ _ _
    (sub_ne_zero.1 (norm_pos_iff.1 (pos_and_le_norm_radialClamp_sub_endCenter hz).1))).comp _
      (contDiffAt_radialClamp _ _ _ hz))

/-- On the open neck `2 < s_q < L - 2` the neck clamp is the identity near every point. -/
private theorem neckClamp_eventuallyEq {L : ℝ} {z : ℝ × ℝ}
    (h₁ : q.endRadius (L - 2) < ‖equivRealProdCLM.symm z - q.endCenter‖)
    (h₂ : ‖equivRealProdCLM.symm z - q.endCenter‖ < q.endRadius 2) :
    neckClamp q L =ᶠ[𝓝 z] id := by
  have h21 : q.endRadius 2 < q.endRadius 1 := (q.endRadius_lt_endRadius_iff).2 one_lt_two
  have hL : q.endRadius (L - 1) < q.endRadius (L - 2) :=
    (q.endRadius_lt_endRadius_iff).2 (by linarith)
  have hc : Continuous fun y : ℝ × ℝ ↦ ‖equivRealProdCLM.symm y - q.endCenter‖ :=
    (equivRealProdCLM.symm.continuous.sub continuous_const).norm
  filter_upwards [(isOpen_lt continuous_const hc).mem_nhds h₁,
    (isOpen_lt hc continuous_const).mem_nhds h₂] with y
    (hy₁ : q.endRadius (L - 2) < ‖equivRealProdCLM.symm y - q.endCenter‖)
    (hy₂ : ‖equivRealProdCLM.symm y - q.endCenter‖ < q.endRadius 2)
  rw [neckClamp, TauCeti.Complex.realChart_apply, comp_apply,
    radialClamp_of_one_le (a := q.endRadius 1) (b := q.endRadius 2)
      ((one_le_div_of_neg (by linarith)).2 (by linarith)),
    radialClamp_of_one_le ((one_le_div (by linarith)).2 (by linarith)),
    ContinuousLinearEquiv.apply_symm_apply, id]

/-- On a finite end, the point `φ'_q(s, t)` lies on the circle `s_q = s` about `c_q`. -/
private theorem norm_symm_positiveEndChart_sub_endCenter (hq : q ≠ inf) (ζ : ℝ × ℝ) :
    ‖equivRealProdCLM.symm (positiveEndChart q ζ) - q.endCenter‖ = q.endRadius ζ.1 := by
  rw [positiveEndChart_apply, equivRealProdCLM_symm_endChart,
    norm_cylindricalEndLift_sub_endCenter]
  simp [endSign_eq_one hq, equivRealProdCLM_symm_apply]

/-! ### The neck of one solution -/

omit [TopologicalSpace M] [CompactSpace M] in
/-- On the open neck `2 < s_q < L - 2`, the plumbed perturbation is that of the receiving pair of
pants. -/
private theorem plumbedPerturbation_eq_of_endRadius_lt (hq : q ≠ inf) (hab : Hb q = Ha inf)
    {L : ℝ} {w : ℂ} (hw : q.endRadius (L - 2) < ‖w - q.endCenter‖) (x : M) :
    plumbedPerturbation Ha Hb q L w x = pairOfPantsPerturbation Hb w x := by
  refine plumbedPerturbation_of_re_endCoord_le hq hab ?_ x
  rw [re_endCoord_le_iff hq (sub_ne_zero.1 (norm_pos_iff.1 ((q.endRadius_pos _).trans hw))),
    ← endRadius_of_ne_inf hq]
  exact hw.le

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] in
/-- A smooth map of the plumbed sphere, composed with the neck clamp, is smooth off `c_q`. -/
private theorem contMDiffAt_comp_neckClamp (hq : q ≠ inf) {L : ℝ} (hL : 2 < L)
    {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u {z | (equivRealProdCLM.symm z ≠ 0 ∧
      equivRealProdCLM.symm z ≠ 1) ∧ equivRealProdCLM.symm z ≠ q.plumbingMap L 1})
    {y : ℝ × ℝ} (hy : equivRealProdCLM.symm y ≠ q.endCenter) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u ∘ neckClamp q L) y :=
  (hu.contMDiffAt ((isOpen_plumbedSphere q L).mem_nhds
    (neckClamp_mem_plumbedSphere hq hL hy))).comp y (contDiffAt_neckClamp hy).contMDiffAt

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
/-- **The clamped neck solves the Floer equation of the end.** Let `u` be a smooth solution on
`Σ_L` of the Floer equation of the plumbed perturbation, for structures `J` equal to `J_t` on the
neck `2 ≤ s ≤ L - 2` of the end `q`. Then on the open neck `2 < s + ρ < L - 2` the clamped reading
`z ↦ u(C(φ'_q(z + (ρ, 0))))`, `C` the neck clamp, solves the Floer equation of `H_q(t) dt` and
`J_t`. -/
private theorem isComplexLinearMap_perturbedMFDeriv_comp_neckClamp (hq : q ≠ inf)
    (hab : Hb q = Ha inf) (hHper : Periodic (Hb q) 1)
    (hHd : ∀ t, MDifferentiable I 𝓘(ℝ) (Hb q t))
    {Jn : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {L ρ : ℝ} (hL : 2 < L)
    {u : ℝ × ℝ → M} {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u {z | (equivRealProdCLM.symm z ≠ 0 ∧
      equivRealProdCLM.symm z ≠ 1) ∧ equivRealProdCLM.symm z ≠ q.plumbingMap L 1})
    (hfl : ∀ z ∈ {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1) ∧
        equivRealProdCLM.symm z ≠ q.plumbingMap L 1},
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z)) (ω.perturbedMFDeriv
        (fun z x ↦ plumbedPerturbation Ha Hb q L (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation Ha Hb q L (equivRealProdCLM.symm z) x Complex.I)
        u z).toLinearMap)
    (hJ : ∀ s t, 2 ≤ s → s ≤ L - 2 → J (positiveEndChart q (s, t)) = Jn t) {z : ℝ × ℝ}
    (h₁ : 2 < z.1 + ρ) (h₂ : z.1 + ρ < L - 2) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (Jn z.2 ((u ∘ neckClamp q L) (positiveEndChart q (z + (ρ, 0)))))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ Hb q w.2)
        (fun z ↦ (u ∘ neckClamp q L) (positiveEndChart q (z + (ρ, 0)))) z).toLinearMap := by
  have hzρ : z + (ρ, 0) = (z.1 + ρ, z.2) := Prod.ext rfl (add_zero z.2)
  set p := positiveEndChart q (z + (ρ, 0))
  -- The point `p` lies on the circle `s_q = z.1 + ρ` of the open neck.
  have hn : ‖equivRealProdCLM.symm p - q.endCenter‖ = q.endRadius (z.1 + ρ) := by
    rw [norm_symm_positiveEndChart_sub_endCenter hq, hzρ]
  have hp₁ : q.endRadius (L - 2) < ‖equivRealProdCLM.symm p - q.endCenter‖ :=
    hn ▸ (q.endRadius_lt_endRadius_iff).2 h₂
  have hp₂ : ‖equivRealProdCLM.symm p - q.endCenter‖ < q.endRadius 2 :=
    hn ▸ (q.endRadius_lt_endRadius_iff).2 h₁
  have hpc : equivRealProdCLM.symm p ≠ q.endCenter :=
    sub_ne_zero.1 (norm_pos_iff.1 ((q.endRadius_pos _).trans hp₁))
  -- At `p`, `u` solves the Floer equation of the receiving pair of pants for `J_t`.
  have hpP : p ∈ {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1) ∧
      equivRealProdCLM.symm z ≠ q.plumbingMap L 1} :=
    mem_plumbedSphere_of_le_norm_sub_endCenter (.inr (ne_zero_and_ne_one_of_norm_sub_endCenter_lt
      hq hpc (hp₂.trans ((endRadius_lt_half hq two_pos).trans (by norm_num)))))
      ((endRadius_of_ne_inf hq (L - 1)).symm.trans_le
        (((q.endRadius_lt_endRadius_iff).2 (by linarith)).trans hp₁).le)
  have hJp : J p = Jn z.2 := by
    have hp : p = positiveEndChart q (z.1 + ρ, z.2) := congrArg _ hzρ
    rw [hp]
    exact hJ _ _ (by linarith) (by linarith)
  have h := hfl p hpP
  rw [hJp, ω.perturbedMFDeriv_congr_perturbation u
    (Ks' := fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
    (Kt' := fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I)
    (funext fun x ↦ congrArg (· 1) (plumbedPerturbation_eq_of_endRadius_lt hq hab hp₁ x))
    (funext fun x ↦ congrArg (· Complex.I) (plumbedPerturbation_eq_of_endRadius_lt hq hab hp₁ x))]
    at h
  -- Near `p` the clamped map is `u`, so it solves the same equation there, and the end reading
  -- turns it into the cylindrical equation of `H_q(t) dt`.
  have h' := ω.isComplexLinearMap_perturbedMFDeriv_of_eventuallyEq _ _
    ((neckClamp_eventuallyEq hp₁ hp₂).fun_comp u) h
  have := isComplexLinearMap_perturbedMFDeriv_comp_positiveEndChart_add
    (fun v x hv ↦ pairOfPantsPerturbation_eq_smul_endAngularForm hv x) hHper hHd ρ
    (by linarith) ((contMDiffAt_comp_neckClamp hq hL hu hpc).mdifferentiableAt (by simp)) h'
  rwa [positiveEndHamiltonian_of_endSign_eq_one Hb (endSign_eq_one hq)] at this

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
/-- **The energy of the clamped neck.** Let `u` be a smooth map of `Σ_L` with Floer energy at most
`E₀` for the plumbed perturbation. Then the energy of the clamped reading
`z ↦ u(C(φ'_q(z + (ρ, 0))))` for `H_q(t) dt` over the open neck `(2 - ρ, L - 2 - ρ) × (0, 1)` is
at most `E₀`. -/
private theorem setLIntegral_floerEnergyDensity_comp_neckClamp_le (hq : q ≠ inf)
    (hab : Hb q = Ha inf) (hHper : Periodic (Hb q) 1)
    (hHd : ∀ t, MDifferentiable I 𝓘(ℝ) (Hb q t)) {L ρ E₀ : ℝ} (hL : 2 < L) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u {z | (equivRealProdCLM.symm z ≠ 0 ∧
      equivRealProdCLM.symm z ≠ 1) ∧ equivRealProdCLM.symm z ≠ q.plumbingMap L 1})
    (hE : ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ plumbedPerturbation Ha Hb q L (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ plumbedPerturbation Ha Hb q L (equivRealProdCLM.symm z) x Complex.I) u z) ≤
        ENNReal.ofReal E₀) :
    ∫⁻ z in Ioo (2 - ρ) (L - 2 - ρ) ×ˢ Ioo 0 1, ENNReal.ofReal (ω.floerEnergyDensity
      (fun _ _ ↦ 0) (fun w ↦ Hb q w.2)
      (fun z ↦ (u ∘ neckClamp q L) (positiveEndChart q (z + (ρ, 0)))) z) ≤ ENNReal.ofReal E₀ := by
  set U : Set (ℝ × ℝ) := {y | q.endRadius (L - 2) < ‖equivRealProdCLM.symm y - q.endCenter‖ ∧
    ‖equivRealProdCLM.symm y - q.endCenter‖ < q.endRadius 2}
  have hc : Continuous fun y : ℝ × ℝ ↦ ‖equivRealProdCLM.symm y - q.endCenter‖ :=
    (equivRealProdCLM.symm.continuous.sub continuous_const).norm
  have hU : IsOpen U := (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)
  -- The energy of the reading is that of the clamped map over the image of the neck.
  have heq := setLIntegral_floerEnergyDensity_comp_positiveEndChart_add_eq (ω := ω) q
    (fun v x hv ↦ pairOfPantsPerturbation_eq_smul_endAngularForm hv x) hHper hHd
    (u := u ∘ neckClamp q L) (fun y hy ↦ ((contMDiffAt_comp_neckClamp hq hL hu
      (ne_endCenter (mem_thricePuncturedSphereReal_iff.1 hy) q)).mdifferentiableAt
        (by simp)).mdifferentiableWithinAt) ρ (s := Ioo (2 - ρ) (L - 2 - ρ) ×ˢ Ioo 0 1)
    (measurableSet_Ioo.prod measurableSet_Ioo) (t₀ := 0)
    (fun z hz ↦ ⟨mem_Ioi.2 (max_lt (by simp only [Prod.fst_add]; linarith [hz.1.1])
      (by simp only [Prod.fst_add]; linarith [hz.1.1])), by simpa using hz.2⟩)
  rw [positiveEndHamiltonian_of_endSign_eq_one Hb (endSign_eq_one hq)] at heq
  -- The image lies in the open neck `U`, where the clamped map is `u` and the two perturbations
  -- agree.
  refine heq.trans_le ((lintegral_mono_set ?_).trans ((le_of_eq
    (setLIntegral_congr_fun hU.measurableSet fun y hy ↦ ?_)).trans
      ((setLIntegral_le_lintegral _ _).trans hE)))
  · rintro _ ⟨z, hz, rfl⟩
    have hn := norm_symm_positiveEndChart_sub_endCenter hq (z + (ρ, 0))
    rw [Prod.fst_add] at hn
    exact ⟨hn ▸ (q.endRadius_lt_endRadius_iff).2 (by linarith [hz.1.2]),
      hn ▸ (q.endRadius_lt_endRadius_iff).2 (by linarith [hz.1.1])⟩
  · rw [ω.floerEnergyDensity_congr_of_eventuallyEq _ _
      ((neckClamp_eventuallyEq hy.1 hy.2).fun_comp u), comp_id,
      ω.floerEnergyDensity_congr_perturbation u
        (Ks := fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
        (Kt := fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I)
        (Ks' := fun z x ↦ plumbedPerturbation Ha Hb q L (equivRealProdCLM.symm z) x 1)
        (Kt' := fun z x ↦ plumbedPerturbation Ha Hb q L (equivRealProdCLM.symm z) x Complex.I)
        (funext fun x ↦ congrArg (· 1) (plumbedPerturbation_eq_of_endRadius_lt hq hab hy.1 x).symm)
        (funext fun x ↦
          congrArg (· Complex.I) (plumbedPerturbation_eq_of_endRadius_lt hq hab hy.1 x).symm)]

omit [I.Boundaryless] [CompactSpace M] in
/-- **The clamped neck of a solution on the plumbed sphere is a Floer band.** Let `u` be a smooth
solution on `Σ_L`, `L > 2`, of the Floer equation of the plumbed perturbation, for structures `J`
equal to `J_t` on the neck `2 ≤ s ≤ L - 2` of the end `q`, tamed by `ω` there, with Floer energy at
most `E₀ ≥ 0`. Read the clamped map `u ∘ C`, `C` the neck clamp, through `φ'_q` at the height `ρ`:
`w(z) = u(C(φ'_q(z + (ρ, 0))))`. Then `w` is smooth on the whole cylinder and of period one in `t`,
it agrees with `z ↦ u(φ'_q(z + (ρ, 0)))` on the open neck `2 < s + ρ < L - 2`, and on the band
`3 - ρ ≤ s ≤ L - 3 - ρ` it solves the Floer equation of `H_q(t) dt` and `J_t`, with integrable
energy density over `[3 - ρ, L - 3 - ρ] × [0, 1)` and energy at most `E₀` there. -/
private theorem floer_and_integrableOn_and_setIntegral_le_comp_neckClamp
    (hω : ω.IsNondegenerate) (hq : q ≠ inf) (hab : Hb q = Ha inf) (hHper : Periodic (Hb q) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 2 (uncurry (Hb q)))
    {Jn : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (Jn t x)) {L ρ E₀ : ℝ} (hL : 2 < L)
    {u : ℝ × ℝ → M} {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u {z | (equivRealProdCLM.symm z ≠ 0 ∧
      equivRealProdCLM.symm z ≠ 1) ∧ equivRealProdCLM.symm z ≠ q.plumbingMap L 1})
    (hfl : ∀ z ∈ {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1) ∧
        equivRealProdCLM.symm z ≠ q.plumbingMap L 1},
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z)) (ω.perturbedMFDeriv
        (fun z x ↦ plumbedPerturbation Ha Hb q L (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation Ha Hb q L (equivRealProdCLM.symm z) x Complex.I)
        u z).toLinearMap)
    (hJ : ∀ s t, 2 ≤ s → s ≤ L - 2 → J (positiveEndChart q (s, t)) = Jn t) (hE0 : 0 ≤ E₀)
    (hE : ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ plumbedPerturbation Ha Hb q L (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ plumbedPerturbation Ha Hb q L (equivRealProdCLM.symm z) x Complex.I) u z) ≤
        ENNReal.ofReal E₀) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞)
        (fun z ↦ (u ∘ neckClamp q L) (positiveEndChart q (z + (ρ, 0)))) ∧
      (∀ s t, (u ∘ neckClamp q L) (positiveEndChart q ((s, t + 1) + (ρ, 0))) =
        (u ∘ neckClamp q L) (positiveEndChart q ((s, t) + (ρ, 0)))) ∧
      (∀ z : ℝ × ℝ, 2 < z.1 + ρ → z.1 + ρ < L - 2 →
        (u ∘ neckClamp q L) (positiveEndChart q (z + (ρ, 0))) =
          u (positiveEndChart q (z + (ρ, 0)))) ∧
      (∀ z : ℝ × ℝ, z.1 ∈ Icc (3 - ρ) (L - 3 - ρ) →
        IsComplexLinearMap (AlmostComplexStructure.product ℝ)
          (Jn z.2 ((u ∘ neckClamp q L) (positiveEndChart q (z + (ρ, 0)))))
          (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ Hb q w.2)
            (fun z ↦ (u ∘ neckClamp q L) (positiveEndChart q (z + (ρ, 0)))) z).toLinearMap) ∧
      IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ Hb q w.2)
        (fun z ↦ (u ∘ neckClamp q L) (positiveEndChart q (z + (ρ, 0)))))
        (Icc (3 - ρ) (L - 3 - ρ) ×ˢ Ico 0 1) ∧
      ∫ z in Icc (3 - ρ) (L - 3 - ρ) ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ Hb q w.2) (fun z ↦ (u ∘ neckClamp q L) (positiveEndChart q (z + (ρ, 0)))) z ≤
          E₀ := by
  set w : ℝ × ℝ → M := fun z ↦ (u ∘ neckClamp q L) (positiveEndChart q (z + (ρ, 0)))
  have hHd (t : ℝ) : MDifferentiable I 𝓘(ℝ) (Hb q t) :=
    (hHs.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by norm_num)
  have hwfl (z : ℝ × ℝ) (h₁ : 2 < z.1 + ρ) (h₂ : z.1 + ρ < L - 2) :=
    isComplexLinearMap_perturbedMFDeriv_comp_neckClamp (ω := ω) hq hab hHper hHd hL hu hfl hJ
      h₁ h₂
  -- The clamped reading is smooth on the whole cylinder, since `φ'_q` never reaches `c_q`.
  have hws : ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) w := fun z ↦
    ContMDiffAt.comp (f := fun z ↦ positiveEndChart q (z + (ρ, 0))) z
      (contMDiffAt_comp_neckClamp hq hL hu (by
        rw [positiveEndChart_apply]
        exact equivRealProdCLM_symm_endChart_ne_endCenter q _))
      (((contDiff_positiveEndChart q ((⊤ : ℕ∞) : WithTop ℕ∞)).comp
        (contDiff_id.add contDiff_const)).contMDiff z)
  -- Over the open neck `Ω` the energy bound is one for the Bochner integral, since the Hamiltonian
  -- vector fields of `0` and of `H_q(t)` are continuous.
  set Ω : Set (ℝ × ℝ) := Ioo (2 - ρ) (L - 2 - ρ) ×ˢ Ioo 0 1
  have hΩ : IsOpen Ω := isOpen_Ioo.prod isOpen_Ioo
  have hX {K : ℝ × ℝ → M → ℝ} (hK : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 2 (uncurry K)) :
      ContinuousOn (fun p : (ℝ × ℝ) × M ↦
        (⟨p.2, ω.hamiltonianVectorField (K p.1) p.2⟩ : TangentBundle I M)) (Ω ×ˢ univ) :=
    (hω.contMDiff_hamiltonianVectorField_uncurry (n := 1) (by simp) hK).continuous.continuousOn
  have hf0 (z : ℝ × ℝ) (hz : z ∈ Ω) :
      0 ≤ ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ Hb q w.2) w z :=
    floerEnergyDensity_nonneg hω (hJt _ _) (hwfl z (by linarith [hz.1.1]) (by linarith [hz.1.2]))
  obtain ⟨hint, hle⟩ := ω.integrableOn_and_setIntegral_floerEnergyDensity_le hΩ subset_rfl
    (hws.contMDiffOn.of_le (by simp)) (hX contMDiff_const)
    (hX (hHs.comp ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd))) hf0 hE0
    (setLIntegral_floerEnergyDensity_comp_neckClamp_le hq hab hHper hHd hL hu hE)
  -- The band `[3 - ρ, L - 3 - ρ] × [0, 1)` lies in `Ω` up to a null set.
  have hsub : Icc (3 - ρ) (L - 3 - ρ) ×ˢ Ico (0 : ℝ) 1 ≤ᵐ[volume] Ω := by
    have h : Icc (3 - ρ) (L - 3 - ρ) ×ˢ Ico (0 : ℝ) 1 ≤ᵐ[volume]
        Ioo (2 - ρ) (L - 2 - ρ) ×ˢ Ico (0 : ℝ) 1 :=
      Eventually.of_forall fun y (hy : y ∈ Icc (3 - ρ) (L - 3 - ρ) ×ˢ Ico (0 : ℝ) 1) ↦
        ⟨⟨by linarith [hy.1.1], by linarith [hy.1.2]⟩, hy.2⟩
    exact h.trans (Measure.set_prod_ae_eq .rfl Ioo_ae_eq_Ico.symm).subset
  have hnn := (ae_restrict_iff' hΩ.measurableSet).2 (ae_of_all volume hf0)
  refine ⟨hws, fun s t ↦ ?_, fun z h₁ h₂ ↦ ?_, fun z hz ↦ hwfl z (by linarith [hz.1])
    (by linarith [hz.2]), hint.mono_set_ae hsub, (setIntegral_mono_set hint hnn hsub).trans hle⟩
  · rw [Prod.mk_add_mk, Prod.mk_add_mk, add_zero, add_zero, comp_apply, comp_apply,
      positiveEndChart_add_one]
  · -- On the open neck the clamp fixes the point.
    have hn := norm_symm_positiveEndChart_sub_endCenter hq (z + (ρ, 0))
    rw [Prod.fst_add] at hn
    rw [comp_apply, (neckClamp_eventuallyEq (hn ▸ (q.endRadius_lt_endRadius_iff).2 h₂)
      (hn ▸ (q.endRadius_lt_endRadius_iff).2 h₁)).eq_of_nhds, id]

/-! ### Breaking along the neck -/

/-- **Floer solutions on plumbed four-punctured spheres break off a Floer cylinder along the
neck.** Let `ω` be a nondegenerate two-form on a compact boundaryless manifold `M`, such as a closed
symplectic manifold. Plumb the output end of a pair of pants with Hamiltonians `Ha` into the input
end `q ≠ ∞` of a pair of pants with Hamiltonians `Hb`, with `Hb q = Ha ∞`, along necks of lengths
`Lₖ > 2`. Let `H_q = Hb q` be `C⁴` and of period one in time, with all its `1`-periodic orbits
nondegenerate, and let `J_t(x)` be almost complex structures on the tangent spaces of `M`, of period
one in `t` and `C³` in the charts of `M`. Let `e : M → F` be a `C¹` injective map with injective
differential into a finite-dimensional normed space, such as a Whitney embedding, with the
structures `J_t` uniformly tame with respect to `e`, `c ‖d e v‖² ≤ ω(v, J_t v)` with `c > 0`. There
is a threshold `δ > 0` with the following property. Let `uₖ` be smooth maps of the plumbed spheres
`Σ_{Lₖ} = ℂ ∖ {0, 1, ψ_{Lₖ}(1)}`, read in real coordinates, which solve there the Floer equation of
the plumbed perturbation for structures `Jₖ` equal to `J_t` on the necks, at the points `φ'_q(s, t)`
of the positive end chart of `q` with `2 ≤ s ≤ Lₖ - 2`, and whose Floer energy is at most `E₀ ≥ 0`.
Let `ρₖ → ∞` be heights with `Lₖ - ρₖ → ∞`. Then there are a subsequence `φ`, a finite set `Z` in
the strip `ℝ × [0, 1)` with `#Z * δ ≤ E₀` and a map `v` of period one in `t` such that, writing `G`
for the complement of the translates `Z + (0, n)` of `Z`,

* `v` is `C¹` on `G` and solves there the Floer equation of `H_q(t) dt` and `J_t`;
* along `φ` the readings `z ↦ uₖ(φ'_q(z + (ρₖ, 0)))` of the necks converge to `v` on `G`, locally
  uniformly after applying `e`;
* the energy density of `v` is integrable over the strip `ℝ × [0, 1)`, with energy at most `E₀`;
* there are `1`-periodic orbits `x₋` and `x₊` of `H_q` such that the loops `t ↦ v(s, t)` converge
  to `x₋` as `s → -∞` and to `x₊` as `s → ∞`, pointwise in `M` and uniformly after applying `e`. -/
theorem
    exists_pos_forall_exists_mem_periodicSolutions_subseq_off_translates_plumbedPerturbation_neck
    [FiniteDimensional ℝ F] (hω : ω.IsNondegenerate) (hq : q ≠ inf) (hab : Hb q = Ha inf)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (Hb q))) (hHper : Periodic (Hb q) 1)
    {Jn : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJn : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α Jn)
      (univ ×ˢ (extChartAt I α).target))
    (hJper : Periodic Jn 1) (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ x, Injective (mvfderiv I e x)) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ t x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (Jn t x v))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hb q t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (Hb q t)) 0 1) (x 0)) :
    ∃ δ > 0, ∀ ⦃L ρ : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃E₀ : ℝ⦄,
      (∀ k, 2 < L k) → Tendsto ρ atTop atTop → Tendsto (fun k ↦ L k - ρ k) atTop atTop →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z | (equivRealProdCLM.symm z ≠ 0 ∧
        equivRealProdCLM.symm z ≠ 1) ∧ equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1}) →
      (∀ k, ∀ z ∈ {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1) ∧
          equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1},
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z)) (ω.perturbedMFDeriv
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap) →
      (∀ k s t, 2 ≤ s → s ≤ L k - 2 → J k (positiveEndChart q (s, t)) = Jn t) → 0 ≤ E₀ →
      (∀ k, ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z) ≤ ENNReal.ofReal E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn
          (fun n z ↦ e (u (φ n) (positiveEndChart q (z + (ρ (φ n), 0))))) (e ∘ v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jn y.2 (v y))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun z ↦ Hb q z.2) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ Hb q z.2) v)
          (univ ×ˢ Ico 0 1) ∧
        ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ Hb q z.2) v y ≤ E₀ ∧
        (∃ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hb q t)) 1,
          TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x) atBot ∧
            ∀ t, Tendsto (fun s ↦ v (s, t)) atBot (𝓝 (x t))) ∧
        ∃ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hb q t)) 1,
          TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x) atTop ∧
            ∀ t, Tendsto (fun s ↦ v (s, t)) atTop (𝓝 (x t)) := by
  obtain ⟨δ, hδ, hneck⟩ :=
    exists_pos_forall_exists_mem_periodicSolutions_subseq_off_translates_Icc_cylindrical hω hH
      hHper hJn hJper he he_inj hde hc hJc hnd
  refine ⟨δ, hδ, fun L ρ u J E₀ hL hρ hLρ hu hfl hJ hE0 hE ↦ ?_⟩
  -- Each clamped neck is a Floer band of `H_q(t) dt` and `J_t` with energy at most `E₀`.
  have hk (k : ℕ) := floer_and_integrableOn_and_setIntegral_le_comp_neckClamp hω hq hab hHper
    (hH.of_le (by norm_num)) (fun t x ↦ hω.tames_of_mul_norm_sq_le (hde x) hc (hJc t x))
    (ρ := ρ k) (hL k) (hu k) (hfl k) (hJ k) hE0 (hE k)
  have hσ : Tendsto (fun k ↦ 3 - ρ k) atTop atBot := by
    simpa [sub_eq_add_neg] using tendsto_atBot_add_const_left _ 3 (tendsto_neg_atTop_atBot.comp hρ)
  have hτ : Tendsto (fun k ↦ L k - 3 - ρ k) atTop atTop :=
    (tendsto_atTop_add_const_right _ (-3) hLρ).congr fun k ↦ by ring
  obtain ⟨φ, Z, v, hφ, hZ, hcard, hvC1, hvper, hconv, hvfl, hvint, hvE, hxm, hxp⟩ :=
    hneck hσ hτ (fun k ↦ (hk k).1) (fun k ↦ (hk k).2.1) (fun k ↦ (hk k).2.2.2.1)
      (fun k ↦ (hk k).2.2.2.2.1) (fun k ↦ (hk k).2.2.2.2.2)
  refine ⟨φ, Z, v, hφ, hZ, hcard, hvC1, hvper, ?_, hvfl, hvint, hvE, hxm, hxp⟩
  -- Near every point, the clamped necks eventually agree with the necks.
  rw [tendstoLocallyUniformlyOn_iff_filter] at hconv ⊢
  intro x hx
  refine (hconv x hx).congr ((((hρ.comp hφ.tendsto_atTop).eventually_gt_atTop (3 - x.1)).and
    ((hLρ.comp hφ.tendsto_atTop).eventually_gt_atTop (x.1 + 3))).prod_mk
      (mem_nhdsWithin_of_mem_nhds (continuous_fst.continuousAt.preimage_mem_nhds
        (Ioo_mem_nhds (sub_one_lt x.1) (lt_add_one x.1)))) |>.mono ?_)
  rintro ⟨n, y⟩ ⟨⟨hn₁, hn₂⟩, hy⟩
  simp only [comp_apply] at hn₁ hn₂
  exact congrArg e ((hk (φ n)).2.2.1 y (by linarith [hy.1]) (by linarith [hy.2]))

end TauCeti.SmoothTwoForm.IsNondegenerate
