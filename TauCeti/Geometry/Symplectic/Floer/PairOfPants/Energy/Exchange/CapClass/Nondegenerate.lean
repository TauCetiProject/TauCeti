/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Exchange.CapClass
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.ExponentialDecay.Manifold
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Geometry.Symplectic.Floer.Manifold.Translation
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Output

/-!
# The energy of the input-exchange family with nondegenerate ends at cap classes

Graded commutativity of the pair-of-pants product is proved with the input-exchange family
`K_c = TauCeti.Floer.exchangePerturbation H c`, `0 ≤ c ≤ 1`, of perturbation data on the pair of
pants `S = ℂ ∖ {0, 1}`, whose output end is the end at `∞` recentred at `c`. The energy identity of
a member of the family at cap classes of its asymptotic orbits, and the action bound and the energy
cutoff it gives
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Exchange.CapClass`), hold for maps whose
loops along the input ends and along the recentred output end converge in `C¹`, through charts of
`M`, to smooth loops. This file shows that a Floer solution of the family whose ends are cylindrical
and nondegenerate in symplectic charts has such ends, and so removes these `C¹` hypotheses from the
three statements, as `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.CapClass.Nondegenerate`
does for the pair of pants. The constants of the bounds are `C₀ + C₁ + C_∞` for `|H_q| ≤ C_q`,
whatever `c ∈ [0, 1]`.

**The ends in charts.** Suppose that, beyond some height `s₀`, the end `q` of `u` lies in a
compact set `B_q` in the source of a symplectic chart `φ_q` which reads `H_q` as a smooth
`1`-periodic Hamiltonian `F_q` whose `1`-periodic orbits in `φ_q(B_q)` are nondegenerate, and the
almost complex structures are cylindrical there, read in the chart as a `C²` family; for the
output end, all this is asked of the end recentred at `c`, the points `φ_∞(-s, t) + c` for the end
chart `φ_∞` of `∞`.

* **The input ends.** Beyond the height `2` the member `K_c` is `H_q(t) dt` on the input end `q`
  (`TauCeti.Floer.exchangePerturbation_eq_smul_endAngularForm`), so the exponential convergence of
  an end of a Floer solution in a manifold
  (`exists_contDiff_eventually_norm_sub_add_norm_fderiv_sub_le_endChart`) applies to `u` there.
* **The recentred output end.** Beyond the height `2` of the output end, `K_c` at `w + c` is
  `H_∞(t) dt` in the end coordinate of `∞` at `w`
  (`TauCeti.Floer.exchangePerturbation_add_eq_smul_endAngularForm`). The translate
  `v(z) = u(z + (c, 0))` solves the Floer equation for the translated datum
  (`TauCeti.SmoothTwoForm.perturbedMFDeriv_comp_add_right`), with the same energy
  (`TauCeti.SmoothTwoForm.lintegral_floerEnergyDensity_comp_add_right`), on the translate of `S`,
  which contains the far part of the end of `∞`
  (`TauCeti.Floer.exists_forall_positiveEndChart_inf_add_mem_sdiff`). The exponential convergence
  applied to the end `∞` of `v` is the convergence of the recentred output end of `u`, read with
  the height reversed (`TauCeti.norm_fderiv_comp_neg_fst_sub_snd_smulRight`).

## Main results

In the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`:

* `integral_floerEnergyDensity_exchangePerturbation_eq_action_add_action_sub_action_of_cylindrical`:
  the energy identity
  `E(u) = A_{H₀}(γ₀, κ₀) + A_{H₁}(γ₁, κ₁) - A_{H_∞}(γ, κ) + a((κ₀ ⊔_u κ₁) -ᵥ κ) - ∫_S R_{K_c}(u)`
  for a Floer solution with integrable energy and nondegenerate ends.
* `neg_sum_le_action_add_action_sub_action_of_isComplexLinearMap_exchangePerturbation_`
  `of_cylindrical`: for tame structures, the combination of capped actions and the area of the
  class is at least `-(C₀ + C₁ + C_∞)`, with no hypothesis on the energy of `u`.
* `integral_floerEnergyDensity_exchangePerturbation_le_action_add_action_sub_action_add_`
  `of_cylindrical`: the energy cutoff, the energy is at most that combination plus `C₀ + C₁ + C_∞`.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2, on exponential decay at nondegenerate ends.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the graded commutativity of the pair-of-pants product and its energy
  estimate.
-/

public section

open Set Real Function MeasureTheory Filter TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture CategoryTheory AlgebraicTopology HomotopyGroup
open scoped Topology NNReal _root_.Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

-- `ω` names the two-form here, so the `ContDiff` scope, whose notation includes `ω`, is not
-- opened, and smoothness `∞` is written out.
variable {E G V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω₀ : SymplecticForm V} {H' : Puncture → ℝ → V → ℝ} {c : ℝ}

section Ends

variable {M : Type*} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ}
  {u : ℝ × ℝ → M} {J : ∀ z, AlmostComplexStructure (TangentSpace I (u z))}

/-- An input end of a Floer solution of the input-exchange family that is cylindrical and
nondegenerate in a symplectic chart converges in `C¹` to a smooth loop in the chart: beyond the
height `2` the member `K_c` is `H_q(t) dt` on the end `q`, so the exponential convergence of the
ends of Floer solutions in a manifold applies. -/
private theorem exists_inputEndHypotheses_exchangePerturbation (hω : ω.IsNondegenerate)
    {q : Puncture} (hq : q ≠ .inf) (hH : Periodic (H q) 1)
    (hHs : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry (H q))) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u thricePuncturedSphereReal)
    (hfloer : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv
          (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
          u z).toLinearMap)
    (hE : ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I) u z) ≠ ⊤)
    {s₀ : ℝ} {B : Set M} (hB : IsCompact B)
    (huB : ∀ ζ : ℝ × ℝ, s₀ < ζ.1 → u (positiveEndChart q ζ) ∈ B)
    {Jq : ℝ → (y : M) → AlmostComplexStructure (TangentSpace I y)}
    (hJq : ∀ s t, s₀ < s → J (endChart q (s, t)) = Jq t (u (endChart q (s, t))))
    (hJt : ∀ t, ∀ y ∈ B, (hω.symplecticFormAt y).Tames (Jq t y))
    (φ : PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞)) (hBφ : B ⊆ φ.source)
    (hφ : ∀ y ∈ B, ∀ v w : TangentSpace I y,
      ω.eval₂ y v w = ω₀ (mvfderiv I φ y v) (mvfderiv I φ y w))
    (hHH' : ∀ t, ∀ y ∈ B, H q t =ᶠ[𝓝 y] H' q t ∘ φ)
    (hH' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry (H' q)))
    (hH'per : Periodic (H' q) 1) {J' : ℝ → V → AlmostComplexStructure V}
    (hJJ' : ∀ t, ∀ y ∈ B, IsComplexLinearMap (Jq t y) (J' t (φ y)) (mvfderiv I φ y).toLinearMap)
    {W : Set (ℝ × V)} (hW : IsOpen W)
    (hJ' : ContDiffOn ℝ 2 (fun p : ℝ × V ↦ (J' p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJ'per : Periodic J' 1) (hBW : univ ×ˢ (φ '' B) ⊆ W)
    {L : ℝ≥0} (hL : LipschitzWith L (ω₀.timeDependentHamiltonianSuspension (H' q)))
    (hnd : ∀ x : ℝ → V, Periodic x 1 →
      (∀ t, HasDerivAt x (ω₀.hamiltonianVectorField (H' q t) (x t)) t) → (∀ t, x t ∈ φ '' B) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω₀.timeDependentHamiltonianFlow (H' q) hL 0 1) (x 0)) :
    ∃ ξ : ℝ → V, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ ∧ Periodic ξ 1 ∧ (∀ t, ξ t ∈ φ.target) ∧
      (∀ᶠ s in atTop, ∀ t, u (endChart q (s, t)) ∈ φ.source) ∧
      ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖φ (u (endChart q (s, t))) - ξ t‖ +
        ‖fderiv ℝ (φ ∘ u ∘ endChart q) (s, t) -
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ t)‖ ≤ ε := by
  have hε := endSign_eq_one hq
  have ha : s₀ ≤ max s₀ 2 := le_max_left _ _
  obtain ⟨ξ, hξ, hper, -, -, ht, hsrc, hconv⟩ :=
    hω.exists_contDiff_eventually_norm_sub_add_norm_fderiv_sub_le_endChart q
      (K := exchangePerturbation H c) (T₀ := 2)
      (fun w x hw ↦ exchangePerturbation_eq_smul_endAngularForm hc₀ hc₁ hq hw x) hH hHs
      isOpen_thricePuncturedSphereReal hu hfloer hE (le_max_right s₀ 2)
      (fun ζ hζ ↦ positiveEndChart_mem_thricePuncturedSphereReal
        (two_pos.trans_le ((le_max_right s₀ 2).trans hζ.le)))
      hB (fun ζ hζ ↦ huB ζ (ha.trans_lt hζ))
      (fun s t hs ↦ by rw [hε, one_mul]; exact hJq s t (ha.trans_lt hs)) hJt φ hBφ hφ hHH' hH'
      hH'per hJJ' hW hJ' hJ'per hBW hL hnd
  simp only [hε, one_mul] at hsrc hconv
  exact ⟨ξ, hξ, hper, ht, hsrc, hconv⟩

/-- The output end of a Floer solution of the input-exchange family, recentred at `c`, that is
cylindrical and nondegenerate in a symplectic chart converges in `C¹` to a smooth loop in the
chart, read with the height reversed: the translate `z ↦ u(z + (c, 0))` solves the Floer equation
for the translated datum on the translate of `S`, with the same energy, and that datum is
`H_∞(t) dt` beyond the height `2` of the end of `∞`. -/
private theorem exists_outputEndHypotheses_exchangePerturbation (hω : ω.IsNondegenerate)
    (hH : Periodic (H .inf) 1) (hHs : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry (H .inf)))
    (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u thricePuncturedSphereReal)
    (hfloer : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv
          (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
          u z).toLinearMap)
    (hE : ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I) u z) ≠ ⊤)
    {s₀ : ℝ} {B : Set M} (hB : IsCompact B)
    (huB : ∀ ζ : ℝ × ℝ, s₀ < ζ.1 → u (positiveEndChart .inf ζ + (c, 0)) ∈ B)
    {Jq : ℝ → (y : M) → AlmostComplexStructure (TangentSpace I y)}
    (hJq : ∀ s t, s₀ < s →
      J (endChart .inf (-s, t) + (c, 0)) = Jq t (u (endChart .inf (-s, t) + (c, 0))))
    (hJt : ∀ t, ∀ y ∈ B, (hω.symplecticFormAt y).Tames (Jq t y))
    (φ : PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞)) (hBφ : B ⊆ φ.source)
    (hφ : ∀ y ∈ B, ∀ v w : TangentSpace I y,
      ω.eval₂ y v w = ω₀ (mvfderiv I φ y v) (mvfderiv I φ y w))
    (hHH' : ∀ t, ∀ y ∈ B, H .inf t =ᶠ[𝓝 y] H' .inf t ∘ φ)
    (hH' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry (H' .inf)))
    (hH'per : Periodic (H' .inf) 1) {J' : ℝ → V → AlmostComplexStructure V}
    (hJJ' : ∀ t, ∀ y ∈ B, IsComplexLinearMap (Jq t y) (J' t (φ y)) (mvfderiv I φ y).toLinearMap)
    {W : Set (ℝ × V)} (hW : IsOpen W)
    (hJ' : ContDiffOn ℝ 2 (fun p : ℝ × V ↦ (J' p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJ'per : Periodic J' 1) (hBW : univ ×ˢ (φ '' B) ⊆ W)
    {L : ℝ≥0} (hL : LipschitzWith L (ω₀.timeDependentHamiltonianSuspension (H' .inf)))
    (hnd : ∀ x : ℝ → V, Periodic x 1 →
      (∀ t, HasDerivAt x (ω₀.hamiltonianVectorField (H' .inf t) (x t)) t) →
      (∀ t, x t ∈ φ '' B) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω₀.timeDependentHamiltonianFlow (H' .inf) hL 0 1) (x 0)) :
    ∃ ξ : ℝ → V, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ ∧ Periodic ξ 1 ∧ (∀ t, ξ t ∈ φ.target) ∧
      (∀ᶠ s in atTop, ∀ t, u (endChart .inf (-s, t) + (c, 0)) ∈ φ.source) ∧
      ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖φ (u (endChart .inf (-s, t) + (c, 0))) - ξ t‖ +
        ‖fderiv ℝ (fun z : ℝ × ℝ ↦ φ (u (endChart .inf (-z.1, z.2) + (c, 0)))) (s, t) -
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ t)‖ ≤ ε := by
  -- Far out, the recentred output end lies in `S`.
  obtain ⟨T₁, hT₁⟩ := exists_forall_positiveEndChart_inf_add_mem_sdiff c ∅
  have ha : s₀ ≤ max s₀ (max 2 T₁) := le_max_left _ _
  have hb : max 2 T₁ ≤ max s₀ (max 2 T₁) := le_max_right _ _
  have hD (z : ℝ × ℝ) := ω.perturbedMFDeriv_comp_add_right
    (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
    (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I) u (c, 0) z
  have hEt := ω.lintegral_floerEnergyDensity_comp_add_right
    (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
    (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I) u (c, 0)
    thricePuncturedSphereReal
  -- The translate of the datum by `(c, 0)` is the datum at the points `w + c`.
  simp only [TauCeti.Complex.equivRealProdCLM_symm_add_prodMk_zero] at hD hEt
  obtain ⟨ξ, hξ, hper, -, -, ht, hsrc, hconv⟩ :=
    hω.exists_contDiff_eventually_norm_sub_add_norm_fderiv_sub_le_endChart .inf
      (K := fun w x ↦ exchangePerturbation H c (w + c) x) (T₀ := 2)
      (u := fun z ↦ u (z + (c, 0))) (J := fun z ↦ J (z + (c, 0)))
      (U := (· + (c, 0)) ⁻¹' thricePuncturedSphereReal)
      (fun w x hw ↦ exchangePerturbation_add_eq_smul_endAngularForm hc₀ hc₁
        (by rwa [endSign_inf, neg_one_mul] at hw) x) hH hHs
      (isOpen_thricePuncturedSphereReal.preimage (continuous_id.add continuous_const))
      (hu.comp (contDiff_id.add contDiff_const).contMDiff.contMDiffOn fun _ hz ↦ hz)
      (fun z hz ↦ by rw [hD]; exact hfloer _ hz) (by rwa [hEt]) ((le_max_left 2 T₁).trans hb)
      (fun ζ hζ ↦ (hT₁ ζ (((le_max_right 2 T₁).trans hb).trans_lt hζ)).1) hB
      (fun ζ hζ ↦ huB ζ (ha.trans_lt hζ))
      (fun s t hs ↦ by rw [endSign_inf, neg_one_mul]; exact hJq s t (ha.trans_lt hs)) hJt φ hBφ
      hφ hHH' hH' hH'per hJJ' hW hJ' hJ'per hBW hL hnd
  simp only [endSign_inf, neg_one_mul] at hsrc hconv
  refine ⟨ξ, hξ, hper, ht, hsrc, fun ε hε ↦ (hconv ε hε).mono fun s hs t ↦ ?_⟩
  -- Reversing the height does not change the distance of the derivative to that of a stationary
  -- cylinder.
  have h₁ := norm_fderiv_comp_neg_fst_sub_snd_smulRight
    (u := (φ ∘ fun z ↦ u (z + (c, 0))) ∘ endChart .inf) (z := (s, t)) (deriv ξ t)
  have h₂ := hs t
  simp only [comp_def] at h₁ h₂
  linarith

/-- The ends of a Floer solution of the input-exchange family that are cylindrical and
nondegenerate in symplectic charts satisfy the end hypotheses of the energy identity of the family
at cap classes: the input ends converge in `C¹` to smooth loops in their charts, and so does the
output end recentred at `c`, read with the height reversed. -/
private theorem exists_endHypotheses_exchangePerturbation
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q))) (hc₀ : 0 ≤ c)
    (hc₁ : c ≤ 1)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u thricePuncturedSphereReal)
    (hfloer : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv
          (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
          u z).toLinearMap)
    (hE : ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I) u z) ≠ ⊤)
    {s₀ : ℝ} {B : Puncture → Set M} (hB : ∀ q, IsCompact (B q))
    (huB : ∀ q ≠ .inf, ∀ ζ : ℝ × ℝ, s₀ < ζ.1 → u (positiveEndChart q ζ) ∈ B q)
    (huBinf : ∀ ζ : ℝ × ℝ, s₀ < ζ.1 → u (positiveEndChart .inf ζ + (c, 0)) ∈ B .inf)
    {Jq : Puncture → ℝ → (y : M) → AlmostComplexStructure (TangentSpace I y)}
    (hJq : ∀ q ≠ .inf, ∀ s t, s₀ < s → J (endChart q (s, t)) = Jq q t (u (endChart q (s, t))))
    (hJqinf : ∀ s t, s₀ < s →
      J (endChart .inf (-s, t) + (c, 0)) = Jq .inf t (u (endChart .inf (-s, t) + (c, 0))))
    (hJt : ∀ q t, ∀ y ∈ B q, (hω.symplecticFormAt y).Tames (Jq q t y))
    (φ : Puncture → PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞)) (hBφ : ∀ q, B q ⊆ (φ q).source)
    (hφ : ∀ q, ∀ y ∈ B q, ∀ v w : TangentSpace I y,
      ω.eval₂ y v w = ω₀ (mvfderiv I (φ q) y v) (mvfderiv I (φ q) y w))
    (hHH' : ∀ q t, ∀ y ∈ B q, H q t =ᶠ[𝓝 y] H' q t ∘ φ q)
    (hH' : ∀ q, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry (H' q)))
    (hH'per : ∀ q, Periodic (H' q) 1) {J' : Puncture → ℝ → V → AlmostComplexStructure V}
    (hJJ' : ∀ q t, ∀ y ∈ B q,
      IsComplexLinearMap (Jq q t y) (J' q t (φ q y)) (mvfderiv I (φ q) y).toLinearMap)
    {W : Puncture → Set (ℝ × V)} (hW : ∀ q, IsOpen (W q))
    (hJ' : ∀ q, ContDiffOn ℝ 2
      (fun p : ℝ × V ↦ (J' q p.1 p.2).toLinearMap.toContinuousLinearMap) (W q))
    (hJ'per : ∀ q, Periodic (J' q) 1) (hBW : ∀ q, univ ×ˢ (φ q '' B q) ⊆ W q)
    {L : Puncture → ℝ≥0}
    (hL : ∀ q, LipschitzWith (L q) (ω₀.timeDependentHamiltonianSuspension (H' q)))
    (hnd : ∀ q (x : ℝ → V), Periodic x 1 →
      (∀ t, HasDerivAt x (ω₀.hamiltonianVectorField (H' q t) (x t)) t) →
      (∀ t, x t ∈ φ q '' B q) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω₀.timeDependentHamiltonianFlow (H' q) (hL q) 0 1) (x 0)) :
    ∃ ξ : Puncture → ℝ → V,
      (ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ξ .zero) ∧ Periodic (ξ .zero) 1 ∧
        (∀ t, ξ .zero t ∈ (φ .zero).target) ∧
        (∀ᶠ s in atTop, ∀ t, u (endChart .zero (s, t)) ∈ (φ .zero).source) ∧
        ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖φ .zero (u (endChart .zero (s, t))) - ξ .zero t‖ +
          ‖fderiv ℝ (φ .zero ∘ u ∘ endChart .zero) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv (ξ .zero) t)‖ ≤ ε) ∧
      (ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ξ .one) ∧ Periodic (ξ .one) 1 ∧
        (∀ t, ξ .one t ∈ (φ .one).target) ∧
        (∀ᶠ s in atTop, ∀ t, u (endChart .one (s, t)) ∈ (φ .one).source) ∧
        ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖φ .one (u (endChart .one (s, t))) - ξ .one t‖ +
          ‖fderiv ℝ (φ .one ∘ u ∘ endChart .one) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv (ξ .one) t)‖ ≤ ε) ∧
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ξ .inf) ∧ Periodic (ξ .inf) 1 ∧
        (∀ t, ξ .inf t ∈ (φ .inf).target) ∧
        (∀ᶠ s in atTop, ∀ t, u (endChart .inf (-s, t) + (c, 0)) ∈ (φ .inf).source) ∧
        ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖φ .inf (u (endChart .inf (-s, t) + (c, 0))) - ξ .inf t‖ +
          ‖fderiv ℝ (fun z : ℝ × ℝ ↦ φ .inf (u (endChart .inf (-z.1, z.2) + (c, 0)))) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv (ξ .inf) t)‖ ≤ ε := by
  have hin (q : Puncture) (hq : q ≠ .inf) :=
    exists_inputEndHypotheses_exchangePerturbation hω hq (hH q) (hHs q) hc₀ hc₁ hu hfloer hE
      (hB q) (huB q hq) (hJq q hq) (hJt q) (φ q) (hBφ q) (hφ q) (hHH' q) (hH' q) (hH'per q)
      (hJJ' q) (hW q) (hJ' q) (hJ'per q) (hBW q) (hL q) (hnd q)
  obtain ⟨ξ₀, h₀⟩ := hin .zero (by decide)
  obtain ⟨ξ₁, h₁⟩ := hin .one (by decide)
  obtain ⟨ξ, h⟩ := exists_outputEndHypotheses_exchangePerturbation hω (hH .inf) (hHs .inf) hc₀ hc₁
    hu hfloer hE (hB .inf) huBinf hJqinf (hJt .inf) (φ .inf) (hBφ .inf) (hφ .inf) (hHH' .inf)
    (hH' .inf) (hH'per .inf) (hJJ' .inf) (hW .inf) (hJ' .inf) (hJ'per .inf) (hBW .inf) (hL .inf)
    (hnd .inf)
  exact ⟨fun | .zero => ξ₀ | .one => ξ₁ | .inf => ξ, h₀, h₁, h⟩

end Ends

section CapClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace G M] [I.Boundaryless] [IsManifold I
  (⊤ : ℕ∞) M] [CompactSpace M] [T2Space M]
  {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ} {u : ℝ × ℝ → M}
  {J : ∀ z, AlmostComplexStructure (TangentSpace I (u z))}
  {hσ : IsSmoothForm I 1 ω.val} {hdσ : mextDeriv ω.val = 0}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {ch : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}

/-- **The energy identity of the input-exchange family with nondegenerate ends at cap classes of
its asymptotic orbits.** Let `ω` be a closed nondegenerate two-form on a compact manifold `M`, `a` a
homomorphism on `H₂(M; ℤ)` which is the integral of `ω` on spherical classes based at the base
points of the loops `γ₀`, `γ₁` and `γ` below, and `K_c` the member `c ∈ [0, 1]` of the
input-exchange family of `C¹` period-one Hamiltonians `H_q`. Let `u` be a smooth solution of the
Floer equation `(du - X_{K_c})^{0,1} = 0` on `S` with integrable energy and symplectic area
densities, whose loops along the input ends `0`, `1` and along the output end recentred at `c`
converge to loops `γ₀`, `γ₁` and `γ`. Suppose that beyond a height `s₀` these ends lie in
compact sets `B_q` on which the almost complex structures are cylindrical structures `J_q(t)`, and
that `B_q` lies in the source of a symplectic chart `φ_q` reading `H_q` as a smooth `1`-periodic
Hamiltonian `F_q` with nondegenerate `1`-periodic orbits in `φ_q(B_q)` and `J_q` as a `C²` family,
as in `exists_contDiff_eventually_norm_sub_add_norm_fderiv_sub_le_endChart`. Then for cap classes
`κ₀`, `κ₁`, `κ` of these loops

`∫_S E = A_{H₀}(γ₀, κ₀) + A_{H₁}(γ₁, κ₁) - A_{H_∞}(γ, κ) + a((κ₀ ⊔_u κ₁) -ᵥ κ) - ∫_S R_{K_c}(u)`,

where `A_H` is the capped action `TauCeti.Floer.SphericalCapClass.action` and `κ₀ ⊔_u κ₁` the cap
class of `γ` glued from `κ₀` and `κ₁` along the seamed pair of pants of `u ∘ Φ_c`, for the
diffeomorphism `Φ_c = TauCeti.Floer.exchangeMap c`, as in
`integral_floerEnergyDensity_exchangePerturbation_eq_action_add_action_sub_action`. -/
theorem
    integral_floerEnergyDensity_exchangePerturbation_eq_action_add_action_sub_action_of_cylindrical
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q))) (hc₀ : 0 ≤ c)
    (hc₁ : c ≤ 1)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u thricePuncturedSphereReal)
    (hfloer : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv
          (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
          u z).toLinearMap)
    (hE : IntegrableOn (ω.floerEnergyDensity
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I) u)
      thricePuncturedSphereReal)
    (hA : IntegrableOn (fun z ↦ ω.val (u z)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)])
      thricePuncturedSphereReal)
    {s₀ : ℝ} {B : Puncture → Set M} (hB : ∀ q, IsCompact (B q))
    (huB : ∀ q ≠ .inf, ∀ ζ : ℝ × ℝ, s₀ < ζ.1 → u (positiveEndChart q ζ) ∈ B q)
    (huBinf : ∀ ζ : ℝ × ℝ, s₀ < ζ.1 → u (positiveEndChart .inf ζ + (c, 0)) ∈ B .inf)
    {Jq : Puncture → ℝ → (y : M) → AlmostComplexStructure (TangentSpace I y)}
    (hJq : ∀ q ≠ .inf, ∀ s t, s₀ < s → J (endChart q (s, t)) = Jq q t (u (endChart q (s, t))))
    (hJqinf : ∀ s t, s₀ < s →
      J (endChart .inf (-s, t) + (c, 0)) = Jq .inf t (u (endChart .inf (-s, t) + (c, 0))))
    (hJt : ∀ q t, ∀ y ∈ B q, (hω.symplecticFormAt y).Tames (Jq q t y))
    (φ : Puncture → PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞)) (hBφ : ∀ q, B q ⊆ (φ q).source)
    (hφ : ∀ q, ∀ y ∈ B q, ∀ v w : TangentSpace I y,
      ω.eval₂ y v w = ω₀ (mvfderiv I (φ q) y v) (mvfderiv I (φ q) y w))
    (hHH' : ∀ q t, ∀ y ∈ B q, H q t =ᶠ[𝓝 y] H' q t ∘ φ q)
    (hH' : ∀ q, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry (H' q)))
    (hH'per : ∀ q, Periodic (H' q) 1) {J' : Puncture → ℝ → V → AlmostComplexStructure V}
    (hJJ' : ∀ q t, ∀ y ∈ B q,
      IsComplexLinearMap (Jq q t y) (J' q t (φ q y)) (mvfderiv I (φ q) y).toLinearMap)
    {W : Puncture → Set (ℝ × V)} (hW : ∀ q, IsOpen (W q))
    (hJ' : ∀ q, ContDiffOn ℝ 2
      (fun p : ℝ × V ↦ (J' q p.1 p.2).toLinearMap.toContinuousLinearMap) (W q))
    (hJ'per : ∀ q, Periodic (J' q) 1) (hBW : ∀ q, univ ×ˢ (φ q '' B q) ⊆ W q)
    {L : Puncture → ℝ≥0}
    (hL : ∀ q, LipschitzWith (L q) (ω₀.timeDependentHamiltonianSuspension (H' q)))
    (hnd : ∀ q (x : ℝ → V), Periodic x 1 →
      (∀ t, HasDerivAt x (ω₀.hamiltonianVectorField (H' q t) (x t)) t) →
      (∀ t, x t ∈ φ q '' B q) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω₀.timeDependentHamiltonianFlow (H' q) (hL q) 0 1) (x 0))
    {y₀ y₁ y : M} {γ₀ : Path y₀ y₀} {γ₁ : Path y₁ y₁} {γ : Path y y}
    (hγ₀ : ∀ t : unitInterval, Tendsto (u ∘ endChart .zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
    (hγ₁ : ∀ t : unitInterval, Tendsto (u ∘ endChart .one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ : ∀ t : unitInterval, Tendsto (fun z ↦ u (endChart .inf z + (c, 0)))
      (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (ha₀ : ∀ b, a (hurewiczIntHom M y₀ 1 b) = sphereIntegralHom y₀ hσ hdσ b)
    (ha₁ : ∀ b, a (hurewiczIntHom M y₁ 1 b) = sphereIntegralHom y₁ hσ hdσ b)
    (ha : ∀ b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ hdσ b)
    (hc₀' : ∃ v, IsSmoothBasedCap I γ₀ v) (hc₁' : ∃ v, IsSmoothBasedCap I γ₁ v)
    (h₀₁ : ∃ v, IsSmoothBasedCap I ((pairOfPantsInputLoop
      (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
      (q := .zero) (by decide)).collaredTrans (pairOfPantsInputLoop
      (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
      (q := .one) (by decide))) v)
    (h₀ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop
      (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
      (q := .zero) (by decide)) v)
    (h₁ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop
      (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
      (q := .one) (by decide)) v)
    (hc' : ∃ v, IsSmoothBasedCap I γ v) (κ₀ : SphericalCapClass a ch γ₀)
    (κ₁ : SphericalCapClass a ch γ₁) (κ : SphericalCapClass a ch γ) :
    ∫ z in thricePuncturedSphereReal, ω.floerEnergyDensity
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I) u z =
      SphericalCapClass.action hσ hdσ ha₀ (H .zero) hc₀' κ₀ +
        SphericalCapClass.action hσ hdσ ha₁ (H .one) hc₁' κ₁ -
        SphericalCapClass.action hσ hdσ ha (H .inf) hc' κ +
        PeriodGroup.area _ _
          (SphericalCapClass.pantsGlue (pairOfPantsHom
            (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
            (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (hγ₀ t))
            (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (hγ₁ t))
            (fun t ↦ tendsto_comp_exchangeMap_comp_endChart_inf (hγ t)))
          (SphericalCapClass.transport (pairOfPantsSeam
            (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
            (by decide) (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (hγ₀ t))
            (fun t ↦ tendsto_comp_exchangeMap_comp_endChart_inf (hγ t))) κ₀)
          (SphericalCapClass.transport (pairOfPantsSeam
            (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
            (by decide) (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (hγ₁ t))
            (fun t ↦ tendsto_comp_exchangeMap_comp_endChart_inf (hγ t))) κ₁)
          -ᵥ κ) -
        ∫ z in thricePuncturedSphereReal, ω.hamiltonianCurvature
          (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
          z (u z) := by
  obtain ⟨ξ, ⟨hξ₀, hp₀, ht₀, hsrc₀, hconv₀⟩, ⟨hξ₁, hp₁, ht₁, hsrc₁, hconv₁⟩, hξ, hp, ht, hsrc,
      hconv⟩ :=
    exists_endHypotheses_exchangePerturbation hω hH hHs hc₀ hc₁ (hu.of_le (by simp)) hfloer
      hE.lintegral_lt_top.ne hB huB huBinf hJq hJqinf hJt φ hBφ hφ hHH' hH' hH'per hJJ' hW hJ'
      hJ'per hBW hL hnd
  exact hω.integral_floerEnergyDensity_exchangePerturbation_eq_action_add_action_sub_action hH hHs
    hc₀ hc₁ hu hE hA hγ₀ hγ₁ hγ hξ₀ hp₀ ht₀ hsrc₀ hconv₀ hξ₁ hp₁ ht₁ hsrc₁ hconv₁
    hξ hp ht hsrc hconv ha₀ ha₁ ha hc₀' hc₁' h₀₁ h₀ h₁ hc' κ₀ κ₁ κ

/-- **The capped actions along the input-exchange family with nondegenerate ends are bounded
below.** Under the hypotheses of
`integral_floerEnergyDensity_exchangePerturbation_eq_action_add_action_sub_action_of_cylindrical`,
without the integrability of the energy density, let the almost complex structures `J z` be tamed
by `ω`, and let `|H_q| ≤ C_q`. Then

`-(C₀ + C₁ + C_∞) ≤ A_{H₀}(γ₀, κ₀) + A_{H₁}(γ₁, κ₁) - A_{H_∞}(γ, κ) + a((κ₀ ⊔_u κ₁) -ᵥ κ)`,

uniformly in `c ∈ [0, 1]`. This is the lower bound on the area of the classes of the Floer solutions
of the family between given capped nondegenerate orbits behind the support of the coefficients of
the commutativity homotopy. -/
theorem
neg_sum_le_action_add_action_sub_action_of_isComplexLinearMap_exchangePerturbation_of_cylindrical
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q))) (hc₀ : 0 ≤ c)
    (hc₁ : c ≤ 1)
    {Bq : Puncture → ℝ} (hBq : ∀ q t x, |H q t x| ≤ Bq q)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u thricePuncturedSphereReal)
    (hfloer : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv
          (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
          u z).toLinearMap)
    (hJ : ∀ z ∈ thricePuncturedSphereReal, (hω.symplecticFormAt (u z)).Tames (J z))
    (hA : IntegrableOn (fun z ↦ ω.val (u z)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)])
      thricePuncturedSphereReal)
    {s₀ : ℝ} {B : Puncture → Set M} (hB : ∀ q, IsCompact (B q))
    (huB : ∀ q ≠ .inf, ∀ ζ : ℝ × ℝ, s₀ < ζ.1 → u (positiveEndChart q ζ) ∈ B q)
    (huBinf : ∀ ζ : ℝ × ℝ, s₀ < ζ.1 → u (positiveEndChart .inf ζ + (c, 0)) ∈ B .inf)
    {Jq : Puncture → ℝ → (y : M) → AlmostComplexStructure (TangentSpace I y)}
    (hJq : ∀ q ≠ .inf, ∀ s t, s₀ < s → J (endChart q (s, t)) = Jq q t (u (endChart q (s, t))))
    (hJqinf : ∀ s t, s₀ < s →
      J (endChart .inf (-s, t) + (c, 0)) = Jq .inf t (u (endChart .inf (-s, t) + (c, 0))))
    (hJt : ∀ q t, ∀ y ∈ B q, (hω.symplecticFormAt y).Tames (Jq q t y))
    (φ : Puncture → PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞)) (hBφ : ∀ q, B q ⊆ (φ q).source)
    (hφ : ∀ q, ∀ y ∈ B q, ∀ v w : TangentSpace I y,
      ω.eval₂ y v w = ω₀ (mvfderiv I (φ q) y v) (mvfderiv I (φ q) y w))
    (hHH' : ∀ q t, ∀ y ∈ B q, H q t =ᶠ[𝓝 y] H' q t ∘ φ q)
    (hH' : ∀ q, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry (H' q)))
    (hH'per : ∀ q, Periodic (H' q) 1) {J' : Puncture → ℝ → V → AlmostComplexStructure V}
    (hJJ' : ∀ q t, ∀ y ∈ B q,
      IsComplexLinearMap (Jq q t y) (J' q t (φ q y)) (mvfderiv I (φ q) y).toLinearMap)
    {W : Puncture → Set (ℝ × V)} (hW : ∀ q, IsOpen (W q))
    (hJ' : ∀ q, ContDiffOn ℝ 2
      (fun p : ℝ × V ↦ (J' q p.1 p.2).toLinearMap.toContinuousLinearMap) (W q))
    (hJ'per : ∀ q, Periodic (J' q) 1) (hBW : ∀ q, univ ×ˢ (φ q '' B q) ⊆ W q)
    {L : Puncture → ℝ≥0}
    (hL : ∀ q, LipschitzWith (L q) (ω₀.timeDependentHamiltonianSuspension (H' q)))
    (hnd : ∀ q (x : ℝ → V), Periodic x 1 →
      (∀ t, HasDerivAt x (ω₀.hamiltonianVectorField (H' q t) (x t)) t) →
      (∀ t, x t ∈ φ q '' B q) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω₀.timeDependentHamiltonianFlow (H' q) (hL q) 0 1) (x 0))
    {y₀ y₁ y : M} {γ₀ : Path y₀ y₀} {γ₁ : Path y₁ y₁} {γ : Path y y}
    (hγ₀ : ∀ t : unitInterval, Tendsto (u ∘ endChart .zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
    (hγ₁ : ∀ t : unitInterval, Tendsto (u ∘ endChart .one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ : ∀ t : unitInterval, Tendsto (fun z ↦ u (endChart .inf z + (c, 0)))
      (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (ha₀ : ∀ b, a (hurewiczIntHom M y₀ 1 b) = sphereIntegralHom y₀ hσ hdσ b)
    (ha₁ : ∀ b, a (hurewiczIntHom M y₁ 1 b) = sphereIntegralHom y₁ hσ hdσ b)
    (ha : ∀ b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ hdσ b)
    (hc₀' : ∃ v, IsSmoothBasedCap I γ₀ v) (hc₁' : ∃ v, IsSmoothBasedCap I γ₁ v)
    (h₀₁ : ∃ v, IsSmoothBasedCap I ((pairOfPantsInputLoop
      (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
      (q := .zero) (by decide)).collaredTrans (pairOfPantsInputLoop
      (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
      (q := .one) (by decide))) v)
    (h₀ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop
      (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
      (q := .zero) (by decide)) v)
    (h₁ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop
      (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
      (q := .one) (by decide)) v)
    (hc' : ∃ v, IsSmoothBasedCap I γ v) (κ₀ : SphericalCapClass a ch γ₀)
    (κ₁ : SphericalCapClass a ch γ₁) (κ : SphericalCapClass a ch γ) :
    -∑ q, Bq q ≤
      SphericalCapClass.action hσ hdσ ha₀ (H .zero) hc₀' κ₀ +
        SphericalCapClass.action hσ hdσ ha₁ (H .one) hc₁' κ₁ -
        SphericalCapClass.action hσ hdσ ha (H .inf) hc' κ +
        PeriodGroup.area _ _
          (SphericalCapClass.pantsGlue (pairOfPantsHom
            (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
            (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (hγ₀ t))
            (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (hγ₁ t))
            (fun t ↦ tendsto_comp_exchangeMap_comp_endChart_inf (hγ t)))
          (SphericalCapClass.transport (pairOfPantsSeam
            (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
            (by decide) (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (hγ₀ t))
            (fun t ↦ tendsto_comp_exchangeMap_comp_endChart_inf (hγ t))) κ₀)
          (SphericalCapClass.transport (pairOfPantsSeam
            (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
            (by decide) (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (hγ₁ t))
            (fun t ↦ tendsto_comp_exchangeMap_comp_endChart_inf (hγ t))) κ₁)
          -ᵥ κ) := by
  have hE := integrableOn_floerEnergyDensity_exchangePerturbation_of_tendsto hω hH hHs hc₀ hc₁
    (hu.of_le (by simp)) hA hγ₀ hγ₁ hγ hJ hfloer
  obtain ⟨ξ, ⟨hξ₀, hp₀, ht₀, hsrc₀, hconv₀⟩, ⟨hξ₁, hp₁, ht₁, hsrc₁, hconv₁⟩, hξ, hp, ht, hsrc,
      hconv⟩ :=
    exists_endHypotheses_exchangePerturbation hω hH hHs hc₀ hc₁ (hu.of_le (by simp)) hfloer
      hE.lintegral_lt_top.ne hB huB huBinf hJq hJqinf hJt φ hBφ hφ hHH' hH' hH'per hJJ' hW hJ'
      hJ'per hBW hL hnd
  exact hω.neg_sum_le_action_add_action_sub_action_of_isComplexLinearMap_exchangePerturbation hH
    hHs hc₀ hc₁ hBq hu hA hγ₀ hγ₁ hγ hξ₀ hp₀ ht₀ hsrc₀ hconv₀ hξ₁ hp₁ ht₁ hsrc₁ hconv₁
    hξ hp ht hsrc hconv ha₀ ha₁ ha hc₀' hc₁' h₀₁ h₀ h₁ hc' κ₀ κ₁ κ hJ hfloer

/-- **The energy cutoff along the input-exchange family with nondegenerate ends at cap classes.**
Under the hypotheses of
`neg_sum_le_action_add_action_sub_action_of_isComplexLinearMap_exchangePerturbation_of_cylindrical`,
the energy of the Floer solution `u` is at most

`A_{H₀}(γ₀, κ₀) + A_{H₁}(γ₁, κ₁) - A_{H_∞}(γ, κ) + a((κ₀ ⊔_u κ₁) -ᵥ κ) + C₀ + C₁ + C_∞`,

uniformly in `c ∈ [0, 1]`: bounding the actions and the area of the class of `u` bounds its
energy. -/
theorem
integral_floerEnergyDensity_exchangePerturbation_le_action_add_action_sub_action_add_of_cylindrical
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q))) (hc₀ : 0 ≤ c)
    (hc₁ : c ≤ 1)
    {Bq : Puncture → ℝ} (hBq : ∀ q t x, |H q t x| ≤ Bq q)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u thricePuncturedSphereReal)
    (hfloer : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv
          (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
          u z).toLinearMap)
    (hJ : ∀ z ∈ thricePuncturedSphereReal, (hω.symplecticFormAt (u z)).Tames (J z))
    (hA : IntegrableOn (fun z ↦ ω.val (u z)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)])
      thricePuncturedSphereReal)
    {s₀ : ℝ} {B : Puncture → Set M} (hB : ∀ q, IsCompact (B q))
    (huB : ∀ q ≠ .inf, ∀ ζ : ℝ × ℝ, s₀ < ζ.1 → u (positiveEndChart q ζ) ∈ B q)
    (huBinf : ∀ ζ : ℝ × ℝ, s₀ < ζ.1 → u (positiveEndChart .inf ζ + (c, 0)) ∈ B .inf)
    {Jq : Puncture → ℝ → (y : M) → AlmostComplexStructure (TangentSpace I y)}
    (hJq : ∀ q ≠ .inf, ∀ s t, s₀ < s → J (endChart q (s, t)) = Jq q t (u (endChart q (s, t))))
    (hJqinf : ∀ s t, s₀ < s →
      J (endChart .inf (-s, t) + (c, 0)) = Jq .inf t (u (endChart .inf (-s, t) + (c, 0))))
    (hJt : ∀ q t, ∀ y ∈ B q, (hω.symplecticFormAt y).Tames (Jq q t y))
    (φ : Puncture → PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞)) (hBφ : ∀ q, B q ⊆ (φ q).source)
    (hφ : ∀ q, ∀ y ∈ B q, ∀ v w : TangentSpace I y,
      ω.eval₂ y v w = ω₀ (mvfderiv I (φ q) y v) (mvfderiv I (φ q) y w))
    (hHH' : ∀ q t, ∀ y ∈ B q, H q t =ᶠ[𝓝 y] H' q t ∘ φ q)
    (hH' : ∀ q, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry (H' q)))
    (hH'per : ∀ q, Periodic (H' q) 1) {J' : Puncture → ℝ → V → AlmostComplexStructure V}
    (hJJ' : ∀ q t, ∀ y ∈ B q,
      IsComplexLinearMap (Jq q t y) (J' q t (φ q y)) (mvfderiv I (φ q) y).toLinearMap)
    {W : Puncture → Set (ℝ × V)} (hW : ∀ q, IsOpen (W q))
    (hJ' : ∀ q, ContDiffOn ℝ 2
      (fun p : ℝ × V ↦ (J' q p.1 p.2).toLinearMap.toContinuousLinearMap) (W q))
    (hJ'per : ∀ q, Periodic (J' q) 1) (hBW : ∀ q, univ ×ˢ (φ q '' B q) ⊆ W q)
    {L : Puncture → ℝ≥0}
    (hL : ∀ q, LipschitzWith (L q) (ω₀.timeDependentHamiltonianSuspension (H' q)))
    (hnd : ∀ q (x : ℝ → V), Periodic x 1 →
      (∀ t, HasDerivAt x (ω₀.hamiltonianVectorField (H' q t) (x t)) t) →
      (∀ t, x t ∈ φ q '' B q) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω₀.timeDependentHamiltonianFlow (H' q) (hL q) 0 1) (x 0))
    {y₀ y₁ y : M} {γ₀ : Path y₀ y₀} {γ₁ : Path y₁ y₁} {γ : Path y y}
    (hγ₀ : ∀ t : unitInterval, Tendsto (u ∘ endChart .zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
    (hγ₁ : ∀ t : unitInterval, Tendsto (u ∘ endChart .one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ : ∀ t : unitInterval, Tendsto (fun z ↦ u (endChart .inf z + (c, 0)))
      (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (ha₀ : ∀ b, a (hurewiczIntHom M y₀ 1 b) = sphereIntegralHom y₀ hσ hdσ b)
    (ha₁ : ∀ b, a (hurewiczIntHom M y₁ 1 b) = sphereIntegralHom y₁ hσ hdσ b)
    (ha : ∀ b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ hdσ b)
    (hc₀' : ∃ v, IsSmoothBasedCap I γ₀ v) (hc₁' : ∃ v, IsSmoothBasedCap I γ₁ v)
    (h₀₁ : ∃ v, IsSmoothBasedCap I ((pairOfPantsInputLoop
      (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
      (q := .zero) (by decide)).collaredTrans (pairOfPantsInputLoop
      (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
      (q := .one) (by decide))) v)
    (h₀ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop
      (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
      (q := .zero) (by decide)) v)
    (h₁ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop
      (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
      (q := .one) (by decide)) v)
    (hc' : ∃ v, IsSmoothBasedCap I γ v) (κ₀ : SphericalCapClass a ch γ₀)
    (κ₁ : SphericalCapClass a ch γ₁) (κ : SphericalCapClass a ch γ) :
    ∫ z in thricePuncturedSphereReal, ω.floerEnergyDensity
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I) u z ≤
      SphericalCapClass.action hσ hdσ ha₀ (H .zero) hc₀' κ₀ +
        SphericalCapClass.action hσ hdσ ha₁ (H .one) hc₁' κ₁ -
        SphericalCapClass.action hσ hdσ ha (H .inf) hc' κ +
        PeriodGroup.area _ _
          (SphericalCapClass.pantsGlue (pairOfPantsHom
            (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
            (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (hγ₀ t))
            (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (hγ₁ t))
            (fun t ↦ tendsto_comp_exchangeMap_comp_endChart_inf (hγ t)))
          (SphericalCapClass.transport (pairOfPantsSeam
            (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
            (by decide) (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (hγ₀ t))
            (fun t ↦ tendsto_comp_exchangeMap_comp_endChart_inf (hγ t))) κ₀)
          (SphericalCapClass.transport (pairOfPantsSeam
            (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
            (by decide) (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (hγ₁ t))
            (fun t ↦ tendsto_comp_exchangeMap_comp_endChart_inf (hγ t))) κ₁)
          -ᵥ κ) + ∑ q, Bq q := by
  have hE := integrableOn_floerEnergyDensity_exchangePerturbation_of_tendsto hω hH hHs hc₀ hc₁
    (hu.of_le (by simp)) hA hγ₀ hγ₁ hγ hJ hfloer
  obtain ⟨ξ, ⟨hξ₀, hp₀, ht₀, hsrc₀, hconv₀⟩, ⟨hξ₁, hp₁, ht₁, hsrc₁, hconv₁⟩, hξ, hp, ht, hsrc,
      hconv⟩ :=
    exists_endHypotheses_exchangePerturbation hω hH hHs hc₀ hc₁ (hu.of_le (by simp)) hfloer
      hE.lintegral_lt_top.ne hB huB huBinf hJq hJqinf hJt φ hBφ hφ hHH' hH' hH'per hJJ' hW hJ'
      hJ'per hBW hL hnd
  exact hω.integral_floerEnergyDensity_exchangePerturbation_le_action_add_action_sub_action_add hH
    hHs hc₀ hc₁ hBq hu hA hγ₀ hγ₁ hγ hξ₀ hp₀ ht₀ hsrc₀ hconv₀ hξ₁ hp₁ ht₁ hsrc₁ hconv₁
    hξ hp ht hsrc hconv ha₀ ha₁ ha hc₀' hc₁' h₀₁ h₀ h₁ hc' κ₀ κ₁ κ hJ hfloer

end CapClass

end TauCeti.SmoothTwoForm.IsNondegenerate

end
