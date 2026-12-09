/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Continuation.End
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Gluing
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.FloerOperator
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Restriction
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Regularity

/-!
# Gluing a continuation cylinder into an end of the pair of pants

Pair-of-pants products for two choices of end Hamiltonians are compared by gluing continuation
cylinders to the ends of the pair of pants `S = ℂ ∖ {0, 1}`, in the real coordinates `ℝ × ℝ ≃ ℂ`.
Let `K = pairOfPantsContinuationPerturbation G (update H q (G q)) L` be the pair-of-pants
perturbation with continuation necks with no continuation on the end `q`, whose inner and outer
Hamiltonian there is `G_q`, and let `u` solve its Floer equation on `S`, with its end `q`
converging in `C¹` at an exponential rate to an orbit `x` of the end Hamiltonian `G'_q`. Let `v` be
a continuation cylinder from `G'_q` to `H'_q`, a solution of the Floer equation of the datum
`C'_q(s, t) dt` of the continuation homotopy `C'_q` (`TauCeti.Floer.continuationHomotopy`),
converging to `x` at the same rate as `s → -∞`. For a gluing parameter `R`, the pre-glued pair of
pants `w_R = preglueEnd q x u v R` (`TauCeti.Floer.preglueEnd`) is `u` up to the height `R - 1` of
the end `q` and the translate `v(s - 2R, t)` beyond `R + 1`, and it is an approximate solution of
the datum `K_R = pairOfPantsContinuationPerturbation G H (update L q (2R))` with its neck on `q` at
`2R`, which is `K` below the height `2R` of `q` and the translated continuation datum
`C'_q(s - 2R, t) dt` beyond the collar. The linear part of correcting `w_R` to a solution, a
right inverse of the linearized operator along `w_R` on `W^{1,2}_0(S)` bounded uniformly in `R`, is
`TauCeti.SymplecticForm.exists_eventually_exists_rightInverse_continuationNecks_preglueEnd`. This
file proves the nonlinear part, given such right inverses on `W^{1,p}_0(S)` for some `p > 2`,
whose existence is not treated here.

* **The pre-gluing error is exponentially small.** For every exponent `p` and every large `R`,
  `ρ^(-1/2) F_{K_R}(w_R)` lies in `Lᵖ(S, ρ ds dt)` for the cylindrical weight
  `ρ = TauCeti.Floer.cylindricalWeight`, with norm at most `C' e^{-κ R}`
  (`exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_continuationNecks_preglueEnd_le`
  in the namespace `TauCeti.SymplecticForm`).
* **Gluing, given uniformly bounded right inverses.** If for every large `R` the linearized
  operator of `K_R` along `w_R` on `W^{1,p}_0(S)`, `2 < p < ∞`, has a right inverse of norm at most
  `C₁`, the Newton iteration corrects `w_R` by some `ξ` of norm `O(e^{-κ R})` to a solution of the
  Floer equation of `K_R` in jet form, almost everywhere on `S`
  (`exists_eventually_exists_norm_le_ae_floerConformal_continuationNecks_preglueEnd_add`, in the
  namespace `TauCeti.SymplecticForm`), and for `C^(ℓ+1)` Hamiltonians the glued map is a
  classical `C^ℓ` solution within `C' e^{-κ R}` of `w_R` at every point
  (`exists_eventually_exists_floerOperator_eq_zero_continuationNecks_preglueEnd`, in the namespace
  `TauCeti.SymplecticForm`).

These are the counterparts for the moving neck of the pair-of-pants theorems, in the namespace
`TauCeti.SymplecticForm`,
`exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueEnd_le`,
`exists_eventually_exists_norm_le_ae_floerConformal_preglueEnd_add` and
`exists_eventually_exists_floerOperator_eq_zero_preglueEnd`, whose end data
do not depend on `s`. Here the datum `K_R` itself depends on `R`, and the error is read off as
follows.

* **Below the neck** `w_R` agrees with `u` near the point, and there the datum with its neck at
  `2R` is `K` (`TauCeti.Floer.pairOfPantsContinuationPerturbation_update_of_le`), so
  `F_{K_R}(w_R) = F_K(u) = 0`.
* **On the end**, beyond the collar, the Floer operator of the translated continuation datum along
  `w_R ∘ φ'_q` is `a F - b J F` for `F = F_{K_R}(w_R)` and `(a, b) = dφ'_q (1, 0)`
  (`floerOperator_pairOfPantsContinuationPerturbation_comp_positiveEndChart`, in the namespace
  `TauCeti.SymplecticForm`).
  At a point `(s, t)`, the Floer operator only sees the datum at that point, which is the
  `s`-independent datum `C'_q(s - 2R, ·) dt`, so `λ F` is the scaled end error of that datum
  (`TauCeti.SymplecticForm.positiveEndChartScale_smul_eq_scaledEndError`), for the conformal scale
  `λ` of `φ'_q`.
* **On the neck** `[R - 1, R + 1] × [0, 1]`, `s - 2R ≤ 0`, so this datum is `G'_q(t) dt`, and the
  scaled end error is at most a constant times `e^{-κ R}`: there `w_R ∘ φ'_q` is pre-glued from the
  end of `u` and from `v` on the part `s ≤ 0`, where `v` solves the Floer equation of `G'_q`
  (`TauCeti.SymplecticForm.exists_eventually_norm_floerOperator_preglueEnd_comp_le_of_eqOn`).
* **Beyond the neck** `w_R ∘ φ'_q` is the translate of `v`, which solves the Floer equation of the
  translated continuation datum, so `F_{K_R}(w_R) = 0`.

So `F_{K_R}(w_R)` is `λ⁻¹ 1_N Φ_R` read in the band coordinates of the end `q`, for the neck `N`
and the scaled end error `Φ_R` of `G'_q`, exactly as for the pair of pants, and the change of
variables of the pair of pants bounds its norm.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on gluing continuation cylinders to the ends of the pair of pants and the
  compatibility of the pair-of-pants product with continuation maps.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on the pre-gluing construction and gluing by the Newton iteration.
-/

public section

open Filter Set Topology Function MeasureTheory ContinuousLinearMap TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture TauCeti.ConformalSobolev
open scoped ENNReal NNReal

namespace TauCeti.SymplecticForm

open Floer Real

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {G H : Puncture → ℝ → V → ℝ} {q : Puncture} {L : Puncture → ℝ}
  {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V} {R₁ : ℝ}

/-! ### The pre-gluing error -/

omit [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
/-- Beyond the collar of the end `q`, the datum with no continuation on `q` is the pair-of-pants
perturbation of the inner Hamiltonians. -/
private theorem pairOfPantsContinuationPerturbation_update_self_of_two_le (L : Puncture → ℝ)
    {z : ℝ × ℝ} (hz : 2 ≤ (positiveEndCoord q z).1) (y : V) :
    pairOfPantsContinuationPerturbation G (update H q (G q)) L (Complex.equivRealProdCLM.symm z)
        y =
      pairOfPantsPerturbation G (Complex.equivRealProdCLM.symm z) y := by
  rw [fst_positiveEndCoord] at hz
  rw [pairOfPantsContinuationPerturbation_eq_smul_endAngularForm_of_two_le hz,
    pairOfPantsPerturbation_eq_smul_endAngularForm hz, update_self, continuationHomotopy_self]

/-- **The datum with a continuation neck, read in the end chart.** Beyond the height `max R₁ 2`
of the end `q`, where the structures are `J_e(t)`, let `w` be differentiable at `φ'_q(ζ)`. Then the
conformal scale `λ` of `φ'_q` times the Floer operator of the datum with its neck on `q` at `2R`
along `w` at `φ'_q(ζ)` is the scaled end error along `w ∘ φ'_q` of the `s`-independent datum
`C'_q(ζ.1 - 2R, t) dt`, the translated continuation datum frozen at the height of `ζ`. -/
private theorem positiveEndChartScale_smul_floerOperator_continuationNecks_eq_scaledEndError
    (ω : SymplecticForm V) (hG : Periodic (G q) 1) (hH : Periodic (H q) 1)
    (hGs : ContDiff ℝ 2 (uncurry (G q))) (hHs : ContDiff ℝ 2 (uncurry (H q)))
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart q ζ) = Je ζ.2) (L : Puncture → ℝ)
    (R : ℝ) {w : ℝ × ℝ → V} {ζ : ℝ × ℝ} (hζ : max R₁ 2 ≤ ζ.1)
    (hw : DifferentiableAt ℝ w (positiveEndChart q ζ)) :
    positiveEndChartScale q ζ • ω.floerOperator
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
          (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
          (Complex.equivRealProdCLM.symm z) y Complex.I) w (positiveEndChart q ζ) =
      scaledEndError ω q (fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap)
        (fun t ↦ continuationHomotopy (positiveEndHamiltonian G q) (positiveEndHamiltonian H q)
          (ζ.1 - 2 * R, t)) (w ∘ positiveEndChart q) ζ := by
  have hR₁ : R₁ ≤ ζ.1 := (le_max_left R₁ 2).trans hζ
  have hchart := ω.floerOperator_pairOfPantsContinuationPerturbation_comp_positiveEndChart
    (L := update L q (2 * R)) (J := J) hG hH
    (fun t ↦ hGs.comp (contDiff_const.prodMk contDiff_id))
    (fun t ↦ hHs.comp (contDiff_const.prodMk contDiff_id)) ((le_max_right R₁ 2).trans hζ) hw
  rw [update_self, stdComplexLineReal_eq, hJeq ζ hR₁] at hchart
  -- At `ζ` the end operator sees the structures `J_e(t)` and the datum frozen at `ζ.1`.
  refine positiveEndChartScale_smul_eq_scaledEndError ω q (Eq.trans ?_ hchart)
  exact ω.floerOperator_congr_data _ (by simp only [hJeq ζ hR₁]) rfl rfl

/-- **Below the neck the pre-glued pair of pants solves the Floer equation.** At a point `z` of `S`
below the height `R - 1` of the end `q`, with `R ≥ 1`, the pre-glued pair of pants agrees with the
solution `u` near `z`, and there the datum with its neck on `q` at `2R` is the datum of `u`. -/
private theorem floerOperator_continuationNecks_preglueEnd_eq_zero_of_lt (ω : SymplecticForm V)
    {x : ℝ → V} {u v : ℝ × ℝ → V}
    (huF : ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ pairOfPantsContinuationPerturbation G (update H q (G q)) L
          (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ pairOfPantsContinuationPerturbation G (update H q (G q)) L
          (Complex.equivRealProdCLM.symm z) y Complex.I) u z = 0)
    {R : ℝ} (hR : 1 ≤ R) {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal)
    (hlt : (positiveEndCoord q z).1 < R - 1) :
    ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
          (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
          (Complex.equivRealProdCLM.symm z) y Complex.I) (preglueEnd q x u v R) z = 0 := by
  rw [ω.floerOperator_congr_of_eventuallyEq _ _ _ (preglueEnd_eventuallyEq_of_lt
    (Puncture.ne_endCenter (mem_thricePuncturedSphereReal_iff.1 hz) q) hlt)]
  have hle : q.endSign * (q.endCoord (Complex.equivRealProdCLM.symm z)).re ≤ 2 * R := by
    rw [← fst_positiveEndCoord]
    linarith
  rw [ω.floerOperator_congr_data u rfl
    (funext fun y ↦ by rw [pairOfPantsContinuationPerturbation_update_of_le hle L y])
    (funext fun y ↦ by rw [pairOfPantsContinuationPerturbation_update_of_le hle L y])]
  exact huF z hz

/-- **Beyond the neck the pre-glued pair of pants solves the continuation equation.** At a point
`ζ` of the end chart beyond the height `R + 1`, with `R ≥ 0`, the pre-glued pair of pants read in
the end chart is the continuation cylinder translated by `2R`, so its Floer operator for the
translated continuation datum, frozen at the height of `ζ`, vanishes. -/
private theorem floerOperator_continuationEnd_preglueEnd_comp_eq_zero (ω : SymplecticForm V)
    {x : ℝ → V} (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0)
      (continuationHomotopy (positiveEndHamiltonian G q) (positiveEndHamiltonian H q)) v z = 0)
    {R : ℝ} (hR : 0 ≤ R) {ζ : ℝ × ℝ} (hζ : R + 1 < ζ.1) :
    ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
      (fun p ↦ continuationHomotopy (positiveEndHamiltonian G q) (positiveEndHamiltonian H q)
        (ζ.1 - 2 * R, p.2)) (preglueEnd q x u v R ∘ positiveEndChart q) ζ = 0 := by
  rw [ω.floerOperator_congr_of_eventuallyEq _ _ _
    (preglueEnd_comp_positiveEndChart_eventuallyEq hxp hvp hR hζ)]
  have he : ζ - (2 * R, 0) = (ζ.1 - 2 * R, ζ.2) := by ext <;> simp
  have h0 := hvF (ζ.1 - 2 * R, ζ.2)
  simp only [floerOperator_def, fderiv_comp_sub, he] at h0 ⊢
  exact h0

/-- **The pre-gluing error with a continuation neck, read in the end chart.** For
`R ≥ max R₁ 2 + 2`, at every point `z` of `S` the Floer operator of the datum with its neck on `q`
at `2R` along the pre-glued pair of pants `w_R` is `λ⁻¹ 1_N Φ` read in the band coordinates of the
end `q`, where `N = [R - 1, R + 1] × [0, 1]` is the neck and `Φ` is the scaled end error of the
end datum `G'_q(t) dt` along `w_R ∘ φ'_q`: below the neck `w_R` agrees with the solution `u` and
the datum is that of `u`, and beyond it `w_R ∘ φ'_q` is the translated continuation cylinder. -/
private theorem floerOperator_continuationNecks_preglueEnd_eq_inv_smul_indicator
    (ω : SymplecticForm V) (hG : Periodic (G q) 1) (hH : Periodic (H q) 1)
    (hGs : ContDiff ℝ 2 (uncurry (G q))) (hHs : ContDiff ℝ 2 (uncurry (H q)))
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart q ζ) = Je ζ.2)
    {x : ℝ → V} (hx : ContDiff ℝ 1 x) (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (huF : ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ pairOfPantsContinuationPerturbation G (update H q (G q)) L
          (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ pairOfPantsContinuationPerturbation G (update H q (G q)) L
          (Complex.equivRealProdCLM.symm z) y Complex.I) u z = 0)
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0)
      (continuationHomotopy (positiveEndHamiltonian G q) (positiveEndHamiltonian H q)) v z = 0)
    {R : ℝ} (hR : max R₁ 2 + 2 ≤ R) {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal) :
    ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
          (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
          (Complex.equivRealProdCLM.symm z) y Complex.I) (preglueEnd q x u v R) z =
      (positiveEndChartScale q (endBandCoord q z))⁻¹ •
        (Icc (R - 1) (R + 1) ×ˢ Icc (0 : ℝ) 1).indicator
          (scaledEndError ω q (fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap)
            (positiveEndHamiltonian G q) (preglueEnd q x u v R ∘ positiveEndChart q))
          (endBandCoord q z) := by
  have hR1 : 1 ≤ R := by linarith [le_max_right R₁ 2]
  set Je' : ℝ → V → V →L[ℝ] V := fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap
  set w := preglueEnd q x u v R
  set ζ := endBandCoord q z
  have hzc : Complex.equivRealProdCLM.symm z ≠ q.endCenter :=
    Puncture.ne_endCenter (mem_thricePuncturedSphereReal_iff.1 hz) q
  have hφ : positiveEndChart q ζ = z := positiveEndChart_endBandCoord q hzc
  have hζ1 : ζ.1 = (positiveEndCoord q z).1 := by
    simp only [ζ, endBandCoord_apply]
  have hζ2 : ζ.2 ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self (endBandCoord_mem q z).2
  have hsc := positiveEndChartScale_pos q ζ
  rcases lt_or_ge ζ.1 (R - 1) with h | h
  · -- Below the neck `w_R` agrees with `u` near `z`, where the datum is that of `u`.
    have hζN : ζ ∉ Icc (R - 1) (R + 1) ×ˢ Icc (0 : ℝ) 1 := fun hN ↦ by linarith [hN.1.1]
    rw [indicator_of_notMem hζN, smul_zero]
    exact floerOperator_continuationNecks_preglueEnd_eq_zero_of_lt ω huF hR1 hz (hζ1 ▸ h)
  -- Beyond the height `R - 1` the operator is read in the end chart, where the datum at `ζ` is
  -- the `s`-independent datum `C'_q(ζ.1 - 2R, ·) dt`.
  have hwd : DifferentiableAt ℝ w (positiveEndChart q ζ) := by
    rw [hφ]
    exact ((contDiffOn_preglueEnd hx hxp hu hv hvp hR1).contDiffAt
      (isOpen_thricePuncturedSphereReal.mem_nhds hz)).differentiableAt one_ne_zero
  have hΦ := positiveEndChartScale_smul_floerOperator_continuationNecks_eq_scaledEndError ω hG hH
    hGs hHs hJeq L R (by linarith : max R₁ 2 ≤ ζ.1) hwd
  rw [hφ] at hΦ
  set He : ℝ → V → ℝ := fun t ↦ continuationHomotopy (positiveEndHamiltonian G q)
    (positiveEndHamiltonian H q) (ζ.1 - 2 * R, t)
  by_cases hζN : ζ ∈ Icc (R - 1) (R + 1) ×ˢ Icc (0 : ℝ) 1
  · -- On the neck `ζ.1 - 2R ≤ 0`, where the continuation datum is `G'_q(t) dt`.
    have hHG : He = positiveEndHamiltonian G q := by
      funext t y
      exact continuationHomotopy_of_nonpos (z := (ζ.1 - 2 * R, t))
        (by dsimp only; linarith [hζN.1.2]) y
    rw [hHG] at hΦ
    rw [indicator_of_mem hζN, ← hΦ, smul_smul, inv_mul_cancel₀ hsc.ne', one_smul]
  -- Beyond the neck the end operator vanishes along the translated continuation cylinder.
  have h' : R + 1 < ζ.1 := lt_of_not_ge fun h' ↦ hζN ⟨⟨h, h'⟩, hζ2⟩
  rw [indicator_of_notMem hζN, smul_zero]
  have hF0 : ω.floerOperator (fun p ↦ Je' p.2) (fun _ _ ↦ 0) (fun p ↦ He p.2)
      (w ∘ positiveEndChart q) ζ = 0 :=
    floerOperator_continuationEnd_preglueEnd_comp_eq_zero ω hxp hvp hvF (by linarith) h'
  have h0 : positiveEndChartScale q ζ • ω.floerOperator
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
        (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
        (Complex.equivRealProdCLM.symm z) y Complex.I) w z = 0 := by
    rw [hΦ, scaledEndError_def, hF0, map_zero, smul_zero, smul_zero, add_zero, smul_zero]
  exact (smul_eq_zero.1 h0).resolve_left hsc.ne'

/-- **The pre-gluing error on the neck.** Under the hypotheses of
`exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_continuationNecks_preglueEnd_le`,
there is a constant `c` such that for every large `R` the scaled end error of the end datum
`G'_q(t) dt` along `w_R ∘ φ'_q` is at most `c e^{-κ R}` on the neck `[R - 1, R + 1] × [0, 1]`:
there `s - 2R ≤ 0`, where the continuation cylinder solves the Floer equation of `G'_q(t) dt`. -/
private theorem exists_eventually_norm_scaledEndError_continuationNecks_preglueEnd_le
    (ω : SymplecticForm V) (hG : Periodic (G q) 1) (hGs : ContDiff ℝ 2 (uncurry (G q)))
    (hJe : Continuous (uncurry fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap))
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart q ζ) = Je ζ.2)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian G q t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (huF : ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ pairOfPantsContinuationPerturbation G (update H q (G q)) L
          (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ pairOfPantsContinuationPerturbation G (update H q (G q)) L
          (Complex.equivRealProdCLM.symm z) y Complex.I) u z = 0)
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0)
      (continuationHomotopy (positiveEndHamiltonian G q) (positiveEndHamiltonian H q)) v z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart q) (s, t) - x t‖ ≤ C * exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian G q t) (x t))‖ ≤ C * exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian G q t) (x t))‖ ≤ C * exp (κ * s)) :
    ∃ c, ∀ᶠ R in atTop, (∀ ζ ∈ Icc (R - 1) (R + 1) ×ˢ Icc (0 : ℝ) 1,
      ‖scaledEndError ω q (fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap)
        (positiveEndHamiltonian G q) (preglueEnd q x u v R ∘ positiveEndChart q) ζ‖ ≤
          c * exp (-(κ * R))) := by
  set Je' : ℝ → V → V →L[ℝ] V := fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap
  set T := max R₁ 2
  have hG' := contDiff_uncurry_positiveEndHamiltonian hGs
  have hx₁ : ContDiff ℝ 1 x :=
    ω.contDiff_one_of_hasDerivAt_hamiltonianVectorField (hG'.of_le (by norm_num)) hx
  -- Beyond the height `T` the end of `u` solves the Floer equation of the end datum `G'_q(t) dt`.
  have hUF : ∀ ζ ∈ Ioi T ×ˢ Icc (0 : ℝ) 1, ω.floerOperator (fun p ↦ Je' p.2)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian G q p.2) (u ∘ positiveEndChart q) ζ = 0 :=
    fun _ hζ ↦ floerOperator_comp_positiveEndChart_eq_zero_of_le ω hG hGs (R₁ := T)
      (fun ζ hζ ↦ hJeq ζ ((le_max_left _ _).trans hζ))
      (fun z _ hz ↦ ⟨funext fun y ↦ by
          rw [pairOfPantsContinuationPerturbation_update_self_of_two_le L
            ((le_max_right _ _).trans hz)],
        funext fun y ↦ by
          rw [pairOfPantsContinuationPerturbation_update_self_of_two_le L
            ((le_max_right _ _).trans hz)]⟩)
      hu huF ((max_le le_rfl (le_max_right R₁ 2)).trans hζ.1.out.le)
  -- For `s ≤ 0` the continuation cylinder solves the Floer equation of `G'_q(t) dt`.
  have hvF' : EqOn (ω.floerOperator (fun p ↦ Je' p.2) (fun _ _ ↦ 0)
      (fun p ↦ positiveEndHamiltonian G q p.2) v) 0 (Iic 0 ×ˢ Icc (0 : ℝ) 1) := fun ζ hζ ↦ by
    rw [Pi.zero_apply, ← hvF ζ]
    exact ω.floerOperator_congr_data v rfl rfl
      (funext fun y ↦ (continuationHomotopy_of_nonpos hζ.1 y).symm)
  obtain ⟨C', hC'⟩ := ω.exists_eventually_norm_floerOperator_preglueEnd_comp_le_of_eqOn q
    (J := Je') (T := T) hG' hJe hx hxp hκ
    ((eventually_gt_atTop 0).mono fun s hs t _ ↦
      ((contDiffAt_positiveEndChart_of_contDiffOn hu hs).comp (s, t)
        (contDiff_positiveEndChart q 1).contDiffAt).differentiableAt one_ne_zero)
    hux hdux hUF (.of_forall fun s t _ ↦ hv.differentiable one_ne_zero (s, t)) hvx hdvx hvp hvF'
  obtain ⟨M, hM⟩ := exists_eventually_norm_le_preglueEnd_comp hJe hx₁.continuous hxp hvp hκ hux hvx
  refine ⟨(1 + max M 0) * C', ?_⟩
  filter_upwards [hC', hM, eventually_ge_atTop (T + 2)] with R hR hMR hRT ζ hζ
  refine (norm_scaledEndError_le ω q Je' _ _ ((hMR ζ hζ).trans (le_max_left M 0))).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hR ζ ⟨by simp only [mem_Ioi]; linarith [hζ.1.1], hζ.2⟩
    (by simp only [mem_Iic]; linarith [hζ.1.2, le_max_right R₁ 2])) (by positivity)

/-- **The pre-gluing error with a continuation neck, read back from the neck.** Under the
hypotheses of
`exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_continuationNecks_preglueEnd_le`,
there is a constant `c` such that for every large `R` the scaled end error `Φ_R` of the end datum
`G'_q(t) dt` along `w_R ∘ φ'_q` is continuous on the neck `N = [R - 1, R + 1] × [0, 1]` and bounded
there by `c e^{-κ R}`, and the Floer operator of the datum with its neck on `q` at `2R` along `w_R`
is almost everywhere `λ⁻¹ 1_N Φ_R` read in the band coordinates of the end `q`. -/
private theorem exists_eventually_floerOperator_continuationNecks_preglueEnd_ae_eq
    (ω : SymplecticForm V) (hG : Periodic (G q) 1) (hH : Periodic (H q) 1)
    (hGs : ContDiff ℝ 2 (uncurry (G q))) (hHs : ContDiff ℝ 2 (uncurry (H q)))
    (hJe : Continuous (uncurry fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap))
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart q ζ) = Je ζ.2)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian G q t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (huF : ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ pairOfPantsContinuationPerturbation G (update H q (G q)) L
          (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ pairOfPantsContinuationPerturbation G (update H q (G q)) L
          (Complex.equivRealProdCLM.symm z) y Complex.I) u z = 0)
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0)
      (continuationHomotopy (positiveEndHamiltonian G q) (positiveEndHamiltonian H q)) v z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart q) (s, t) - x t‖ ≤ C * exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian G q t) (x t))‖ ≤ C * exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian G q t) (x t))‖ ≤ C * exp (κ * s)) :
    ∃ c, ∀ᶠ R in atTop,
      ContinuousOn (scaledEndError ω q (fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap)
          (positiveEndHamiltonian G q) (preglueEnd q x u v R ∘ positiveEndChart q))
          (Icc (R - 1) (R + 1) ×ˢ Icc (0 : ℝ) 1) ∧
        (∀ ζ ∈ Icc (R - 1) (R + 1) ×ˢ Icc (0 : ℝ) 1,
          ‖scaledEndError ω q (fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap)
            (positiveEndHamiltonian G q) (preglueEnd q x u v R ∘ positiveEndChart q) ζ‖ ≤
              c * exp (-(κ * R))) ∧
        ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
              (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
              (Complex.equivRealProdCLM.symm z) y Complex.I) (preglueEnd q x u v R)
          =ᵐ[volume.restrict thricePuncturedSphereReal] fun z ↦
          (positiveEndChartScale q (endBandCoord q z))⁻¹ •
            (Icc (R - 1) (R + 1) ×ˢ Icc (0 : ℝ) 1).indicator
              (scaledEndError ω q (fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap)
                (positiveEndHamiltonian G q) (preglueEnd q x u v R ∘ positiveEndChart q))
              (endBandCoord q z) := by
  have hG' := contDiff_uncurry_positiveEndHamiltonian hGs
  have hx₁ : ContDiff ℝ 1 x :=
    ω.contDiff_one_of_hasDerivAt_hamiltonianVectorField (hG'.of_le (by norm_num)) hx
  obtain ⟨c, hc⟩ := exists_eventually_norm_scaledEndError_continuationNecks_preglueEnd_le ω hG hGs
    hJe hJeq hx hxp hu huF hv hvp hvF hκ hux hdux hvx hdvx
  refine ⟨c, ?_⟩
  filter_upwards [hc, eventually_ge_atTop (max R₁ 2 + 2)] with R hbd hRT
  have hR1 : 1 ≤ R := by linarith [le_max_right R₁ 2]
  -- The pre-glued map read in the end chart is `C¹` on the half-plane `s > 0`.
  have hWC : ContDiffOn ℝ 1 (preglueEnd q x u v R ∘ positiveEndChart q) {ζ | 0 < ζ.1} :=
    fun ζ hζ ↦ by
    rw [preglueEnd_comp_positiveEndChart hxp hvp hR1]
    refine ((contDiffAt_preglue hx₁.contDiffAt ?_ hv.contDiffAt).comp ζ
      (contDiffAt_id.sub contDiffAt_const)).contDiffWithinAt
    rw [sub_add_cancel]
    exact (contDiffAt_positiveEndChart_of_contDiffOn hu hζ).comp ζ
      (contDiff_positiveEndChart q 1).contDiffAt
  refine ⟨(continuousOn_scaledEndError ω q hJe (hG'.of_le (by norm_num))
      (isOpen_lt continuous_const continuous_fst) hWC).mono fun ζ hζ ↦
        (by linarith [hζ.1.1, le_max_right R₁ 2] : (0 : ℝ) < ζ.1), hbd,
    ae_restrict_of_forall_mem isOpen_thricePuncturedSphereReal.measurableSet fun z hz ↦
      floerOperator_continuationNecks_preglueEnd_eq_inv_smul_indicator ω (L := L) hG hH hGs hHs
        hJeq hx₁ hxp hu huF hv hvp hvF hRT hz⟩

/-- **The pre-gluing error with a continuation neck in `Lᵖ` of the cylindrical metric.** Let
`G_q`, `H_q` be `C²` Hamiltonians of period one, `L` neck positions, and let the structures `J` on
`S = ℂ ∖ {0, 1}` be a continuous family `J_e(t)` beyond the height `R₁` of the end `q`, in its
positive end chart `φ'_q`. Let `u` be `C¹` on `S` and solve there the Floer equation of the
pair-of-pants perturbation with continuation necks with no continuation on `q`, with its end `q`
converging to a one-periodic orbit `x` of the end Hamiltonian `G'_q` in `C¹` at the exponential rate
`κ > 0`, and let `v` be a `C¹` continuation cylinder from `G'_q` to `H'_q` for the structures
`J_e(t)`, of period one in `t`, converging to `x` at the same rate as `s → -∞`. Then for every
exponent `p` and every large `R`, the Floer operator of the perturbation with its neck on `q` at
`2R` along the pre-glued pair of pants `w_R = preglueEnd q x u v R`, measured in the cylindrical
metric `ρ (ds² + dt²)` of `S`, is exponentially small: `ρ^(-1/2) F(w_R)` lies in
`Lᵖ(S, ρ ds dt)` with norm at most `C' e^{-κ R}`. -/
theorem
exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_continuationNecks_preglueEnd_le
    (ω : SymplecticForm V) (hG : Periodic (G q) 1) (hH : Periodic (H q) 1)
    (hGs : ContDiff ℝ 2 (uncurry (G q))) (hHs : ContDiff ℝ 2 (uncurry (H q)))
    (hJe : Continuous (uncurry fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap))
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart q ζ) = Je ζ.2)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian G q t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (huF : ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ pairOfPantsContinuationPerturbation G (update H q (G q)) L
          (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ pairOfPantsContinuationPerturbation G (update H q (G q)) L
          (Complex.equivRealProdCLM.symm z) y Complex.I) u z = 0)
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0)
      (continuationHomotopy (positiveEndHamiltonian G q) (positiveEndHamiltonian H q)) v z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart q) (s, t) - x t‖ ≤ C * exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian G q t) (x t))‖ ≤ C * exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian G q t) (x t))‖ ≤ C * exp (κ * s))
    (p : ℝ≥0∞) :
    ∃ C', ∀ᶠ R in atTop,
      MemLp (fun z ↦ (√(cylindricalWeight z))⁻¹ •
          ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
              (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
              (Complex.equivRealProdCLM.symm z) y Complex.I) (preglueEnd q x u v R) z) p
          (areaMeasure thricePuncturedSphereReal cylindricalWeight) ∧
        (eLpNorm (fun z ↦ (√(cylindricalWeight z))⁻¹ •
          ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
              (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
              (Complex.equivRealProdCLM.symm z) y Complex.I) (preglueEnd q x u v R) z) p
          (areaMeasure thricePuncturedSphereReal cylindricalWeight)).toReal ≤
          C' * exp (-(κ * R)) := by
  obtain ⟨c, hc⟩ :=
    exists_eventually_floerOperator_continuationNecks_preglueEnd_ae_eq ω hG hH
      hGs hHs hJe hJeq hx hxp hu huF hv hvp hvF hκ hux hdux hvx hdvx
  refine ⟨(40 * π ^ 2) ^ p.toReal⁻¹ * (c / (2 * π)), ?_⟩
  filter_upwards [hc, eventually_ge_atTop 1] with R ⟨hcont, hbd, hae⟩ hR
  set N := Icc (R - 1) (R + 1) ×ˢ Icc (0 : ℝ) 1
  have hN : MeasurableSet N := measurableSet_Icc.prod measurableSet_Icc
  have hN2 : StripSobolev.stripMeasure N = ENNReal.ofReal 2 := by
    rw [StripSobolev.stripMeasure_Icc_prod_Icc]
    ring_nf
  have hc0 : 0 ≤ c * exp (-(κ * R)) :=
    (norm_nonneg _).trans (hbd (R, 0) ⟨⟨by linarith, by linarith⟩, le_rfl, zero_le_one⟩)
  -- On the neck, `s ≥ 0`, where `2π ≤ λ √ρ` and `ρ λ² ≤ 20π²` for the cylindrical weight `ρ`.
  obtain ⟨h₁, h₂⟩ :=
    ConformalBandChart.memLp_and_eLpNorm_inv_sqrt_smul_le_of_ae_eq_inv_smul_indicator
    (positiveEndBandChart q) measurable_cylindricalWeight.aemeasurable hN
    (by rw [hN2]; exact ENNReal.ofReal_ne_top)
    (a := 2 * π) (b := 20 * π ^ 2) (by positivity)
    (fun ζ _ ↦ two_mul_pi_le_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight q ζ)
    (fun ζ hζ ↦ by
      simpa only [positiveEndBandChart_scale, positiveEndBandChart_chart] using
        cylindricalWeight_positiveEndChart_mul_sq_positiveEndChartScale_le q
          (by linarith [hζ.1.1] : (0 : ℝ) ≤ ζ.1))
    (hcont.aestronglyMeasurable hN) hbd
    (by simpa only [positiveEndBandChart_scale, positiveEndBandChart_bandCoord] using hae) p
  have he : (40 * π ^ 2) ^ p.toReal⁻¹ * (c / (2 * π)) * exp (-(κ * R)) =
      (40 * π ^ 2) ^ p.toReal⁻¹ * (c * exp (-(κ * R)) / (2 * π)) := by
    ring
  have hK : 0 ≤ (40 * π ^ 2) ^ p.toReal⁻¹ := by positivity
  refine ⟨h₁, ENNReal.toReal_le_of_le_ofReal
    (he ▸ mul_nonneg hK (div_nonneg hc0 (by positivity))) (h₂.trans_eq ?_)⟩
  rw [hN2, ← ENNReal.ofReal_mul (by positivity),
    show 20 * π ^ 2 * 2 = 40 * π ^ 2 by ring,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← ENNReal.ofReal_mul hK, he]

/-! ### Gluing -/

omit [FiniteDimensional ℝ V] in
/-- For `C^n` inner and outer Hamiltonians of period one, the components of the datum with
continuation necks are `C^n` on `S × V`, jointly in the domain point, in real coordinates, and the
target point. -/
private theorem contDiffOn_uncurry_pairOfPantsContinuationPerturbation {n : ℕ∞}
    (hG : ∀ r, Periodic (G r) 1) (hH : ∀ r, Periodic (H r) 1)
    (hGs : ∀ r, ContDiff ℝ n (uncurry (G r))) (hHs : ∀ r, ContDiff ℝ n (uncurry (H r)))
    (L : Puncture → ℝ) (c : ℂ) :
    ContDiffOn ℝ n (uncurry fun z y ↦
      pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) y c)
      (thricePuncturedSphereReal ×ˢ univ) := fun w hw ↦
  (contDiffAt_uncurry_pairOfPantsContinuationPerturbation hG hH hGs hHs L hw.1 w.2
    c).contDiffWithinAt

/-- **Gluing a continuation cylinder into an end of the pair of pants, given uniformly bounded right
inverses.** Under the hypotheses of
`exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_continuationNecks_preglueEnd_le`,
let the derivatives of `u` in the cylindrical metric `ρ (ds² + dt²)` and of `v` be bounded. Let
`2 < p < ∞`, and let the data satisfy the bounds of the Newton iteration
`TauCeti.SymplecticForm.exists_mem_range_norm_le_ae_floerConformal_add` uniformly in the position
of the neck: `J` is bounded, and the derivatives `J'` of `J` and `G'_R` of the zeroth-order term
`ρ^(-1/2) G_R` of the datum `K_R` with its neck on `q` at `2R` in the target point are bounded and
Lipschitz in the target point, with constants independent of `R`. Suppose that for every large `R`
the linearized operator `D_{w_R} : W^{1,p}_0(S) → Lᵖ(S, ρ ds dt)` of `K_R` along the pre-glued pair
of pants `w_R = preglueEnd q x u v R` has a right inverse of norm at most `C₁`. Then for every large
`R` there is `ξ ∈ W^{1,p}_0(S)` of norm at most `C' e^{-κ R}` such that `w_R + ξ` solves the Floer
equation of `K_R` in jet form, read in the orthonormal frame of the cylindrical metric, almost
everywhere on `S`. -/
theorem exists_eventually_exists_norm_le_ae_floerConformal_continuationNecks_preglueEnd_add
    (ω : SymplecticForm V) (hG : Periodic (G q) 1) (hH : Periodic (H q) 1)
    (hGs : ContDiff ℝ 2 (uncurry (G q))) (hHs : ContDiff ℝ 2 (uncurry (H q)))
    (hJe : Continuous (uncurry fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap))
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart q ζ) = Je ζ.2)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian G q t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (huF : ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ pairOfPantsContinuationPerturbation G (update H q (G q)) L
          (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ pairOfPantsContinuationPerturbation G (update H q (G q)) L
          (Complex.equivRealProdCLM.symm z) y Complex.I) u z = 0)
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0)
      (continuationHomotopy (positiveEndHamiltonian G q) (positiveEndHamiltonian H q)) v z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart q) (s, t) - x t‖ ≤ C * exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian G q t) (x t))‖ ≤ C * exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian G q t) (x t))‖ ≤ C * exp (κ * s))
    {B : ℝ} (huB : ∀ z ∈ thricePuncturedSphereReal,
      ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ u z‖ ≤ B)
    (hvB : ∀ z, ‖fderiv ℝ v z‖ ≤ B)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ → ℝ × ℝ → V → V →L[ℝ] V}
    (hJc : ContinuousOn (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    (hGc : ∀ R, ContinuousOn (uncurry (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
        (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
        (Complex.equivRealProdCLM.symm z) y Complex.I)))
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ'c : ContinuousOn (uncurry J') (thricePuncturedSphereReal ×ˢ univ))
    (hG'c : ∀ R, ContinuousOn (uncurry (G' R)) (thricePuncturedSphereReal ×ˢ univ))
    {CJ : ℝ} {KJ LG MJ NG : ℝ≥0}
    (hJC : ∀ z y, ‖(J z y).toLinearMap.toContinuousLinearMap‖ ≤ CJ)
    (hJ : ∀ z y, HasFDerivAt (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) (J' z y) y)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ KJ) (hJ'L : ∀ z, LipschitzWith MJ (J' z))
    (hG' : ∀ R z y, HasFDerivAt (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
        (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
        (Complex.equivRealProdCLM.symm z) y Complex.I) z) (G' R z y) y)
    (hG'K : ∀ R z y, ‖G' R z y‖ ≤ LG) (hG'L : ∀ R z, LipschitzWith NG (G' R z))
    (hKs : ∀ R z y, DifferentiableAt ℝ (ω.hamiltonianVectorField
      (fun y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
        (Complex.equivRealProdCLM.symm z) y 1)) y)
    (hKt : ∀ R z y, DifferentiableAt ℝ (ω.hamiltonianVectorField
      (fun y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
        (Complex.equivRealProdCLM.symm z) y Complex.I)) y) {C₁ : ℝ}
    (hQ : ∀ᶠ R in atTop, ∃ Q : Lp V p (areaMeasure thricePuncturedSphereReal cylindricalWeight)
        →L[ℝ] W1p V thricePuncturedSphereReal cylindricalWeight p,
      (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
          (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
          (Complex.equivRealProdCLM.symm z) y Complex.I)
        (preglueEnd q x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁) :
    ∃ C', ∀ᶠ R in atTop, ∃ ξ : W1p V thricePuncturedSphereReal cylindricalWeight p,
      ‖ξ‖ ≤ C' * exp (-(κ * R)) ∧
      ∀ᵐ z ∂(areaMeasure thricePuncturedSphereReal cylindricalWeight),
        (√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd q x u v R) z (1, 0) +
            ((ξ : Lp (V × V × V) p (areaMeasure thricePuncturedSphereReal cylindricalWeight))
              z).2.1 +
          (J z (preglueEnd q x u v R z +
              continuousValue p hasBoundedGeometry_cylindricalWeight ξ z)).toLinearMap
            ((√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd q x u v R) z (0, 1) +
              ((ξ : Lp (V × V × V) p (areaMeasure thricePuncturedSphereReal cylindricalWeight))
                z).2.2) +
          ω.floerConformalZerothOrder cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
              (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
              (Complex.equivRealProdCLM.symm z) y Complex.I) z
            (preglueEnd q x u v R z + continuousValue p hasBoundedGeometry_cylindricalWeight ξ z) =
          0 := by
  -- The `t`-derivative of `w_R` in the cylindrical metric is bounded uniformly in `R`, and its
  -- defect is `O(e^{-κ R})`, so the smallness condition of the iteration holds for large `R`.
  obtain ⟨B', hB'⟩ := exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueEnd_apply_le hx
    hxp (hu.differentiableOn one_ne_zero) (hv.differentiable one_ne_zero) hvp hκ.le huB hvB hux
    hdux hvx
  obtain ⟨CF, hCF⟩ :=
    exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_continuationNecks_preglueEnd_le
      ω hG hH hGs hHs hJe hJeq hx hxp hu huF hv hvp hvF hκ hux hdux hvx hdvx p
  set Λ := ‖continuousValue (V := V) p hasBoundedGeometry_cylindricalWeight‖ *
    (2 * KJ + MJ * max B' 0 + NG)
  have hsmall : ∀ᶠ R in atTop, 2 * C₁ ^ 2 * Λ * (CF * exp (-(κ * R))) < 1 := by
    have h : Tendsto (fun R ↦ 2 * C₁ ^ 2 * Λ * (CF * exp (-(κ * R)))) atTop (𝓝 0) := by
      simpa using ((tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop hκ)).const_mul CF).const_mul (2 * C₁ ^ 2 * Λ)
    exact h.eventually (gt_mem_nhds one_pos)
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt
  refine ⟨2 * C₁ * CF, ?_⟩
  filter_upwards [hB', hCF, hQ, hsmall, eventually_ge_atTop 1] with R hBR ⟨hFm, hFn⟩
    ⟨Q, hQR, hQn⟩ hsm hR1
  -- The pre-glued map is continuous on `S`, hence measurable for the area measure on `S`.
  have hw : AEStronglyMeasurable (preglueEnd q x u v R)
      (areaMeasure thricePuncturedSphereReal cylindricalWeight) :=
    ((contDiffOn_preglueEnd (n := 0) (contDiff_zero.2 hxc) hxp (hu.of_le (by norm_num))
      (hv.of_le (by norm_num)) hvp hR1).continuousOn.aestronglyMeasurable
        isOpen_thricePuncturedSphereReal.measurableSet).mono_ac
      (by rw [areaMeasure_def]; exact withDensity_absolutelyContinuous _ _)
  have hQ0 : 0 ≤ ‖Q‖ := opNorm_nonneg Q
  have hC₁ : 0 ≤ C₁ := hQ0.trans hQn
  obtain ⟨ξ, hξn, hξ⟩ := exists_norm_le_ae_floerConformal_add_of_thricePuncturedSphereReal hp hpt
    hJc (hGc R) hJ'c (hG'c R) hw hBR hJC hJ hJ'K hJ'L (hG' R) (hG'K R) (hG'L R) (hKs R) (hKt R)
    hQR hFm
    ((by gcongr : 2 * ‖Q‖ ^ 2 * Λ * _ ≤ 2 * C₁ ^ 2 * Λ * (CF * exp (-(κ * R)))).trans_lt hsm)
  refine ⟨ξ, hξn.trans ?_, hξ⟩
  calc 2 * ‖Q‖ * _ ≤ 2 * C₁ * (CF * exp (-(κ * R))) := by gcongr
    _ = 2 * C₁ * CF * exp (-(κ * R)) := by ring

/-- **Gluing a continuation cylinder into an end of the pair of pants gives classical Floer pairs of
pants with a long continuation neck.** Under the hypotheses of
`exists_eventually_exists_norm_le_ae_floerConformal_continuationNecks_preglueEnd_add`, in the
namespace `TauCeti.SymplecticForm`, with `1 ≤ ℓ ≤ ∞`, let moreover `u` and `v` be of class `C^ℓ`,
the structures `J` of class `C^ℓ` on `S × V`, and all inner and outer Hamiltonians `G_r`, `H_r` of
class `C^(ℓ+1)` and of period one.
Suppose that for every large `R` the linearized operator `D_{w_R} : W^{1,p}_0(S) → Lᵖ(S, ρ ds dt)`
of the datum `K_R` with its neck on `q` at `2R`, along the pre-glued pair of pants
`w_R = preglueEnd q x u v R`, has a right inverse of norm at most `C₁`. Then for every large `R`
there is a map `w`, of class `C^ℓ` on `S`, which solves the Floer equation of `K_R` at every point
of `S` and lies within `C' e^{-κ R}` of `w_R` at every point of the plane. -/
theorem exists_eventually_exists_floerOperator_eq_zero_continuationNecks_preglueEnd
    (ω : SymplecticForm V) {ℓ : ℕ∞} (hℓ : 1 ≤ ℓ) (hG : ∀ r, Periodic (G r) 1)
    (hH : ∀ r, Periodic (H r) 1) (hGs : ∀ r, ContDiff ℝ (ℓ + 1) (uncurry (G r)))
    (hHs : ∀ r, ContDiff ℝ (ℓ + 1) (uncurry (H r)))
    (hJe : Continuous (uncurry fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap))
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart q ζ) = Je ζ.2)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian G q t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ ℓ u thricePuncturedSphereReal)
    (huF : ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ pairOfPantsContinuationPerturbation G (update H q (G q)) L
          (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ pairOfPantsContinuationPerturbation G (update H q (G q)) L
          (Complex.equivRealProdCLM.symm z) y Complex.I) u z = 0)
    (hv : ContDiff ℝ ℓ v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0)
      (continuationHomotopy (positiveEndHamiltonian G q) (positiveEndHamiltonian H q)) v z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart q) (s, t) - x t‖ ≤ C * exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian G q t) (x t))‖ ≤ C * exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian G q t) (x t))‖ ≤ C * exp (κ * s))
    {B : ℝ} (huB : ∀ z ∈ thricePuncturedSphereReal,
      ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ u z‖ ≤ B)
    (hvB : ∀ z, ‖fderiv ℝ v z‖ ≤ B)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ → ℝ × ℝ → V → V →L[ℝ] V}
    (hJℓ : ContDiffOn ℝ ℓ (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ'c : ContinuousOn (uncurry J') (thricePuncturedSphereReal ×ˢ univ))
    (hG'c : ∀ R, ContinuousOn (uncurry (G' R)) (thricePuncturedSphereReal ×ˢ univ))
    {CJ : ℝ} {KJ LG MJ NG : ℝ≥0}
    (hJC : ∀ z y, ‖(J z y).toLinearMap.toContinuousLinearMap‖ ≤ CJ)
    (hJ : ∀ z y, HasFDerivAt (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) (J' z y) y)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ KJ) (hJ'L : ∀ z, LipschitzWith MJ (J' z))
    (hG' : ∀ R z y, HasFDerivAt (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
        (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
        (Complex.equivRealProdCLM.symm z) y Complex.I) z) (G' R z y) y)
    (hG'K : ∀ R z y, ‖G' R z y‖ ≤ LG) (hG'L : ∀ R z, LipschitzWith NG (G' R z))
    (hKs : ∀ R z y, DifferentiableAt ℝ (ω.hamiltonianVectorField
      (fun y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
        (Complex.equivRealProdCLM.symm z) y 1)) y)
    (hKt : ∀ R z y, DifferentiableAt ℝ (ω.hamiltonianVectorField
      (fun y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
        (Complex.equivRealProdCLM.symm z) y Complex.I)) y) {C₁ : ℝ}
    (hQ : ∀ᶠ R in atTop, ∃ Q : Lp V p (areaMeasure thricePuncturedSphereReal cylindricalWeight)
        →L[ℝ] W1p V thricePuncturedSphereReal cylindricalWeight p,
      (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
          (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
          (Complex.equivRealProdCLM.symm z) y Complex.I)
        (preglueEnd q x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁) :
    ∃ C', ∀ᶠ R in atTop, ∃ w : ℝ × ℝ → V, ContDiffOn ℝ ℓ w thricePuncturedSphereReal ∧
      (∀ z ∈ thricePuncturedSphereReal,
        ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
            (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
            (Complex.equivRealProdCLM.symm z) y Complex.I) w z = 0) ∧
      ∀ z, ‖w z - preglueEnd q x u v R z‖ ≤ C' * exp (-(κ * R)) := by
  have hℓ' : ((1 : ℕ∞) : WithTop ℕ∞) ≤ ℓ := by exact_mod_cast hℓ
  have h2 : (2 : ℕ∞) ≤ ℓ + 1 := by
    calc (2 : ℕ∞) = 1 + 1 := by norm_num
      _ ≤ ℓ + 1 := by gcongr
  have hρ := hasBoundedGeometry_cylindricalWeight
  -- For every position of the neck the datum is `C^(ℓ+1)` on `S × V`.
  have hKℓ (R : ℝ) := contDiffOn_uncurry_pairOfPantsContinuationPerturbation hG hH hGs hHs
    (update L q (2 * R))
  -- The continuity hypotheses of the Newton iteration follow from the regularity of the data.
  have hGc (R : ℝ) : ContinuousOn (uncurry (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
        (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
        (Complex.equivRealProdCLM.symm z) y Complex.I)))
      (thricePuncturedSphereReal ×ˢ univ) :=
    ω.continuousOn_floerConformalZerothOrder hρ.isWeight.continuousOn hρ.isWeight.pos
      (ω.contDiffOn_uncurry_floerZerothOrder hρ.isWeight.isOpen hJℓ (hKℓ R 1)
        (hKℓ R Complex.I)).continuousOn
  obtain ⟨C', hC'⟩ :=
    ω.exists_eventually_exists_norm_le_ae_floerConformal_continuationNecks_preglueEnd_add (hG q)
      (hH q) ((hGs q).of_le (WithTop.coe_le_coe.2 h2)) ((hHs q).of_le (WithTop.coe_le_coe.2 h2))
      hJe hJeq hx hxp (hu.of_le hℓ') huF (hv.of_le hℓ') hvp hvF hκ hux hdux hvx hdvx huB hvB hp
      hpt hJℓ.continuousOn hGc hJ'c hG'c hJC hJ hJ'K hJ'L hG' hG'K hG'L hKs hKt hQ
  -- The orbit `x` is as regular as the end Hamiltonian, so `w_R` is `C^ℓ` on `S`.
  have hxℓ : ContDiff ℝ ℓ x := (ω.contDiff_of_hasDerivAt_hamiltonianVectorField
    (contDiff_uncurry_positiveEndHamiltonian (hGs q)) hx).of_le le_self_add
  refine ⟨‖continuousValue (V := V) p hρ‖ * C', ?_⟩
  filter_upwards [hC', eventually_ge_atTop 1] with R ⟨ξ, hξn, hξ⟩ hR1
  have hw := contDiffOn_preglueEnd (q := q) hxℓ hxp hu hv hvp hR1
  have hJ2 (z : ℝ × ℝ) (y : V) := (J z y).toContinuousLinearMap_mul_self
  -- The Newton iteration applies `J` as a linear map; the regularity theorems take it as a
  -- continuous linear map.
  have hξ' := hξ.mono fun z hz ↦ by
    rwa [← LinearMap.coe_toContinuousLinearMap' (J z _).toLinearMap] at hz
  -- Elliptic regularity: the weak solution `w_R + ξ` is a classical `C^ℓ` solution on `S`.
  refine ⟨fun z ↦ preglueEnd q x u v R z + continuousValue p hρ ξ z,
    contDiffOn_add_continuousValue_of_ae_floerConformal hρ hp hpt hℓ hJℓ (hKℓ R 1)
      (hKℓ R Complex.I) hw (.of_forall fun z ↦ hJ2 z _) hξ',
    fun z hz ↦ floerOperator_add_continuousValue_eq_zero_of_ae_floerConformal hρ hp hpt hℓ hJℓ
      (hKℓ R 1) (hKℓ R Complex.I) hw (.of_forall fun z ↦ hJ2 z _) hξ' hz, fun z ↦ ?_⟩
  rw [add_sub_cancel_left, mul_assoc]
  calc ‖continuousValue p hρ ξ z‖ ≤ ‖continuousValue (V := V) p hρ‖ * ‖ξ‖ :=
        ((continuousValue p hρ ξ).norm_coe_le_norm z).trans ((continuousValue p hρ).le_opNorm ξ)
    _ ≤ _ := by gcongr

end TauCeti.SymplecticForm
