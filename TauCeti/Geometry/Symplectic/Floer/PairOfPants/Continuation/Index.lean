/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Continuation.End
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Pregluing
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Gluing.Index
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Linearization
import TauCeti.MeasureTheory.Function.Holder

/-!
# Index additivity for a continuation cylinder glued into an end of a pair of pants

The index of the linearized operator along a pair of pants depends only on its end data, and
changing the Hamiltonian at one end changes it by the index of a continuation cylinder. This file
proves the analytic step of that statement: gluing the operator of a continuation cylinder into an
end of the pair-of-pants operator along a long neck adds the indices.

Let `G` and `H` be period-one Hamiltonians on the three ends of `S = ℂ ∖ {0, 1}` which agree on
every end other than `q`, and let `K_R = TauCeti.Floer.pairOfPantsContinuationPerturbation G H L_R`
be the pair-of-pants perturbation with continuation necks at the positions `L_R = 2R`. On the end
`q` it is the pair-of-pants datum of `G` below the height `2R` and, read in the positive end chart
`φ'_q`, the continuation datum `C'_q(s - 2R, t) dt` from `G'_q` to `H'_q` beyond the collar. Let
`u` be a map of `S` with `u ∘ φ'_q = x` beyond a height `T₀`, and `v` a map of the cylinder with
`v = x` for `s ≤ 0`, for a common loop `x`. The pre-glued pair of pants
`w_R = TauCeti.Floer.preglueEnd q x u v R` is then exactly `u` below the height `2R`
(`TauCeti.Floer.preglueEnd_eq_of_fst_positiveEndCoord_le`) and exactly the translate
`v(s - 2R, t)` beyond `T₀` (`TauCeti.Floer.preglueEnd_positiveEndChart_of_le`), with no
interpolation error on the neck.

If the structures on the end `q` are a loop `J_q(t)` that does not depend on the target point, the
coefficient field of the linearized operator `D_{w_R}` of `K_R` along `w_R` is therefore:

* below the height `2R`, that of the operator `D_u` of the pair-of-pants datum of `G` along `u`
  (`floerConformalJetCoeff_pairOfPantsContinuationPerturbation_preglueEnd_eq`, in the namespace
  `TauCeti.SymplecticForm`);
* read in the end chart beyond the height `T₀`, the coefficient field of the operator `D_v` of the
  continuation cylinder along `v`, at `(s - 2R, t)`, followed by the rotation `r⁻¹ (a + b J_q(t))`
  of the chart (`TauCeti.Floer.endModelRotation`)
  (`floerConformalJetCoeff_pairOfPantsContinuationPerturbation_preglueEnd_comp_transferCoeff`, in
  the namespace `TauCeti.SymplecticForm`). The off-solution error of the chart reading
  (`norm_floerConformalJetCoeff_pairOfPantsContinuationPerturbation_comp_transferCoeff_sub_le`, in
  the namespace `TauCeti.SymplecticForm`) vanishes because `J_q` has no target derivative, so no
  Floer equation is needed.

These are exactly, with no error term, the hypotheses of the additivity of the index under gluing a
cylinder operator into an end of the pair-of-pants operator,
`TauCeti.Floer.exists_forall_ge_isFredholm_and_index_jetOperator_endGluing_eq`. Its asymptotic
hypotheses hold because both fields read in the chart are eventually the same stationary field:
choosing `R` in terms of `s` shows that the coefficient field of `D_u` at height `s > T₀` and that
of `D_v` at `s ≤ -T₀ - 1` are both the rotated field of `D_v` at `s = -T₀ - 2`. Together with
an essential bound on the coefficient field along `w_R`, these are packaged as
`exists_eventually_floerConformalJetCoeff_preglueEnd_continuation_glued`, in the namespace
`TauCeti.SymplecticForm`. The rotation is invertible, so it changes neither the Fredholm property
nor the index of `D_v` (`TauCeti.isFredholm_jetOperator_comp_comp`,
`TauCeti.index_jetOperator_comp_comp`). Hence if `D_u` and `D_v` are Fredholm, then for every large
`R` so is `D_{w_R}`, and
`ind D_{w_R} = ind D_u + ind D_v`
(`eventually_isFredholm_and_index_floerConformalSobolevOperator_preglueEnd_continuation`, in the
namespace `TauCeti.SymplecticForm`).

Since the index of the pair-of-pants operator with continuation necks is that of the pair-of-pants
operator of the outer Hamiltonians `H`
(`index_floerConformalSobolevOperator_pairOfPantsContinuationPerturbation_eq_of_pairOfPants_data`),
and the index of a continuation cylinder is a difference of Conley–Zehnder indices
(`TauCeti.SymplecticForm.index_floerSobolevOperator_eq_conleyZehnderIndex_sub`), this is the step
that compares the index of pairs of pants with different end Hamiltonians.

## Main results

* `eventually_isFredholm_and_index_floerConformalSobolevOperator_preglueEnd_continuation`, in the
  namespace `TauCeti.SymplecticForm`: for every large `R` the operator along the pre-glued pair of
  pants with a continuation neck at `2R` on the end `q` is Fredholm, of index `ind D_u + ind D_v`.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on gluing continuation cylinders to the ends of the pair of pants and the
  additivity of the index.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Section 3.1
  and Chapter 10, on the index of glued Cauchy–Riemann operators.
-/

public section

open Set Function Filter Topology MeasureTheory TauCeti.ThricePuncturedSphere
open scoped ENNReal

namespace TauCeti.SymplecticForm

open Floer ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {G H : Puncture → ℝ → V → ℝ} {q : Puncture} {J : ℝ × ℝ → V → AlmostComplexStructure V}
  {Jq : ℝ → AlmostComplexStructure V} {x : ℝ → V} {u v : ℝ × ℝ → V} {T₀ R : ℝ}

/-- **Below the neck the glued operator is the pair-of-pants operator of `G`.** Let the inner and
outer Hamiltonians agree on every end other than `q`, let `u ∘ φ'_q` be the loop `x` beyond the
height `T₀ ≥ 0` of the end `q`, and let `v` be `x` for `s ≤ 0`. For `R ≥ T₀ + 1`, at every point of
`S` whose signed longitudinal coordinate on `q` is less than `2R`, the coefficient field on
conformal jets of the datum with continuation necks at `2R` along the pre-glued pair of pants
`preglueEnd q x u v R` is that of the pair-of-pants datum of `G` along `u`. -/
theorem floerConformalJetCoeff_pairOfPantsContinuationPerturbation_preglueEnd_eq
    (ω : SymplecticForm V) (hGH : ∀ p ≠ q, G p = H p) (hT₀ : 0 ≤ T₀)
    (hux : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → u (positiveEndChart q ζ) = x ζ.2)
    (hvx : ∀ ζ : ℝ × ℝ, ζ.1 ≤ 0 → v ζ = x ζ.2) (hR : T₀ + 1 ≤ R) {z : ℝ × ℝ}
    (hz : z ∈ thricePuncturedSphereReal) (h : (positiveEndCoord q z).1 < 2 * R) :
    ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ 2 * R)
          (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ 2 * R)
          (Complex.equivRealProdCLM.symm z) y Complex.I)
        (preglueEnd q x u v R) z =
      ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ pairOfPantsPerturbation G (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ pairOfPantsPerturbation G (Complex.equivRealProdCLM.symm z) y Complex.I)
        u z := by
  have hev : preglueEnd q x u v R =ᶠ[𝓝 z] u := by
    filter_upwards [(continuousAt_fst_positiveEndCoord q (Puncture.ne_endCenter hz q)).eventually_lt
      continuousAt_const h, isOpen_thricePuncturedSphereReal.mem_nhds hz] with w hw hwS
    exact preglueEnd_eq_of_fst_positiveEndCoord_le hT₀ hux hvx hR (Puncture.ne_endCenter hwS q)
      hw.le
  have hσ : q.endSign * (q.endCoord (Complex.equivRealProdCLM.symm z)).re ≤
      (fun _ : Puncture ↦ 2 * R) q := by
    rw [← fst_positiveEndCoord]
    exact h.le
  rw [ω.floerConformalJetCoeff_congr_of_eventuallyEq _ _ _ _ hev]
  exact ω.floerConformalJetCoeff_congr_data _ u rfl
    (funext fun y ↦ by
      rw [pairOfPantsContinuationPerturbation_eq_pairOfPantsPerturbation_of_forall_ne_eq_of_le
        hGH hσ])
    (funext fun y ↦ by
      rw [pairOfPantsContinuationPerturbation_eq_pairOfPantsPerturbation_of_forall_ne_eq_of_le
        hGH hσ])

/-- **Beyond the height `T₀` the glued operator is the translated continuation cylinder.** Let
`u ∘ φ'_q` be the loop `x` beyond the height `T₀ ≥ 2` of the end `q`, let `v` be `x` for `s ≤ 0`,
of period one in `t`, and let the structures beyond `T₀` on the end `q` be the
target-independent loop `J_q(t)`. For `R ≥ T₀ + 1` and `ζ = (s, t)` with `s > T₀`, the coefficient
field on conformal jets of the datum with continuation necks at `2R` along the pre-glued pair of
pants `w_R = preglueEnd q x u v R`, at `φ'_q(ζ)` and composed with the jet coefficient of the
transfer, is the rotation `r⁻¹ (a + b J_q(t))` of the chart (`TauCeti.Floer.endModelRotation`)
composed with the coefficient field on jets of the continuation cylinder from `G'_q` to `H'_q`
along `v`, at `(s - 2R, t)`. No Floer equation is needed: `J_q` does not depend on the target
point. -/
theorem floerConformalJetCoeff_pairOfPantsContinuationPerturbation_preglueEnd_comp_transferCoeff
    (ω : SymplecticForm V) (hG : Periodic (G q) 1) (hH : Periodic (H q) 1)
    (hGs : ∀ t, ContDiff ℝ 2 (G q t)) (hHs : ∀ t, ContDiff ℝ 2 (H q t)) (hT₀ : 2 ≤ T₀)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart q ζ) = fun _ ↦ Jq ζ.2)
    (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hux : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → u (positiveEndChart q ζ) = x ζ.2)
    (hvx : ∀ ζ : ℝ × ℝ, ζ.1 ≤ 0 → v ζ = x ζ.2) (hR : T₀ + 1 ≤ R) {ζ : ℝ × ℝ} (hζ : T₀ < ζ.1)
    (hw : DifferentiableAt ℝ (preglueEnd q x u v R) (positiveEndChart q ζ)) :
    (ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ 2 * R)
          (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ 2 * R)
          (Complex.equivRealProdCLM.symm z) y Complex.I)
        (preglueEnd q x u v R) (positiveEndChart q ζ)).comp
          ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) =
      (endModelRotation q Jq (ζ.1 - 2 * R, ζ.2)).comp
        (ω.floerJetCoeff (fun p _ ↦ (Jq p.2).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (continuationHomotopy (positiveEndHamiltonian G q) (positiveEndHamiltonian H q)) v
          (ζ.1 - 2 * R, ζ.2)) := by
  have hJ := hJeq ζ hζ.le
  have key :=
    ω.norm_floerConformalJetCoeff_pairOfPantsContinuationPerturbation_comp_transferCoeff_sub_le
    (L := fun _ ↦ 2 * R) hG hH hGs hHs (J := J) (β := fun _ ↦ 1) (by linarith) hw rfl
    (fderiv_const_apply _)
  simp only [hJ, fderiv_const_apply, norm_zero, mul_zero, zero_mul] at key
  rw [sub_eq_zero.1 (norm_le_zero_iff.1 key), ← endModelRotation_def,
    endModelRotation_eq_of_snd_eq q Jq (show ζ.2 = (ζ.1 - 2 * R, ζ.2).2 from rfl)]
  congr 1
  -- Beyond `T₀` the map `w_R ∘ φ'_q` is the translate `v(s - 2R, t)`.
  have hv : preglueEnd q x u v R ∘ positiveEndChart q =ᶠ[𝓝 ζ] fun ζ' ↦ v (ζ'.1 - 2 * R, ζ'.2) :=
    (continuousAt_const.eventually_lt continuous_fst.continuousAt hζ).mono fun ζ' hζ' ↦
      preglueEnd_positiveEndChart_of_le hvp (by linarith) hux hvx hR (le_of_lt hζ')
  have hadd (w : ℝ × ℝ) : w + (-(2 * R), 0) = (w.1 - 2 * R, w.2) :=
    Prod.ext (by simp [sub_eq_add_neg]) (by simp)
  rw [← hadd, ← ω.floerJetCoeff_comp_add_right, floerJetCoeff_def, floerJetCoeff_def,
    ω.floerLinearizationCoeff_congr_of_eventuallyEq _ _ _ hv, hv.eq_of_nhds]
  simp only [hadd, hJ]
  rw [ω.floerLinearizationCoeff_congr_data _
    (J' := fun w _ ↦ (Jq w.2).toLinearMap.toContinuousLinearMap) (by simp only [hJ]) rfl rfl]

/-- **Fields that agree up to the translation by `2R`.** Let `M` and `N` be fields on the strip
such that, for every `R ≥ T₀ + 1`, `M(s, t) = N(s - 2R, t)` whenever `T₀ < s < 2R`. Then `M(s, ·)`
as `s → ∞` and `N(s, ·)` as `s → -∞` are eventually the field `N(-T₀ - 2, ·)`, so both converge
to it uniformly. -/
private theorem tendstoUniformlyOn_of_eq_translate {E : Type*} [PseudoMetricSpace E]
    (hT₀ : 0 ≤ T₀) {M N : ℝ × ℝ → E}
    (h : ∀ R, T₀ + 1 ≤ R → ∀ ζ : ℝ × ℝ, T₀ < ζ.1 → ζ.1 < 2 * R → M ζ = N (ζ.1 - 2 * R, ζ.2)) :
    TendstoUniformlyOn (fun s t ↦ M (s, t)) (fun t ↦ N (-T₀ - 2, t)) atTop (Icc 0 1) ∧
      TendstoUniformlyOn (Function.curry N) (fun t ↦ N (-T₀ - 2, t)) atBot (Icc 0 1) := by
  -- `N(σ, t)` for `σ ≤ -T₀ - 1` is `M(T₀ + 1, t)`, with `R = (T₀ + 1 - σ) / 2`.
  have hconst (σ : ℝ) (hσ : σ ≤ -T₀ - 1) (t : ℝ) : N (σ, t) = M (T₀ + 1, t) := by
    rw [h ((T₀ + 1 - σ) / 2) (by linarith) (T₀ + 1, t) (by dsimp only; linarith)
      (by dsimp only; linarith)]
    congr 2
    dsimp only
    ring
  refine ⟨Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_,
    Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_⟩
  · filter_upwards [eventually_gt_atTop T₀] with s hs t _
    rw [h ((s + T₀ + 2) / 2) (by linarith) (s, t) hs (by dsimp only; linarith),
      show (s, t).1 - 2 * ((s + T₀ + 2) / 2) = -T₀ - 2 by dsimp only; ring, dist_self]
    exact hε
  · filter_upwards [eventually_le_atBot (-T₀ - 2)] with σ hσ t _
    rw [Function.curry_apply, hconst σ (by linarith), hconst (-T₀ - 2) (by linarith), dist_self]
    exact hε

/-- **The coefficient field along the pre-glued pair of pants is essentially bounded.** Let the
inner and outer Hamiltonians be period-one, jointly `C²` and agree on every end other than `q`,
let the structures `J` be `C¹` on `S` and, beyond the height `T₀ ≥ 2` of the end `q`, the
target-independent loop `J_q(t)`, let `u ∘ φ'_q` be the loop `x` beyond `T₀`, and let `v`, of
period one in `t`, be `x` for `s ≤ 0`, with the coefficient field of the continuation cylinder
along `v` bounded by `B_v`. If the coefficient field of `D_u` is essentially bounded by `B_M`,
then for `R ≥ T₀ + 1`, with `w_R = preglueEnd q x u v R` `C¹` on `S`, the coefficient field of the
datum with continuation necks at `2R` along `w_R` is essentially bounded by
`max B_M (2 (1 + B_v) B_v)`. -/
private theorem memLp_and_ae_norm_floerConformalJetCoeff_preglueEnd_continuation_le
    (ω : SymplecticForm V) (hG : ∀ p, Periodic (G p) 1) (hH : ∀ p, Periodic (H p) 1)
    (hGs : ∀ p, ContDiff ℝ 2 (uncurry (G p))) (hHs : ∀ p, ContDiff ℝ 2 (uncurry (H p)))
    (hGH : ∀ p ≠ q, G p = H p)
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    (hT₀ : 2 ≤ T₀) (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart q ζ) = fun _ ↦ Jq ζ.2)
    (hux : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → u (positiveEndChart q ζ) = x ζ.2)
    (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1) (hvx : ∀ ζ : ℝ × ℝ, ζ.1 ≤ 0 → v ζ = x ζ.2)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p _ ↦ (Jq p.2).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0)
      (continuationHomotopy (positiveEndHamiltonian G q) (positiveEndHamiltonian H q)) v ζ‖ ≤ Bv)
    {BM : ℝ} (hMae : ∀ᵐ z ∂volume.restrict thricePuncturedSphereReal,
      ‖ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ pairOfPantsPerturbation G (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ pairOfPantsPerturbation G (Complex.equivRealProdCLM.symm z) y Complex.I) u z‖ ≤
        BM)
    (hR : T₀ + 1 ≤ R) (hw : ContDiffOn ℝ 1 (preglueEnd q x u v R) thricePuncturedSphereReal) :
    MemLp (ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ 2 * R)
          (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ 2 * R)
          (Complex.equivRealProdCLM.symm z) y Complex.I)
        (preglueEnd q x u v R)) ∞ (volume.restrict thricePuncturedSphereReal) ∧
    ∀ᵐ z ∂volume.restrict thricePuncturedSphereReal,
      ‖ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ 2 * R)
          (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ 2 * R)
          (Complex.equivRealProdCLM.symm z) y Complex.I)
        (preglueEnd q x u v R) z‖ ≤ max BM (2 * ((1 + Bv) * Bv)) := by
  have hGq (t : ℝ) : ContDiff ℝ 2 (G q t) := (hGs q).comp (contDiff_prodMk_right t)
  have hHq (t : ℝ) : ContDiff ℝ 2 (H q t) := (hHs q).comp (contDiff_prodMk_right t)
  -- The rotated field of the continuation cylinder is bounded by `(1 + B_v) B_v`.
  have hBv : 0 ≤ Bv := (norm_nonneg _).trans (hvB 0)
  have hNB (ζ : ℝ × ℝ) : ‖(endModelRotation q Jq ζ).comp
      (ω.floerJetCoeff (fun p _ ↦ (Jq p.2).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (continuationHomotopy (positiveEndHamiltonian G q) (positiveEndHamiltonian H q)) v ζ)‖ ≤
      (1 + Bv) * Bv := by
    have hJb : ‖(Jq ζ.2).toLinearMap.toContinuousLinearMap‖ ≤ Bv :=
      (norm_le_norm_firstOrderJetCoeff_left _ _).trans (ω.floerJetCoeff_def _ _ _ v ζ ▸ hvB ζ)
    exact (opNorm_comp_le _ _).trans (mul_le_mul ((norm_endModelRotation_le _ _ _).trans
      (by linarith)) (hvB ζ) (norm_nonneg _) (by linarith))
  have hc := ω.continuousOn_floerConformalJetCoeff isWeight_cylindricalWeight
    (J := fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (fun z hz ↦ hJ z hz _)
    (fun z hz ↦ contDiffAt_uncurry_pairOfPantsContinuationPerturbation hG hH hGs hHs
      (fun _ ↦ 2 * R) hz _ 1)
    (fun z hz ↦ contDiffAt_uncurry_pairOfPantsContinuationPerturbation hG hH hGs hHs
      (fun _ ↦ 2 * R) hz _ Complex.I) hw
  refine (fun hB ↦ ⟨memLp_top_of_bound
    (hc.aestronglyMeasurable isOpen_thricePuncturedSphereReal.measurableSet) _ hB, hB⟩) ?_
  filter_upwards [ae_restrict_mem isOpen_thricePuncturedSphereReal.measurableSet, hMae]
    with z hz hMz
  -- Below the height `R` the field is that of `D_u`; beyond it, read in the chart, it is the
  -- rotated field of the continuation cylinder.
  rcases lt_or_ge (positiveEndCoord q z).1 R with h | h
  · rw [ω.floerConformalJetCoeff_pairOfPantsContinuationPerturbation_preglueEnd_eq hGH
      (by linarith) hux hvx hR hz (by linarith)]
    exact le_max_of_le_left hMz
  · have hζ : 0 < ((positiveEndCoord q z).1, Int.fract (positiveEndCoord q z).2).1 := by
      dsimp only; linarith
    rw [← positiveEndChart_endBandCoord q (Puncture.ne_endCenter hz q), endBandCoord_apply]
    refine (norm_le_two_mul_norm_comp_transferCoeff_one q
      ((positiveEndCoord q z).1, Int.fract (positiveEndCoord q z).2) _).trans ?_
    rw [ω.floerConformalJetCoeff_pairOfPantsContinuationPerturbation_preglueEnd_comp_transferCoeff
      (hG q) (hH q) hGq hHq hT₀ hJeq hvp hux hvx hR (by dsimp only; linarith)
      ((hw.contDiffAt (isOpen_thricePuncturedSphereReal.mem_nhds
        (positiveEndChart_mem_thricePuncturedSphereReal hζ))).differentiableAt one_ne_zero)]
    exact le_max_of_le_right (by linarith [hNB ((positiveEndCoord q z).1 - 2 * R,
      Int.fract (positiveEndCoord q z).2)])

/-- **The linearized operator along the pre-glued pair of pants with a continuation neck is
glued.** Under the hypotheses of
`eventually_isFredholm_and_index_floerConformalSobolevOperator_preglueEnd_continuation`, without
its Fredholm assumptions, let `N` be the coefficient field of the continuation cylinder from `G'_q`
to `H'_q` along `v` followed by the rotation `r⁻¹ (a + b J_q(t))` of the end chart
(`TauCeti.Floer.endModelRotation`). Then `N` is essentially bounded, the coefficient field of
`D_u` read in the end chart as `s → ∞` and `N` as `s → -∞` both converge uniformly to the field
`N(-T₀ - 2, ·)`, and there is a bound `B` such that for every large `R` the coefficient field of
the datum with continuation necks at `2R` along `w_R = preglueEnd q x u v R` is essentially
bounded by `B`, equals that of `D_u` below the height `R` of the end `q`, and, read in the end
chart, equals the translate `N(s - 2R, t)` beyond it: the hypotheses of the linear gluing theorems
at the end `q`, with no error term. -/
theorem exists_eventually_floerConformalJetCoeff_preglueEnd_continuation_glued
    (ω : SymplecticForm V) (hG : ∀ p, Periodic (G p) 1) (hH : ∀ p, Periodic (H p) 1)
    (hGs : ∀ p, ContDiff ℝ 2 (uncurry (G p))) (hHs : ∀ p, ContDiff ℝ 2 (uncurry (H p)))
    (hGH : ∀ p ≠ q, G p = H p)
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    (hJq : ContDiff ℝ 1 fun t ↦ (Jq t).toLinearMap.toContinuousLinearMap) (hT₀ : 2 ≤ T₀)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart q ζ) = fun _ ↦ Jq ζ.2)
    (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hux : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → u (positiveEndChart q ζ) = x ζ.2) (hv : ContDiff ℝ 1 v)
    (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1) (hvx : ∀ ζ : ℝ × ℝ, ζ.1 ≤ 0 → v ζ = x ζ.2)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p _ ↦ (Jq p.2).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0)
      (continuationHomotopy (positiveEndHamiltonian G q) (positiveEndHamiltonian H q)) v ζ‖ ≤ Bv)
    (hM : MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ pairOfPantsPerturbation G (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ pairOfPantsPerturbation G (Complex.equivRealProdCLM.symm z) y Complex.I) u) ∞
        (volume.restrict thricePuncturedSphereReal)) :
    MemLp (fun ζ ↦ (endModelRotation q Jq ζ).comp
        (ω.floerJetCoeff (fun p _ ↦ (Jq p.2).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (continuationHomotopy (positiveEndHamiltonian G q) (positiveEndHamiltonian H q)) v ζ))
        ∞ StripSobolev.stripMeasure ∧
    TendstoUniformlyOn (fun s t ↦ (ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ pairOfPantsPerturbation G (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ pairOfPantsPerturbation G (Complex.equivRealProdCLM.symm z) y Complex.I) u
        (positiveEndChart q (s, t))).comp
          ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) (s, t)))
      (fun t ↦ (endModelRotation q Jq (-T₀ - 2, t)).comp
        (ω.floerJetCoeff (fun p _ ↦ (Jq p.2).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (continuationHomotopy (positiveEndHamiltonian G q) (positiveEndHamiltonian H q)) v
          (-T₀ - 2, t))) atTop (Icc 0 1) ∧
    TendstoUniformlyOn (Function.curry fun ζ ↦ (endModelRotation q Jq ζ).comp
        (ω.floerJetCoeff (fun p _ ↦ (Jq p.2).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (continuationHomotopy (positiveEndHamiltonian G q) (positiveEndHamiltonian H q)) v ζ))
      (fun t ↦ (endModelRotation q Jq (-T₀ - 2, t)).comp
        (ω.floerJetCoeff (fun p _ ↦ (Jq p.2).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (continuationHomotopy (positiveEndHamiltonian G q) (positiveEndHamiltonian H q)) v
          (-T₀ - 2, t))) atBot (Icc 0 1) ∧
    ∃ B, ∀ᶠ R in atTop,
      MemLp (ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ 2 * R)
            (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ 2 * R)
            (Complex.equivRealProdCLM.symm z) y Complex.I)
          (preglueEnd q x u v R)) ∞ (volume.restrict thricePuncturedSphereReal) ∧
      (∀ᵐ z ∂volume.restrict thricePuncturedSphereReal,
        ‖ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ 2 * R)
            (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ 2 * R)
            (Complex.equivRealProdCLM.symm z) y Complex.I)
          (preglueEnd q x u v R) z‖ ≤ B) ∧
      (∀ z ∈ thricePuncturedSphereReal, (positiveEndCoord q z).1 < R →
        ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ 2 * R)
              (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ 2 * R)
              (Complex.equivRealProdCLM.symm z) y Complex.I)
            (preglueEnd q x u v R) z =
          ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦ pairOfPantsPerturbation G (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ pairOfPantsPerturbation G (Complex.equivRealProdCLM.symm z) y Complex.I)
            u z) ∧
      ∀ ζ : ℝ × ℝ, R ≤ ζ.1 →
        (ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ 2 * R)
              (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ 2 * R)
              (Complex.equivRealProdCLM.symm z) y Complex.I)
            (preglueEnd q x u v R) (positiveEndChart q ζ)).comp
              ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) =
          (endModelRotation q Jq (ζ.1 - 2 * R, ζ.2)).comp
            (ω.floerJetCoeff (fun p _ ↦ (Jq p.2).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
              (continuationHomotopy (positiveEndHamiltonian G q) (positiveEndHamiltonian H q)) v
              (ζ.1 - 2 * R, ζ.2)) := by
  have hGq (t : ℝ) : ContDiff ℝ 2 (G q t) := (hGs q).comp (contDiff_prodMk_right t)
  have hHq (t : ℝ) : ContDiff ℝ 2 (H q t) := (hHs q).comp (contDiff_prodMk_right t)
  -- The coefficient field `N` of the continuation cylinder, rotated by the end chart.
  set N : ℝ × ℝ → V × V × V →L[ℝ] V := fun ζ ↦ (endModelRotation q Jq ζ).comp
    (ω.floerJetCoeff (fun p _ ↦ (Jq p.2).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
      (continuationHomotopy (positiveEndHamiltonian G q) (positiveEndHamiltonian H q)) v ζ)
  -- The loop `x = v(0, ·)` is `C¹` and of period one, so the pre-glued maps are `C¹` on `S`.
  have hxv : x = fun t ↦ v (0, t) := funext fun t ↦ (hvx (0, t) le_rfl).symm
  have hw (R : ℝ) (hR : T₀ + 1 ≤ R) :=
    contDiffOn_preglueEnd (n := 1) (q := q) (hxv ▸ hv.comp (contDiff_prodMk_right 0)) (hxv ▸ hvp 0)
      hu hv hvp (by linarith : (1 : ℝ) ≤ R)
  obtain ⟨hRot, -, hFv⟩ := memLp_endModelRotation_and_floerJetCoeff ω (Jq := fun t _ ↦ Jq t)
      (contDiff_uncurry_continuationHomotopy (contDiff_uncurry_positiveEndHamiltonian (hGs q))
        (contDiff_uncurry_positiveEndHamiltonian (hHs q))) (hJq.comp contDiff_fst) hv hvB
  have hchart (R : ℝ) (hR : T₀ + 1 ≤ R) (ζ : ℝ × ℝ) (hζ : T₀ < ζ.1) :=
    ω.floerConformalJetCoeff_pairOfPantsContinuationPerturbation_preglueEnd_comp_transferCoeff
      (hG q) (hH q) hGq hHq hT₀ hJeq hvp hux hvx hR hζ (((hw R hR).contDiffAt
        (isOpen_thricePuncturedSphereReal.mem_nhds (positiveEndChart_mem_thricePuncturedSphereReal
          (by linarith)))).differentiableAt one_ne_zero)
  -- Read in the end chart, the coefficient field of `D_u` between `T₀` and `2R` is that of the
  -- continuation cylinder at `s - 2R`, for every `R ≥ T₀ + 1`.
  have hMN (R : ℝ) (hR : T₀ + 1 ≤ R) (ζ : ℝ × ℝ) (hζ : T₀ < ζ.1) (hζR : ζ.1 < 2 * R) :
      (ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ pairOfPantsPerturbation G (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ pairOfPantsPerturbation G (Complex.equivRealProdCLM.symm z) y Complex.I) u
        (positiveEndChart q ζ)).comp
          ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) =
        N (ζ.1 - 2 * R, ζ.2) := by
    rw [← ω.floerConformalJetCoeff_pairOfPantsContinuationPerturbation_preglueEnd_eq hGH
      (by linarith) hux hvx hR (positiveEndChart_mem_thricePuncturedSphereReal (by linarith))
      (by rwa [fst_positiveEndCoord_positiveEndChart])]
    exact hchart R hR ζ hζ
  -- Both fields are eventually the stationary end model `N(-T₀ - 2, t)`.
  obtain ⟨hMG, hNG⟩ := tendstoUniformlyOn_of_eq_translate (by linarith) hMN
  obtain ⟨BM, hMae⟩ : ∃ BM, ∀ᵐ z ∂volume.restrict thricePuncturedSphereReal,
      ‖ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ pairOfPantsPerturbation G (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ pairOfPantsPerturbation G (Complex.equivRealProdCLM.symm z) y Complex.I) u z‖ ≤
        BM :=
    ⟨_, ae_le_lpNorm_exponent_top hM⟩
  refine ⟨hRot.clm_comp ∞ hFv, hMG, hNG, max BM (2 * ((1 + Bv) * Bv)), ?_⟩
  filter_upwards [eventually_ge_atTop (T₀ + 1)] with R hR
  obtain ⟨hM', hM'B⟩ := memLp_and_ae_norm_floerConformalJetCoeff_preglueEnd_continuation_le ω hG
    hH hGs hHs hGH hJ hT₀ hJeq hux hvp hvx hvB hMae hR (hw R hR)
  exact ⟨hM', hM'B, fun z hz h ↦
    ω.floerConformalJetCoeff_pairOfPantsContinuationPerturbation_preglueEnd_eq hGH (by linarith)
      hux hvx hR hz (by linarith), fun ζ hζ ↦ hchart R hR ζ (by linarith)⟩

/-- **Index additivity for a continuation cylinder glued into an end of a pair of pants.** Let `G`
and `H` be period-one, jointly `C²` Hamiltonians on the three ends of `S = ℂ ∖ {0, 1}` which agree
on every end other than `q`. Let `J` be a family of almost complex structures, `C¹` on `S`, which
beyond the height `T₀ ≥ 2` of the end `q` is a `C¹` loop `J_q(t)` not depending on the target
point. Let `u` be a map `C¹` on `S` with `u ∘ φ'_q = x` beyond the height `T₀`, for a loop `x`,
and `v` a `C¹` map of the cylinder, of period one in `t`, with `v = x` for `s ≤ 0`, along which
the coefficient field of the continuation cylinder from `G'_q` to `H'_q` with the structures
`J_q(t)` is bounded. If the realization `D_u : W^{1,2}_0(S) → L²(S)` of the linearized
operator of the pair-of-pants datum of `G`, whose coefficients are essentially bounded, and the
realization `D_v : W^{1,2}(ℝ × S¹) → L²` of the linearized operator of the continuation cylinder
are Fredholm, then for every large `R` the realization of the linearized operator of the datum
with continuation necks at `2R` (`TauCeti.Floer.pairOfPantsContinuationPerturbation`) along the
pre-glued pair of pants `preglueEnd q x u v R` is Fredholm, of index `ind D_u + ind D_v`. -/
theorem eventually_isFredholm_and_index_floerConformalSobolevOperator_preglueEnd_continuation
    (ω : SymplecticForm V) (hG : ∀ p, Periodic (G p) 1) (hH : ∀ p, Periodic (H p) 1)
    (hGs : ∀ p, ContDiff ℝ 2 (uncurry (G p))) (hHs : ∀ p, ContDiff ℝ 2 (uncurry (H p)))
    (hGH : ∀ p ≠ q, G p = H p)
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    (hJq : ContDiff ℝ 1 fun t ↦ (Jq t).toLinearMap.toContinuousLinearMap) (hT₀ : 2 ≤ T₀)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart q ζ) = fun _ ↦ Jq ζ.2)
    (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hux : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → u (positiveEndChart q ζ) = x ζ.2) (hv : ContDiff ℝ 1 v)
    (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1) (hvx : ∀ ζ : ℝ × ℝ, ζ.1 ≤ 0 → v ζ = x ζ.2)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p _ ↦ (Jq p.2).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0)
      (continuationHomotopy (positiveEndHamiltonian G q) (positiveEndHamiltonian H q)) v ζ‖ ≤ Bv)
    (hM : MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ pairOfPantsPerturbation G (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ pairOfPantsPerturbation G (Complex.equivRealProdCLM.symm z) y Complex.I) u) ∞
        (volume.restrict thricePuncturedSphereReal))
    (hDu : (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ pairOfPantsPerturbation G (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ pairOfPantsPerturbation G (Complex.equivRealProdCLM.symm z) y Complex.I)
      u).IsFredholm)
    (hDv : (ω.floerSobolevOperator 2 (fun p _ ↦ (Jq p.2).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0)
      (continuationHomotopy (positiveEndHamiltonian G q) (positiveEndHamiltonian H q))
      v).IsFredholm) :
    ∀ᶠ R in atTop,
      (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ 2 * R)
            (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ 2 * R)
            (Complex.equivRealProdCLM.symm z) y Complex.I)
          (preglueEnd q x u v R)).IsFredholm ∧
        (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ 2 * R)
              (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ 2 * R)
              (Complex.equivRealProdCLM.symm z) y Complex.I)
            (preglueEnd q x u v R)).index =
          (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦ pairOfPantsPerturbation G (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ pairOfPantsPerturbation G (Complex.equivRealProdCLM.symm z) y Complex.I)
            u).index +
          (ω.floerSobolevOperator 2 (fun p _ ↦ (Jq p.2).toLinearMap.toContinuousLinearMap)
            (fun _ _ ↦ 0)
            (continuationHomotopy (positiveEndHamiltonian G q) (positiveEndHamiltonian H q))
            v).index := by
  obtain ⟨hN, hMG, hNG, B, hglued⟩ :=
    ω.exists_eventually_floerConformalJetCoeff_preglueEnd_continuation_glued hG hH hGs hHs hGH hJ
      hJq hT₀ hJeq hu hux hv hvp hvx hvB hM
  obtain ⟨hRot, hRot', hFv⟩ := memLp_endModelRotation_and_floerJetCoeff ω (Jq := fun t _ ↦ Jq t)
      (contDiff_uncurry_continuationHomotopy (contDiff_uncurry_positiveEndHamiltonian (hGs q))
        (contDiff_uncurry_positiveEndHamiltonian (hHs q))) (hJq.comp contDiff_fst) hv hvB
  -- The rotation `r⁻¹ (a + b J_q(t))` is invertible, so rotating `D_v` keeps it Fredholm of the
  -- same index.
  have hGG' : ∀ᵐ ζ ∂StripSobolev.stripMeasure,
      (endModelRotation q Jq ζ).comp (endModelRotation q (fun t ↦ -Jq t) ζ) =
        ContinuousLinearMap.id ℝ V :=
    .of_forall fun ζ ↦ endModelRotation_comp_endModelRotation_neg q _ ζ
  have hG'G : ∀ᵐ ζ ∂StripSobolev.stripMeasure,
      (endModelRotation q (fun t ↦ -Jq t) ζ).comp (endModelRotation q Jq ζ) =
        ContinuousLinearMap.id ℝ V :=
    .of_forall fun ζ ↦ endModelRotation_neg_comp_endModelRotation q _ ζ
  rw [floerConformalSobolevOperator_def] at hDu
  rw [floerSobolevOperator_def] at hDv
  -- The index additivity of the linear gluing at the end `q`, with no error term.
  obtain ⟨δ, hδ, R₀, hglue⟩ := exists_forall_ge_isFredholm_and_index_jetOperator_endGluing_eq q
    hM hN hMG hNG hDu (isFredholm_jetOperator_comp_comp hRot hRot' hFv hGG' hG'G hDv) B
  filter_upwards [hglued, eventually_ge_atTop R₀] with R ⟨hM', hM'B, hcore, hend⟩ hR
  obtain ⟨hF, hind⟩ := hglue R hR _ hM' hM'B
    ((ae_restrict_mem isOpen_thricePuncturedSphereReal.measurableSet).mono fun z hz hzR ↦ by
      rw [hcore z hz hzR, sub_self, norm_zero]
      exact hδ.le)
    (.of_forall fun ζ hζR ↦ by
      rw [hend ζ hζR, sub_self, norm_zero]
      exact hδ.le)
  rw [index_jetOperator_comp_comp hRot hRot' hFv hGG' hG'G] at hind
  simp only [floerConformalSobolevOperator_def, floerSobolevOperator_def]
  exact ⟨hF, hind⟩

end TauCeti.SymplecticForm
