/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Continuation.End
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Pregluing
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Gluing.Index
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
of `D_v` at `s ≤ -T₀ - 1` are both the rotated field of `D_v` at `s = -T₀ - 2`. The rotation is
invertible, so it changes neither the Fredholm property nor the index of `D_v`
(`TauCeti.isFredholm_jetOperator_comp_comp`, `TauCeti.index_jetOperator_comp_comp`). Hence if
`D_u` and `D_v` are Fredholm, then for every large `R` so is `D_{w_R}`, and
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
      rw [pairOfPantsContinuationPerturbation_eq_pairOfPantsPerturbation_of_le_of_eq hGH hσ])
    (funext fun y ↦ by
      rw [pairOfPantsContinuationPerturbation_eq_pairOfPantsPerturbation_of_le_of_eq hGH hσ])

/-- **Beyond the height `T₀` the glued operator is the translated continuation cylinder.** Let
`u ∘ φ'_q` be the loop `x` beyond the height `T₀ ≥ 2` of the end `q`, let `v` be `x` for `s ≤ 0`,
with `x` and `v` of period one in `t`, and let the structures beyond `T₀` on the end `q` be the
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
    (hxp : Periodic x 1) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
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
      preglueEnd_positiveEndChart_of_le hxp hvp (by linarith) hux hvx hR (le_of_lt hζ')
  have hadd (w : ℝ × ℝ) : w + (-(2 * R), 0) = (w.1 - 2 * R, w.2) :=
    Prod.ext (by simp [sub_eq_add_neg]) (by simp)
  rw [← hadd, ← ω.floerJetCoeff_comp_add_right, floerJetCoeff_def, floerJetCoeff_def,
    ω.floerLinearizationCoeff_congr_of_eventuallyEq _ _ _ hv, hv.eq_of_nhds]
  simp only [hadd, hJ]
  rw [ω.floerLinearizationCoeff_congr_data _
    (J' := fun w _ ↦ (Jq w.2).toLinearMap.toContinuousLinearMap) (by simp only [hJ]) rfl rfl]

/-- **The rotated continuation cylinder field is essentially bounded.** For a `C¹` loop `J_q(t)` of
almost complex structures and a `C¹` map `v` along which the coefficient field on jets of the
continuation cylinder from `G'_q` to `H'_q` is bounded by `B_v`, the rotation `a' + b' J_q(t)` of
the end chart, its inverse `a' - b' J_q(t)` and that coefficient field are essentially bounded on
the cylinder, and the rotated field is bounded by `(1 + B_v) B_v`. -/
private theorem memLp_endModelRotation_and_floerJetCoeff_continuationHomotopy
    (ω : SymplecticForm V) (hGs : ContDiff ℝ 2 (uncurry (G q)))
    (hHs : ContDiff ℝ 2 (uncurry (H q)))
    (hJq : ContDiff ℝ 1 fun t ↦ (Jq t).toLinearMap.toContinuousLinearMap) (hv : ContDiff ℝ 1 v)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p _ ↦ (Jq p.2).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0)
      (continuationHomotopy (positiveEndHamiltonian G q) (positiveEndHamiltonian H q)) v ζ‖ ≤ Bv) :
    MemLp (endModelRotation q Jq) ∞ StripSobolev.stripMeasure ∧
      MemLp (endModelRotation q fun t ↦ -Jq t) ∞ StripSobolev.stripMeasure ∧
      MemLp (ω.floerJetCoeff (fun p _ ↦ (Jq p.2).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0)
        (continuationHomotopy (positiveEndHamiltonian G q) (positiveEndHamiltonian H q)) v) ∞
          StripSobolev.stripMeasure ∧
      ∀ ζ, ‖(endModelRotation q Jq ζ).comp
        (ω.floerJetCoeff (fun p _ ↦ (Jq p.2).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (continuationHomotopy (positiveEndHamiltonian G q) (positiveEndHamiltonian H q)) v ζ)‖ ≤
        (1 + Bv) * Bv := by
  have hFc : Continuous (ω.floerJetCoeff
      (fun p _ ↦ (Jq p.2).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
      (continuationHomotopy (positiveEndHamiltonian G q) (positiveEndHamiltonian H q)) v) :=
    ω.continuous_floerJetCoeff (fun _ ↦ (hJq.comp contDiff_fst.snd).contDiffAt)
      (fun _ ↦ contDiffAt_const)
      (fun _ ↦ (contDiff_uncurry_continuationHomotopy
        (contDiff_uncurry_positiveEndHamiltonian hGs)
        (contDiff_uncurry_positiveEndHamiltonian hHs)).contDiffAt) hv
  refine ⟨memLp_endModelRotation q hJq.continuous, memLp_endModelRotation q (by
      simp only [AlmostComplexStructure.neg_toLinearMap, map_neg]
      exact hJq.continuous.neg), memLp_top_of_bound hFc.aestronglyMeasurable Bv (.of_forall hvB),
    fun ζ ↦ ?_⟩
  have hBv : 0 ≤ Bv := (norm_nonneg _).trans (hvB 0)
  have hJb : ‖(Jq ζ.2).toLinearMap.toContinuousLinearMap‖ ≤ Bv :=
    (norm_le_norm_firstOrderJetCoeff_left _ _).trans (ω.floerJetCoeff_def _ _ _ v ζ ▸ hvB ζ)
  exact (opNorm_comp_le _ _).trans (mul_le_mul ((norm_endModelRotation_le _ _ _).trans
    (by linarith)) (hvB ζ) (norm_nonneg _) (by positivity))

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

/-- **Index additivity for a continuation cylinder glued into an end of a pair of pants.** Let `G`
and `H` be period-one, jointly `C²` Hamiltonians on the three ends of `S = ℂ ∖ {0, 1}` which agree
on every end other than `q`. Let `J` be a family of almost complex structures, `C¹` on `S`, which
beyond the height `T₀ ≥ 2` of the end `q` is a `C¹` loop `J_q(t)` not depending on the target
point. Let `x` be a `C¹` loop of period one, `u` a map `C¹` on `S` with `u ∘ φ'_q = x` beyond the
height `T₀`, and `v` a `C¹` map of the cylinder, of period one in `t`, with `v = x` for `s ≤ 0`,
along which the coefficient field of the continuation cylinder from `G'_q` to `H'_q` with the
structures `J_q(t)` is bounded. If the realization `D_u : W^{1,2}_0(S) → L²(S)` of the linearized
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
    (hx : ContDiff ℝ 1 x) (hxp : Periodic x 1) (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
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
  have hGq (t : ℝ) : ContDiff ℝ 2 (G q t) := (hGs q).comp (contDiff_prodMk_right t)
  have hHq (t : ℝ) : ContDiff ℝ 2 (H q t) := (hHs q).comp (contDiff_prodMk_right t)
  -- The coefficient field `N` of the continuation cylinder, rotated by the end chart.
  set N : ℝ × ℝ → V × V × V →L[ℝ] V := fun ζ ↦ (endModelRotation q Jq ζ).comp
    (ω.floerJetCoeff (fun p _ ↦ (Jq p.2).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
      (continuationHomotopy (positiveEndHamiltonian G q) (positiveEndHamiltonian H q)) v ζ)
  obtain ⟨hRot, hRot', hFv, hNB⟩ :=
    memLp_endModelRotation_and_floerJetCoeff_continuationHomotopy ω (hGs q) (hHs q) hJq hv hvB
  have hN : MemLp N ∞ StripSobolev.stripMeasure := hRot.clm_comp ∞ hFv
  have hGG' : ∀ᵐ ζ ∂StripSobolev.stripMeasure,
      (endModelRotation q Jq ζ).comp (endModelRotation q (fun t ↦ -Jq t) ζ) =
        ContinuousLinearMap.id ℝ V :=
    .of_forall fun ζ ↦ endModelRotation_comp_endModelRotation_neg q _ ζ
  have hG'G : ∀ᵐ ζ ∂StripSobolev.stripMeasure,
      (endModelRotation q (fun t ↦ -Jq t) ζ).comp (endModelRotation q Jq ζ) =
        ContinuousLinearMap.id ℝ V :=
    .of_forall fun ζ ↦ endModelRotation_neg_comp_endModelRotation q _ ζ
  -- The pre-glued maps are `C¹` on `S`.
  have hwd (R : ℝ) (hR : 1 ≤ R) {ζ : ℝ × ℝ} (hζ : 0 < ζ.1) :
      DifferentiableAt ℝ (preglueEnd q x u v R) (positiveEndChart q ζ) :=
    ((contDiffOn_preglueEnd (n := 1) hx hxp hu hv hvp hR).contDiffAt
      (isOpen_thricePuncturedSphereReal.mem_nhds
        (positiveEndChart_mem_thricePuncturedSphereReal hζ))).differentiableAt one_ne_zero
  have hchart (R : ℝ) (hR : T₀ + 1 ≤ R) {ζ : ℝ × ℝ} (hζ : T₀ < ζ.1) :=
    ω.floerConformalJetCoeff_pairOfPantsContinuationPerturbation_preglueEnd_comp_transferCoeff
      (hG q) (hH q) hGq hHq hT₀ hJeq hxp hvp hux hvx hR hζ (hwd R (by linarith) (by linarith))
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
    exact hchart R hR hζ
  -- Both fields are eventually the stationary end model `N(-T₀ - 2, t)`.
  obtain ⟨hMG, hNG⟩ := tendstoUniformlyOn_of_eq_translate (by linarith) hMN
  rw [floerConformalSobolevOperator_def] at hDu
  rw [floerSobolevOperator_def] at hDv
  have hDN := isFredholm_jetOperator_comp_comp hRot hRot' hFv hGG' hG'G hDv
  obtain ⟨BM, hMae⟩ : ∃ BM, ∀ᵐ z ∂volume.restrict thricePuncturedSphereReal,
      ‖ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ pairOfPantsPerturbation G (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ pairOfPantsPerturbation G (Complex.equivRealProdCLM.symm z) y Complex.I) u z‖ ≤
        BM :=
    ⟨_, ae_le_lpNorm_exponent_top hM⟩
  -- The index additivity of the linear gluing at the end `q`.
  obtain ⟨δ, hδ, R₀, hglue⟩ := exists_forall_ge_isFredholm_and_index_jetOperator_endGluing_eq q
    hM hN hMG hNG hDu hDN (max BM (2 * ((1 + Bv) * Bv)))
  filter_upwards [eventually_ge_atTop (max R₀ (T₀ + 1))] with R hR
  have hR₀ : R₀ ≤ R := le_of_max_le_left hR
  have hRT : T₀ + 1 ≤ R := le_of_max_le_right hR
  -- The coefficient field along the pre-glued pair of pants is that of `D_u` below the height
  -- `2R` and the translated field `N` beyond `T₀`, read in the chart.
  have hM'B : ∀ᵐ z ∂volume.restrict thricePuncturedSphereReal,
      ‖ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ 2 * R)
          (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ 2 * R)
          (Complex.equivRealProdCLM.symm z) y Complex.I)
        (preglueEnd q x u v R) z‖ ≤ max BM (2 * ((1 + Bv) * Bv)) := by
    filter_upwards [ae_restrict_mem isOpen_thricePuncturedSphereReal.measurableSet, hMae]
      with z hz hMz
    rcases lt_or_ge (positiveEndCoord q z).1 R with h | h
    · rw [ω.floerConformalJetCoeff_pairOfPantsContinuationPerturbation_preglueEnd_eq hGH
        (by linarith) hux hvx hRT hz (by linarith)]
      exact le_max_of_le_left hMz
    · rw [← positiveEndChart_endBandCoord q (Puncture.ne_endCenter hz q), endBandCoord_apply]
      refine (norm_le_two_mul_norm_comp_transferCoeff_one q
        ((positiveEndCoord q z).1, Int.fract (positiveEndCoord q z).2) _).trans ?_
      rw [hchart R hRT (by dsimp only; linarith)]
      exact le_max_of_le_right (by linarith [hNB ((positiveEndCoord q z).1 - 2 * R,
        Int.fract (positiveEndCoord q z).2)])
  have hM'c := ω.continuousOn_floerConformalJetCoeff isWeight_cylindricalWeight
    (J := fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
    (Ks := fun z y ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ 2 * R)
      (Complex.equivRealProdCLM.symm z) y 1)
    (Kt := fun z y ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ 2 * R)
      (Complex.equivRealProdCLM.symm z) y Complex.I)
    (u := preglueEnd q x u v R) (fun z hz ↦ hJ z hz _)
    (fun z hz ↦ contDiffAt_uncurry_pairOfPantsContinuationPerturbation hG hH hGs hHs _ hz _ 1)
    (fun z hz ↦ contDiffAt_uncurry_pairOfPantsContinuationPerturbation hG hH hGs hHs _ hz _
      Complex.I)
    (contDiffOn_preglueEnd (n := 1) hx hxp hu hv hvp (by linarith))
  obtain ⟨hF, hind⟩ := hglue R hR₀ _
    (memLp_top_of_bound (hM'c.aestronglyMeasurable
      isOpen_thricePuncturedSphereReal.measurableSet) _ hM'B) hM'B
    ((ae_restrict_mem isOpen_thricePuncturedSphereReal.measurableSet).mono fun z hz hzR ↦ by
      rw [ω.floerConformalJetCoeff_pairOfPantsContinuationPerturbation_preglueEnd_eq hGH
        (by linarith) hux hvx hRT hz (by linarith), sub_self, norm_zero]
      exact hδ.le)
    (.of_forall fun ζ hζR ↦ by
      rw [hchart R hRT (by linarith), sub_self, norm_zero]
      exact hδ.le)
  rw [index_jetOperator_comp_comp hRot hRot' hFv hGG' hG'G] at hind
  simp only [floerConformalSobolevOperator_def, floerSobolevOperator_def]
  exact ⟨hF, hind⟩

end TauCeti.SymplecticForm
