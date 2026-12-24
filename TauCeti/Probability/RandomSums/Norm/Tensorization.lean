/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.Norm
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Function.Lp.MixedNorm.Interchange
import TauCeti.MeasureTheory.Function.LpSeminorm.Const

/-!
# Tensorization of affine moment estimates

Let `ν` be a σ-finite law on a normed field `𝕜`, let `E` be a normed space over `𝕜`, let `c : 𝕜`
and let `0 < p ≤ q ≤ ∞`. Suppose that the affine estimate in one random variable

`‖x + (c z) y‖_{L^q(ν)} ≤ ‖x + z y‖_{Lᵖ(ν)}`  for all `x, y ∈ E`

holds. Then the same estimate holds for affine functions of finitely many independent variables
of law `ν`: for every vector `a` and every finite family `x`,

`‖a + ∑ᵢ (c zᵢ) xᵢ‖_{L^q(ν^ι)} ≤ ‖a + ∑ᵢ zᵢ xᵢ‖_{Lᵖ(ν^ι)}`

(`TauCeti.eLpNorm_add_sum_mul_smul_pi_le_of_forall`). For `a = 0` this compares the moments of
the random sums `∑ᵢ zᵢ xᵢ` themselves: `‖c‖ ‖∑ᵢ zᵢ xᵢ‖_q ≤ ‖∑ᵢ zᵢ xᵢ‖_p`
(`MeasureTheory.Measure.eNorm_mul_lawNorm_le_of_forall`).

For uniform phases on the unit circle and `c = √(p/q)` the hypothesis is Janson's affine phase
estimate, and the conclusion bounds the `q`-th moment of a phase sum by `√(q/p)` times its
`p`-th moment. For real signs, `1 ≤ p ≤ q` and `0 ≤ c ≤ 1` with `c ^ 2 (q - 1) ≤ p - 1`, the
hypothesis is Bonami's two-point inequality, stated in Tau Ceti as
`TauCeti.twoPointMoment_smul_le_iff`.

The proof is by induction on the number of variables. Write the affine function of `n + 1`
variables as `F (w, z') = G z' + w y` with `G` affine in the `n` variables `z'`. Apply the
hypothesis in the variable `w` for each fixed `z'`, then interchange the two integrations by
Minkowski's inequality for mixed norms (`TauCeti.eLpNorm_eLpNorm_swap_le`), which needs only
`p ≤ q` and so also covers exponents below one. For each fixed `w` the function
`z' ↦ G z' + w y` is again affine in `z'`, with constant term shifted by `w y`, so the induction
hypothesis applies.

## Main results

* `TauCeti.eLpNorm_add_sum_mul_smul_pi_le_of_forall`: the affine estimate in one variable implies
  the affine estimate in finitely many independent variables.
* `MeasureTheory.Measure.eNorm_mul_lawNorm_le_of_forall`: the corresponding comparison of the
  random norms `lawNorm`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Corollary 6.6.4 and Theorem 6.6.5, pp. 50–51, and the proof of
  Theorem 6.2.3, pp. 19–21.
* S. Janson, *On hypercontractivity for multipliers on orthogonal polynomials*, Ark. Mat. 21
  (1983), 97–110.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {𝕜 : Type*} [NormedField 𝕜] [MeasurableSpace 𝕜] [OpensMeasurableSpace 𝕜]
  [SecondCountableTopology 𝕜] {ν : Measure 𝕜} [SigmaFinite ν]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {p q : ℝ≥0∞} {c : 𝕜}

/-- The induction step behind `TauCeti.eLpNorm_add_sum_mul_smul_pi_le_of_forall`: the estimate
for affine functions of `n` variables gives it for `n + 1` variables. -/
private theorem eLpNorm_add_sum_mul_smul_pi_fin_succ_le {n : ℕ} (hpq : p ≤ q)
    (hc : ∀ x y : E, eLpNorm (fun z : 𝕜 ↦ x + (c * z) • y) q ν ≤
      eLpNorm (fun z : 𝕜 ↦ x + z • y) p ν)
    (ih : ∀ (a : E) (x : Fin n → E),
      eLpNorm (fun z : Fin n → 𝕜 ↦ a + ∑ i, (c * z i) • x i) q (Measure.pi fun _ ↦ ν) ≤
        eLpNorm (fun z : Fin n → 𝕜 ↦ a + ∑ i, z i • x i) p (Measure.pi fun _ ↦ ν))
    (a : E) (x : Fin (n + 1) → E) :
    eLpNorm (fun z : Fin (n + 1) → 𝕜 ↦ a + ∑ i, (c * z i) • x i) q (Measure.pi fun _ ↦ ν) ≤
      eLpNorm (fun z : Fin (n + 1) → 𝕜 ↦ a + ∑ i, z i • x i) p (Measure.pi fun _ ↦ ν) := by
  set π : Measure (Fin n → 𝕜) := Measure.pi fun _ ↦ ν
  -- Split off the variable `w = z 0`; the remaining variables are `z' = Fin.tail z`.
  have he := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ν) 0
  -- `D` and `U` are the dilated and undilated affine functions of `(w, z')`, and `H` is the
  -- function whose sections in `w` the hypothesis compares with those of `D`.
  set D : 𝕜 × (Fin n → 𝕜) → E := fun v ↦ (a + ∑ i, (c * v.2 i) • x i.succ) + (c * v.1) • x 0
  set H : 𝕜 × (Fin n → 𝕜) → E := fun v ↦ (a + ∑ i, (c * v.2 i) • x i.succ) + v.1 • x 0
  set U : 𝕜 × (Fin n → 𝕜) → E := fun v ↦ (a + v.1 • x 0) + ∑ i, v.2 i • x i.succ
  have hDm : AEStronglyMeasurable D (ν.prod π) := (by fun_prop : Continuous D).aestronglyMeasurable
  have hHm : AEStronglyMeasurable H (ν.prod π) := (by fun_prop : Continuous H).aestronglyMeasurable
  have hUm : AEStronglyMeasurable U (ν.prod π) := (by fun_prop : Continuous U).aestronglyMeasurable
  have hD : (fun z : Fin (n + 1) → 𝕜 ↦ a + ∑ i, (c * z i) • x i) =
      D ∘ MeasurableEquiv.piFinSuccAbove (fun _ ↦ 𝕜) 0 := by
    ext z
    simp [D, MeasurableEquiv.piFinSuccAbove, Fin.sum_univ_succ, Fin.tail, add_comm,
      add_left_comm]
  have hU : (fun z : Fin (n + 1) → 𝕜 ↦ a + ∑ i, z i • x i) =
      U ∘ MeasurableEquiv.piFinSuccAbove (fun _ ↦ 𝕜) 0 := by
    ext z
    simp [U, MeasurableEquiv.piFinSuccAbove, Fin.sum_univ_succ, Fin.tail, add_assoc]
  rw [hD, hU, eLpNorm_comp_measurePreserving hDm he, eLpNorm_comp_measurePreserving hUm he,
    eLpNorm_prod_eq_eLpNorm_eLpNorm_left hDm, eLpNorm_prod_eq_eLpNorm_eLpNorm hUm]
  calc eLpNorm (fun z' ↦ eLpNorm (fun w ↦ D (w, z')) q ν) q π
      ≤ eLpNorm (fun z' ↦ eLpNorm (fun w ↦ H (w, z')) p ν) q π := by
        -- The one-variable hypothesis, for each fixed `z'`.
        refine eLpNorm_mono_eNorm hDm.eLpNorm_prod_left fun z' ↦ ?_
        simpa only [eNorm_eq_self, D, H] using hc _ (x 0)
    _ ≤ eLpNorm (fun w ↦ eLpNorm (fun z' ↦ H (w, z')) q π) p ν :=
        eLpNorm_eLpNorm_swap_le hHm hpq
    _ ≤ eLpNorm (fun w ↦ eLpNorm (fun z' ↦ U (w, z')) p π) p ν := by
        -- The induction hypothesis, for each fixed `w`, with constant term `a + w • x 0`.
        refine eLpNorm_mono_eNorm hHm.eLpNorm_prod_right fun w ↦ ?_
        have hH : (fun z' : Fin n → 𝕜 ↦ H (w, z')) =
            fun z' ↦ (a + w • x 0) + ∑ i, (c * z' i) • x i.succ := by
          ext z'
          simp only [H]
          abel
        simpa only [eNorm_eq_self, hH, U, Function.comp_apply] using
          ih (a + w • x 0) (x ∘ Fin.succ)

/-- `TauCeti.eLpNorm_add_sum_mul_smul_pi_le_of_forall` for the index types `Fin n`. -/
private theorem eLpNorm_add_sum_mul_smul_pi_fin_le (hp : p ≠ 0) (hpq : p ≤ q)
    (hc : ∀ x y : E, eLpNorm (fun z : 𝕜 ↦ x + (c * z) • y) q ν ≤
      eLpNorm (fun z : 𝕜 ↦ x + z • y) p ν) :
    ∀ (n : ℕ) (a : E) (x : Fin n → E),
      eLpNorm (fun z : Fin n → 𝕜 ↦ a + ∑ i, (c * z i) • x i) q (Measure.pi fun _ ↦ ν) ≤
        eLpNorm (fun z : Fin n → 𝕜 ↦ a + ∑ i, z i • x i) p (Measure.pi fun _ ↦ ν)
  | 0, a, x => by
    -- With no variables both sides are the norm of the constant `a`.
    have hq : q ≠ 0 := ((pos_iff_ne_zero.2 hp).trans_le hpq).ne'
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    rw [Measure.pi_of_empty, eLpNorm_const_of_isProbabilityMeasure _ hq,
      eLpNorm_const_of_isProbabilityMeasure _ hp]
  | n + 1, a, x =>
    eLpNorm_add_sum_mul_smul_pi_fin_succ_le hpq hc (eLpNorm_add_sum_mul_smul_pi_fin_le hp hpq hc n)
      a x

/-- **Tensorization of affine moment estimates.** Let `ν` be a σ-finite law on `𝕜`,
`0 < p ≤ q` and `c : 𝕜`. If `‖x + (c z) y‖_{L^q(ν)} ≤ ‖x + z y‖_{Lᵖ(ν)}` for all vectors `x` and
`y`, then for every vector `a` and finite family `x`, the affine function `a + ∑ᵢ (c zᵢ) xᵢ` of
independent variables `zᵢ` of law `ν` has `L^q` norm at most the `Lᵖ` norm of `a + ∑ᵢ zᵢ xᵢ`. -/
theorem eLpNorm_add_sum_mul_smul_pi_le_of_forall {ι : Type*} [Fintype ι] (hp : p ≠ 0)
    (hpq : p ≤ q)
    (hc : ∀ x y : E, eLpNorm (fun z : 𝕜 ↦ x + (c * z) • y) q ν ≤
      eLpNorm (fun z : 𝕜 ↦ x + z • y) p ν)
    (a : E) (x : ι → E) :
    eLpNorm (fun z : ι → 𝕜 ↦ a + ∑ i, (c * z i) • x i) q (Measure.pi fun _ ↦ ν) ≤
      eLpNorm (fun z : ι → 𝕜 ↦ a + ∑ i, z i • x i) p (Measure.pi fun _ ↦ ν) := by
  -- Relabel the coordinates by `Fin n`.
  set e := (Fintype.equivFin ι).symm
  have he := measurePreserving_pi_comp_equiv (fun _ : ι ↦ ν) e
  have key (b : 𝕜) (r : ℝ≥0∞) :
      eLpNorm (fun z : ι → 𝕜 ↦ a + ∑ i, (b * z i) • x i) r (Measure.pi fun _ ↦ ν) =
        eLpNorm (fun z : Fin (Fintype.card ι) → 𝕜 ↦ a + ∑ i, (b * z i) • x (e i)) r
          (Measure.pi fun _ ↦ ν) := by
    have hm : AEStronglyMeasurable (fun z : Fin (Fintype.card ι) → 𝕜 ↦
        a + ∑ i, (b * z i) • x (e i)) (Measure.pi fun _ ↦ ν) := by
      refine Continuous.aestronglyMeasurable ?_
      fun_prop
    rw [← eLpNorm_comp_measurePreserving hm he]
    congr 1
    ext z
    exact (congrArg (a + ·) (e.sum_comp fun i ↦ (b * z i) • x i)).symm
  have h1 := key 1 p
  simp only [one_mul] at h1
  rw [key c q, h1]
  simpa only [one_mul, Function.comp_apply] using
    eLpNorm_add_sum_mul_smul_pi_fin_le hp hpq hc _ a (x ∘ e)

end TauCeti

namespace MeasureTheory.Measure

variable {𝕜 : Type*} [NormedField 𝕜] [MeasurableSpace 𝕜] [OpensMeasurableSpace 𝕜]
  [SecondCountableTopology 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {ι : Type*} [Fintype ι] {p q : ℝ≥0∞} {c : 𝕜}

/-- **Moment comparison from an affine estimate.** Let `ν` be a σ-finite law on `𝕜`, `0 < p ≤ q`
and `c : 𝕜`. If `‖x + (c z) y‖_{L^q(ν)} ≤ ‖x + z y‖_{Lᵖ(ν)}` for all vectors `x` and `y`, then
every finite family satisfies `‖c‖ ‖∑ᵢ zᵢ xᵢ‖_q ≤ ‖∑ᵢ zᵢ xᵢ‖_p` for independent coefficients `zᵢ`
of law `ν`. -/
theorem eNorm_mul_lawNorm_le_of_forall (ν : Measure 𝕜) [SigmaFinite ν] (hp : p ≠ 0)
    (hpq : p ≤ q)
    (hc : ∀ x y : E, eLpNorm (fun z : 𝕜 ↦ x + (c * z) • y) q ν ≤
      eLpNorm (fun z : 𝕜 ↦ x + z • y) p ν)
    (x : ι → E) :
    ‖c‖ₑ * lawNorm ν q x ≤ lawNorm ν p x := by
  rw [← lawNorm_smul, lawNorm_def, lawNorm_def]
  simpa only [zero_add, Pi.smul_apply, mul_comm c, mul_smul] using
    TauCeti.eLpNorm_add_sum_mul_smul_pi_le_of_forall hp hpq hc 0 x

end MeasureTheory.Measure
