/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.Norm
import TauCeti.Topology.Algebra.Module.Multiaffine
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Function.Lp.MixedNorm.Interchange
import TauCeti.MeasureTheory.Function.LpSeminorm.Const

/-!
# Tensorization of multiaffine moment estimates

Let `ν i` be σ-finite laws on a normed field `𝕜`, let `E` be a normed space over `𝕜`, let
`c i : 𝕜` and let `0 < p ≤ q ≤ ∞`. Suppose that each coordinate satisfies the affine estimate

`‖x + (cᵢ z) y‖_{L^q(νᵢ)} ≤ ‖x + z y‖_{Lᵖ(νᵢ)}`  for all `x, y ∈ E`

Then simultaneous coordinate dilation is contractive on every separately affine function
of finitely many independent variables with laws `ν i`
(`TauCeti.eLpNorm_multiaffine_pi_le_of_forall`). Separate affineness means each coordinate
section has the form `a + z • b`, with coefficients allowed to depend on the other coordinates.
Continuity follows automatically. In particular, for every vector `a` and finite family `x`,

`‖a + ∑ᵢ (cᵢ zᵢ) xᵢ‖_{L^q(∏ᵢ νᵢ)} ≤ ‖a + ∑ᵢ zᵢ xᵢ‖_{Lᵖ(∏ᵢ νᵢ)}`

(`TauCeti.eLpNorm_add_sum_mul_smul_pi_le_of_forall`). For `a = 0`, a common law `ν` and a common
dilation `c`, this compares the moments of the random sums `∑ᵢ zᵢ xᵢ` themselves:
`‖c‖ ‖∑ᵢ zᵢ xᵢ‖_q ≤ ‖∑ᵢ zᵢ xᵢ‖_p`
(`MeasureTheory.Measure.eNorm_mul_lawNorm_le_of_forall`).

For uniform phases on the unit circle and `c i = √(p/q)` the hypothesis is Janson's affine phase
estimate, and the conclusion bounds the `q`-th moment of a phase sum by `√(q/p)` times its
`p`-th moment. For real signs, `1 ≤ p ≤ q` and `0 ≤ c i ≤ 1` with `(c i) ^ 2 (q - 1) ≤ p - 1`, the
hypothesis is Bonami's two-point inequality, stated in Tau Ceti as
`TauCeti.twoPointMoment_smul_le_iff`.

The proof splits off one coordinate, applies its affine estimate, and interchanges mixed norms
by Minkowski's inequality (`TauCeti.eLpNorm_eLpNorm_swap_le`). The remaining sections are again
separately affine, so induction applies. Only `p ≤ q` is needed for the interchange; this also
covers exponents below one. No completeness or moment assumption on the coefficient law is needed.

## Main results

* `TauCeti.eLpNorm_multiaffine_pi_le_of_forall`: tensorization for separately affine functions.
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
  [SecondCountableTopology 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {p q : ℝ≥0∞}

/-- The multiaffine induction step splits off the first coordinate and interchanges mixed norms. -/
private theorem eLpNorm_multiaffine_fin_succ_le {n : ℕ}
    {ν : Fin (n + 1) → Measure 𝕜} [∀ i, SigmaFinite (ν i)] {c : Fin (n + 1) → 𝕜}
    (hpq : p ≤ q)
    (hc : ∀ i (x y : E), eLpNorm (fun z : 𝕜 ↦ x + (c i * z) • y) q (ν i) ≤
      eLpNorm (fun z : 𝕜 ↦ x + z • y) p (ν i))
    (ih : ∀ (f : (Fin n → 𝕜) → E),
      (∀ i z, ∃ a b : E, ∀ t, f (Function.update z i t) = a + t • b) →
      eLpNorm (fun z ↦ f (fun i ↦ c i.succ * z i)) q (Measure.pi fun i ↦ ν i.succ) ≤
        eLpNorm f p (Measure.pi fun i ↦ ν i.succ))
    (f : (Fin (n + 1) → 𝕜) → E)
    (hf : ∀ i z, ∃ a b : E, ∀ t, f (Function.update z i t) = a + t • b) :
    eLpNorm (fun z ↦ f (fun i ↦ c i * z i)) q (Measure.pi ν) ≤
      eLpNorm f p (Measure.pi ν) := by
  let π : Measure (Fin n → 𝕜) := Measure.pi fun i ↦ ν i.succ
  let D : 𝕜 × (Fin n → 𝕜) → E := fun v ↦ f (Fin.cons (c 0 * v.1) (fun i ↦ c i.succ * v.2 i))
  let H : 𝕜 × (Fin n → 𝕜) → E := fun v ↦ f (Fin.cons v.1 (fun i ↦ c i.succ * v.2 i))
  let U : 𝕜 × (Fin n → 𝕜) → E := fun v ↦ f (Fin.cons v.1 v.2)
  have hfc := continuous_of_forall_update_eq_add_smul hf
  have hDm : AEStronglyMeasurable D ((ν 0).prod π) :=
    (hfc.comp (by fun_prop)).aestronglyMeasurable
  have hHm : AEStronglyMeasurable H ((ν 0).prod π) :=
    (hfc.comp (by fun_prop)).aestronglyMeasurable
  have hUm : AEStronglyMeasurable U ((ν 0).prod π) :=
    (hfc.comp (by fun_prop)).aestronglyMeasurable
  have he := Measure.measurePreserving_finCons_succ ν
  have hcm : AEStronglyMeasurable (fun z : Fin (n + 1) → 𝕜 ↦ f (fun i ↦ c i * z i))
      (Measure.pi ν) := (hfc.comp (by fun_prop)).aestronglyMeasurable
  have hD : (fun z : Fin (n + 1) → 𝕜 ↦ f (fun i ↦ c i * z i)) ∘
      (fun v : 𝕜 × (Fin n → 𝕜) ↦ Fin.cons v.1 v.2) = D := by
    ext v
    exact congrArg f (Fin.cons_self_tail
      (fun i ↦ c i * (Fin.cons v.1 v.2 : Fin (n + 1) → 𝕜) i)).symm
  have hU : f ∘ (fun v : 𝕜 × (Fin n → 𝕜) ↦ Fin.cons v.1 v.2) = U := (rfl)
  rw [← eLpNorm_comp_measurePreserving hcm he,
    ← eLpNorm_comp_measurePreserving hfc.aestronglyMeasurable he, hD, hU,
    eLpNorm_prod_eq_eLpNorm_eLpNorm_left hDm, eLpNorm_prod_eq_eLpNorm_eLpNorm hUm]
  calc _ ≤ eLpNorm (fun z ↦ eLpNorm (fun w ↦ H (w, z)) p (ν 0)) q π := by
          refine eLpNorm_mono_eNorm hDm.eLpNorm_prod_left fun z ↦ ?_
          obtain ⟨a, b, hab⟩ := hf 0 (Fin.cons 0 (fun i ↦ c i.succ * z i))
          simp only [Fin.update_cons_zero] at hab
          simpa only [eNorm_eq_self, D, H, hab] using hc 0 a b
    _ ≤ eLpNorm (fun w ↦ eLpNorm (fun z ↦ H (w, z)) q π) p (ν 0) :=
      eLpNorm_eLpNorm_swap_le hHm hpq
    _ ≤ _ := by
      refine eLpNorm_mono_eNorm hHm.eLpNorm_prod_right fun w ↦ ?_
      apply ih (fun z ↦ f (Fin.cons w z))
      intro i z
      obtain ⟨a, b, hab⟩ := hf i.succ (Fin.cons w z)
      exact ⟨a, b, fun t ↦ by simpa only [Fin.cons_update] using hab t⟩

/-- The finite-dimensional multiaffine tensorization induction. -/
private theorem eLpNorm_multiaffine_fin_le (hp : p ≠ 0) (hpq : p ≤ q) :
    ∀ n (ν : Fin n → Measure 𝕜) [∀ i, SigmaFinite (ν i)] (c : Fin n → 𝕜),
      (∀ i (x y : E), eLpNorm (fun z : 𝕜 ↦ x + (c i * z) • y) q (ν i) ≤
        eLpNorm (fun z : 𝕜 ↦ x + z • y) p (ν i)) →
      ∀ (f : (Fin n → 𝕜) → E),
        (∀ i z, ∃ a b : E, ∀ t, f (Function.update z i t) = a + t • b) →
        eLpNorm (fun z ↦ f (fun i ↦ c i * z i)) q (Measure.pi ν) ≤
          eLpNorm f p (Measure.pi ν) := by
  intro n
  induction n with
  | zero =>
    intro ν _ c _ f _
    have hq : q ≠ 0 := ne_bot_of_le_ne_bot hp hpq
    have hf : f = fun _ ↦ f 0 := funext fun _ ↦ congrArg f (Subsingleton.elim _ _)
    have hd : (fun z : Fin 0 → 𝕜 ↦ f (fun i ↦ c i * z i)) = fun _ ↦ f 0 :=
      funext fun _ ↦ congrArg f (Subsingleton.elim _ _)
    rw [hd, hf, Measure.pi_of_empty, eLpNorm_const_of_isProbabilityMeasure _ hq,
      eLpNorm_const_of_isProbabilityMeasure _ hp]
  | succ n ih =>
    intro ν _ c hc f hf
    exact eLpNorm_multiaffine_fin_succ_le hpq hc
      (ih (fun i ↦ ν i.succ) (fun i ↦ c i.succ) (fun i ↦ hc i.succ)) f hf

/-- **Multiaffine tensorization.** Coordinatewise contractive affine dilations from `Lᵖ(ν i)`
to `L^q(ν i)` on `E` remain contractive on every separately affine function of finitely many
independent coordinates with laws `ν i`. The exponents may be below one, or `q = ∞`. -/
theorem eLpNorm_multiaffine_pi_le_of_forall {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ν : ι → Measure 𝕜} [∀ i, SigmaFinite (ν i)] {c : ι → 𝕜}
    (hp : p ≠ 0) (hpq : p ≤ q)
    (hc : ∀ i (x y : E), eLpNorm (fun z : 𝕜 ↦ x + (c i * z) • y) q (ν i) ≤
      eLpNorm (fun z : 𝕜 ↦ x + z • y) p (ν i))
    (f : (ι → 𝕜) → E)
    (hf : ∀ i z, ∃ a b : E, ∀ t, f (Function.update z i t) = a + t • b) :
    eLpNorm (fun z ↦ f (fun i ↦ c i * z i)) q (Measure.pi ν) ≤
      eLpNorm f p (Measure.pi ν) := by
  let e := (Fintype.equivFin ι).symm
  let g : (Fin (Fintype.card ι) → 𝕜) → E := fun z ↦ f (z ∘ e.symm)
  have hg : ∀ i z, ∃ a b : E, ∀ t, g (Function.update z i t) = a + t • b := by
    intro i z
    obtain ⟨a, b, hab⟩ := hf (e i) (z ∘ e.symm)
    refine ⟨a, b, fun t ↦ ?_⟩
    simpa only [g, Function.update_comp_equiv, Equiv.symm_symm] using hab t
  have he := measurePreserving_pi_comp_equiv (fun j ↦ ν (e j)) e.symm
  simp only [Equiv.apply_symm_apply] at he
  have hfc := continuous_of_forall_update_eq_add_smul hf
  have hcm : AEStronglyMeasurable (fun z : ι → 𝕜 ↦ f (fun i ↦ c i * z i))
      (Measure.pi ν) := (hfc.comp (by fun_prop)).aestronglyMeasurable
  rw [← eLpNorm_comp_measurePreserving hcm he,
    ← eLpNorm_comp_measurePreserving hfc.aestronglyMeasurable he]
  simpa only [g, Function.comp_def, Equiv.apply_symm_apply] using
    eLpNorm_multiaffine_fin_le hp hpq _ (fun j ↦ ν (e j)) (fun j ↦ c (e j))
      (fun j ↦ hc (e j)) g hg

/-- **Tensorization of affine moment estimates.** Let `ν i` be σ-finite laws on `𝕜`,
`0 < p ≤ q` and `c i : 𝕜`. If `‖x + (cᵢ z) y‖_{L^q(νᵢ)} ≤ ‖x + z y‖_{Lᵖ(νᵢ)}` for every `i`
and all vectors `x` and `y`, then for every vector `a` and finite family `x`, the affine function
`a + ∑ᵢ (cᵢ zᵢ) xᵢ` of independent variables `zᵢ` with laws `ν i` has `L^q` norm at most the
`Lᵖ` norm of `a + ∑ᵢ zᵢ xᵢ`. -/
theorem eLpNorm_add_sum_mul_smul_pi_le_of_forall {ι : Type*} [Fintype ι]
    {ν : ι → Measure 𝕜} [∀ i, SigmaFinite (ν i)] {c : ι → 𝕜} (hp : p ≠ 0) (hpq : p ≤ q)
    (hc : ∀ i (x y : E), eLpNorm (fun z : 𝕜 ↦ x + (c i * z) • y) q (ν i) ≤
      eLpNorm (fun z : 𝕜 ↦ x + z • y) p (ν i))
    (a : E) (x : ι → E) :
    eLpNorm (fun z : ι → 𝕜 ↦ a + ∑ i, (c i * z i) • x i) q (Measure.pi ν) ≤
      eLpNorm (fun z : ι → 𝕜 ↦ a + ∑ i, z i • x i) p (Measure.pi ν) := by
  classical
  apply eLpNorm_multiaffine_pi_le_of_forall hp hpq hc
    (fun z : ι → 𝕜 ↦ a + ∑ i, z i • x i)
  intro i z
  refine ⟨a + ∑ j ∈ Finset.univ.erase i, z j • x j, x i, fun t ↦ ?_⟩
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), Function.update_self, ← add_assoc]
  congr 2
  exact Finset.sum_congr rfl fun j hj ↦ by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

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
    TauCeti.eLpNorm_add_sum_mul_smul_pi_le_of_forall hp hpq (fun _ ↦ hc) 0 x

end MeasureTheory.Measure
