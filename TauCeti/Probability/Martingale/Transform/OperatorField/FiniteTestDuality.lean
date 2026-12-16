/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Transform.OperatorField.Adjoint
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp
import TauCeti.MeasureTheory.Function.Lp.BochnerDual
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.StronglyMeasurable.OperatorField
import TauCeti.Probability.Martingale.Convergence.Generated

/-!
# Duality of martingale transforms on finite tests

Let `ℱ` be a filtration indexed by `ℤ` on whose levels the measure is σ-finite, and let
`z : Ω → E →L[ℝ] Y` and `v : ℤ → Ω → E →L[ℝ] Y` be coefficient fields whose orbits are measurable
for the tail σ-algebra `⨅ j, ℱ j` and predictable, respectively, with essential bounds
`‖z ω x‖ ≤ C ‖x‖` and `‖v j ω x‖ ≤ C_j ‖x‖` tested on each vector separately. A *finite test* on a
window `[a, b]` is a martingale on a cover (`TauCeti.MartingaleOnCover`) that is constant up to
time `a` and from time `b` on; its martingale transform (`TauCeti.martingaleTransform`) is
`T g = z (g a) + ∑_{a < j ≤ b} v j (g j - g (j - 1))`. Let `T*` be the transform of dual-valued
martingales with the pointwise adjoint coefficients `ℓ ↦ ℓ ∘ z` and `ℓ ↦ ℓ ∘ v j`, and let
`1 < p < ∞` with conjugate exponent `q`.

* `TauCeti.MartingaleOnCover.eLpNorm_martingaleTransform_le_of_adjoint_finiteTest_bound`: a bound
  `‖T* g‖_q ≤ C ‖g b‖_q` on dual-valued finite tests gives `‖T f‖_p ≤ C ‖f b‖_p` on finite tests,
  under the hypotheses above alone.
* `TauCeti.MartingaleOnCover.eLpNorm_martingaleTransform_adjoint_le_of_finiteTest_bound`: the
  converse, when in addition the orbits of `ℓ ↦ ℓ ∘ z` are measurable at the starting time of the
  dual test and those of `ℓ ↦ ℓ ∘ v j` at time `j - 1` in its window. Their essential bounds follow
  from those of `z` and `v j`
  (`MeasureTheory.AEStronglyMeasurable.ae_norm_le_of_forall_norm_apply_le`).
* `TauCeti.enorm_integral_le_of_forall_finiteTest`: the closure step of both proofs. If pairing a
  fixed `w ∈ Lˢ`, measurable at one level, with the terminal values of finite tests is bounded by
  `M` times their `Lʳ` norm, `1 < r < ∞`, then so is pairing it with every integrable `u ∈ Lʳ`.

## Implementation notes

The bounds of `TauCeti.eLpNorm_martingaleTransform_le_of_adjoint_bound` and
`TauCeti.eLpNorm_martingaleTransform_adjoint_le_of_bound` need the bound for every martingale on
the window, which finite tests do not supply: the initial coefficient is only tested on
tail-measurable initial values. Instead, the output is normed by simple functions, the test
function is conditioned onto the terminal level, and that conditional expectation is approximated
in `Lʳ` by terminal values of finite tests
(`MeasureTheory.MemLp.exists_martingaleOnCover_eLpNorm_sub_lt`), whose pairing with the output is
computed by the adjoint pairing on a common window
(`TauCeti.integral_martingaleTransform_adjoint_pairing_of_finite`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §3.5, Proposition 3.5.5 and the proof of Theorem 3.5.4.
-/

public section

open MeasureTheory Finset
open scoped ENNReal NNReal

namespace TauCeti

variable {Ω E Y : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {ℱ : Filtration ℤ m} [SigmaFiniteFiltration μ ℱ]
  {z : Ω → E →L[ℝ] Y} {v : ℤ → Ω → E →L[ℝ] Y} {a b : ℤ} {f : ℤ → Ω → E}

omit [CompleteSpace E] in
/-- **Finite tests norm the integrable functions in `Lʳ`.** Let `B` be a continuous bilinear
pairing and `1 < r < ∞` with conjugate exponent `s`, and let `w ∈ Lˢ` be measurable at the level
`n`. If pairing `w` against the terminal values of all `W`-valued finite tests in `Lʳ` is bounded
by `M` times their `Lʳ` norm, then the same holds for every integrable `u ∈ Lʳ`. The conditional
expectation of `u` onto the level `n` has the same pairing, and it is approximated in `Lʳ` by
terminal values of finite tests (`MeasureTheory.MemLp.exists_martingaleOnCover_eLpNorm_sub_lt`). -/
theorem enorm_integral_le_of_forall_finiteTest {W V : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [CompleteSpace W] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : W →L[ℝ] V →L[ℝ] ℝ) {r s : ℝ≥0∞} [r.HolderConjugate s] (hr : 1 < r) (hr_top : r ≠ ∞)
    {w : Ω → V} {n : ℤ} (hw : StronglyMeasurable[ℱ n] w) (hws : MemLp w s μ) {M : ℝ≥0∞}
    (hM_top : M ≠ ∞)
    (hM : ∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃G : ℤ → Ω → W⦄, MartingaleOnCover G ℱ μ →
      (∀ j ≤ a, G j = G a) → (∀ j, b ≤ j → G j = G b) → MemLp (G b) r μ →
      ‖∫ ω, B (G b ω) (w ω) ∂μ‖ₑ ≤ M * eLpNorm (G b) r μ)
    {u : Ω → W} (hu : Integrable u μ) (hur : MemLp u r μ) :
    ‖∫ ω, B (u ω) (w ω) ∂μ‖ₑ ≤ M * eLpNorm u r μ := by
  set e := μ[u | ℱ n]
  have hint {h : Ω → W} (hh : MemLp h r μ) : Integrable (fun ω ↦ B (h ω) (w ω)) μ :=
    (B.comp_memLp' hh).integrable_apply hws
  have hHolder (h : Ω → W) :
      ‖∫ ω, B (h ω) (w ω) ∂μ‖ₑ ≤ ‖B‖ₑ * eLpNorm h r μ * eLpNorm w s μ :=
    enorm_integral_clm_apply_le.trans (mul_le_mul' B.eLpNorm_comp_le le_rfl)
  have he : MemLp e r μ := hur.condExp hr.le
  -- The pairing only sees the conditional expectation of `u` onto the level of `w`.
  have hue : ∫ ω, B (u ω) (w ω) ∂μ = ∫ ω, B (e ω) (w ω) ∂μ := by
    have h0 := MeasureTheory.integral_bilin_sub_condExp B.flip (ℱ.le n) hw.aestronglyMeasurable hu
    simp only [ContinuousLinearMap.flip_apply, map_sub] at h0
    rwa [integral_sub (hint hur) (hint he), sub_eq_zero] at h0
  have hem : AEStronglyMeasurable[⨆ j, ℱ j] e μ :=
    (stronglyMeasurable_condExp.mono (le_iSup ℱ n)).aestronglyMeasurable
  rw [hue]
  suffices h : ‖∫ ω, B (e ω) (w ω) ∂μ‖ₑ ≤ M * eLpNorm e r μ from
    h.trans (by gcongr; exact eLpNorm_condExp_le_eLpNorm u hr.le)
  have hD : M + ‖B‖ₑ * eLpNorm w s μ ≠ ∞ :=
    ENNReal.add_ne_top.2 ⟨hM_top, ENNReal.mul_ne_top eNorm_ne_top hws.eLpNorm_ne_top⟩
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨δ, hδ, hδD⟩ := ENNReal.exists_pos_mul_lt hD (b := ε) (by exact_mod_cast hε.ne')
  obtain ⟨a, b, hab, G, hG, hGa, hGb, hGr, hGe⟩ :=
    he.exists_martingaleOnCover_eLpNorm_sub_lt hr hr_top hem hδ
  have hsplit : ∫ ω, B (e ω) (w ω) ∂μ =
      ∫ ω, B (G b ω) (w ω) ∂μ + ∫ ω, B ((e - G b) ω) (w ω) ∂μ := by
    rw [← integral_add (hint hGr) (hint (he.sub hGr))]
    congr 1 with ω
    simp
  calc ‖∫ ω, B (e ω) (w ω) ∂μ‖ₑ
      ≤ M * eLpNorm (G b) r μ + ‖B‖ₑ * eLpNorm (e - G b) r μ * eLpNorm w s μ := by
        rw [hsplit]
        exact (eNorm_add_le _ _).trans (add_le_add (hM hab hG hGa hGb hGr) (hHolder _))
    _ ≤ M * (eLpNorm e r μ + δ) + ‖B‖ₑ * δ * eLpNorm w s μ := by
        -- The approximation error `‖e - G b‖_r` is at most `δ` (`hGe`).
        gcongr
        calc eLpNorm (G b) r μ = eLpNorm (e - (e - G b)) r μ := by rw [sub_sub_cancel]
          _ ≤ eLpNorm e r μ + eLpNorm (e - G b) r μ := eLpNorm_sub_le hr.le
          _ ≤ _ := by gcongr
    _ = M * eLpNorm e r μ + δ * (M + ‖B‖ₑ * eLpNorm w s μ) := by ring
    _ ≤ M * eLpNorm e r μ + ε := by gcongr

/-- **Primal bounds from adjoint bounds on finite tests.** Let `1 < p < ∞`, let `q` be the
conjugate exponent, let the orbits of `z` be measurable for the tail σ-algebra and those of each
`v j` at time `j - 1`, all with essential bounds. If the transform with the pointwise adjoint
coefficients `ℓ ↦ ℓ ∘ z` and `ℓ ↦ ℓ ∘ v j` satisfies `‖T* g‖_q ≤ C ‖g b‖_q` on every
dual-valued finite test `g` on a window `[a, b]`, then the transform of every finite test `f` on a
window `[a, b]` with `f b ∈ Lᵖ` satisfies `‖T f‖_p ≤ C ‖f b‖_p`.

Unlike `TauCeti.eLpNorm_martingaleTransform_le_of_adjoint_bound`, only finite tests are used on
either side. -/
theorem MartingaleOnCover.eLpNorm_martingaleTransform_le_of_adjoint_finiteTest_bound
    {p q : ℝ≥0∞} [p.HolderConjugate q] (hq : 1 < q) (hq_top : q ≠ ∞) {C : ℝ≥0}
    (hz : ∀ x, StronglyMeasurable[⨅ j, ℱ j] fun ω ↦ z ω x)
    (hzC : ∃ C, ∀ x, ∀ᵐ ω ∂μ, ‖z ω x‖ ≤ C * ‖x‖)
    (hv : ∀ j x, StronglyMeasurable[ℱ (j - 1)] fun ω ↦ v j ω x)
    (hvC : ∀ j, ∃ C, ∀ x, ∀ᵐ ω ∂μ, ‖v j ω x‖ ≤ C * ‖x‖)
    (hC : ∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃g : ℤ → Ω → StrongDual ℝ Y⦄, MartingaleOnCover g ℱ μ →
      (∀ j ≤ a, g j = g a) → (∀ j, b ≤ j → g j = g b) → MemLp (g b) q μ →
      eLpNorm (martingaleTransform (fun ω ↦ ContinuousLinearMap.precomp ℝ (z ω))
        (fun j ω ↦ ContinuousLinearMap.precomp ℝ (v j ω)) a g b) q μ ≤ C * eLpNorm (g b) q μ)
    (hf : MartingaleOnCover f ℱ μ) (hab : a ≤ b) (ha : ∀ j ≤ a, f j =ᵐ[μ] f a)
    (hb : ∀ j, b ≤ j → f j =ᵐ[μ] f b) (hfb : MemLp (f b) p μ) :
    eLpNorm (martingaleTransform z v a f b) p μ ≤ C * eLpNorm (f b) p μ := by
  have : SigmaFinite μ := SigmaFinite.of_trim (ℱ.le a)
  have hp := ENNReal.HolderConjugate.one_le p q
  have hm := stronglyMeasurable_martingaleTransform (fun j _ ↦ hf.stronglyAdapted j) hab
    (fun x ↦ (hz x).mono (iInf_le _ a)) (fun j _ x ↦ (hv j x).mono (ℱ.mono (by omega)))
  have hT := memLp_martingaleTransform (hf.memLp_of_le hab hp hfb)
    (fun j hj ↦ hf.memLp_of_le (mem_Ioc.1 hj).2 hp hfb)
    (fun x ↦ ((hz x).mono ((iInf_le _ 0).trans (ℱ.le 0))).aestronglyMeasurable) hzC
    (fun j _ x ↦ ((hv j x).mono (ℱ.le _)).aestronglyMeasurable) fun j _ ↦ hvC j
  refine (hm.mono (ℱ.le b)).aestronglyMeasurable.eLpNorm_le_of_forall_enorm_integral_apply_le
    (𝕜 := ℝ) (Y := ⊤) (q' := q) (fun y r hr ↦ ?_) fun u _ hu ↦ ?_
  · obtain ⟨l, hl, hly⟩ := exists_dual_vector'' ℝ y
    exact ⟨l, Submodule.mem_top, hl, by simpa [hly] using hr⟩
  have huq : MemLp u q μ := (u.memLp_iff_integrable hq_top).2 hu
  -- Each dual finite test pairs with the transform through the adjoint transform.
  refine enorm_integral_le_of_forall_finiteTest (ContinuousLinearMap.id ℝ (StrongDual ℝ Y))
    hq hq_top hm hT (ENNReal.mul_ne_top ENNReal.coe_ne_top hfb.eLpNorm_ne_top)
    (fun a' b' hab' g hg hga hgb hgq ↦ ?_) hu huq
  simp only [ContinuousLinearMap.id_apply]
  rw [integral_martingaleTransform_adjoint_pairing_of_finite hz hzC hv hvC hf hab ha hb hfb hg
    (fun j hj ↦ .of_forall fun ω ↦ by rw [hga j hj])
    (fun j hj ↦ .of_forall fun ω ↦ by rw [hgb j hj]) hgq]
  calc _ ≤ eLpNorm (martingaleTransform (fun ω ↦ ContinuousLinearMap.precomp ℝ (z ω))
        (fun j ω ↦ ContinuousLinearMap.precomp ℝ (v j ω)) a' g b') q μ * eLpNorm (f b) p μ :=
        enorm_integral_clm_apply_le
    _ ≤ C * eLpNorm (g b') q μ * eLpNorm (f b) p μ := by
        gcongr
        exact hC hab' hg hga hgb hgq
    _ = _ := by ring

omit [CompleteSpace E] [SigmaFiniteFiltration μ ℱ] in
/-- Essential bounds of a coefficient field pass to its pointwise adjoint `ℓ ↦ ℓ ∘ z` once the
orbits of the adjoint are almost everywhere strongly measurable
(`MeasureTheory.AEStronglyMeasurable.ae_norm_le_of_forall_norm_apply_le`). -/
private theorem exists_ae_norm_comp_le {z : Ω → E →L[ℝ] Y}
    (hzC : ∃ C, ∀ x, ∀ᵐ ω ∂μ, ‖z ω x‖ ≤ C * ‖x‖)
    (hz' : ∀ l : StrongDual ℝ Y, AEStronglyMeasurable (fun ω ↦ l.comp (z ω)) μ) :
    ∃ C, ∀ l : StrongDual ℝ Y, ∀ᵐ ω ∂μ, ‖l.comp (z ω)‖ ≤ C * ‖l‖ := by
  obtain ⟨C, hC⟩ := hzC
  refine ⟨max C 0, fun l ↦ (hz' l).ae_norm_le_of_forall_norm_apply_le (by positivity)
    fun x ↦ ?_⟩
  filter_upwards [hC x] with ω hω
  calc ‖l (z ω x)‖ ≤ ‖l‖ * ‖z ω x‖ := l.le_opNorm _
    _ ≤ ‖l‖ * (max C 0 * ‖x‖) := by gcongr; exact hω.trans (by gcongr; exact le_max_left _ _)
    _ = max C 0 * ‖l‖ * ‖x‖ := by ring

/-- **Adjoint bounds from primal bounds on finite tests.** Let `1 < p < ∞`, let `q` be the
conjugate exponent, let the orbits of `z` be measurable for the tail σ-algebra and those of each
`v j` at time `j - 1`, all with essential bounds, and let the orbits of the pointwise adjoints
`ℓ ↦ ℓ ∘ z` and `ℓ ↦ ℓ ∘ v j` be measurable at time `a` and at time `j - 1` for `a < j ≤ b`,
respectively. If the transform satisfies `‖T f‖_p ≤ C ‖f b‖_p` on every finite test `f` on a
window, then the adjoint transform of every dual-valued finite test `g` on the window `[a, b]`
with `g b ∈ L^q` satisfies `‖T* g‖_q ≤ C ‖g b‖_q`. No essential bounds on the adjoint
coefficients are assumed: they follow from those of `z` and `v j`.

Unlike `TauCeti.eLpNorm_martingaleTransform_adjoint_le_of_bound`, only finite tests are used on
either side. -/
theorem MartingaleOnCover.eLpNorm_martingaleTransform_adjoint_le_of_finiteTest_bound
    {p q : ℝ≥0∞} [p.HolderConjugate q] (hp : 1 < p) (hp_top : p ≠ ∞) {C : ℝ≥0}
    (hz : ∀ x, StronglyMeasurable[⨅ j, ℱ j] fun ω ↦ z ω x)
    (hzC : ∃ C, ∀ x, ∀ᵐ ω ∂μ, ‖z ω x‖ ≤ C * ‖x‖)
    (hv : ∀ j x, StronglyMeasurable[ℱ (j - 1)] fun ω ↦ v j ω x)
    (hvC : ∀ j, ∃ C, ∀ x, ∀ᵐ ω ∂μ, ‖v j ω x‖ ≤ C * ‖x‖)
    (hz' : ∀ l : StrongDual ℝ Y, StronglyMeasurable[ℱ a] fun ω ↦ l.comp (z ω))
    (hv' : ∀ j ∈ Ioc a b, ∀ l : StrongDual ℝ Y,
      StronglyMeasurable[ℱ (j - 1)] fun ω ↦ l.comp (v j ω))
    (hC : ∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃f : ℤ → Ω → E⦄, MartingaleOnCover f ℱ μ →
      (∀ j ≤ a, f j = f a) → (∀ j, b ≤ j → f j = f b) → MemLp (f b) p μ →
      eLpNorm (martingaleTransform z v a f b) p μ ≤ C * eLpNorm (f b) p μ)
    {g : ℤ → Ω → StrongDual ℝ Y} (hg : MartingaleOnCover g ℱ μ) (hab : a ≤ b)
    (ha : ∀ j ≤ a, g j =ᵐ[μ] g a) (hb : ∀ j, b ≤ j → g j =ᵐ[μ] g b) (hgb : MemLp (g b) q μ) :
    eLpNorm (martingaleTransform (fun ω ↦ ContinuousLinearMap.precomp ℝ (z ω))
      (fun j ω ↦ ContinuousLinearMap.precomp ℝ (v j ω)) a g b) q μ ≤ C * eLpNorm (g b) q μ := by
  have : SigmaFinite μ := SigmaFinite.of_trim (ℱ.le a)
  have : q.HolderConjugate p := ‹p.HolderConjugate q›.symm
  have hq := ENNReal.HolderConjugate.one_le q p
  have hm := stronglyMeasurable_martingaleTransform
    (z := fun ω ↦ ContinuousLinearMap.precomp ℝ (z ω))
    (v := fun j ω ↦ ContinuousLinearMap.precomp ℝ (v j ω))
    (fun j _ ↦ hg.stronglyAdapted j) hab (fun l ↦ by simpa using hz' l)
    (fun j hj l ↦ by simpa using (hv' j hj l).mono (ℱ.mono (by omega)))
  have hz'm (l : StrongDual ℝ Y) : AEStronglyMeasurable (fun ω ↦ l.comp (z ω)) μ :=
    ((hz' l).mono (ℱ.le a)).aestronglyMeasurable
  have hv'm (j : ℤ) (hj : j ∈ Ioc a b) (l : StrongDual ℝ Y) :
      AEStronglyMeasurable (fun ω ↦ l.comp (v j ω)) μ :=
    ((hv' j hj l).mono (ℱ.le _)).aestronglyMeasurable
  have hT := memLp_martingaleTransform (z := fun ω ↦ ContinuousLinearMap.precomp ℝ (z ω))
    (v := fun j ω ↦ ContinuousLinearMap.precomp ℝ (v j ω)) (hg.memLp_of_le hab hq hgb)
    (fun j hj ↦ hg.memLp_of_le (mem_Ioc.1 hj).2 hq hgb) (fun l ↦ by simpa using hz'm l)
    (by simpa using exists_ae_norm_comp_le hzC hz'm) (fun j hj l ↦ by simpa using hv'm j hj l)
    fun j hj ↦ by simpa using exists_ae_norm_comp_le (hvC j) (hv'm j hj)
  refine AEStronglyMeasurable.eLpNorm_le_of_forall_enorm_integral_apply_simpleFunc_le (p := p)
    (hm.mono (ℱ.le b)).aestronglyMeasurable fun u hu ↦ ?_
  have hup : MemLp u p μ := (u.memLp_iff_integrable hp_top).2 hu
  -- Each primal finite test pairs with the adjoint transform through the transform.
  refine enorm_integral_le_of_forall_finiteTest (ContinuousLinearMap.apply ℝ ℝ) hp hp_top hm hT
    (ENNReal.mul_ne_top ENNReal.coe_ne_top hgb.eLpNorm_ne_top)
    (fun a' b' hab' f hf hfa hfb hfp ↦ ?_) hu hup
  simp only [ContinuousLinearMap.apply_apply]
  rw [← integral_martingaleTransform_adjoint_pairing_of_finite hz hzC hv hvC hf hab'
    (fun j hj ↦ .of_forall fun ω ↦ by rw [hfa j hj])
    (fun j hj ↦ .of_forall fun ω ↦ by rw [hfb j hj]) hfp hg ha hb hgb]
  calc _ ≤ eLpNorm (g b) q μ * eLpNorm (martingaleTransform z v a' f b') p μ :=
        enorm_integral_clm_apply_le
    _ ≤ eLpNorm (g b) q μ * (C * eLpNorm (f b') p μ) := by
        gcongr
        exact hC hab' hf hfa hfb hfp
    _ = _ := by ring

end TauCeti
