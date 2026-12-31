/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.Randomized.Decoupling
import TauCeti.Analysis.Normed.Module.UMD.Decoupling.Independent
import TauCeti.Probability.Martingale.PaleyWalsh.FiniteFiltration
import TauCeti.Analysis.Normed.Module.UMD.FiniteRepresentability
import TauCeti.Statistics.Learning.Risk.Basic

/-!
# Testing UMD by decoupling with two binary pasts

At each time an operator can use the past bits of both independent words. Compare the
sums obtained by feeding it the current sign of the first or the second word times a
fixed vector. A single direction of comparison suffices because the operator can also
be tested with the two histories interchanged.

For `1 ≤ p < ∞`, a real-sign UMD bound gives this comparison with the same constant. Conversely, for
an input vector of nonzero seminorm the comparison gives both randomized cube bounds with that
constant, hence a real-sign UMD bound with its square.

The forward implication uses `CubeBound.eLpNorm_sum_clm_apply_prod_le_of_indep`
on scalar signs. The converse uses the rank-one test
`cubeRandomBound_of_operator_decoupling` after converting the second word to unit signs
with `TauCeti.labelUnit`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Theorems 4.4.1–4.4.3, pp. 319–321.
-/

public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti.UMD

variable {𝕜 X Y : Type*} [NormedField 𝕜]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
  [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  {p : ℝ≥0∞} {C : ℝ≥0} {x : X}

/-- Compare the two current signs along a fixed vector, allowing the same operator
to see both pasts. The first word supplies the input on the left. -/
def BinaryDecouplingBound (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 X]
    (Y : Type*) [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (x : X) (p : ℝ≥0∞) (C : ℝ≥0) : Prop :=
  ∀ (n : ℕ) (T : (k : ℕ) → (Fin k → Bool) → (Fin k → Bool) → X →L[𝕜] Y),
    let μ := uniformOn (Set.univ : Set (Fin n → Bool))
    let A := fun (i : Fin n) (z : (Fin n → Bool) × (Fin n → Bool)) ↦
      T i (bitPrefix (finiteWordBits n) i z.1) (bitPrefix (finiteWordBits n) i z.2)
    eLpNorm (fun z ↦ ∑ i, A i z (if z.1 i then x else -x)) p (μ.prod μ) ≤
      C * eLpNorm (fun z ↦ ∑ i, A i z (if z.2 i then x else -x)) p (μ.prod μ)

/-- The joint-history test written with the two independent words explicitly. -/
theorem binaryDecouplingBound_iff : BinaryDecouplingBound 𝕜 Y x p C ↔
    ∀ (n : ℕ) (T : (k : ℕ) → (Fin k → Bool) → (Fin k → Bool) → X →L[𝕜] Y),
      let μ := uniformOn (Set.univ : Set (Fin n → Bool))
      let A := fun (i : Fin n) (z : (Fin n → Bool) × (Fin n → Bool)) ↦
        T i (bitPrefix (finiteWordBits n) i z.1) (bitPrefix (finiteWordBits n) i z.2)
      eLpNorm (fun z ↦ ∑ i, A i z (if z.1 i then x else -x)) p (μ.prod μ) ≤
        C * eLpNorm (fun z ↦ ∑ i, A i z (if z.2 i then x else -x)) p (μ.prod μ) :=
  Iff.rfl

/-- The reverse comparison holds for the very same joint predictable operators. -/
theorem BinaryDecouplingBound.eLpNorm_sum_snd_le (h : BinaryDecouplingBound 𝕜 Y x p C)
    (n : ℕ) (T : (k : ℕ) → (Fin k → Bool) → (Fin k → Bool) → X →L[𝕜] Y) :
    let μ := uniformOn (Set.univ : Set (Fin n → Bool))
    let A := fun (i : Fin n) (z : (Fin n → Bool) × (Fin n → Bool)) ↦
      T i (bitPrefix (finiteWordBits n) i z.1) (bitPrefix (finiteWordBits n) i z.2)
    eLpNorm (fun z ↦ ∑ i, A i z (if z.2 i then x else -x)) p (μ.prod μ) ≤
      C * eLpNorm (fun z ↦ ∑ i, A i z (if z.1 i then x else -x)) p (μ.prod μ) := by
  intro μ A
  have hs (a : (Fin n → Bool) × (Fin n → Bool) → Y) :
      eLpNorm (a ∘ Prod.swap) p (μ.prod μ) = eLpNorm a p (μ.prod μ) :=
    eLpNorm_comp_measurePreserving .of_discrete Measure.measurePreserving_swap
  rw [← hs, ← hs (fun z ↦ ∑ i, A i z (if z.1 i then x else -x))]
  exact h n (fun k a b ↦ T k b a)

section Forward

private theorem joint_sign_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (h : CubeBound ℝ E p C) (hp : 1 ≤ p) (ht : p ≠ ∞)
    (n : ℕ) (v : (k : ℕ) → (Fin k → Bool) → (Fin k → Bool) → E) :
    let μ := uniformOn (Set.univ : Set (Fin n → Bool))
    let a := fun (i : Fin n) (z : (Fin n → Bool) × (Fin n → Bool)) ↦
      v i (bitPrefix (finiteWordBits n) i z.1) (bitPrefix (finiteWordBits n) i z.2)
    eLpNorm (fun z ↦ ∑ i, if z.1 i then a i z else -a i z) p (μ.prod μ) ≤
      C * eLpNorm (fun z ↦ ∑ i, if z.2 i then a i z else -a i z) p (μ.prod μ) := by
  let μ := uniformOn (Set.univ : Set (Fin n → Bool))
  let r := finiteWordBits n
  let F := (binaryFiltration (fun _ ↦ Measurable.of_discrete : ∀ k, Measurable (r k))).comp
    Nat.mono_cast
  let d (i : Fin n) (w : Fin n → Bool) := if w i then (1 : ℝ) else -1
  have hd : LpDifferences μ F p d := by
    have he : d = fun i : Fin n ↦ paleyWalshIncrement r (fun _ _ ↦ (1 : ℝ)) i := by
      funext i w
      simp [d, r, paleyWalshIncrement_apply, finiteWordBits_apply]
    rw [he]
    exact lpDifferences_paleyWalshIncrement_finiteWordBits n _ p
  have hz (i : Fin n) : ∫ w, d i w ∂μ = 0 := by
    simpa using ((lpDifferences_iff.mp hd i).2.2 Set.univ MeasurableSet.univ
      (measure_lt_top μ _)).2
  have hi (i : Fin n) : Indep (MeasurableSpace.comap (d i) inferInstance) (F i.val) μ := by
    rw [Filtration.comp_apply, binaryFiltration_apply, Int.toNat_natCast]
    have hi := (indepFun_bitPrefix (r := r) (fun _ ↦ .of_discrete)
      (iIndepFun_finiteWordBits n) i).symm
    have he : d i = (fun b : Bool ↦ if b then (1 : ℝ) else -1) ∘ r i := by
      ext w
      simp [d, r, finiteWordBits_apply]
    rw [he]
    exact hi.comp Measurable.of_discrete measurable_id
  let A (i : Fin n) (z : (Fin n → Bool) × (Fin n → Bool)) :=
    ContinuousLinearMap.toSpanSingleton ℝ (v i (bitPrefix r i z.1) (bitPrefix r i z.2))
  have hA (i : Fin n) (u : ℝ) :
      StronglyMeasurable[(F i.val).prod (F i.val)] fun z ↦ A i z u := by
    rw [Filtration.comp_apply, binaryFiltration_apply, Int.toNat_natCast]
    have hm := comap_measurable (m := inferInstance) (bitPrefix r i)
    simp only [A, ContinuousLinearMap.toSpanSingleton_apply]
    exact (StronglyMeasurable.of_discrete
      (f := fun z : (Fin i → Bool) × (Fin i → Bool) ↦ u • v i z.1 z.2)).comp_measurable
        ((hm.comp measurable_fst).prodMk (hm.comp measurable_snd))
  have hK (i : Fin n) : ∃ K : ℝ, ∀ u, ∀ᵐ z ∂μ.prod μ, ‖A i z u‖ ≤ K * ‖u‖ := by
    obtain ⟨K, hK⟩ := (Set.finite_range fun z ↦ ‖A i z‖).bddAbove
    exact ⟨K, fun u ↦ ae_of_all _ fun z ↦ (A i z).le_of_opNorm_le (hK ⟨z, rfl⟩) u⟩
  have ha := fun i ↦ (lpDifferences_iff.mp hd i).1
  have hle := (h.eLpNorm_sum_clm_apply_prod_le_of_indep hp ht d d ha ha
    (fun i ↦ (lpDifferences_iff.mp hd i).2.1) hz hi hi
    (fun _ ↦ IdentDistrib.refl Measurable.of_discrete.aemeasurable) A hA hK).1
  simpa only [A, d, apply_ite, map_neg, ContinuousLinearMap.toSpanSingleton_apply,
    one_smul] using hle

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [NormedSpace ℝ Y]

/-- A real-sign cube bound allows either current bit to drive operators predictable
for the joint binary filtration, with no change of constant. -/
theorem CubeBound.binaryDecouplingBound (h : CubeBound ℝ Y p C)
    (hp : 1 ≤ p) (ht : p ≠ ∞) (x : X) : BinaryDecouplingBound 𝕜 Y x p C := by
  intro n T
  -- Complete only the output. Evaluating at x first avoids scalar tower assumptions.
  let J : Y →ₗᵢ[ℝ] UniformSpace.Completion Y := UniformSpace.Completion.toComplₗᵢ
  have he (f : (Fin n → Bool) × (Fin n → Bool) → Y) (μ : Measure _) :
      eLpNorm (fun z ↦ J (f z)) p μ = eLpNorm f p μ :=
    eLpNorm_congr_norm_ae (.of_discrete) (.of_discrete) (ae_of_all _ fun z ↦ J.norm_map _)
  have hle := joint_sign_le (cubeBound_completion_iff.mpr h) hp ht n
    (fun k a b ↦ J (T k a b x))
  dsimp only
  rw [← he, ← he]
  simpa only [map_sum, apply_ite, map_neg] using hle

end Forward

section Converse

variable {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 X] [NormedSpace 𝕜 Y]

/-- Joint-history decoupling recovers each randomized cube estimate separately.
The input vector need only have nonzero seminorm. -/
theorem BinaryDecouplingBound.cubeRandomBound (h : BinaryDecouplingBound 𝕜 Y x p C)
    (hx : ‖x‖ ≠ 0) (upper : Bool) : CubeRandomBound Y upper p C := by
  apply cubeRandomBound_of_operator_decoupling (𝕜 := 𝕜) x hx
  intro n T
  let μ := uniformOn (Set.univ : Set (Fin n → Bool))
  let A (i : Fin n) (w : Fin n → Bool) := T i (bitPrefix (finiteWordBits n) i w)
  let f (z : (Fin n → Bool) × (Fin n → Bool)) :=
    ∑ i : Fin n, A i z.1 (if z.1 i then x else -x)
  let g (z : (Fin n → Bool) × (Fin n → Bool)) :=
    ∑ i : Fin n, A i z.1 (if z.2 i then x else -x)
  -- Ignore the second history to obtain the one-past operator tests.
  have hl : eLpNorm f p (μ.prod μ) ≤ C * eLpNorm g p (μ.prod μ) := h n (fun k a _ ↦ T k a)
  have hu : eLpNorm g p (μ.prod μ) ≤ C * eLpNorm f p (μ.prod μ) :=
    h.eLpNorm_sum_snd_le n (fun k a _ ↦ T k a)
  let D (w : Fin n → Bool) := ∑ i : Fin n, A i w
    (paleyWalshIncrement (finiteWordBits n) (fun _ _ ↦ x) i w)
  have hf : eLpNorm f p (μ.prod μ) = eLpNorm D p μ := by
    rw [← eLpNorm_comp_measurePreserving (g := D) .of_discrete (measurePreserving_fst (ν := μ))]
    simp only [Function.comp_def, D, f, paleyWalshIncrement_apply,
      fun i : Fin n ↦ finiteWordBits_apply i.isLt]
  let R (z : (Fin n → ℤˣ) × (Fin n → Bool)) := ∑ i : Fin n, A i z.2 (z.1 i • x)
  have hg : eLpNorm g p (μ.prod μ) = eLpNorm R p ((uniformOn Set.univ).prod μ) := by
    let e := Equiv.arrowCongr (Equiv.refl (Fin n)) labelUnit
    have hm := (e.measurePreserving_uniformOn_univ .of_discrete).prod (MeasurePreserving.id μ)
    rw [← eLpNorm_comp_measurePreserving (g := R) .of_discrete
      (hm.comp Measure.measurePreserving_swap)]
    have he (b : Bool) : labelUnit b • x = if b then x else -x := by cases b <;> simp
    simp only [Function.comp_def, g, R, Prod.map_fst, Prod.map_snd, Prod.fst_swap,
      Prod.snd_swap, id_eq, μ, e, Equiv.arrowCongr_apply, Equiv.refl_symm, Equiv.refl_apply, he]
  rw [hf, hg] at hl hu
  cases upper
  · exact hl
  · exact hu

end Converse

section Characterization

variable {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 X] [NormedSpace 𝕜 Y] [NormedSpace ℝ Y]

/-- A single joint-history comparison with constant `C` gives the deterministic
real-sign bound `C²`. -/
theorem BinaryDecouplingBound.cubeBound (h : BinaryDecouplingBound 𝕜 Y x p C)
    (hx : ‖x‖ ≠ 0) : CubeBound ℝ Y p (C ^ 2) := by
  rw [sq]
  exact (h.cubeRandomBound hx true).cubeBound (h.cubeRandomBound hx false)

/-- Finiteness of the real-sign UMD constant is equivalent to uniform decoupling
of two binary words with joint predictable operators along any fixed input vector
of nonzero seminorm. -/
theorem beta_ne_top_iff_binaryDecouplingBound {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace 𝕜 Y] [NormedSpace ℝ Y] (hp : 1 ≤ p) (ht : p ≠ ∞) (hx : ‖x‖ ≠ 0) :
    beta ℝ Y p ≠ ∞ ↔ ∃ C : ℝ≥0, BinaryDecouplingBound 𝕜 Y x p C := by
  rw [beta_ne_top_iff]
  exact ⟨fun ⟨C, h⟩ ↦ ⟨C, h.binaryDecouplingBound hp ht x⟩,
    fun ⟨C, h⟩ ↦ ⟨C ^ 2, h.cubeBound hx⟩⟩

end Characterization

end TauCeti.UMD
