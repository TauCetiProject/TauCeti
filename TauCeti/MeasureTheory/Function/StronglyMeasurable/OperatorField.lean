/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic
public import TauCeti.MeasureTheory.Function.StronglyMeasurable.Caratheodory
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.Normed.Operator.NNNorm
import TauCeti.Analysis.Normed.Operator.Norming
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Orbitwise measurability of operator fields

An operator field whose fixed-vector orbits are strongly measurable sends strongly measurable
vectors to strongly measurable vectors. The same holds almost everywhere, allowing a separate
exceptional set for each fixed vector. Finite strong measurability of the vector gives finite
strong measurability of its image for arbitrary measures: linear operators preserve zero.

Over a densely normed field, a strongly measurable operator field `G : S → E →L[𝕜] F` admits
measurable almost norming vectors: for every `c < 1` there is a strongly measurable, countably
valued `x : S → E` with `‖x s‖ ≤ 1` and `c ‖G s‖ ≤ ‖G s (x s)‖` for every `s`
(`MeasureTheory.StronglyMeasurable.exists_stronglyMeasurable_almost_norming`). The separable
range of `G` has a countable norming set `{vₙ}` in the unit ball
(`TopologicalSpace.IsSeparable.exists_countable_norming`), and `x s = v_{n(s)}` for the least
`n(s)` with `c ‖G s‖ ≤ ‖G s v_{n(s)}‖`. For a field `H` of real functionals and `p > 1`, changing
the sign of `x s` and scaling it by `‖H s‖ ^ (p - 1)` gives a strongly measurable `w` with
`‖w s‖ ≤ ‖H s‖ ^ (p - 1)` and `c ‖H s‖ ^ p ≤ H s (w s)`
(`MeasureTheory.StronglyMeasurable.exists_stronglyMeasurable_almost_norming_rpow`).
The same countable norming set turns orbitwise essential bounds `‖G s x‖ ≤ C s ‖x‖`, with null
sets depending on `x`, into the essential operator-norm bound `‖G s‖ ≤ C s` for an almost
everywhere strongly measurable field
(`MeasureTheory.AEStronglyMeasurable.ae_norm_le_of_forall_norm_apply_le`), and in particular
bounds `‖l ∘L z s‖ ≤ C s ‖l‖` for a fixed `l` once `s ↦ l ∘L z s` is almost everywhere strongly
measurable (`MeasureTheory.AEStronglyMeasurable.ae_norm_comp_le_of_forall_norm_apply_le`).

For composition of operator fields, apply the evaluation lemma as
`(hB x).clm_apply_of_forall hA` for each fixed vector `x`.
For finite-support conclusions it suffices that the right field has finitely strongly
measurable orbits. Neither completeness nor operator-norm measurability is needed. Addition
and scalar multiplication of orbits use the native strong-measurability arithmetic lemmas.

When the whole operator field is strongly measurable for the operator norm, its application to
a strongly measurable vector is strongly measurable
(`MeasureTheory.StronglyMeasurable.clm_apply`).

An operator field with strongly measurable orbits is bounded on a separable set of vectors by a
measurable function: there is a
measurable `a : S → ℕ` with `‖A s y‖ ≤ a s ‖y‖` for all `y` in the set
(`MeasureTheory.exists_measurable_norm_apply_le_mul`), although `s ↦ ‖A s‖` need not be
measurable. Take for `a s` the least `k` with `‖A s d‖ ≤ k ‖d‖` on a countable dense subset.
In the same way, orbitwise bounds `‖A s x‖ ≤ c s ‖x‖` holding almost everywhere, with a null set
depending on `x`, hold simultaneously along any almost everywhere strongly measurable vector
(`MeasureTheory.AEStronglyMeasurable.ae_norm_clm_apply_le_of_forall`), and so do orbitwise
almost everywhere equalities of two operator fields
(`MeasureTheory.AEStronglyMeasurable.clm_apply_ae_eq_of_forall`).

Orbitwise essential bounds `‖A s x‖ ≤ C ‖x‖`, with exceptional sets depending on `x`, hold
almost everywhere at every almost everywhere strongly measurable vector
(`MeasureTheory.ae_eNorm_apply_le_mul_of_forall`): its values almost surely lie in a separable
set, and the bound passes from a countable dense subset to its closure.

`AEStronglyMeasurable.bilin_apply` evaluates an a.e. strongly measurable bilinear operator
field on two a.e. strongly measurable vectors.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*,
  Volume I, §1.1, Proposition 1.1.28, and §1.3, Proposition 1.3.1.
-/

public section

open MeasureTheory Set TopologicalSpace

variable {S 𝕜 E F : Type*} [MeasurableSpace S] {μ : Measure S}
  [NormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

namespace MeasureTheory

omit [MeasurableSpace S] in
/-- An orbitwise strongly measurable operator field applied to a strongly measurable vector
is strongly measurable. The σ-algebra is implicit, so that it can be a sub-σ-algebra such as a
level of a filtration. -/
theorem StronglyMeasurable.clm_apply_of_forall {_ : MeasurableSpace S} {u : S → E}
    (hu : StronglyMeasurable u) {A : S → E →L[𝕜] F} (hA : ∀ x, StronglyMeasurable (fun s ↦ A s x)) :
    StronglyMeasurable (fun s ↦ A s (u s)) :=
  hu.apply_of_forall_of_continuousAt hA (fun s ↦ (A s).continuous.continuousAt)

omit [MeasurableSpace S] in
/-- A strongly measurable operator field applied to a strongly measurable vector is strongly
measurable. The σ-algebra is implicit, so that it can be a sub-σ-algebra such as a level of a
filtration. -/
theorem StronglyMeasurable.clm_apply {_ : MeasurableSpace S} {A : S → E →L[𝕜] F}
    (hA : StronglyMeasurable A) {u : S → E} (hu : StronglyMeasurable u) :
    StronglyMeasurable (fun s ↦ A s (u s)) :=
  hu.clm_apply_of_forall fun x ↦ (continuous_eval_const x).comp_stronglyMeasurable hA

/-- Orbitwise a.e. strong measurability suffices for evaluating an operator field at an a.e.
strongly measurable vector; exceptional sets for the orbits may depend on the vector. -/
theorem AEStronglyMeasurable.clm_apply_of_forall {u : S → E} (hu : AEStronglyMeasurable u μ)
    {A : S → E →L[𝕜] F} (hA : ∀ x, AEStronglyMeasurable (fun s ↦ A s x) μ) :
    AEStronglyMeasurable (fun s ↦ A s (u s)) μ :=
  hu.apply_of_forall_of_continuousAt hA (.of_forall fun s ↦ (A s).continuous.continuousAt)

/-- Almost everywhere strongly measurable fields and vectors give a.e. strongly measurable
bilinear evaluations. -/
theorem AEStronglyMeasurable.bilin_apply
    {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    {B : S → E →L[𝕜] F →L[𝕜] G} {v : S → E} {w : S → F}
    (hB : AEStronglyMeasurable B μ) (hv : AEStronglyMeasurable v μ)
    (hw : AEStronglyMeasurable w μ) :
    AEStronglyMeasurable (fun s ↦ B s (v s) (w s)) μ :=
  have hcont : Continuous (fun p :
      (E →L[𝕜] F →L[𝕜] G) × E × F ↦ p.1 p.2.1 p.2.2) :=
    (continuous_fst.clm_apply continuous_snd.fst).clm_apply continuous_snd.snd
  hcont.comp_aestronglyMeasurable (hB.prodMk (hv.prodMk hw))

/-- An orbitwise strongly measurable field preserves finite strong measurability of vectors
for arbitrary measures. -/
theorem FinStronglyMeasurable.clm_apply_of_forall {u : S → E}
    (hu : FinStronglyMeasurable u μ)
    {A : S → E →L[𝕜] F} (hA : ∀ x, StronglyMeasurable (fun s ↦ A s x)) :
    FinStronglyMeasurable (fun s ↦ A s (u s)) μ :=
  hu.apply_of_forall_of_continuousAt hA (fun s ↦ (A s).continuous.continuousAt)
    (fun s ↦ (A s).map_zero)

/-- An orbitwise a.e. strongly measurable field preserves a.e. finite strong measurability
of vectors, without sigma-finiteness of the ambient measure. -/
theorem AEFinStronglyMeasurable.clm_apply_of_forall {u : S → E}
    (hu : AEFinStronglyMeasurable u μ)
    {A : S → E →L[𝕜] F} (hA : ∀ x, AEStronglyMeasurable (fun s ↦ A s x) μ) :
    AEFinStronglyMeasurable (fun s ↦ A s (u s)) μ :=
  hu.apply_of_forall_of_continuousAt hA (.of_forall fun s ↦ (A s).continuous.continuousAt)
    (.of_forall fun s ↦ (A s).map_zero)

section Norming

variable {S 𝕜 E F : Type*} [MeasurableSpace S] {μ : Measure S}
  [DenselyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **Measurable almost norming vectors.** For a strongly measurable operator field
`G : S → E →L[𝕜] F` and `c < 1`, there is a strongly measurable, countably valued `x : S → E`
with `‖x s‖ ≤ 1` and `c ‖G s‖ ≤ ‖G s (x s)‖` for every `s`. -/
theorem StronglyMeasurable.exists_stronglyMeasurable_almost_norming {G : S → E →L[𝕜] F}
    (hG : StronglyMeasurable G) {c : ℝ} (hc : c < 1) :
    ∃ x : S → E, StronglyMeasurable x ∧ (range x).Countable ∧ (∀ s, ‖x s‖ ≤ 1) ∧
      ∀ s, c * ‖G s‖ ≤ ‖G s (x s)‖ := by
  classical
  -- A countable set `range w` of unit-ball vectors norms every operator in the range of `G`.
  obtain ⟨t, htc, htne, ht1, hnorm⟩ := hG.isSeparable_range.exists_countable_norming
  obtain ⟨w, rfl⟩ := htc.exists_eq_range htne
  have hex : ∀ s, ∃ n, c * ‖G s‖ ≤ ‖G s (w n)‖ := by
    intro s
    rcases (norm_nonneg (G s)).eq_or_lt with h0 | hGs
    · exact ⟨0, by simp [← h0]⟩
    have hlt : c * ‖G s‖ < sSup ((fun x ↦ ‖G s x‖) '' range w) := by
      rw [← hnorm _ (mem_range_self s)]
      nlinarith
    obtain ⟨_, ⟨_, ⟨n, rfl⟩, rfl⟩, hn⟩ := exists_lt_of_lt_csSup (htne.image _) hlt
    exact ⟨n, hn.le⟩
  have hN : Measurable fun s ↦ Nat.find (hex s) :=
    measurable_find hex fun n ↦ _root_.measurableSet_le (measurable_const.mul hG.norm.measurable)
      ((continuous_eval_const (w n)).comp_stronglyMeasurable hG).norm.measurable
  -- Choose `x s = w n` for the least `n` with `c ‖G s‖ ≤ ‖G s (w n)‖`.
  exact ⟨fun s ↦ w (Nat.find (hex s)), (StronglyMeasurable.of_discrete (f := w)).comp_measurable hN,
    (countable_range w).mono (by rintro _ ⟨s, rfl⟩; exact mem_range_self _),
    fun s ↦ ht1 _ (mem_range_self _), fun s ↦ Nat.find_spec (hex s)⟩

/-- **Measurable almost norming vectors, almost everywhere version.** For an almost everywhere
strongly measurable operator field `G : S → E →L[𝕜] F` and `c < 1`, there is a strongly
measurable, countably valued `x : S → E` with `‖x s‖ ≤ 1` for every `s` and
`c ‖G s‖ ≤ ‖G s (x s)‖` for almost every `s`. -/
theorem AEStronglyMeasurable.exists_stronglyMeasurable_almost_norming {G : S → E →L[𝕜] F}
    (hG : AEStronglyMeasurable G μ) {c : ℝ} (hc : c < 1) :
    ∃ x : S → E, StronglyMeasurable x ∧ (range x).Countable ∧ (∀ s, ‖x s‖ ≤ 1) ∧
      ∀ᵐ s ∂μ, c * ‖G s‖ ≤ ‖G s (x s)‖ := by
  obtain ⟨x, hx, hxc, hx1, hxG⟩ :=
    hG.stronglyMeasurable_mk.exists_stronglyMeasurable_almost_norming hc
  exact ⟨x, hx, hxc, hx1, hG.ae_eq_mk.mono fun s hs ↦ by rw [hs]; exact hxG s⟩

/-- **Essential operator-norm bounds from orbitwise bounds.** If an almost everywhere strongly
measurable operator field `G : S → E →L[𝕜] F` satisfies `‖G s x‖ ≤ C s ‖x‖` almost everywhere for
each fixed `x`, with an exceptional set that may depend on `x`, and `0 ≤ C s` almost everywhere,
then `‖G s‖ ≤ C s` almost everywhere. Almost all values of `G` lie in a separable set, which a
countable set of vectors norms (`TopologicalSpace.IsSeparable.exists_countable_norming`). -/
theorem AEStronglyMeasurable.ae_norm_le_of_forall_norm_apply_le {G : S → E →L[𝕜] F}
    (hG : AEStronglyMeasurable G μ) {C : S → ℝ} (hC : ∀ᵐ s ∂μ, 0 ≤ C s)
    (h : ∀ x, ∀ᵐ s ∂μ, ‖G s x‖ ≤ C s * ‖x‖) : ∀ᵐ s ∂μ, ‖G s‖ ≤ C s := by
  obtain ⟨T, hT, hGT⟩ := hG.isSeparable_ae_range
  obtain ⟨t, htc, htne, ht1, hnorm⟩ := hT.exists_countable_norming
  filter_upwards [(ae_ball_iff htc).2 fun x _ ↦ h x, hGT, hC] with s hs hsT hCs
  rw [hnorm _ hsT]
  exact csSup_le (htne.image _) fun _ ⟨x, hx, hxs⟩ ↦
    hxs ▸ (hs x hx).trans (mul_le_of_le_one_right hCs (ht1 x hx))

/-- **Essential bounds of postcomposed operator fields.** Let `z : S → E →L[𝕜] F` satisfy
`‖z s x‖ ≤ C s ‖x‖` almost everywhere for each fixed `x`, with an exceptional set that may depend
on `x`, where `0 ≤ C s` almost everywhere, and let `l : F →L[𝕜] G` be such that `s ↦ l ∘L z s` is
almost everywhere strongly measurable. Then `‖l ∘L z s‖ ≤ C s ‖l‖` almost everywhere. For `G = 𝕜`
this bounds the pointwise adjoint field `ℓ ↦ ℓ ∘L z s` on each fixed functional `ℓ`. -/
theorem AEStronglyMeasurable.ae_norm_comp_le_of_forall_norm_apply_le {G : Type*}
    [SeminormedAddCommGroup G] [NormedSpace 𝕜 G] {z : S → E →L[𝕜] F} {l : F →L[𝕜] G}
    (hz : AEStronglyMeasurable (fun s ↦ l.comp (z s)) μ) {C : S → ℝ} (hC : ∀ᵐ s ∂μ, 0 ≤ C s)
    (h : ∀ x, ∀ᵐ s ∂μ, ‖z s x‖ ≤ C s * ‖x‖) : ∀ᵐ s ∂μ, ‖l.comp (z s)‖ ≤ C s * ‖l‖ :=
  hz.ae_norm_le_of_forall_norm_apply_le (hC.mono fun _ hs ↦ by positivity) fun x ↦
    (h x).mono fun s hs ↦
      calc ‖l (z s x)‖ ≤ ‖l‖ * ‖z s x‖ := l.le_opNorm _
        _ ≤ ‖l‖ * (C s * ‖x‖) := by gcongr
        _ = C s * ‖l‖ * ‖x‖ := by ring

end Norming

section NormingRpow

variable {S X : Type*} [MeasurableSpace S] [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Measurable almost norming vectors, power scaled.** For `c < 1` and `p > 1`, a strongly
measurable field `H` of real functionals is almost normed by a strongly measurable field `w` of
vectors of norm at most `‖H‖ ^ (p - 1)`: `c ‖H s‖ ^ p ≤ H s (w s)` for every `s`. -/
theorem StronglyMeasurable.exists_stronglyMeasurable_almost_norming_rpow
    {H : S → StrongDual ℝ X} (hH : StronglyMeasurable H) {c : ℝ} (hc : c < 1) {p : ℝ}
    (hp : 1 < p) :
    ∃ w : S → X, StronglyMeasurable w ∧
      ∀ s, ‖w s‖ₑ ≤ ‖H s‖ₑ ^ (p - 1) ∧ c * ‖H s‖ ^ p ≤ H s (w s) := by
  obtain ⟨x, hx, -, hx1, hxH⟩ := hH.exists_stronglyMeasurable_almost_norming hc
  -- Change the sign of `x s` where `H s (x s)` is negative, then scale by `‖H s‖ ^ (p - 1)`.
  have hHx : StronglyMeasurable fun s ↦ H s (x s) :=
    (continuous_fst.clm_apply continuous_snd).comp_stronglyMeasurable (hH.prodMk hx)
  let y : S → X := fun s ↦ if 0 ≤ H s (x s) then x s else -x s
  have hy : StronglyMeasurable y :=
    StronglyMeasurable.ite (_root_.measurableSet_le measurable_const hHx.measurable) hx hx.neg
  have hyH (s : S) : ‖y s‖ ≤ 1 ∧ c * ‖H s‖ ≤ H s (y s) := by
    by_cases h : 0 ≤ H s (x s)
    · simp only [y, h, ↓reduceIte]
      exact ⟨hx1 s, by simpa [Real.norm_of_nonneg h] using hxH s⟩
    · simp only [y, h, ↓reduceIte, norm_neg, map_neg]
      exact ⟨hx1 s, by simpa [Real.norm_of_nonpos (not_le.1 h).le] using hxH s⟩
  refine ⟨fun s ↦ (‖H s‖ ^ (p - 1)) • y s,
    (hH.norm.measurable.pow_const _).stronglyMeasurable.smul hy, fun s ↦ ⟨?_, ?_⟩⟩
  · rw [← ofReal_norm, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith)]
    refine ENNReal.ofReal_le_ofReal ?_
    simpa [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg (H s)) _)] using
      mul_le_of_le_one_right (by positivity) (hyH s).1
  · have := mul_le_mul_of_nonneg_left (hyH s).2 (by positivity : 0 ≤ ‖H s‖ ^ (p - 1))
    calc c * ‖H s‖ ^ p = ‖H s‖ ^ (p - 1) * (c * ‖H s‖) := by
          conv_lhs => rw [← sub_add_cancel p 1, Real.rpow_add_one' (norm_nonneg _) (by linarith)]
          ring
      _ ≤ _ := by simpa using this

end NormingRpow

section Bound

variable {S 𝕜 E F : Type*} [MeasurableSpace S] [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **A measurable bound on a separable set.** An operator field `A : S → E →L[𝕜] F` whose orbits
`s ↦ A s x` are strongly measurable admits, on any separable set `T` of vectors, a measurable
pointwise bound: there is a measurable `a : S → ℕ` with `‖A s y‖ ≤ a s * ‖y‖` for all `s` and all
`y ∈ T`. The operator norm `s ↦ ‖A s‖` itself need not be measurable. -/
theorem exists_measurable_norm_apply_le_mul {A : S → E →L[𝕜] F}
    (hA : ∀ x, StronglyMeasurable (fun s ↦ A s x)) {T : Set E} (hT : IsSeparable T) :
    ∃ a : S → ℕ, Measurable a ∧ ∀ s, ∀ y ∈ T, ‖A s y‖ ≤ a s * ‖y‖ := by
  classical
  obtain ⟨D, hD, hTD⟩ := hT
  have hex (s : S) : ∃ k : ℕ, ∀ d ∈ D, ‖A s d‖ ≤ k * ‖d‖ :=
    ⟨⌈‖A s‖⌉₊, fun d _ ↦ (A s).le_of_opNorm_le (Nat.le_ceil _) d⟩
  refine ⟨fun s ↦ Nat.find (hex s), measurable_find hex fun k ↦ ?_, fun s y hy ↦ ?_⟩
  · simp only [ofPred_forall]
    exact MeasurableSet.biInter hD fun d _ ↦
      _root_.measurableSet_le (hA d).norm.measurable measurable_const
  · have hcl : IsClosed {y : E | ‖A s y‖ ≤ Nat.find (hex s) * ‖y‖} :=
      isClosed_le (by fun_prop) (by fun_prop)
    exact closure_minimal (fun d hd ↦ Nat.find_spec (hex s) d hd) hcl (hTD hy)

/-- **Orbitwise essential bounds at a measurable vector.** If every orbit of an operator field
`A : S → E →L[𝕜] F` satisfies `‖A s x‖ ≤ C ‖x‖` almost everywhere, with an exceptional set that
may depend on `x`, then `‖A s (u s)‖ ≤ C ‖u s‖` almost everywhere for every almost everywhere
strongly measurable `u`. The orbitwise bounds need not give `‖A s‖ ≤ C` almost everywhere when `E`
is not separable; here they are only used on a countable dense subset of a separable set carrying
almost all values of `u`. -/
theorem ae_eNorm_apply_le_mul_of_forall {μ : Measure S} {A : S → E →L[𝕜] F} {C : NNReal}
    (hA : ∀ x, ∀ᵐ s ∂μ, ‖A s x‖ₑ ≤ C * ‖x‖ₑ) {u : S → E} (hu : AEStronglyMeasurable u μ) :
    ∀ᵐ s ∂μ, ‖A s (u s)‖ₑ ≤ C * ‖u s‖ₑ := by
  obtain ⟨T, ⟨D, hD, hTD⟩, hTu⟩ := hu.isSeparable_ae_range
  filter_upwards [(ae_ball_iff hD).2 fun d _ ↦ hA d, hTu] with s hs hsT
  have hcl : IsClosed {y : E | ‖A s y‖ₑ ≤ C * ‖y‖ₑ} :=
    isClosed_le (by fun_prop) (ENNReal.continuous_const_mul ENNReal.coe_ne_top |>.comp
      continuous_eNorm)
  exact closure_minimal (fun d hd ↦ hs d hd) hcl (hTD hsT)

end Bound

/-- **Orbitwise bounds along a measurable vector.** If every orbit of an operator field obeys
`‖A s x‖ ≤ c s * ‖x‖` almost everywhere, with an exceptional null set that may depend on `x`,
then `‖A s (u s)‖ ≤ c s * ‖u s‖` almost everywhere for every almost everywhere strongly measurable
`u`. No measurability of `A` or `c` is needed. -/
theorem AEStronglyMeasurable.ae_norm_clm_apply_le_of_forall {μ : Measure S} {u : S → E}
    (hu : AEStronglyMeasurable u μ) {A : S → E →L[𝕜] F} {c : S → ℝ}
    (hA : ∀ x, ∀ᵐ s ∂μ, ‖A s x‖ ≤ c s * ‖x‖) :
    ∀ᵐ s ∂μ, ‖A s (u s)‖ ≤ c s * ‖u s‖ := by
  -- Test the bound on a countable set whose closure contains almost every value of `u`.
  obtain ⟨T, ⟨D, hD, hTD⟩, huT⟩ := hu.isSeparable_ae_range
  filter_upwards [(ae_ball_iff hD).2 fun x _ ↦ hA x, huT] with s hs hus
  have hcl : IsClosed {y : E | ‖A s y‖ ≤ c s * ‖y‖} := isClosed_le (by fun_prop) (by fun_prop)
  exact closure_minimal (fun x hx ↦ hs x hx) hcl (hTD hus)

/-- **Orbitwise equality along a measurable vector.** If two operator fields have almost everywhere
equal orbits, with an exceptional null set that may depend on the vector, then they agree almost
everywhere along every almost everywhere strongly measurable `u`. No measurability of the fields
is needed. -/
theorem AEStronglyMeasurable.clm_apply_ae_eq_of_forall {G : Type*} [NormedAddCommGroup G]
    [NormedSpace 𝕜 G] {μ : Measure S} {u : S → E} (hu : AEStronglyMeasurable u μ)
    {A B : S → E →L[𝕜] G}
    (hAB : ∀ x, (fun s ↦ A s x) =ᵐ[μ] fun s ↦ B s x) :
    (fun s ↦ A s (u s)) =ᵐ[μ] fun s ↦ B s (u s) := by
  have h := hu.ae_norm_clm_apply_le_of_forall (A := fun s ↦ A s - B s) (c := 0) fun x ↦ by
    filter_upwards [hAB x] with s hs
    simp [hs]
  filter_upwards [h] with s hs
  simpa [sub_eq_zero] using hs

end MeasureTheory
