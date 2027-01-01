/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Iterated.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Bilinear.Holder
import TauCeti.MeasureTheory.Function.Holder

/-!
# Bounds for iterated weak derivatives with an exponent for each order

`TauCeti.HasWeakDerivBoundsOn μ Ω n p M u` says that the weak derivatives of `u` of every order
`j ≤ n` exist on `Ω`, and that the derivative along `v : Fin j → E` has norm at most `M ∏ᵢ ‖v i‖` in
`L^{p j}(Ω)`. The exponent `p j` may depend on the order.

Such scales of spaces are natural for nonlinear equations with a scaling symmetry. For a connection
potential in dimension `d`, for example, the scale-invariant exponents are `p j = d / (j + 1)`. The
product of two functions with derivatives in `L^{p₁ j}` and `L^{p₂ j}` has derivatives in `L^{r j}`
whenever `1 / p₁ i + 1 / p₂ j = 1 / r (i + j)`, for finite `p₁` and `p₂` and for `r ≥ 1`. With these
exponents no Sobolev embedding is needed for the bound of a product.

## Main definitions

* `TauCeti.HasWeakDerivBoundsOn`: the predicate.

## Main statements

* `TauCeti.HasWeakDerivBoundsOn.eLpNorm_le_of_hasWeakIteratedLineDerivOn`: the bound for a given
  weak derivative.
* `TauCeti.hasWeakDerivBoundsOn_succ_iff`: bounds to order `n + 1` are bounds to order `n` for the
  directional derivatives.
* `TauCeti.HasWeakDerivBoundsOn.bilin`: the bound for a bilinear product.
* `TauCeti.HasWeakDerivBoundsOn.clm_comp`, `TauCeti.HasWeakDerivBoundsOn.add`,
  `TauCeti.HasWeakDerivBoundsOn.sub`: the bounds for linear operations.

## References

* L. C. Evans, *Partial Differential Equations*, Section 5.2.3.
-/

public section

open MeasureTheory TopologicalSpace
open scoped ENNReal NNReal

namespace TauCeti

variable {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H] {μ : Measure E} {Ω Ω' : Opens E} {n : ℕ}
  {p p' : ℕ → ℝ≥0∞} {M M' : ℝ≥0} {u u' : E → F}

/-- `HasWeakDerivBoundsOn μ Ω n p M u` says that for every `j ≤ n` and all directions
`v : Fin j → E`, the function `u` has a weak derivative along `v` on `Ω`, with norm in `L^{p j}(Ω)`
at most `M ∏ᵢ ‖v i‖`. -/
def HasWeakDerivBoundsOn (μ : Measure E) (Ω : Opens E) (n : ℕ) (p : ℕ → ℝ≥0∞) (M : ℝ≥0)
    (u : E → F) : Prop :=
  ∀ j ≤ n, ∀ v : Fin j → E, ∃ w : E → F, HasWeakIteratedLineDerivOn μ Ω u w v ∧
    eLpNorm w (p j) (μ.restrict Ω) ≤ (M * ∏ i, ‖v i‖₊ : ℝ≥0)

/-- The defining property of `TauCeti.HasWeakDerivBoundsOn`. -/
theorem hasWeakDerivBoundsOn_iff : HasWeakDerivBoundsOn μ Ω n p M u ↔
    ∀ j ≤ n, ∀ v : Fin j → E, ∃ w : E → F, HasWeakIteratedLineDerivOn μ Ω u w v ∧
      eLpNorm w (p j) (μ.restrict Ω) ≤ (M * ∏ i, ‖v i‖₊ : ℝ≥0) :=
  Iff.rfl

namespace HasWeakDerivBoundsOn

/-- The codomain is complete, as it is for every weak derivative. -/
theorem completeSpace (h : HasWeakDerivBoundsOn μ Ω n p M u) : CompleteSpace F :=
  (h 0 (Nat.zero_le n) Fin.elim0).choose_spec.1.completeSpace

/-- A function with weak derivatives on `Ω` is locally integrable on `Ω`. -/
theorem locallyIntegrableOn (h : HasWeakDerivBoundsOn μ Ω n p M u) : LocallyIntegrableOn u Ω μ :=
  (h 0 (Nat.zero_le n) Fin.elim0).choose_spec.1.locallyIntegrableOn

/-- The bounds on a smaller open set, to a smaller order, with a larger constant. -/
theorem mono {n' : ℕ} (h : HasWeakDerivBoundsOn μ Ω n p M u) (hΩ : Ω' ≤ Ω) (hn : n' ≤ n)
    (hM : M ≤ M') : HasWeakDerivBoundsOn μ Ω' n' p M' u := by
  intro j hj v
  obtain ⟨w, hw, hwM⟩ := h j (hj.trans hn) v
  exact ⟨w, hw.mono hΩ, (eLpNorm_mono_measure _ (Measure.restrict_mono_set μ hΩ)).trans
    (hwM.trans (by gcongr))⟩

/-- The bounds only depend on the exponents of the orders `j ≤ n`. -/
theorem congr_exponent (h : HasWeakDerivBoundsOn μ Ω n p M u) (hp : ∀ j ≤ n, p j = p' j) :
    HasWeakDerivBoundsOn μ Ω n p' M u :=
  fun j hj v => hp j hj ▸ h j hj v

/-- The bounds only depend on `u` up to equality almost everywhere on `Ω`. -/
theorem congr_ae (h : HasWeakDerivBoundsOn μ Ω n p M u) (hu : u =ᵐ[μ.restrict Ω] u') :
    HasWeakDerivBoundsOn μ Ω n p M u' := by
  intro j hj v
  obtain ⟨w, hw, hwM⟩ := h j hj v
  exact ⟨w, hw.congr_ae hu, hwM⟩

end HasWeakDerivBoundsOn

section Finite

variable [BorelSpace E] [FiniteDimensional ℝ E]

/-- The bound holds for every weak derivative of order `j ≤ n`, since weak derivatives are unique
almost everywhere. -/
theorem HasWeakDerivBoundsOn.eLpNorm_le_of_hasWeakIteratedLineDerivOn
    (h : HasWeakDerivBoundsOn μ Ω n p M u) {j : ℕ} (hj : j ≤ n) {v : Fin j → E} {w : E → F}
    (hw : HasWeakIteratedLineDerivOn μ Ω u w v) :
    eLpNorm w (p j) (μ.restrict Ω) ≤ (M * ∏ i, ‖v i‖₊ : ℝ≥0) := by
  obtain ⟨w', hw', hM⟩ := h j hj v
  rwa [eLpNorm_congr_ae (hw.ae_eq hw')]

/-- The bound of order zero is a bound for the function itself. -/
theorem HasWeakDerivBoundsOn.eLpNorm_le (h : HasWeakDerivBoundsOn μ Ω n p M u) :
    eLpNorm u (p 0) (μ.restrict Ω) ≤ M := by
  have := h.completeSpace
  simpa using h.eLpNorm_le_of_hasWeakIteratedLineDerivOn (Nat.zero_le n)
    (hasWeakIteratedLineDerivOn_self h.locallyIntegrableOn Fin.elim0)

/-- Bounds to order zero. -/
theorem hasWeakDerivBoundsOn_zero_iff : HasWeakDerivBoundsOn μ Ω 0 p M u ↔
    CompleteSpace F ∧ LocallyIntegrableOn u Ω μ ∧ eLpNorm u (p 0) (μ.restrict Ω) ≤ M := by
  refine ⟨fun h => ⟨h.completeSpace, h.locallyIntegrableOn, h.eLpNorm_le⟩, ?_⟩
  rintro ⟨_, hu, hM⟩ j hj v
  obtain rfl : j = 0 := Nat.le_zero.1 hj
  exact ⟨u, hasWeakIteratedLineDerivOn_self hu v, by simpa using hM⟩

/-- **Bounds to order `n + 1`** are a bound for the function and bounds to order `n` for its
directional derivatives. -/
theorem hasWeakDerivBoundsOn_succ_iff : HasWeakDerivBoundsOn μ Ω (n + 1) p M u ↔
    eLpNorm u (p 0) (μ.restrict Ω) ≤ M ∧ ∀ e : E, ∃ u' : E → F, HasWeakLineDerivOn μ Ω u u' e ∧
      HasWeakDerivBoundsOn μ Ω n (fun j => p (j + 1)) (M * ‖e‖₊) u' := by
  refine ⟨fun h => ⟨h.eLpNorm_le, fun e => ?_⟩, ?_⟩
  · obtain ⟨u', hu', -⟩ := h 1 (by lia) fun _ => e
    have hu'' : HasWeakLineDerivOn μ Ω u u' e := (hasWeakIteratedLineDerivOn_one_iff _).1 hu'
    refine ⟨u', hu'', fun j hj v => ?_⟩
    obtain ⟨w, hw, hwM⟩ := h (j + 1) (by lia) (Fin.cons e v)
    exact ⟨w, hw.of_cons hu'', by simpa [Fin.prod_univ_succ, mul_assoc] using hwM⟩
  · rintro ⟨hM, h⟩ j hj v
    obtain ⟨u₀, hu₀, -⟩ := h 0
    have := hu₀.completeSpace
    cases j with
    | zero =>
      exact ⟨u, hasWeakIteratedLineDerivOn_self hu₀.locallyIntegrableOn v, by simpa using hM⟩
    | succ j =>
      obtain ⟨u', hu', hB⟩ := h (v 0)
      obtain ⟨w, hw, hwM⟩ := hB j (by lia) (Fin.tail v)
      refine ⟨w, by simpa using HasWeakIteratedLineDerivOn.cons hu' hw, ?_⟩
      simpa [Fin.prod_univ_succ, mul_assoc, Fin.tail] using hwM

end Finite

section Linear

variable [OpensMeasurableSpace E]

/-- The bounds for the composition with a continuous linear map. -/
theorem HasWeakDerivBoundsOn.clm_comp [CompleteSpace G] (h : HasWeakDerivBoundsOn μ Ω n p M u)
    (L : F →L[ℝ] G) : HasWeakDerivBoundsOn μ Ω n p (‖L‖₊ * M) fun x => L (u x) := by
  intro j hj v
  obtain ⟨w, hw, hwM⟩ := h j hj v
  refine ⟨_, hw.clm_comp L, ?_⟩
  have hm : AEStronglyMeasurable w (μ.restrict Ω) :=
    aestronglyMeasurable_of_eLpNorm_ne_top (ne_top_of_le_ne_top ENNReal.coe_ne_top hwM)
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul' (c := ‖L‖₊)
    (L.continuous.comp_aestronglyMeasurable hm) (.of_forall fun x => L.le_opENorm (w x)) _).trans ?_
  rw [mul_assoc, ENNReal.coe_mul]
  gcongr

/-- The bounds for a sum. -/
theorem HasWeakDerivBoundsOn.add (hp : ∀ j ≤ n, 1 ≤ p j) (h : HasWeakDerivBoundsOn μ Ω n p M u)
    (h' : HasWeakDerivBoundsOn μ Ω n p M' u') :
    HasWeakDerivBoundsOn μ Ω n p (M + M') (u + u') := by
  intro j hj v
  obtain ⟨w, hw, hwM⟩ := h j hj v
  obtain ⟨w', hw', hwM'⟩ := h' j hj v
  refine ⟨w + w', hw.add hw', (eLpNorm_add_le (hp j hj)).trans ?_⟩
  rw [add_mul, ENNReal.coe_add]
  gcongr

/-- The bounds for a difference. -/
theorem HasWeakDerivBoundsOn.sub (hp : ∀ j ≤ n, 1 ≤ p j) (h : HasWeakDerivBoundsOn μ Ω n p M u)
    (h' : HasWeakDerivBoundsOn μ Ω n p M' u') :
    HasWeakDerivBoundsOn μ Ω n p (M + M') (u - u') := by
  intro j hj v
  obtain ⟨w, hw, hwM⟩ := h j hj v
  obtain ⟨w', hw', hwM'⟩ := h' j hj v
  refine ⟨w - w', hw.sub hw', (eLpNorm_sub_le (hp j hj)).trans ?_⟩
  rw [add_mul, ENNReal.coe_add]
  gcongr

end Linear

section Bilinear

variable [BorelSpace E] [FiniteDimensional ℝ E]

omit [NormedSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- Hölder's inequality for a bilinear product, with constants in `ℝ≥0`. -/
private theorem eLpNorm_bilin_le (B : F →L[ℝ] G →L[ℝ] H) {a b c : ℝ≥0∞}
    [ENNReal.HolderTriple a b c] {f : E → F} {g : E → G} {N : ℝ≥0}
    (hf : eLpNorm f a (μ.restrict Ω) ≤ M) (hg : eLpNorm g b (μ.restrict Ω) ≤ N) :
    eLpNorm (fun x => B (f x) (g x)) c (μ.restrict Ω) ≤ (‖B‖₊ * M * N : ℝ≥0) := by
  refine (eLpNorm_le_eLpNorm_mul_eLpNorm_of_eNorm (p := a) (q := b) (fun x y => B x y) ‖B‖ₑ
    (fun hf hg => B.aestronglyMeasurable_comp₂ hf hg)
    (aestronglyMeasurable_of_eLpNorm_ne_top (ne_top_of_le_ne_top ENNReal.coe_ne_top hf))
    (aestronglyMeasurable_of_eLpNorm_ne_top (ne_top_of_le_ne_top ENNReal.coe_ne_top hg))
    (.of_forall fun x => B.le_opENorm₂ _ _)).trans ?_
  push_cast
  gcongr
  exact le_rfl

omit [NormedSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E] [NormedSpace ℝ F] in
/-- A bound in `L^q(Ω)` gives membership in `L^q` of every subset. -/
private theorem memLp_of_eLpNorm_le {f : E → F} {q : ℝ≥0∞} (hq : 1 ≤ q)
    (hf : eLpNorm f q (μ.restrict Ω) ≤ M) {K : Set E} (hK : K ⊆ Ω) : MemLp f q (μ.restrict K) :=
  ((memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le hq)).2
    (hf.trans_lt ENNReal.coe_lt_top)).mono_measure (Measure.restrict_mono_set μ hK)

/-- The weak Leibniz rule for factors whose norms, and those of their derivatives, are bounded in
the exponents of three Hölder triples. -/
private theorem hasWeakLineDerivOn_bilin (B : F →L[ℝ] G →L[ℝ] H) [CompleteSpace H]
    [μ.IsAddHaarMeasure] {a a' b b' c c' : ℝ≥0∞} (ha : a ≠ ∞) (ha' : a' ≠ ∞) (hb : b ≠ ∞)
    (hb' : b' ≠ ∞) (hc : 1 ≤ c) (hc' : 1 ≤ c') (habc : ENNReal.HolderTriple a b c)
    (ha'b : ENNReal.HolderTriple a' b c') (hab' : ENNReal.HolderTriple a b' c') {e : E}
    {w w' : E → G} {N K K' : ℝ≥0} (hu : HasWeakLineDerivOn μ Ω u u' e)
    (hw : HasWeakLineDerivOn μ Ω w w' e) (huM : eLpNorm u a (μ.restrict Ω) ≤ M)
    (hu'K : eLpNorm u' a' (μ.restrict Ω) ≤ K) (hwN : eLpNorm w b (μ.restrict Ω) ≤ N)
    (hw'K : eLpNorm w' b' (μ.restrict Ω) ≤ K') :
    HasWeakLineDerivOn μ Ω (fun x => B (u x) (w x))
      ((fun x => B (u' x) (w x)) + fun x => B (u x) (w' x)) e := by
  have h1a : Fact (1 ≤ a) := ⟨hc.trans (ENNReal.HolderTriple.le a b c)⟩
  have h1b : Fact (1 ≤ b) := ⟨hc.trans (ENNReal.HolderTriple.le b a c)⟩
  have h1a' : Fact (1 ≤ a') := ⟨hc'.trans (ENNReal.HolderTriple.le a' b c')⟩
  have h1b' : Fact (1 ≤ b') := ⟨hc'.trans (ENNReal.HolderTriple.le b' a c')⟩
  exact HasWeakLineDerivOn.bilin_of_memLp B ha ha' hb hb'
    (by rw [ENNReal.HolderTriple.inv_add_inv_eq_inv a b c]; exact ENNReal.inv_le_one.2 hc)
    (by rw [ENNReal.HolderTriple.inv_add_inv_eq_inv a' b c']; exact ENNReal.inv_le_one.2 hc')
    (by rw [ENNReal.HolderTriple.inv_add_inv_eq_inv a b' c']; exact ENNReal.inv_le_one.2 hc') hu hw
    (fun _ _ => memLp_of_eLpNorm_le h1a.out huM) (fun _ _ => memLp_of_eLpNorm_le h1a'.out hu'K)
    (fun _ _ => memLp_of_eLpNorm_le h1b.out hwN) (fun _ _ => memLp_of_eLpNorm_le h1b'.out hw'K)

/-- **The bounds for a bilinear product.** Let the weak derivatives of `u` and `w` of order `j ≤
n` be bounded by `M` in `L^{p₁ j}(Ω)` and by `N` in `L^{p₂ j}(Ω)`, with finite exponents, and let
`1 / p₁ i + 1 / p₂ j = 1 / r (i + j)` for `i + j ≤ n`, where `r k ≥ 1`. Then the weak derivatives
of `B(u, w)` of order `k ≤ n` are bounded by `2ⁿ ‖B‖ M N` in `L^{r k}(Ω)`. -/
theorem HasWeakDerivBoundsOn.bilin [CompleteSpace H] [μ.IsAddHaarMeasure]
    (B : F →L[ℝ] G →L[ℝ] H) {p₁ p₂ r : ℕ → ℝ≥0∞} {N : ℝ≥0} {w : E → G}
    (hp₁ : ∀ i ≤ n, p₁ i ≠ ∞) (hp₂ : ∀ i ≤ n, p₂ i ≠ ∞) (hr : ∀ k ≤ n, 1 ≤ r k)
    (hpr : ∀ i j, i + j ≤ n → ENNReal.HolderTriple (p₁ i) (p₂ j) (r (i + j)))
    (hu : HasWeakDerivBoundsOn μ Ω n p₁ M u) (hw : HasWeakDerivBoundsOn μ Ω n p₂ N w) :
    HasWeakDerivBoundsOn μ Ω n r (2 ^ n * ‖B‖₊ * M * N) fun x => B (u x) (w x) := by
  have hzero (n : ℕ) : 0 + 0 ≤ n := by lia
  induction n generalizing u w M N p₁ p₂ r with
  | zero =>
    have := hpr 0 0 le_rfl
    have hB := eLpNorm_bilin_le (c := r 0) B hu.eLpNorm_le hw.eLpNorm_le
    refine hasWeakDerivBoundsOn_zero_iff.2 ⟨‹_›, ?_, by simpa using hB⟩
    exact locallyIntegrableOn_of_locallyIntegrable_restrict
      ((memLp_of_eLpNorm_le (hr 0 le_rfl) hB subset_rfl).locallyIntegrable (hr 0 le_rfl))
  | succ n ih =>
    have hB : eLpNorm (fun x => B (u x) (w x)) (r 0) (μ.restrict Ω) ≤ (‖B‖₊ * M * N : ℝ≥0) :=
      have := hpr 0 0 (hzero _)
      eLpNorm_bilin_le B hu.eLpNorm_le hw.eLpNorm_le
    refine hasWeakDerivBoundsOn_succ_iff.2 ⟨hB.trans (ENNReal.coe_le_coe.2 ?_), fun e => ?_⟩
    · calc ‖B‖₊ * M * N = 1 * ‖B‖₊ * M * N := by rw [one_mul]
        _ ≤ 2 ^ (n + 1) * ‖B‖₊ * M * N := by
          gcongr
          exact one_le_pow₀ one_le_two
    obtain ⟨u', hu', hu'B⟩ := (hasWeakDerivBoundsOn_succ_iff.1 hu).2 e
    obtain ⟨w', hw', hw'B⟩ := (hasWeakDerivBoundsOn_succ_iff.1 hw).2 e
    refine ⟨_, hasWeakLineDerivOn_bilin B (hp₁ 0 (by lia)) (hp₁ 1 (by lia)) (hp₂ 0 (by lia))
      (hp₂ 1 (by lia)) (hr 0 (by lia)) (hr 1 (by lia)) (hpr 0 0 (by lia)) (hpr 1 0 (by lia))
      (hpr 0 1 (by lia)) hu' hw' hu.eLpNorm_le hu'B.eLpNorm_le hw.eLpNorm_le hw'B.eLpNorm_le, ?_⟩
    have h₁ := ih (p₁ := fun i => p₁ (i + 1)) (p₂ := p₂) (r := fun k => r (k + 1))
      (fun i hi => hp₁ _ (by lia)) (fun i hi => hp₂ _ (by lia)) (fun k hk => hr _ (by lia))
      (fun i j hij => by simpa [add_right_comm] using hpr (i + 1) j (by lia)) hu'B
      (hw.mono le_rfl (Nat.le_succ n) le_rfl)
    have h₂ := ih (p₁ := p₁) (p₂ := fun i => p₂ (i + 1)) (r := fun k => r (k + 1))
      (fun i hi => hp₁ _ (by lia)) (fun i hi => hp₂ _ (by lia)) (fun k hk => hr _ (by lia))
      (fun i j hij => by simpa [add_assoc] using hpr i (j + 1) (by lia))
      (hu.mono le_rfl (Nat.le_succ n) le_rfl) hw'B
    refine (h₁.add (fun k hk => hr _ (by lia)) h₂).mono le_rfl le_rfl (le_of_eq ?_)
    ring

end Bilinear

end TauCeti
