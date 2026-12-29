/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Symbol.Frequency.Laplacian
public import TauCeti.Analysis.Pseudodifferential.Symbol.Map
import TauCeti.Topology.Order.OrderClosed

/-!
# Families of uniform symbols with common constants

A family `aᵢ` of symbols of order `m` is a *uniform family* (`TauCeti.Symbol.IsUniformFamily`) if
the symbol estimates

`‖∂_x^α ∂_ξ^β aᵢ(x, ξ)‖ ≤ C_{α,β} ⟨ξ⟩ ^ (m - |β|)`

hold with constants independent of the position and of `i`. These are the bounded sets of uniform
symbols. Uniform families are closed under the linear operations, under differentiation, under the
shifted frequency Laplacian (`TauCeti.Symbol.IsUniformFamily.iterate_oneSubFrequencyLaplacian`),
under `TauCeti.Symbol.map` and under pointwise composition
(`TauCeti.Symbol.IsUniformFamily.symbolComp`). An estimate proved with one constant for every
uniform family is an estimate by finitely many of the constants of the symbols:

* `TauCeti.Symbol.exists_finset_forall_le_of_forall_seq_isUniformFamily`, for a positively
  homogeneous function of one symbol;
* `TauCeti.Symbol.exists_finset_forall_le_mul_of_forall_seq_isUniformFamily`, for a function of two
  symbols, positively homogeneous in each; the bound is bilinear in the constants.

They turn estimates on bounded families of symbols, whose proofs need no bookkeeping of constants,
into the continuity of the adjoint and of the composition of uniform symbols.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1.
-/

public section

noncomputable section

namespace TauCeti

namespace Symbol

variable {n : ℕ} {m m' : ℝ} {V W V' W' : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup V'] [NormedSpace ℂ V']
  [NormedAddCommGroup W'] [NormedSpace ℂ W'] {ι κ : Type*}

/-- A family of symbols of order `m` whose estimates hold with constants independent of the position
and of the member of the family. -/
def IsUniformFamily (a : ι → Symbol n V W m) : Prop :=
  ∀ α β : List (Fin n), ∃ C : ℝ, ∀ i x ξ,
    ‖mixedDeriv α β (a i).coefficient x ξ‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2)

theorem isUniformFamily_iff {a : ι → Symbol n V W m} :
    IsUniformFamily a ↔ ∀ α β : List (Fin n), ∃ C : ℝ, ∀ i x ξ,
      ‖mixedDeriv α β (a i).coefficient x ξ‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2) := Iff.rfl

/-- The common constants of a uniform family can be taken nonnegative, also when the family is
empty. -/
theorem IsUniformFamily.exists_nonneg_norm_mixedDeriv_le {a : ι → Symbol n V W m}
    (ha : IsUniformFamily a) (α β : List (Fin n)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ i x ξ,
      ‖mixedDeriv α β (a i).coefficient x ξ‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2) := by
  obtain ⟨C, hC⟩ := ha α β
  refine ⟨max C 0, le_max_right _ _, fun i x ξ ↦ (hC i x ξ).trans ?_⟩
  gcongr
  exact le_max_left _ _

/-- The members of a uniform family are uniform symbols. -/
theorem IsUniformFamily.isUniform {a : ι → Symbol n V W m} (ha : IsUniformFamily a) (i : ι) :
    (a i).IsUniform := isUniform_iff.2 fun α β ↦
  let ⟨C, hC0, hC⟩ := ha.exists_nonneg_norm_mixedDeriv_le α β
  ⟨C, hC0, hC i⟩

/-- A uniform symbol is a constant uniform family. -/
theorem IsUniform.isUniformFamily_const {a : Symbol n V W m} (ha : a.IsUniform) :
    IsUniformFamily fun _ : ι ↦ a := fun α β ↦
  let ⟨C, _, hC⟩ := isUniform_iff.1 ha α β
  ⟨C, fun _ ↦ hC⟩

/-- Reindexing a uniform family gives a uniform family. -/
theorem IsUniformFamily.comp {a : ι → Symbol n V W m} (ha : IsUniformFamily a) (f : κ → ι) :
    IsUniformFamily fun k ↦ a (f k) := fun α β ↦
  let ⟨C, hC⟩ := ha α β
  ⟨C, fun k ↦ hC (f k)⟩

/-- The members of a uniform family are bounded by `C ⟨ξ⟩ ^ m` with a common constant. -/
theorem IsUniformFamily.exists_bound_coefficient {a : ι → Symbol n V W m}
    (ha : IsUniformFamily a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i x ξ, ‖(a i).coefficient (x, ξ)‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ (m / 2) := by
  simpa using ha.exists_nonneg_norm_mixedDeriv_le [] []

/-- The position derivatives of a uniform family form a uniform family. -/
theorem IsUniformFamily.spatialDeriv {a : ι → Symbol n V W m} (ha : IsUniformFamily a)
    (j : Fin n) : IsUniformFamily fun i ↦ spatialDeriv j (a i) := fun α β ↦
  let ⟨C, hC⟩ := ha (α ++ [j]) β
  ⟨C, fun i x ξ ↦ by simpa using hC i x ξ⟩

/-- The frequency derivatives of a uniform family of order `m` form a uniform family of order
`m - 1`. -/
theorem IsUniformFamily.frequencyDeriv {a : ι → Symbol n V W m} (ha : IsUniformFamily a)
    (j : Fin n) : IsUniformFamily fun i ↦ frequencyDeriv j (a i) := fun α β ↦
  let ⟨C, hC⟩ := ha α (β ++ [j])
  ⟨C, fun i x ξ ↦ by
    rw [mixedDeriv_frequencyDeriv, order_sub_one_sub_length]
    exact hC i x ξ⟩

/-! ### Closure under the linear operations -/

/-- The zero family is a uniform family. -/
theorem isUniformFamily_zero : IsUniformFamily fun _ : ι ↦ (0 : Symbol n V W m) :=
  isUniform_zero.isUniformFamily_const

/-- The sum of two uniform families is a uniform family. -/
theorem IsUniformFamily.add {a b : ι → Symbol n V W m} (ha : IsUniformFamily a)
    (hb : IsUniformFamily b) : IsUniformFamily fun i ↦ a i + b i := fun α β ↦
  let ⟨C, hC⟩ := ha α β
  let ⟨D, hD⟩ := hb α β
  ⟨C + D, fun i x ξ ↦ norm_mixedDeriv_add_le (a i).contDiff_coefficient (b i).contDiff_coefficient
    (hC i x ξ) (hD i x ξ)⟩

/-- A scalar multiple of a uniform family is a uniform family. -/
theorem IsUniformFamily.smul {a : ι → Symbol n V W m} (ha : IsUniformFamily a) (c : ℂ) :
    IsUniformFamily fun i ↦ c • a i := fun α β ↦
  let ⟨C, hC⟩ := ha α β
  ⟨‖c‖ * C, fun i x ξ ↦ norm_mixedDeriv_smul_le c (hC i x ξ)⟩

/-- The negation of a uniform family is a uniform family. -/
theorem IsUniformFamily.neg {a : ι → Symbol n V W m} (ha : IsUniformFamily a) :
    IsUniformFamily fun i ↦ -a i := fun α β ↦
  let ⟨C, hC⟩ := ha α β
  ⟨C, fun i x ξ ↦ by simpa only [coefficient_neg, mixedDeriv_neg, norm_neg] using hC i x ξ⟩

/-- The difference of two uniform families is a uniform family. -/
theorem IsUniformFamily.sub {a b : ι → Symbol n V W m} (ha : IsUniformFamily a)
    (hb : IsUniformFamily b) : IsUniformFamily fun i ↦ a i - b i := by
  simpa only [sub_eq_add_neg] using ha.add hb.neg

/-- A finite sum of uniform families is a uniform family. -/
theorem IsUniformFamily.sum {σ : Type*} {s : Finset σ} {a : σ → ι → Symbol n V W m}
    (ha : ∀ k ∈ s, IsUniformFamily (a k)) : IsUniformFamily fun i ↦ ∑ k ∈ s, a k i := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isUniformFamily_zero
  | insert k s hk ih =>
    simp_rw [Finset.sum_insert hk]
    exact (ha k (Finset.mem_insert_self k s)).add
      (ih fun k' hk' ↦ ha k' (Finset.mem_insert_of_mem hk'))

/-- A uniform family of order `m` is a uniform family of every order `m' ≥ m`. -/
theorem IsUniformFamily.inclusion {m' : ℝ} {a : ι → Symbol n V W m} (ha : IsUniformFamily a)
    (h : m ≤ m') : IsUniformFamily fun i ↦ inclusion h (a i) := fun α β ↦ by
  obtain ⟨C, hC0, hC⟩ := ha.exists_nonneg_norm_mixedDeriv_le α β
  refine ⟨C, fun i x ξ ↦ ?_⟩
  rw [coefficient_inclusion]
  exact (hC i x ξ).trans
    (mul_le_mul_of_nonneg_left (rpow_weight_le_rpow_weight ξ (by linarith)) hC0)

/-- Applying a continuous real-linear map to the values of the members of a uniform family gives a
uniform family. -/
theorem IsUniformFamily.map {a : ι → Symbol n V W m} (ha : IsUniformFamily a)
    (Φ : (V →L[ℂ] W) →L[ℝ] (V' →L[ℂ] W')) : IsUniformFamily fun i ↦ (a i).map Φ := fun α β ↦
  let ⟨C, hC⟩ := ha α β
  ⟨‖Φ‖ * C, fun i x ξ ↦ by
    rw [mixedDeriv_map, mul_assoc]
    exact Φ.le_opNorm_of_le (hC i x ξ)⟩

/-- The pointwise compositions `aᵢ ∘ bᵢ` of the members of two uniform families form a uniform
family. -/
theorem IsUniformFamily.symbolComp {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
    {a : ι → Symbol n W U m'} {b : ι → Symbol n V W m} (ha : IsUniformFamily a)
    (hb : IsUniformFamily b) :
    IsUniformFamily fun i ↦ (a i).comp (b i) := by
  choose C hC using isUniformFamily_iff.1 ha
  choose D hD using isUniformFamily_iff.1 hb
  have h i : ((a i).comp (b i)).coefficient =
      fun p ↦ ((a i).coefficient p).comp ((b i).coefficient p) := funext (coefficient_comp _ _)
  exact isUniformFamily_iff.2 fun α β ↦ ⟨_, fun i x ξ ↦
    (congrArg (‖mixedDeriv α β · x ξ‖) (h i)).trans_le <|
      norm_mixedDeriv_comp_le (a i).contDiff_coefficient (b i).contDiff_coefficient
        (fun s t ↦ hC s t i x ξ) (fun s t ↦ hD s t i x ξ) α β⟩

/-- The shifted frequency Laplacian `1 - Δ_ξ` maps uniform families to uniform families. -/
theorem IsUniformFamily.oneSubFrequencyLaplacian {a : ι → Symbol n V W m}
    (ha : IsUniformFamily a) :
    IsUniformFamily fun i ↦ Symbol.oneSubFrequencyLaplacian (a i) := by
  have h : IsUniformFamily fun i ↦ frequencyLaplacian (a i) := by
    simp_rw [frequencyLaplacian_eq_sum]
    exact IsUniformFamily.sum fun j _ ↦
      ((ha.frequencyDeriv j).frequencyDeriv j).inclusion (by linarith)
  have e : (fun i ↦ Symbol.oneSubFrequencyLaplacian (a i)) =
      fun i ↦ a i - Symbol.inclusion (by linarith) (frequencyLaplacian (a i)) := by
    funext i
    ext1
    funext p
    simp
  rw [e]
  exact ha.sub (h.inclusion (by linarith))

/-- The iterates of the shifted frequency Laplacian `1 - Δ_ξ` map uniform families to uniform
families. -/
theorem IsUniformFamily.iterate_oneSubFrequencyLaplacian {a : ι → Symbol n V W m}
    (ha : IsUniformFamily a) (N : ℕ) :
    IsUniformFamily fun i ↦ (Symbol.oneSubFrequencyLaplacian (m := m))^[N] (a i) := by
  induction N generalizing a with
  | zero => exact ha
  | succ N ih =>
    simp_rw [Function.iterate_succ_apply]
    exact ih ha.oneSubFrequencyLaplacian

/-! ### From uniform families to finitely many constants -/

/-- Let `f` enumerate the pairs of words, and let `aₖ` be a sequence of uniform symbols whose
constants of index `f 0, …, f k` are at most `Aₖ`. Then the rescaled symbols `Aₖ⁻¹ aₖ` form a
uniform family: all but finitely many of them have any given constant at most `1`. -/
private theorem isUniformFamily_inv_smul {f : ℕ → List (Fin n) × List (Fin n)}
    (hf : Function.Surjective f) {a : ℕ → Symbol n V W m} (ha : ∀ k, (a k).IsUniform) {A : ℕ → ℝ}
    (hA : ∀ k, 0 < A k)
    (h : ∀ k, ∀ i ≤ k, ∀ x ξ, ‖mixedDeriv (f i).1 (f i).2 (a k).coefficient x ξ‖ ≤
      A k * (1 + ‖ξ‖ ^ 2) ^ ((m - (f i).2.length) / 2)) :
    IsUniformFamily fun k ↦ (((A k)⁻¹ : ℝ) : ℂ) • a k := fun α β ↦ by
  obtain ⟨i, hi⟩ := hf (α, β)
  choose D hD0 hD using fun k ↦ isUniform_iff.1 ((ha k).smul (((A k)⁻¹ : ℝ) : ℂ)) α β
  refine ⟨1 + ∑ k ∈ Finset.range i, D k, fun k x ξ ↦ ?_⟩
  have hsum : 0 ≤ ∑ k ∈ Finset.range i, D k := Finset.sum_nonneg fun k _ ↦ hD0 k
  rcases lt_or_ge k i with hk | hk
  · refine (hD k x ξ).trans ?_
    gcongr
    exact (Finset.single_le_sum (fun k _ ↦ hD0 k) (Finset.mem_range.2 hk)).trans
      (le_add_of_nonneg_left zero_le_one)
  · have h' := h k i hk x ξ
    rw [hi] at h'
    refine (norm_mixedDeriv_smul_le _ h').trans ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (hA k).le),
      inv_mul_cancel₀ (hA k).ne']
    gcongr
    exact le_add_of_nonneg_right hsum

/-- **From bounded families to finitely many seminorms.** Let `F a x` be positively homogeneous in
the uniform symbol `a`, let `w ≥ 0`, and suppose that for every sequence `aₖ` of symbols whose
estimates have common constants, `F (aₖ) x ≤ C w x` with one constant `C`. Then `F` is estimated by
finitely many of the constants of `a`, linearly: otherwise there are symbols `aₖ` with the first `k`
constants at most `1` and `F (aₖ) x > k w x` somewhere, and they violate the hypothesis. -/
theorem exists_finset_forall_le_of_forall_seq_isUniformFamily {X : Type*}
    (F : ∀ a : Symbol n V W m, a.IsUniform → X → ℝ) (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hsmul : ∀ (c : ℝ), 0 < c → ∀ a (ha : a.IsUniform) x, F ((c : ℂ) • a) (ha.smul c) x =
      c * F a ha x)
    (hseq : ∀ (a : ℕ → Symbol n V W m) (ha : IsUniformFamily a),
      ∃ C, ∀ k x, F (a k) (ha.isUniform k) x ≤ C * w x) :
    ∃ (s : Finset (List (Fin n) × List (Fin n))) (C : ℝ), 0 ≤ C ∧
      ∀ (a : Symbol n V W m) (ha : a.IsUniform) (A : ℝ),
        (∀ i ∈ s, ∀ x ξ, ‖mixedDeriv i.1 i.2 a.coefficient x ξ‖ ≤
          A * (1 + ‖ξ‖ ^ 2) ^ ((m - i.2.length) / 2)) → ∀ x, F a ha x ≤ C * A * w x := by
  classical
  -- It suffices to treat `A > 0`: the constant of index `([], [])` shows `0 ≤ A`, and the bound for
  -- `A` is the limit of the bounds for `A + ε`.
  suffices H : ∃ (s : Finset (List (Fin n) × List (Fin n))) (C : ℝ), 0 ≤ C ∧
      ∀ (a : Symbol n V W m) (ha : a.IsUniform) (A : ℝ), 0 < A →
        (∀ i ∈ s, ∀ x ξ, ‖mixedDeriv i.1 i.2 a.coefficient x ξ‖ ≤
          A * (1 + ‖ξ‖ ^ 2) ^ ((m - i.2.length) / 2)) → ∀ x, F a ha x ≤ C * A * w x by
    obtain ⟨s, C, hC0, hC⟩ := H
    refine ⟨insert ([], []) s, C, hC0, fun a ha A hA x ↦ ?_⟩
    have hA0 : 0 ≤ A := by
      simpa using (norm_nonneg _).trans (hA ([], []) (Finset.mem_insert_self _ _) 0 0)
    simpa using ContinuousWithinAt.le_of_forall_gt_le (a := 0) (g := fun ε ↦ C * (A + ε) * w x)
      (Continuous.continuousWithinAt (by fun_prop)) fun ε hε ↦ hC a ha (A + ε) (by positivity)
        (fun i hi x ξ ↦ (hA i (Finset.mem_insert_of_mem hi) x ξ).trans (by gcongr; linarith)) x
  by_contra! H
  obtain ⟨f, hf⟩ := exists_surjective_nat (List (Fin n) × List (Fin n))
  choose a ha A hA hb x hx using fun k : ℕ ↦
    H ((Finset.range (k + 1)).image f) k (Nat.cast_nonneg k)
  obtain ⟨C, hC⟩ := hseq _ (isUniformFamily_inv_smul hf ha hA fun k i hi ↦
    hb k (f i) (Finset.mem_image_of_mem f (Finset.mem_range.2 (by omega))))
  obtain ⟨k, hk⟩ := exists_nat_ge C
  have h := (hC k (x k)).trans (mul_le_mul_of_nonneg_right hk (hw _))
  rw [hsmul _ (inv_pos.2 (hA k)) _ (ha k), inv_mul_le_iff₀ (hA k)] at h
  exact (hx k).not_ge (h.trans_eq (by ring))

/-- **From bounded families to finitely many seminorms, for two symbols.** Let `F a b x` be
positively homogeneous in each of the uniform symbols `a` and `b`, let `w ≥ 0`, and suppose that for
all sequences `aₖ` and `bₖ` of symbols whose estimates have common constants,
`F (aₖ) (bₖ) x ≤ C w x` with one constant `C`. Then `F` is estimated by finitely many of the
constants of `a` times finitely many of those of `b`. -/
theorem exists_finset_forall_le_mul_of_forall_seq_isUniformFamily {X : Type*}
    (F : ∀ (a : Symbol n V W m) (b : Symbol n V' W' m'), a.IsUniform → b.IsUniform → X → ℝ)
    (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hsmul : ∀ (c d : ℝ), 0 < c → 0 < d → ∀ a b (ha : a.IsUniform) (hb : b.IsUniform) x,
      F ((c : ℂ) • a) ((d : ℂ) • b) (ha.smul c) (hb.smul d) x = c * d * F a b ha hb x)
    (hseq : ∀ (a : ℕ → Symbol n V W m) (b : ℕ → Symbol n V' W' m') (ha : IsUniformFamily a)
      (hb : IsUniformFamily b), ∃ C, ∀ k x, F (a k) (b k) (ha.isUniform k) (hb.isUniform k) x ≤
        C * w x) :
    ∃ (s t : Finset (List (Fin n) × List (Fin n))) (C : ℝ), 0 ≤ C ∧
      ∀ (a : Symbol n V W m) (b : Symbol n V' W' m') (ha : a.IsUniform) (hb : b.IsUniform)
        (A B : ℝ),
        (∀ i ∈ s, ∀ x ξ, ‖mixedDeriv i.1 i.2 a.coefficient x ξ‖ ≤
          A * (1 + ‖ξ‖ ^ 2) ^ ((m - i.2.length) / 2)) →
        (∀ i ∈ t, ∀ x ξ, ‖mixedDeriv i.1 i.2 b.coefficient x ξ‖ ≤
          B * (1 + ‖ξ‖ ^ 2) ^ ((m' - i.2.length) / 2)) →
        ∀ x, F a b ha hb x ≤ C * A * B * w x := by
  classical
  -- As for one symbol, it suffices to treat `A > 0` and `B > 0`.
  suffices H : ∃ (s : Finset (List (Fin n) × List (Fin n))) (C : ℝ), 0 ≤ C ∧
      ∀ (a : Symbol n V W m) (b : Symbol n V' W' m') (ha : a.IsUniform) (hb : b.IsUniform)
        (A B : ℝ), 0 < A → 0 < B →
        (∀ i ∈ s, ∀ x ξ, ‖mixedDeriv i.1 i.2 a.coefficient x ξ‖ ≤
          A * (1 + ‖ξ‖ ^ 2) ^ ((m - i.2.length) / 2)) →
        (∀ i ∈ s, ∀ x ξ, ‖mixedDeriv i.1 i.2 b.coefficient x ξ‖ ≤
          B * (1 + ‖ξ‖ ^ 2) ^ ((m' - i.2.length) / 2)) →
        ∀ x, F a b ha hb x ≤ C * A * B * w x by
    obtain ⟨s, C, hC0, hC⟩ := H
    refine ⟨insert ([], []) s, insert ([], []) s, C, hC0, fun a b ha hb A B hA hB x ↦ ?_⟩
    have hA0 : 0 ≤ A := by
      simpa using (norm_nonneg _).trans (hA ([], []) (Finset.mem_insert_self _ _) 0 0)
    have hB0 : 0 ≤ B := by
      simpa using (norm_nonneg _).trans (hB ([], []) (Finset.mem_insert_self _ _) 0 0)
    simpa using ContinuousWithinAt.le_of_forall_gt_le (a := 0)
      (g := fun ε ↦ C * (A + ε) * (B + ε) * w x) (Continuous.continuousWithinAt (by fun_prop))
      fun ε hε ↦ hC a b ha hb (A + ε) (B + ε) (by positivity) (by positivity)
        (fun i hi x ξ ↦ (hA i (Finset.mem_insert_of_mem hi) x ξ).trans (by gcongr; linarith))
        (fun i hi x ξ ↦ (hB i (Finset.mem_insert_of_mem hi) x ξ).trans (by gcongr; linarith)) x
  by_contra! H
  obtain ⟨f, hf⟩ := exists_surjective_nat (List (Fin n) × List (Fin n))
  choose a b ha hb A B hA hB haA hbB x hx using fun k : ℕ ↦
    H ((Finset.range (k + 1)).image f) k (Nat.cast_nonneg k)
  have hmem {i k : ℕ} (hi : i ≤ k) : f i ∈ (Finset.range (k + 1)).image f :=
    Finset.mem_image_of_mem f (Finset.mem_range.2 (by omega))
  obtain ⟨C, hC⟩ := hseq _ _ (isUniformFamily_inv_smul hf ha hA fun k i hi ↦ haA k _ (hmem hi))
    (isUniformFamily_inv_smul hf hb hB fun k i hi ↦ hbB k _ (hmem hi))
  obtain ⟨k, hk⟩ := exists_nat_ge C
  have h := (hC k (x k)).trans (mul_le_mul_of_nonneg_right hk (hw _))
  rw [hsmul _ _ (inv_pos.2 (hA k)) (inv_pos.2 (hB k)) _ _ (ha k) (hb k), ← mul_inv,
    inv_mul_le_iff₀ (mul_pos (hA k) (hB k))] at h
  exact (hx k).not_ge (h.trans_eq (by ring))

end Symbol

end TauCeti
