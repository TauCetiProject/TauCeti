/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Algebra.MaurerCartan.Twist
public import TauCeti.LinearAlgebra.TensorCoalgebra.Filtration.GradedCoderivation
import Mathlib.Order.PartialSups

/-!
# Twisting with an insertion bound in each arity

The insertion bound for a triangular twist can grow with the number of inputs. For example,
if a run of `N + 1` inserted letters always kills a term, the `n + 1` gaps allow at most
`(n + 1) * N` insertions
(`TauCeti.AInfinityAlgebra.isArityInsertionBound_of_m_eq_zero_of_block`). This is
the finiteness issue in Koenig–Külshammer–Ovsienko,
*Quasi-hereditary algebras, exact Borel subalgebras, A-infinity-categories and boxes*,
§5.2 (TM1 and Lemma 5.3), arXiv:1305.2315, and Keller, *Introduction to A-infinity algebras
and modules*, §7.6.

`TauCeti.AInfinityAlgebra.arityTwist` works with a separate cutoff for each input length.
Only positive input lengths need cutoffs. The Maurer–Cartan hypothesis already bounds
insertions into the empty word. We use the suspended insertion operators of the uniform
twist, so the suspended letter has degree zero and the Maurer–Cartan signs are unchanged.
No topology is needed.

For a fixed word only finitely many inner coderivations contribute. On their outputs
choose a common outer cutoff. Summing the bar equation by total insertion number over
this finite rectangle includes the empty blocks. The Maurer–Cartan equation then removes
the constant term of the inner Taylor map. Individual truncated maps need not define
algebra structures.
-/

public section

namespace TauCeti.AInfinityAlgebra

open TensorWords

universe uR uA

variable {R : Type uR} {A : Type uA} [CommRing R] [AddCommGroup A] [Module R A]
  (𝒜 : AInfinityAlgebra R A)

/-- At every positive input length `n`, inserting `T n` or more copies of `α` gives zero
after applying the Taylor map. The cutoffs need not be monotone, and `T 0` is unrestricted. -/
def IsArityInsertionBound (α : A) (T : ℕ → ℕ) : Prop :=
  ∀ n, 0 < n → ∀ t ≥ T n, ∀ x : TensorPower R n A, 𝒜.insertionTaylor α t (of R A n x) = 0

/-- Test the cutoff on the positive tensor powers. -/
theorem isArityInsertionBound_iff (α : A) (T : ℕ → ℕ) :
    𝒜.IsArityInsertionBound α T ↔
      ∀ n, 0 < n → ∀ t ≥ T n, ∀ x : TensorPower R n A,
        𝒜.insertionTaylor α t (of R A n x) = 0 :=
  Iff.rfl

/-- Assemble the twisted Taylor map by using the indicated cutoff on each tensor power. -/
noncomputable def arityTwistTaylor (α : A) (T : ℕ → ℕ) : ReducedTensorWords R A →ₗ[R] A :=
  ReducedTensorWords.filtrationLimit fun n ↦ 𝒜.twistTaylor α (T n)

/-- On words of positive length the sum runs over the total number of inserted letters. -/
theorem arityTwistTaylor_of (α : A) (T : ℕ → ℕ) (n : {n : ℕ // 0 < n})
    (x : TensorPower R n.val A) :
    𝒜.arityTwistTaylor α T (ReducedTensorWords.of R A n x) =
      ∑ t ∈ Finset.range (T n.val), 𝒜.insertionTaylor α t (of R A n.val x) := by
  rw [arityTwistTaylor, ReducedTensorWords.filtrationLimit_of, twistTaylor_apply,
    reducedInclusion_of]

/-- A constant family of cutoffs gives the corresponding uniform truncation on reduced words. -/
@[simp]
theorem arityTwistTaylor_eq_twistTaylor (α : A) (K : ℕ) :
    𝒜.arityTwistTaylor α (fun _ ↦ K) = 𝒜.twistTaylor α K := by
  apply ReducedTensorWords.linearMap_ext
  intro n x
  rw [arityTwistTaylor, ReducedTensorWords.filtrationLimit_of]

variable {𝒜} {α : A} {T : ℕ → ℕ}

/-- Suppose a block of `N + 1` copies of `α` kills every operation and the Koszul twist
acts on `α` by a scalar, as for a sum of degrees of the same parity. For any input length
`n`, including zero, the Taylor sum for more than `(n + 1) * N` insertions vanishes. -/
theorem insertionTaylor_of_eq_zero_of_m_eq_zero_of_block {c : R} {N : ℕ}
    (hα : 𝒜.grading.koszulTwist 1 α = c • α)
    (hm : ∀ {n : ℕ} (x : Fin n → A) (s : ℕ), s + (N + 1) ≤ n →
      (∀ i : Fin n, s ≤ i.val → i.val < s + (N + 1) → x i = α) → 𝒜.m n x = 0)
    {n t : ℕ} (ht : (n + 1) * N < t) (z : TensorPower R n A) :
    𝒜.insertionTaylor α t (of R A n z) = 0 := by
  rw [insertionTaylor_apply]
  refine LinearMap.apply_insertions_of_eq_zero_of_block (𝒜.taylor ∘ₗ reducedProjection R A)
    (k := N) ?_ ht z
  refine LinearMap.vanishesOnBlock_iff.mpr ?_
  intro m x s hs hx
  rw [LinearMap.comp_apply, reducedProjection_of_of_pos R A (by omega), taylor_of_tprod]
  have hscalar (q : ℤ) : ∃ r : R, 𝒜.grading.koszulTwist q α = r • α := by
    obtain ⟨j, rfl | rfl⟩ := Int.even_or_odd' q
    · exact ⟨1, by simp⟩
    · refine ⟨c, ?_⟩
      rw [← 𝒜.grading.koszulTwist_comp, 𝒜.grading.koszulTwist_two_mul, LinearMap.id_comp, hα]
  choose r hr using hscalar
  let q (i : Fin m) : ℤ := m - 1 - (i : ℤ)
  let coeff (i : Fin m) := if s ≤ i.val ∧ i.val < s + (N + 1) then r (q i) else 1
  let y (i : Fin m) := if s ≤ i.val ∧ i.val < s + (N + 1) then α
    else 𝒜.grading.koszulTwist (q i) (x i)
  have he (i : Fin m) : 𝒜.grading.koszulTwist (q i) (x i) = coeff i • y i := by
    by_cases h : s ≤ i.val ∧ i.val < s + (N + 1)
    · simp [coeff, y, h, hx i h.1 h.2, hr]
    · simp [coeff, y, h]
  rw [funext he, MultilinearMap.map_smul_univ, hm y s hs, smul_zero]
  exact fun i hi hi' ↦ ite_eq_left ⟨hi, hi'⟩

/-- If the Koszul twist acts on `α` by a scalar and a block of `N + 1` copies kills every
operation, each insertion Taylor sum with more than `(n + 1) * N` insertions vanishes
at positive input length `n`. -/
theorem isArityInsertionBound_of_m_eq_zero_of_block {c : R} {N : ℕ}
    (hα : 𝒜.grading.koszulTwist 1 α = c • α)
    (hm : ∀ {n : ℕ} (x : Fin n → A) (s : ℕ), s + (N + 1) ≤ n →
      (∀ i : Fin n, s ≤ i.val → i.val < s + (N + 1) → x i = α) → 𝒜.m n x = 0) :
    𝒜.IsArityInsertionBound α (fun n ↦ (n + 1) * N + 1) :=
  fun _ _ _ ht z ↦ insertionTaylor_of_eq_zero_of_m_eq_zero_of_block hα hm ht z

/-- Every arity-wise truncation has degree one for the suspended grading. -/
theorem isHomogeneous_arityTwistTaylor (hα : α ∈ 𝒜.grading.piece 1) (T : ℕ → ℕ) :
    LinearMap.IsHomogeneous (𝒜.arityTwistTaylor α T)
      (ReducedTensorWords.gradedPiece (𝒜.grading.shift 1)) (𝒜.grading.shift 1).piece 1 :=
  ReducedTensorWords.isHomogeneous_filtrationLimit fun n _ _ hx ↦
    (isHomogeneous_twistTaylor hα (T n.val)).map_mem hx

/-- A uniform bound supplies the constant family of cutoffs. -/
theorem IsInsertionBound.isArityInsertionBound {K : ℕ} (h : 𝒜.IsInsertionBound α K) :
    𝒜.IsArityInsertionBound α (fun _ ↦ K) := by
  intro n _ t ht x
  rw [(𝒜.isInsertionBound_iff α K).mp h t ht, LinearMap.zero_apply]

/-- Increasing the cutoffs at positive lengths preserves the bound. -/
theorem IsArityInsertionBound.mono {U : ℕ → ℕ} (h : 𝒜.IsArityInsertionBound α T)
    (hle : ∀ n, 0 < n → T n ≤ U n) : 𝒜.IsArityInsertionBound α U :=
  fun n hn t ht ↦ h n hn t ((hle n hn).trans ht)

/-- Agreement with a single truncation on a step of the reduced length filtration.
Only cutoffs at positive lengths matter. -/
theorem arityTwistTaylor_eq_of_mem_filtration {n K : ℕ}
    (h : ∀ k, 0 < k → k ≤ n → ∀ t ≥ T k, ∀ x : TensorPower R k A,
      𝒜.insertionTaylor α t (of R A k x) = 0)
    (hK : ∀ k, 0 < k → k ≤ n → T k ≤ K)
    {z : ReducedTensorWords R A} (hz : z ∈ ReducedTensorWords.filtration R A n) :
    𝒜.arityTwistTaylor α T z = 𝒜.twistTaylor α K z := by
  have he : ReducedTensorWords.filtration R A n ≤
      LinearMap.eqLocus (𝒜.arityTwistTaylor α T) (𝒜.twistTaylor α K) := by
    rw [ReducedTensorWords.filtration_le_iff]
    rintro k hk _ ⟨x, rfl⟩
    rw [LinearMap.mem_eqLocus, arityTwistTaylor_of, twistTaylor_apply, reducedInclusion_of]
    exact (Finset.eventually_constant_sum (fun t ht ↦ h k.val k.property hk t ht x)
      (hK k.val k.property hk)).symm
  exact he hz

/-- Two families bounding insertions at every positive length give the same reduced Taylor
map. No condition on the empty word or Maurer–Cartan equation is needed. -/
theorem arityTwistTaylor_eq {U : ℕ → ℕ}
    (h : 𝒜.IsArityInsertionBound α T) (g : 𝒜.IsArityInsertionBound α U) :
    𝒜.arityTwistTaylor α T = 𝒜.arityTwistTaylor α U := by
  refine LinearMap.ext fun z ↦ ?_
  obtain ⟨n, hz⟩ := ReducedTensorWords.exists_mem_filtration R A z
  let K := max (partialSups T n) (partialSups U n)
  rw [arityTwistTaylor_eq_of_mem_filtration (K := K) (fun k hk _ ↦ h k hk)
    (fun _ _ hk ↦ (le_partialSups_of_le T hk).trans (le_max_left _ _)) hz,
    arityTwistTaylor_eq_of_mem_filtration (K := K) (fun k hk _ ↦ g k hk)
      (fun _ _ hk ↦ (le_partialSups_of_le U hk).trans (le_max_right _ _)) hz]

/-! ### Finite support of the two insertion indices -/

private theorem vanish_reduced {n t : ℕ}
    (h : ∀ k, 0 < k → k ≤ n → ∀ x : TensorPower R k A, 𝒜.insertionTaylor α t (of R A k x) = 0)
    {z : ReducedTensorWords R A}
    (hz : z ∈ ReducedTensorWords.filtration R A n) :
    𝒜.insertionTaylor α t (reducedInclusion R A z) = 0 := by
  have he : ReducedTensorWords.filtration R A n ≤
      LinearMap.ker (𝒜.insertionTaylor α t ∘ₗ reducedInclusion R A) := by
    rw [ReducedTensorWords.filtration_le_iff]
    rintro k hk _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.comp_apply, reducedInclusion_of]
    exact h k.val k.property hk x
  exact he hz

/-- A bound on positive input lengths and eventual vanishing on the empty word together
give a cutoff on each tensor word. The cutoff may depend on the word. -/
theorem IsArityInsertionBound.exists_word_cutoff (h : 𝒜.IsArityInsertionBound α T)
    {K : ℕ} (h0 : ∀ t ≥ K, 𝒜.insertionTaylor α t 1 = 0)
    (w : TensorWords R A) : ∃ L, ∀ t ≥ L, 𝒜.insertionTaylor α t w = 0 := by
  obtain ⟨n, hn⟩ := ReducedTensorWords.exists_mem_filtration R A (reducedProjection R A w)
  refine ⟨max K (partialSups T n), fun t ht ↦ ?_⟩
  have hT (k : ℕ) (hk : k ≤ n) : T k ≤ t :=
    (le_partialSups_of_le T hk).trans ((le_max_right _ _).trans ht)
  rw [← reducedInclusion_reducedProjection_add_algebraMap_counit R A w, map_add,
    vanish_reduced (fun k hk hkn ↦ h k hk t (hT k hkn)) hn,
    Algebra.algebraMap_eq_smul_one, map_smul, h0 t ((le_max_left _ _).trans ht),
    smul_zero, add_zero]

-- The constant coefficient matters here: the coderivation of one summand can increase length.
private theorem vanish_inner {n t : ℕ}
    (h0 : 𝒜.insertionTaylor α t 1 = 0)
    (h : ∀ k, 0 < k → k ≤ n → ∀ x : TensorPower R k A, 𝒜.insertionTaylor α t (of R A k x) = 0)
    {z : ReducedTensorWords R A}
    (hz : z ∈ ReducedTensorWords.filtration R A n) :
    gradedCoderiv (𝒜.grading.shift 1) (𝒜.insertionTaylor α t) 1
      (reducedInclusion R A z) = 0 := by
  rw [gradedCoderiv_of_map_one_eq_zero _ h0,
    extendReduced_reducedInclusion,
    ReducedTensorWords.gradedCoderiv_apply_eq_of_mem_filtration _ 1 (F' := 0)
      (fun _ hw ↦ vanish_reduced h hw) hz,
    ReducedTensorWords.gradedCoderiv_zero_left, LinearMap.zero_apply, map_zero]

-- Fix the inner cutoff first. The outer cutoff must also cover the finitely many
-- intermediate words, whose lengths need not be bounded by the original input length.
private theorem exists_outer_cutoff (h : 𝒜.IsArityInsertionBound α T)
    (ha : (𝒜.grading.shift 1).koszulTwist 1 α = α) {n K : ℕ}
    (h0 : ∀ t ≥ K, 𝒜.insertionTaylor α t 1 = 0) (hK : ∀ k, 0 < k → k ≤ n → T k ≤ K)
    {z : ReducedTensorWords R A} (hz : z ∈ ReducedTensorWords.filtration R A n) :
    ∃ L, K ≤ L ∧ (∑ u ∈ Finset.range L, 𝒜.insertionTaylor α u)
      (gradedCoderiv (𝒜.grading.shift 1) (∑ v ∈ Finset.range K, 𝒜.insertionTaylor α v) 1
        (reducedInclusion R A z)) = 0 := by
  let E (v : ℕ) := gradedCoderiv (𝒜.grading.shift 1) (𝒜.insertionTaylor α v) 1
    (reducedInclusion R A z)
  choose B hB using fun v ↦ h.exists_word_cutoff h0 (E v)
  let L := max K (partialSups B K)
  have hs (u v : ℕ) (huv : L ≤ u ∨ K ≤ v) : 𝒜.insertionTaylor α u (E v) = 0 := by
    by_cases hv : K ≤ v
    · have he : E v = 0 := vanish_inner (h0 v hv)
        (fun k hk hkn ↦ h k hk v ((hK k hk hkn).trans hv)) hz
      rw [he, map_zero]
    · have hb := le_partialSups_of_le B (le_of_lt (lt_of_not_ge hv))
      exact hB v u (hb.trans ((le_max_right _ _).trans (huv.resolve_right hv)))
  refine ⟨L, le_max_left _ _, ?_⟩
  have hcomp (t : ℕ) : 𝒜.insertionTaylor α t =
      (𝒜.taylor ∘ₗ reducedProjection R A) ∘ₗ insertions R α t :=
    LinearMap.ext (𝒜.insertionTaylor_apply α t)
  simp only [E, hcomp] at hs ⊢
  have hD := 𝒜.isGradedCoderivation_coaugmentedBarDifferential
  exact hD.sum_insertions_gradedCoderiv_eq_zero_of_support
    (F := 𝒜.taylor ∘ₗ reducedProjection R A) ha
    𝒜.letter_reducedProjection_coaugmentedBarDifferential
    (LinearMap.ext 𝒜.taylor_reducedProjection_coaugmentedBarDifferential)
    (reducedInclusion R A z) (L := L) (K := K) hs

/-! ### Removing the empty blocks -/

/-- The locally finite twisted Taylor map satisfies the reduced bar equation. -/
theorem IsArityInsertionBound.arityTwistTaylor_comp_gradedCoderiv
    (h : 𝒜.IsArityInsertionBound α T) (hα : 𝒜.IsMaurerCartan α) :
    𝒜.arityTwistTaylor α T ∘ₗ
      ReducedTensorWords.gradedCoderiv (𝒜.grading.shift 1) (𝒜.arityTwistTaylor α T) 1 = 0 := by
  refine LinearMap.ext fun z ↦ ?_
  obtain ⟨n, hz⟩ := ReducedTensorWords.exists_mem_filtration R A z
  let B := partialSups T n
  obtain ⟨M, hM, _⟩ := hα.exists_bound
  let K := max B M
  have hK : ∀ k, 0 < k → k ≤ n → T k ≤ K + 1 :=
    fun k _ hk ↦ (le_partialSups_of_le T hk).trans ((le_max_left B M).trans (Nat.le_succ K))
  have hm (t : ℕ) (ht : K + 1 ≤ t) : 𝒜.m t (fun _ ↦ α) = 0 :=
    hM t ((le_max_right B M).trans ((Nat.le_succ K).trans ht))
  have h0 (t : ℕ) (ht : K + 1 ≤ t) : 𝒜.insertionTaylor α t 1 = 0 :=
    (insertionTaylor_apply_one_eq_zero_iff hα.mem_piece_one t).mpr (hm t ht)
  have hc := hα.sum_insertionTaylor_one_of_m_eq_zero hm
  have ha : (𝒜.grading.shift 1).koszulTwist 1 α = α :=
    (𝒜.grading.shift 1).koszulTwist_apply_of_mem_zero
      (by rw [InternalGrading.shift_piece, zero_add]; exact hα.mem_piece_one) 1
  obtain ⟨L, hL, he⟩ := exists_outer_cutoff h ha h0 hK hz
  rw [gradedCoderiv_of_map_one_eq_zero _ hc, sum_insertionTaylor_comp_reducedInclusion,
    extendReduced_reducedInclusion, ← LinearMap.comp_apply
      (∑ v ∈ Finset.range L, 𝒜.insertionTaylor α v) (reducedInclusion R A),
    sum_insertionTaylor_comp_reducedInclusion] at he
  have hi := ReducedTensorWords.gradedCoderiv_apply_eq_of_mem_filtration
    (𝒜.grading.shift 1) 1 (F := 𝒜.arityTwistTaylor α T) (F' := 𝒜.twistTaylor α (K + 1))
    (fun _ hw ↦ arityTwistTaylor_eq_of_mem_filtration (fun k hk _ ↦ h k hk) hK hw) hz
  rw [LinearMap.comp_apply, LinearMap.zero_apply, hi,
    arityTwistTaylor_eq_of_mem_filtration (fun k hk _ ↦ h k hk)
      (fun k hk hkn ↦ (hK k hk hkn).trans hL)
      (ReducedTensorWords.gradedCoderiv_mem_filtration _ _ _ hz)]
  exact he

/-- Twist by a Maurer–Cartan element with a finite insertion bound in each arity. -/
noncomputable def arityTwist (𝒜 : AInfinityAlgebra R A) (α : A) (hα : 𝒜.IsMaurerCartan α)
    (T : ℕ → ℕ) (h : 𝒜.IsArityInsertionBound α T) : AInfinityAlgebra R A :=
  ofTaylor 𝒜.grading (𝒜.arityTwistTaylor α T)
    (isHomogeneous_arityTwistTaylor hα.mem_piece_one T) <| by
      rw [ReducedTensorWords.gradedCoderiv_comp_self_eq_zero_iff
        (isHomogeneous_arityTwistTaylor hα.mem_piece_one T) odd_one, ReducedTensorWords.brace_def]
      exact h.arityTwistTaylor_comp_gradedCoderiv hα

/-- Twisting preserves the underlying grading. -/
@[simp]
theorem arityTwist_grading (hα : 𝒜.IsMaurerCartan α) (h : 𝒜.IsArityInsertionBound α T) :
    (𝒜.arityTwist α hα T h).grading = 𝒜.grading :=
  ofTaylor_grading _ _ _ _

/-- The suspended operations of the twist are the finite insertion sums. -/
@[simp]
theorem arityTwist_taylor (hα : 𝒜.IsMaurerCartan α) (h : 𝒜.IsArityInsertionBound α T) :
    (𝒜.arityTwist α hα T h).taylor = 𝒜.arityTwistTaylor α T :=
  ofTaylor_taylor _ _ _ _

/-- Any two admissible families of cutoffs give the same algebra. -/
theorem arityTwist_eq_arityTwist (hα : 𝒜.IsMaurerCartan α) {U : ℕ → ℕ}
    (h : 𝒜.IsArityInsertionBound α T) (g : 𝒜.IsArityInsertionBound α U) :
    𝒜.arityTwist α hα T h = 𝒜.arityTwist α hα U g := by
  refine ext_of_taylor (by simp) ?_
  rw [arityTwist_taylor, arityTwist_taylor, arityTwistTaylor_eq h g]

/-- Given a uniform insertion bound, including on the empty word, the corresponding
constant family recovers the uniform Maurer–Cartan twist. -/
theorem arityTwist_eq_twist (hα : 𝒜.IsMaurerCartan α) {K : ℕ}
    (h : 𝒜.IsInsertionBound α K) :
    𝒜.arityTwist α hα (fun _ ↦ K) h.isArityInsertionBound = 𝒜.twist α hα K h := by
  refine ext_of_taylor (by simp) ?_
  rw [arityTwist_taylor, twist_taylor, arityTwistTaylor_eq_twistTaylor]

/-- Twisting by zero leaves the algebra unchanged for every admissible family of cutoffs. -/
@[simp]
theorem arityTwist_zero (h : 𝒜.IsArityInsertionBound 0 T) :
    𝒜.arityTwist 0 𝒜.isMaurerCartan_zero T h = 𝒜 := by
  have h₁ := 𝒜.isInsertionBound_zero
  rw [arityTwist_eq_arityTwist _ h h₁.isArityInsertionBound, arityTwist_eq_twist _ h₁,
    twist_zero]

end TauCeti.AInfinityAlgebra
