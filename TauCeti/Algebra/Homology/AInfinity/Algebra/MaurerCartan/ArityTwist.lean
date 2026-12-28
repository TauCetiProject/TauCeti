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
`(n + 1) * N` insertions. This is the finiteness issue in Koenig–Külshammer–Ovsienko,
*Quasi-hereditary algebras, exact Borel subalgebras, A-infinity-categories and boxes*,
§5.2 (TM1 and Lemma 5.3), arXiv:1305.2315, and Keller, *Introduction to A-infinity algebras
and modules*, §7.6.

`TauCeti.AInfinityAlgebra.arityTwist` works with a separate cutoff for each input length.
We use the suspended insertion operators of the uniform twist, so the suspended letter has
degree zero and the Maurer–Cartan signs are unchanged. No topology is needed.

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

/-- At input length `n`, inserting `T n` or more copies of `α` gives zero after applying the
Taylor map. Length zero is included. No monotonicity of the bounds is required. -/
def IsArityInsertionBound (α : A) (T : ℕ → ℕ) : Prop :=
  ∀ n t, T n ≤ t → ∀ x : TensorPower R n A, 𝒜.insertionTaylor α t (of R A n x) = 0

/-- Test the cutoff on the individual tensor powers, including length zero. -/
theorem isArityInsertionBound_iff (α : A) (T : ℕ → ℕ) :
    𝒜.IsArityInsertionBound α T ↔
      ∀ n t, T n ≤ t → ∀ x : TensorPower R n A, 𝒜.insertionTaylor α t (of R A n x) = 0 :=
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

/-- Every arity-wise truncation has degree one for the suspended grading. -/
theorem isHomogeneous_arityTwistTaylor (hα : α ∈ 𝒜.grading.piece 1) (T : ℕ → ℕ) :
    LinearMap.IsHomogeneous (𝒜.arityTwistTaylor α T)
      (ReducedTensorWords.gradedPiece (𝒜.grading.shift 1)) (𝒜.grading.shift 1).piece 1 :=
  ReducedTensorWords.isHomogeneous_filtrationLimit fun n _ _ hx ↦
    (isHomogeneous_twistTaylor hα (T n.val)).map_mem hx

/-- A uniform bound supplies the constant family of cutoffs. -/
theorem IsInsertionBound.isArityInsertionBound {K : ℕ} (h : 𝒜.IsInsertionBound α K) :
    𝒜.IsArityInsertionBound α (fun _ ↦ K) := by
  intro n t ht x
  rw [(𝒜.isInsertionBound_iff α K).mp h t ht, LinearMap.zero_apply]

/-- Increasing the cutoffs preserves the bound. -/
theorem IsArityInsertionBound.mono {U : ℕ → ℕ} (h : 𝒜.IsArityInsertionBound α T)
    (hle : T ≤ U) : 𝒜.IsArityInsertionBound α U :=
  fun n t ht ↦ h n t ((hle n).trans ht)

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
    (h : ∀ k, 0 < k → ∀ t ≥ T k, ∀ x : TensorPower R k A,
      𝒜.insertionTaylor α t (of R A k x) = 0)
    (g : ∀ k, 0 < k → ∀ t ≥ U k, ∀ x : TensorPower R k A,
      𝒜.insertionTaylor α t (of R A k x) = 0) :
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

private theorem vanish_one {t : ℕ}
    (h : ∀ x : TensorPower R 0 A, 𝒜.insertionTaylor α t (of R A 0 x) = 0) :
    𝒜.insertionTaylor α t 1 = 0 := by
  rw [one_eq_of_zero]
  exact h _

/-- For each tensor word, all sufficiently high insertion counts give zero.
The cutoff may depend on the word. -/
theorem IsArityInsertionBound.exists_word_cutoff (h : 𝒜.IsArityInsertionBound α T)
    (w : TensorWords R A) : ∃ K, ∀ t ≥ K, 𝒜.insertionTaylor α t w = 0 := by
  obtain ⟨n, hn⟩ := ReducedTensorWords.exists_mem_filtration R A (reducedProjection R A w)
  refine ⟨partialSups T n, fun t ht ↦ ?_⟩
  have hT (k : ℕ) (hk : k ≤ n) : T k ≤ t := (le_partialSups_of_le T hk).trans ht
  rw [← reducedInclusion_reducedProjection_add_algebraMap_counit R A w, map_add,
    vanish_reduced (fun k _ hk ↦ h k t (hT k hk)) hn,
    Algebra.algebraMap_eq_smul_one, map_smul, vanish_one (h 0 t (hT 0 (Nat.zero_le n))),
    smul_zero, add_zero]

-- The constant coefficient matters here: the coderivation of one summand can increase length.
private theorem vanish_inner {n t : ℕ}
    (h : ∀ k ≤ n, ∀ x : TensorPower R k A, 𝒜.insertionTaylor α t (of R A k x) = 0)
    {z : ReducedTensorWords R A}
    (hz : z ∈ ReducedTensorWords.filtration R A n) :
    gradedCoderiv (𝒜.grading.shift 1) (𝒜.insertionTaylor α t) 1
      (reducedInclusion R A z) = 0 := by
  rw [gradedCoderiv_of_map_one_eq_zero _ (vanish_one (h 0 (Nat.zero_le n))),
    extendReduced_reducedInclusion,
    ReducedTensorWords.gradedCoderiv_apply_eq_of_mem_filtration _ 1 (F' := 0)
      (fun _ hw ↦ vanish_reduced (fun k _ ↦ h k) hw) hz,
    ReducedTensorWords.gradedCoderiv_zero_left, LinearMap.zero_apply, map_zero]

-- Fix the inner cutoff first. The outer cutoff must also cover the finitely many
-- intermediate words, whose lengths need not be bounded by the original input length.
private theorem exists_outer_cutoff (h : 𝒜.IsArityInsertionBound α T)
    (ha : (𝒜.grading.shift 1).koszulTwist 1 α = α) {n K : ℕ} (hK : ∀ k ≤ n, T k ≤ K)
    {z : ReducedTensorWords R A} (hz : z ∈ ReducedTensorWords.filtration R A n) :
    ∃ L, K ≤ L ∧ (∑ u ∈ Finset.range L, 𝒜.insertionTaylor α u)
      (gradedCoderiv (𝒜.grading.shift 1) (∑ v ∈ Finset.range K, 𝒜.insertionTaylor α v) 1
        (reducedInclusion R A z)) = 0 := by
  let E (v : ℕ) := gradedCoderiv (𝒜.grading.shift 1) (𝒜.insertionTaylor α v) 1
    (reducedInclusion R A z)
  choose B hB using fun v ↦ h.exists_word_cutoff (E v)
  let L := max K (partialSups B K)
  have hs (u v : ℕ) (huv : L ≤ u ∨ K ≤ v) : 𝒜.insertionTaylor α u (E v) = 0 := by
    by_cases hv : K ≤ v
    · have he : E v = 0 := vanish_inner (fun k hk ↦ h k v ((hK k hk).trans hv)) hz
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
  have hK : ∀ k ≤ n, T k ≤ K + 1 :=
    fun k hk ↦ (le_partialSups_of_le T hk).trans ((le_max_left B M).trans (Nat.le_succ K))
  have hc := hα.sum_insertionTaylor_one_of_m_eq_zero (K := K) fun m hm ↦
    hM m ((le_max_right B M).trans ((Nat.le_succ K).trans hm))
  have ha : (𝒜.grading.shift 1).koszulTwist 1 α = α :=
    (𝒜.grading.shift 1).koszulTwist_apply_of_mem_zero
      (by rw [InternalGrading.shift_piece, zero_add]; exact hα.mem_piece_one) 1
  obtain ⟨L, hL, he⟩ := exists_outer_cutoff h ha hK hz
  rw [gradedCoderiv_of_map_one_eq_zero _ hc, sum_insertionTaylor_comp_reducedInclusion,
    extendReduced_reducedInclusion, ← LinearMap.comp_apply
      (∑ v ∈ Finset.range L, 𝒜.insertionTaylor α v) (reducedInclusion R A),
    sum_insertionTaylor_comp_reducedInclusion] at he
  have hi := ReducedTensorWords.gradedCoderiv_apply_eq_of_mem_filtration
    (𝒜.grading.shift 1) 1 (F := 𝒜.arityTwistTaylor α T) (F' := 𝒜.twistTaylor α (K + 1))
    (fun _ hw ↦ arityTwistTaylor_eq_of_mem_filtration (fun k _ _ ↦ h k)
      (fun k _ ↦ hK k) hw) hz
  rw [LinearMap.comp_apply, LinearMap.zero_apply, hi,
    arityTwistTaylor_eq_of_mem_filtration (fun k _ _ ↦ h k)
      (fun k _ hk ↦ (hK k hk).trans hL)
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
  rw [arityTwist_taylor, arityTwist_taylor,
    arityTwistTaylor_eq (fun k _ ↦ h k) (fun k _ ↦ g k)]

/-- Constant cutoffs recover the uniform Maurer–Cartan twist. -/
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
