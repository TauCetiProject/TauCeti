/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Algebra.MaurerCartan.Twist
public import TauCeti.LinearAlgebra.TensorCoalgebra.Filtration.GradedCoderivation
import TauCeti.Algebra.BigOperators.Finset.Range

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

variable {𝒜} {α : A} {T : ℕ → ℕ}

/-- A uniform bound supplies the constant family of cutoffs. -/
theorem IsInsertionBound.isArityInsertionBound {K : ℕ} (h : 𝒜.IsInsertionBound α K) :
    𝒜.IsArityInsertionBound α (fun _ ↦ K) := by
  intro n t ht x
  rw [(𝒜.isInsertionBound_iff α K).mp h t ht, LinearMap.zero_apply]

/-- Increasing the cutoffs preserves the bound. -/
theorem IsArityInsertionBound.mono {U : ℕ → ℕ} (h : 𝒜.IsArityInsertionBound α T)
    (hle : T ≤ U) : 𝒜.IsArityInsertionBound α U :=
  fun n t ht ↦ h n t ((hle n).trans ht)

/-- Agreement with a single truncation on any finite step of the length filtration. -/
theorem IsArityInsertionBound.arityTwistTaylor_eq_of_mem_filtration
    (h : 𝒜.IsArityInsertionBound α T) {n K : ℕ} (hK : ∀ k ≤ n, T k ≤ K)
    {z : ReducedTensorWords R A} (hz : z ∈ ReducedTensorWords.filtration R A n) :
    𝒜.arityTwistTaylor α T z = 𝒜.twistTaylor α K z := by
  have he : ReducedTensorWords.filtration R A n ≤
      LinearMap.eqLocus (𝒜.arityTwistTaylor α T) (𝒜.twistTaylor α K) := by
    rw [ReducedTensorWords.filtration_le_iff]
    rintro k hk _ ⟨x, rfl⟩
    rw [LinearMap.mem_eqLocus, arityTwistTaylor_of, twistTaylor_apply, reducedInclusion_of]
    exact (Finset.eventually_constant_sum (fun t ht ↦ h k.val t ht x) (hK k.val hk)).symm
  exact he hz

private theorem exists_cutoff (T : ℕ → ℕ) (n : ℕ) : ∃ K, ∀ k ≤ n, T k ≤ K :=
  ⟨(Finset.range (n + 1)).sup T, fun _ hk ↦ Finset.le_sup
    (f := T) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))⟩

/-- The twisted Taylor map is homogeneous of degree one for the suspended grading. -/
theorem IsArityInsertionBound.isHomogeneous_arityTwistTaylor
    (h : 𝒜.IsArityInsertionBound α T) (hα : α ∈ 𝒜.grading.piece 1) :
    LinearMap.IsHomogeneous (𝒜.arityTwistTaylor α T)
      (ReducedTensorWords.gradedPiece (𝒜.grading.shift 1)) (𝒜.grading.shift 1).piece 1 := by
  rw [LinearMap.isHomogeneous_def]
  intro p z hz
  obtain ⟨n, hn⟩ := ReducedTensorWords.exists_mem_filtration R A z
  obtain ⟨K, hK⟩ := exists_cutoff T n
  rw [h.arityTwistTaylor_eq_of_mem_filtration hK hn]
  exact (isHomogeneous_twistTaylor hα K).map_mem hz

/-! ### Finite support of the two insertion indices -/

private theorem vanish_reduced (h : 𝒜.IsArityInsertionBound α T)
    {n t : ℕ} (ht : ∀ k ≤ n, T k ≤ t) {z : ReducedTensorWords R A}
    (hz : z ∈ ReducedTensorWords.filtration R A n) :
    𝒜.insertionTaylor α t (reducedInclusion R A z) = 0 := by
  have he : ReducedTensorWords.filtration R A n ≤
      LinearMap.ker (𝒜.insertionTaylor α t ∘ₗ reducedInclusion R A) := by
    rw [ReducedTensorWords.filtration_le_iff]
    rintro k hk _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.comp_apply, reducedInclusion_of]
    exact h k.val t (ht k.val hk) x
  exact he hz

private theorem vanish_one (h : 𝒜.IsArityInsertionBound α T)
    {t : ℕ} (ht : T 0 ≤ t) : 𝒜.insertionTaylor α t 1 = 0 := by
  rw [one_eq_of_zero]
  exact h 0 t ht _

private theorem exists_word_cutoff (h : 𝒜.IsArityInsertionBound α T)
    (w : TensorWords R A) : ∃ K, ∀ t ≥ K, 𝒜.insertionTaylor α t w = 0 := by
  obtain ⟨n, hn⟩ := ReducedTensorWords.exists_mem_filtration R A (reducedProjection R A w)
  obtain ⟨K, hK⟩ := exists_cutoff T n
  refine ⟨K, fun t ht ↦ ?_⟩
  rw [← reducedInclusion_reducedProjection_add_algebraMap_counit R A w, map_add,
    vanish_reduced h (fun k hk ↦ (hK k hk).trans ht) hn,
    Algebra.algebraMap_eq_smul_one, map_smul, vanish_one h ((hK 0 (Nat.zero_le n)).trans ht),
    smul_zero, add_zero]

-- The constant coefficient matters here: the coderivation of one summand can increase length.
private theorem vanish_inner (h : 𝒜.IsArityInsertionBound α T)
    {n t : ℕ} (ht : ∀ k ≤ n, T k ≤ t) {z : ReducedTensorWords R A}
    (hz : z ∈ ReducedTensorWords.filtration R A n) :
    gradedCoderiv (𝒜.grading.shift 1) (𝒜.insertionTaylor α t) 1
      (reducedInclusion R A z) = 0 := by
  rw [gradedCoderiv_of_map_one_eq_zero _ (vanish_one h (ht 0 (Nat.zero_le n))),
    extendReduced_reducedInclusion]
  have he := ReducedTensorWords.gradedCoderiv_filtration_add_le (𝒜.grading.shift 1)
    (𝒜.insertionTaylor α t ∘ₗ reducedInclusion R A) 1
    (j := n) (fun _ hw ↦ vanish_reduced h ht hw) 0 ⟨z, by rwa [zero_add], rfl⟩
  rw [ReducedTensorWords.filtration_zero, Submodule.mem_bot] at he
  rw [he, map_zero]

private theorem insertion_antidiagonal (hα : α ∈ 𝒜.grading.piece 1)
    (k : ℕ) (w : TensorWords R A) :
    ∑ p ∈ Finset.antidiagonal k, 𝒜.insertionTaylor α p.1
      (gradedCoderiv (𝒜.grading.shift 1) (𝒜.insertionTaylor α p.2) 1 w) = 0 := by
  have ha : (𝒜.grading.shift 1).koszulTwist 1 α = α :=
    (𝒜.grading.shift 1).koszulTwist_apply_of_mem_zero
      (by rw [InternalGrading.shift_piece, zero_add]; exact hα) 1
  have he (v : ℕ) : 𝒜.insertionTaylor α v =
      (𝒜.taylor ∘ₗ reducedProjection R A) ∘ₗ insertions R α v :=
    LinearMap.ext fun x ↦ 𝒜.insertionTaylor_apply α v x
  simp only [he, LinearMap.comp_apply]
  have hD := 𝒜.isGradedCoderivation_coaugmentedBarDifferential
  exact hD.sum_antidiagonal_insertions_gradedCoderiv_eq_zero
      (F := 𝒜.taylor ∘ₗ reducedProjection R A) ha
      𝒜.letter_reducedProjection_coaugmentedBarDifferential
      (LinearMap.ext 𝒜.taylor_reducedProjection_coaugmentedBarDifferential) k w

-- Fix the inner cutoff first. The outer cutoff must also cover the finitely many
-- intermediate words, whose lengths need not be bounded by the original input length.
private theorem exists_outer_cutoff (h : 𝒜.IsArityInsertionBound α T)
    (hα : α ∈ 𝒜.grading.piece 1) {n K : ℕ} (hK : ∀ k ≤ n, T k ≤ K)
    {z : ReducedTensorWords R A} (hz : z ∈ ReducedTensorWords.filtration R A n) :
    ∃ L, K ≤ L ∧ (∑ u ∈ Finset.range L, 𝒜.insertionTaylor α u)
      (gradedCoderiv (𝒜.grading.shift 1) (∑ v ∈ Finset.range K, 𝒜.insertionTaylor α v) 1
        (reducedInclusion R A z)) = 0 := by
  let E (v : ℕ) := gradedCoderiv (𝒜.grading.shift 1) (𝒜.insertionTaylor α v) 1
    (reducedInclusion R A z)
  let B (v : ℕ) := (exists_word_cutoff h (E v)).choose
  have hB (v : ℕ) : ∀ t ≥ B v, 𝒜.insertionTaylor α t (E v) = 0 :=
    (exists_word_cutoff h (E v)).choose_spec
  let L := max K ((Finset.range K).sup B)
  have hs (u v : ℕ) (huv : L ≤ u ∨ K ≤ v) : 𝒜.insertionTaylor α u (E v) = 0 := by
    by_cases hv : K ≤ v
    · have he : E v = 0 := vanish_inner h (fun k hk ↦ (hK k hk).trans hv) hz
      rw [he, map_zero]
    · have hb : B v ≤ (Finset.range K).sup B :=
        Finset.le_sup (f := B) (Finset.mem_range.mpr (lt_of_not_ge hv))
      exact hB v u (hb.trans ((le_max_right _ _).trans (huv.resolve_right hv)))
  refine ⟨L, le_max_left _ _, ?_⟩
  rw [gradedCoderiv_sum, LinearMap.sum_apply]
  simp only [LinearMap.sum_apply, map_sum]
  exact (sum_range_add_antidiagonal_of_support L K
    (fun p ↦ 𝒜.insertionTaylor α p.1 (E p.2)) hs).symm.trans
    (Finset.sum_eq_zero fun k _ ↦ insertion_antidiagonal hα k (reducedInclusion R A z))

/-! ### Removing the empty blocks -/

private theorem sum_one_eq_zero (hα : 𝒜.IsMaurerCartan α) {K : ℕ}
    (hm : ∀ n, K + 1 ≤ n → 𝒜.m n (fun _ ↦ α) = 0) :
    (∑ v ∈ Finset.range (K + 1), 𝒜.insertionTaylor α v) 1 = 0 := by
  have he := ((isMaurerCartan_iff_taylor hm).mp hα).2
  rw [map_sum] at he
  rw [LinearMap.sum_apply, Finset.sum_range_succ']
  simp only [insertionTaylor_succ_apply_one, he, insertionTaylor_zero, LinearMap.comp_apply,
    reducedProjection_one, map_zero, add_zero]

private theorem restriction_sum (𝒜 : AInfinityAlgebra R A) (α : A) (K : ℕ) :
    (∑ v ∈ Finset.range K, 𝒜.insertionTaylor α v) ∘ₗ reducedInclusion R A =
      𝒜.twistTaylor α K := by
  refine LinearMap.ext fun z ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.sum_apply, twistTaylor_apply]

/-- The locally finite twisted Taylor map satisfies the reduced bar equation. -/
theorem IsArityInsertionBound.arityTwistTaylor_comp_gradedCoderiv
    (h : 𝒜.IsArityInsertionBound α T) (hα : 𝒜.IsMaurerCartan α) :
    𝒜.arityTwistTaylor α T ∘ₗ
      ReducedTensorWords.gradedCoderiv (𝒜.grading.shift 1) (𝒜.arityTwistTaylor α T) 1 = 0 := by
  refine LinearMap.ext fun z ↦ ?_
  obtain ⟨n, hz⟩ := ReducedTensorWords.exists_mem_filtration R A z
  obtain ⟨B, hB⟩ := exists_cutoff T n
  obtain ⟨M, hM, _⟩ := hα.exists_bound
  let K := max B M
  have hK : ∀ k ≤ n, T k ≤ K + 1 :=
    fun k hk ↦ (hB k hk).trans ((le_max_left B M).trans (Nat.le_succ K))
  have hc := sum_one_eq_zero hα (K := K) fun m hm ↦
    hM m ((le_max_right B M).trans ((Nat.le_succ K).trans hm))
  obtain ⟨L, hL, he⟩ := exists_outer_cutoff h hα.mem_piece_one hK hz
  rw [gradedCoderiv_of_map_one_eq_zero _ hc, restriction_sum,
    extendReduced_reducedInclusion, ← LinearMap.comp_apply
      (∑ v ∈ Finset.range L, 𝒜.insertionTaylor α v) (reducedInclusion R A),
    restriction_sum] at he
  have hi := ReducedTensorWords.gradedCoderiv_apply_eq_of_mem_filtration
    (𝒜.grading.shift 1) 1 (F := 𝒜.arityTwistTaylor α T) (F' := 𝒜.twistTaylor α (K + 1))
    (fun _ hw ↦ h.arityTwistTaylor_eq_of_mem_filtration hK hw) hz
  rw [LinearMap.comp_apply, LinearMap.zero_apply, hi,
    h.arityTwistTaylor_eq_of_mem_filtration (fun k hk ↦ (hK k hk).trans hL)
      (ReducedTensorWords.gradedCoderiv_mem_filtration _ _ _ hz)]
  exact he

/-- Twist by a Maurer–Cartan element with a finite insertion bound in each arity. -/
noncomputable def arityTwist (𝒜 : AInfinityAlgebra R A) (α : A) (hα : 𝒜.IsMaurerCartan α)
    (T : ℕ → ℕ) (h : 𝒜.IsArityInsertionBound α T) : AInfinityAlgebra R A :=
  ofTaylor 𝒜.grading (𝒜.arityTwistTaylor α T)
    (h.isHomogeneous_arityTwistTaylor hα.mem_piece_one) <| by
      rw [ReducedTensorWords.gradedCoderiv_comp_self_eq_zero_iff
        (h.isHomogeneous_arityTwistTaylor hα.mem_piece_one) odd_one, ReducedTensorWords.brace_def]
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
  rw [arityTwist_taylor, arityTwist_taylor]
  refine LinearMap.ext fun z ↦ ?_
  obtain ⟨n, hz⟩ := ReducedTensorWords.exists_mem_filtration R A z
  obtain ⟨K, hK⟩ := exists_cutoff T n
  obtain ⟨L, hL⟩ := exists_cutoff U n
  rw [h.arityTwistTaylor_eq_of_mem_filtration
    (fun k hk ↦ (hK k hk).trans (le_max_left K L)) hz,
    g.arityTwistTaylor_eq_of_mem_filtration (fun k hk ↦ (hL k hk).trans (le_max_right K L)) hz]

/-- Constant cutoffs recover the uniform Maurer–Cartan twist. -/
theorem arityTwist_eq_twist (hα : 𝒜.IsMaurerCartan α) {K : ℕ}
    (h : 𝒜.IsInsertionBound α K) :
    𝒜.arityTwist α hα (fun _ ↦ K) h.isArityInsertionBound = 𝒜.twist α hα K h := by
  refine ext_of_taylor (by simp) ?_
  rw [arityTwist_taylor, twist_taylor]
  refine LinearMap.ext fun z ↦ ?_
  obtain ⟨n, hz⟩ := ReducedTensorWords.exists_mem_filtration R A z
  exact h.isArityInsertionBound.arityTwistTaylor_eq_of_mem_filtration (fun _ _ ↦ le_rfl) hz

end TauCeti.AInfinityAlgebra
