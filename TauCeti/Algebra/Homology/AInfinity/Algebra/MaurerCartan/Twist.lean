/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Algebra.CoaugmentedBar
public import TauCeti.Algebra.Homology.AInfinity.Algebra.MaurerCartan
public import TauCeti.LinearAlgebra.TensorCoalgebra.Coaugmented.Insertion
import TauCeti.Algebra.Module.LinearMap.BigOperators

/-!
# Twisting an `A∞` algebra by a Maurer--Cartan element

Let `α` be a Maurer--Cartan element of an `A∞` algebra `A`.  The **twisted** operations insert
copies of `α` in all possible ways: on the suspended bar construction, the twisted Taylor map is

`b^α (x₁ ⋯ xₙ) = ∑_{k₀, …, kₙ} b (α^{k₀} x₁ α^{k₁} ⋯ xₙ α^{kₙ})`,

where `b` is the Taylor map of `A`.  Since `α` has degree one, its suspension has degree zero, so
no Koszul signs arise in this suspended formula; unsuspended, the signs are those of
`TauCeti.AInfinityAlgebra.taylor_of_tprod`.  The arity-zero part of the same sum is the
Maurer--Cartan sum `∑ₖ b(α^k)`, which vanishes: this is what keeps the twisted structure uncurved.

On a bare graded module the sum over `k₀, …, kₙ` is infinite, so this file works in the
arity-nilpotent regime.  An **insertion bound** for `α` is a number `T` such that, for every
`t ≥ T`, `b` vanishes on the sum of all the insertions of `t` copies of `α` into any word
(`TauCeti.AInfinityAlgebra.IsInsertionBound`).  Then the twisted Taylor map is the finite sum of the
terms with fewer than `T` insertions, `TauCeti.AInfinityAlgebra.twistTaylor`.  Every algebra whose
operations vanish above some arity, in particular every DG algebra, admits an insertion bound for
every element (`TauCeti.AInfinityAlgebra.isInsertionBound_of_m_eq_zero`).

The twisted Taylor map satisfies the bar equation, so it defines an `A∞` algebra
`TauCeti.AInfinityAlgebra.twist`.  The proof does not expand the Stasheff identities.  Writing
`Insₜ` for the insertion of `t` copies of `α` into tensor words, the coderivation `Eᵥ` with Taylor
map `b ∘ Insᵥ` satisfies `b̂ ∘ Insₜ = ∑_{u + v = t} Insᵤ ∘ Eᵥ`, where `b̂` is the bar differential
(`TauCeti.TensorWords.IsGradedCoderivation.comp_insertions`).  The twisted bar differential is
`∑ᵥ Eᵥ` up to the curvature term inserting the Maurer--Cartan sum, which vanishes, so the twisted
Taylor map after the twisted bar differential is `∑ₜ b ∘ b̂ ∘ Insₜ`, which vanishes because `b̂`
squares to zero
(`TauCeti.TensorWords.IsGradedCoderivation.sum_insertions_comp_gradedCoderiv_eq_zero`, shared with
the curved deformation).

For a DG algebra the twist is the familiar one: the twisted differential is
`d^α x = d x - α x + (-1)^|x| x α`, that is `d - [α, -]`, and the product is unchanged.

## Main definitions

* `TauCeti.AInfinityAlgebra.insertionTaylor`: the Taylor map after inserting `t` copies of `α`,
  on all tensor words.
* `TauCeti.AInfinityAlgebra.IsInsertionBound`: the Taylor map vanishes after `t` insertions for
  every `t ≥ T`.
* `TauCeti.AInfinityAlgebra.twistTaylor`: the twisted Taylor map.
* `TauCeti.AInfinityAlgebra.twist`: the `A∞` algebra twisted by a Maurer--Cartan element.

## Main results

* `TauCeti.AInfinityAlgebra.twistTaylor_comp_gradedCoderiv_twistTaylor`: the twisted Taylor map
  satisfies the bar equation.
* `TauCeti.AInfinityAlgebra.twist_taylor`: the Taylor map of the twisted algebra.
* `TauCeti.AInfinityAlgebra.isInsertionBound_zero`: one is an insertion bound for zero.
* `TauCeti.AInfinityAlgebra.twist_zero`: twisting by zero gives back the algebra.
* `TauCeti.AInfinityAlgebra.isInsertionBound_of_m_eq_zero`: insertion bounds for algebras with
  bounded arity.
* `TauCeti.AInfinityAlgebra.insertionTaylor_of_eq_zero_of_m_eq_zero_of_block` bounds
  insertions when a sufficiently long consecutive block kills each operation.
* `TauCeti.IsNonUnitalDGAlgebra.twist_m_one_apply`,
  `TauCeti.IsNonUnitalDGAlgebra.twist_m_one_apply_of_mem` and
  `TauCeti.IsNonUnitalDGAlgebra.twist_m_two_apply`: the twisted differential and product of a DG
  algebra.

## References

* E. Getzler and J. D. S. Jones, *A-infinity algebras and the cyclic bar complex*, Sections 1--2.
* B. Keller, *Introduction to A-infinity algebras and modules*, Sections 3.6 and 7.6.
-/

public section

open scoped TensorProduct

universe uR uA

namespace TauCeti

namespace AInfinityAlgebra

open TensorWords

variable {R : Type uR} {A : Type uA} [CommRing R] [AddCommGroup A] [Module R A]
  (𝒜 : AInfinityAlgebra R A)

/-- The suspended Taylor map of `𝒜` after inserting `t` copies of `α`, on all tensor words:
`x₁ ⋯ xₙ ↦ ∑_{k₀ + ⋯ + kₙ = t} b (α^{k₀} x₁ α^{k₁} ⋯ xₙ α^{kₙ})`.  On the empty word it is
`b (α ⋯ α)`, the arity-`t` term of the suspended Maurer--Cartan sum. -/
noncomputable def insertionTaylor (α : A) (t : ℕ) : TensorWords R A →ₗ[R] A :=
  𝒜.taylor ∘ₗ reducedProjection R A ∘ₗ insertions R α t

theorem insertionTaylor_apply (α : A) (t : ℕ) (w : TensorWords R A) :
    𝒜.insertionTaylor α t w = 𝒜.taylor (reducedProjection R A (insertions R α t w)) :=
  (rfl)

/-- Inserting no copies of `α` gives back the Taylor map. -/
@[simp]
theorem insertionTaylor_zero (α : A) :
    𝒜.insertionTaylor α 0 = 𝒜.taylor ∘ₗ reducedProjection R A := by
  rw [insertionTaylor, insertions_zero, LinearMap.comp_id]

/-- An **insertion bound** for `α`: for every `t ≥ T`, the Taylor map vanishes on the sum of all the
insertions of `t` copies of `α` into any word, the empty word included, that is
`𝒜.insertionTaylor α t = 0`.  This makes the twisted operations, and the Maurer--Cartan sum,
finite sums. -/
def IsInsertionBound (α : A) (T : ℕ) : Prop :=
  ∀ t, T ≤ t → 𝒜.insertionTaylor α t = 0

theorem isInsertionBound_iff (α : A) (T : ℕ) :
    𝒜.IsInsertionBound α T ↔ ∀ t, T ≤ t → 𝒜.insertionTaylor α t = 0 :=
  Iff.rfl

/-- A single insertion of the zero letter already vanishes in every arity. -/
@[simp]
theorem isInsertionBound_zero : 𝒜.IsInsertionBound 0 1 := by
  intro t ht
  simp [insertionTaylor, zero_insertions (Nat.ne_of_gt ht)]

/-- The **twisted Taylor map**: the suspended Taylor map with fewer than `T` copies of `α` inserted
in all possible ways. -/
noncomputable def twistTaylor (α : A) (T : ℕ) : ReducedTensorWords R A →ₗ[R] A :=
  ∑ t ∈ Finset.range T, 𝒜.insertionTaylor α t ∘ₗ reducedInclusion R A

/-- Restricting the sum of insertion maps to reduced words gives the twisted Taylor map. -/
theorem sum_insertionTaylor_comp_reducedInclusion (α : A) (T : ℕ) :
    (∑ v ∈ Finset.range T, 𝒜.insertionTaylor α v) ∘ₗ reducedInclusion R A =
      𝒜.twistTaylor α T :=
  LinearMap.finsetSum_comp _ _ _

theorem twistTaylor_apply (α : A) (T : ℕ) (w : ReducedTensorWords R A) :
    𝒜.twistTaylor α T w = ∑ t ∈ Finset.range T, 𝒜.insertionTaylor α t (reducedInclusion R A w) := by
  rw [← sum_insertionTaylor_comp_reducedInclusion, LinearMap.comp_apply, LinearMap.sum_apply]

variable {𝒜}

/-- A larger number is an insertion bound too. -/
theorem IsInsertionBound.mono {α : A} {T T' : ℕ} (hT : 𝒜.IsInsertionBound α T) (h : T ≤ T') :
    𝒜.IsInsertionBound α T' :=
  fun t ht ↦ hT t (h.trans ht)

/-- The twisted Taylor map does not depend on the insertion bound: the sum with cutoff an insertion
bound `T` equals the sum with any larger cutoff `T'`. -/
theorem IsInsertionBound.twistTaylor_eq {α : A} {T T' : ℕ} (hT : 𝒜.IsInsertionBound α T)
    (hTT' : T ≤ T') : 𝒜.twistTaylor α T' = 𝒜.twistTaylor α T := by
  rw [twistTaylor, twistTaylor]
  exact Finset.eventually_constant_sum (fun t ht ↦ by rw [hT t ht, LinearMap.zero_comp]) hTT'

/-- The twisted Taylor map has degree one for the suspended grading. -/
theorem isHomogeneous_twistTaylor {α : A} (hα : α ∈ 𝒜.grading.piece 1) (T : ℕ) :
    LinearMap.IsHomogeneous (𝒜.twistTaylor α T)
      (ReducedTensorWords.gradedPiece (𝒜.grading.shift 1)) (𝒜.grading.shift 1).piece 1 := by
  rw [LinearMap.isHomogeneous_def]
  intro D w hw
  rw [twistTaylor_apply]
  refine Submodule.sum_mem _ fun t _ ↦ ?_
  rw [insertionTaylor_apply]
  have h₁ := insertions_mem_gradedPiece
    (by rwa [InternalGrading.shift_piece, zero_add] : α ∈ (𝒜.grading.shift 1).piece 0) t
    (mem_gradedPiece_of_reducedInclusion hw)
  have h₂ := (isHomogeneous_reducedProjection (𝒜.grading.shift 1)).map_mem h₁
  rw [mul_zero, add_zero, add_zero] at h₂
  exact (𝒜.taylor_isSuspension.isHomogeneous 𝒜.m_degree).map_mem h₂

/-! ### Vanishing by arity or by a block of inserted letters -/

variable (𝒜) in
/-- Inserting `t` copies of `α` into a word of length `n` gives words of length `n + t`, which the
Taylor map kills when the operation of that arity vanishes. -/
theorem insertionTaylor_comp_of_eq_zero_of_m_eq_zero (α : A) {n t : ℕ} (h : 𝒜.m (n + t) = 0) :
    𝒜.insertionTaylor α t ∘ₗ of R A n = 0 := by
  rcases Nat.eq_zero_or_pos (n + t) with h0 | hpos
  · obtain ⟨rfl, rfl⟩ : n = 0 ∧ t = 0 := by omega
    exact LinearMap.ext fun z ↦ by simp [reducedProjection_of_zero]
  · refine LinearMap.ext fun z ↦ ?_
    obtain ⟨y, hy⟩ := insertions_mem_range_of α t ⟨z, rfl⟩
    rw [LinearMap.comp_apply, insertionTaylor_apply, ← hy, LinearMap.zero_apply,
      reducedProjection_of_of_pos R A hpos]
    exact LinearMap.congr_fun (𝒜.taylor_comp_of_eq_zero_of_m_eq_zero ⟨n + t, hpos⟩ h) y

variable (𝒜) in
/-- `TauCeti.AInfinityAlgebra.insertionTaylor_comp_of_eq_zero_of_m_eq_zero`, applied to a word. -/
theorem insertionTaylor_of_eq_zero_of_m_eq_zero (α : A) {n t : ℕ} (h : 𝒜.m (n + t) = 0)
    (z : TensorPower R n A) : 𝒜.insertionTaylor α t (of R A n z) = 0 :=
  LinearMap.congr_fun (𝒜.insertionTaylor_comp_of_eq_zero_of_m_eq_zero α h) z

/-- Suppose a block of `N + 1` copies of `α` kills every operation and the Koszul twist
acts on `α` by a scalar, as for a sum of degrees of the same parity. For any input length
`n`, including zero, the Taylor sum for more than `(n + 1) * N` insertions vanishes. -/
theorem insertionTaylor_of_eq_zero_of_m_eq_zero_of_block {α : A} {c : R} {N : ℕ}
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

variable (𝒜) in
/-- **Algebras of bounded arity admit insertion bounds.**  If the operations of `𝒜` vanish above
arity `N`, then `N + 1` is an insertion bound for every element.  This covers DG algebras, with
`N = 2`. -/
theorem isInsertionBound_of_m_eq_zero {N : ℕ} (hN : ∀ n, N < n → 𝒜.m n = 0) (α : A) :
    𝒜.IsInsertionBound α (N + 1) := fun t ht ↦
  DirectSum.linearMap_ext R fun n ↦ by
    rw [← of_def, LinearMap.zero_comp]
    exact 𝒜.insertionTaylor_comp_of_eq_zero_of_m_eq_zero α (hN (n + t) (by omega))

/-! ### The bar equation -/

/-- On the empty word, the Taylor map after inserting `n + 1` copies of `α` is the Taylor map on the
word `α ⋯ α`. -/
@[simp]
theorem insertionTaylor_succ_apply_one (α : A) (n : ℕ) :
    𝒜.insertionTaylor α (n + 1) 1 =
      𝒜.taylor (ReducedTensorWords.of R A ⟨n + 1, n.succ_pos⟩
        (PiTensorProduct.tprod R fun _ ↦ α)) := by
  rw [insertionTaylor_apply, insertions_apply_one, cons_pow_apply_one_eq_of,
    reducedProjection_of_of_pos]

/-- On the empty word, inserting `n` copies of a degree-one element gives zero under the
Taylor map exactly when the corresponding operation vanishes on those copies. -/
theorem insertionTaylor_apply_one_eq_zero_iff {α : A} (hα : α ∈ 𝒜.grading.piece 1) (n : ℕ) :
    𝒜.insertionTaylor α n 1 = 0 ↔ 𝒜.m n (fun _ ↦ α) = 0 := by
  cases n with
  | zero => simp [𝒜.m_zero]
  | succ n =>
    rw [insertionTaylor_succ_apply_one, 𝒜.taylor_of_tprod_const hα _ n.succ_pos,
      negOnePowCast_smul_eq_zero_iff]

/-- The Maurer–Cartan equation cancels the constant term at any cutoff beyond which the
operations on copies of `α` vanish. No bound on insertions into nonempty words is needed. -/
theorem IsMaurerCartan.sum_insertionTaylor_one_of_m_eq_zero {α : A} (hα : 𝒜.IsMaurerCartan α)
    {K : ℕ} (hm : ∀ n, K + 1 ≤ n → 𝒜.m n (fun _ ↦ α) = 0) :
    (∑ v ∈ Finset.range (K + 1), 𝒜.insertionTaylor α v) 1 = 0 := by
  have he := ((isMaurerCartan_iff_taylor hm).mp hα).2
  rw [map_sum] at he
  rw [LinearMap.sum_apply, Finset.sum_range_succ']
  simp only [insertionTaylor_succ_apply_one, he, insertionTaylor_zero, LinearMap.comp_apply,
    reducedProjection_one, map_zero, add_zero]

/-- Under an insertion bound, the Maurer--Cartan equation says that the arity-zero part of the
twisted Taylor map vanishes. -/
theorem IsInsertionBound.sum_insertionTaylor_one {α : A} {T : ℕ}
    (hT : 𝒜.IsInsertionBound α T) (hα : 𝒜.IsMaurerCartan α) :
    ∑ v ∈ Finset.range T, 𝒜.insertionTaylor α v 1 = 0 := by
  have hm (n : ℕ) (hn : T + 1 ≤ n) : 𝒜.m n (fun _ ↦ α) = 0 := by
    rw [← insertionTaylor_apply_one_eq_zero_iff hα.mem_piece_one, hT n (by omega),
      LinearMap.zero_apply]
  rw [← Finset.eventually_constant_sum (fun v hv ↦ by rw [hT v hv, LinearMap.zero_apply])
    (Nat.le_succ T), ← LinearMap.sum_apply]
  exact hα.sum_insertionTaylor_one_of_m_eq_zero hm

/-- **The twisted Taylor map satisfies the bar equation**: for a Maurer--Cartan element `α` with an
insertion bound, the twisted Taylor map vanishes after its own graded Taylor expansion. -/
theorem twistTaylor_comp_gradedCoderiv_twistTaylor {α : A} (hα : 𝒜.IsMaurerCartan α) {T : ℕ}
    (hT : 𝒜.IsInsertionBound α T) :
    𝒜.twistTaylor α T ∘ₗ
        ReducedTensorWords.gradedCoderiv (𝒜.grading.shift 1) (𝒜.twistTaylor α T) 1 = 0 := by
  have ha : (𝒜.grading.shift 1).koszulTwist 1 α = α :=
    (𝒜.grading.shift 1).koszulTwist_apply_of_mem_zero
      (by rw [InternalGrading.shift_piece, zero_add]; exact hα.mem_piece_one) 1
  -- On all tensor words, the summed insertion Taylor maps vanish after their own coderivation,
  -- because the bar differential passes through the insertions of `α`.
  have h : (∑ v ∈ Finset.range T, 𝒜.insertionTaylor α v) ∘ₗ
      gradedCoderiv (𝒜.grading.shift 1) (∑ v ∈ Finset.range T, 𝒜.insertionTaylor α v) 1 = 0 :=
    𝒜.isGradedCoderivation_coaugmentedBarDifferential.sum_insertions_comp_gradedCoderiv_eq_zero
      (F := 𝒜.taylor ∘ₗ reducedProjection R A) ha
      𝒜.letter_reducedProjection_coaugmentedBarDifferential
      (LinearMap.ext 𝒜.taylor_reducedProjection_coaugmentedBarDifferential) hT
  -- By the Maurer--Cartan equation the summed Taylor map has no constant coefficient, so its
  -- coderivation is the extension of the twisted bar differential.
  have hc : (∑ v ∈ Finset.range T, 𝒜.insertionTaylor α v) 1 = 0 := by
    rw [LinearMap.sum_apply, hT.sum_insertionTaylor_one hα]
  refine LinearMap.ext fun z ↦ ?_
  have hz := LinearMap.congr_fun h (reducedInclusion R A z)
  rw [LinearMap.comp_apply, gradedCoderiv_of_map_one_eq_zero _ hc,
    extendReduced_reducedInclusion] at hz
  rwa [LinearMap.comp_apply, LinearMap.zero_apply, ← sum_insertionTaylor_comp_reducedInclusion]

/-! ### The twisted algebra -/

variable (𝒜) in
/-- **The `A∞` algebra twisted by a Maurer--Cartan element** `α` with insertion bound `T`: the same
graded module, with the twisted Taylor map `b^α (x₁ ⋯ xₙ) = ∑ b (α^{k₀} x₁ α^{k₁} ⋯ xₙ α^{kₙ})`. -/
noncomputable def twist (α : A) (hα : 𝒜.IsMaurerCartan α) (T : ℕ) (hT : 𝒜.IsInsertionBound α T) :
    AInfinityAlgebra R A :=
  ofTaylor 𝒜.grading (𝒜.twistTaylor α T) (isHomogeneous_twistTaylor hα.mem_piece_one T) <| by
    rw [ReducedTensorWords.gradedCoderiv_comp_self_eq_zero_iff
        (isHomogeneous_twistTaylor hα.mem_piece_one T) odd_one, ReducedTensorWords.brace_def]
    exact twistTaylor_comp_gradedCoderiv_twistTaylor hα hT

@[simp]
theorem twist_grading (α : A) (hα : 𝒜.IsMaurerCartan α) (T : ℕ) (hT : 𝒜.IsInsertionBound α T) :
    (𝒜.twist α hα T hT).grading = 𝒜.grading :=
  ofTaylor_grading _ _ _ _

/-- The Taylor map of the twisted algebra is the twisted Taylor map. -/
@[simp]
theorem twist_taylor (α : A) (hα : 𝒜.IsMaurerCartan α) (T : ℕ) (hT : 𝒜.IsInsertionBound α T) :
    (𝒜.twist α hα T hT).taylor = 𝒜.twistTaylor α T :=
  ofTaylor_taylor _ _ _ _

/-- The twisted algebra does not depend on the insertion bound. -/
theorem twist_eq_twist (α : A) (hα : 𝒜.IsMaurerCartan α) {T T' : ℕ}
    (hT : 𝒜.IsInsertionBound α T) (hT' : 𝒜.IsInsertionBound α T') :
    𝒜.twist α hα T' hT' = 𝒜.twist α hα T hT := by
  refine ext_of_taylor (by simp) ?_
  rw [twist_taylor, twist_taylor, ← hT'.twistTaylor_eq (le_max_right T T'),
    hT.twistTaylor_eq (le_max_left T T')]

/-- Twisting by zero gives back the algebra. -/
@[simp]
theorem twist_zero {T : ℕ} (hT : 𝒜.IsInsertionBound 0 T) :
    𝒜.twist 0 𝒜.isMaurerCartan_zero T hT = 𝒜 := by
  have h : 𝒜.twistTaylor 0 T = 𝒜.taylor := by
    rw [← hT.twistTaylor_eq (Nat.le_succ T), twistTaylor, Finset.sum_range_succ']
    simp [insertionTaylor, LinearMap.comp_assoc]
  exact ext_of_taylor (twist_grading ..) (by rw [twist_taylor, h])

end AInfinityAlgebra

/-! ### Twisting a DG algebra -/

namespace IsNonUnitalDGAlgebra

variable {R : Type uR} {A : Type uA} [CommRing R] [NonUnitalRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A] {𝒜 : ℤ → Submodule R A} [SetLike.GradedMul 𝒜]
  [DirectSum.Decomposition 𝒜] {d : A →ₗ[R] A}

open TensorWords AInfinityAlgebra

/-- In a DG algebra, the Taylor map vanishes once three copies of any element are inserted. -/
theorem isInsertionBound_toAInfinityAlgebra (h : IsNonUnitalDGAlgebra 𝒜 d) (α : A) :
    h.toAInfinityAlgebra.IsInsertionBound α 3 :=
  h.toAInfinityAlgebra.isInsertionBound_of_m_eq_zero (N := 2)
    (fun _ hn ↦ h.toAInfinityAlgebra_m_of_three_le hn) α

/-- **The twisted differential of a DG algebra** is `d - [α, -]`:
`d^α x = d x - α x + κ(x) α`, where `κ` is the Koszul sign `x ↦ (-1)^|x| x`. -/
theorem twist_m_one_apply (h : IsNonUnitalDGAlgebra 𝒜 d) {α : A}
    (hα : h.toAInfinityAlgebra.IsMaurerCartan α) (x : A) :
    (h.toAInfinityAlgebra.twist α hα 3 (h.isInsertionBound_toAInfinityAlgebra α)).m 1 ![x] =
      d x - α * x + (InternalGrading.ofDecomposition 𝒜).koszulTwist 1 x * α := by
  have hα1 : α ∈ 𝒜 1 := by
    simpa using hα.mem_piece_one
  have hins : h.toAInfinityAlgebra.insertionTaylor α 2 (cons R A x 1) = 0 := by
    rw [cons_one_eq_of]
    exact h.toAInfinityAlgebra.insertionTaylor_of_eq_zero_of_m_eq_zero α
      (h.toAInfinityAlgebra_m_of_three_le le_rfl) _
  rw [← taylor_ofLetter, twist_taylor, twistTaylor_apply, ← cons_one, Finset.sum_range_succ, hins,
    add_zero]
  -- Split off the words with one inserted letter before evaluating the one-letter word.
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, insertionTaylor_apply,
    insertions_cons, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton, pow_zero, pow_one, one_apply_eq_self, insertions_apply_one, map_add,
    reducedProjection_cons_cons_one, taylor_of_two]
  simp only [cons_one, reducedProjection_reducedInclusion, taylor_ofLetter,
    toAInfinityAlgebra_m_one_apply, toAInfinityAlgebra_m_two_apply, toAInfinityAlgebra_grading,
    InternalGrading.koszulTwist_ofDecomposition_apply_of_mem _ hα1, Matrix.cons_val_zero,
    Matrix.cons_val_one, one_mul, Int.negOnePow_one, Units.val_neg, Units.val_one, Int.cast_neg,
    Int.cast_one, neg_one_smul, neg_mul]
  abel

/-- **The twisted differential of a DG algebra** on an element `x` of degree `p`:
`d^α x = d x - α x + (-1)^p x α`. -/
theorem twist_m_one_apply_of_mem (h : IsNonUnitalDGAlgebra 𝒜 d) {α : A}
    (hα : h.toAInfinityAlgebra.IsMaurerCartan α) {p : ℤ} {x : A} (hx : x ∈ 𝒜 p) :
    (h.toAInfinityAlgebra.twist α hα 3 (h.isInsertionBound_toAInfinityAlgebra α)).m 1 ![x] =
      d x - α * x + ((p.negOnePow : ℤ) : R) • (x * α) := by
  rw [twist_m_one_apply, InternalGrading.koszulTwist_ofDecomposition_apply_of_mem _ hx, one_mul,
    smul_mul_assoc]

/-- **The twisted product of a DG algebra** is the product. -/
theorem twist_m_two_apply (h : IsNonUnitalDGAlgebra 𝒜 d) {α : A}
    (hα : h.toAInfinityAlgebra.IsMaurerCartan α) (x y : A) :
    (h.toAInfinityAlgebra.twist α hα 3 (h.isInsertionBound_toAInfinityAlgebra α)).m 2 ![x, y] =
      x * y := by
  set κ := (InternalGrading.ofDecomposition 𝒜).koszulTwist 1
  have h₂ := (h.toAInfinityAlgebra.twist α hα 3
    (h.isInsertionBound_toAInfinityAlgebra α)).taylor_of_two (κ x) y
  rw [twist_grading, toAInfinityAlgebra_grading, InternalGrading.koszulTwist_koszulTwist] at h₂
  -- Inserting letters into the two-letter word gives words of length at least three.
  have hins (t : ℕ) (ht : 1 ≤ t) : h.toAInfinityAlgebra.insertionTaylor α t (reducedInclusion R A
      (ReducedTensorWords.of R A (2 : ℕ+) (PiTensorProduct.tprod R ![κ x, y]))) = 0 :=
    (congrArg _ (reducedInclusion_of R A (2 : ℕ+) _)).trans
      (h.toAInfinityAlgebra.insertionTaylor_of_eq_zero_of_m_eq_zero α (n := 2)
        (h.toAInfinityAlgebra_m_of_three_le (by omega)) _)
  rw [← h₂, twist_taylor, twistTaylor_apply]
  simp [Finset.sum_range_succ, hins 1 le_rfl, hins 2 (by omega), taylor_of_two, κ,
    InternalGrading.koszulTwist_koszulTwist]

end IsNonUnitalDGAlgebra

end TauCeti
