/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.Crystal.Operators
public import TauCeti.QuantumGroups.HalfAlgebra.Grading

import TauCeti.Algebra.DirectSum.Internal
import TauCeti.Algebra.DirectSum.Lowering

/-!
# The multidegree of Kashiwara's operators on the half algebra

Let `f` be Lusztig's half algebra over a field `K` for a symmetric bicharacter `χ`, graded by the
multidegrees `ν : I →₀ ℕ`. Fix an index `i` and a parameter `t` with `χ i i = t²` such that all
quantum factorials `[n]_t!` are nonzero, as in the definition of the string decomposition
`P = Σₙ θᵢ^(n) Pₙ`, `Lᵢ Pₙ = 0`, and of Kashiwara's operators on `f`.

The string decomposition respects the grading: the kernel of `Lᵢ` is a graded subspace, and `P` has
multidegree `ν` exactly when each nonzero `Pₙ` has multidegree `ν - n αᵢ`. It follows that the
operator `halfKashiwaraF`, usually written as `fᵢ` with a tilde, raises the multidegree by `αᵢ`,
that `halfKashiwaraE`, usually written as `eᵢ` with a tilde, lowers it by `αᵢ` and vanishes in the
multidegrees `ν` with `νᵢ = 0`, and that both operators commute with the projections to the
components, up to this shift. In particular the `n`-th iterate of `halfKashiwaraE` vanishes in
multidegree `ν` for `n > νᵢ`, so `halfKashiwaraE` is locally nilpotent.

## Main results

* `TauCeti.decompose_mem_halfRemoveKer`: the components of an element of `ker Lᵢ` are in `ker Lᵢ`.
* `TauCeti.halfGradedPiece_eq_span_quantumDividedPower_mul`: the component of multidegree `ν` is
  spanned by the `θᵢ^(n) c` with `c ∈ ker Lᵢ` of multidegree `ν - n αᵢ`.
* `TauCeti.halfStringMap_mem_halfGradedPiece_iff`: a string decomposition has multidegree `ν` if and
  only if its nonzero terms do. One direction is
  `TauCeti.halfStringEquiv_symm_apply_mem_halfGradedPiece` and
  `TauCeti.halfStringEquiv_symm_apply_eq_zero`, on the coefficients `Pₙ`.
* `TauCeti.halfKashiwaraF_mem_halfGradedPiece`, `TauCeti.halfKashiwaraE_mem_halfGradedPiece`,
  `TauCeti.halfKashiwaraE_eq_zero_of_mem_halfGradedPiece`: the multidegree of
  `halfKashiwaraF P` and `halfKashiwaraE P`.
* `TauCeti.decompose_halfKashiwaraF`, `TauCeti.decompose_halfKashiwaraE`: the components of
  `halfKashiwaraF P` and `halfKashiwaraE P`.
* `TauCeti.iterate_halfKashiwaraE_eq_zero_of_mem_halfGradedPiece`: the vanishing of the
  iterates of `halfKashiwaraE`.

## References

* M. Kashiwara, *On crystal bases of the q-analogue of universal enveloping algebras*, Duke
  Math. J. 63 (1991), §3.
-/

public section

noncomputable section

namespace TauCeti

open Finsupp (single)

/-! ### The kernel of `Lᵢ` -/

/-- The multidegree components of an element of `ker Lᵢ` lie in `ker Lᵢ`. -/
theorem decompose_mem_halfRemoveKer {R I : Type*} [CommRing R] [DecidableEq I] {χ : I → I → R}
    {hχ : ∀ i j, χ i j = χ j i} {i : I} {c : Half χ hχ} (hc : c ∈ halfRemoveKer χ hχ i)
    (ν : I →₀ ℕ) :
    (DirectSum.decompose (halfGradedPiece χ hχ) c ν : Half χ hχ) ∈ halfRemoveKer χ hχ i := by
  rw [mem_halfRemoveKer] at hc ⊢
  by_cases hν : ν i = 0
  · exact halfRemove_eq_zero_of_mem_halfGradedPiece hν (SetLike.coe_mem _)
  · obtain ⟨μ, rfl⟩ : ∃ μ, ν = μ + single i 1 :=
      ⟨ν - single i 1, (tsub_add_cancel_of_le
        (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hν))).symm⟩
    rw [← decompose_halfRemove, hc, DirectSum.decompose_zero, DirectSum.zero_apply,
      ZeroMemClass.coe_zero]

variable {K I : Type*} [Field K] [DecidableEq I] {χ : I → I → K} {hχ : ∀ i j, χ i j = χ j i}
  {i : I} {t : K} {ν : I →₀ ℕ} {P : Half χ hχ}

local notation "𝒜" => halfGradedPiece χ hχ
local notation "θ^(" n ")" => quantumDividedPower t (halfGenerator χ hχ i) n

/-! ### The string decomposition -/

variable (χ hχ i t) in
/-- The divided power `θᵢ^(n)` has multidegree `n αᵢ`, for every parameter `t`. -/
theorem quantumDividedPower_halfGenerator_mem_halfGradedPiece (n : ℕ) :
    θ^(n) ∈ 𝒜 (single i n) := by
  simpa using quantumDividedPower_mem_graded t (halfGenerator_mem_halfGradedPiece χ hχ i) n

/-- **The string decomposition in a fixed multidegree.** If all `[n]_t!` are nonzero, then the
component of multidegree `ν` is spanned by the `θᵢ^(n) c` with `c ∈ ker Lᵢ` homogeneous of
multidegree `ν - n αᵢ`. -/
theorem halfGradedPiece_eq_span_quantumDividedPower_mul (hgen : ∀ n, quantumFactorial t n ≠ 0)
    (ν : I →₀ ℕ) :
    𝒜 ν = Submodule.span K {x | ∃ (n : ℕ) (μ : I →₀ ℕ) (c : Half χ hχ), μ + single i n = ν ∧
      c ∈ halfRemoveKer χ hχ i ∧ c ∈ 𝒜 μ ∧ θ^(n) * c = x} := by
  refine le_antisymm (fun P hP => ?_) (Submodule.span_le.2 ?_)
  · -- Write `P` as a sum of strings and take the component of multidegree `ν`.
    obtain ⟨cs, rfl⟩ := halfStringMap_surjective (i := i) hgen P
    rw [← DirectSum.decompose_of_mem_same 𝒜 hP]
    clear hP
    induction cs using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb =>
      rw [map_add, DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add]
      exact add_mem ha hb
    | single n c =>
      have hθ := quantumDividedPower_halfGenerator_mem_halfGradedPiece χ hχ i t n
      rw [halfStringMap_single]
      by_cases h : single i n ≤ ν
      · rw [DirectSum.coe_decompose_mul_of_left_mem_of_le 𝒜 hθ h]
        exact Submodule.subset_span ⟨n, ν - single i n, _, tsub_add_cancel_of_le h,
          decompose_mem_halfRemoveKer c.property _, SetLike.coe_mem _, rfl⟩
      · rw [DirectSum.coe_decompose_mul_of_left_mem_of_not_le 𝒜 hθ h]
        exact zero_mem _
  · rintro _ ⟨n, μ, c, rfl, -, hc, rfl⟩
    rw [add_comm]
    exact SetLike.mul_mem_graded
      (quantumDividedPower_halfGenerator_mem_halfGradedPiece χ hχ i t n) hc

variable (ht : χ i i = t ^ 2) (hgen : ∀ n, quantumFactorial t n ≠ 0)

/-- The coefficient at `n` of the string decomposition of an element of multidegree `μ + n αᵢ` has
multidegree `μ`. -/
theorem halfStringEquiv_symm_apply_mem_halfGradedPiece {n : ℕ} (hP : P ∈ 𝒜 (ν + single i n)) :
    ((halfStringEquiv χ hχ i ht hgen).symm P n : Half χ hχ) ∈ 𝒜 ν := by
  rw [halfGradedPiece_eq_span_quantumDividedPower_mul (i := i) hgen] at hP
  induction hP using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨m, μ, c, h, hc, hμ, rfl⟩ := hx
    rw [halfStringEquiv_symm_quantumDividedPower_mul ht hgen m ⟨c, hc⟩]
    rcases eq_or_ne m n with rfl | hmn
    · rwa [Finsupp.single_eq_same, ← add_right_cancel h]
    · rw [Finsupp.single_eq_of_ne hmn.symm]
      exact zero_mem _
  | zero => simp
  | add x y _ _ hx hy => simpa using add_mem hx hy
  | smul a x _ hx => simpa using Submodule.smul_mem _ a hx

/-- The string decomposition of an element of multidegree `ν` has no terms `θᵢ^(n) Pₙ` with
`n > νᵢ`. -/
theorem halfStringEquiv_symm_apply_eq_zero {n : ℕ} (hn : ν i < n) (hP : P ∈ 𝒜 ν) :
    (halfStringEquiv χ hχ i ht hgen).symm P n = 0 := by
  rw [halfGradedPiece_eq_span_quantumDividedPower_mul (i := i) hgen] at hP
  induction hP using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨m, μ, c, rfl, hc, -, rfl⟩ := hx
    rw [halfStringEquiv_symm_quantumDividedPower_mul ht hgen m ⟨c, hc⟩]
    refine Finsupp.single_eq_of_ne fun h => ?_
    simp [h] at hn
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul a x _ hx => simp [hx]

include ht hgen in
/-- **The string decomposition respects the multidegree.** If `χ i i = t²` and all `[n]_t!` are
nonzero, then a sum `Σₙ θᵢ^(n) Pₙ` with `Pₙ ∈ ker Lᵢ` has multidegree `ν` if and only if each
nonzero `Pₙ` has multidegree `ν - n αᵢ`; in particular `Pₙ = 0` for `n > νᵢ`. -/
theorem halfStringMap_mem_halfGradedPiece_iff
    {cs : ℕ →₀ Subalgebra.toSubmodule (halfRemoveKer χ hχ i)} :
    halfStringMap χ hχ i t cs ∈ 𝒜 ν ↔
      ∀ n, cs n ≠ 0 → ∃ μ, μ + single i n = ν ∧ (cs n : Half χ hχ) ∈ 𝒜 μ := by
  constructor
  · intro h n hn
    have hcs : (halfStringEquiv χ hχ i ht hgen).symm (halfStringMap χ hχ i t cs) = cs := by
      rw [← coe_halfStringEquiv ht hgen, LinearEquiv.symm_apply_apply]
    have hle : single i n ≤ ν := by
      rw [Finsupp.single_le_iff]
      by_contra! hlt
      exact hn (by rw [← hcs, halfStringEquiv_symm_apply_eq_zero ht hgen hlt h])
    refine ⟨ν - single i n, tsub_add_cancel_of_le hle, ?_⟩
    rw [← tsub_add_cancel_of_le hle] at h
    simpa only [hcs] using halfStringEquiv_symm_apply_mem_halfGradedPiece ht hgen h
  · intro h
    rw [halfStringMap_apply]
    refine sum_mem fun n hn => ?_
    obtain ⟨μ, rfl, hμ⟩ := h n (Finsupp.mem_support_iff.1 hn)
    rw [add_comm]
    exact SetLike.mul_mem_graded
      (quantumDividedPower_halfGenerator_mem_halfGradedPiece χ hχ i t n) hμ

/-! ### Kashiwara's operators -/

/-- **`halfKashiwaraF` raises the multidegree by `αᵢ`.** -/
theorem halfKashiwaraF_mem_halfGradedPiece (hP : P ∈ 𝒜 ν) :
    halfKashiwaraF χ hχ i ht hgen P ∈ 𝒜 (ν + single i 1) := by
  rw [halfGradedPiece_eq_span_quantumDividedPower_mul (i := i) hgen] at hP
  induction hP using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨n, μ, c, rfl, hc, hμ, rfl⟩ := hx
    rw [halfKashiwaraF_quantumDividedPower_mul ht hgen hc, add_assoc, ← Finsupp.single_add,
      add_comm]
    exact SetLike.mul_mem_graded
      (quantumDividedPower_halfGenerator_mem_halfGradedPiece χ hχ i t (n + 1)) hμ
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx

/-- `halfKashiwaraE` vanishes in the multidegrees `ν` with `νᵢ = 0`. -/
theorem halfKashiwaraE_eq_zero_of_mem_halfGradedPiece (hν : ν i = 0) (hP : P ∈ 𝒜 ν) :
    halfKashiwaraE χ hχ i ht hgen P = 0 :=
  halfKashiwaraE_eq_zero_of_mem_halfRemoveKer ht hgen
    (mem_halfRemoveKer.2 (halfRemove_eq_zero_of_mem_halfGradedPiece hν hP))

/-- **`halfKashiwaraE` lowers the multidegree by `αᵢ`.** -/
theorem halfKashiwaraE_mem_halfGradedPiece (hP : P ∈ 𝒜 (ν + single i 1)) :
    halfKashiwaraE χ hχ i ht hgen P ∈ 𝒜 ν := by
  rw [halfGradedPiece_eq_span_quantumDividedPower_mul (i := i) hgen] at hP
  induction hP using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨n, μ, c, h, hc, hμ, rfl⟩ := hx
    cases n with
    | zero => simp [halfKashiwaraE_eq_zero_of_mem_halfRemoveKer ht hgen hc]
    | succ n =>
      obtain rfl : single i n + μ = ν := by
        rw [Finsupp.single_add, ← add_assoc] at h
        rw [add_comm, add_right_cancel h]
      rw [halfKashiwaraE_quantumDividedPower_succ_mul ht hgen hc]
      exact SetLike.mul_mem_graded
        (quantumDividedPower_halfGenerator_mem_halfGradedPiece χ hχ i t n) hμ
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx

/-- The `n`-th iterate of `halfKashiwaraE` vanishes in multidegree `ν` for `n > νᵢ`. -/
theorem iterate_halfKashiwaraE_eq_zero_of_mem_halfGradedPiece {n : ℕ} (hn : ν i < n)
    (hP : P ∈ 𝒜 ν) : (halfKashiwaraE χ hχ i ht hgen)^[n] P = 0 :=
  DirectSum.iterate_eq_zero_of_mem_of_lower 𝒜 _
    (fun _ _ => halfKashiwaraE_mem_halfGradedPiece ht hgen)
    (fun _ _ => halfKashiwaraE_eq_zero_of_mem_halfGradedPiece ht hgen) hn hP

variable (ν P)

/-- The component of `halfKashiwaraF P` in multidegree `ν + αᵢ` is `halfKashiwaraF` of the component
of `P` in multidegree `ν`. -/
theorem decompose_halfKashiwaraF :
    (DirectSum.decompose 𝒜 (halfKashiwaraF χ hχ i ht hgen P) (ν + single i 1) : Half χ hχ) =
      halfKashiwaraF χ hχ i ht hgen (DirectSum.decompose 𝒜 P ν) :=
  (DirectSum.map_decompose_shift 𝒜 𝒜 (halfKashiwaraF χ hχ i ht hgen).toAddMonoidHom
    (· + single i 1) (add_left_injective _)
    (fun _ _ => halfKashiwaraF_mem_halfGradedPiece ht hgen) ν P).symm

variable {ν} in
/-- `halfKashiwaraF P` has no component in a multidegree `ν` with `νᵢ = 0`. -/
theorem decompose_halfKashiwaraF_eq_zero (hν : ν i = 0) :
    (DirectSum.decompose 𝒜 (halfKashiwaraF χ hχ i ht hgen P) ν : Half χ hχ) = 0 := by
  obtain ⟨Q, hQ⟩ := (range_halfKashiwaraF ht hgen).le (LinearMap.mem_range_self _ P)
  rw [← hQ, LinearMap.mulLeft_apply, ← GradedAlgebra.proj_apply]
  exact proj_halfGenerator_mul_eq_zero χ hχ hν Q

/-- The component of `halfKashiwaraE P` in multidegree `ν` is `halfKashiwaraE` of the component of
`P` in multidegree `ν + αᵢ`. -/
theorem decompose_halfKashiwaraE :
    (DirectSum.decompose 𝒜 (halfKashiwaraE χ hχ i ht hgen P) ν : Half χ hχ) =
      halfKashiwaraE χ hχ i ht hgen (DirectSum.decompose 𝒜 P (ν + single i 1)) :=
  DirectSum.decompose_map_of_lower 𝒜 _
    (fun _ _ => halfKashiwaraE_mem_halfGradedPiece ht hgen)
    (fun _ _ => halfKashiwaraE_eq_zero_of_mem_halfGradedPiece ht hgen) ν P

end TauCeti
