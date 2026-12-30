/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Graded.LinearMap
public import TauCeti.QuantumGroups.HalfAlgebra.Crystal.Operators

import TauCeti.Algebra.DirectSum.Lowering
import TauCeti.QuantumGroups.HalfAlgebra.DividedPower

/-!
# The multidegree of Kashiwara's operators on the half algebra

Let `f` be Lusztig's half algebra over a field `K` for a symmetric bicharacter `χ`, graded by the
multidegrees `ν : I →₀ ℕ`. Fix an index `i` and a parameter `t` with `χ i i = t²` such that all
quantum factorials `[n]_t!` are nonzero, as in the definition of the string decomposition
`P = Σₙ θᵢ^(n) Pₙ`, `Lᵢ Pₙ = 0`, and of Kashiwara's operators on `f`.

The string decomposition respects the grading: the kernel of `Lᵢ` is a graded subspace, and `P` has
multidegree `ν` exactly when each nonzero `Pₙ` has a multidegree `μ` with `μ + n αᵢ = ν`; in
particular `Pₙ = 0` for `n > νᵢ`. It follows that the operator `halfKashiwaraF`, usually written as
`fᵢ` with a tilde, raises the multidegree by `αᵢ`, that `halfKashiwaraE`, usually written as `eᵢ`
with a tilde, lowers it by `αᵢ` and vanishes in the multidegrees `ν` with `νᵢ = 0`, and that both
operators commute with the projections to the components, up to this shift. In particular the `n`-th
iterate of `halfKashiwaraE` vanishes in multidegree `ν` for `n > νᵢ`, so `halfKashiwaraE` is locally
nilpotent.

## Main results

* `TauCeti.halfGradedPiece_eq_span_quantumDividedPower_mul`: the component of multidegree `ν` is
  spanned by the `θᵢ^(n) c` with `c ∈ ker Lᵢ` of a multidegree `μ` with `μ + n αᵢ = ν`. This needs
  only `[νᵢ]_t! ≠ 0`.
* `TauCeti.halfStringMap_mem_halfGradedPiece_iff`: a string decomposition has multidegree `ν` if and
  only if its nonzero terms do. One direction, `TauCeti.halfStringMap_mem_halfGradedPiece`, holds
  for every parameter `t`. The other is
  `TauCeti.halfStringEquiv_symm_apply_mem_halfGradedPiece` and
  `TauCeti.halfStringEquiv_symm_apply_eq_zero`, on the coefficients `Pₙ`.
* `TauCeti.halfKashiwaraF_mem_halfGradedPiece`, `TauCeti.halfKashiwaraE_mem_halfGradedPiece`,
  `TauCeti.halfKashiwaraE_eq_zero_of_mem_halfGradedPiece`: the multidegree of
  `halfKashiwaraF P` and `halfKashiwaraE P`.
* `TauCeti.isHomogeneous_halfKashiwaraF`: `halfKashiwaraF` as a homogeneous linear map.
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

variable {K I : Type*} [Field K] [DecidableEq I] {χ : I → I → K} {hχ : ∀ i j, χ i j = χ j i}
  {i : I} {t : K} {ν : I →₀ ℕ} {P : Half χ hχ}

local notation "𝒜" => halfGradedPiece χ hχ
local notation "θ^(" n ")" => quantumDividedPower t (halfGenerator χ hχ i) n

/-! ### The string decomposition -/

open scoped Pointwise in
/-- **The string decomposition in a fixed multidegree.** If `[νᵢ]_t!` is nonzero, then the component
of multidegree `ν` is spanned by the `θᵢ^(n) c` with `c ∈ ker Lᵢ` homogeneous of a multidegree `μ`
such that `μ + n αᵢ = ν`. -/
theorem halfGradedPiece_eq_span_quantumDividedPower_mul (hν : quantumFactorial t (ν i) ≠ 0) :
    𝒜 ν = Submodule.span K {x | ∃ (n : ℕ) (μ : I →₀ ℕ) (c : Half χ hχ), μ + single i n = ν ∧
      c ∈ halfRemoveKer χ hχ i ∧ c ∈ 𝒜 μ ∧ θ^(n) * c = x} := by
  refine le_antisymm (fun P hP => ?_) (Submodule.span_le.2 ?_)
  · -- `P` is a sum of terms `θᵢⁿ c` with `c ∈ ker Lᵢ`. Take their components of multidegree `ν`.
    have hP' : P ∈ Submodule.span K ((Submonoid.closure {halfGenerator χ hχ i} : Set (Half χ hχ)) *
        (halfRemoveKer χ hχ i : Set (Half χ hχ))) := by
      rw [← Submodule.span_mul_span, ← Algebra.adjoin_eq_span, ← Subalgebra.coe_toSubmodule,
        Submodule.span_eq, adjoin_halfGenerator_mul_halfRemoveKer_eq_top]
      exact Submodule.mem_top
    rw [← DirectSum.decompose_of_mem_same 𝒜 hP, ← GradedAlgebra.proj_apply]
    refine (Submodule.image_span_subset (GradedAlgebra.proj 𝒜 ν) _ _).2 ?_ ⟨P, hP', rfl⟩
    rintro _ ⟨_, ha, c, hc, rfl⟩
    obtain ⟨n, rfl⟩ := Submonoid.mem_closure_singleton.1 ha
    have hθ := halfGenerator_pow_mem_halfGradedPiece χ hχ i n
    simp only [GradedAlgebra.proj_apply]
    by_cases h : single i n ≤ ν
    · -- Here `n ≤ νᵢ`, so `[n]_t! ≠ 0` and `θᵢⁿ` is a multiple of `θᵢ^(n)`.
      have hn := quantumFactorial_ne_zero_of_le (Finsupp.single_le_iff.1 h) hν
      rw [DirectSum.coe_decompose_mul_of_left_mem_of_le 𝒜 hθ h,
        ← quantumFactorial_smul_quantumDividedPower hn (halfGenerator χ hχ i), smul_mul_assoc]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, ν - single i n, _,
        tsub_add_cancel_of_le h, decompose_mem_halfRemoveKer hc _, SetLike.coe_mem _, rfl⟩)
    · rw [DirectSum.coe_decompose_mul_of_left_mem_of_not_le 𝒜 hθ h]
      exact zero_mem _
  · rintro _ ⟨n, μ, c, rfl, -, hc, rfl⟩
    exact quantumDividedPower_halfGenerator_mul_mem_halfGradedPiece hc i t n

/-- A sum `Σₙ θᵢ^(n) Pₙ` with `Pₙ ∈ ker Lᵢ` has multidegree `ν` if each nonzero `Pₙ` has a
multidegree `μ` with `μ + n αᵢ = ν`. This holds for every parameter `t`. -/
theorem halfStringMap_mem_halfGradedPiece
    {cs : ℕ →₀ Subalgebra.toSubmodule (halfRemoveKer χ hχ i)}
    (h : ∀ n, cs n ≠ 0 → ∃ μ, μ + single i n = ν ∧ (cs n : Half χ hχ) ∈ 𝒜 μ) :
    halfStringMap χ hχ i t cs ∈ 𝒜 ν := by
  rw [halfStringMap_apply]
  refine sum_mem fun n hn => ?_
  obtain ⟨μ, rfl, hμ⟩ := h n (Finsupp.mem_support_iff.1 hn)
  exact quantumDividedPower_halfGenerator_mul_mem_halfGradedPiece hμ i t n

variable (ht : χ i i = t ^ 2) (hgen : ∀ n, quantumFactorial t n ≠ 0)

/-- Let `P` have multidegree `ν`. A subspace of `ker Lᵢ` that contains all `c ∈ ker Lᵢ` of a
multidegree `μ` with `μ + n αᵢ = ν` contains the coefficient at `n` of the string decomposition of
`P`. -/
private theorem halfStringEquiv_symm_apply_mem {n : ℕ} (hP : P ∈ 𝒜 ν)
    {N : Submodule K (Subalgebra.toSubmodule (halfRemoveKer χ hχ i))}
    (hN : ∀ μ, μ + single i n = ν → ∀ c : Subalgebra.toSubmodule (halfRemoveKer χ hχ i),
      (c : Half χ hχ) ∈ 𝒜 μ → c ∈ N) :
    (halfStringEquiv χ hχ i ht hgen).symm P n ∈ N := by
  rw [halfGradedPiece_eq_span_quantumDividedPower_mul (i := i) (hgen _)] at hP
  refine (Submodule.image_span_subset (FunLike.evalLinearMap K _ n ∘ₗ
    (halfStringEquiv χ hχ i ht hgen).symm.toLinearMap) _ N).2 ?_ ⟨P, hP, rfl⟩
  rintro _ ⟨m, μ, c, h, hc, hμ, rfl⟩
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, FunLike.evalLinearMap_apply]
  rw [halfStringEquiv_symm_quantumDividedPower_mul ht hgen m ⟨c, hc⟩]
  rcases eq_or_ne m n with rfl | hmn
  · rw [Finsupp.single_eq_same]
    exact hN μ h _ hμ
  · rw [Finsupp.single_eq_of_ne hmn.symm]
    exact zero_mem _

/-- The coefficient at `n` of the string decomposition of an element of multidegree `μ + n αᵢ` has
multidegree `μ`. -/
theorem halfStringEquiv_symm_apply_mem_halfGradedPiece {n : ℕ} (hP : P ∈ 𝒜 (ν + single i n)) :
    ((halfStringEquiv χ hχ i ht hgen).symm P n : Half χ hχ) ∈ 𝒜 ν :=
  halfStringEquiv_symm_apply_mem ht hgen hP
    (N := (𝒜 ν).comap (Subalgebra.toSubmodule (halfRemoveKer χ hχ i)).subtype)
    fun _ h _ hc => add_right_cancel h ▸ hc

/-- The string decomposition of an element of multidegree `ν` has no terms `θᵢ^(n) Pₙ` with
`n > νᵢ`. -/
theorem halfStringEquiv_symm_apply_eq_zero {n : ℕ} (hn : ν i < n) (hP : P ∈ 𝒜 ν) :
    (halfStringEquiv χ hχ i ht hgen).symm P n = 0 := by
  refine (Submodule.mem_bot K).1 (halfStringEquiv_symm_apply_mem ht hgen hP ?_)
  rintro μ rfl
  simp at hn

include ht hgen in
/-- **The string decomposition respects the multidegree.** If `χ i i = t²` and all `[n]_t!` are
nonzero, then a sum `Σₙ θᵢ^(n) Pₙ` with `Pₙ ∈ ker Lᵢ` has multidegree `ν` if and only if each
nonzero `Pₙ` has a multidegree `μ` with `μ + n αᵢ = ν`; in particular `Pₙ = 0` for `n > νᵢ`. -/
theorem halfStringMap_mem_halfGradedPiece_iff
    {cs : ℕ →₀ Subalgebra.toSubmodule (halfRemoveKer χ hχ i)} :
    halfStringMap χ hχ i t cs ∈ 𝒜 ν ↔
      ∀ n, cs n ≠ 0 → ∃ μ, μ + single i n = ν ∧ (cs n : Half χ hχ) ∈ 𝒜 μ := by
  refine ⟨fun h n hn => ?_, halfStringMap_mem_halfGradedPiece⟩
  have hcs : (halfStringEquiv χ hχ i ht hgen).symm (halfStringMap χ hχ i t cs) = cs := by
    rw [← coe_halfStringEquiv ht hgen, LinearEquiv.symm_apply_apply]
  have hle : single i n ≤ ν := by
    rw [Finsupp.single_le_iff]
    by_contra! hlt
    exact hn (by rw [← hcs, halfStringEquiv_symm_apply_eq_zero ht hgen hlt h])
  refine ⟨ν - single i n, tsub_add_cancel_of_le hle, ?_⟩
  rw [← tsub_add_cancel_of_le hle] at h
  simpa only [hcs] using halfStringEquiv_symm_apply_mem_halfGradedPiece ht hgen h

/-! ### Kashiwara's operators -/

/-- **`halfKashiwaraF` raises the multidegree by `αᵢ`.** -/
theorem halfKashiwaraF_mem_halfGradedPiece (hP : P ∈ 𝒜 ν) :
    halfKashiwaraF χ hχ i ht hgen P ∈ 𝒜 (ν + single i 1) := by
  rw [halfGradedPiece_eq_span_quantumDividedPower_mul (i := i) (hgen _)] at hP
  refine (Submodule.image_span_subset (halfKashiwaraF χ hχ i ht hgen) _ _).2 ?_ ⟨P, hP, rfl⟩
  rintro _ ⟨n, μ, c, rfl, hc, hμ, rfl⟩
  rw [halfKashiwaraF_quantumDividedPower_mul ht hgen hc, add_assoc, ← Finsupp.single_add]
  exact quantumDividedPower_halfGenerator_mul_mem_halfGradedPiece hμ i t (n + 1)

/-- If `χ i i = t²` and all `[n]_t!` are nonzero, then `halfKashiwaraF` is a homogeneous linear map
of degree `αᵢ`. -/
theorem isHomogeneous_halfKashiwaraF :
    (halfKashiwaraF χ hχ i ht hgen).IsHomogeneous 𝒜 𝒜 (single i 1) :=
  LinearMap.isHomogeneous_def.2 fun _ _ hP => halfKashiwaraF_mem_halfGradedPiece ht hgen hP

/-- `halfKashiwaraE` vanishes in the multidegrees `ν` with `νᵢ = 0`. -/
theorem halfKashiwaraE_eq_zero_of_mem_halfGradedPiece (hν : ν i = 0) (hP : P ∈ 𝒜 ν) :
    halfKashiwaraE χ hχ i ht hgen P = 0 :=
  halfKashiwaraE_eq_zero_of_mem_halfRemoveKer ht hgen
    (mem_halfRemoveKer.2 (halfRemove_eq_zero_of_mem_halfGradedPiece hν hP))

/-- **`halfKashiwaraE` lowers the multidegree by `αᵢ`.** -/
theorem halfKashiwaraE_mem_halfGradedPiece (hP : P ∈ 𝒜 (ν + single i 1)) :
    halfKashiwaraE χ hχ i ht hgen P ∈ 𝒜 ν := by
  rw [halfGradedPiece_eq_span_quantumDividedPower_mul (i := i) (hgen _)] at hP
  refine (Submodule.image_span_subset (halfKashiwaraE χ hχ i ht hgen) _ _).2 ?_ ⟨P, hP, rfl⟩
  rintro _ ⟨n, μ, c, h, hc, hμ, rfl⟩
  cases n with
  | zero => simp [halfKashiwaraE_eq_zero_of_mem_halfRemoveKer ht hgen hc]
  | succ n =>
    rw [Finsupp.single_add, ← add_assoc] at h
    rw [halfKashiwaraE_quantumDividedPower_succ_mul ht hgen hc, ← add_right_cancel h]
    exact quantumDividedPower_halfGenerator_mul_mem_halfGradedPiece hμ i t n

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
