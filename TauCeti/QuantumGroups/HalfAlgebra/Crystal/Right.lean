/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Equiv.Basic
public import TauCeti.QuantumGroups.HalfAlgebra.Crystal.Operators

/-!
# Kashiwara's operators for the strings on the right

Let `f` be Lusztig's half algebra over a field `K` for a symmetric bicharacter `χ`, with generators
`θⱼ`, left and right skew derivatives `Lᵢ` and `Rᵢ`, and let `t` be a parameter with `χ i i = t²`
and all `[n]_t!` nonzero. Kashiwara's operators `halfKashiwaraF`, `halfKashiwaraE` shift the strings
`θᵢ^(n) c` with `Lᵢ c = 0`. Their conjugates by the reversal, the anti-involution of `f` that fixes
the generators, shift the strings `c θᵢ^(n)` with `Rᵢ c = 0`. Kashiwara writes the reversal as `*`.

For `i ≠ j`, left multiplication by `θᵢ` commutes with right multiplication by `θⱼ` and with `Rⱼ`,
and `Lᵢ` commutes with them as well. It follows that the operators at `i` for the strings on the
left commute with the operators at `j` for the strings on the right.

The proofs transport the statements of `TauCeti.QuantumGroups.HalfAlgebra.Crystal.Operators` on
`halfKashiwaraF` and `halfKashiwaraE` through the reversal.

## Main definitions

* `TauCeti.halfKashiwaraFRight`, `TauCeti.halfKashiwaraERight`: the operators for the strings on the
  right.

## Main results

* `TauCeti.halfReverse_conj_halfKashiwaraF`, `TauCeti.halfReverse_conj_halfKashiwaraE`,
  `TauCeti.halfReverse_conj_halfKashiwaraFRight`, `TauCeti.halfReverse_conj_halfKashiwaraERight`:
  conjugation by the reversal exchanges the operators on the left with those on the right.
* `TauCeti.halfKashiwaraFRight_mul_quantumDividedPower`,
  `TauCeti.halfKashiwaraERight_mul_quantumDividedPower_succ`,
  `TauCeti.halfKashiwaraERight_eq_zero_of_mem_halfRemoveRightKer`: the operators on the strings.
* `TauCeti.eq_halfKashiwaraFRight`, `TauCeti.eq_halfKashiwaraERight`: these formulas determine the
  operators.
* `TauCeti.ker_halfKashiwaraERight`, `TauCeti.range_halfKashiwaraFRight`: the kernel is `ker Rᵢ`,
  and the image is `f θᵢ`.
* `TauCeti.halfKashiwaraFRight_apply_comm`, `TauCeti.halfKashiwaraERight_apply_comm`: a linear map
  that commutes with right multiplication by `θᵢ` and preserves `ker Rᵢ` commutes with the operators
  on the right.
* `TauCeti.halfKashiwaraF_halfKashiwaraFRight`, `TauCeti.halfKashiwaraE_halfKashiwaraFRight`,
  `TauCeti.halfKashiwaraF_halfKashiwaraERight`, `TauCeti.halfKashiwaraE_halfKashiwaraERight`: the
  operators at `i` on the left and at `j ≠ i` on the right commute.

## References

* M. Kashiwara, *The crystal base and Littelmann's refined Demazure character formula*, Duke
  Math. J. 71 (1993), for the conjugates of the operators by the anti-involution `*`.
-/

public section

noncomputable section

namespace TauCeti

variable {K I : Type*} [Field K] [DecidableEq I] (χ : I → I → K) (hχ : ∀ i j, χ i j = χ j i)
  (i : I) {t : K}

local notation "θ" => halfGenerator χ hχ
local notation "θ^(" n ")" => quantumDividedPower t (halfGenerator χ hχ i) n

/-! ### The operators for the strings on the right -/

section Right

variable (ht : χ i i = t ^ 2) (hgen : ∀ n, quantumFactorial t n ≠ 0)

/-- **Kashiwara's operator**, lowering, for the strings on the right: the conjugate of
`halfKashiwaraF` by the reversal. It maps `c θᵢ^(n)` to `c θᵢ^(n+1)` if `Rᵢ c = 0`
(`TauCeti.halfKashiwaraFRight_mul_quantumDividedPower`). -/
def halfKashiwaraFRight : Half χ hχ →ₗ[K] Half χ hχ :=
  (halfReverse χ hχ).conj (halfKashiwaraF χ hχ i ht hgen)

/-- **Kashiwara's operator**, raising, for the strings on the right: the conjugate of
`halfKashiwaraE` by the reversal. It maps `c θᵢ^(n+1)` to `c θᵢ^(n)` and `c` to `0` if `Rᵢ c = 0`
(`TauCeti.halfKashiwaraERight_mul_quantumDividedPower_succ`,
`TauCeti.halfKashiwaraERight_eq_zero_of_mem_halfRemoveRightKer`). -/
def halfKashiwaraERight : Half χ hχ →ₗ[K] Half χ hχ :=
  (halfReverse χ hχ).conj (halfKashiwaraE χ hχ i ht hgen)

variable {χ hχ i}

/-- The conjugate of `halfKashiwaraF` by the reversal is `halfKashiwaraFRight`. -/
@[simp]
theorem halfReverse_conj_halfKashiwaraF :
    (halfReverse χ hχ).conj (halfKashiwaraF χ hχ i ht hgen) = halfKashiwaraFRight χ hχ i ht hgen :=
  -- this conjugate is the definition of `halfKashiwaraFRight`
  (rfl)

/-- The conjugate of `halfKashiwaraFRight` by the reversal is `halfKashiwaraF`. -/
@[simp]
theorem halfReverse_conj_halfKashiwaraFRight :
    (halfReverse χ hχ).conj (halfKashiwaraFRight χ hχ i ht hgen) =
      halfKashiwaraF χ hχ i ht hgen := by
  rw [← halfReverse_conj_halfKashiwaraF, halfReverse_conj_conj]

theorem halfKashiwaraFRight_apply (x : Half χ hχ) : halfKashiwaraFRight χ hχ i ht hgen x =
    halfReverse χ hχ (halfKashiwaraF χ hχ i ht hgen (halfReverse χ hχ x)) := by
  rw [← halfReverse_conj_halfKashiwaraF, LinearEquiv.conj_apply_apply, halfReverse_symm]

/-- The conjugate of `halfKashiwaraE` by the reversal is `halfKashiwaraERight`. -/
@[simp]
theorem halfReverse_conj_halfKashiwaraE :
    (halfReverse χ hχ).conj (halfKashiwaraE χ hχ i ht hgen) = halfKashiwaraERight χ hχ i ht hgen :=
  -- this conjugate is the definition of `halfKashiwaraERight`
  (rfl)

/-- The conjugate of `halfKashiwaraERight` by the reversal is `halfKashiwaraE`. -/
@[simp]
theorem halfReverse_conj_halfKashiwaraERight :
    (halfReverse χ hχ).conj (halfKashiwaraERight χ hχ i ht hgen) =
      halfKashiwaraE χ hχ i ht hgen := by
  rw [← halfReverse_conj_halfKashiwaraE, halfReverse_conj_conj]

theorem halfKashiwaraERight_apply (x : Half χ hχ) : halfKashiwaraERight χ hχ i ht hgen x =
    halfReverse χ hχ (halfKashiwaraE χ hχ i ht hgen (halfReverse χ hχ x)) := by
  rw [← halfReverse_conj_halfKashiwaraE, LinearEquiv.conj_apply_apply, halfReverse_symm]

/-- The reversal intertwines `halfKashiwaraF` with `halfKashiwaraFRight`. -/
theorem halfReverse_halfKashiwaraF (x : Half χ hχ) :
    halfReverse χ hχ (halfKashiwaraF χ hχ i ht hgen x) =
      halfKashiwaraFRight χ hχ i ht hgen (halfReverse χ hχ x) := by
  rw [halfKashiwaraFRight_apply, halfReverse_halfReverse]

/-- The reversal intertwines `halfKashiwaraFRight` with `halfKashiwaraF`. -/
theorem halfReverse_halfKashiwaraFRight (x : Half χ hχ) :
    halfReverse χ hχ (halfKashiwaraFRight χ hχ i ht hgen x) =
      halfKashiwaraF χ hχ i ht hgen (halfReverse χ hχ x) := by
  rw [halfKashiwaraFRight_apply, halfReverse_halfReverse]

/-- The reversal intertwines `halfKashiwaraE` with `halfKashiwaraERight`. -/
theorem halfReverse_halfKashiwaraE (x : Half χ hχ) :
    halfReverse χ hχ (halfKashiwaraE χ hχ i ht hgen x) =
      halfKashiwaraERight χ hχ i ht hgen (halfReverse χ hχ x) := by
  rw [halfKashiwaraERight_apply, halfReverse_halfReverse]

/-- The reversal intertwines `halfKashiwaraERight` with `halfKashiwaraE`. -/
theorem halfReverse_halfKashiwaraERight (x : Half χ hχ) :
    halfReverse χ hχ (halfKashiwaraERight χ hχ i ht hgen x) =
      halfKashiwaraE χ hχ i ht hgen (halfReverse χ hχ x) := by
  rw [halfKashiwaraERight_apply, halfReverse_halfReverse]

variable {c : Half χ hχ}

/-- `halfKashiwaraFRight (c θᵢ^(n)) = c θᵢ^(n+1)` for `c ∈ ker Rᵢ`. -/
@[simp]
theorem halfKashiwaraFRight_mul_quantumDividedPower (hc : c ∈ halfRemoveRightKer χ hχ i) (n : ℕ) :
    halfKashiwaraFRight χ hχ i ht hgen (c * θ^(n)) = c * θ^(n + 1) := by
  rw [halfKashiwaraFRight_apply, halfReverse_mul, halfReverse_quantumDividedPower,
    halfReverse_generator, halfKashiwaraF_quantumDividedPower_mul ht hgen
      (halfReverse_mem_halfRemoveKer_iff.2 hc)]
  simp

/-- `halfKashiwaraERight (c θᵢ^(n+1)) = c θᵢ^(n)` for `c ∈ ker Rᵢ`. -/
@[simp]
theorem halfKashiwaraERight_mul_quantumDividedPower_succ (hc : c ∈ halfRemoveRightKer χ hχ i)
    (n : ℕ) : halfKashiwaraERight χ hχ i ht hgen (c * θ^(n + 1)) = c * θ^(n) := by
  rw [halfKashiwaraERight_apply, halfReverse_mul, halfReverse_quantumDividedPower,
    halfReverse_generator, halfKashiwaraE_quantumDividedPower_succ_mul ht hgen
      (halfReverse_mem_halfRemoveKer_iff.2 hc)]
  simp

/-- `halfKashiwaraERight` kills `ker Rᵢ`. -/
@[simp]
theorem halfKashiwaraERight_eq_zero_of_mem_halfRemoveRightKer (hc : c ∈ halfRemoveRightKer χ hχ i) :
    halfKashiwaraERight χ hχ i ht hgen c = 0 := by
  rw [halfKashiwaraERight_apply, halfKashiwaraE_eq_zero_of_mem_halfRemoveKer ht hgen
    (halfReverse_mem_halfRemoveKer_iff.2 hc), map_zero]

/-- `halfKashiwaraFRight θᵢ^(n) = θᵢ^(n+1)`. -/
@[simp]
theorem halfKashiwaraFRight_quantumDividedPower (n : ℕ) :
    halfKashiwaraFRight χ hχ i ht hgen (θ^(n)) = θ^(n + 1) := by
  simp [halfKashiwaraFRight_apply, halfReverse_quantumDividedPower]

/-- `halfKashiwaraERight θᵢ^(n+1) = θᵢ^(n)`. -/
@[simp]
theorem halfKashiwaraERight_quantumDividedPower_succ (n : ℕ) :
    halfKashiwaraERight χ hχ i ht hgen (θ^(n + 1)) = θ^(n) := by
  simp [halfKashiwaraERight_apply, halfReverse_quantumDividedPower]

/-- `halfKashiwaraFRight 1 = θᵢ`. -/
@[simp]
theorem halfKashiwaraFRight_one : halfKashiwaraFRight χ hχ i ht hgen 1 = θ i := by
  simp [halfKashiwaraFRight_apply]

/-- `halfKashiwaraERight 1 = 0`. -/
theorem halfKashiwaraERight_one : halfKashiwaraERight χ hχ i ht hgen 1 = 0 :=
  halfKashiwaraERight_eq_zero_of_mem_halfRemoveRightKer ht hgen (one_mem _)

/-- `halfKashiwaraERight θᵢ = 1`. -/
@[simp]
theorem halfKashiwaraERight_generator : halfKashiwaraERight χ hχ i ht hgen (θ i) = 1 := by
  simp [halfKashiwaraERight_apply]

section Unique

variable {g : Half χ hχ →ₗ[K] Half χ hχ}

/-- `halfKashiwaraFRight` is the only linear map with `c θᵢ^(n) ↦ c θᵢ^(n+1)` for `c ∈ ker Rᵢ`. -/
theorem eq_halfKashiwaraFRight
    (hg : ∀ (n : ℕ) (c : Half χ hχ), c ∈ halfRemoveRightKer χ hχ i →
      g (c * θ^(n)) = c * θ^(n + 1)) : g = halfKashiwaraFRight χ hχ i ht hgen := by
  rw [← halfReverse_conj_halfKashiwaraF, ← eq_halfKashiwaraF ht hgen
    (g := (halfReverse χ hχ).conj g) fun n c hc => by
      simp [LinearEquiv.conj_apply_apply, hg n _ (halfReverse_mem_halfRemoveRightKer_iff.2 hc)],
    halfReverse_conj_conj]

/-- `halfKashiwaraERight` is the only linear map with `c θᵢ^(n+1) ↦ c θᵢ^(n)` and `c ↦ 0` for
`c ∈ ker Rᵢ`. -/
theorem eq_halfKashiwaraERight (hg₀ : ∀ c ∈ halfRemoveRightKer χ hχ i, g c = 0)
    (hg : ∀ (n : ℕ) (c : Half χ hχ), c ∈ halfRemoveRightKer χ hχ i →
      g (c * θ^(n + 1)) = c * θ^(n)) : g = halfKashiwaraERight χ hχ i ht hgen := by
  rw [← halfReverse_conj_halfKashiwaraE, ← eq_halfKashiwaraE ht hgen
    (g := (halfReverse χ hχ).conj g)
    (fun c hc => by
      simp [LinearEquiv.conj_apply_apply, hg₀ _ (halfReverse_mem_halfRemoveRightKer_iff.2 hc)])
    fun n c hc => by
      simp [LinearEquiv.conj_apply_apply, hg n _ (halfReverse_mem_halfRemoveRightKer_iff.2 hc)],
    halfReverse_conj_conj]

end Unique

/-- `halfKashiwaraERight ∘ halfKashiwaraFRight` is the identity. -/
@[simp]
theorem halfKashiwaraERight_halfKashiwaraFRight (x : Half χ hχ) :
    halfKashiwaraERight χ hχ i ht hgen (halfKashiwaraFRight χ hχ i ht hgen x) = x := by
  simp [halfKashiwaraERight_apply, halfKashiwaraFRight_apply]

/-- `halfKashiwaraFRight` is injective, with left inverse `halfKashiwaraERight`. -/
theorem halfKashiwaraFRight_injective : Function.Injective (halfKashiwaraFRight χ hχ i ht hgen) :=
  Function.LeftInverse.injective (halfKashiwaraERight_halfKashiwaraFRight ht hgen)

/-- `halfKashiwaraERight` is surjective, with right inverse `halfKashiwaraFRight`. -/
theorem halfKashiwaraERight_surjective : Function.Surjective (halfKashiwaraERight χ hχ i ht hgen) :=
  Function.RightInverse.surjective (halfKashiwaraERight_halfKashiwaraFRight ht hgen)

/-- The kernel of `halfKashiwaraERight` is the kernel of `Rᵢ`. -/
theorem ker_halfKashiwaraERight : LinearMap.ker (halfKashiwaraERight χ hχ i ht hgen) =
    Subalgebra.toSubmodule (halfRemoveRightKer χ hχ i) := by
  ext x
  rw [LinearMap.mem_ker, halfKashiwaraERight_apply, LinearEquiv.map_eq_zero_iff,
    ← LinearMap.mem_ker, ker_halfKashiwaraE, Subalgebra.mem_toSubmodule,
    Subalgebra.mem_toSubmodule, halfReverse_mem_halfRemoveKer_iff]

/-- The image of `halfKashiwaraFRight` is `f θᵢ`. -/
theorem range_halfKashiwaraFRight : LinearMap.range (halfKashiwaraFRight χ hχ i ht hgen) =
    LinearMap.range (LinearMap.mulRight K (θ i)) := by
  rw [← halfReverse_conj_halfKashiwaraF, ← halfReverse_generator χ hχ i,
    ← halfReverse_conj_mulLeft]
  simp only [LinearEquiv.conj_apply, LinearEquiv.range_comp]
  simp only [LinearMap.range_comp, range_halfKashiwaraF]

/-- `halfKashiwaraFRight ∘ halfKashiwaraERight` is the identity on `f θᵢ`. -/
theorem halfKashiwaraFRight_halfKashiwaraERight {x : Half χ hχ}
    (hx : x ∈ LinearMap.range (LinearMap.mulRight K (θ i))) :
    halfKashiwaraFRight χ hχ i ht hgen (halfKashiwaraERight χ hχ i ht hgen x) = x := by
  rw [← range_halfKashiwaraFRight ht hgen] at hx
  obtain ⟨y, rfl⟩ := hx
  rw [halfKashiwaraERight_halfKashiwaraFRight]

end Right

/-! ### Linear maps that commute with the operators -/

section Comm

variable {χ hχ i} (ht : χ i i = t ^ 2) (hgen : ∀ n, quantumFactorial t n ≠ 0)
  {G : Module.End K (Half χ hχ)}

/-- Transport through the reversal of a criterion for commuting with an operator `T`. -/
private theorem halfReverse_conj_apply_comm {T : Module.End K (Half χ hχ)}
    (hT : ∀ {G : Module.End K (Half χ hχ)}, (∀ x, G (θ i * x) = θ i * G x) →
      (∀ c ∈ halfRemoveKer χ hχ i, G c ∈ halfRemoveKer χ hχ i) → ∀ x, T (G x) = G (T x))
    (hG : ∀ x, G (x * θ i) = G x * θ i)
    (hR : ∀ c ∈ halfRemoveRightKer χ hχ i, G c ∈ halfRemoveRightKer χ hχ i) (x : Half χ hχ) :
    (halfReverse χ hχ).conj T (G x) = G ((halfReverse χ hχ).conj T x) := by
  have h := hT (G := (halfReverse χ hχ).conj G)
    (fun x => by simp [LinearEquiv.conj_apply_apply, hG])
    (fun c hc => by
      rw [LinearEquiv.conj_apply_apply, halfReverse_symm, halfReverse_mem_halfRemoveKer_iff]
      exact hR _ (halfReverse_mem_halfRemoveRightKer_iff.2 hc)) (halfReverse χ hχ x)
  simpa [LinearEquiv.conj_apply_apply] using congrArg (halfReverse χ hχ) h

/-- A linear map that commutes with right multiplication by `θᵢ` and preserves `ker Rᵢ` commutes
with `halfKashiwaraFRight`. -/
theorem halfKashiwaraFRight_apply_comm (hG : ∀ x, G (x * θ i) = G x * θ i)
    (hR : ∀ c ∈ halfRemoveRightKer χ hχ i, G c ∈ halfRemoveRightKer χ hχ i) (x : Half χ hχ) :
    halfKashiwaraFRight χ hχ i ht hgen (G x) = G (halfKashiwaraFRight χ hχ i ht hgen x) := by
  rw [← halfReverse_conj_halfKashiwaraF]
  exact halfReverse_conj_apply_comm (halfKashiwaraF_apply_comm ht hgen ht hgen rfl) hG hR x

/-- A linear map that commutes with right multiplication by `θᵢ` and preserves `ker Rᵢ` commutes
with `halfKashiwaraERight`. -/
theorem halfKashiwaraERight_apply_comm (hG : ∀ x, G (x * θ i) = G x * θ i)
    (hR : ∀ c ∈ halfRemoveRightKer χ hχ i, G c ∈ halfRemoveRightKer χ hχ i) (x : Half χ hχ) :
    halfKashiwaraERight χ hχ i ht hgen (G x) = G (halfKashiwaraERight χ hχ i ht hgen x) := by
  rw [← halfReverse_conj_halfKashiwaraE]
  exact halfReverse_conj_apply_comm (halfKashiwaraE_apply_comm ht hgen ht hgen rfl) hG hR x

end Comm

/-! ### Different indices -/

section Ne

variable {χ hχ i} (ht : χ i i = t ^ 2) (hgen : ∀ n, quantumFactorial t n ≠ 0) {j : I} (hij : i ≠ j)
include hij

/-- For `i ≠ j`, `halfKashiwaraFRight` at `i` commutes with left multiplication by `θⱼ`. -/
theorem halfKashiwaraFRight_generator_mul_of_ne (x : Half χ hχ) :
    halfKashiwaraFRight χ hχ i ht hgen (θ j * x) = θ j * halfKashiwaraFRight χ hχ i ht hgen x :=
  halfKashiwaraFRight_apply_comm ht hgen (G := LinearMap.mulLeft K (θ j))
    (fun _ => (mul_assoc _ _ _).symm) (fun _ hc => mul_mem (by simp [hij]) hc) x

/-- For `i ≠ j`, `halfKashiwaraERight` at `i` commutes with left multiplication by `θⱼ`. -/
theorem halfKashiwaraERight_generator_mul_of_ne (x : Half χ hχ) :
    halfKashiwaraERight χ hχ i ht hgen (θ j * x) = θ j * halfKashiwaraERight χ hχ i ht hgen x :=
  halfKashiwaraERight_apply_comm ht hgen (G := LinearMap.mulLeft K (θ j))
    (fun _ => (mul_assoc _ _ _).symm) (fun _ hc => mul_mem (by simp [hij]) hc) x

/-- For `i ≠ j`, `halfKashiwaraFRight` at `i` commutes with the left skew derivative `Lⱼ`. -/
theorem halfKashiwaraFRight_halfRemove (x : Half χ hχ) :
    halfKashiwaraFRight χ hχ i ht hgen (halfRemove χ hχ j x) =
      halfRemove χ hχ j (halfKashiwaraFRight χ hχ i ht hgen x) := by
  simpa only [SigmaDerivation.coe_toLinearMap] using
    halfKashiwaraFRight_apply_comm ht hgen (G := (halfRemove χ hχ j).toLinearMap)
      (fun x => by simp [SigmaDerivation.leibniz, hij.symm])
      (fun c hc => by
        rw [mem_halfRemoveRightKer] at hc ⊢
        rw [SigmaDerivation.coe_toLinearMap, ← halfRemove_halfRemoveRight, hc, map_zero]) x

/-- For `i ≠ j`, `halfKashiwaraERight` at `i` commutes with the left skew derivative `Lⱼ`. -/
theorem halfKashiwaraERight_halfRemove (x : Half χ hχ) :
    halfKashiwaraERight χ hχ i ht hgen (halfRemove χ hχ j x) =
      halfRemove χ hχ j (halfKashiwaraERight χ hχ i ht hgen x) := by
  simpa only [SigmaDerivation.coe_toLinearMap] using
    halfKashiwaraERight_apply_comm ht hgen (G := (halfRemove χ hχ j).toLinearMap)
      (fun x => by simp [SigmaDerivation.leibniz, hij.symm])
      (fun c hc => by
        rw [mem_halfRemoveRightKer] at hc ⊢
        rw [SigmaDerivation.coe_toLinearMap, ← halfRemove_halfRemoveRight, hc, map_zero]) x

/-- For `i ≠ j`, `halfKashiwaraFRight` at `i` preserves `ker Lⱼ`. -/
theorem halfKashiwaraFRight_mem_halfRemoveKer {c : Half χ hχ} (hc : c ∈ halfRemoveKer χ hχ j) :
    halfKashiwaraFRight χ hχ i ht hgen c ∈ halfRemoveKer χ hχ j := by
  rw [mem_halfRemoveKer] at hc ⊢
  rw [← halfKashiwaraFRight_halfRemove _ _ hij, hc, map_zero]

/-- For `i ≠ j`, `halfKashiwaraERight` at `i` preserves `ker Lⱼ`. -/
theorem halfKashiwaraERight_mem_halfRemoveKer {c : Half χ hχ} (hc : c ∈ halfRemoveKer χ hχ j) :
    halfKashiwaraERight χ hχ i ht hgen c ∈ halfRemoveKer χ hχ j := by
  rw [mem_halfRemoveKer] at hc ⊢
  rw [← halfKashiwaraERight_halfRemove _ _ hij, hc, map_zero]

variable {s : K} (hs : χ j j = s ^ 2) (hgen' : ∀ n, quantumFactorial s n ≠ 0)

/-- For `i ≠ j`, `halfKashiwaraF` at `i` commutes with `halfKashiwaraFRight` at `j`. -/
theorem halfKashiwaraF_halfKashiwaraFRight (x : Half χ hχ) :
    halfKashiwaraF χ hχ i ht hgen (halfKashiwaraFRight χ hχ j hs hgen' x) =
      halfKashiwaraFRight χ hχ j hs hgen' (halfKashiwaraF χ hχ i ht hgen x) :=
  (halfKashiwaraFRight_apply_comm hs hgen' (halfKashiwaraF_mul_generator_of_ne ht hgen hij)
    (fun _ => halfKashiwaraF_mem_halfRemoveRightKer ht hgen hij) x).symm

/-- For `i ≠ j`, `halfKashiwaraE` at `i` commutes with `halfKashiwaraFRight` at `j`. -/
theorem halfKashiwaraE_halfKashiwaraFRight (x : Half χ hχ) :
    halfKashiwaraE χ hχ i ht hgen (halfKashiwaraFRight χ hχ j hs hgen' x) =
      halfKashiwaraFRight χ hχ j hs hgen' (halfKashiwaraE χ hχ i ht hgen x) :=
  (halfKashiwaraFRight_apply_comm hs hgen' (halfKashiwaraE_mul_generator_of_ne ht hgen hij)
    (fun _ => halfKashiwaraE_mem_halfRemoveRightKer ht hgen hij) x).symm

/-- For `i ≠ j`, `halfKashiwaraF` at `i` commutes with `halfKashiwaraERight` at `j`. -/
theorem halfKashiwaraF_halfKashiwaraERight (x : Half χ hχ) :
    halfKashiwaraF χ hχ i ht hgen (halfKashiwaraERight χ hχ j hs hgen' x) =
      halfKashiwaraERight χ hχ j hs hgen' (halfKashiwaraF χ hχ i ht hgen x) :=
  (halfKashiwaraERight_apply_comm hs hgen' (halfKashiwaraF_mul_generator_of_ne ht hgen hij)
    (fun _ => halfKashiwaraF_mem_halfRemoveRightKer ht hgen hij) x).symm

/-- For `i ≠ j`, `halfKashiwaraE` at `i` commutes with `halfKashiwaraERight` at `j`. -/
theorem halfKashiwaraE_halfKashiwaraERight (x : Half χ hχ) :
    halfKashiwaraE χ hχ i ht hgen (halfKashiwaraERight χ hχ j hs hgen' x) =
      halfKashiwaraERight χ hχ j hs hgen' (halfKashiwaraE χ hχ i ht hgen x) :=
  (halfKashiwaraERight_apply_comm hs hgen' (halfKashiwaraE_mul_generator_of_ne ht hgen hij)
    (fun _ => halfKashiwaraE_mem_halfRemoveRightKer ht hgen hij) x).symm

end Ne

end TauCeti
