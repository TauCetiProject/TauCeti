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

## Main definitions

* `TauCeti.halfKashiwaraFRight`, `TauCeti.halfKashiwaraERight`: the operators for the strings on the
  right.

## Main results

* `TauCeti.halfKashiwaraFRight_mul_quantumDividedPower`,
  `TauCeti.halfKashiwaraERight_mul_quantumDividedPower_succ`,
  `TauCeti.halfKashiwaraERight_eq_zero_of_mem_halfRemoveRightKer`: the operators on the strings.
* `TauCeti.eq_halfKashiwaraFRight`, `TauCeti.eq_halfKashiwaraERight`: these formulas determine the
  operators.
* `TauCeti.ker_halfKashiwaraERight`, `TauCeti.range_halfKashiwaraFRight`: the kernel is `ker Rᵢ`,
  and the image consists of the right multiples of `θᵢ`.
* `TauCeti.halfKashiwaraF_apply_comm`, `TauCeti.halfKashiwaraE_apply_comm`: a linear map that
  commutes with left multiplication by `θᵢ` and preserves `ker Lᵢ` commutes with `halfKashiwaraF`
  and `halfKashiwaraE`. The operators on the right have versions for `ker Rᵢ`.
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

theorem halfKashiwaraFRight_apply (x : Half χ hχ) : halfKashiwaraFRight χ hχ i ht hgen x =
    halfReverse χ hχ (halfKashiwaraF χ hχ i ht hgen (halfReverse χ hχ x)) := by
  rw [halfKashiwaraFRight, LinearEquiv.conj_apply_apply, halfReverse_symm]

theorem halfKashiwaraERight_apply (x : Half χ hχ) : halfKashiwaraERight χ hχ i ht hgen x =
    halfReverse χ hχ (halfKashiwaraE χ hχ i ht hgen (halfReverse χ hχ x)) := by
  rw [halfKashiwaraERight, LinearEquiv.conj_apply_apply, halfReverse_symm]

/-- The reversal intertwines `halfKashiwaraF` with `halfKashiwaraFRight`. -/
theorem halfReverse_halfKashiwaraF (x : Half χ hχ) :
    halfReverse χ hχ (halfKashiwaraF χ hχ i ht hgen x) =
      halfKashiwaraFRight χ hχ i ht hgen (halfReverse χ hχ x) := by
  rw [halfKashiwaraFRight_apply, halfReverse_halfReverse]

/-- The reversal intertwines `halfKashiwaraE` with `halfKashiwaraERight`. -/
theorem halfReverse_halfKashiwaraE (x : Half χ hχ) :
    halfReverse χ hχ (halfKashiwaraE χ hχ i ht hgen x) =
      halfKashiwaraERight χ hχ i ht hgen (halfReverse χ hχ x) := by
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
  rw [halfKashiwaraFRight, ← eq_halfKashiwaraF ht hgen (g := (halfReverse χ hχ).conj g)
    fun n c hc => by
      rw [LinearEquiv.conj_apply_apply, halfReverse_symm, halfReverse_mul,
        halfReverse_quantumDividedPower, halfReverse_generator,
        hg n _ (halfReverse_mem_halfRemoveRightKer_iff.2 hc)]
      simp [halfReverse_quantumDividedPower]]
  ext x
  simp [LinearEquiv.conj_apply_apply]

/-- `halfKashiwaraERight` is the only linear map with `c θᵢ^(n+1) ↦ c θᵢ^(n)` and `c ↦ 0` for
`c ∈ ker Rᵢ`. -/
theorem eq_halfKashiwaraERight (hg₀ : ∀ c ∈ halfRemoveRightKer χ hχ i, g c = 0)
    (hg : ∀ (n : ℕ) (c : Half χ hχ), c ∈ halfRemoveRightKer χ hχ i →
      g (c * θ^(n + 1)) = c * θ^(n)) : g = halfKashiwaraERight χ hχ i ht hgen := by
  rw [halfKashiwaraERight, ← eq_halfKashiwaraE ht hgen (g := (halfReverse χ hχ).conj g)
    (fun c hc => by
      rw [LinearEquiv.conj_apply_apply, halfReverse_symm,
        hg₀ _ (halfReverse_mem_halfRemoveRightKer_iff.2 hc), map_zero])
    fun n c hc => by
      rw [LinearEquiv.conj_apply_apply, halfReverse_symm, halfReverse_mul,
        halfReverse_quantumDividedPower, halfReverse_generator,
        hg n _ (halfReverse_mem_halfRemoveRightKer_iff.2 hc)]
      simp [halfReverse_quantumDividedPower]]
  ext x
  simp [LinearEquiv.conj_apply_apply]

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

/-- The image of `halfKashiwaraFRight` is the right multiples of `θᵢ`. -/
theorem range_halfKashiwaraFRight : LinearMap.range (halfKashiwaraFRight χ hχ i ht hgen) =
    LinearMap.range (LinearMap.mulRight K (θ i)) := by
  have h (y : Half χ hχ) : (∃ x, halfKashiwaraF χ hχ i ht hgen x = y) ↔ ∃ x, θ i * x = y := by
    simpa using SetLike.ext_iff.1 (range_halfKashiwaraF (χ := χ) (hχ := hχ) (i := i) ht hgen) y
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨z, hz⟩ := (h _).1 ⟨halfReverse χ hχ x, rfl⟩
    exact ⟨halfReverse χ hχ z, by simp [halfKashiwaraFRight_apply, ← hz]⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨z, hz⟩ := (h _).2 ⟨halfReverse χ hχ x, rfl⟩
    exact ⟨halfReverse χ hχ z, by simp [halfKashiwaraFRight_apply, hz]⟩

/-- `halfKashiwaraFRight ∘ halfKashiwaraERight` is the identity on the right multiples of `θᵢ`. -/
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

private theorem apply_quantumDividedPower_mul (hG : ∀ x, G (θ i * x) = θ i * G x) (n : ℕ)
    (x : Half χ hχ) : G (θ^(n) * x) = θ^(n) * G x := by
  have h : G (θ i ^ n * x) = θ i ^ n * G x := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_assoc, hG, ih, mul_assoc]
  simp only [quantumDividedPower_def, smul_mul_assoc, map_smul, h]

/-- A linear map that commutes with left multiplication by `θᵢ` and preserves `ker Lᵢ` commutes with
`halfKashiwaraF`. -/
theorem halfKashiwaraF_apply_comm (hG : ∀ x, G (θ i * x) = θ i * G x)
    (hL : ∀ c ∈ halfRemoveKer χ hχ i, G c ∈ halfRemoveKer χ hχ i) (x : Half χ hχ) :
    halfKashiwaraF χ hχ i ht hgen (G x) = G (halfKashiwaraF χ hχ i ht hgen x) := by
  refine LinearMap.congr_fun (half_linearMap_ext_quantumDividedPower_mul (i := i)
    (g := halfKashiwaraF χ hχ i ht hgen ∘ₗ G) (g' := G ∘ₗ halfKashiwaraF χ hχ i ht hgen) hgen
    fun n c hc => ?_) x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, apply_quantumDividedPower_mul hG,
    halfKashiwaraF_quantumDividedPower_mul ht hgen (hL c hc),
    halfKashiwaraF_quantumDividedPower_mul ht hgen hc, apply_quantumDividedPower_mul hG]

/-- A linear map that commutes with left multiplication by `θᵢ` and preserves `ker Lᵢ` commutes with
`halfKashiwaraE`. -/
theorem halfKashiwaraE_apply_comm (hG : ∀ x, G (θ i * x) = θ i * G x)
    (hL : ∀ c ∈ halfRemoveKer χ hχ i, G c ∈ halfRemoveKer χ hχ i) (x : Half χ hχ) :
    halfKashiwaraE χ hχ i ht hgen (G x) = G (halfKashiwaraE χ hχ i ht hgen x) := by
  refine LinearMap.congr_fun (half_linearMap_ext_quantumDividedPower_mul (i := i)
    (g := halfKashiwaraE χ hχ i ht hgen ∘ₗ G) (g' := G ∘ₗ halfKashiwaraE χ hχ i ht hgen) hgen
    fun n c hc => ?_) x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, apply_quantumDividedPower_mul hG]
  cases n with
  | zero =>
    simp [halfKashiwaraE_eq_zero_of_mem_halfRemoveKer ht hgen hc,
      halfKashiwaraE_eq_zero_of_mem_halfRemoveKer ht hgen (hL c hc)]
  | succ n =>
    rw [halfKashiwaraE_quantumDividedPower_succ_mul ht hgen (hL c hc),
      halfKashiwaraE_quantumDividedPower_succ_mul ht hgen hc, apply_quantumDividedPower_mul hG]

/-- A linear map that commutes with right multiplication by `θᵢ` and preserves `ker Rᵢ` commutes
with `halfKashiwaraFRight`. -/
theorem halfKashiwaraFRight_apply_comm (hG : ∀ x, G (x * θ i) = G x * θ i)
    (hR : ∀ c ∈ halfRemoveRightKer χ hχ i, G c ∈ halfRemoveRightKer χ hχ i) (x : Half χ hχ) :
    halfKashiwaraFRight χ hχ i ht hgen (G x) = G (halfKashiwaraFRight χ hχ i ht hgen x) := by
  have h := halfKashiwaraF_apply_comm ht hgen (G := (halfReverse χ hχ).conj G)
    (fun x => by simp [LinearEquiv.conj_apply_apply, hG])
    (fun c hc => by
      rw [LinearEquiv.conj_apply_apply, halfReverse_symm, halfReverse_mem_halfRemoveKer_iff]
      exact hR _ (halfReverse_mem_halfRemoveRightKer_iff.2 hc)) (halfReverse χ hχ x)
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.conj_apply_apply, halfReverse_symm,
    halfReverse_halfReverse] at h
  rw [halfKashiwaraFRight_apply, h, halfReverse_halfReverse, halfKashiwaraFRight_apply]

/-- A linear map that commutes with right multiplication by `θᵢ` and preserves `ker Rᵢ` commutes
with `halfKashiwaraERight`. -/
theorem halfKashiwaraERight_apply_comm (hG : ∀ x, G (x * θ i) = G x * θ i)
    (hR : ∀ c ∈ halfRemoveRightKer χ hχ i, G c ∈ halfRemoveRightKer χ hχ i) (x : Half χ hχ) :
    halfKashiwaraERight χ hχ i ht hgen (G x) = G (halfKashiwaraERight χ hχ i ht hgen x) := by
  have h := halfKashiwaraE_apply_comm ht hgen (G := (halfReverse χ hχ).conj G)
    (fun x => by simp [LinearEquiv.conj_apply_apply, hG])
    (fun c hc => by
      rw [LinearEquiv.conj_apply_apply, halfReverse_symm, halfReverse_mem_halfRemoveKer_iff]
      exact hR _ (halfReverse_mem_halfRemoveRightKer_iff.2 hc)) (halfReverse χ hχ x)
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.conj_apply_apply, halfReverse_symm,
    halfReverse_halfReverse] at h
  rw [halfKashiwaraERight_apply, h, halfReverse_halfReverse, halfKashiwaraERight_apply]

end Comm

/-! ### Different indices -/

section Ne

variable {χ hχ i} {j : I} (hij : i ≠ j) (ht : χ i i = t ^ 2) (hgen : ∀ n, quantumFactorial t n ≠ 0)
include hij

/-- For `i ≠ j`, `halfKashiwaraF` at `i` commutes with right multiplication by `θⱼ`. -/
theorem halfKashiwaraF_mul_halfGenerator (x : Half χ hχ) :
    halfKashiwaraF χ hχ i ht hgen (x * θ j) = halfKashiwaraF χ hχ i ht hgen x * θ j :=
  halfKashiwaraF_apply_comm ht hgen (G := LinearMap.mulRight K (θ j)) (fun _ => mul_assoc _ _ _)
    (fun _ hc => mul_mem hc (by simp [hij])) x

/-- For `i ≠ j`, `halfKashiwaraE` at `i` commutes with right multiplication by `θⱼ`. -/
theorem halfKashiwaraE_mul_halfGenerator (x : Half χ hχ) :
    halfKashiwaraE χ hχ i ht hgen (x * θ j) = halfKashiwaraE χ hχ i ht hgen x * θ j :=
  halfKashiwaraE_apply_comm ht hgen (G := LinearMap.mulRight K (θ j)) (fun _ => mul_assoc _ _ _)
    (fun _ hc => mul_mem hc (by simp [hij])) x

/-- For `i ≠ j`, `halfKashiwaraF` at `i` commutes with the right skew derivative `Rⱼ`. -/
theorem halfKashiwaraF_halfRemoveRight (x : Half χ hχ) :
    halfKashiwaraF χ hχ i ht hgen (halfRemoveRight χ hχ j x) =
      halfRemoveRight χ hχ j (halfKashiwaraF χ hχ i ht hgen x) :=
  halfKashiwaraF_apply_comm ht hgen (fun x => by simp [halfRemoveRight_mul, hij.symm])
    (fun c hc => by
      rw [mem_halfRemoveKer] at hc ⊢
      rw [halfRemove_halfRemoveRight, hc, map_zero]) x

/-- For `i ≠ j`, `halfKashiwaraE` at `i` commutes with the right skew derivative `Rⱼ`. -/
theorem halfKashiwaraE_halfRemoveRight (x : Half χ hχ) :
    halfKashiwaraE χ hχ i ht hgen (halfRemoveRight χ hχ j x) =
      halfRemoveRight χ hχ j (halfKashiwaraE χ hχ i ht hgen x) :=
  halfKashiwaraE_apply_comm ht hgen (fun x => by simp [halfRemoveRight_mul, hij.symm])
    (fun c hc => by
      rw [mem_halfRemoveKer] at hc ⊢
      rw [halfRemove_halfRemoveRight, hc, map_zero]) x

/-- For `i ≠ j`, `halfKashiwaraF` at `i` preserves `ker Rⱼ`. -/
theorem halfKashiwaraF_mem_halfRemoveRightKer {c : Half χ hχ}
    (hc : c ∈ halfRemoveRightKer χ hχ j) :
    halfKashiwaraF χ hχ i ht hgen c ∈ halfRemoveRightKer χ hχ j := by
  rw [mem_halfRemoveRightKer] at hc ⊢
  rw [← halfKashiwaraF_halfRemoveRight hij, hc, map_zero]

/-- For `i ≠ j`, `halfKashiwaraE` at `i` preserves `ker Rⱼ`. -/
theorem halfKashiwaraE_mem_halfRemoveRightKer {c : Half χ hχ}
    (hc : c ∈ halfRemoveRightKer χ hχ j) :
    halfKashiwaraE χ hχ i ht hgen c ∈ halfRemoveRightKer χ hχ j := by
  rw [mem_halfRemoveRightKer] at hc ⊢
  rw [← halfKashiwaraE_halfRemoveRight hij, hc, map_zero]

/-- For `i ≠ j`, `halfKashiwaraFRight` at `i` commutes with left multiplication by `θⱼ`. -/
theorem halfKashiwaraFRight_halfGenerator_mul (x : Half χ hχ) :
    halfKashiwaraFRight χ hχ i ht hgen (θ j * x) = θ j * halfKashiwaraFRight χ hχ i ht hgen x := by
  rw [halfKashiwaraFRight_apply, halfReverse_mul, halfReverse_generator,
    halfKashiwaraF_mul_halfGenerator hij, halfReverse_mul, halfReverse_generator,
    ← halfKashiwaraFRight_apply]

/-- For `i ≠ j`, `halfKashiwaraERight` at `i` commutes with left multiplication by `θⱼ`. -/
theorem halfKashiwaraERight_halfGenerator_mul (x : Half χ hχ) :
    halfKashiwaraERight χ hχ i ht hgen (θ j * x) = θ j * halfKashiwaraERight χ hχ i ht hgen x := by
  rw [halfKashiwaraERight_apply, halfReverse_mul, halfReverse_generator,
    halfKashiwaraE_mul_halfGenerator hij, halfReverse_mul, halfReverse_generator,
    ← halfKashiwaraERight_apply]

/-- For `i ≠ j`, `halfKashiwaraFRight` at `i` commutes with the left skew derivative `Lⱼ`. -/
theorem halfKashiwaraFRight_halfRemove (x : Half χ hχ) :
    halfKashiwaraFRight χ hχ i ht hgen (halfRemove χ hχ j x) =
      halfRemove χ hχ j (halfKashiwaraFRight χ hχ i ht hgen x) := by
  rw [halfKashiwaraFRight_apply, ← halfRemoveRight_halfReverse, halfKashiwaraF_halfRemoveRight hij,
    ← halfRemove_halfReverse, ← halfKashiwaraFRight_apply]

/-- For `i ≠ j`, `halfKashiwaraERight` at `i` commutes with the left skew derivative `Lⱼ`. -/
theorem halfKashiwaraERight_halfRemove (x : Half χ hχ) :
    halfKashiwaraERight χ hχ i ht hgen (halfRemove χ hχ j x) =
      halfRemove χ hχ j (halfKashiwaraERight χ hχ i ht hgen x) := by
  rw [halfKashiwaraERight_apply, ← halfRemoveRight_halfReverse, halfKashiwaraE_halfRemoveRight hij,
    ← halfRemove_halfReverse, ← halfKashiwaraERight_apply]

/-- For `i ≠ j`, `halfKashiwaraFRight` at `i` preserves `ker Lⱼ`. -/
theorem halfKashiwaraFRight_mem_halfRemoveKer {c : Half χ hχ} (hc : c ∈ halfRemoveKer χ hχ j) :
    halfKashiwaraFRight χ hχ i ht hgen c ∈ halfRemoveKer χ hχ j := by
  rw [mem_halfRemoveKer] at hc ⊢
  rw [← halfKashiwaraFRight_halfRemove hij, hc, map_zero]

/-- For `i ≠ j`, `halfKashiwaraERight` at `i` preserves `ker Lⱼ`. -/
theorem halfKashiwaraERight_mem_halfRemoveKer {c : Half χ hχ} (hc : c ∈ halfRemoveKer χ hχ j) :
    halfKashiwaraERight χ hχ i ht hgen c ∈ halfRemoveKer χ hχ j := by
  rw [mem_halfRemoveKer] at hc ⊢
  rw [← halfKashiwaraERight_halfRemove hij, hc, map_zero]

variable {s : K} (hs : χ j j = s ^ 2) (hgen' : ∀ n, quantumFactorial s n ≠ 0)

/-- For `i ≠ j`, `halfKashiwaraF` at `i` commutes with `halfKashiwaraFRight` at `j`. -/
theorem halfKashiwaraF_halfKashiwaraFRight (x : Half χ hχ) :
    halfKashiwaraF χ hχ i ht hgen (halfKashiwaraFRight χ hχ j hs hgen' x) =
      halfKashiwaraFRight χ hχ j hs hgen' (halfKashiwaraF χ hχ i ht hgen x) :=
  (halfKashiwaraFRight_apply_comm hs hgen' (halfKashiwaraF_mul_halfGenerator hij ht hgen)
    (fun _ => halfKashiwaraF_mem_halfRemoveRightKer hij ht hgen) x).symm

/-- For `i ≠ j`, `halfKashiwaraE` at `i` commutes with `halfKashiwaraFRight` at `j`. -/
theorem halfKashiwaraE_halfKashiwaraFRight (x : Half χ hχ) :
    halfKashiwaraE χ hχ i ht hgen (halfKashiwaraFRight χ hχ j hs hgen' x) =
      halfKashiwaraFRight χ hχ j hs hgen' (halfKashiwaraE χ hχ i ht hgen x) :=
  (halfKashiwaraFRight_apply_comm hs hgen' (halfKashiwaraE_mul_halfGenerator hij ht hgen)
    (fun _ => halfKashiwaraE_mem_halfRemoveRightKer hij ht hgen) x).symm

/-- For `i ≠ j`, `halfKashiwaraF` at `i` commutes with `halfKashiwaraERight` at `j`. -/
theorem halfKashiwaraF_halfKashiwaraERight (x : Half χ hχ) :
    halfKashiwaraF χ hχ i ht hgen (halfKashiwaraERight χ hχ j hs hgen' x) =
      halfKashiwaraERight χ hχ j hs hgen' (halfKashiwaraF χ hχ i ht hgen x) :=
  (halfKashiwaraERight_apply_comm hs hgen' (halfKashiwaraF_mul_halfGenerator hij ht hgen)
    (fun _ => halfKashiwaraF_mem_halfRemoveRightKer hij ht hgen) x).symm

/-- For `i ≠ j`, `halfKashiwaraE` at `i` commutes with `halfKashiwaraERight` at `j`. -/
theorem halfKashiwaraE_halfKashiwaraERight (x : Half χ hχ) :
    halfKashiwaraE χ hχ i ht hgen (halfKashiwaraERight χ hχ j hs hgen' x) =
      halfKashiwaraERight χ hχ j hs hgen' (halfKashiwaraE χ hχ i ht hgen x) :=
  (halfKashiwaraERight_apply_comm hs hgen' (halfKashiwaraE_mul_halfGenerator hij ht hgen)
    (fun _ => halfKashiwaraE_mem_halfRemoveRightKer hij ht hgen) x).symm

end Ne

end TauCeti
