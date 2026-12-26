/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.DividedPower
public import TauCeti.QuantumGroups.HalfAlgebra.SkewDerivative.Kernel

import TauCeti.QuantumGroups.HalfAlgebra.RankOne

/-!
# The string decomposition of the half algebra and Kashiwara's operators on it

Let `f` be Lusztig's half algebra over a field `K` for a symmetric bicharacter `χ`, with generators
`θⱼ`, and let `Lᵢ` be its left skew derivative at an index `i`. Suppose that `χ i i = t²` and
that the quantum factorials `[n]_t!` are all nonzero, and write `θᵢ^(n) = θᵢⁿ / [n]_t!`. Then every
`P ∈ f` is uniquely a finite sum

`P = Σₙ θᵢ^(n) Pₙ` with `Lᵢ Pₙ = 0`,

its *string decomposition* along `i` (`TauCeti.halfStringEquiv`). Kashiwara's operators shift the
strings:

`halfKashiwaraF P = Σₙ θᵢ^(n+1) Pₙ`, `halfKashiwaraE P = Σ_(n ≥ 1) θᵢ^(n-1) Pₙ`.

These operators are usually written as `fᵢ` and `eᵢ` with a tilde. Unlike the operators on an
integrable module, on `f` the strings are infinite: `halfKashiwaraE ∘ halfKashiwaraF` is the
identity, the kernel of `halfKashiwaraE` is `ker Lᵢ`, and the image of `halfKashiwaraF` is `θᵢ f`.

For Kashiwara's algebra `f`, the half algebra of the bicharacter `q^(-(αᵢ, αⱼ))`
(`cartanBraiding D q⁻¹`), `Lᵢ` is Kashiwara's derivation `e'ᵢ`, and the hypotheses hold with
`t = (q⁻¹)^(dᵢ)` (`cartanBraiding_self`) whenever `qᵢ = q^(dᵢ)` is generic; the divided powers at
`t` and at `qᵢ` agree (`quantumDividedPower_inv`). The same statements apply to Lusztig's
bicharacter `q^((αᵢ, αⱼ))` with `t = qᵢ`.

The string decomposition comes from the factorization `f = K[θᵢ] · ker Lᵢ` and its linear
disjointness (`TauCeti.adjoin_halfGenerator_mul_halfRemoveKer_eq_top`,
`TauCeti.linearDisjoint_adjoin_halfGenerator_halfRemoveKer`).

## Main definitions

* `TauCeti.halfStringMap`: the linear map `(Pₙ)ₙ ↦ Σ θᵢ^(n) Pₙ` on finitely supported sequences
  in `ker Lᵢ`.
* `TauCeti.halfStringEquiv`: the string decomposition, the same map as a linear equivalence.
* `TauCeti.halfKashiwaraF`, `TauCeti.halfKashiwaraE`: Kashiwara's operators on `f`.

## Main results

* `TauCeti.halfRemove_quantumDividedPower_succ_mul`: `Lᵢ (θᵢ^(n+1) c) = tⁿ θᵢ^(n) c` for
  `c ∈ ker Lᵢ`.
* `TauCeti.halfKashiwaraF_quantumDividedPower_mul`,
  `TauCeti.halfKashiwaraE_quantumDividedPower_succ_mul`,
  `TauCeti.halfKashiwaraE_eq_zero_of_mem_halfRemoveKer`: the operators on the strings.
* `TauCeti.eq_halfKashiwaraF`, `TauCeti.eq_halfKashiwaraE`: each operator is the only linear map
  with these values on the strings.
* `TauCeti.halfKashiwaraE_halfKashiwaraF`: `halfKashiwaraE ∘ halfKashiwaraF = id`.
* `TauCeti.ker_halfKashiwaraE`, `TauCeti.range_halfKashiwaraF`: the kernel of `halfKashiwaraE` is
  `ker Lᵢ`, and the image of `halfKashiwaraF` is `θᵢ f`.
* `TauCeti.halfKashiwaraE_generator_mul_generator`: `halfKashiwaraE (θⱼ θᵢ) = χ i j θⱼ` for
  `j ≠ i`, since `θⱼ θᵢ = (θⱼ θᵢ - χ i j θᵢ θⱼ) + θᵢ (χ i j θⱼ)` is a string decomposition.

## References

* M. Kashiwara, *On crystal bases of the q-analogue of universal enveloping algebras*, Duke
  Math. J. 63 (1991), §3.
* M. Kashiwara, *Global crystal bases of quantum groups*, Duke Math. J. 69 (1993), §3.
-/

public section

noncomputable section

namespace TauCeti

open FreeAlgebra

variable {K I : Type*} [Field K] [DecidableEq I] (χ : I → I → K) (hχ : ∀ i j, χ i j = χ j i)
  (i : I) {t : K}

local notation "θ" => halfGenerator χ hχ
local notation "θ^(" n ")" => quantumDividedPower t (halfGenerator χ hχ i) n
local notation "𝒦" => Subalgebra.toSubmodule (halfRemoveKer χ hχ i)

/-! ### The skew derivative on the strings -/

variable {χ hχ i} in
/-- `Lᵢ (θᵢ^(n+1) c) = tⁿ θᵢ^(n) c` for `c ∈ ker Lᵢ`, when `χ i i = t²` and `[n + 1]_t! ≠ 0`. -/
theorem halfRemove_quantumDividedPower_succ_mul (ht : χ i i = t ^ 2) {n : ℕ}
    (hn : quantumFactorial t (n + 1) ≠ 0) {c : Half χ hχ} (hc : c ∈ halfRemoveKer χ hχ i) :
    halfRemove χ hχ i (θ^(n + 1) * c) = t ^ n • (θ^(n) * c) := by
  rw [mem_halfRemoveKer] at hc
  rw [SigmaDerivation.leibniz, hc, mul_zero, zero_add, halfRemove_quantumDividedPower_succ hχ ht hn,
    smul_mul_assoc]

/-! ### The string decomposition -/

variable (t) in
/-- The linear map `(Pₙ)ₙ ↦ Σ θᵢ^(n) Pₙ` from finitely supported sequences in `ker Lᵢ` to the half
algebra, for the divided powers at `t`. It is bijective when `χ i i = t²` and all `[n]_t!` are
nonzero (`TauCeti.halfStringEquiv`). -/
def halfStringMap : (ℕ →₀ 𝒦) →ₗ[K] Half χ hχ :=
  Submodule.mulLeftMap (M := Subalgebra.toSubmodule (Algebra.adjoin K {θ i})) 𝒦 fun n =>
    ⟨θ^(n), Subalgebra.quantumDividedPower_mem (Algebra.adjoin K {θ i})
      (Algebra.self_mem_adjoin_singleton K (θ i)) t n⟩

variable {χ hχ i}

/-- The string map sends `(Pₙ)ₙ` to `Σ θᵢ^(n) Pₙ`. -/
theorem halfStringMap_apply (cs : ℕ →₀ 𝒦) :
    halfStringMap χ hχ i t cs = cs.sum fun n c => θ^(n) * c :=
  Submodule.mulLeftMap_apply _ _

@[simp]
theorem halfStringMap_single (n : ℕ) (c : 𝒦) :
    halfStringMap χ hχ i t (Finsupp.single n c) = θ^(n) * c :=
  Submodule.mulLeftMap_apply_single _ _ _

/-- `[n + 1]_t ≠ 0` when all quantum factorials at `t` are nonzero. -/
private theorem quantumInteger_succ_ne_zero (hgen : ∀ n, quantumFactorial t n ≠ 0) (n : ℕ) :
    quantumInteger t ((n : ℤ) + 1) ≠ 0 := fun h =>
  hgen (n + 1) (by rw [quantumFactorial_succ, h, mul_zero])

/-- `θᵢ θᵢ^(n) = [n + 1]_t θᵢ^(n+1)` when `[n + 1]_t ≠ 0`. -/
private theorem halfGenerator_mul_quantumDividedPower (hgen : ∀ n, quantumFactorial t n ≠ 0)
    (n : ℕ) : θ i * θ^(n) = quantumInteger t ((n : ℤ) + 1) • θ^(n + 1) := by
  rw [quantumDividedPower_succ, smul_smul, mul_inv_cancel₀ (quantumInteger_succ_ne_zero hgen n),
    one_smul]

/-- The string map is surjective when all `[n]_t!` are nonzero: its image contains `ker Lᵢ` and is
stable under left multiplication by `θᵢ`, and `K[θᵢ] · ker Lᵢ` is the whole half algebra. -/
theorem halfStringMap_surjective (hgen : ∀ n, quantumFactorial t n ≠ 0) :
    Function.Surjective (halfStringMap χ hχ i t) := by
  set S := LinearMap.range (halfStringMap χ hχ i t)
  have hθ : ∀ x ∈ S, θ i * x ∈ S := by
    rintro _ ⟨cs, rfl⟩
    rw [halfStringMap_apply, Finsupp.mul_sum]
    refine Submodule.finsuppSum_mem (S := S) (f := cs) (h := fun n _ => ?_)
    rw [← mul_assoc, halfGenerator_mul_quantumDividedPower hgen, smul_mul_assoc,
      ← halfStringMap_single]
    exact S.smul_mem _ (LinearMap.mem_range_self _ _)
  have hadj : ∀ a ∈ Algebra.adjoin K {θ i}, ∀ x ∈ S, a * x ∈ S := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx => rw [Set.mem_singleton_iff.1 hx]; exact hθ
    | algebraMap r =>
      intro x hx
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      exact S.smul_mem r hx
    | add x y _ _ hx hy => intro z hz; rw [add_mul]; exact add_mem (hx z hz) (hy z hz)
    | mul x y _ _ hx hy => intro z hz; rw [mul_assoc]; exact hx _ (hy z hz)
  rw [← LinearMap.range_eq_top, eq_top_iff, ← adjoin_halfGenerator_mul_halfRemoveKer_eq_top]
  refine Submodule.mul_le.2 fun a ha c hc => hadj a ha c ⟨Finsupp.single 0 (⟨c, hc⟩ : 𝒦), ?_⟩
  simp

/-- The string map is injective when `χ i i = t²` and all `[n]_t!` are nonzero: the divided powers
`θᵢ^(n)` are linearly independent, and `K[θᵢ]` and `ker Lᵢ` are linearly disjoint. -/
theorem halfStringMap_injective (ht : χ i i = t ^ 2) (hgen : ∀ n, quantumFactorial t n ≠ 0) :
    Function.Injective (halfStringMap χ hχ i t) := by
  have hsub : t - t⁻¹ ≠ 0 := sub_inv_ne_zero_of_quantumFactorial_ne_zero one_ne_zero (hgen 1)
  have hnorm (n : ℕ) : IsLeftRegular (freePairing χ (ι K i ^ n) (ι K i ^ n)) := by
    rw [freePairing_ι_pow_ι_pow_quantumFactorial χ i hsub ht n]
    exact (isUnit_iff_ne_zero.2
      (mul_ne_zero (pow_ne_zero _ (ne_zero_of_sub_inv_ne_zero hsub)) (hgen n))).isRegular.left
  have hd := (Subalgebra.linearDisjoint_iff _ _).1
    (linearDisjoint_adjoin_halfGenerator_halfRemoveKer (hχ := hχ) hnorm)
  have hli : LinearIndependent K fun n : ℕ => (⟨θ^(n), Subalgebra.quantumDividedPower_mem
      (Algebra.adjoin K {θ i}) (Algebra.self_mem_adjoin_singleton K (θ i)) t n⟩ :
        Subalgebra.toSubmodule (Algebra.adjoin K {θ i})) := by
    refine LinearIndependent.of_comp (Subalgebra.toSubmodule (Algebra.adjoin K {θ i})).subtype ?_
    convert (linearIndependent_halfGenerator_pow χ hχ i hnorm).units_smul
      fun n => Units.mk0 _ (inv_ne_zero (hgen n)) using 1
    ext n
    simp [quantumDividedPower_def, -Subalgebra.toSubmodule_subtype]
  -- This is the proof of `Submodule.LinearDisjoint.linearIndependent_left_of_flat`, stopped
  -- before its conclusion `ker = ⊥`: turning that back into injectivity matches the zero of the
  -- additive group `ℕ →₀ ker Lᵢ` with the zero of the additive monoid, which needs the body of
  -- `halfRemoveKer`, not exposed to this module.
  classical
  rw [halfStringMap]
  simp_rw [Submodule.mulLeftMap_eq_mulMap_comp, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap,
    ← Function.comp_assoc, EquivLike.injective_comp]
  rw [LinearIndependent] at hli
  exact hd.injective.comp (Module.Flat.rTensor_preserves_injective_linearMap _ hli)

variable (χ hχ i) in
/-- **The string decomposition** of the half algebra along `i`: when `χ i i = t²` and all
quantum factorials `[n]_t!` are nonzero, every element is uniquely `Σ θᵢ^(n) Pₙ` with finitely many
nonzero `Pₙ ∈ ker Lᵢ`. -/
def halfStringEquiv (ht : χ i i = t ^ 2) (hgen : ∀ n, quantumFactorial t n ≠ 0) :
    (ℕ →₀ 𝒦) ≃ₗ[K] Half χ hχ :=
  LinearEquiv.ofBijective (halfStringMap χ hχ i t)
    ⟨halfStringMap_injective ht hgen, halfStringMap_surjective hgen⟩

variable (ht : χ i i = t ^ 2) (hgen : ∀ n, quantumFactorial t n ≠ 0)

@[simp]
theorem coe_halfStringEquiv : ⇑(halfStringEquiv χ hχ i ht hgen) = halfStringMap χ hχ i t := (rfl)

/-- The string decomposition of `θᵢ^(n) c`, for `c ∈ ker Lᵢ`, has the single term `c` at `n`. -/
theorem halfStringEquiv_symm_quantumDividedPower_mul (n : ℕ) (c : 𝒦) :
    (halfStringEquiv χ hχ i ht hgen).symm (θ^(n) * c) = Finsupp.single n c := by
  rw [LinearEquiv.symm_apply_eq, coe_halfStringEquiv, halfStringMap_single]

/-! ### Kashiwara's operators -/

variable (χ hχ i) in
/-- **Kashiwara's operator**, lowering, on the half algebra: the linear map with
`halfKashiwaraF (θᵢ^(n) c) = θᵢ^(n+1) c` for all `n` and all `c ∈ ker Lᵢ`
(`TauCeti.halfKashiwaraF_quantumDividedPower_mul`). -/
def halfKashiwaraF : Half χ hχ →ₗ[K] Half χ hχ :=
  (halfStringEquiv χ hχ i ht hgen).toLinearMap ∘ₗ Finsupp.lmapDomain 𝒦 K Nat.succ ∘ₗ
    (halfStringEquiv χ hχ i ht hgen).symm.toLinearMap

variable (χ hχ i) in
/-- **Kashiwara's operator**, raising, on the half algebra: the linear map with
`halfKashiwaraE (θᵢ^(n+1) c) = θᵢ^(n) c` and `halfKashiwaraE c = 0` for all `n` and all
`c ∈ ker Lᵢ` (`TauCeti.halfKashiwaraE_quantumDividedPower_succ_mul`,
`TauCeti.halfKashiwaraE_eq_zero_of_mem_halfRemoveKer`). -/
def halfKashiwaraE : Half χ hχ →ₗ[K] Half χ hχ :=
  (halfStringEquiv χ hχ i ht hgen).toLinearMap ∘ₗ
    Finsupp.lcomapDomain Nat.succ Nat.succ_injective ∘ₗ
      (halfStringEquiv χ hχ i ht hgen).symm.toLinearMap

/-- `halfKashiwaraF` shifts the string decomposition up by one. -/
theorem halfKashiwaraF_apply (P : Half χ hχ) :
    halfKashiwaraF χ hχ i ht hgen P = halfStringMap χ hχ i t
      (Finsupp.mapDomain Nat.succ ((halfStringEquiv χ hχ i ht hgen).symm P)) := (rfl)

/-- `halfKashiwaraE` shifts the string decomposition down by one, dropping its term of index `0`. -/
theorem halfKashiwaraE_apply (P : Half χ hχ) :
    halfKashiwaraE χ hχ i ht hgen P = halfStringMap χ hχ i t
      (Finsupp.comapDomain Nat.succ ((halfStringEquiv χ hχ i ht hgen).symm P)
        Nat.succ_injective.injOn) := (rfl)

section Strings

variable {c : Half χ hχ} (hc : c ∈ halfRemoveKer χ hχ i)
include hc

/-- `halfKashiwaraF (θᵢ^(n) c) = θᵢ^(n+1) c` for `c ∈ ker Lᵢ`. -/
theorem halfKashiwaraF_quantumDividedPower_mul (n : ℕ) :
    halfKashiwaraF χ hχ i ht hgen (θ^(n) * c) = θ^(n + 1) * c := by
  have h := halfStringEquiv_symm_quantumDividedPower_mul ht hgen n ⟨c, hc⟩
  rw [halfKashiwaraF_apply, h, Finsupp.mapDomain_single, halfStringMap_single]

/-- `halfKashiwaraE (θᵢ^(n+1) c) = θᵢ^(n) c` for `c ∈ ker Lᵢ`. -/
theorem halfKashiwaraE_quantumDividedPower_succ_mul (n : ℕ) :
    halfKashiwaraE χ hχ i ht hgen (θ^(n + 1) * c) = θ^(n) * c := by
  have h := halfStringEquiv_symm_quantumDividedPower_mul ht hgen (n + 1) ⟨c, hc⟩
  rw [halfKashiwaraE_apply, h, Finsupp.comapDomain_single, halfStringMap_single]

/-- `halfKashiwaraE` kills `ker Lᵢ`. -/
theorem halfKashiwaraE_eq_zero_of_mem_halfRemoveKer : halfKashiwaraE χ hχ i ht hgen c = 0 := by
  have h := halfStringEquiv_symm_quantumDividedPower_mul ht hgen 0 ⟨c, hc⟩
  rw [quantumDividedPower_zero, one_mul] at h
  rw [halfKashiwaraE_apply, h, ← coe_halfStringEquiv ht hgen,
    map_eq_zero_iff _ (halfStringEquiv χ hχ i ht hgen).injective]
  ext n
  simp

end Strings

/-- `halfKashiwaraF θᵢ^(n) = θᵢ^(n+1)`. -/
@[simp]
theorem halfKashiwaraF_quantumDividedPower (n : ℕ) :
    halfKashiwaraF χ hχ i ht hgen (θ^(n)) = θ^(n + 1) := by
  simpa using halfKashiwaraF_quantumDividedPower_mul ht hgen (one_mem (halfRemoveKer χ hχ i)) n

/-- `halfKashiwaraE θᵢ^(n+1) = θᵢ^(n)`. -/
@[simp]
theorem halfKashiwaraE_quantumDividedPower_succ (n : ℕ) :
    halfKashiwaraE χ hχ i ht hgen (θ^(n + 1)) = θ^(n) := by
  simpa using halfKashiwaraE_quantumDividedPower_succ_mul ht hgen (one_mem (halfRemoveKer χ hχ i)) n

/-- `halfKashiwaraF 1 = θᵢ`. -/
@[simp]
theorem halfKashiwaraF_one : halfKashiwaraF χ hχ i ht hgen 1 = θ i := by
  have hsub : t - t⁻¹ ≠ 0 := sub_inv_ne_zero_of_quantumFactorial_ne_zero one_ne_zero (hgen 1)
  simpa [hsub] using halfKashiwaraF_quantumDividedPower ht hgen 0

/-- `halfKashiwaraE 1 = 0`. -/
@[simp]
theorem halfKashiwaraE_one : halfKashiwaraE χ hχ i ht hgen 1 = 0 :=
  halfKashiwaraE_eq_zero_of_mem_halfRemoveKer ht hgen (one_mem (halfRemoveKer χ hχ i))

/-- `halfKashiwaraE θᵢ = 1`. -/
@[simp]
theorem halfKashiwaraE_generator : halfKashiwaraE χ hχ i ht hgen (θ i) = 1 := by
  have hsub : t - t⁻¹ ≠ 0 := sub_inv_ne_zero_of_quantumFactorial_ne_zero one_ne_zero (hgen 1)
  simpa [hsub] using halfKashiwaraE_quantumDividedPower_succ ht hgen 0

/-! ### Uniqueness -/

section Unique

variable {g : Half χ hχ →ₗ[K] Half χ hχ}

include ht hgen in
/-- Two linear maps of the half algebra agree if they agree on all `θᵢ^(n) c`, `c ∈ ker Lᵢ`. -/
private theorem linearMap_ext_quantumDividedPower_mul {g g' : Half χ hχ →ₗ[K] Half χ hχ}
    (h : ∀ (n : ℕ) (c : Half χ hχ), c ∈ halfRemoveKer χ hχ i → g (θ^(n) * c) = g' (θ^(n) * c)) :
    g = g' := by
  refine (LinearEquiv.eq_comp_toLinearMap_iff (e₁₂ := halfStringEquiv χ hχ i ht hgen) _ _).1 ?_
  refine Finsupp.lhom_ext fun n c => ?_
  simpa using h n c c.property

/-- `halfKashiwaraF` is the only linear map with `θᵢ^(n) c ↦ θᵢ^(n+1) c` for `c ∈ ker Lᵢ`. -/
theorem eq_halfKashiwaraF
    (hg : ∀ (n : ℕ) (c : Half χ hχ), c ∈ halfRemoveKer χ hχ i → g (θ^(n) * c) = θ^(n + 1) * c) :
    g = halfKashiwaraF χ hχ i ht hgen :=
  linearMap_ext_quantumDividedPower_mul ht hgen fun n c hc => by
    rw [hg n c hc, halfKashiwaraF_quantumDividedPower_mul ht hgen hc]

/-- `halfKashiwaraE` is the only linear map with `θᵢ^(n+1) c ↦ θᵢ^(n) c` and `c ↦ 0` for
`c ∈ ker Lᵢ`. -/
theorem eq_halfKashiwaraE (hg₀ : ∀ c ∈ halfRemoveKer χ hχ i, g c = 0)
    (hg : ∀ (n : ℕ) (c : Half χ hχ), c ∈ halfRemoveKer χ hχ i →
      g (θ^(n + 1) * c) = θ^(n) * c) :
    g = halfKashiwaraE χ hχ i ht hgen :=
  linearMap_ext_quantumDividedPower_mul ht hgen fun n c hc => by
    cases n with
    | zero => simp [hg₀ c hc, halfKashiwaraE_eq_zero_of_mem_halfRemoveKer ht hgen hc]
    | succ n => rw [hg n c hc, halfKashiwaraE_quantumDividedPower_succ_mul ht hgen hc]

end Unique

/-! ### Kernel and image -/

/-- `halfKashiwaraE ∘ halfKashiwaraF` is the identity. -/
@[simp]
theorem halfKashiwaraE_halfKashiwaraF (P : Half χ hχ) :
    halfKashiwaraE χ hχ i ht hgen (halfKashiwaraF χ hχ i ht hgen P) = P := by
  rw [halfKashiwaraE_apply, halfKashiwaraF_apply, ← coe_halfStringEquiv ht hgen,
    LinearEquiv.symm_apply_apply, Finsupp.comapDomain_mapDomain _ Nat.succ_injective,
    LinearEquiv.apply_symm_apply]

/-- `halfKashiwaraF` is injective, with left inverse `halfKashiwaraE`. -/
theorem halfKashiwaraF_injective : Function.Injective (halfKashiwaraF χ hχ i ht hgen) :=
  Function.LeftInverse.injective (halfKashiwaraE_halfKashiwaraF ht hgen)

/-- `halfKashiwaraE` is surjective, with right inverse `halfKashiwaraF`. -/
theorem halfKashiwaraE_surjective : Function.Surjective (halfKashiwaraE χ hχ i ht hgen) :=
  Function.RightInverse.surjective (halfKashiwaraE_halfKashiwaraF ht hgen)

/-- The kernel of `halfKashiwaraE` is the kernel of `Lᵢ`. -/
theorem ker_halfKashiwaraE : LinearMap.ker (halfKashiwaraE χ hχ i ht hgen) = 𝒦 := by
  refine le_antisymm (fun P hP => ?_) fun c hc =>
    halfKashiwaraE_eq_zero_of_mem_halfRemoveKer ht hgen hc
  obtain ⟨cs, rfl⟩ := (halfStringEquiv χ hχ i ht hgen).surjective P
  rw [LinearMap.mem_ker] at hP
  rw [halfKashiwaraE_apply, LinearEquiv.symm_apply_apply, ← coe_halfStringEquiv ht hgen,
    map_eq_zero_iff _ (halfStringEquiv χ hχ i ht hgen).injective] at hP
  have h : cs = Finsupp.single 0 (cs 0) := by
    ext n
    cases n with
    | zero => simp
    | succ n => simpa using DFunLike.congr_fun hP n
  rw [h, coe_halfStringEquiv, halfStringMap_single, quantumDividedPower_zero, one_mul]
  exact (cs 0).property

/-- The image of `halfKashiwaraF` is `θᵢ f`. -/
theorem range_halfKashiwaraF :
    LinearMap.range (halfKashiwaraF χ hχ i ht hgen) =
      LinearMap.range (LinearMap.mulLeft K (θ i)) := by
  apply le_antisymm
  · rintro _ ⟨P, rfl⟩
    obtain ⟨cs, rfl⟩ := (halfStringEquiv χ hχ i ht hgen).surjective P
    induction cs using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add]; exact add_mem ha hb
    | single n c =>
      refine ⟨(quantumInteger t ((n : ℤ) + 1))⁻¹ • (θ^(n) * c), ?_⟩
      rw [coe_halfStringEquiv, halfStringMap_single,
        halfKashiwaraF_quantumDividedPower_mul ht hgen c.property, LinearMap.mulLeft_apply,
        mul_smul_comm, ← mul_assoc, halfGenerator_mul_quantumDividedPower hgen, smul_mul_assoc,
        smul_smul, inv_mul_cancel₀ (quantumInteger_succ_ne_zero hgen n), one_smul]
  · rintro _ ⟨P, rfl⟩
    obtain ⟨cs, rfl⟩ := (halfStringEquiv χ hχ i ht hgen).surjective P
    induction cs using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add]; exact add_mem ha hb
    | single n c =>
      rw [coe_halfStringEquiv, halfStringMap_single, LinearMap.mulLeft_apply, ← mul_assoc,
        halfGenerator_mul_quantumDividedPower hgen, smul_mul_assoc,
        ← halfKashiwaraF_quantumDividedPower_mul ht hgen c.property]
      exact (LinearMap.range _).smul_mem _ (LinearMap.mem_range_self _ _)

/-- `halfKashiwaraF ∘ halfKashiwaraE` is the identity on `θᵢ f`. -/
theorem halfKashiwaraF_halfKashiwaraE {P : Half χ hχ}
    (hP : P ∈ LinearMap.range (LinearMap.mulLeft K (θ i))) :
    halfKashiwaraF χ hχ i ht hgen (halfKashiwaraE χ hχ i ht hgen P) = P := by
  rw [← range_halfKashiwaraF ht hgen] at hP
  obtain ⟨Q, rfl⟩ := hP
  rw [halfKashiwaraE_halfKashiwaraF]

/-! ### Two generators -/

/-- `halfKashiwaraE (θⱼ θᵢ) = χ i j θⱼ` for `j ≠ i`: the string decomposition of `θⱼ θᵢ` is
`(θⱼ θᵢ - χ i j θᵢ θⱼ) + θᵢ (χ i j θⱼ)`. -/
theorem halfKashiwaraE_generator_mul_generator {j : I} (hij : i ≠ j) :
    halfKashiwaraE χ hχ i ht hgen (θ j * θ i) = χ i j • θ j := by
  have hsub : t - t⁻¹ ≠ 0 := sub_inv_ne_zero_of_quantumFactorial_ne_zero one_ne_zero (hgen 1)
  have hj : θ j ∈ halfRemoveKer χ hχ i := by simp [halfRemove_generator, hij]
  have hk : θ j * θ i - χ i j • (θ i * θ j) ∈ halfRemoveKer χ hχ i := by
    simp [halfRemove_generator_mul, halfRemove_generator, hij]
  have h := halfKashiwaraE_quantumDividedPower_succ_mul ht hgen hj 0
  rw [zero_add, quantumDividedPower_one hsub, quantumDividedPower_zero, one_mul] at h
  rw [← sub_add_cancel (θ j * θ i) (χ i j • (θ i * θ j)), map_add,
    halfKashiwaraE_eq_zero_of_mem_halfRemoveKer ht hgen hk, zero_add, map_smul, h]

end TauCeti
