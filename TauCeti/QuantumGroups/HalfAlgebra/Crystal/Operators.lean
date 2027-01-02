/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.SkewDerivative.Kernel

import TauCeti.Algebra.Algebra.Subalgebra.Lattice
import TauCeti.QuantumGroups.HalfAlgebra.RankOne
import TauCeti.QuantumGroups.QuantumInteger.Semilinear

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

* `TauCeti.halfKashiwaraF_quantumDividedPower_mul`,
  `TauCeti.halfKashiwaraE_quantumDividedPower_succ_mul`,
  `TauCeti.halfKashiwaraE_eq_zero_of_mem_halfRemoveKer`: the operators on the strings.
* `TauCeti.half_linearMap_ext_quantumDividedPower_mul`: a semilinear map out of `f` is determined by
  its values on the `θᵢ^(n) c` with `c ∈ ker Lᵢ`.
* `TauCeti.eq_halfKashiwaraF`, `TauCeti.eq_halfKashiwaraE`: each operator is the only linear map
  with these values on the strings.
* `TauCeti.halfKashiwaraE_halfKashiwaraF`: `halfKashiwaraE ∘ halfKashiwaraF = id`.
* `TauCeti.ker_halfKashiwaraE`, `TauCeti.range_halfKashiwaraF`: the kernel of `halfKashiwaraE` is
  `ker Lᵢ`, and the image of `halfKashiwaraF` is `θᵢ f`.
* `TauCeti.halfKashiwaraE_mul_generator`: `halfKashiwaraE (c θᵢ) = σᵢ c` for `c ∈ ker Lᵢ`, where
  `σᵢ = halfScale χ hχ (χ i)`, since `c θᵢ = (c θᵢ - θᵢ σᵢ c) + θᵢ σᵢ c` is a string decomposition.
* `TauCeti.halfKashiwaraE_generator_mul_generator`: `halfKashiwaraE (θⱼ θᵢ) = χ i j θⱼ` for
  `j ≠ i`.
* `TauCeti.halfKashiwaraF_apply_comm`, `TauCeti.halfKashiwaraE_apply_comm`: a semilinear map that
  intertwines generator actions and maps kernels into kernels intertwines the corresponding
  operators at matching parameters.
* `TauCeti.halfKashiwaraF_mul_generator_of_ne`, `TauCeti.halfKashiwaraE_mul_generator_of_ne`,
  `TauCeti.halfKashiwaraF_halfRemoveRight`, `TauCeti.halfKashiwaraE_halfRemoveRight`: for `j ≠ i`
  the operators at `i` commute with right multiplication by `θⱼ` and with the right skew derivative
  `Rⱼ`.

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

/-- The string map is surjective when all `[n]_t!` are nonzero: its image contains `ker Lᵢ` and is
stable under left multiplication by `θᵢ`, and `K[θᵢ] · ker Lᵢ` is the whole half algebra. -/
theorem halfStringMap_surjective (hgen : ∀ n, quantumFactorial t n ≠ 0) :
    Function.Surjective (halfStringMap χ hχ i t) := by
  set S := LinearMap.range (halfStringMap χ hχ i t)
  have hθ : ∀ x ∈ S, θ i * x ∈ S := by
    rintro _ ⟨cs, rfl⟩
    rw [halfStringMap_apply, Finsupp.mul_sum]
    refine Submodule.finsuppSum_mem (S := S) (f := cs) (h := fun n _ => ?_)
    rw [← mul_assoc, mul_quantumDividedPower_self _ (hgen _), smul_mul_assoc,
      ← halfStringMap_single]
    exact S.smul_mem _ (LinearMap.mem_range_self _ _)
  have hadj : ∀ a ∈ Algebra.adjoin K {θ i}, ∀ x ∈ S, a * x ∈ S := fun a ha x hx => by
    rw [← smul_eq_mul]
    refine S.smul_mem_of_mem_adjoin (fun f hf y hy => ?_) ha hx
    rw [Set.mem_singleton_iff.1 hf, smul_eq_mul]
    exact hθ y hy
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
    simpa [Function.comp_def, -Subalgebra.toSubmodule_subtype] using
      linearIndependent_quantumDividedPower_halfGenerator (hχ := hχ) ht hgen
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
@[simp]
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
@[simp]
theorem halfKashiwaraF_quantumDividedPower_mul (n : ℕ) :
    halfKashiwaraF χ hχ i ht hgen (θ^(n) * c) = θ^(n + 1) * c := by
  have h := halfStringEquiv_symm_quantumDividedPower_mul ht hgen n ⟨c, hc⟩
  rw [halfKashiwaraF_apply, h, Finsupp.mapDomain_single, halfStringMap_single]

/-- `halfKashiwaraE (θᵢ^(n+1) c) = θᵢ^(n) c` for `c ∈ ker Lᵢ`. -/
@[simp]
theorem halfKashiwaraE_quantumDividedPower_succ_mul (n : ℕ) :
    halfKashiwaraE χ hχ i ht hgen (θ^(n + 1) * c) = θ^(n) * c := by
  have h := halfStringEquiv_symm_quantumDividedPower_mul ht hgen (n + 1) ⟨c, hc⟩
  rw [halfKashiwaraE_apply, h, Finsupp.comapDomain_single, halfStringMap_single]

/-- `halfKashiwaraE` kills `ker Lᵢ`. -/
@[simp]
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
theorem halfKashiwaraE_one : halfKashiwaraE χ hχ i ht hgen 1 = 0 :=
  halfKashiwaraE_eq_zero_of_mem_halfRemoveKer ht hgen (one_mem (halfRemoveKer χ hχ i))

/-- `halfKashiwaraE θᵢ = 1`. -/
@[simp]
theorem halfKashiwaraE_generator : halfKashiwaraE χ hχ i ht hgen (θ i) = 1 := by
  have hsub : t - t⁻¹ ≠ 0 := sub_inv_ne_zero_of_quantumFactorial_ne_zero one_ne_zero (hgen 1)
  simpa [hsub] using halfKashiwaraE_quantumDividedPower_succ ht hgen 0

/-! ### Uniqueness -/

section Unique

include hgen in
/-- Two semilinear maps out of the half algebra agree if they agree on all `θᵢ^(n) c` with
`c ∈ ker Lᵢ`, since these span it (`TauCeti.halfStringMap_surjective`). -/
theorem half_linearMap_ext_quantumDividedPower_mul
    {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] {σ : K →+* R}
    {g g' : Half χ hχ →ₛₗ[σ] M}
    (h : ∀ (n : ℕ) (c : Half χ hχ), c ∈ halfRemoveKer χ hχ i → g (θ^(n) * c) = g' (θ^(n) * c)) :
    g = g' := by
  ext P
  obtain ⟨cs, rfl⟩ := halfStringMap_surjective (i := i) hgen P
  simp only [halfStringMap_apply, Finsupp.sum, map_sum]
  exact Finset.sum_congr rfl fun n _ => h n _ (cs n).property

variable {g : Half χ hχ →ₗ[K] Half χ hχ}

/-- `halfKashiwaraF` is the only linear map with `θᵢ^(n) c ↦ θᵢ^(n+1) c` for `c ∈ ker Lᵢ`. -/
theorem eq_halfKashiwaraF
    (hg : ∀ (n : ℕ) (c : Half χ hχ), c ∈ halfRemoveKer χ hχ i → g (θ^(n) * c) = θ^(n + 1) * c) :
    g = halfKashiwaraF χ hχ i ht hgen :=
  half_linearMap_ext_quantumDividedPower_mul hgen fun n c hc => by
    rw [hg n c hc, halfKashiwaraF_quantumDividedPower_mul ht hgen hc]

/-- `halfKashiwaraE` is the only linear map with `θᵢ^(n+1) c ↦ θᵢ^(n) c` and `c ↦ 0` for
`c ∈ ker Lᵢ`. -/
theorem eq_halfKashiwaraE (hg₀ : ∀ c ∈ halfRemoveKer χ hχ i, g c = 0)
    (hg : ∀ (n : ℕ) (c : Half χ hχ), c ∈ halfRemoveKer χ hχ i →
      g (θ^(n + 1) * c) = θ^(n) * c) :
    g = halfKashiwaraE χ hχ i ht hgen :=
  half_linearMap_ext_quantumDividedPower_mul hgen fun n c hc => by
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
  -- `θᵢ θᵢ^(n) c = [n+1]_t θᵢ^(n+1) c`, the one multiplication both inclusions need.
  have hθ (n : ℕ) (c : Half χ hχ) :
      θ i * (θ^(n) * c) = quantumInteger t ((n : ℤ) + 1) • (θ^(n + 1) * c) := by
    rw [← mul_assoc, mul_quantumDividedPower_self _ (hgen _), smul_mul_assoc]
  apply le_antisymm
  · rintro _ ⟨P, rfl⟩
    obtain ⟨cs, rfl⟩ := (halfStringEquiv χ hχ i ht hgen).surjective P
    induction cs using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add]; exact add_mem ha hb
    | single n c =>
      have hq := quantumInteger_succ_ne_zero_of_quantumFactorial_ne_zero (hgen (n + 1))
      refine ⟨(quantumInteger t ((n : ℤ) + 1))⁻¹ • (θ^(n) * c), ?_⟩
      calc θ i * ((quantumInteger t ((n : ℤ) + 1))⁻¹ • (θ^(n) * c))
          = (quantumInteger t ((n : ℤ) + 1))⁻¹ • (θ i * (θ^(n) * c)) := mul_smul_comm _ _ _
        _ = θ^(n + 1) * c := by rw [hθ, inv_smul_smul₀ hq]
        _ = _ := by simp
  · rintro _ ⟨P, rfl⟩
    obtain ⟨cs, rfl⟩ := (halfStringEquiv χ hχ i ht hgen).surjective P
    induction cs using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add]; exact add_mem ha hb
    | single n c =>
      have h : θ i * halfStringEquiv χ hχ i ht hgen (Finsupp.single n c) =
          quantumInteger t ((n : ℤ) + 1) • halfKashiwaraF χ hχ i ht hgen (θ^(n) * c) := by
        rw [halfKashiwaraF_quantumDividedPower_mul ht hgen c.property]
        simp [hθ]
      rw [LinearMap.mulLeft_apply, h]
      exact (LinearMap.range _).smul_mem _ (LinearMap.mem_range_self _ _)

/-- `halfKashiwaraF ∘ halfKashiwaraE` is the identity on `θᵢ f`. -/
theorem halfKashiwaraF_halfKashiwaraE {P : Half χ hχ}
    (hP : P ∈ LinearMap.range (LinearMap.mulLeft K (θ i))) :
    halfKashiwaraF χ hχ i ht hgen (halfKashiwaraE χ hχ i ht hgen P) = P := by
  rw [← range_halfKashiwaraF ht hgen] at hP
  obtain ⟨Q, rfl⟩ := hP
  rw [halfKashiwaraE_halfKashiwaraF]

/-! ### Kernel elements times `θᵢ` -/

/-- `halfKashiwaraE (c θᵢ) = σᵢ c` for `c ∈ ker Lᵢ`, where `σᵢ = halfScale χ hχ (χ i)` is the
twist of `Lᵢ`: the string decomposition of `c θᵢ` is `(c θᵢ - θᵢ σᵢ c) + θᵢ σᵢ c`. -/
theorem halfKashiwaraE_mul_generator {c : Half χ hχ} (hc : c ∈ halfRemoveKer χ hχ i) :
    halfKashiwaraE χ hχ i ht hgen (c * θ i) = halfScale χ hχ (χ i) c := by
  have hsub : t - t⁻¹ ≠ 0 := sub_inv_ne_zero_of_quantumFactorial_ne_zero one_ne_zero (hgen 1)
  have hσ := halfScale_mem_halfRemoveKer (χ i) hc
  have hk := mul_halfGenerator_sub_mem_halfRemoveKer hc
  have h := halfKashiwaraE_quantumDividedPower_succ_mul ht hgen hσ 0
  rw [zero_add, quantumDividedPower_one hsub, quantumDividedPower_zero, one_mul] at h
  rw [← sub_add_cancel (c * θ i) (θ i * halfScale χ hχ (χ i) c), map_add,
    halfKashiwaraE_eq_zero_of_mem_halfRemoveKer ht hgen hk, zero_add, h]

/-- `halfKashiwaraE (θⱼ θᵢ) = χ i j θⱼ` for `j ≠ i`, the case `c = θⱼ` of
`TauCeti.halfKashiwaraE_mul_generator`. -/
theorem halfKashiwaraE_generator_mul_generator {j : I} (hij : i ≠ j) :
    halfKashiwaraE χ hχ i ht hgen (θ j * θ i) = χ i j • θ j := by
  have hj : θ j ∈ halfRemoveKer χ hχ i := by simp [halfRemove_generator, hij]
  rw [halfKashiwaraE_mul_generator ht hgen hj, halfScale_generator]

/-! ### Semilinear maps intertwining the operators -/

section Comm

variable {K' J : Type*} [Field K'] [DecidableEq J] {χ' : J → J → K'}
  {hχ' : ∀ i j, χ' i j = χ' j i} {j : J} {t' : K'} {σ : K →+* K'}
  {G : Half χ hχ →ₛₗ[σ] Half χ' hχ'} (ht' : χ' j j = t' ^ 2)
  (hg' : ∀ n, quantumFactorial t' n ≠ 0) (hp : σ t = t')

local notation "θ'" => halfGenerator χ' hχ' j

include hp

private theorem map_string_mul (hG : ∀ x, G (θ i * x) = θ' * G x) (n : ℕ) (x : Half χ hχ) :
    G (θ^(n) * x) = quantumDividedPower t' θ' n * G x := by
  simpa only [smul_eq_mul, hp] using
    G.map_quantumDividedPower_smul (x := θ i) (x' := θ') hG t n x

/-- A semilinear map intertwining the generator actions and carrying one derivative kernel
into the other intertwines `halfKashiwaraF` at matching parameters. -/
theorem halfKashiwaraF_apply_comm (hG : ∀ x, G (θ i * x) = θ' * G x)
    (hL : ∀ c ∈ halfRemoveKer χ hχ i, G c ∈ halfRemoveKer χ' hχ' j) (x : Half χ hχ) :
    halfKashiwaraF χ' hχ' j ht' hg' (G x) = G (halfKashiwaraF χ hχ i ht hgen x) := by
  refine LinearMap.congr_fun (half_linearMap_ext_quantumDividedPower_mul (i := i)
    (g := (halfKashiwaraF χ' hχ' j ht' hg').comp G)
    (g' := G.comp (halfKashiwaraF χ hχ i ht hgen)) hgen
    fun n c hc => ?_) x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, map_string_mul hp hG,
    halfKashiwaraF_quantumDividedPower_mul ht' hg' (hL c hc),
    halfKashiwaraF_quantumDividedPower_mul ht hgen hc, map_string_mul hp hG]

/-- A semilinear map intertwining the generator actions and carrying one derivative kernel
into the other intertwines `halfKashiwaraE` at matching parameters. -/
theorem halfKashiwaraE_apply_comm (hG : ∀ x, G (θ i * x) = θ' * G x)
    (hL : ∀ c ∈ halfRemoveKer χ hχ i, G c ∈ halfRemoveKer χ' hχ' j) (x : Half χ hχ) :
    halfKashiwaraE χ' hχ' j ht' hg' (G x) = G (halfKashiwaraE χ hχ i ht hgen x) := by
  refine LinearMap.congr_fun (half_linearMap_ext_quantumDividedPower_mul (i := i)
    (g := (halfKashiwaraE χ' hχ' j ht' hg').comp G)
    (g' := G.comp (halfKashiwaraE χ hχ i ht hgen)) hgen
    fun n c hc => ?_) x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, map_string_mul hp hG]
  cases n with
  | zero =>
    simp [halfKashiwaraE_eq_zero_of_mem_halfRemoveKer ht hgen hc,
      halfKashiwaraE_eq_zero_of_mem_halfRemoveKer ht' hg' (hL c hc)]
  | succ n =>
    rw [halfKashiwaraE_quantumDividedPower_succ_mul ht' hg' (hL c hc),
      halfKashiwaraE_quantumDividedPower_succ_mul ht hgen hc, map_string_mul hp hG]

end Comm

/-! ### Different indices -/

section Ne

variable {j : I} (hij : i ≠ j)
include hij

/-- For `i ≠ j`, `halfKashiwaraF` at `i` commutes with right multiplication by `θⱼ`. -/
theorem halfKashiwaraF_mul_generator_of_ne (x : Half χ hχ) :
    halfKashiwaraF χ hχ i ht hgen (x * θ j) = halfKashiwaraF χ hχ i ht hgen x * θ j :=
  halfKashiwaraF_apply_comm ht hgen ht hgen rfl (G := LinearMap.mulRight K (θ j))
    (fun _ => mul_assoc _ _ _)
    (fun _ hc => mul_mem hc (by simp [hij])) x

/-- For `i ≠ j`, `halfKashiwaraE` at `i` commutes with right multiplication by `θⱼ`. -/
theorem halfKashiwaraE_mul_generator_of_ne (x : Half χ hχ) :
    halfKashiwaraE χ hχ i ht hgen (x * θ j) = halfKashiwaraE χ hχ i ht hgen x * θ j :=
  halfKashiwaraE_apply_comm ht hgen ht hgen rfl (G := LinearMap.mulRight K (θ j))
    (fun _ => mul_assoc _ _ _)
    (fun _ hc => mul_mem hc (by simp [hij])) x

/-- For `i ≠ j`, `halfKashiwaraF` at `i` commutes with the right skew derivative `Rⱼ`. -/
theorem halfKashiwaraF_halfRemoveRight (x : Half χ hχ) :
    halfKashiwaraF χ hχ i ht hgen (halfRemoveRight χ hχ j x) =
      halfRemoveRight χ hχ j (halfKashiwaraF χ hχ i ht hgen x) :=
  halfKashiwaraF_apply_comm ht hgen ht hgen rfl (G := halfRemoveRight χ hχ j)
    (fun x => by simp [halfRemoveRight_mul, hij.symm])
    (fun c hc => by
      rw [mem_halfRemoveKer] at hc ⊢
      rw [halfRemove_halfRemoveRight, hc, map_zero]) x

/-- For `i ≠ j`, `halfKashiwaraE` at `i` commutes with the right skew derivative `Rⱼ`. -/
theorem halfKashiwaraE_halfRemoveRight (x : Half χ hχ) :
    halfKashiwaraE χ hχ i ht hgen (halfRemoveRight χ hχ j x) =
      halfRemoveRight χ hχ j (halfKashiwaraE χ hχ i ht hgen x) :=
  halfKashiwaraE_apply_comm ht hgen ht hgen rfl (G := halfRemoveRight χ hχ j)
    (fun x => by simp [halfRemoveRight_mul, hij.symm])
    (fun c hc => by
      rw [mem_halfRemoveKer] at hc ⊢
      rw [halfRemove_halfRemoveRight, hc, map_zero]) x

/-- For `i ≠ j`, `halfKashiwaraF` at `i` preserves `ker Rⱼ`. -/
theorem halfKashiwaraF_mem_halfRemoveRightKer {c : Half χ hχ}
    (hc : c ∈ halfRemoveRightKer χ hχ j) :
    halfKashiwaraF χ hχ i ht hgen c ∈ halfRemoveRightKer χ hχ j := by
  rw [mem_halfRemoveRightKer] at hc ⊢
  rw [← halfKashiwaraF_halfRemoveRight _ _ hij, hc, map_zero]

/-- For `i ≠ j`, `halfKashiwaraE` at `i` preserves `ker Rⱼ`. -/
theorem halfKashiwaraE_mem_halfRemoveRightKer {c : Half χ hχ}
    (hc : c ∈ halfRemoveRightKer χ hχ j) :
    halfKashiwaraE χ hχ i ht hgen c ∈ halfRemoveRightKer χ hχ j := by
  rw [mem_halfRemoveRightKer] at hc ⊢
  rw [← halfKashiwaraE_halfRemoveRight _ _ hij, hc, map_zero]

end Ne

end TauCeti
