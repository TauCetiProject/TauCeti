/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.Grading
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.Weight
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.HighestWeight.IntegralForm
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.KashiwaraIdentity
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.LocallyNilpotent
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.Verma.SingularVector

/-!
# Integral vectors of negative weight at `i`

Let `A = ℤ[v, v⁻¹]`, with `v` not a root of unity in the field `K`, let `U_A` be Lusztig's integral
form and `m` a vector of weight `λ` in a `U`-module that is killed by every `Eⱼ` and by a power of
`Fᵢ`. Let `μ = λ - γ` be a weight with `n₀ = -⟨μ, hᵢ⟩ ≥ 0`. Then every vector of weight `μ` in
`U_A m` is a sum `∑ (k ≥ n₀), Fᵢ^(k) u_k` with `u_k ∈ U_A m` of weight `μ + k αᵢ`.

Kashiwara's identity `u = ∑ (k ≥ n₀), (-1)^(k - n₀) [k - 1 choose k - n₀]ᵢ Fᵢ^(k) Eᵢ^(k) u` gives
these `u_k`: the coefficients are in `A`, and `U_A m` is stable under the `Eᵢ^(k)`.

For the quotient of the Verma module `M(λ)` with `⟨λ, hᵢ⟩ = N` by `U Fᵢ^(N + 1) m_λ` this is a
statement on Lusztig's algebra `f`: an integral `y ∈ f` of degree `γ` is the sum of an element of
`f θᵢ^(N + 1)` and of terms `θᵢ^(k) z_k`, `k ≥ n₀`, with `z_k` integral. For example, take `λ = 0`
and `y = θᵢ^(n) x` with `x` of degree `β` and `n > -⟨β, hᵢ⟩`. Then `n₀ = 2n + ⟨β, hᵢ⟩ > n`, so
`θᵢ^(n) x` is congruent modulo `f θᵢ` to a sum of terms with higher divided powers of `θᵢ`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.exists_negativeHalf_smul_eq_sum_quantumDividedPower_f_smul`:
  the statement on `U_A m`.
* `TauCeti.QuantizedEnvelopingAlgebra.exists_eq_mul_halfGenerator_pow_add_sum`: the statement on
  `f`.

## References

* M. Kashiwara, *Global crystal bases of quantum groups*, Duke Math. J. 69 (1993), 455--485,
  Section 4.
-/

public section

open Finset LaurentPolynomial

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] {D : CartanDatum ι X Y}
  [Field K] [Algebra ℤ[T;T⁻¹] K] {i : ι} {lam : X}

local notation "v" => laurentParameter K
local notation "U" => QuantizedEnvelopingAlgebra D (laurentParameter K)
local notation "H" => Half (cartanBraiding D (laurentParameter K))
  (cartanBraiding_symm D (laurentParameter K))
local notation "θ" => halfGenerator (cartanBraiding D (laurentParameter K))
  (cartanBraiding_symm D (laurentParameter K))
local notation "𝒢" => halfGradedPiece (cartanBraiding D (laurentParameter K))
  (cartanBraiding_symm D (laurentParameter K))
local notation "E^(" i ", " n ")" => quantumDividedPower (laurentParameter K ^ D.symmetrizer i)
  (e D (laurentParameter K) i) n
local notation "F^(" i ", " n ")" => quantumDividedPower (laurentParameter K ^ D.symmetrizer i)
  (f D (laurentParameter K) i) n

/-- The Gaussian binomials in `v ^ d` are in the image of `ℤ[v, v⁻¹]`. -/
private theorem exists_algebraMap_eq_quantumBinomial (d n r : ℕ) :
    ∃ a : ℤ[T;T⁻¹], algebraMap ℤ[T;T⁻¹] K a = quantumBinomial (v ^ d) n r := by
  refine ⟨AddMonoidAlgebra.mapDomainAlgHom ℤ ℤ (AddMonoidHom.mulRight (d : ℤ))
    (laurentQuantumBinomial n r), ?_⟩
  rw [algebraMap_eq_laurentEval_laurentParameter,
    laurentEval_mapDomainAlgHom_mulRight_laurentQuantumBinomial, zpow_natCast,
    val_laurentParameterUnit]

variable {M : Type*} [AddCommGroup M] [Module K M]
  [Module (QuantizedEnvelopingAlgebra D (laurentParameter K)) M]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D (laurentParameter K)) M] {m : M}

/-- `Eᵢ^(γᵢ + 1)` kills the vectors `y⁻ m` with `y` of degree `γ`. -/
private theorem e_pow_succ_smul_negativeHalf_smul_eq_zero (hv : IsGenericQuantumParameter v)
    (hm : m ∈ weightSpace D v M lam) (he : ∀ j, e D v j • m = 0) {γ : ι →₀ ℕ} {y : H}
    (hy : y ∈ 𝒢 γ) : e D v i ^ (γ i + 1) • negativeHalf D v y • m = 0 := by
  have h := e_pow_smul_mem_weightSpace (negativeHalf_smul_mem_weightSpace hm hy
    (sub_add_cancel lam _)) i (γ i + 1)
  obtain ⟨x, hx⟩ := exists_negativeHalf_smul_eq hm he (e D v i ^ (γ i + 1) * negativeHalf D v y)
  rw [mul_smul] at hx
  rw [hx] at h ⊢
  refine negativeHalf_smul_eq_zero_of_forall_decompose_eq_zero hv hm h fun δ hδ => ?_
  have h1 : Finsupp.linearCombination ℕ D.root (Finsupp.single i (γ i + 1) + δ) =
      Finsupp.linearCombination ℕ D.root γ := by
    rw [map_add, Finsupp.linearCombination_single]
    refine add_left_cancel (a := lam - Finsupp.linearCombination ℕ D.root γ) ?_
    rw [← add_assoc, hδ, sub_add_cancel]
  have h2 := DFunLike.congr_fun ((D.linearIndependent_root.restrict_scalars' ℕ) h1) i
  rw [add_apply, Finsupp.single_eq_same] at h2
  omega

/-- **Integral vectors of negative weight at `i`.** Assume that `v` is not a root of unity. Let `m`
be a vector of weight `λ` killed by every `Eⱼ` and by a power of `Fᵢ`, and let `y ∈ f` be
homogeneous of degree `γ` with `y⁻ ∈ U_A⁻`. If `n₀ = -⟨λ - γ, hᵢ⟩` is not negative, then
`y⁻ m = ∑ (n₀ ≤ k ≤ γᵢ), Fᵢ^(k) z_k⁻ m`, where `z_k ∈ f` is homogeneous of degree `γ - k αᵢ` and
`z_k⁻ ∈ U_A⁻`. -/
theorem exists_negativeHalf_smul_eq_sum_quantumDividedPower_f_smul
    (hv : IsGenericQuantumParameter v) (hm : m ∈ weightSpace D v M lam)
    (he : ∀ j, e D v j • m = 0) (hf : ∃ N : ℕ, f D v i ^ N • m = 0) {γ : ι →₀ ℕ} {y : H}
    (hy : y ∈ 𝒢 γ) (hyA : negativeHalf D v y ∈ integralFormNegative D K) {n₀ : ℕ}
    (hn₀ : D.pairing (lam - Finsupp.linearCombination ℕ D.root γ) (D.coroot i) = -n₀) :
    ∃ z : ℕ → H, (∀ k, z k ∈ 𝒢 (γ - Finsupp.single i k)) ∧
      (∀ k, negativeHalf D v (z k) ∈ integralFormNegative D K) ∧
      negativeHalf D v y • m = ∑ k ∈ Icc n₀ (γ i), F^(i, k) • negativeHalf D v (z k) • m := by
  have hgen : IsGenericQuantumParameter (v ^ D.symmetrizer i) := hv.pow (D.symmetrizer_pos i)
  have hu := negativeHalf_smul_mem_weightSpace hm hy (sub_add_cancel lam _)
  have hz (k : ℕ) : ∃ z ∈ 𝒢 (γ - Finsupp.single i k),
      negativeHalf D v z ∈ integralFormNegative D K ∧ (k ≤ γ i → negativeHalf D v z • m =
        ((-1) ^ (k - n₀) * quantumBinomial (v ^ D.symmetrizer i) (k - 1) (k - n₀)) •
          E^(i, k) • negativeHalf D v y • m) := by
    by_cases hk : k ≤ γ i
    · obtain ⟨a, ha⟩ := exists_algebraMap_eq_quantumBinomial (K := K) (D.symmetrizer i) (k - 1)
        (k - n₀)
      have hx : (((-1) ^ (k - n₀) * a) • (E^(i, k) * negativeHalf D v y)) • m =
          ((-1) ^ (k - n₀) * quantumBinomial (v ^ D.symmetrizer i) (k - 1) (k - n₀)) •
            E^(i, k) • negativeHalf D v y • m := by
        rw [← algebraMap_smul K ((-1) ^ (k - n₀) * a), smul_assoc, mul_smul E^(i, k), map_mul, ha,
          map_pow, map_neg, map_one]
      obtain ⟨z, hz, hzA, h⟩ := exists_mem_halfGradedPiece_negativeHalf_smul_eq hv hm he
        (x := ((-1) ^ (k - n₀) * a) • (E^(i, k) * negativeHalf D v y))
        (Subalgebra.smul_mem _ (mul_mem (quantumDividedPower_e_mem_integralForm i k)
          (integralFormNegative_le_integralForm D K hyA)) _)
        (mu := lam - Finsupp.linearCombination ℕ D.root γ + k • D.root i)
        (by
          rw [hx]
          exact Submodule.smul_mem _ _ (quantumDividedPower_e_smul_mem_weightSpace hu i k _))
        (γ := γ - Finsupp.single i k) (by
          rw [add_assoc, ← Finsupp.linearCombination_single ℕ k i, ← map_add,
            add_tsub_cancel_of_le (Finsupp.single_le_iff.2 hk), sub_add_cancel])
      exact ⟨z, hz, hzA, fun _ => h.trans hx⟩
    · exact ⟨0, zero_mem _, by rw [map_zero]; exact zero_mem _, fun h => absurd h hk⟩
  choose z hz hzA h using hz
  refine ⟨z, hz, hzA, ?_⟩
  refine (eq_sum_quantumDividedPower_f_smul_quantumDividedPower_e_smul i hgen hu hn₀
    (e_pow_succ_smul_negativeHalf_smul_eq_zero hv hm he hy)
    (exists_f_pow_smul_smul_eq_zero (fun j _ => quantumFactorial_ne_zero hgen _) _ hf)).trans ?_
  rw [Finset.Ico_add_one_right_eq_Icc]
  refine sum_congr rfl fun k hk => ?_
  rw [h k (mem_Icc.1 hk).2, smul_comm F^(i, k) (_ : K)]

/-- **Integral elements of `f` modulo `f θᵢ^(N + 1)`.** Assume that `v` is not a root of unity. Let
`λ` be a weight with `⟨λ, hᵢ⟩ = N`, and let `y ∈ f` be homogeneous of degree `γ` with `y⁻ ∈ U_A⁻`.
If `n₀ = -⟨λ - γ, hᵢ⟩` is not negative, then `y = w θᵢ^(N + 1) + ∑ (n₀ ≤ k ≤ γᵢ), θᵢ^(k) z_k`, where
`z_k` is homogeneous of degree `γ - k αᵢ` and `z_k⁻ ∈ U_A⁻`. Here `θᵢ^(N + 1)` is the ordinary power
and `θᵢ^(k)` the divided power. -/
theorem exists_eq_mul_halfGenerator_pow_add_sum (hv : IsGenericQuantumParameter v) {N : ℕ}
    (hN : D.coweight lam i = N) {γ : ι →₀ ℕ} {y : H} (hy : y ∈ 𝒢 γ)
    (hyA : negativeHalf D v y ∈ integralFormNegative D K) {n₀ : ℕ}
    (hn₀ : D.pairing (lam - Finsupp.linearCombination ℕ D.root γ) (D.coroot i) = -n₀) :
    ∃ (w : H) (z : ℕ → H), (∀ k, z k ∈ 𝒢 (γ - Finsupp.single i k)) ∧
      (∀ k, negativeHalf D v (z k) ∈ integralFormNegative D K) ∧
      y = w * θ i ^ (N + 1) +
        ∑ k ∈ Icc n₀ (γ i), quantumDividedPower (v ^ D.symmetrizer i) (θ i) k * z k := by
  let S := Submodule.span U {f D v i ^ (N + 1) • vermaVector D v lam}
  let π := S.mkQ
  have hm : π (vermaVector D v lam) ∈ weightSpace D v (VermaModule D v lam ⧸ S) lam :=
    mem_weightSpace.2 fun y => by
      rw [← map_smul, k_smul_vermaVector, LinearMap.map_smul_of_tower]
  obtain ⟨z, hz, hzA, h⟩ := exists_negativeHalf_smul_eq_sum_quantumDividedPower_f_smul hv hm
    (fun j => by rw [← map_smul, e_smul_vermaVector, map_zero])
    ⟨N + 1, by
      rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact Submodule.mem_span_singleton_self _⟩ hy hyA hn₀
  obtain ⟨w, hw⟩ := (VermaModule.negativeHalf_smul_mem_span_f_pow_succ_smul_iff hv.ne_zero hN
    (x := y - ∑ k ∈ Icc n₀ (γ i), quantumDividedPower (v ^ D.symmetrizer i) (θ i) k * z k)).1 (by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_smul, map_sub, sub_smul, h,
        map_sum, sum_smul, sub_eq_zero]
      refine sum_congr rfl fun k _ => ?_
      rw [map_mul, map_quantumDividedPower, negativeHalf_generator, mul_smul])
  exact ⟨w, z, hz, hzA, by rw [← hw, sub_add_cancel]⟩

end TauCeti.QuantizedEnvelopingAlgebra
