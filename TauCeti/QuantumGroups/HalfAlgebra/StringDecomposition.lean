/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.RankOne
public import TauCeti.QuantumGroups.HalfAlgebra.SkewDerivative.Kernel
public import TauCeti.QuantumGroups.QuantumInteger.Factorial

import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import TauCeti.Algebra.Algebra.Subalgebra.LinearDisjoint

/-!
# String decomposition of the half algebra

Let `f` be the half algebra of a Cartan datum at `q`, let `i` be an index with `qᵢ = q^(dᵢ)`
generic, and let `Lᵢ` be the left skew derivative at `θᵢ`. Every `x ∈ f` can be written in exactly
one way as a finite sum

`x = Σ θᵢ^(n) xₙ` with `Lᵢ xₙ = 0`,

where `θᵢ^(n) = θᵢⁿ / [n]ᵢ!`. Kashiwara's operators on `f` shift this decomposition:
`halfKashiwaraF x = Σ θᵢ^(n+1) xₙ` and `halfKashiwaraE x = Σ_(n ≥ 1) θᵢ^(n-1) xₙ`.

In Kashiwara's conventions the half algebra is that of the bicharacter `q^(-(αᵢ, αⱼ))`, and `Lᵢ`
is his derivation `e'ᵢ`. This is the case of the parameter `q⁻¹` here; the divided powers for
`qᵢ⁻¹` and for `qᵢ` agree (`TauCeti.quantumDividedPower_inv`).

## Main definitions

* `TauCeti.halfStringEquiv`: the string decomposition, as a linear equivalence from the finitely
  supported sequences in `ker Lᵢ` to `f`.
* `TauCeti.halfKashiwaraF`, `TauCeti.halfKashiwaraE`: Kashiwara's operators on `f`, usually
  written as `fᵢ` and `eᵢ` with a tilde.

## Main results

* `TauCeti.halfRemove_quantumDividedPower_succ_mul`: the action of `Lᵢ` on `θᵢ^(n+1) x`.
* `TauCeti.halfKashiwaraE_halfKashiwaraF`: `halfKashiwaraE ∘ halfKashiwaraF = 1`.
* `TauCeti.halfKashiwaraE_eq_zero_iff`: `halfKashiwaraE` and `Lᵢ` have the same kernel.

## References

* M. Kashiwara, *On crystal bases of the q-analogue of universal enveloping algebras*, Duke
  Math. J. 63 (1991), §3.
-/

public section

noncomputable section

namespace TauCeti

open FreeAlgebra Polynomial

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K} {i : ι}

local notation "χ" => cartanBraiding D q
local notation "hχ" => cartanBraiding_symm D q
local notation "H" => Half (cartanBraiding D q) (cartanBraiding_symm D q)
local notation "θ" => halfGenerator (cartanBraiding D q) (cartanBraiding_symm D q)
local notation "θ^(" n ")" => quantumDividedPower (q ^ D.symmetrizer i)
  (halfGenerator (cartanBraiding D q) (cartanBraiding_symm D q) i) n

/-- `Lᵢ(θᵢ^(n+1) x) = qᵢⁿ θᵢ^(n) x + qᵢ^(2(n+1)) θᵢ^(n+1) Lᵢ(x)`, if `[n+1]ᵢ! ≠ 0`. -/
theorem halfRemove_quantumDividedPower_succ_mul {n : ℕ}
    (hne : quantumFactorial (q ^ D.symmetrizer i) (n + 1) ≠ 0) (x : H) :
    halfRemove χ hχ i (θ^(n + 1) * x) =
      (q ^ D.symmetrizer i) ^ n • (θ^(n) * x) +
        (q ^ D.symmetrizer i) ^ (2 * (n + 1)) • (θ^(n + 1) * halfRemove χ hχ i x) := by
  rw [quantumFactorial_succ] at hne
  have hq : q ^ D.symmetrizer i - (q ^ D.symmetrizer i)⁻¹ ≠ 0 := fun h => by
    rw [quantumInteger_def, h, div_zero, mul_zero] at hne
    exact hne rfl
  have hpow : halfRemove χ hχ i (θ i ^ (n + 1)) =
      ((q ^ D.symmetrizer i) ^ n * quantumInteger (q ^ D.symmetrizer i) ((n : ℤ) + 1)) •
        θ i ^ n := by
    rw [← halfMk_ι, ← map_pow, halfRemove_halfMk, freeRemove_ι_pow_succ, cartanBraiding_self,
      ← sum_range_pow_two_mul_eq_pow_mul_quantumInteger hq, map_smul, map_pow]
    simp only [pow_mul]
  rw [SigmaDerivation.leibniz, quantumDividedPower_def, map_smul, map_smul, hpow, map_pow,
    halfScale_generator, cartanBraiding_self, smul_pow, ← pow_mul, quantumDividedPower_def,
    quantumFactorial_succ, add_comm]
  simp only [smul_mul_assoc, smul_smul]
  congr 2
  · field_simp [left_ne_zero_of_mul hne, right_ne_zero_of_mul hne]
  · ring

/-! ### The string decomposition -/

variable (hgen : IsGenericQuantumParameter (q ^ D.symmetrizer i))

variable (D q i) in
/-- The map `(xₙ) ↦ Σ θᵢ^(n) xₙ`. -/
private def stringSum : (ℕ →₀ halfRemoveKer χ hχ i) →ₗ[K] H :=
  Finsupp.lsum K fun n => LinearMap.mulLeft K (θ^(n)) ∘ₗ (halfRemoveKer χ hχ i).val.toLinearMap

private theorem stringSum_apply (a : ℕ →₀ halfRemoveKer χ hχ i) :
    stringSum D q i a = a.sum fun n x => θ^(n) * (x : H) := by
  rw [stringSum, Finsupp.lsum_apply]
  refine Finsupp.sum_congr fun n _ => ?_
  rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply, Subalgebra.coe_val]

include hgen in
private theorem stringSum_injective : Function.Injective (stringSum D q i) := by
  have hd : (Algebra.adjoin K {θ i}).LinearDisjoint (halfRemoveKer χ hχ i) :=
    linearDisjoint_adjoin_halfGenerator_halfRemoveKer fun n =>
      (IsRegular.of_ne_zero (freePairing_ι_pow_ι_pow_ne_zero D hgen n)).left
  exact (injective_iff_map_eq_zero _).2 fun a ha => hd.eq_zero_of_finsuppSum_mul_eq_zero
    (fun n => Subalgebra.quantumDividedPower_mem _ (Algebra.self_mem_adjoin_singleton K _) _ n)
    (linearIndependent_quantumDividedPower_halfGenerator D hgen) (by rw [← ha, stringSum_apply])

include hgen in
private theorem stringSum_surjective : Function.Surjective (stringSum D q i) := by
  rw [← LinearMap.range_eq_top, eq_top_iff, ← adjoin_halfGenerator_mul_halfRemoveKer_eq_top χ hχ i,
    Submodule.mul_le]
  intro p hp x hx
  rw [Subalgebra.mem_toSubmodule, Algebra.adjoin_singleton_eq_range_aeval] at hp
  obtain ⟨g, rfl⟩ := hp
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  induction g using Polynomial.induction_on' with
  | add g g' hg hg' => rw [map_add, add_mul]; exact add_mem hg hg'
  | monomial n c =>
    refine ⟨Finsupp.single n ((c * quantumFactorial (q ^ D.symmetrizer i) n) • ⟨x, hx⟩), ?_⟩
    rw [stringSum_apply, Finsupp.sum_single_index (by simp), aeval_monomial, ← Algebra.smul_def,
      quantumDividedPower_def]
    simp [smul_smul, quantumFactorial_ne_zero hgen n]

/-- **The string decomposition of the half algebra**: for generic `qᵢ`, the map
`(xₙ) ↦ Σ θᵢ^(n) xₙ` from the finitely supported sequences in `ker Lᵢ` is bijective. -/
def halfStringEquiv : (ℕ →₀ halfRemoveKer χ hχ i) ≃ₗ[K] H :=
  .ofBijective (stringSum D q i) ⟨stringSum_injective hgen, stringSum_surjective hgen⟩

/-- The string decomposition is inverse to `(xₙ) ↦ Σ θᵢ^(n) xₙ`. -/
theorem halfStringEquiv_apply (a : ℕ →₀ halfRemoveKer χ hχ i) :
    halfStringEquiv hgen a = a.sum fun n x => θ^(n) * (x : H) :=
  stringSum_apply a

@[simp]
theorem halfStringEquiv_single (n : ℕ) (x : halfRemoveKer χ hχ i) :
    halfStringEquiv hgen (Finsupp.single n x) = θ^(n) * (x : H) := by
  rw [halfStringEquiv_apply, Finsupp.sum_single_index (by simp)]

/-- The decomposition of `θᵢ^(n) x` with `Lᵢ x = 0` has the single term `x` in place `n`. -/
@[simp]
theorem halfStringEquiv_symm_quantumDividedPower_mul (n : ℕ) (x : halfRemoveKer χ hχ i) :
    (halfStringEquiv hgen).symm (θ^(n) * (x : H)) = Finsupp.single n x := by
  rw [LinearEquiv.symm_apply_eq, halfStringEquiv_single]

/-! ### Kashiwara's operators -/

/-- **Kashiwara's operator**, lowering on the half algebra:
`halfKashiwaraF (Σ θᵢ^(n) xₙ) = Σ θᵢ^(n+1) xₙ` for `Lᵢ xₙ = 0`. -/
def halfKashiwaraF : H →ₗ[K] H :=
  (halfStringEquiv hgen).toLinearMap ∘ₗ Finsupp.lmapDomain _ K Nat.succ ∘ₗ
    (halfStringEquiv hgen).symm.toLinearMap

/-- **Kashiwara's operator**, raising on the half algebra:
`halfKashiwaraE (Σ θᵢ^(n) xₙ) = Σ_(n ≥ 1) θᵢ^(n-1) xₙ` for `Lᵢ xₙ = 0`. -/
def halfKashiwaraE : H →ₗ[K] H :=
  (halfStringEquiv hgen).toLinearMap ∘ₗ Finsupp.lcomapDomain Nat.succ Nat.succ_injective ∘ₗ
    (halfStringEquiv hgen).symm.toLinearMap

theorem halfKashiwaraF_halfStringEquiv (a : ℕ →₀ halfRemoveKer χ hχ i) :
    halfKashiwaraF hgen (halfStringEquiv hgen a) =
      halfStringEquiv hgen (a.mapDomain Nat.succ) := by
  simp [halfKashiwaraF]

theorem halfKashiwaraE_halfStringEquiv (a : ℕ →₀ halfRemoveKer χ hχ i) :
    halfKashiwaraE hgen (halfStringEquiv hgen a) =
      halfStringEquiv hgen (a.comapDomain Nat.succ Nat.succ_injective.injOn) := by
  simp [halfKashiwaraE, Finsupp.lcomapDomain]

/-- `halfKashiwaraF (θᵢ^(n) x) = θᵢ^(n+1) x` when `Lᵢ x = 0`. -/
theorem halfKashiwaraF_quantumDividedPower_mul (n : ℕ) {x : H} (hx : halfRemove χ hχ i x = 0) :
    halfKashiwaraF hgen (θ^(n) * x) = θ^(n + 1) * x := by
  have h := halfKashiwaraF_halfStringEquiv hgen (Finsupp.single n ⟨x, mem_halfRemoveKer.2 hx⟩)
  rwa [Finsupp.mapDomain_single, halfStringEquiv_single, halfStringEquiv_single] at h

/-- `halfKashiwaraE ∘ halfKashiwaraF = 1` on the half algebra. -/
@[simp]
theorem halfKashiwaraE_halfKashiwaraF (x : H) :
    halfKashiwaraE hgen (halfKashiwaraF hgen x) = x := by
  obtain ⟨a, rfl⟩ := (halfStringEquiv hgen).surjective x
  rw [halfKashiwaraF_halfStringEquiv, halfKashiwaraE_halfStringEquiv,
    Finsupp.comapDomain_mapDomain _ Nat.succ_injective]

/-- `halfKashiwaraE (θᵢ^(n+1) x) = θᵢ^(n) x` when `Lᵢ x = 0`. -/
theorem halfKashiwaraE_quantumDividedPower_succ_mul (n : ℕ) {x : H}
    (hx : halfRemove χ hχ i x = 0) :
    halfKashiwaraE hgen (θ^(n + 1) * x) = θ^(n) * x := by
  rw [← halfKashiwaraF_quantumDividedPower_mul hgen n hx, halfKashiwaraE_halfKashiwaraF]

/-- `halfKashiwaraE` and the skew derivative `Lᵢ` have the same kernel. -/
theorem halfKashiwaraE_eq_zero_iff {x : H} :
    halfKashiwaraE hgen x = 0 ↔ halfRemove χ hχ i x = 0 := by
  constructor
  · obtain ⟨a, rfl⟩ := (halfStringEquiv hgen).surjective x
    intro h
    rw [halfKashiwaraE_halfStringEquiv, LinearEquiv.map_eq_zero_iff] at h
    have ha : a = Finsupp.single 0 (a 0) := by
      ext (_ | n)
      · simp
      · simpa using congrArg Subtype.val (DFunLike.congr_fun h n)
    rw [ha, halfStringEquiv_single, quantumDividedPower_zero, one_mul]
    exact mem_halfRemoveKer.1 (a 0).property
  · intro hx
    have h := halfKashiwaraE_halfStringEquiv hgen (Finsupp.single 0 ⟨x, mem_halfRemoveKer.2 hx⟩)
    rw [halfStringEquiv_single, quantumDividedPower_zero, one_mul] at h
    rw [h, LinearEquiv.map_eq_zero_iff]
    ext n
    simp

end TauCeti
