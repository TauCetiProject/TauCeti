/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Basic
import Mathlib.Algebra.FiniteSupport.Basic
import TauCeti.LinearAlgebra.Finsupp.LinearCombination
import TauCeti.LinearAlgebra.LinearIndependent.NatSpan

/-!
# Expansions of reflection-invariant characters

Let `D` be a Cartan datum with weight lattice `X` and `Q⁺ = ⊕ ℕ αᵢ`. Let `P : X → S`, for a ring
`S`, be supported on `Q⁺` with `P 0 = 1`. The example, with `S = ℤ`, is `P γ = dim U⁻_(-γ)` for the
quantized enveloping algebra at a generic parameter. Then `∑_μ c(μ) P(μ - ν)` is the dimension at
the weight `ν` of a combination `∑_μ c(μ) ch M(μ)` of characters of Verma modules.

Suppose that `P ξ - P (ξ - αᵢ)` is invariant under the simple reflection `sᵢ`, and that a function
`ch ν = ∑_μ c(μ) P(μ - ν)`, with `c` supported on `λ - Q⁺`, is invariant under `sᵢ`. Then `c` is
alternating for the dot action of `sᵢ`: `c (sᵢ μ - αᵢ) = -c μ`
(`TauCeti.CartanDatum.apply_reflection_sub_root_eq_neg`). In the proof of the Weyl–Kac character
formula, with denominator `R`, the hypothesis on `P` is the form without `ρ` of the identity
`sᵢ (e^ρ R) = -e^ρ R`, and the conclusion is the next step, `sᵢ (e^ρ R ch) = -e^ρ R ch`, read off
on coefficients. Here neither `ρ` nor a completed group algebra is used.

For the proof, `g ξ = P ξ - P (ξ - αᵢ)` is supported on `Q⁺`, is invariant under `sᵢ`, and so
vanishes at `n αᵢ` for `n ≠ 0`. The invariance of `ch` gives `∑_μ d(μ) g(μ - ν) = 0` for every `ν`,
where `d μ = c (sᵢ μ) + c (μ - αᵢ)`. If `d ≠ 0`, choose `μ` with `d μ ≠ 0` for which `λ - μ` has the
least total coefficient at the simple roots other than `αᵢ`. The sum at `ν = μ` is then `d μ`.

The sums are finite because `(λ - Q⁺) ∩ (ν + Q⁺)` is finite
(`TauCeti.CartanDatum.finite_setOf_exists_add_eq_and_exists_eq_sub`).

## References

* V. G. Kac, *Infinite-dimensional Lie algebras*, third edition, §10.2 and §10.4.
-/

public section

namespace TauCeti.CartanDatum

variable {ι X Y S : Type*} [AddCommGroup X] [AddCommGroup Y] [Ring S] {D : CartanDatum ι X Y}

local notation "Σα" => Finsupp.linearCombination ℕ D.root

/-- The only multiple `-n αᵢ`, `n ∈ ℕ`, in `Q⁺` is `0`. -/
private theorem eq_zero_of_linearCombination_eq_neg_nsmul {i : ι} {γ : ι →₀ ℕ} {n : ℕ}
    (h : Σα γ = -(n • D.root i)) : n = 0 := by
  have h0 : γ + Finsupp.single i n = 0 :=
    (D.linearIndependent_root.restrict_scalars' ℕ).eq_zero_of_finsuppLinearCombination <| by
      rw [map_add, Finsupp.linearCombination_single, h, neg_add_cancel]
  have h1 : γ i = 0 ∧ n = 0 := by simpa using DFunLike.congr_fun h0 i
  exact h1.2

section Difference

variable {i : ι} {P : X → S}
  (hP : ∀ ξ, P ξ ≠ 0 → ∃ γ : ι →₀ ℕ, Finsupp.linearCombination ℕ D.root γ = ξ)

include hP

/-- If `P` is supported on `Q⁺`, then so is `ξ ↦ P ξ - P (ξ - αᵢ)`. -/
private theorem exists_of_sub_ne_zero {ξ : X} (h : P ξ - P (ξ - D.root i) ≠ 0) :
    ∃ γ : ι →₀ ℕ, Σα γ = ξ := by
  by_cases h0 : P ξ = 0
  · obtain ⟨γ, hγ⟩ := hP (ξ - D.root i) fun h1 => h (by rw [h0, h1, sub_zero])
    exact ⟨γ + Finsupp.single i 1, by simp [hγ]⟩
  · exact hP ξ h0

/-- If `P` is supported on `Q⁺` and `ξ ↦ P ξ - P (ξ - αᵢ)` is invariant under `sᵢ`, then this
difference vanishes at `n αᵢ` for `n ≠ 0`. -/
private theorem sub_eq_zero_of_nsmul
    (hsym : ∀ ξ, P (D.reflection i ξ) - P (D.reflection i ξ - D.root i) = P ξ - P (ξ - D.root i))
    {n : ℕ} (hn : n ≠ 0) : P (n • D.root i) - P (n • D.root i - D.root i) = 0 := by
  by_contra h
  rw [← hsym, map_nsmul, reflection_root_self] at h
  obtain ⟨γ, hγ⟩ := D.exists_of_sub_ne_zero hP h
  exact hn (D.eq_zero_of_linearCombination_eq_neg_nsmul (by rw [hγ, smul_neg]))

/-- If `P` is supported on `Q⁺` and `P 0 = 1`, then `P 0 - P (0 - αᵢ) = 1`. -/
private theorem sub_zero_eq_one (hP0 : P 0 = 1) : P 0 - P (0 - D.root i) = 1 := by
  suffices h : P (0 - D.root i) = 0 by rw [hP0, h, sub_zero]
  by_contra h
  obtain ⟨γ, hγ⟩ := hP _ h
  exact one_ne_zero (D.eq_zero_of_linearCombination_eq_neg_nsmul (i := i) (γ := γ) (n := 1)
    (by rw [hγ, one_smul, zero_sub]))

end Difference

/-- **Uniqueness of expansions**: `d` vanishes if `∑_μ d(μ) g(μ - ν) = 0` for every `ν`, when `g` is
supported on `Q⁺` with `g 0 = 1` and `g (n αᵢ) = 0` for `n > 0`, and `d` is supported on weights
`λ - ∑ⱼ aⱼ αⱼ` with `aⱼ ≥ 0` for `j ≠ i`. -/
private theorem eq_zero_of_finsum_eq_zero {i : ι} {g d : X → S} {lam : X}
    (hg : ∀ ξ, g ξ ≠ 0 → ∃ γ : ι →₀ ℕ, Σα γ = ξ) (hg0 : g 0 = 1)
    (hgi : ∀ n : ℕ, n ≠ 0 → g (n • D.root i) = 0)
    (hd : ∀ μ, d μ ≠ 0 → ∃ (γ : ι →₀ ℕ) (n : ℤ), γ i = 0 ∧ μ + Σα γ = lam + n • D.root i)
    (h : ∀ ν, ∑ᶠ μ, d μ * g (μ - ν) = 0) : d = 0 := by
  classical
  by_contra hne
  let T : Set (ι →₀ ℕ) := {γ | γ i = 0 ∧ ∃ μ, d μ ≠ 0 ∧ ∃ n : ℤ, μ + Σα γ = lam + n • D.root i}
  have hT : T.Nonempty := by
    obtain ⟨μ, hμ⟩ := Function.ne_iff.mp hne
    obtain ⟨γ, n, hγ, hn⟩ := hd μ hμ
    exact ⟨γ, hγ, μ, hμ, n, hn⟩
  obtain ⟨γ, ⟨hγi, μ, hμ, n, hn⟩, hmin⟩ :=
    exists_minimalFor_of_wellFoundedLT (· ∈ T) (Finsupp.degree : (ι →₀ ℕ) → ℕ) hT
  refine hμ ?_
  rw [← h μ, finsum_eq_single _ μ, sub_self, hg0, mul_one]
  intro κ hκ
  by_contra h0
  obtain ⟨δ, hδ⟩ := hg _ (right_ne_zero_of_mul h0)
  obtain ⟨γ', m, hγ'i, hm⟩ := hd κ (left_ne_zero_of_mul h0)
  -- Compare the coefficients at the simple roots other than `αᵢ`.
  have hrel : δ.mapRange (algebraMap ℕ ℤ) (map_zero _) +
      γ'.mapRange (algebraMap ℕ ℤ) (map_zero _) =
        γ.mapRange (algebraMap ℕ ℤ) (map_zero _) + Finsupp.single i (m - n) := by
    refine D.linearIndependent_root ?_
    rw [map_add, map_add, Finsupp.linearCombination_mapRange_algebraMap,
      Finsupp.linearCombination_mapRange_algebraMap, Finsupp.linearCombination_mapRange_algebraMap,
      Finsupp.linearCombination_single, hδ]
    linear_combination (norm := module) hm - hn
  have hj (j : ι) (hji : j ≠ i) : δ j + γ' j = γ j := by
    have := DFunLike.congr_fun hrel j
    simp only [add_apply, Finsupp.mapRange_apply, Finsupp.single_eq_of_ne hji, add_zero,
      eq_natCast] at this
    exact_mod_cast this
  have hγ : γ = γ' + δ.erase i := by
    ext j
    obtain rfl | hji := eq_or_ne j i
    · simp [hγi, hγ'i]
    · rw [add_apply, Finsupp.erase_ne hji, ← hj j hji, add_comm]
  have hdeg := hmin (j := γ') ⟨hγ'i, κ, left_ne_zero_of_mul h0, m, hm⟩
  rw [hγ, map_add] at hdeg
  have he : δ.erase i = 0 := by rw [← Finsupp.degree_eq_zero_iff]; omega
  have hδi : δ = Finsupp.single i (δ i) := by
    rw [← Finsupp.single_add_erase i δ, he, add_zero]
    simp
  rw [hδi, Finsupp.linearCombination_single] at hδ
  refine right_ne_zero_of_mul h0 (hδ ▸ hgi (δ i) fun hz => hκ ?_)
  rw [hz, zero_smul] at hδ
  exact (sub_eq_zero.mp hδ.symm)

variable (D) in
/-- Only finitely many weights `κ` satisfy `κ ∈ λ - Q⁺` and `κ ∈ ν + Q⁺`. -/
theorem finite_setOf_exists_add_eq_and_exists_eq_sub (lam ν : X) :
    {κ : X | (∃ γ : ι →₀ ℕ, κ + Finsupp.linearCombination ℕ D.root γ = lam) ∧
      ∃ δ : ι →₀ ℕ, Finsupp.linearCombination ℕ D.root δ = κ - ν}.Finite := by
  have hmem (γ : ι →₀ ℕ) : Σα γ ∈ Submodule.span ℕ (Set.range D.root) :=
    Finsupp.range_linearCombination ℕ (v := D.root) ▸ LinearMap.mem_range_self _ γ
  have hv : LinearIndependent ℕ D.root := D.linearIndependent_root.restrict_scalars' ℕ
  refine ((hv.finite_pairs_sub_mem_natSpan lam 0 ν).image Prod.fst).subset ?_
  rintro κ ⟨⟨γ, hγ⟩, δ, hδ⟩
  refine ⟨(κ, ν - κ), ⟨?_, ?_, add_sub_cancel κ ν⟩, rfl⟩
  · rw [← hγ, add_sub_cancel_left]
    exact hmem γ
  · rw [zero_sub, neg_sub, ← hδ]
    exact hmem δ

/-- If `f` is supported on `Q⁺` and `c` on `λ - Q⁺`, then `κ ↦ c(κ) f(κ - ν)` has finite support. -/
private theorem finite_support_mul {c f : X → S} {lam : X}
    (hf : ∀ ξ, f ξ ≠ 0 → ∃ γ : ι →₀ ℕ, Σα γ = ξ)
    (hc : ∀ μ, c μ ≠ 0 → ∃ γ : ι →₀ ℕ, μ + Σα γ = lam) (ν : X) :
    Function.HasFiniteSupport fun κ => c κ * f (κ - ν) :=
  (D.finite_setOf_exists_add_eq_and_exists_eq_sub lam ν).subset fun κ hκ =>
    ⟨hc κ (left_ne_zero_of_mul hκ), hf _ (right_ne_zero_of_mul hκ)⟩

/-- Let `g` be supported on `Q⁺` and `c` on `λ - Q⁺`, so that the sums below are finite. If
`ch ν - ch (ν + αᵢ) = ∑_κ c(κ) g(κ - ν)` for every `ν`, with `g` and `ch` invariant under `sᵢ`, then
the sums `∑_κ d(κ) g(κ - ν)` vanish for `d κ = c (sᵢ κ) + c (κ - αᵢ)`. -/
private theorem finsum_add_mul_eq_zero {i : ι} {g c ch : X → S} {lam : X}
    (hg : ∀ ξ, g ξ ≠ 0 → ∃ γ : ι →₀ ℕ, Σα γ = ξ) (hgs : ∀ ξ, g (D.reflection i ξ) = g ξ)
    (hc : ∀ μ, c μ ≠ 0 → ∃ γ : ι →₀ ℕ, μ + Σα γ = lam)
    (hF : ∀ ν, ∑ᶠ κ, c κ * g (κ - ν) = ch ν - ch (ν + D.root i))
    (hinv : ∀ ν, ch (D.reflection i ν) = ch ν) (ν : X) :
    ∑ᶠ κ, (c (D.reflection i κ) + c (κ - D.root i)) * g (κ - ν) = 0 := by
  have hs1 : Function.HasFiniteSupport fun κ => c (D.reflection i κ) * g (κ - ν) := by
    simpa only [← map_sub, hgs] using
      Function.HasFiniteSupport.fun_comp_of_injective (D.reflection i).injective
        (D.finite_support_mul hg hc (D.reflection i ν))
  have hs2 : Function.HasFiniteSupport fun κ => c (κ - D.root i) * g (κ - ν) := by
    simpa only [sub_sub_sub_cancel_right] using
      Function.HasFiniteSupport.fun_comp_of_injective (sub_left_injective (b := D.root i))
        (D.finite_support_mul hg hc (ν - D.root i))
  have hsum1 : ∑ᶠ κ, c (D.reflection i κ) * g (κ - ν) = ch ν - ch (ν - D.root i) := by
    rw [← finsum_comp_equiv (D.reflection i).toEquiv]
    simp only [LinearEquiv.coe_toEquiv, reflection_reflection]
    have h2 (κ : X) : g (D.reflection i κ - ν) = g (κ - D.reflection i ν) := by
      rw [← hgs (κ - D.reflection i ν), map_sub, reflection_reflection]
    simp only [h2]
    rw [hF, hinv, ← hinv (D.reflection i ν + D.root i), map_add, reflection_reflection,
      reflection_root_self, sub_eq_add_neg ν]
  have hsum2 : ∑ᶠ κ, c (κ - D.root i) * g (κ - ν) = ch (ν - D.root i) - ch ν := by
    rw [← finsum_comp_equiv (Equiv.addRight (D.root i))]
    simp only [Equiv.coe_addRight, add_sub_cancel_right]
    rw [finsum_congr fun κ => by rw [show κ + D.root i - ν = κ - (ν - D.root i) by abel], hF,
      sub_add_cancel]
  simp only [add_mul]
  rw [finsum_add_distrib hs1 hs2, hsum1, hsum2, sub_add_sub_cancel, sub_self]

/-- The weights `sᵢ (λ - γ)` and `λ - γ + αᵢ`, `γ ∈ Q⁺`, are of the form `λ + n αᵢ - γ'` with
`γ' ∈ Q⁺` not involving `αᵢ`. -/
private theorem exists_of_add_ne_zero {i : ι} {c : X → S} {lam κ : X}
    (hc : ∀ μ, c μ ≠ 0 → ∃ γ : ι →₀ ℕ, μ + Σα γ = lam)
    (hκ : c (D.reflection i κ) + c (κ - D.root i) ≠ 0) :
    ∃ (γ : ι →₀ ℕ) (n : ℤ), γ i = 0 ∧ κ + Σα γ = lam + n • D.root i := by
  classical
  have he (γ : ι →₀ ℕ) : Σα γ = γ i • D.root i + Σα (γ.erase i) := by
    conv_lhs => rw [← Finsupp.single_add_erase i γ, map_add, Finsupp.linearCombination_single]
  by_cases h1 : c (D.reflection i κ) = 0
  · obtain ⟨γ, hγ⟩ := hc (κ - D.root i) fun h2 => hκ (by rw [h1, h2, add_zero])
    refine ⟨γ.erase i, 1 - γ i, Finsupp.erase_same, ?_⟩
    rw [← hγ, he γ, sub_smul, one_smul, natCast_zsmul]
    abel
  · obtain ⟨γ, hγ⟩ := hc _ h1
    refine ⟨γ.erase i, D.pairing κ (D.coroot i) - γ i, Finsupp.erase_same, ?_⟩
    rw [← hγ, he γ, sub_smul, natCast_zsmul, reflection_apply]
    abel

/-- **Coefficients of a reflection-invariant character are alternating for the dot action.** Let
`P : X → S`, for a ring `S`, be supported on `Q⁺` with `P 0 = 1`, such that `P ξ - P (ξ - αᵢ)` is
invariant under `sᵢ`. If `ch ν = ∑_μ c(μ) P(μ - ν)` is invariant under `sᵢ` and `c` is supported on
`λ - Q⁺`, then `c (sᵢ μ - αᵢ) = -c μ`. -/
theorem apply_reflection_sub_root_eq_neg {i : ι} {P c ch : X → S} {lam : X}
    (hP : ∀ ξ, P ξ ≠ 0 → ∃ γ : ι →₀ ℕ, Finsupp.linearCombination ℕ D.root γ = ξ) (hP0 : P 0 = 1)
    (hsym : ∀ ξ, P (D.reflection i ξ) - P (D.reflection i ξ - D.root i) = P ξ - P (ξ - D.root i))
    (hc : ∀ μ, c μ ≠ 0 → ∃ γ : ι →₀ ℕ, μ + Finsupp.linearCombination ℕ D.root γ = lam)
    (hch : ∀ ν, ch ν = ∑ᶠ μ, c μ * P (μ - ν)) (hinv : ∀ ν, ch (D.reflection i ν) = ch ν) (μ : X) :
    c (D.reflection i μ - D.root i) = -c μ := by
  let g ξ := P ξ - P (ξ - D.root i)
  have hg (ξ : X) (h : g ξ ≠ 0) : ∃ γ : ι →₀ ℕ, Σα γ = ξ := D.exists_of_sub_ne_zero hP h
  have hF (ν : X) : ∑ᶠ κ, c κ * g (κ - ν) = ch ν - ch (ν + D.root i) := by
    rw [hch, hch, ← finsum_sub_distrib (D.finite_support_mul hP hc ν)
      (D.finite_support_mul hP hc (ν + D.root i))]
    exact finsum_congr fun κ => by simp only [g, mul_sub, sub_sub]
  have key : (fun κ => c (D.reflection i κ) + c (κ - D.root i)) = 0 :=
    D.eq_zero_of_finsum_eq_zero (i := i) hg (D.sub_zero_eq_one hP hP0)
      (fun n hn => D.sub_eq_zero_of_nsmul hP hsym hn) (fun κ hκ => D.exists_of_add_ne_zero hc hκ)
      (D.finsum_add_mul_eq_zero hg hsym hc hF hinv)
  have h := congrFun key (D.reflection i μ)
  simp only [reflection_reflection, Pi.zero_apply] at h
  exact eq_neg_of_add_eq_zero_right h

end TauCeti.CartanDatum
