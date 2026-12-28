/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.LowerStringBasis

import TauCeti.RepresentationTheory.Crystal.String.Filtration

/-!
# The filtration of a module by the length of strings

Let `M` be a module over a quantized enveloping algebra with generic parameter, and let `b` be a
lower string basis of `M` for the simple root `i` (`IsLowerStringBasis`). Let `wt j` be the weight
of `b j`, and let `φ j = ε j + ⟨wt j, hᵢ⟩`, or `0` if this is negative. If `M` is integrable along
`i`, then `φ j` is not negative and `ε j + φ j` is the length of the string through `j`. Let `W l`
be the span of the `b j` with `ε j + φ j ≥ l`.

This file proves that, if `M` is integrable along `i`, then `W l` is the span of the vectors
`Fᵢ^(n) x`, where `x` is a weight vector with `Eᵢ x = 0` and weight `μ` with `⟨μ, hᵢ⟩ ≥ l`. This
description does not mention `b`, so `W l` is the same for all lower string bases of `M` for `i`.

The formulas for `Fᵢ^(n) (b j)` and `Eᵢ^(n) (b j)` hold up to a combination of the `b k` on longer
strings, so the `W l` are stable under the divided powers. These are the hypotheses under which
`TauCeti.map_stringLengthQuotientBasis_of_iterate_eq_some` and the results that follow it describe
the endomorphisms that the divided powers induce on `W l / W (l + 1)`.

## Main results

In the namespace `TauCeti.QuantizedEnvelopingAlgebra.IsLowerStringBasis`:

* `span_le_stringLength_eq`: the description of `W l` by the vectors that `Eᵢ` kills.
* `quantumDividedPower_f_smul_sub_mem_length`, `quantumDividedPower_e_smul_sub_mem_length`: the
  formulas for the divided powers up to longer strings.
* `quantumDividedPower_f_smul_mem_span_length`, `quantumDividedPower_e_smul_mem_span_length`: the
  stability of `W l`.

## References

* M. Kashiwara, *Global crystal bases of quantum groups*, Duke Math. J. 69 (1993), 455--485.
* S. Ryom-Hansen, *A q-analogue of Kempf's vanishing theorem*, Mosc. Math. J. 3 (2003), 173--187,
  §3.
-/

public section

open Submodule

namespace TauCeti.QuantizedEnvelopingAlgebra.IsLowerStringBasis

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K} {M : Type*} [AddCommGroup M] [Module K M]
  [Module (QuantizedEnvelopingAlgebra D q) M] [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M]
  {I : Type*} {b : Module.Basis I K M} {i : ι} {wt : I → X} {ε : I → ℕ} {fc ec : I → Option I}
  (h : IsLowerStringBasis D q b i wt ε fc ec) (hq : IsGenericQuantumParameter q)

include h hq

/-! ### Weights along strings -/

/-- Moving `n` steps down a string lowers the weight by `n αᵢ`. -/
theorem wt_of_iterate_f_eq_some {n : ℕ} {j k : I} (hk : Option.iterate fc n j = some k) :
    wt k = wt j - n • D.root i := by
  rw [Option.eq_add_nsmul_of_iterate_eq_some (s := wt) (d := -D.root i)
    (fun _ _ hf => (h.wt_of_f_eq_some hq hf).trans (sub_eq_add_neg _ _)) hk, smul_neg,
    ← sub_eq_add_neg]

/-- Moving `n` steps up a string raises the weight by `n αᵢ`. -/
theorem wt_of_iterate_e_eq_some {n : ℕ} {j k : I} (hk : Option.iterate ec n j = some k) :
    wt k = wt j + n • D.root i :=
  Option.eq_add_nsmul_of_iterate_eq_some (s := wt)
    (fun _ _ he => by rw [h.wt_of_f_eq_some hq (h.f_eq_some_iff.2 he), sub_add_cancel]) hk

/-! ### The divided powers up to longer strings -/

/-- **The formula for `Fᵢ^(n)` up to longer strings**: `Fᵢ^(n) (b j)` is
`[ε j + n choose n]ᵢ b (fⁿ j)` modulo the span of the `b k` with `ε k + φ k > ε j + φ j`, where
`φ j = ε j + ⟨wt j, hᵢ⟩`, or `0` if this is negative. -/
theorem quantumDividedPower_f_smul_sub_mem_length (n : ℕ) (j : I) :
    quantumDividedPower (q ^ D.symmetrizer i) (f D q i) n • b j -
        quantumBinomial (q ^ D.symmetrizer i) (ε j + n) n • (Option.iterate fc n j).elim 0 b ∈
      span K (b '' {k | ε j + (ε j + D.pairing (wt j) (D.coroot i)).toNat <
        ε k + (ε k + D.pairing (wt k) (D.coroot i)).toNat}) := by
  -- All terms have weight `wt j - n αᵢ`, so the bound `ε k > ε j + n` gives the one on `ε + φ`.
  have hw := sub_mem (quantumDividedPower_f_smul_mem_weightSpace (h.mem_weightSpace j) i n
    (q ^ D.symmetrizer i)) (Submodule.smul_mem (weightSpace D q M (wt j - n • D.root i))
      (quantumBinomial (q ^ D.symmetrizer i) (ε j + n) n)
      (x := (Option.iterate fc n j).elim 0 b) (by
        cases hj : Option.iterate fc n j with
        | none => exact zero_mem _
        | some k => exact h.wt_of_iterate_f_eq_some hq hj ▸ h.mem_weightSpace k))
  refine b.mem_span_image.2 fun k hk => ?_
  have h1 := b.mem_span_image.1 (h.quantumDividedPower_f_smul_sub_mem hq n j) hk
  have h2 := weight_eq_of_repr_ne_zero hq h.mem_weightSpace hw (Finsupp.mem_support_iff.1 hk)
  have h3 := D.pairing_add_nsmul_root_coroot_self (wt k) i n
  rw [h2, sub_add_cancel] at h3
  rw [Set.mem_ofPred_eq] at h1 ⊢
  rw [h2]
  omega

/-- **The formula for `Eᵢ^(n)` up to longer strings**: if `M` is integrable along `i`, then
`Eᵢ^(n) (b j)` is `[φ j + n choose n]ᵢ b (eⁿ j)` modulo the span of the `b k` with
`ε k + φ k > ε j + φ j`, where `φ j = ε j + ⟨wt j, hᵢ⟩`. -/
theorem quantumDividedPower_e_smul_sub_mem_length (hM : IsIntegrableAlong D q M {i}) (n : ℕ)
    (j : I) :
    quantumDividedPower (q ^ D.symmetrizer i) (e D q i) n • b j -
        quantumBinomial (q ^ D.symmetrizer i) ((ε j + D.pairing (wt j) (D.coroot i)).toNat + n) n •
          (Option.iterate ec n j).elim 0 b ∈
      span K (b '' {k | ε j + (ε j + D.pairing (wt j) (D.coroot i)).toNat <
        ε k + (ε k + D.pairing (wt k) (D.coroot i)).toNat}) := by
  have h1 := apply_sub_mem_span_stringLength_lt b (φ := ε) (k := n) (b := j)
    (F := Algebra.lsmul K K M (quantumDividedPower (q ^ D.symmetrizer i) (e D q i) n))
    (h.isStringBasis hq hM).symm.ε_of_f_eq_some (h.quantumDividedPower_e_smul_sub_mem hq hM n j)
    (b.mem_span_image.2 fun k hk => ?_)
  · simpa only [add_comm (ε _), Algebra.lsmul_coe] using h1
  · have h2 := weight_eq_of_repr_ne_zero hq h.mem_weightSpace
      (quantumDividedPower_e_smul_mem_weightSpace (h.mem_weightSpace j) i n (q ^ D.symmetrizer i))
      (Finsupp.mem_support_iff.1 hk)
    have h3 := h.ε_add_pairing_nonneg hq hM j
    have h4 := h.ε_add_pairing_nonneg hq hM k
    rw [h2, D.pairing_add_nsmul_root_coroot_self] at h4
    rw [Set.mem_ofPred_eq, h2, D.pairing_add_nsmul_root_coroot_self]
    omega

/-! ### The filtration -/

/-- The span of the `b k` with `ε k + φ k ≥ l` is stable under `Fᵢ^(n)`, where
`φ k = ε k + ⟨wt k, hᵢ⟩`, or `0` if this is negative. -/
theorem quantumDividedPower_f_smul_mem_span_length (n : ℕ) {l : ℕ} {x : M}
    (hx : x ∈ span K (b '' {k | l ≤ ε k + (ε k + D.pairing (wt k) (D.coroot i)).toNat})) :
    quantumDividedPower (q ^ D.symmetrizer i) (f D q i) n • x ∈
      span K (b '' {k | l ≤ ε k + (ε k + D.pairing (wt k) (D.coroot i)).toNat}) :=
  apply_mem_span_le_stringLength
    (F := Algebra.lsmul K K M (quantumDividedPower (q ^ D.symmetrizer i) (f D q i) n))
    (fun {j k} hj => by
      rw [h.wt_of_f_eq_some hq hj, h.ε_of_f_eq_some hj, map_sub, LinearMap.sub_apply,
        D.pairing_root_coroot_self]
      omega)
    (h.quantumDividedPower_f_smul_sub_mem_length hq n) hx

variable (hM : IsIntegrableAlong D q M {i})
include hM

/-- If `M` is integrable along `i`, then the span of the `b k` with `ε k + φ k ≥ l` is stable under
`Eᵢ^(n)`, where `φ k = ε k + ⟨wt k, hᵢ⟩`. -/
theorem quantumDividedPower_e_smul_mem_span_length (n : ℕ) {l : ℕ} {x : M}
    (hx : x ∈ span K (b '' {k | l ≤ ε k + (ε k + D.pairing (wt k) (D.coroot i)).toNat})) :
    quantumDividedPower (q ^ D.symmetrizer i) (e D q i) n • x ∈
      span K (b '' {k | l ≤ ε k + (ε k + D.pairing (wt k) (D.coroot i)).toNat}) :=
  apply_mem_span_le_stringLength
    (F := Algebra.lsmul K K M (quantumDividedPower (q ^ D.symmetrizer i) (e D q i) n))
    (fun {j k} hj => by
      have h1 := (h.isStringBasis hq hM).symm.ε_of_f_eq_some hj
      have h2 := (h.isStringBasis hq hM).symm.φ_of_f_eq_some hj
      omega)
    (h.quantumDividedPower_e_smul_sub_mem_length hq hM n) hx

/-- **The filtration by the length of strings in terms of the vectors that `Eᵢ` kills.** Let `M` be
integrable along `i`. The span of the `b k` with `ε k + φ k ≥ l`, where `φ k = ε k + ⟨wt k, hᵢ⟩`, is
the span of the vectors `Fᵢ^(n) x`, where `x` has a weight `μ` with `⟨μ, hᵢ⟩ ≥ l` and `Eᵢ x = 0`. So
it does not depend on the lower string basis. -/
theorem span_le_stringLength_eq (l : ℕ) :
    span K (b '' {k | l ≤ ε k + (ε k + D.pairing (wt k) (D.coroot i)).toNat}) =
      span K {y | ∃ μ, l ≤ D.pairing μ (D.coroot i) ∧ ∃ x ∈ weightSpace D q M μ,
        e D q i • x = 0 ∧
          ∃ n, quantumDividedPower (q ^ D.symmetrizer i) (f D q i) n • x = y} := by
  have hgen := hq.pow (D.symmetrizer_pos i)
  refine le_antisymm (span_le.2 ?_) (span_le.2 ?_)
  · rintro _ ⟨j, hj, rfl⟩
    -- `b j` is `Fᵢ^(ε j) y`, and `y` is a sum of vectors `Fᵢ^(n) x` with `Eᵢ x = 0`.
    obtain ⟨y, hy, hyj⟩ := h.exists_mem_weightSpace_f_pow_smul_eq hq j
    obtain ⟨us, hus, -⟩ := hM.existsUnique_isStringDecomposition_f rfl hgen hy
    rw [SetLike.mem_coe, ← hyj, hus.eq_sum, Finsupp.smul_sum]
    refine sum_mem fun n _ => ?_
    dsimp only
    rw [quantumDividedPower_def, smul_assoc, smul_comm (f D q i ^ ε j), ← mul_smul, ← pow_add,
      ← quantumFactorial_smul_quantumDividedPower (quantumFactorial_ne_zero hgen (ε j + n)),
      smul_assoc]
    refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (subset_span
      ⟨_, ?_, us n, hus.mem_weightSpace n, hus.e_smul_eq_zero n, _, rfl⟩))
    have h1 := h.ε_add_pairing_nonneg hq hM j
    rw [Set.mem_ofPred_eq] at hj
    rw [D.pairing_add_nsmul_root_coroot_self, D.pairing_add_nsmul_root_coroot_self]
    omega
  · rintro _ ⟨μ, hμ, x, hx, -, n, rfl⟩
    refine h.quantumDividedPower_f_smul_mem_span_length hq n (b.mem_span_image.2 fun k hk => ?_)
    rw [Set.mem_ofPred_eq,
      weight_eq_of_repr_ne_zero hq h.mem_weightSpace hx (Finsupp.mem_support_iff.1 hk)]
    omega

end TauCeti.QuantizedEnvelopingAlgebra.IsLowerStringBasis
