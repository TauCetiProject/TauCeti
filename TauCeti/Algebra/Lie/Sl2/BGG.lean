/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.HighestWeight.Presentation
public import TauCeti.Algebra.Lie.HighestWeight.Verma.BGG
public import TauCeti.Algebra.Lie.Sl2.DiagonalCartan
import TauCeti.Algebra.Lie.Sl2.Center

/-!
# The Bernstein–Gelfand–Gelfand resolution for `sl₂`

Let `L = sl (Fin 2) K` over a field of characteristic zero, with the diagonal Cartan subalgebra
and the base `TauCeti.slTwoPositiveBase K`, which selects `e = E₀₁` as positive; weights are read
in the coordinate `t = λ(h)` through `TauCeti.slTwoWeight`. The Weyl group is `{1, s}`, and the
dot action of `s` is `t ↦ s(t + 1) - 1 = -t - 2` (`TauCeti.dotAction_ofIdx_slTwoWeight`).

For a natural number `n`, the Bernstein–Gelfand–Gelfand resolution of the irreducible module
`L(n)`, of dimension `n + 1` (`TauCeti.finrank_irreducibleQuotient_slTwoWeight`), is the short
exact sequence

`0 → M(-n - 2) → M(n) → L(n) → 0`,

whose first map is the embedding `M(s ⬝ n) ↪ M(n)` of `TauCeti.simpleRootVermaHom` carrying the
canonical generator to `f^{n+1} · v_n`, for `f = E₁₀`, and whose second map is the projection
carrying the canonical generator to a highest weight vector. For `n = 1` it is the resolution
`0 → M(-3) → M(1) → V₁ → 0` of the two-dimensional representation, the first map carrying the
generator to `f² · v₁`.

The same sequence is the Bernstein–Gelfand–Gelfand complex `TauCeti.IsDominantIntegral.bggComplex`
of `L(1)`: its terms are indexed by the Weyl group `{1, s}`, and its differential carries the
generator of `M(s·1) = M(-3)` to a nonzero multiple of `f² · v₁`. With the linear action
`s(1) = -1` in place of the dot action there is no such sequence, as every map `M(-1) → M(1)` is
zero.

## Main results

* `TauCeti.injective_simpleRootVermaHom_slTwo`: the embedding `M(-n - 2) ↪ M(n)`.
* `TauCeti.exact_simpleRootVermaHom_slTwo`: **the exactness of `M(-n - 2) → M(n) → L(n)`**.
* `TauCeti.bggDifferential_slTwo_one`: the BGG complex of `L(1)`.
* `TauCeti.subsingleton_vermaModuleHom_slTwo`: there is no nonzero map `M(-1) → M(1)`.

## References

* J. E. Humphreys, *Representations of Semisimple Lie Algebras in the BGG Category `O`*, GSM 94,
  §§6.1–6.3.
-/

public section

open LieAlgebra LieModule

namespace TauCeti

variable {K : Type*} [Field K] [CharZero K]

variable (K) in
/-- **The Verma embedding `M(-n - 2) ↪ M(n)` for `sl₂`**: the map `M(s ⬝ n) → M(n)` carrying the
canonical generator to `f^{n+1} · v_n`, for `f = E₁₀`, is injective. Its domain is the Verma
module of weight `s ⬝ n = -n - 2` (`TauCeti.dotAction_ofIdx_slTwoWeight`). -/
theorem injective_simpleRootVermaHom_slTwo (n : ℕ) :
    Function.Injective (simpleRootVermaHom (lam := slTwoWeight (n : K)) (n := n)
      slTwoRootIndex_mem_support (by simp) (SpecialLinear.single (1 : Fin 2) 0 one_ne_zero (1 : K))
      (by simpa only [Weight.coe_neg, coe_slTwoRootIndex] using
        single_one_zero_mem_rootSpace_neg_slTwoRoot (1 : K))) :=
  injective_simpleRootVermaHom _ _ _ _ (isSl2Triple_single (zero_ne_one' (Fin 2))).f_ne_zero

variable (K) in
/-- **The Bernstein–Gelfand–Gelfand resolution of `L(n)` for `sl₂`.** The image of the embedding
`M(-n - 2) ↪ M(n)`, which carries the canonical generator to `f^{n+1} · v_n` for `f = E₁₀`, is
the kernel of the projection `M(n) → L(n)`. With `TauCeti.injective_simpleRootVermaHom_slTwo` and
`TauCeti.irreducibleQuotientMk_surjective`, the sequence `0 → M(-n - 2) → M(n) → L(n) → 0` is
exact; for `n = 1` it is `0 → M(-3) → M(1) → V₁ → 0`. -/
theorem exact_simpleRootVermaHom_slTwo (n : ℕ) :
    Function.Exact (simpleRootVermaHom (lam := slTwoWeight (n : K)) (n := n)
        slTwoRootIndex_mem_support (by simp)
        (SpecialLinear.single (1 : Fin 2) 0 one_ne_zero (1 : K))
        (by simpa only [Weight.coe_neg, coe_slTwoRootIndex] using
          single_one_zero_mem_rootSpace_neg_slTwoRoot (1 : K)))
      (irreducibleQuotientMk (slTwoPositiveBase K) (slTwoWeight (n : K))) :=
  exact_simpleRootVermaHom_irreducibleQuotientMk _
    (fun _ hj ↦ Finset.mem_singleton.mp (slTwoPositiveBase_support (K := K) ▸ hj)) _ _
    (isSl2Triple_single (zero_ne_one' (Fin 2))).f_ne_zero

/-! ### The BGG complex of `L(1)` -/

variable (K) in
/-- **The BGG complex of `L(1)` for `sl₂`.** The Weyl group is `{1, s}`, and the dot action sends
`1` to `s·1 = s(1 + 1) - 1 = -3`. For any signs, the BGG differential sends the generator of
`M(s·1)` to a nonzero multiple of `f² · v₁` in `M(1·1)`, identified with `M(1)` by the chosen
embedding, for `f = E₁₀`. So the complex is `0 → M(-3) → M(1) → L(1) → 0`, which is exact by
`TauCeti.IsDominantIntegral.injective_bggDifferential_zero`,
`TauCeti.IsDominantIntegral.exact_bggDifferential_bggAugmentation` and
`TauCeti.surjective_bggAugmentation`. -/
theorem bggDifferential_slTwo_one
    [DecidableEq (IsKilling.rootSystem (slTwoDiagonalCartan K)).weylGroup]
    (ε : (IsKilling.rootSystem (slTwoDiagonalCartan K)).weylGroup →
      (IsKilling.rootSystem (slTwoDiagonalCartan K)).weylGroup → ℤˣ) :
    (∀ w, w = 1 ∨ w = RootPairing.weylGroup.ofIdx (IsKilling.rootSystem (slTwoDiagonalCartan K))
      (slTwoRootIndex K)) ∧
      dotAction _ (slTwoPositiveBase K) (RootPairing.weylGroup.ofIdx _ (slTwoRootIndex K))
        (slTwoWeight 1) = slTwoWeight (-3) ∧
      ∃ c : K, c ≠ 0 ∧ VermaModule.dotEmbedding (slTwoPositiveBase K) (slTwoWeight 1) 1
        (DirectSum.component (_root_.UniversalEnvelopingAlgebra K (SpecialLinear.sl (Fin 2) K)) _ _
          ⟨1, CoxeterSystem.length_one _⟩ (bggDifferential (slTwoPositiveBase K) (slTwoWeight 1) ε 0
            (DirectSum.lof (_root_.UniversalEnvelopingAlgebra K (SpecialLinear.sl (Fin 2) K)) _ _
              ⟨RootPairing.weylGroup.ofIdx _ (slTwoRootIndex K),
                length_weylCoxeterSystem_ofIdx _ _ slTwoRootIndex_mem_support⟩
              (vermaGenerator (slTwoPositiveBase K) _)))) =
        c • ((toEnd K (SpecialLinear.sl (Fin 2) K)
          (VermaModule (slTwoPositiveBase K) (slTwoWeight 1))
            (SpecialLinear.single (1 : Fin 2) 0 one_ne_zero (1 : K))) ^ 2)
          (vermaGenerator (slTwoPositiveBase K) (slTwoWeight 1)) := by
  have hsupp : ∀ j ∈ (slTwoPositiveBase K).support, j = slTwoRootIndex K := fun _ hj ↦
    Finset.mem_singleton.mp (slTwoPositiveBase_support (K := K) ▸ hj)
  refine ⟨fun w ↦ ?_, by rw [dotAction_ofIdx_slTwoWeight]; norm_num, ?_⟩
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (length_le_one_of_forall_eq hsupp w) with h | h
    · exact Or.inl ((CoxeterSystem.length_eq_zero_iff _).mp h)
    · exact Or.inr (eq_ofIdx_of_length_eq_one hsupp h)
  · obtain ⟨c, hc, h⟩ := exists_bggDifferential_zero_lof_eq_smul (lam := slTwoWeight (1 : K))
      slTwoRootIndex_mem_support (n := 1) (by simp)
      (by simpa only [Weight.coe_neg, coe_slTwoRootIndex] using
        single_one_zero_mem_rootSpace_neg_slTwoRoot (1 : K))
      (isSl2Triple_single (zero_ne_one' (Fin 2))).f_ne_zero ε
    exact ⟨c, hc, by rw [h, simpleRootVermaHom_apply_vermaGenerator]⟩

variable (K) in
/-- **No map `M(-1) → M(1)` for `sl₂`.** With the linear action `s(1) = -1` of the Weyl group in
place of the dot action `s·1 = -3`, the resolution of `L(1)` would need a nonzero map
`M(-1) → M(1)`. There is none: `M(-1)` and `M(1)` have different central characters. -/
theorem subsingleton_vermaModuleHom_slTwo :
    Subsingleton (VermaModule (slTwoPositiveBase K) (slTwoWeight (-1 : K)) →ₗ⁅K,
      SpecialLinear.sl (Fin 2) K⁆ VermaModule (slTwoPositiveBase K) (slTwoWeight 1)) := by
  refine subsingleton_of_forall_eq 0 fun φ ↦ by_contra fun hφ ↦ ?_
  have h := (vermaCentralCharacter_eq_iff_slTwoCartanGenerator _ _).mp
    (VermaModule.vermaCentralCharacter_eq_of_ne_zero hφ)
  simp only [slTwoWeight_slTwoCartanGenerator] at h
  norm_num at h

end TauCeti
