/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.HighestWeight.Presentation
public import TauCeti.Algebra.Lie.HighestWeight.Verma.BGG
public import TauCeti.Algebra.Lie.Sl2.DiagonalCartan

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

The same sequence is the augmented Bernstein–Gelfand–Gelfand complex of `L(1)`, the complex
`TauCeti.IsDominantIntegral.bggComplex` followed by the augmentation
`TauCeti.IsDominantIntegral.bggAugmentation`: its terms are indexed by the Weyl group `{1, s}`, and
its differential carries the generator of `M(s·1) = M(-3)` to an element that the chosen embedding
of `M(1·1)` in `M(1)` carries to a nonzero multiple of `f² · v₁`. With the linear action
`s(1) = -1` in place of the dot action there is no such sequence: over a field of characteristic
zero every homomorphism `M(-1) → M(1)` is zero (`TauCeti.subsingleton_vermaModuleHom_slTwo_of_ne`,
since `-1` is neither `1` nor `-1 - 2 = -3`).

## Main results

* `TauCeti.injective_simpleRootVermaHom_slTwo`: the embedding `M(-n - 2) ↪ M(n)`.
* `TauCeti.exact_simpleRootVermaHom_slTwo`: **the exactness of `M(-n - 2) → M(n) → L(n)`**.
* `TauCeti.exists_dotHom_bggDifferential_slTwo_one_eq_smul`: the differential of the BGG complex of
  `L(1)` on the generator of `M(-3)`.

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
/-- **The BGG differential of `L(1)` for `sl₂`.** The Weyl group is `{1, s}`
(`CoxeterSystem.univ_eq_pair_of_unique_index`), and the dot action sends `1` to
`s·1 = s(1 + 1) - 1 = -3` (`TauCeti.dotAction_ofIdx_slTwoWeight`). For any signs, the BGG
differential sends the generator of `M(s·1)` to an element of `M(1·1)` that the chosen embedding in
`M(1)` carries to a nonzero multiple of `f² · v₁`, for `f = E₁₀`. So the augmented BGG complex is
`0 → M(-3) → M(1) → L(1) → 0`, which is exact by
`TauCeti.IsDominantIntegral.injective_bggDifferential_zero_of_subsingleton`,
`TauCeti.IsDominantIntegral.exact_bggComplex_d_bggAugmentation` and
`TauCeti.IsDominantIntegral.surjective_bggAugmentation`. -/
theorem exists_dotHom_bggDifferential_slTwo_one_eq_smul
    [DecidableEq (IsKilling.rootSystem (slTwoDiagonalCartan K)).weylGroup]
    (ε : (IsKilling.rootSystem (slTwoDiagonalCartan K)).weylGroup →
      (IsKilling.rootSystem (slTwoDiagonalCartan K)).weylGroup → ℤˣ) :
    ∃ c : K, c ≠ 0 ∧ VermaModule.dotHom (slTwoPositiveBase K) (slTwoWeight 1) 1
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
  obtain ⟨c, hc, h⟩ := exists_dotHom_component_bggDifferential_zero_lof_eq_smul
    (lam := slTwoWeight (1 : K)) slTwoRootIndex_mem_support (n := 1) (by simp)
    (by simpa only [Weight.coe_neg, coe_slTwoRootIndex] using
      single_one_zero_mem_rootSpace_neg_slTwoRoot (1 : K))
    (isSl2Triple_single (zero_ne_one' (Fin 2))).f_ne_zero ε
  exact ⟨c, hc, by rw [h, simpleRootVermaHom_apply_vermaGenerator]⟩

end TauCeti
