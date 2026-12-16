/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.HighestWeight.Presentation
public import TauCeti.Algebra.Lie.Sl2.DiagonalCartan
-- Non-public: `TauCeti.dotAction_ofIdx_slTwoCartanGenerator`, used only in a proof.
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

## Main results

* `TauCeti.dotAction_ofIdx_slTwoWeight`: the dot action of `s` is `t ↦ -t - 2`.
* `TauCeti.injective_simpleRootVermaHom_slTwo`: the embedding `M(-n - 2) ↪ M(n)`.
* `TauCeti.exact_simpleRootVermaHom_slTwo`: **the exactness of `M(-n - 2) → M(n) → L(n)`**.

## References

* J. E. Humphreys, *Representations of Semisimple Lie Algebras in the BGG Category `O`*, GSM 94,
  §§6.1–6.3.
-/

public section

open LieAlgebra LieModule

namespace TauCeti

variable {K : Type*} [Field K] [CharZero K]

/-- **The dot action of the simple reflection of `sl₂`** is `t ↦ -t - 2`: it carries the weight
`t` to `s(t + 1) - 1 = -(t + 1) - 1`. -/
theorem dotAction_ofIdx_slTwoWeight (t : K) :
    dotAction (IsKilling.rootSystem (slTwoDiagonalCartan K)) (slTwoPositiveBase K)
        (RootPairing.weylGroup.ofIdx _ (slTwoRootIndex K)) (slTwoWeight t) =
      slTwoWeight (-t - 2) :=
  dual_ext_slTwoCartanGenerator <| by
    rw [dotAction_ofIdx_slTwoCartanGenerator, slTwoWeight_slTwoCartanGenerator,
      slTwoWeight_slTwoCartanGenerator]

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

end TauCeti
