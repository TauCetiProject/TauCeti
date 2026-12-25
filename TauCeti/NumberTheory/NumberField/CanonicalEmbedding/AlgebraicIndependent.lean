/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Algebraic independence of the complex embeddings of a number field

Let `E` be a number field, `d ∈ 𝓞_E` nonzero and `ι` a type. The functions `α ↦ σ (d α_i)` on
`(𝓞_E)^ι`, for `i ∈ ι` and `σ : E → ℂ`, are algebraically independent over `ℂ`: the conjugates of
the coordinates of a tuple of algebraic integers satisfy no polynomial relation that holds for all
tuples. Hence a polynomial identity in these conjugates, valid for all `α`, can be compared
coefficient by coefficient, as in `AlgebraicIndependent.map_prod_aeval_coeff_eq_zero`.

## Main results

* `TauCeti.algebraicIndependent_embedding_mul`: the functions `α ↦ σ (d α_i)` are algebraically
  independent over `ℂ`.

## Provenance

Adapted from `New.Variety.algebraicIndependent_embedding_two_mul`, the case `d = 2`, in
`src/Lib/General/Combinatorics.lean` of the community repository
`https://github.com/leanprover-community/riemann-hypothesis` at commit `bc0e48a9c6` (Apache 2.0),
which descends from `https://github.com/lsernau/grh-lean`, Copyright 2026 Anthropic, PBC.
-/

public section

open MvPolynomial NumberField RingOfIntegers Finsupp

namespace TauCeti

/-- For a number field `E`, a nonzero `d ∈ 𝓞 E` and a type `ι`, the functions `α ↦ σ (d α_i)` on
`(𝓞 E)^ι`, indexed by the pairs `(i, σ)` of an index and a complex embedding, are algebraically
independent over `ℂ`. -/
theorem algebraicIndependent_embedding_mul {ι E : Type*} [Field E] [NumberField E] {d : 𝓞 E}
    (hd : d ≠ 0) :
    AlgebraicIndependent ℂ fun (p : ι × (E →+* ℂ)) (α : ι → 𝓞 E) ↦ p.2 (d * α p.1 : 𝓞 E) := by
  -- Write `α_i` in an integral basis of `𝓞 E`. A relation `P` becomes a polynomial in the
  -- coordinates that vanishes at all natural numbers, hence is zero; the change of variables is
  -- invertible over `ℂ` because the embedded integral basis `b` is a basis of `(E →+* ℂ) → ℂ`.
  refine algebraicIndependent_iff.2 fun P hP ↦ ?_
  have hσd (σ : E →+* ℂ) : σ d ≠ 0 := by simpa using hd
  let I : Type _ := Module.Free.ChooseBasisIndex ℤ (𝓞 E)
  let b : Module.Basis I ℂ ((E →+* ℂ) → ℂ) := canonicalEmbedding.latticeBasis E
  -- `coord (i, σ)` is `σ (d α_i)` as a linear form in the coordinates of `α_i`.
  let coord : ι × (E →+* ℂ) → MvPolynomial (ι × I) ℂ :=
    fun (i, σ) ↦ .C (σ d) * ∑ k : I, .X (i, k) * .C (b k σ)
  have h_nat (z : ι × I → ℕ) :
      MvPolynomial.aeval (fun p ↦ (z p : ℂ)) (MvPolynomial.aeval coord P) = 0 := by
    let α (i : ι) : 𝓞 E := ∑ k : I, (z (i, k) : 𝓞 E) * basis E k
    have hPα : MvPolynomial.aeval (fun p : ι × (E →+* ℂ) ↦ p.2 (d * α p.1 : 𝓞 E)) P = 0 := by
      simpa [comp_aeval_apply] using congrArg (Pi.evalAlgHom ℂ _ α) hP
    have hb (k : I) (σ : E →+* ℂ) : b k σ = σ (basis E k) := by simp [b, I]
    -- At `z`, the linear form `coord p` takes the value `σ (d α_i)` for `p = (i, σ)`.
    have h_eval (p : ι × (E →+* ℂ)) :
        MvPolynomial.aeval (fun q ↦ (z q : ℂ)) (coord p) = p.2 (d * α p.1 : 𝓞 E) := by
      simp [coord, α, hb]
    simpa [comp_aeval_apply, h_eval] using hPα
  have h_zero : MvPolynomial.aeval coord P = 0 := by
    refine funext_set (fun _ ↦ Set.range (Nat.cast : ℕ → ℂ))
      (fun _ ↦ Set.infinite_range_of_injective Nat.cast_injective) fun x hx ↦ ?_
    choose z hz using fun p : ι × I ↦ hx p (Set.mem_univ p)
    rw [← _root_.funext hz, ← aeval_eq_eval, _root_.map_zero]
    exact h_nat z
  -- To evaluate `P` at `v`, take as coordinates those of `v (i, σ) / σ d` in the basis `b`.
  refine MvPolynomial.funext fun v ↦ ?_
  let y (p : ι × I) : ℂ := b.repr (fun σ ↦ v (p.1, σ) / σ d) p.2
  have h_coord (p : ι × (E →+* ℂ)) : MvPolynomial.aeval y (coord p) = v p := by
    have h_repr : ∑ k : I, y (p.1, k) * b k p.2 = v p / p.2 d := by
      simpa [y] using congrFun (b.sum_repr fun σ ↦ v (p.1, σ) / σ d) p.2
    simp [coord, h_repr, mul_div_cancel₀ _ (hσd p.2)]
  simpa [comp_aeval_apply, h_coord] using congrArg (MvPolynomial.aeval y) h_zero

end TauCeti
