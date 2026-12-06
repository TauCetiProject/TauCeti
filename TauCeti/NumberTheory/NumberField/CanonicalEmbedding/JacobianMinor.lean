/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import TauCeti.RingTheory.MvPolynomial.Jacobian.Basic
import TauCeti.LinearAlgebra.Dimension.Submodule

/-!
# A Jacobian minor of polynomial relations that is nonzero at every conjugate

Let `K` be a number field of degree `n`, `x : σ → K` a tuple and `E : κ → MvPolynomial σ R` a
family of polynomials, for instance integer relations satisfied by `x`. For each complex
embedding `τ : K →+* ℂ`, the gradients of the `E a` at the conjugate point `τ ∘ x` are the vectors
`(τ (∂(E a)/∂X_j (x)))_j ∈ ℂ^σ`; taken together over the `n` embeddings they are vectors in
`Π_τ ℂ^σ`.

Suppose these joint gradient vectors span a subspace that contains the image of a subspace `W`
of codimension less than `n` under a surjective linear map onto `Π_τ ℂ^σ`. Then one embedding
block is entirely covered (`Submodule.exists_map_proj_comp_eq_top_of_rank_quotient_lt`): the
gradients at that conjugate span `ℂ^σ`. Selecting `|σ|` of the equations whose gradients there
are independent gives a square subsystem whose Jacobian determinant at `x` is a nonzero element of
`K` (`TauCeti.exists_map_aeval_jacobian_comp_ne_zero`). Since field embeddings are injective, the
same determinant is then nonzero at every conjugate of `x`; no normality of `K` is needed.

In Couveignes' construction of small models of number fields, `W` is the span of the shortest
integer relations of bounded degree satisfied by `x`, which has codimension `n - 1` in the space
of all complex polynomial relations, and the surjection is the map taking a relation to its
gradients at all conjugates of `x`. The selected subsystem has the same number of equations as
variables, vanishes at `x`, and has nonzero Jacobian there, as required to present `K` as a
factor of the Jacobian-open algebra of the subsystem.

## Main results

* `TauCeti.NumberField.exists_aeval_jacobian_comp_ne_zero_of_rank_quotient_lt`: some `|σ|` of
  the equations have Jacobian determinant at `x` nonzero in `K`.

## References

* J.-M. Couveignes, *Enumerating number fields*, Ann. of Math. 192 (2020), 487–497, §3,
  pp. 494–495.
-/

public section

open MvPolynomial

namespace TauCeti.NumberField

variable {K R σ κ : Type*} [Field K] [NumberField K] [CommRing R] [Algebra R K] [Fintype σ]
  [DecidableEq σ]

/-- **A common nonzero Jacobian minor.** Let `x : σ → K` be a tuple in a number field `K` of
degree `n`, and `E` a family of polynomials. Let `g` be a surjective linear map from a complex
vector space `V` onto `Π_τ ℂ^σ`, indexed by the complex embeddings `τ` of `K`, and `W` a subspace
of `V` of codimension less than `n` whose image under `g` lies in the span of the joint gradient
vectors `(τ (∂(E a)/∂X_j (x)))_{τ, j}` of the `E a`. Then some `|σ|` of the equations, selected by
`e : σ ↪ κ`, have Jacobian determinant at `x` nonzero in `K`, so its image under every embedding
`K →+* ℂ` is nonzero too. -/
theorem exists_aeval_jacobian_comp_ne_zero_of_rank_quotient_lt (x : σ → K)
    (E : κ → MvPolynomial σ R) {V : Type*} [AddCommGroup V] [Module ℂ V]
    {g : V →ₗ[ℂ] (K →+* ℂ) → σ → ℂ} (hg : Function.Surjective g) {W : Submodule ℂ V}
    (hW : Module.rank ℂ (V ⧸ W) < Module.finrank ℚ K)
    (hWE : W.map g ≤ Submodule.span ℂ (Set.range fun a τ j ↦ τ (aeval x (pderiv j (E a))))) :
    ∃ e : σ ↪ κ, aeval x (jacobian (E ∘ e)) ≠ 0 := by
  obtain ⟨τ, hτ⟩ := W.exists_map_proj_comp_eq_top_of_rank_quotient_lt hg
    (by rwa [_root_.NumberField.Embeddings.card K ℂ])
  -- The gradients at the conjugate point `τ ∘ x` span `ℂ^σ`.
  have hspan : Submodule.span ℂ (Set.range fun a j ↦ τ (aeval x (pderiv j (E a)))) = ⊤ := by
    rw [eq_top_iff, ← hτ, Submodule.map_comp]
    refine (Submodule.map_mono hWE).trans ?_
    simp [Submodule.map_span, ← Set.range_comp, Function.comp_def]
  obtain ⟨e, he⟩ := exists_map_aeval_jacobian_comp_ne_zero τ x E hspan
  exact ⟨e, fun h ↦ he (by rw [h, map_zero])⟩

end TauCeti.NumberField
