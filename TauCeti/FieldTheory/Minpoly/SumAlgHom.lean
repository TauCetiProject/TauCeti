/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.AlgebraTower

/-!
# Sums and products over the embeddings of a separable extension

Let `L / K` be a finite separable extension, `E` an algebraically closed field over `K`, and
`x ∈ L`. As `σ` runs over the `K`-embeddings `L →ₐ[K] E`, the value `σ x` runs over the roots of
the minimal polynomial of `x` in `E`, each root being hit by exactly `[L : K⟮x⟯]` embeddings.
Hence for every function `f : E → M` into an additive commutative monoid,
`∑ σ, f (σ x) = [L : K⟮x⟯] • ∑_{y root of minpoly K x} f y`.

This generalizes Mathlib's `sum_embeddings_eq_finrank_mul`, which is the case `f = id` (stated for
a power basis). With `f = (‖·‖ ^ 2)` and `E = ℂ` it computes the `T₂` norm of an algebraic number
from the roots of its minimal polynomial. For `L = K⟮x⟯` each root is hit once, so products over
the embeddings are products over the roots
(`TauCeti.prod_algHom_adjoin_apply_gen_eq_prod_map_aroots`).

The same splitting of an embedding into its restriction to an intermediate field and an extension
of that restriction gives a product formula for a tower `K ⊆ L ⊆ F`: for `y ∈ L` and every
function `g : E → M` into a commutative monoid, the product of `g (σ y)` over the `K`-embeddings
`σ` of `F` is the `[F : L]`-th power of the product of `g (τ y)` over the `K`-embeddings `τ` of
`L`.

## Main results

* `TauCeti.prod_algHom_adjoin_apply_gen_eq_prod_map_aroots`: the product of `f` over the images of
  the generator of `K⟮x⟯` is the product of `f` over the roots of the minimal polynomial of `x`.
* `TauCeti.sum_algHom_apply_eq_finrank_nsmul_sum_map_aroots`: the sum formula above.
* `IntermediateField.prod_apply_embeddings_eq_finrank_pow`: the product formula for a tower.
-/

public section

open Module IntermediateField Polynomial

namespace TauCeti

variable {K L E M : Type*} [Field K] [Field L] [Field E] [Algebra K L] [Algebra K E]

/-- For `x` separable over `K`, the product of `f` over the images of the generator of `K⟮x⟯` under
its `K`-embeddings into `E` is the product of `f` over the roots of `minpoly K x` in `E`. -/
@[to_additive (dont_translate := K L E) /-- For `x` separable over `K`, summing `f` over the
images of the generator of `K⟮x⟯` under its `K`-embeddings into `E` is summing `f` over the roots
of `minpoly K x` in `E`. -/]
theorem prod_algHom_adjoin_apply_gen_eq_prod_map_aroots [CommMonoid M] {x : L}
    (hsep : IsSeparable K x) [Fintype (K⟮x⟯ →ₐ[K] E)] (f : E → M) :
    ∏ σ : K⟮x⟯ →ₐ[K] E, f (σ (AdjoinSimple.gen K x)) = (((minpoly K x).aroots E).map f).prod := by
  classical
  have hx := hsep.isIntegral
  have hnodup : ((minpoly K x).aroots E).Nodup := nodup_roots ((separable_map _).mpr hsep)
  rw [Fintype.prod_equiv (algHomAdjoinIntegralEquiv K hx) _ (fun y => f y.val)
    (fun σ => by rw [← algHomAdjoinIntegralEquiv_symm_apply_gen K hx, Equiv.symm_apply_apply]),
    Finset.prod_mem_multiset, Finset.prod_eq_multiset_prod, Multiset.toFinset_val,
    Multiset.dedup_eq_self.mpr hnodup]
  exact fun _ => rfl

/-- **Sums over embeddings.** If `L / K` is finite separable and `E` is algebraically closed,
then for every `x : L` and every `f : E → M`, the sum of `f (σ x)` over the `K`-embeddings
`σ : L →ₐ[K] E` is `[L : K⟮x⟯]` times the sum of `f` over the roots of `minpoly K x` in `E`, with
multiplicity.

The proof adapts Mathlib's proof of `sum_embeddings_eq_finrank_mul`
(`Mathlib/RingTheory/Trace/Basic.lean`). -/
theorem sum_algHom_apply_eq_finrank_nsmul_sum_map_aroots [AddCommMonoid M] [IsAlgClosed E]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] (f : E → M) (x : L) :
    ∑ σ : L →ₐ[K] E, f (σ x) = finrank K⟮x⟯ L • (((minpoly K x).aroots E).map f).sum := by
  have : Algebra.IsSeparable K⟮x⟯ L := Algebra.isSeparable_tower_top_of_isSeparable K K⟮x⟯ L
  -- Split an embedding of `L` into its restriction `τ` to `K⟮x⟯` (which sends the generator to
  -- `σ x` by definition) and an extension of `τ` to `L`; there are `[L : K⟮x⟯]` extensions.
  rw [← sum_algHom_adjoin_apply_gen_eq_sum_map_aroots (Algebra.IsSeparable.isSeparable K x),
    Fintype.sum_equiv algHomEquivSigma (fun σ : L →ₐ[K] E => f (σ x))
      (fun σ => f (σ.fst (AdjoinSimple.gen K x))) (fun _ => rfl),
    ← Finset.univ_sigma_univ, Finset.sum_sigma, ← Finset.sum_nsmul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  let : Algebra K⟮x⟯ E := σ.toRingHom.toAlgebra
  simp_rw [Finset.sum_const, Finset.card_univ, ← AlgHom.card K⟮x⟯ L E]

end TauCeti

/-- For a tower `K ⊆ L ⊆ F` with `F / K` finite separable and `y ∈ L`, the product of `g (σ y)`
over the `K`-embeddings `σ` of `F` into an algebraically closed field is the `[F : L]`-th power of
the product of `g (τ y)` over the `K`-embeddings `τ` of `L`: every `τ` has `[F : L]` extensions to
`F`. Mathlib's `Algebra.prod_embeddings_eq_finrank_pow` is the case where `g` is the identity. -/
theorem IntermediateField.prod_apply_embeddings_eq_finrank_pow {K E : Type*} [Field K] [Field E]
    [Algebra K E] [IsAlgClosed E] {F M : Type*} [Field F] [CommMonoid M] [Algebra K F]
    [FiniteDimensional K F] [Algebra.IsSeparable K F] (L : IntermediateField K F) (g : E → M)
    (y : L) :
    ∏ σ : F →ₐ[K] E, g (σ y) = (∏ τ : L →ₐ[K] E, g (τ y)) ^ finrank L F := by
  have : Algebra.IsSeparable L F := Algebra.isSeparable_tower_top_of_isSeparable K L F
  rw [Fintype.prod_equiv algHomEquivSigma (fun σ : F →ₐ[K] E ↦ _) (fun σ ↦ g (σ.1 y)),
    ← Finset.univ_sigma_univ, Finset.prod_sigma, ← Finset.prod_pow]
  · refine Finset.prod_congr rfl fun τ _ ↦ ?_
    let : Algebra L E := τ.toRingHom.toAlgebra
    simp only [Finset.prod_const, Finset.card_univ, AlgHom.card L F E]
  · exact fun σ ↦ rfl
