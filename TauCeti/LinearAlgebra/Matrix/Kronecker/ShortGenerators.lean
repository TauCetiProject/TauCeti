/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Ring.Basic
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Pi
import TauCeti.LinearAlgebra.Matrix.Kronecker.TensorCoordinates

/-!
# Short integral generators in Kronecker coordinates

In tensor coordinates, pure tensors of spanning families span. Their Gram values multiply,
and a tensor product of local coordinate changes acts one factor at a time. Thus the product
of the squared-size bounds suffices for a spanning family that passes all the local tests
simultaneously. This assembles short coefficient vectors for tensor products of Weyl modules,
as in `New.span_isShort_eq_top` in [grh-lean, `ShortColumns.lean`][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Size/ShortColumns.lean
-/

public section

open scoped Matrix

namespace TauCeti

open Matrix

variable {ι : Type*} [Fintype ι] {a : ι → Type*}

/-- A tensor coordinate space is spanned by vectors passing every local integrality test and
    every conjugated size test, if each factor has a spanning family passing the corresponding
    tests in that factor. Locally, `A l i` changes coordinates before testing membership in
    `O l` in the coefficient ring `R`. For each `σ s : R →+* S`, the size test bounds the
    absolute Gram value in `S` after applying `σ s` to the coefficients. The bound for the
    product is the product of the bounds for the factors, with no loss from their dimensions. -/
theorem span_integral_short_kroneckerPi_eq_top {R S : Type*} [CommRing R] [NormedCommRing S]
    [NormOneClass S] [StarMul S] [DecidableEq ι] [∀ i, Fintype (a i)] {Λ Ξ : Type*}
    (O : Λ → Subring R) (A : Λ → ∀ i, Matrix (a i) (a i) R)
    (G : ∀ i, Matrix (a i) (a i) S) (σ : Ξ → R →+* S) (B : ι → ℝ)
    {γ : ι → Type*} (v : ∀ i, γ i → (a i → R))
    (hv : ∀ i, Submodule.span R (Set.range (v i)) = ⊤)
    (hint : ∀ i t l j, (A l i *ᵥ v i t) j ∈ O l)
    (hsize : ∀ i t s, ‖star (σ s ∘ v i t) ⬝ᵥ (G i *ᵥ (σ s ∘ v i t))‖ ≤ B i) :
    Submodule.span R {w : (∀ i, a i) → R |
      (∀ l j, (kroneckerPi (A l) *ᵥ w) j ∈ O l) ∧
      ∀ s, ‖star (σ s ∘ w) ⬝ᵥ (kroneckerPi G *ᵥ (σ s ∘ w))‖ ≤ ∏ i, B i} = ⊤ := by
  apply top_unique
  rw [← span_range_prod_coordinates_eq_top v hv]
  apply Submodule.span_mono
  rintro _ ⟨t, rfl⟩
  constructor
  · intro l j
    rw [kroneckerPi_mulVec_prod]
    exact (O l).prod_mem fun i _ ↦ hint i (t i) l (j i)
  · intro s
    let z (i : ι) := σ s ∘ v i (t i)
    have hz : (σ s ∘ fun j : ∀ i, a i ↦ ∏ i, v i (t i) (j i)) =
        fun j ↦ ∏ i, z i (j i) := by
      funext j
      exact map_prod (σ s) _ _
    have hstar : (star (fun j : ∀ i, a i ↦ ∏ i, z i (j i))) =
        fun j ↦ ∏ i, star (z i) (j i) := by
      funext j
      simp only [Pi.star_apply, star_prod]
    rw [hz, hstar, prod_dotProduct_kroneckerPi_mulVec_prod]
    exact (Finset.norm_prod_le _ _).trans
      (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ hsize i (t i) s))

end TauCeti
