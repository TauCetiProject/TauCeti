/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Pi

/-!
# Decompositions of a module into a finite product

Let `M` be a module and `A : ι → Type*` a finite family of modules. Linear maps `J k : A k → M`
and `p k : M → A k` with

`p k ∘ J k = id`, `p k ∘ J l = 0` for `k ≠ l`, and `∑ k, J k ∘ p k = id`

(`LinearMap.IsPiDecomposition J p`) exhibit `M` as the direct sum of the images of the `J k`, with
projections `p k`. The coordinate inclusions and projections of `Π k, A k` are the model
(`LinearMap.isPiDecomposition_single_proj`), and every such decomposition identifies `M` with
`Π k, A k`, by `u ↦ (p k u)ₖ` with inverse `x ↦ ∑ k, J k (x k)`
(`LinearEquiv.ofPiDecomposition`). Reindexing by a bijection gives a decomposition again
(`LinearMap.IsPiDecomposition.comp_equiv`). The even part `Ω^even = ⊕ₖ Ω^{2k}` of the
differential forms is the geometric example: it is how the bundle of all even-degree terms of a
complex is decomposed.

Relative to such decompositions of `M` and `M'`, a map assembled from blocks `f k : A k → B k`
as `∑ k, J' k ∘ f k ∘ p k` is the conjugate of the componentwise map `LinearMap.piMap f`
(`LinearEquiv.symm_comp_piMap_comp_ofPiDecomposition`), also through the decompositions
reindexed by a bijection (`LinearEquiv.symm_comp_piMap_comp_ofPiDecomposition_comp_equiv`). So
compositions, exactness and homology of block-diagonal maps reduce to those of their blocks:
composition by `LinearEquiv.symm_comp_piMap_comp_comp_symm_comp_piMap_comp` and homology by
`LinearEquiv.finrank_ker_symm_comp_piMap_comp_quotient_range`, both in
`TauCeti.LinearAlgebra.Pi.Map`, and exactness by `LinearEquiv.symm_comp_comp_exact_iff_exact`
followed by `LinearMap.exact_piMap_iff`.
These are the algebraic steps that identify the cohomology and the exactness of a complex folded
into a two-periodic one, `Ω^even → Ω^odd → Ω^even`, with those of the original complex.

The first two identities alone make `u ↦ (p k u)ₖ` surjective (`LinearMap.range_pi_eq_top`).
-/

public section

open Function LinearMap

/-- Linear maps `p k : M → A k` to finitely many modules are jointly surjective if there are linear
maps `J k : A k → M` such that `p k ∘ J k = id` and `p k ∘ J l = 0` for `k ≠ l`. -/
theorem LinearMap.range_pi_eq_top {R ι M : Type*} [Semiring R] [Finite ι] [AddCommMonoid M]
    [Module R M] {A : ι → Type*} [∀ k, AddCommMonoid (A k)] [∀ k, Module R (A k)]
    {J : ∀ k, A k →ₗ[R] M} {p : ∀ k, M →ₗ[R] A k} (hself : ∀ k, p k ∘ₗ J k = LinearMap.id)
    (hne : ∀ k l, k ≠ l → p k ∘ₗ J l = 0) : range (LinearMap.pi p) = ⊤ := by
  have := Fintype.ofFinite ι
  refine range_eq_top.mpr fun x ↦ ⟨∑ k, J k (x k), funext fun k ↦ ?_⟩
  simp_rw [LinearMap.pi_apply, map_sum, ← LinearMap.comp_apply]
  rw [Finset.sum_eq_single k (fun l _ hl ↦ by rw [hne k l hl.symm, LinearMap.zero_apply]) (by simp),
    hself, LinearMap.id_apply]

section Decomposition

variable {R : Type*} [Semiring R] {ι : Type*} [Fintype ι] {M : Type*} [AddCommMonoid M]
  [Module R M] {A : ι → Type*} [∀ k, AddCommMonoid (A k)] [∀ k, Module R (A k)]

namespace LinearMap

/-- **A decomposition of a module into a finite product.** The maps `J k : A k → M` and
`p k : M → A k` satisfy `p k ∘ J k = id`, `p k ∘ J l = 0` for `k ≠ l` and
`∑ k, J k ∘ p k = id`: `M` is the direct sum of the images of the `J k`, with projections
`p k`. -/
structure IsPiDecomposition (J : ∀ k, A k →ₗ[R] M) (p : ∀ k, M →ₗ[R] A k) : Prop where
  /-- Each `p k` is a left inverse of `J k`. -/
  comp_self : ∀ k, p k ∘ₗ J k = LinearMap.id
  /-- The projection `p k` kills the image of `J l` for `l ≠ k`. -/
  comp_of_ne : ∀ k l, k ≠ l → p k ∘ₗ J l = 0
  /-- The images of the `J k` span `M`. -/
  sum_comp : ∑ k, J k ∘ₗ p k = LinearMap.id

variable (R A) in
/-- The coordinate inclusions and projections decompose `Π k, A k`. -/
theorem isPiDecomposition_single_proj [DecidableEq ι] :
    IsPiDecomposition (single R A) (proj (R := R) (φ := A)) where
  comp_self := proj_comp_single_same R A
  comp_of_ne := proj_comp_single_ne R A
  sum_comp := LinearMap.ext fun x ↦ by simp [LinearMap.sum_apply, Finset.univ_sum_single]

/-- Reindexing a decomposition by a bijection `σ : ι' ≃ ι` gives a decomposition. -/
theorem IsPiDecomposition.comp_equiv {J : ∀ k, A k →ₗ[R] M} {p : ∀ k, M →ₗ[R] A k}
    (h : IsPiDecomposition J p) {ι' : Type*} [Fintype ι'] (σ : ι' ≃ ι) :
    IsPiDecomposition (fun k ↦ J (σ k)) (fun k ↦ p (σ k)) where
  comp_self k := h.comp_self (σ k)
  comp_of_ne _ _ hkl := h.comp_of_ne _ _ (σ.injective.ne hkl)
  sum_comp := (Equiv.sum_comp σ fun k ↦ J k ∘ₗ p k).trans h.sum_comp

end LinearMap

namespace LinearEquiv

variable {J : ∀ k, A k →ₗ[R] M} {p : ∀ k, M →ₗ[R] A k}

/-- **The identification of a decomposed module with a finite product.** A decomposition
`LinearMap.IsPiDecomposition J p` identifies `M` with `Π k, A k`, by `u ↦ (p k u)ₖ`, with inverse
`x ↦ ∑ k, J k (x k)`. -/
def ofPiDecomposition (h : IsPiDecomposition J p) : M ≃ₗ[R] ∀ k, A k :=
  LinearEquiv.ofLinearMap (LinearMap.pi p) (∑ k, J k ∘ₗ LinearMap.proj k)
    (by
      classical
      refine LinearMap.pi_ext fun l y ↦ funext fun k ↦ ?_
      -- Only the term of index `l` of `∑ j, J j (Pi.single l y j)` is nonzero.
      have hsum : ∑ j, J j (Pi.single l y j) = J l y :=
        (Finset.sum_eq_single l (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj]) (by simp)).trans
          (by simp)
      rcases eq_or_ne k l with rfl | hkl
      · simpa [LinearMap.sum_apply, hsum] using LinearMap.congr_fun (h.comp_self k) y
      · simpa [LinearMap.sum_apply, hsum, Pi.single_eq_of_ne hkl] using
          LinearMap.congr_fun (h.comp_of_ne k l hkl) y)
    (LinearMap.ext fun u ↦ by simpa [LinearMap.sum_apply] using LinearMap.congr_fun h.sum_comp u)

variable {h : IsPiDecomposition J p}

@[simp]
theorem ofPiDecomposition_apply (u : M) (k : ι) : ofPiDecomposition h u k = p k u :=
  (rfl)

@[simp]
theorem ofPiDecomposition_symm_apply (x : ∀ k, A k) :
    (ofPiDecomposition h).symm x = ∑ k, J k (x k) := by
  simp [ofPiDecomposition, LinearMap.sum_apply]

variable {M' : Type*} [AddCommMonoid M'] [Module R M'] {B : ι → Type*}
  [∀ k, AddCommMonoid (B k)] [∀ k, Module R (B k)] {J' : ∀ k, B k →ₗ[R] M'}
  {p' : ∀ k, M' →ₗ[R] B k} {h' : IsPiDecomposition J' p'}

/-- **Block-diagonal maps.** Relative to decompositions of `M` and `M'`, the conjugate of the
componentwise map `LinearMap.piMap f` is the map `∑ k, J' k ∘ f k ∘ p k` assembled from the
blocks `f k : A k → B k`. -/
theorem symm_comp_piMap_comp_ofPiDecomposition (f : ∀ k, A k →ₗ[R] B k) :
    (ofPiDecomposition h').symm.toLinearMap ∘ₗ LinearMap.piMap f ∘ₗ
        (ofPiDecomposition h).toLinearMap =
      ∑ k, J' k ∘ₗ f k ∘ₗ p k := by
  ext u
  simp [LinearMap.sum_apply]

/-- **Reindexed block-diagonal maps.** Relative to the decompositions of `M` and `M'` reindexed by
a bijection `σ : ι' ≃ ι`, the conjugate of the componentwise map of the reindexed blocks
`f (σ k)` is again the map `∑ k, J' k ∘ f k ∘ p k`. -/
theorem symm_comp_piMap_comp_ofPiDecomposition_comp_equiv {ι' : Type*} [Fintype ι']
    (σ : ι' ≃ ι) (f : ∀ k, A k →ₗ[R] B k) :
    (ofPiDecomposition (h'.comp_equiv σ)).symm.toLinearMap ∘ₗ
        (LinearMap.piMap fun k ↦ f (σ k)) ∘ₗ (ofPiDecomposition (h.comp_equiv σ)).toLinearMap =
      ∑ k, J' k ∘ₗ f k ∘ₗ p k := by
  rw [symm_comp_piMap_comp_ofPiDecomposition]
  exact Equiv.sum_comp σ fun k ↦ J' k ∘ₗ f k ∘ₗ p k

end LinearEquiv

end Decomposition
