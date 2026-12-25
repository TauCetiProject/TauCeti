/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Graded.LinearMap
public import TauCeti.LinearAlgebra.Pi.Blocks

/-!
# Weighted product gradings

Given gradings `G i : Γ → Submodule R (M i)` of a family of modules and weights `w : ι → Γ`, the
product `Π i, M i` is graded by `TauCeti.Graded.piShift G w`, whose degree-`k` piece consists of
the families `x` with `x i` of degree `k + w i` for every `i`. So an element of degree `p` in the
factor `M i` has degree `p - w i` in the product: the piece of `M i` in degree `k + w i` sits in
product degree `k`. Total complexes of hypercubes of chain complexes, where an element of degree
`p` at the vertex `S` has total degree `p - |S| • e` for a fixed step `e`, are graded this way.

A linear map between products assembled from blocks `f i j : M i → N j` has degree `q` for such
gradings exactly when every block `f i j` has degree `q + (w' j - w i)`
(`LinearMap.isHomogeneous_ofBlocks_piShift_iff`), and the same holds for any linear map between
finite products, read off its blocks (`LinearMap.isHomogeneous_piShift_iff`).

## Main definitions

* `TauCeti.Graded.piShift`: the grading of a product by shifted gradings of its factors.

## Main results

* `TauCeti.Graded.single_mem_piShift`: an element of degree `p` in the factor `M i` has degree
  `p - w i` in the product.
* `LinearMap.isHomogeneous_ofBlocks_piShift_iff`: the degree of a block map, read off its
  blocks.
* `LinearMap.isHomogeneous_piShift_iff`: the degree of a linear map between finite products, read
  off its blocks.
* `LinearMap.isHomogeneous_piMap_piShift`: a coordinatewise map of degree `q` has degree `q`.
-/

public section

namespace TauCeti.Graded

variable {R ι Γ : Type*} [Semiring R] [AddCommGroup Γ] {M : ι → Type*}
  [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]

/-- The grading of the product `Π i, M i` by the gradings `G i` of the factors weighted by
`w i`: its degree-`k` piece consists of the families `x` with `x i` of degree `k + w i` for every
`i`, so an element of degree `p` in `M i` has degree `p - w i` in the product. -/
def piShift (G : ∀ i, Γ → Submodule R (M i)) (w : ι → Γ) (k : Γ) : Submodule R ((i : ι) → M i) :=
  Submodule.pi Set.univ fun i ↦ G i (k + w i)

@[simp]
theorem mem_piShift {G : ∀ i, Γ → Submodule R (M i)} {w : ι → Γ} {k : Γ} {x : (i : ι) → M i} :
    x ∈ piShift G w k ↔ ∀ i, x i ∈ G i (k + w i) := by
  simp [piShift, Submodule.mem_pi]

/-- An element of degree `p` in the factor `M i` has degree `p - w i` in the product. -/
theorem single_mem_piShift [DecidableEq ι] {G : ∀ i, Γ → Submodule R (M i)} {w : ι → Γ} {i : ι}
    {p : Γ} {x : M i} (hx : x ∈ G i p) : Pi.single i x ∈ piShift G w (p - w i) := by
  refine mem_piShift.2 fun j ↦ ?_
  by_cases h : j = i
  · subst h
    simpa using hx
  · simp [Pi.single_eq_of_ne h]

end TauCeti.Graded

namespace LinearMap

open TauCeti.Graded

variable {R ι κ Γ : Type*} [Semiring R] [AddCommGroup Γ] {M : ι → Type*} {N : κ → Type*}
  [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] [∀ j, AddCommMonoid (N j)]
  [∀ j, Module R (N j)] {G : ∀ i, Γ → Submodule R (M i)} {G' : ∀ j, Γ → Submodule R (N j)}

/-- **The degree of a block map for weighted product gradings.** The map `Π i, M i → Π j, N j`
assembled from blocks `f i j : M i → N j` has degree `q` for the gradings shifted by `w` and `w'`
exactly when every block `f i j` has degree `q + (w' j - w i)`. -/
theorem isHomogeneous_ofBlocks_piShift_iff [Fintype ι] {w : ι → Γ} {w' : κ → Γ}
    {f : ∀ i j, M i →ₗ[R] N j} {q : Γ} :
    (ofBlocks f).IsHomogeneous (piShift G w) (piShift G' w') q ↔
      ∀ i j, (f i j).IsHomogeneous (G i) (G' j) (q + (w' j - w i)) := by
  classical
  constructor
  · intro hf i j
    rw [isHomogeneous_def]
    intro p x hx
    -- Read off the block from `i` to `j` on the element `x` placed in the factor `i`.
    have h := mem_piShift.1 (hf.map_mem (single_mem_piShift (w := w) hx)) j
    have hblock : ofBlocks f (Pi.single i x) j = f i j x :=
      LinearMap.congr_fun (proj_comp_ofBlocks_comp_single f i j) x
    rwa [hblock, show p - w i + q + w' j = p + (q + (w' j - w i)) by abel] at h
  · intro hf
    rw [isHomogeneous_def]
    intro k x hx
    refine mem_piShift.2 fun j ↦ ?_
    rw [ofBlocks_apply]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    have h := (hf i j).map_mem (mem_piShift.1 hx i)
    rwa [show k + w i + (q + (w' j - w i)) = k + q + w' j by abel] at h

/-- **The degree of a linear map between finite products** for weighted product gradings, read off
its blocks `proj j ∘ g ∘ single i`. -/
theorem isHomogeneous_piShift_iff [Finite ι] [DecidableEq ι] {w : ι → Γ} {w' : κ → Γ}
    {g : ((i : ι) → M i) →ₗ[R] ((j : κ) → N j)} {q : Γ} :
    g.IsHomogeneous (piShift G w) (piShift G' w') q ↔
      ∀ i j, (proj j ∘ₗ g ∘ₗ single R M i).IsHomogeneous (G i) (G' j) (q + (w' j - w i)) := by
  have := Fintype.ofFinite ι
  conv_lhs => rw [← ofBlocks_proj_comp_comp_single g]
  exact isHomogeneous_ofBlocks_piShift_iff

/-- A coordinatewise map of degree `q` in every factor has degree `q` for weighted product
gradings. -/
theorem isHomogeneous_piMap_piShift {P : ι → Type*} [∀ i, AddCommMonoid (P i)]
    [∀ i, Module R (P i)] {H : ∀ i, Γ → Submodule R (P i)} {w : ι → Γ} {f : ∀ i, M i →ₗ[R] P i}
    {q : Γ} (hf : ∀ i, (f i).IsHomogeneous (G i) (H i) q) :
    (piMap f).IsHomogeneous (piShift G w) (piShift H w) q := by
  rw [isHomogeneous_def]
  intro k x hx
  refine mem_piShift.2 fun i ↦ ?_
  have h := (hf i).map_mem (mem_piShift.1 hx i)
  rwa [coe_piMap, Pi.map_apply, show k + q + w i = k + w i + q by abel]

end LinearMap
