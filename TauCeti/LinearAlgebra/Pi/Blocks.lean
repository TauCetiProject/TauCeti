/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.LinearAlgebra.Pi

/-!
# Block decomposition of linear maps between finite products of modules

A linear map `g : Π i, φ i → Π j, ψ j` has a block `proj j ∘ g ∘ single i : φ i → ψ j` for every
pair of coordinates. The blocks of a composite are the sums over the intermediate coordinates of
the composites of blocks (`LinearMap.proj_comp_comp_comp_single_eq_sum`).

Conversely, `LinearMap.ofBlocks f` assembles a linear map `Π i, φ i → Π j, ψ j` from its blocks
`f i j : φ i → ψ j`; its coordinates are the maps that Mathlib's `LinearMap.lsum` assembles
from the blocks (`LinearMap.proj_comp_ofBlocks`), so its basic API is read off from that linear
equivalence. Its blocks are the `f i j` (`LinearMap.proj_comp_ofBlocks_comp_single`),
every linear map between finite products is assembled from its blocks
(`LinearMap.ofBlocks_proj_comp_comp_single`), and composites of assembled maps are computed by
block multiplication (`LinearMap.ofBlocks_comp_ofBlocks`), as are its composites with
coordinatewise maps (`LinearMap.piMap_comp_ofBlocks`, `LinearMap.ofBlocks_comp_piMap`).
-/

public section

namespace LinearMap

variable (R : Type*) {ι : Type*} (φ : ι → Type*) [Semiring R] [∀ i, AddCommMonoid (φ i)]
  [∀ i, Module R (φ i)]

section Composite

variable [DecidableEq ι]

/-- **Components of a composite**: the component from `i` to `k` of a composite of linear maps
between products of modules, the intermediate one finite, is the sum over the intermediate
coordinates `j` of the composites of the components. -/
theorem proj_comp_comp_comp_single_eq_sum {κ ν : Type*} [Fintype κ] [DecidableEq κ]
    {ψ : κ → Type*} {χ : ν → Type*} [∀ j, AddCommMonoid (ψ j)] [∀ j, Module R (ψ j)]
    [∀ k, AddCommMonoid (χ k)] [∀ k, Module R (χ k)]
    (g : ((j : κ) → ψ j) →ₗ[R] ((k : ν) → χ k)) (f : ((i : ι) → φ i) →ₗ[R] ((j : κ) → ψ j))
    (i : ι) (k : ν) :
    proj k ∘ₗ (g ∘ₗ f) ∘ₗ single R φ i =
      ∑ j, (proj k ∘ₗ g ∘ₗ single R ψ j) ∘ₗ (proj j ∘ₗ f ∘ₗ single R φ i) := by
  ext x
  simp only [LinearMap.sum_apply, coe_comp, Function.comp_apply, coe_proj, Function.eval,
    coe_single]
  rw [← Finset.sum_apply, ← map_sum, sum_single_apply]

end Composite

section OfBlocks

variable {R φ} {κ ν : Type*} {ψ : κ → Type*} {χ : ν → Type*} [∀ j, AddCommMonoid (ψ j)]
  [∀ j, Module R (ψ j)] [∀ k, AddCommMonoid (χ k)] [∀ k, Module R (χ k)] [Fintype ι]

/-- The linear map `Π i, φ i → Π j, ψ j` **assembled from its blocks** `f i j : φ i → ψ j`: its
`j`-th coordinate is `∑ i, f i j (x i)`. -/
def ofBlocks (f : ∀ i j, φ i →ₗ[R] ψ j) : ((i : ι) → φ i) →ₗ[R] ((j : κ) → ψ j) :=
  pi fun j ↦ ∑ i, f i j ∘ₗ proj i

@[simp]
theorem ofBlocks_apply (f : ∀ i j, φ i →ₗ[R] ψ j) (x : (i : ι) → φ i) (j : κ) :
    ofBlocks f x j = ∑ i, f i j (x i) := by
  simp [ofBlocks]

/-- The `j`-th coordinate of `ofBlocks f` is the map `Π i, φ i → ψ j` that `LinearMap.lsum`
assembles from the blocks `f i j`. -/
theorem proj_comp_ofBlocks [DecidableEq ι] (f : ∀ i j, φ i →ₗ[R] ψ j) (j : κ) :
    proj j ∘ₗ ofBlocks f = lsum R φ ℕ fun i ↦ f i j := by
  ext
  simp [lsum_apply]

/-- The block of `ofBlocks f` from `i` to `j` is `f i j`. -/
@[simp]
theorem proj_comp_ofBlocks_comp_single [DecidableEq ι] (f : ∀ i j, φ i →ₗ[R] ψ j) (i : ι) (j : κ) :
    proj j ∘ₗ ofBlocks f ∘ₗ single R φ i = f i j := by
  rw [← comp_assoc, proj_comp_ofBlocks, ← lsum_symm_apply R φ ℕ, LinearEquiv.symm_apply_apply]

/-- A linear map between products is assembled from its blocks `proj j ∘ g ∘ single i`. -/
@[simp]
theorem ofBlocks_proj_comp_comp_single [DecidableEq ι] (g : ((i : ι) → φ i) →ₗ[R] ((j : κ) → ψ j)) :
    ofBlocks (fun i j ↦ proj j ∘ₗ g ∘ₗ single R φ i) = g := by
  refine LinearMap.ext fun x ↦ funext fun j ↦ ?_
  have : proj j ∘ₗ ofBlocks (fun i j ↦ proj j ∘ₗ g ∘ₗ single R φ i) = proj j ∘ₗ g := by
    rw [proj_comp_ofBlocks]
    simp_rw [← comp_assoc, ← lsum_symm_apply R φ ℕ]
    exact LinearEquiv.apply_symm_apply _ _
  exact congr($this x)

@[simp]
theorem ofBlocks_zero : ofBlocks (0 : ∀ i j, φ i →ₗ[R] ψ j) = 0 := by
  ext
  simp

@[simp]
theorem ofBlocks_add (f g : ∀ i j, φ i →ₗ[R] ψ j) : ofBlocks (f + g) = ofBlocks f + ofBlocks g := by
  ext
  simp [Finset.sum_add_distrib]

@[simp]
theorem ofBlocks_neg {ψ : κ → Type*} [∀ j, AddCommGroup (ψ j)] [∀ j, Module R (ψ j)]
    (f : ∀ i j, φ i →ₗ[R] ψ j) : ofBlocks (-f) = -ofBlocks f := by
  ext
  simp

@[simp]
theorem ofBlocks_sub {ψ : κ → Type*} [∀ j, AddCommGroup (ψ j)] [∀ j, Module R (ψ j)]
    (f g : ∀ i j, φ i →ₗ[R] ψ j) : ofBlocks (f - g) = ofBlocks f - ofBlocks g := by
  ext
  simp [Finset.sum_sub_distrib]

/-- A linear map between products determines its blocks. -/
theorem ofBlocks_injective :
    Function.Injective (ofBlocks : (∀ i j, φ i →ₗ[R] ψ j) → ((i : ι) → φ i) →ₗ[R] _) := by
  classical
  intro f g h
  funext i j
  have : lsum R φ ℕ (fun i ↦ f i j) = lsum R φ ℕ (fun i ↦ g i j) := by
    rw [← proj_comp_ofBlocks, h, proj_comp_ofBlocks]
  exact congr_fun ((lsum R φ ℕ).injective this) i

/-- **Block multiplication**: the blocks of a composite of assembled maps are the sums over the
intermediate coordinates of the composites of the blocks. -/
theorem ofBlocks_comp_ofBlocks [Fintype κ] (g : ∀ j k, ψ j →ₗ[R] χ k)
    (f : ∀ i j, φ i →ₗ[R] ψ j) :
    ofBlocks g ∘ₗ ofBlocks f = ofBlocks fun i k ↦ ∑ j, g j k ∘ₗ f i j := by
  refine LinearMap.ext fun x ↦ funext fun k ↦ ?_
  simp only [coe_comp, Function.comp_apply, ofBlocks_apply, map_sum, LinearMap.sum_apply]
  exact Finset.sum_comm

/-- Following an assembled map by a coordinatewise map `g` composes every block `f i j` with
`g j`. -/
theorem piMap_comp_ofBlocks {ψ' : κ → Type*} [∀ j, AddCommMonoid (ψ' j)] [∀ j, Module R (ψ' j)]
    (g : ∀ j, ψ j →ₗ[R] ψ' j) (f : ∀ i j, φ i →ₗ[R] ψ j) :
    piMap g ∘ₗ ofBlocks f = ofBlocks fun i j ↦ g j ∘ₗ f i j := by
  ext
  simp

/-- Precomposing an assembled map with a coordinatewise map `g` precomposes every block `f i j`
with `g i`. -/
theorem ofBlocks_comp_piMap {φ' : ι → Type*} [∀ i, AddCommMonoid (φ' i)] [∀ i, Module R (φ' i)]
    (f : ∀ i j, φ i →ₗ[R] ψ j) (g : ∀ i, φ' i →ₗ[R] φ i) :
    ofBlocks f ∘ₗ piMap g = ofBlocks fun i j ↦ f i j ∘ₗ g i := by
  ext
  simp

end OfBlocks

end LinearMap
