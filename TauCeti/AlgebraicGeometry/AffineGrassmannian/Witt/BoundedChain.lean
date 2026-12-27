/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Perfect
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.RelativePosition
public import TauCeti.CategoryTheory.Limits.Shapes.FunctorToTypes

/-!
# Bounded chains of Witt vector lattices

Let `k` be a commutative ring, `p` a prime, and `μ₀, …, μ_{d-1} : Fin n → ℤ`. The *bounded chains*
over a perfect `k`-algebra `S` of characteristic `p` are the chains `Λ₀, Λ₁, …, Λ_d` of
`W(S)`-lattices in `W(S)[1/p]ⁿ` such that the relative position of `Λ_i` and `Λ_{i+1}` is at most
`μ_i` at every perfect field point of `S`. They form a closed subfunctor of the product of `d + 1`
copies of the Witt vector affine Grassmannian.

## Main definitions

* `TauCeti.AffineGrassmannian.wittBoundedChains`: the functor of bounded chains of lattices.

## Main results

* `TauCeti.AffineGrassmannian.wittBoundedChains_mono`: larger bounds allow more chains.
* `TauCeti.AffineGrassmannian.exists_ideal_map_mem_wittBoundedChains_iff`: the bounded chains are
  closed in the product of affine Grassmannians.

## References

* X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*, Ann. of Math.
  185 (2017), §3.1.3.
-/

public section

open CategoryTheory

namespace TauCeti.AffineGrassmannian

open ProjectiveLattice

universe w u

variable {p : ℕ} [Fact p.Prime] {k : Type u} [CommRing k] {n d : ℕ}
  {S : (CommAlgCat.isPerfectFpAlgebra.{w} (R := k) p).FullSubcategory}

variable (k) in
/-- The functor of *bounded chains* of lattices: chains `Λ₀, …, Λ_d` such that `Λ_i` and `Λ_{i+1}`
are in relative position at most `μ i` at every perfect field point. -/
noncomputable def wittBoundedChains (μ : Fin d → Fin n → ℤ) :
    Subfunctor (FunctorToTypes.pi fun _ : Fin (d + 1) ↦
      perfectAlgebraWittLatticeFunctor.{u, w} p n k) where
  obj S := {Λ | ∀ i : Fin d, HasWittRelativePositionLE (μ i) (Λ i.castSucc) (Λ i.succ)}
  map {S T} f Λ hΛ i := by
    rw [FunctorToTypes.pi_map_apply, FunctorToTypes.pi_map_apply,
      perfectAlgebraWittLatticeFunctor_map_apply, perfectAlgebraWittLatticeFunctor_map_apply]
    exact HasWittRelativePositionLE.awayNatCastBaseChange (hΛ i) _

variable {μ μ' : Fin d → Fin n → ℤ}
  {Λ : (FunctorToTypes.pi fun _ : Fin (d + 1) ↦ perfectAlgebraWittLatticeFunctor p n k).obj S}

/-- Unfolds `TauCeti.AffineGrassmannian.wittBoundedChains`. -/
@[simp↓]
theorem mem_wittBoundedChains : Λ ∈ (wittBoundedChains k μ).obj S ↔
    ∀ i : Fin d, HasWittRelativePositionLE (μ i) (Λ i.castSucc) (Λ i.succ) :=
  Iff.rfl

/-- Larger bounds on the steps allow more chains. -/
theorem wittBoundedChains_mono (h : ∀ i, Majorizes (μ i) (μ' i)) :
    wittBoundedChains.{w} (p := p) k μ ≤ wittBoundedChains k μ' :=
  fun _ _ hΛ i ↦ (hΛ i).mono (h i)

/-- The bounded chains are closed in the product of affine Grassmannians. -/
theorem exists_ideal_map_mem_wittBoundedChains_iff (μ : Fin d → Fin n → ℤ)
    (Λ : (FunctorToTypes.pi fun _ : Fin (d + 1) ↦ perfectAlgebraWittLatticeFunctor p n k).obj S) :
    ∃ I : Ideal S.obj, ∀ {T : (CommAlgCat.isPerfectFpAlgebra.{w} (R := k) p).FullSubcategory}
      (f : S ⟶ T), (FunctorToTypes.pi fun _ : Fin (d + 1) ↦
          perfectAlgebraWittLatticeFunctor p n k).map f Λ ∈ (wittBoundedChains k μ).obj T ↔
        I ≤ RingHom.ker (f.hom.hom : S.obj →+* T.obj) := by
  choose I hI using fun i ↦
    exists_ideal_hasWittRelativePositionLE_iff (μ i) (Λ i.castSucc) (Λ i.succ)
  refine ⟨⨆ i, I i, fun {T} f ↦ ?_⟩
  rw [iSup_le_iff, mem_wittBoundedChains]
  refine forall_congr' fun i ↦ ?_
  rw [FunctorToTypes.pi_map_apply, FunctorToTypes.pi_map_apply,
    perfectAlgebraWittLatticeFunctor_map_apply, perfectAlgebraWittLatticeFunctor_map_apply]
  exact hI i T.property.natCast_eq_zero (f.hom.hom : S.obj →+* T.obj)

end TauCeti.AffineGrassmannian
