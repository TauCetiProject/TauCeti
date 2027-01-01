/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.RelativePosition.Locus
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

* `TauCeti.AffineGrassmannian.mem_wittBoundedChains_iff_hasRelativePositionLE`: over a perfect
  field, the bounds are bounds on the relative positions of lattices over a discrete valuation ring.
* `TauCeti.AffineGrassmannian.wittBoundedChains_mono`: larger bounds allow more chains.
* `TauCeti.AffineGrassmannian.exists_ideal_map_mem_wittBoundedChains_iff`: the bounded chains are
  closed in the product of affine Grassmannians.
* `TauCeti.AffineGrassmannian.isFieldwiseEmbedding_wittBoundedChains_ι`: whether a tuple of lattices
  over a perfect field is a bounded chain can be tested over an extension field.

## References

* X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*, Ann. of Math.
  185 (2017), §3.1.3.
-/

public section

open CategoryTheory TauCeti.FunctorOfPoints.Perfect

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
      perfectAlgebraWittLatticeFunctor.{u, w} p n k) :=
  wittRelativePositionLELocus μ (fun i ↦ FunctorToTypes.pi.π _ i.castSucc)
    fun i ↦ FunctorToTypes.pi.π _ i.succ

variable {μ μ' : Fin d → Fin n → ℤ}
  {Λ : (FunctorToTypes.pi fun _ : Fin (d + 1) ↦ perfectAlgebraWittLatticeFunctor p n k).obj S}

/-- Unfolds `TauCeti.AffineGrassmannian.wittBoundedChains`. -/
@[simp↓]
theorem mem_wittBoundedChains : Λ ∈ (wittBoundedChains k μ).obj S ↔
    ∀ i : Fin d, HasWittRelativePositionLE (μ i) (Λ i.castSucc) (Λ i.succ) :=
  mem_wittRelativePositionLELocus

/-- Over a perfect field `K`, the bounds on the steps of a chain are bounds on the relative
positions of lattices over the discrete valuation ring `W(K)`. -/
theorem mem_wittBoundedChains_iff_hasRelativePositionLE {K : Type w} [Field K] [Algebra k K]
    {hK : CommAlgCat.isPerfectFpAlgebra p (.of k K)}
    {Λ : Fin (d + 1) → ProjectiveLattice (WittVector p K) (Localization.Away (p : WittVector p K))
      (Fin n → Localization.Away (p : WittVector p K))} :
    Λ ∈ (wittBoundedChains k μ).obj ⟨.of k K, hK⟩ ↔ ∀ i : Fin d,
      HasRelativePositionLE (IsLocalization.Away.algebraMap_isUnit (p : WittVector p K)) (μ i)
        (Λ i.castSucc) (Λ i.succ) := by
  obtain ⟨_, hK₀⟩ := CommAlgCat.isPerfectFpAlgebra_iff.1 hK
  have : CharP K p := (CharP.charP_iff_prime_eq_zero Fact.out).2 hK₀
  exact mem_wittBoundedChains.trans <| forall_congr' fun _ ↦
    hasWittRelativePositionLE_iff_hasRelativePositionLE (K := K)

/-- Larger bounds on the steps allow more chains. -/
theorem wittBoundedChains_mono (h : ∀ i, Majorizes (μ i) (μ' i)) :
    wittBoundedChains.{w} (p := p) k μ ≤ wittBoundedChains k μ' :=
  wittRelativePositionLELocus_mono h

/-- The bounded chains are closed in the product of affine Grassmannians. -/
theorem exists_ideal_map_mem_wittBoundedChains_iff (μ : Fin d → Fin n → ℤ)
    (Λ : (FunctorToTypes.pi fun _ : Fin (d + 1) ↦ perfectAlgebraWittLatticeFunctor p n k).obj S) :
    ∃ I : Ideal S.obj, ∀ {T : (CommAlgCat.isPerfectFpAlgebra.{w} (R := k) p).FullSubcategory}
      (f : S ⟶ T), (FunctorToTypes.pi fun _ : Fin (d + 1) ↦
          perfectAlgebraWittLatticeFunctor p n k).map f Λ ∈ (wittBoundedChains k μ).obj T ↔
        I ≤ RingHom.ker (f.hom.hom : S.obj →+* T.obj) :=
  exists_ideal_map_mem_wittRelativePositionLELocus_iff μ _ _ Λ

/-- Whether a tuple of lattices over a perfect field is a bounded chain can be tested over a perfect
extension field. -/
theorem isFieldwiseEmbedding_wittBoundedChains_ι (μ : Fin d → Fin n → ℤ) :
    IsFieldwiseEmbedding (wittBoundedChains.{w} (p := p) k μ).ι :=
  isFieldwiseEmbedding_wittRelativePositionLELocus_ι μ _ _

end TauCeti.AffineGrassmannian
