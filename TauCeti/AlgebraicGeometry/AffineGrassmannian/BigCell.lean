/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.FunctorOfLattices
public import TauCeti.RingTheory.AffineGrassmannian.Lattice.BigCell

/-!
# The big cell of the lattice functor

Over a commutative ring `R`, the lattices of the big cell
(`TauCeti.ProjectiveLattice.bigCell`), those complementary to `X⁻¹ A[X⁻¹]ⁿ`, form a subfunctor
`TauCeti.AffineGrassmannian.bigCellSubfunctor R n` of the lattice functor of `GL_n`: base change
along a coefficient map `A → B` sends the lattice `g A⟦X⟧ⁿ`, for `g` in the negative loop group of
`A`, to `g' B⟦X⟧ⁿ` for the image `g'` of `g`, which lies in the negative loop group of `B`.

## References

* X. Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*, §1.1.
-/

public section

open CategoryTheory
open scoped LaurentSeries PowerSeries

namespace TauCeti.AffineGrassmannian

universe u

variable {R : Type u} [CommRing R] (n : ℕ)

/-- Base change of lattices along a coefficient map preserves the big cell. -/
theorem latticeMap_mem_bigCell {A B : CommAlgCat.{u} R} (f : A ⟶ B)
    {Λ : ProjectiveLattice A⟦X⟧ A⸨X⸩ (Fin n → A⸨X⸩)}
    (hΛ : Λ ∈ ProjectiveLattice.bigCell A (Fin n)) :
    latticeMap n f Λ ∈ ProjectiveLattice.bigCell B (Fin n) := by
  obtain ⟨g, hg, rfl⟩ := ProjectiveLattice.mem_bigCell_iff_exists.mp hΛ
  rw [latticeMap_smul, latticeMap_standard]
  exact ProjectiveLattice.smul_standard_mem_bigCell
    (LaurentSeries.map_mem_negativeLoopSubgroup _ hg)

variable (R) in
/-- The big cell of the lattice functor of `GL_n`: the lattices `Λ ⊆ A⸨X⸩ⁿ` complementary to
`X⁻¹ A[X⁻¹]ⁿ`, equivalently the lattices `g A⟦X⟧ⁿ` for `g` in the negative loop group. -/
@[expose] noncomputable def bigCellSubfunctor : Subfunctor (latticeFunctor R n) where
  obj A := ProjectiveLattice.bigCell A (Fin n)
  map f _ hΛ := latticeMap_mem_bigCell n f hΛ

/-- Membership in the big-cell subfunctor is membership in the big cell. -/
@[simp] theorem mem_bigCellSubfunctor {A : CommAlgCat.{u} R} {Λ : (latticeFunctor R n).obj A} :
    Λ ∈ (bigCellSubfunctor R n).obj A ↔ Λ ∈ ProjectiveLattice.bigCell A (Fin n) :=
  Iff.rfl

end TauCeti.AffineGrassmannian
