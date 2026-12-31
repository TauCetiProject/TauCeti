/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.FunctorOfLattices
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.OpenClosed.Subfunctor
public import TauCeti.RingTheory.AffineGrassmannian.Lattice.BigCell

/-!
# The big cell of the lattice functor

Over a commutative ring `R`, the lattices of the big cell
(`TauCeti.ProjectiveLattice.bigCell`), those complementary to `X⁻¹ A[X⁻¹]ⁿ`, form a subfunctor
`TauCeti.AffineGrassmannian.bigCellSubfunctor R n` of the lattice functor of `GL_n`: base change
along a coefficient map `A → B` sends the lattice `g A⟦X⟧ⁿ`, for `g` in the negative loop group of
`A`, to `g' B⟦X⟧ⁿ` for the image `g'` of `g`, which lies in the negative loop group of `B`.

This subfunctor is open
(`TauCeti.AffineGrassmannian.isOpenSubfunctor_whiskerLeft_bigCellSubfunctor`).

## References

* X. Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*, §1.1.
-/

public section

open CategoryTheory Opposite TauCeti.FunctorOfPoints
open scoped LaurentSeries PowerSeries

namespace TauCeti.AffineGrassmannian

universe u

variable {R : Type u} [CommRing R] (n : ℕ)

/-- Base change of lattices along a coefficient map preserves the big cell. -/
theorem latticeMap_mem_bigCell {A B : CommAlgCat.{u} R} (f : A ⟶ B)
    {Λ : ProjectiveLattice A⟦X⟧ A⸨X⸩ (Fin n → A⸨X⸩)}
    (hΛ : Λ ∈ ProjectiveLattice.bigCell A (Fin n)) :
    latticeMap n f Λ ∈ ProjectiveLattice.bigCell B (Fin n) := by
  let := f.hom.toRingHom.toAlgebra
  rw [latticeMap_eq_baseChange]
  exact ProjectiveLattice.baseChange_mem_bigCell (B := B) hΛ

/-- Every lattice `Λ` over `A` has an ideal `I` of `A` such that the image of `Λ` along `f : A → B`
lies in the big cell exactly when `I` extends to the unit ideal of `B`. -/
theorem exists_ideal_forall_latticeMap_mem_bigCell_iff {A : CommAlgCat.{u} R}
    (Λ : ProjectiveLattice A⟦X⟧ A⸨X⸩ (Fin n → A⸨X⸩)) :
    ∃ I : Ideal A, ∀ (B : CommAlgCat.{u} R) (f : A ⟶ B),
      latticeMap n f Λ ∈ ProjectiveLattice.bigCell B (Fin n) ↔ I.map (f.hom : A →+* B) = ⊤ := by
  obtain ⟨I, hI⟩ := ProjectiveLattice.exists_ideal_forall_baseChange_mem_bigCell_iff.{u} Λ
  refine ⟨I, fun B f ↦ ?_⟩
  let := f.hom.toRingHom.toAlgebra
  rw [latticeMap_eq_baseChange]
  exact hI B

variable (R) in
/-- The big cell of the lattice functor of `GL_n`: the lattices `Λ ⊆ A⸨X⸩ⁿ` complementary to
`X⁻¹ A[X⁻¹]ⁿ`, equivalently the lattices `g A⟦X⟧ⁿ` for `g` in the negative loop group. -/
noncomputable def bigCellSubfunctor : Subfunctor (latticeFunctor R n) where
  obj A := ProjectiveLattice.bigCell A (Fin n)
  map f _ hΛ := latticeMap_mem_bigCell n f hΛ

/-- Membership in the big-cell subfunctor is membership in the big cell. -/
@[simp] theorem mem_bigCellSubfunctor {A : CommAlgCat.{u} R} {Λ : (latticeFunctor R n).obj A} :
    Λ ∈ (bigCellSubfunctor R n).obj A ↔ Λ ∈ ProjectiveLattice.bigCell A (Fin n) :=
  Iff.rfl

variable (R) in
/-- **The big cell is open** in the lattice functor of `GL_n`, on all commutative `R`-algebras. -/
theorem isOpenSubfunctor_whiskerLeft_bigCellSubfunctor :
    IsOpenSubfunctor ((bigCellSubfunctor R n).whiskerLeft (unopUnop _)) := by
  refine (isOpenSubfunctor_iff _).2 fun A Λ ↦ ?_
  obtain ⟨I, hI⟩ := exists_ideal_forall_latticeMap_mem_bigCell_iff n Λ
  refine ⟨I, fun B f ↦ ?_⟩
  rw [Subfunctor.mem_whiskerLeft_obj_iff, mem_bigCellSubfunctor, ← hI]
  exact iff_of_eq (congrArg (· ∈ _) (latticeFunctor_map_apply n f Λ))

end TauCeti.AffineGrassmannian
