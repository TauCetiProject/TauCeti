/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.WittVector
public import TauCeti.Algebra.Category.Ring.Perfect
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.FunctorOfLattices
import TauCeti.RingTheory.Perfect.Basic

/-!
# The Witt vector lattice functor on perfect rings

Let `p` be a prime. A perfect ring `A` in which `p = 0` is reduced, so the functor of finite
projective `W(A)`-lattices in `W(A)[1/p]ⁿ` on reduced rings restricts to perfect rings. The
restriction is the functor of points of the Witt vector affine Grassmannian of `GL_n` of Bhatt and
Scholze.

## Main declarations

* `TauCeti.AffineGrassmannian.isPerfectFpAlgebra_le_isReducedFpAlgebra`: perfect rings with `p = 0`
  are reduced.
* `TauCeti.AffineGrassmannian.perfectWittLatticeFunctor p n`: the functor of `W(A)`-lattices in
  `W(A)[1/p]ⁿ` on perfect rings with `p = 0`.
* `TauCeti.AffineGrassmannian.perfectWittLatticeFunctor_map_apply`: ring maps act by base change.
* `TauCeti.AffineGrassmannian.perfectAlgebraWittLatticeFunctor p n k`: the same functor on perfect
  `k`-algebras with `p = 0`, for a commutative ring `k`, identified with the restriction of
  `TauCeti.AffineGrassmannian.perfectWittLatticeFunctor p n` by
  `TauCeti.AffineGrassmannian.perfectAlgebraWittLatticeFunctorIso`.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), §8.
-/

public section

open CategoryTheory

namespace TauCeti.AffineGrassmannian

universe v u

variable {p : ℕ} [Fact p.Prime]

/-- A perfect ring in which `p = 0` is reduced. -/
theorem isPerfectFpAlgebra_le_isReducedFpAlgebra :
    isPerfectFpAlgebra.{u} p ≤ isReducedFpAlgebra p := fun A hA ↦
  have h := isPerfectFpAlgebra_iff.mp hA
  have := h.1
  isReducedFpAlgebra_iff.mpr ⟨isReduced_of_perfectRing A p, h.2⟩

/-- Perfect rings with `p = 0` are reduced. -/
instance (A : (isPerfectFpAlgebra.{u} p).FullSubcategory) : IsReduced A.obj :=
  (isReducedFpAlgebra_iff.mp (isPerfectFpAlgebra_le_isReducedFpAlgebra _ A.property)).1

variable (p) (n : ℕ) in
/-- The points of the Witt vector affine Grassmannian of `GL_n`: a perfect ring `A` with `p = 0`
goes to the type of finite projective `W(A)`-lattices in `W(A)[1/p]ⁿ`, and a ring map to base change
of lattices. This is the restriction of `TauCeti.AffineGrassmannian.wittLatticeFunctor` to perfect
rings. An abbreviation so that the lattice structure is available on its values. -/
noncomputable abbrev perfectWittLatticeFunctor :
    (isPerfectFpAlgebra.{u} p).FullSubcategory ⥤ Type u :=
  ObjectProperty.ιOfLE isPerfectFpAlgebra_le_isReducedFpAlgebra ⋙ wittLatticeFunctor p n

/-- A map of perfect rings acts on Witt vector lattices by base change along the induced map of
Witt vectors. -/
theorem perfectWittLatticeFunctor_map_apply {n : ℕ}
    {A B : (isPerfectFpAlgebra.{u} p).FullSubcategory} (f : A ⟶ B)
    (Λ : (perfectWittLatticeFunctor p n).obj A) :
    (perfectWittLatticeFunctor p n).map f Λ =
      Λ.awayNatCastBaseChange (WittVector.map f.hom.hom) :=
  (rfl)

/-- Perfect `k`-algebras in which `p = 0` are reduced. -/
instance {k : Type v} [CommRing k]
    (S : (CommAlgCat.isPerfectFpAlgebra.{u} (R := k) p).FullSubcategory) : IsReduced S.obj :=
  S.property.isReduced

variable (p) (n : ℕ) (k : Type v) [CommRing k]

/-- The Witt vector lattice functor of `GL_n` on perfect `k`-algebras: a perfect `k`-algebra `S` in
which `p = 0` goes to the type of finite projective `W(S)`-lattices in `W(S)[1/p]ⁿ`, and a map of
`k`-algebras to base change of lattices. This is
`TauCeti.AffineGrassmannian.perfectWittLatticeFunctor` with the `k`-algebra structure forgotten
(`TauCeti.AffineGrassmannian.perfectAlgebraWittLatticeFunctorIso`). An abbreviation so that the
lattice structure is available on its values. -/
noncomputable abbrev perfectAlgebraWittLatticeFunctor :
    (CommAlgCat.isPerfectFpAlgebra.{u} (R := k) p).FullSubcategory ⥤ Type u where
  obj S := ProjectiveLattice (WittVector p S.obj) (Localization.Away (p : WittVector p S.obj))
    (Fin n → Localization.Away (p : WittVector p S.obj))
  map {S T} f :=
    ↾(ProjectiveLattice.awayNatCastBaseChange (WittVector.map (f.hom.hom : S.obj →+* T.obj)))
  map_id S := by
    apply ConcreteCategory.hom_ext
    intro Λ
    simp [WittVector.map_id]
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro Λ
    simp [AlgHom.comp_toRingHom, WittVector.map_comp, ProjectiveLattice.awayNatCastBaseChange_comp]

/-- The Witt vector lattice functor on perfect `k`-algebras is the one on perfect rings after
forgetting the `k`-algebra structure. -/
noncomputable def perfectAlgebraWittLatticeFunctorIso :
    perfectAlgebraWittLatticeFunctor p n k ≅
      ObjectProperty.lift (isPerfectFpAlgebra.{u} p)
        (ObjectProperty.ι _ ⋙ forget₂ (CommAlgCat.{u} k) CommRingCat.{u})
        (fun S ↦ isPerfectFpAlgebra_iff.mpr (CommAlgCat.isPerfectFpAlgebra_iff.mp S.property)) ⋙
          perfectWittLatticeFunctor p n :=
  NatIso.ofComponents fun _ ↦ Iso.refl _

variable {p n k}

/-- A map of perfect `k`-algebras acts on Witt vector lattices by base change along the induced map
of Witt vectors. -/
theorem perfectAlgebraWittLatticeFunctor_map_apply
    {S T : (CommAlgCat.isPerfectFpAlgebra.{u} (R := k) p).FullSubcategory} (f : S ⟶ T)
    (Λ : (perfectAlgebraWittLatticeFunctor p n k).obj S) :
    (perfectAlgebraWittLatticeFunctor p n k).map f Λ =
      Λ.awayNatCastBaseChange (WittVector.map (f.hom.hom : S.obj →+* T.obj)) :=
  (rfl)

end TauCeti.AffineGrassmannian
