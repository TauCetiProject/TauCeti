/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Subfunctor.Basic
public import TauCeti.Algebra.Category.CommAlgCat.Perfect.RestrictScalars
public import TauCeti.Algebra.Category.Ring.Perfect
public import TauCeti.Algebra.Module.ProjectiveLattice.Determinant
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.FunctorOfLattices
public import TauCeti.RingTheory.WittVector.Defs
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Incidence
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
* `TauCeti.AffineGrassmannian.reducedFpAlgebraOfPerfect S`: the ring underlying a perfect
  `k`-algebra `S`, as a reduced ring with `p = 0`.
* `TauCeti.AffineGrassmannian.perfectWittLatticeFunctor p n`: the functor of `W(A)`-lattices in
  `W(A)[1/p]ⁿ` on perfect rings with `p = 0`.
* `TauCeti.AffineGrassmannian.perfectWittLatticeFunctor_map_apply`: ring maps act by base change.
* `TauCeti.AffineGrassmannian.perfectAlgebraWittLatticeFunctor p n k`: the same functor on perfect
  `k`-algebras with `p = 0`, for a commutative ring `k`.
* `TauCeti.AffineGrassmannian.perfectAlgebraWittLatticeFunctor_map_apply`: maps of `k`-algebras act
  by base change, in particular structure maps
  (`TauCeti.AffineGrassmannian.perfectAlgebraWittLatticeFunctor_map_perfectStructureMap`).
* `TauCeti.AffineGrassmannian.exists_ideal_perfectAlgebraWittLatticeFunctor_map_eq_iff`: on perfect
  `k`-algebras, equality of two lattices is a closed condition. In particular
  (`TauCeti.AffineGrassmannian.exists_ideal_perfectAlgebraWittLatticeFunctor_map_eq_standard_iff`),
  being the standard lattice is a closed condition.
* `TauCeti.AffineGrassmannian.determinantWittLatticeSubfunctor p n N`: the lattices of determinant
  `p ^ N`.

Over the zero ring there is exactly one lattice, by an instance of `Unique`.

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

/-- The ring underlying a perfect `k`-algebra `S`, as a reduced ring with `p = 0`. -/
abbrev reducedFpAlgebraOfPerfect {k : Type v} [CommRing k]
    (S : (CommAlgCat.isPerfectFpAlgebra.{u} (R := k) p).FullSubcategory) :
    (isReducedFpAlgebra.{u} p).FullSubcategory :=
  ⟨CommRingCat.of S.obj, isReducedFpAlgebra_iff.mpr ⟨inferInstance, S.property.natCast_eq_zero⟩⟩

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

variable (p) (n N : ℕ) in
/-- The subfunctor of the Witt vector lattices of determinant `p ^ N`: the functor of points of the
bounded piece of type `(N, 0, …, 0)` of the Witt vector affine Grassmannian of `GL_n`. -/
noncomputable def determinantWittLatticeSubfunctor :
    Subfunctor (perfectWittLatticeFunctor.{u} p n) where
  obj A := {Λ : ProjectiveLattice (WittVector p A.obj)
      (Localization.Away (p : WittVector p A.obj))
      (Fin n → Localization.Away (p : WittVector p A.obj)) |
    Λ.HasDeterminant ((p : WittVector p A.obj) ^ N)}
  map f Λ hΛ := by
    simpa using ProjectiveLattice.HasDeterminant.awayNatCastBaseChange (WittVector.map f.hom.hom) hΛ

variable {n N : ℕ} in
/-- A lattice lies in the subfunctor of determinant `p ^ N` exactly when it has determinant
`p ^ N`. -/
@[simp]
theorem mem_determinantWittLatticeSubfunctor {A : (isPerfectFpAlgebra.{u} p).FullSubcategory}
    {Λ : ProjectiveLattice (WittVector p A.obj) (Localization.Away (p : WittVector p A.obj))
      (Fin n → Localization.Away (p : WittVector p A.obj))} :
    Λ ∈ (determinantWittLatticeSubfunctor p n N).obj A ↔
      Λ.HasDeterminant ((p : WittVector p A.obj) ^ N) :=
  Iff.rfl

/-- Over the zero ring there is exactly one lattice. -/
noncomputable instance (n : ℕ) (A : (isPerfectFpAlgebra.{u} p).FullSubcategory)
    [Subsingleton A.obj] : Unique ((perfectWittLatticeFunctor p n).obj A) :=
  have : Subsingleton (Localization.Away (p : WittVector p A.obj)) :=
    Module.subsingleton (WittVector p A.obj) _
  -- By definition, the functor sends `A` to the lattices in the zero module over `W(A)`.
  inferInstanceAs (Unique (ProjectiveLattice (WittVector p A.obj)
    (Localization.Away (p : WittVector p A.obj))
    (Fin n → Localization.Away (p : WittVector p A.obj))))

variable (p) (n : ℕ) (k : Type v) [CommRing k]

/-- The Witt vector lattice functor of `GL_n` on perfect `k`-algebras: a perfect `k`-algebra `S` in
which `p = 0` goes to the type of finite projective `W(S)`-lattices in `W(S)[1/p]ⁿ`, and a map of
`k`-algebras to base change of lattices. This is
`TauCeti.AffineGrassmannian.perfectWittLatticeFunctor` with the `k`-algebra structure forgotten.
The value at `S` unfolds to the type of `W(S)`-lattices in `W(S)[1/p]ⁿ`; give its elements this type
explicitly to use the lattice structure on them. -/
noncomputable abbrev perfectAlgebraWittLatticeFunctor :
    (CommAlgCat.isPerfectFpAlgebra.{u} (R := k) p).FullSubcategory ⥤ Type u :=
  CommAlgCat.perfectForgetToRing p k ⋙ perfectWittLatticeFunctor p n

variable {p n k}

/-- A map of perfect `k`-algebras acts on Witt vector lattices by base change along the induced map
of Witt vectors. -/
theorem perfectAlgebraWittLatticeFunctor_map_apply
    {S T : (CommAlgCat.isPerfectFpAlgebra.{u} (R := k) p).FullSubcategory} (f : S ⟶ T)
    (Λ : ProjectiveLattice (WittVector p S.obj) (Localization.Away (p : WittVector p S.obj))
      (Fin n → Localization.Away (p : WittVector p S.obj))) :
    (perfectAlgebraWittLatticeFunctor p n k).map f Λ =
      Λ.awayNatCastBaseChange (WittVector.map (f.hom.hom : S.obj →+* T.obj)) :=
  (rfl)

/-- The structure map `S → T` of a perfect algebra `T` over a perfect `k`-algebra `S` acts on Witt
vector lattices by base change along `W(S) → W(T)`. -/
theorem perfectAlgebraWittLatticeFunctor_map_perfectStructureMap
    {S : (CommAlgCat.isPerfectFpAlgebra.{u} (R := k) p).FullSubcategory}
    (T : (CommAlgCat.isPerfectFpAlgebra.{u} (R := S.obj) p).FullSubcategory)
    (Λ : ProjectiveLattice (WittVector p S.obj) (Localization.Away (p : WittVector p S.obj))
      (Fin n → Localization.Away (p : WittVector p S.obj))) :
    (perfectAlgebraWittLatticeFunctor p n k).map (CommAlgCat.perfectStructureMap T) Λ =
      Λ.awayNatCastBaseChange (WittVector.map (algebraMap S.obj T.obj)) :=
  -- By definition, the restriction of scalars of `T` to `k` has the same underlying ring as `T`.
  congrArg (fun f : S.obj →+* T.obj ↦ Λ.awayNatCastBaseChange (WittVector.map f))
    (RingHom.ext (CommAlgCat.perfectStructureMap_hom_hom_apply T))

/-- **The functor of Witt vector lattices has closed diagonal.** For two lattices over a perfect
`k`-algebra `S` there is an ideal of `S` which a map `S ⟶ T` of perfect `k`-algebras kills exactly
when the base changes of the two lattices to `T` agree. -/
theorem exists_ideal_perfectAlgebraWittLatticeFunctor_map_eq_iff {n : ℕ} {k : Type v} [CommRing k]
    {S : CommAlgCat.PerfectFpAlgCat.{u} p k}
    (Λ Λ' : (perfectAlgebraWittLatticeFunctor p n k).obj S) :
    ∃ I : Ideal S.obj, ∀ {T : CommAlgCat.PerfectFpAlgCat.{u} p k} (φ : S ⟶ T),
      (perfectAlgebraWittLatticeFunctor p n k).map φ Λ =
        (perfectAlgebraWittLatticeFunctor p n k).map φ Λ' ↔
          I ≤ RingHom.ker (φ.hom.hom : S.obj →+* T.obj) := by
  refine ⟨wittIncidenceIdeal Λ Λ' ⊔ wittIncidenceIdeal Λ' Λ, fun {T} φ ↦ ?_⟩
  rw [perfectAlgebraWittLatticeFunctor_map_apply, perfectAlgebraWittLatticeFunctor_map_apply,
    wittIncidenceIdeal_sup_le_ker_iff T.property.natCast_eq_zero]

/-- **Being the standard lattice is a closed condition.** For a lattice over a perfect `k`-algebra
`S` there is an ideal of `S` which a map `S ⟶ T` of perfect `k`-algebras kills exactly when the base
change of the lattice to `T` is the standard lattice. -/
theorem exists_ideal_perfectAlgebraWittLatticeFunctor_map_eq_standard_iff {n : ℕ} {k : Type v}
    [CommRing k] {S : CommAlgCat.PerfectFpAlgCat.{u} p k}
    (Λ : (perfectAlgebraWittLatticeFunctor p n k).obj S) :
    ∃ I : Ideal S.obj, ∀ {T : CommAlgCat.PerfectFpAlgCat.{u} p k} (φ : S ⟶ T),
      (perfectAlgebraWittLatticeFunctor p n k).map φ Λ =
        ProjectiveLattice.standard (WittVector p T.obj)
          (Localization.Away (p : WittVector p T.obj)) (Fin n) ↔
          I ≤ RingHom.ker (φ.hom.hom : S.obj →+* T.obj) := by
  obtain ⟨I, hI⟩ := exists_ideal_perfectAlgebraWittLatticeFunctor_map_eq_iff Λ
    (ProjectiveLattice.standard (WittVector p S.obj) (Localization.Away (p : WittVector p S.obj))
      (Fin n))
  refine ⟨I, fun {T} φ ↦ ?_⟩
  rw [← hI, perfectAlgebraWittLatticeFunctor_map_apply φ (ProjectiveLattice.standard _ _ _),
    ProjectiveLattice.awayNatCastBaseChange_standard]

end TauCeti.AffineGrassmannian
