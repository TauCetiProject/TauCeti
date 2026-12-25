/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Basic
public import TauCeti.Geometry.Hodge.DolbeaultComplex.Deligne.Basic

/-!
# The Deligne cohomology of a real Dolbeault complex

The Deligne cohomology `Hⁿ(A, p)` of a real Dolbeault complex `A` in twist `p` is the cohomology of
its Deligne complex `D(A, p)` (`TauCeti.Hodge.DolbeaultComplex.deligneComplex`), a real vector
space. For the logarithmic Dolbeault algebra of a smooth complex variety it is real
Deligne–Beilinson cohomology.

Since the terms of the Deligne complex are real subspaces of the ambient space `A` and its
differentials are restrictions of endomorphisms of `A`, a cocycle is a vector `x ∈ Dⁿ(A, p)` with
`d_D x = 0`. This file describes the cohomology by such vectors: every class is the class of a
cocycle, and two cocycles have the same class exactly when their difference is `d_D y` for some
`y ∈ Dⁿ⁻¹(A, p)`. Products of vectors of `A` can then be passed to cohomology without choosing
representatives in the terms of the complex, as is done for Burgos's product in
`TauCeti.Geometry.Hodge.DolbeaultComplex.Deligne.Cohomology.Ring`.

## Main definitions

* `TauCeti.Hodge.DolbeaultComplex.deligneCohomology`: the Deligne cohomology `Hⁿ(A, p)`.
* `TauCeti.Hodge.DolbeaultComplex.deligneCocycles`: the real subspace of `A` of cocycles of degree
  `n` of `D(A, p)`.
* `TauCeti.Hodge.DolbeaultComplex.deligneCohomologyClass`: the class of a cocycle.

## Main results

* `TauCeti.Hodge.DolbeaultComplex.deligneCohomologyClass_eq_moduleCatHomologyClass`: the class of a
  cocycle is its class in the homology of the complex `D(A, p)`.
* `TauCeti.Hodge.DolbeaultComplex.deligneCohomologyClass_surjective`: every class is the class of a
  cocycle.
* `TauCeti.Hodge.DolbeaultComplex.deligneCohomologyClass_eq_iff`: two cocycles have the same class
  exactly when they differ by a coboundary.
* `TauCeti.Hodge.DolbeaultComplex.gradedMonoid_mk_deligneCohomologyClass_eq`: cocycles whose
  difference is a coboundary have the same class, as elements of the graded monoid, when their
  degrees and twists are equal only propositionally.
* `TauCeti.Hodge.DolbeaultComplex.homologyMap_deligneMap_deligneCohomologyClass`: a morphism of real
  Dolbeault complexes sends the class of `x` to the class of its image.

## References

* J. I. Burgos Gil, *Arithmetic Chow rings and Deligne–Beilinson cohomology*, J. Algebraic Geom.
  6 (1997), 335–377.
* J. I. Burgos Gil, J. Kramer, U. Kühn, *Cohomological arithmetic Chow rings*, J. Inst. Math.
  Jussieu 6 (2007), Definitions 5.7–5.10.
-/

public section

open CategoryTheory

namespace TauCeti.Hodge

universe u

namespace DolbeaultComplex

variable {A : Type u} [AddCommGroup A] [Module ℂ A] {𝒜 : ℤ × ℤ → Submodule ℂ A}
  [DirectSum.Decomposition 𝒜] (X : DolbeaultComplex 𝒜)

/-- The Deligne cohomology `Hⁿ(A, p)` of a real Dolbeault complex: the cohomology in degree `n` of
its Deligne complex `D(A, p)`. -/
noncomputable abbrev deligneCohomology (p n : ℤ) : ModuleCat.{u} ℝ :=
  (X.deligneComplex p).homology n

/-- The cocycles of degree `n` of the Deligne complex `D(A, p)`, as a real subspace of `A`. -/
noncomputable def deligneCocycles (p n : ℤ) : Submodule ℝ A :=
  X.delignePiece p n ⊓ LinearMap.ker ((X.deligneDiff p n).restrictScalars ℝ)

variable {X}

/-- A cocycle of the Deligne complex is a vector of `Dⁿ(A, p)` killed by the Deligne
differential. -/
@[simp]
theorem mem_deligneCocycles {p n : ℤ} {x : A} :
    x ∈ X.deligneCocycles p n ↔ x ∈ X.delignePiece p n ∧ X.deligneDiff p n x = 0 :=
  Iff.rfl

variable (X) in
/-- The cocycles of degree `n` of the Deligne complex `D(A, p)` lie in its term `Dⁿ(A, p)`. -/
theorem deligneCocycles_le_delignePiece (p n : ℤ) : X.deligneCocycles p n ≤ X.delignePiece p n :=
  inf_le_left

/-- A coboundary of the Deligne complex is a cocycle. -/
theorem deligneDiff_mem_deligneCocycles {p m n : ℤ} (h : m + 1 = n) {y : A}
    (hy : y ∈ X.delignePiece p m) : X.deligneDiff p m y ∈ X.deligneCocycles p n := by
  subst h
  exact mem_deligneCocycles.2 ⟨deligneDiff_mem hy, X.deligneDiff_deligneDiff p m y⟩

/-- The differential of the Deligne complex `D(A, p)` vanishes on cocycles. -/
theorem deligneComplex_d_inclusion_deligneCocycles (p n : ℤ) (x : X.deligneCocycles p n) :
    (X.deligneComplex p).d n (n + 1)
      (Submodule.inclusion (X.deligneCocycles_le_delignePiece p n) x) = 0 :=
  Subtype.ext ((deligneComplex_d_apply X p n _).trans (mem_deligneCocycles.1 x.property).2)

variable (X) in
/-- The class in the Deligne cohomology `Hⁿ(A, p)` of a cocycle of degree `n` of `D(A, p)`, as a
real-linear map on the cocycles. -/
noncomputable def deligneCohomologyClass (p n : ℤ) :
    X.deligneCocycles p n →ₗ[ℝ] X.deligneCohomology p n :=
  (X.deligneComplex p).moduleCatHomologyClass (CochainComplex.next ℤ n)
    (Submodule.inclusion (X.deligneCocycles_le_delignePiece p n))
    (deligneComplex_d_inclusion_deligneCocycles p n)

variable (X) in
/-- The class of a cocycle of the Deligne complex is its homology class: the map
`TauCeti.Hodge.DolbeaultComplex.deligneCohomologyClass` is the homology class map
`HomologicalComplex.moduleCatHomologyClass` of the inclusion of the cocycles in `Dⁿ(A, p)`. -/
theorem deligneCohomologyClass_eq_moduleCatHomologyClass (p n : ℤ) :
    X.deligneCohomologyClass p n =
      (X.deligneComplex p).moduleCatHomologyClass (CochainComplex.next ℤ n)
        (Submodule.inclusion (X.deligneCocycles_le_delignePiece p n))
        (deligneComplex_d_inclusion_deligneCocycles p n) :=
  (rfl)

/-- The class of a cocycle `x` of the Deligne complex is the homology class of `x`, as a cycle of
the complex `D(A, p)`. -/
theorem deligneCohomologyClass_apply (p n : ℤ) (x : X.deligneCocycles p n) :
    X.deligneCohomologyClass p n x =
      (X.deligneComplex p).homologyπ n ((X.deligneComplex p).moduleCatCyclesMk
        (Submodule.inclusion (X.deligneCocycles_le_delignePiece p n) x) (n + 1)
        (CochainComplex.next ℤ n) (deligneComplex_d_inclusion_deligneCocycles p n x)) :=
  HomologicalComplex.moduleCatHomologyClass_apply _ _ _ _ x

/-- Every class in the Deligne cohomology is the class of a cocycle. -/
theorem deligneCohomologyClass_surjective (p n : ℤ) :
    Function.Surjective (X.deligneCohomologyClass p n) :=
  HomologicalComplex.moduleCatHomologyClass_surjective _ _ _ _ fun x hx ↦
    ⟨⟨x.val, mem_deligneCocycles.2 ⟨x.property,
      (deligneComplex_d_apply X p n x).symm.trans (congrArg Subtype.val hx)⟩⟩, rfl⟩

/-- The class of a cocycle vanishes exactly when the cocycle is a coboundary. -/
theorem deligneCohomologyClass_eq_zero_iff {p m n : ℤ} (h : m + 1 = n)
    (x : X.deligneCocycles p n) :
    X.deligneCohomologyClass p n x = 0 ↔ ∃ y ∈ X.delignePiece p m, X.deligneDiff p m y = x := by
  subst h
  refine (HomologicalComplex.moduleCatHomologyClass_eq_zero_iff _ _ _ _
    (p := m) (by simp) x).trans ⟨?_, ?_⟩
  · rintro ⟨y, hy⟩
    exact ⟨y.val, y.property, (deligneComplex_d_apply X p m y).symm.trans (congrArg Subtype.val hy)⟩
  · rintro ⟨y, hy, hyx⟩
    exact ⟨⟨y, hy⟩, Subtype.ext ((deligneComplex_d_apply X p m ⟨y, hy⟩).trans hyx)⟩

/-- Two cocycles have the same class in the Deligne cohomology exactly when their difference is a
coboundary. -/
theorem deligneCohomologyClass_eq_iff {p m n : ℤ} (h : m + 1 = n) (x x' : X.deligneCocycles p n) :
    X.deligneCohomologyClass p n x = X.deligneCohomologyClass p n x' ↔
      ∃ y ∈ X.delignePiece p m, X.deligneDiff p m y = x - x' := by
  rw [← sub_eq_zero, ← map_sub, deligneCohomologyClass_eq_zero_iff h, Submodule.coe_sub]

/-- Two cocycles of Deligne complexes of `A`, in twists and degrees which are equal but need not be
so definitionally, have the same class, as elements of the graded monoid, if their difference is a
coboundary. -/
theorem gradedMonoid_mk_deligneCohomologyClass_eq {p q n m : ℤ} (hp : p = q) (hn : n = m)
    {x : X.deligneCocycles p n} {y : X.deligneCocycles q m} {w : A}
    (hw : w ∈ X.delignePiece p (n - 1)) (h : X.deligneDiff p (n - 1) w = x - y) :
    GradedMonoid.mk (A := fun i : ℤ × ℤ ↦ X.deligneCohomology i.1 i.2) (p, n)
        (X.deligneCohomologyClass p n x) =
      GradedMonoid.mk (q, m) (X.deligneCohomologyClass q m y) := by
  subst hp hn
  exact congrArg (GradedMonoid.mk _)
    ((deligneCohomologyClass_eq_iff (sub_add_cancel n 1) x y).2 ⟨w, hw, h⟩)

/-- A vector of `A` which is a cocycle of two Deligne complexes, in twists and degrees which are
equal but need not be so definitionally, has the same class in both, as elements of the graded
monoid. -/
theorem gradedMonoid_mk_deligneCohomologyClass_congr {p q n m : ℤ} (hp : p = q) (hn : n = m)
    {x : X.deligneCocycles p n} {y : X.deligneCocycles q m} (h : (x : A) = y) :
    GradedMonoid.mk (A := fun i : ℤ × ℤ ↦ X.deligneCohomology i.1 i.2) (p, n)
        (X.deligneCohomologyClass p n x) =
      GradedMonoid.mk (q, m) (X.deligneCohomologyClass q m y) :=
  gradedMonoid_mk_deligneCohomologyClass_eq hp hn (zero_mem _) (by simp [h])

section Hom

variable {B : Type u} [AddCommGroup B] [Module ℂ B] {ℬ : ℤ × ℤ → Submodule ℂ B}
  [DirectSum.Decomposition ℬ] {Y : DolbeaultComplex ℬ}

/-- A morphism of real Dolbeault complexes sends cocycles of the Deligne complex to cocycles. -/
theorem Hom.map_mem_deligneCocycles (f : Hom X Y) {p n : ℤ} {x : A}
    (hx : x ∈ X.deligneCocycles p n) : f x ∈ Y.deligneCocycles p n := by
  rw [mem_deligneCocycles] at hx ⊢
  exact ⟨f.map_mem_delignePiece hx.1, by rw [← f.map_deligneDiff, hx.2, map_zero]⟩

/-- The map on Deligne cohomology induced by a morphism `f` of real Dolbeault complexes sends the
class of a cocycle `x` to the class of `f x`. -/
@[simp]
theorem homologyMap_deligneMap_deligneCohomologyClass (f : Hom X Y) (p n : ℤ)
    (x : X.deligneCocycles p n) :
    HomologicalComplex.homologyMap (deligneMap f p) n (X.deligneCohomologyClass p n x) =
      Y.deligneCohomologyClass p n ⟨f x, f.map_mem_deligneCocycles x.property⟩ :=
  HomologicalComplex.homologyMap_moduleCatHomologyClass _ _ _ _ _ _
    ((f.toLinearMap.restrictScalars ℝ).restrict fun _ hx ↦ f.map_mem_deligneCocycles hx)
    (fun _ ↦ Subtype.ext (deligneMap_f_apply f p n _)) x

end Hom

end DolbeaultComplex

end TauCeti.Hodge
