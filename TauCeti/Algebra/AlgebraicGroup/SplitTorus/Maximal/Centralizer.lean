/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal
public import TauCeti.LinearAlgebra.Basis.DiagonalTorus.Basic
import TauCeti.Algebra.AlgebraicGroup.Hopf.KernelPoints
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Iso
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.BaseChange
import TauCeti.Algebra.Group.Subgroup.Ker
import TauCeti.GroupTheory.Subgroup.Centralizer
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic

/-!
# Split maximal tori that are their own centralizers

Let `G` be an affine group of finite type over a commutative ring `R`, and let `T → G` be a closed
immersion of a split torus. If on the points over every algebraically closed field over `R` the
torus is its own centralizer, then it is maximal on every geometric fiber, so it is a
`TauCeti.SplitMaximalTorus`. The points of `G` over an algebraically closed `R`-algebra `k` are the
`k`-points of the geometric fiber, so the condition is stated without mentioning the fiber.

The condition is easy to check for a group of matrices. Suppose that the points of `G` over `k` map
to `GL_ι(k)`, that the torus acts on the standard representation through pairwise distinct weights,
and that every point of `G` with a diagonal matrix lies in the torus. An element commuting with the
torus is diagonal, because distinct weights are separated by a point of the torus over an infinite
field, and so it lies in the torus. This is `TauCeti.SplitMaximalTorus.ofDiagonalPoints`. The map to
`GL_ι(k)` need not be injective.

## Main declarations

* `TauCeti.SplitMaximalTorus.ofCentralizer`: the split maximal torus of a closed immersion whose
  image on geometric points is its own centralizer.
* `TauCeti.SplitMaximalTorus.ofCentralizerLe`: the same for a torus with coordinates indexed by
  `Fin r`, which need not lie in the universe of the base ring.
* `TauCeti.SplitTorus.centralizer_range_mapDomain_le_range`: the condition of `ofCentralizerLe` for
  a group whose points are identified with another group, for instance a group of matrices.
* `TauCeti.SplitMaximalTorus.ofDiagonalPoints`: the split maximal torus of a closed immersion by
  diagonal matrices with pairwise distinct weights.

## References

* B. Conrad, *Reductive Group Schemes* (2014), Definition 3.2.1 and Example 3.2.3.
* The passage from points to closed subgroups is
  `TauCeti.HopfIdeal.isMaximalTorus_baseChangeHopfIdeal_of_maximal_points`.
-/

public section

open CategoryTheory Matrix

namespace TauCeti

universe u v

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R} [Algebra.FiniteType R H]

/-- Let `ρ` be a homomorphism from a split torus to an affine group, on coordinate rings, and let
`e` identify the points of this group over `A` with a group `G`, and the torus with the image of
`f : (κ → Aˣ) → G`. If the image of `f` is its own centralizer in `G`, then the torus is its own
centralizer on the points over `A`. -/
theorem SplitTorus.centralizer_range_mapDomain_le_range {R : Type u} [CommRing R]
    {K : CommHopfAlgCat.{u} R} {κ : Type} [Finite κ] {A G : Type*} [CommRing A] [Algebra R A]
    [Group G] (ρ : K ⟶ (DiagonalizableGroup.coordinateRing R (SplitTorus.characterGroup κ)).obj)
    (e : WithConv (K →ₐ[R] A) ≃* G) (f : (κ → Aˣ) →* G)
    (he : ∀ q, e (ρ.hom.mapDomain q) = f (SplitTorus.pointsMulEquiv q))
    (hf : Subgroup.centralizer (Set.range f) = f.range) :
    Subgroup.centralizer (Set.range (ρ.hom.mapDomain (A := A))) ≤
      (ρ.hom.mapDomain (A := A)).range := by
  have h := e.symm.centralizer_image_eq_map (SplitTorus.pointsMulEquiv (R := R)).symm.toMonoidHom
    (f := f) (f' := ρ.hom.mapDomain) (s := Set.univ)
    (fun s ↦ by
      rw [e.symm_apply_eq, he, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply])
    (by rwa [Set.image_univ, Subgroup.centralizer_univ, CommGroup.center_eq_top,
      ← MonoidHom.range_eq_map])
  rw [MulEquiv.coe_toMonoidHom, Set.image_univ_of_surjective (MulEquiv.surjective _),
    Set.image_univ] at h
  exact h.trans_le (Subgroup.map_le_range _ _)

namespace SplitMaximalTorus

variable {r : ℕ}
  (π : H ⟶ (DiagonalizableGroup.coordinateRing R
    (SplitTorus.characterGroup (ULift.{u} (Fin r)))).obj)
  (hπ : Function.Surjective π.hom)

section Centralizer

variable (hcent : ∀ (k : Type u) [Field k] [Algebra R k] [IsAlgClosed k] (p : WithConv (H →ₐ[R] k)),
  (∀ t : WithConv (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) →ₐ[R] k),
    Commute (BialgHom.mapDomain (A := k) π.hom t) p) →
  p ∈ (BialgHom.mapDomain (A := k) π.hom).range)

/-- **A split torus which is its own centralizer on geometric points is a split maximal torus.**
The torus is given by its surjective restriction of functions `π`; the hypothesis says that a point
of the group over an algebraically closed field which commutes with every point of the torus lies in
the torus. -/
noncomputable def ofCentralizer : SplitMaximalTorus R H r where
  coordinateMap := π
  surjective := hπ
  maximal := by
    intro k _ _ _
    have hrange : CommHopfAlgCat.quotientPointsSubgroup H (HopfIdeal.kerOfSurjective π.hom hπ)
        (CommAlgCat.of R k) = (BialgHom.mapDomain (A := k) π.hom).range :=
      HopfIdeal.quotientPointsSubgroup_kerOfSurjective_eq_range π.hom hπ (CommAlgCat.of R k)
    refine HopfIdeal.isMaximalTorus_baseChangeHopfIdeal_of_maximal_points k _ ?_
      (MonoidHom.id _) Function.injective_id (Subgroup.map_id _) ?_
    · rw [splitTorusCommHopfAlgProperty_iff]
      exact ⟨r, ⟨(ObjectProperty.isoMk _
        (CommHopfAlgCat.Hom.quotientKerOfSurjectiveIso π hπ)).symm⟩⟩
    · intro P _ hP
      refine le_antisymm (fun p hp ↦ ?_) hP
      rw [hrange] at hP ⊢
      refine hcent k p fun t ↦ ?_
      have h := (IsMulCommutative.is_comm (M := P)).comm
        ⟨BialgHom.mapDomain (A := k) π.hom t, hP ⟨t, rfl⟩⟩ ⟨p, hp⟩
      exact (commute_iff_eq _ _).mpr (congrArg Subtype.val h)

/-- The coordinate map of `ofCentralizer` is the given one. -/
@[simp]
theorem ofCentralizer_coordinateMap : (ofCentralizer π hπ hcent).coordinateMap = π :=
  (rfl)

end Centralizer

section FinCoordinates

variable (ρ : H ⟶ (DiagonalizableGroup.coordinateRing R (SplitTorus.characterGroup (Fin r))).obj)
  (hρ : Function.Surjective ρ.hom)
  (hcent : ∀ (k : Type u) [Field k] [Algebra R k] [IsAlgClosed k],
    Subgroup.centralizer (Set.range (ρ.hom.mapDomain (A := k))) ≤ (ρ.hom.mapDomain (A := k)).range)

/-- **A split torus with coordinates indexed by `Fin r` which is its own centralizer on geometric
points is a split maximal torus.** This is `SplitMaximalTorus.ofCentralizer` after lifting the
coordinate indices to the universe of the base ring. -/
noncomputable def ofCentralizerLe : SplitMaximalTorus R H r :=
  ofCentralizer (ρ ≫ (SplitTorus.uliftCoordinateRingIso R r).hom)
    (CommHopfAlgCat.comp_iso_hom_surjective hρ _) fun k _ _ _ p hp ↦ by
      have hs : Function.Surjective
          (BialgHom.mapDomain (A := k) (SplitTorus.uliftCoordinateRingIso R r).hom.hom) := by
        rw [← CommHopfAlgCat.coe_ofIso]
        exact fun q ↦ (BialgEquiv.mapDomainMulEquiv _).surjective q |>.imp fun _ h ↦
          (BialgEquiv.mapDomainMulEquiv_apply _ _).symm.trans h
      rw [CommHopfAlgCat.hom_comp, BialgHom.mapDomain_comp] at hp ⊢
      rw [MonoidHom.range_comp_of_surjective _ _ hs]
      refine hcent k (Subgroup.mem_centralizer_iff.mpr ?_)
      rintro _ ⟨q, rfl⟩
      obtain ⟨t, rfl⟩ := hs q
      exact (hp t).eq

/-- The coordinate map of `ofCentralizerLe` is the given one, with lifted coordinate indices. -/
@[simp]
theorem ofCentralizerLe_coordinateMap : (ofCentralizerLe ρ hρ hcent).coordinateMap =
    ρ ≫ (SplitTorus.uliftCoordinateRingIso R r).hom :=
  (rfl)

/-- On points, the torus of `ofCentralizerLe` is the given one, at the lifted coordinate indices. -/
-- Not `@[simp]`: `ofCentralizerLe_coordinateMap` already simplifies the left-hand side.
theorem mapDomain_ofCentralizerLe_coordinateMap {A : Type*} [CommRing A] [Algebra R A]
    (q : WithConv (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) →ₐ[R] A)) :
    (ofCentralizerLe ρ hρ hcent).coordinateMap.hom.mapDomain q =
      ρ.hom.mapDomain (SplitTorus.pointsMulEquiv.symm fun i ↦
        SplitTorus.pointsMulEquiv q (ULift.up i)) := by
  rw [ofCentralizerLe_coordinateMap, CommHopfAlgCat.hom_comp, BialgHom.mapDomain_comp,
    MonoidHom.comp_apply]
  refine congrArg _ ((SplitTorus.pointsMulEquiv (R := R) (A := A)).eq_symm_apply.mpr <|
    funext fun i ↦ ?_)
  exact SplitTorus.pointsMulEquiv_mapDomain_uliftCoordinateRingIso R _ q i

end FinCoordinates

section DiagonalPoints

variable {ι : Type v} [Fintype ι] [DecidableEq ι]
  (φ : ∀ (k : Type u) [Field k] [Algebra R k], WithConv (H →ₐ[R] k) →* GL ι k)
  (wt : ι → ULift.{u} (Fin r) → ℤ) (hwt : Function.Injective wt)
  (hφ : ∀ (k : Type u) [Field k] [Algebra R k]
    (t : WithConv (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) →ₐ[R] k)),
    φ k (BialgHom.mapDomain (A := k) π.hom t) =
      GeneralLinearGroup.diagonal fun i ↦ torusCharacter (SplitTorus.pointsMulEquiv t) (wt i))

omit [Algebra.FiniteType R H] in
include hwt hφ in
/-- Over an infinite field, a point commuting with a torus of diagonal matrices of pairwise distinct
weights has a diagonal matrix. -/
theorem isDiag_of_forall_commute_mapDomain {k : Type u} [Field k] [Infinite k] [Algebra R k]
    {p : WithConv (H →ₐ[R] k)}
    (hp : ∀ t : WithConv (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) →ₐ[R] k),
      Commute (BialgHom.mapDomain (A := k) π.hom t) p) :
    (φ k p : Matrix ι ι k).IsDiag := by
  have hsep : Pairwise fun i j ↦
      ∃ t : WithConv (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) →ₐ[R] k),
        torusCharacter (SplitTorus.pointsMulEquiv t) (wt i) ≠
          torusCharacter (SplitTorus.pointsMulEquiv t) (wt j) := fun i j hij ↦ by
    obtain ⟨s, hs⟩ := exists_torusCharacter_ne (K := k) (hwt.ne hij)
    obtain ⟨t, rfl⟩ := (SplitTorus.pointsMulEquiv (R := R) (A := k)).surjective s
    exact ⟨t, hs⟩
  refine (mem_centralizer_range_iff_isDiag_of_coe_eq_diagGL (P := ⊤)
    (T := fun t ↦ ⟨φ k (BialgHom.mapDomain (A := k) π.hom t), Subgroup.mem_top _⟩) (hφ k) hsep
    ⟨φ k p, Subgroup.mem_top _⟩).mp (Subgroup.mem_centralizer_iff.mpr ?_)
  rintro _ ⟨t, rfl⟩
  exact Subtype.ext ((hp t).map (φ k)).eq

variable (hdiag : ∀ (k : Type u) [Field k] [Algebra R k] [IsAlgClosed k]
  (p : WithConv (H →ₐ[R] k)), (φ k p : Matrix ι ι k).IsDiag →
    p ∈ (BialgHom.mapDomain (A := k) π.hom).range)

/-- **A split torus of diagonal matrices with pairwise distinct weights is a split maximal torus**
of a group of matrices, if it contains every point of the group, over every algebraically closed
field over `R`, whose matrix is diagonal. Here `φ k` is the matrix of a `k`-point; it need not be
injective. -/
noncomputable def ofDiagonalPoints : SplitMaximalTorus R H r :=
  ofCentralizer π hπ fun k _ _ _ p hp ↦
    hdiag k p (isDiag_of_forall_commute_mapDomain π φ wt hwt hφ hp)

/-- The coordinate map of `ofDiagonalPoints` is the given one. -/
@[simp]
theorem ofDiagonalPoints_coordinateMap :
    (ofDiagonalPoints π hπ φ wt hwt hφ hdiag).coordinateMap = π :=
  (rfl)

end DiagonalPoints

end SplitMaximalTorus

end TauCeti
