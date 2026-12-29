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
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange
import TauCeti.LinearAlgebra.Matrix.Diagonal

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

* `TauCeti.HopfIdeal.isMaximalTorus_baseChangeHopfIdeal_of_maximal_points`: a split torus over a
  ring is maximal on a geometric fiber if its points there are a maximal commutative subgroup.
* `TauCeti.SplitMaximalTorus.ofCentralizer`: the split maximal torus of a closed immersion whose
  image on geometric points is its own centralizer.
* `TauCeti.SplitMaximalTorus.ofDiagonalPoints`: the split maximal torus of a closed immersion by
  diagonal matrices with pairwise distinct weights.

## References

* B. Conrad, *Reductive Group Schemes* (2014), Definition 3.2.1 and Example 3.2.3.
* The passage from points to closed subgroups is
  `TauCeti.HopfIdeal.isMaximalTorus_of_maximal_points`.
-/

public section

open CategoryTheory Matrix

namespace TauCeti

universe u v

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R} [Algebra.FiniteType R H]

/-- **Maximality of a split torus on a geometric fiber, from points.** Let `T` be a closed subgroup
of an affine group over a commutative ring `R` which is a split torus. If its points over an
algebraically closed `R`-algebra `k` are a maximal commutative subgroup of the `k`-points of the
group, then the base change of `T` to `k` is a maximal torus. -/
theorem HopfIdeal.isMaximalTorus_baseChangeHopfIdeal_of_maximal_points
    (k : Type u) [Field k] [Algebra R k] [IsAlgClosed k] (T : HopfIdeal R H)
    (hT : splitTorusCommHopfAlgProperty R
      (FiniteTypeCommHopfAlgCat.quotient (FiniteTypeCommHopfAlgCat.of R H) T))
    (hmax : ∀ (P : Subgroup (WithConv (H →ₐ[R] k))) [IsMulCommutative P],
      CommHopfAlgCat.quotientPointsSubgroup H T (CommAlgCat.of R k) ≤ P →
        P = CommHopfAlgCat.quotientPointsSubgroup H T (CommAlgCat.of R k)) :
    HopfIdeal.IsMaximalTorus k (CommHopfAlgCat.baseChange (K := k) H)
      (CommHopfAlgCat.baseChangeHopfIdeal (K := k) T) := by
  -- The `k`-points of the fiber are the `k`-points of the group.
  let e : WithConv (H →ₐ[R] k) ≃* WithConv (CommHopfAlgCat.baseChange (K := k) H →ₐ[k] k) :=
    AlgHom.baseChangePointsMulEquiv (k := R) (K := k) (A := H) (R := k)
  have htorus : torusCommHopfAlgProperty k
      (FiniteTypeCommHopfAlgCat.quotient
        (FiniteTypeCommHopfAlgCat.of k (CommHopfAlgCat.baseChange (K := k) H))
        (CommHopfAlgCat.baseChangeHopfIdeal (K := k) T)) :=
    (torusCommHopfAlgProperty k).prop_of_iso
      (ObjectProperty.isoMk _ (CommHopfAlgCat.quotientBaseChangeIso (K := k) T).symm)
      ((hT.baseChange k).torus k _)
  refine HopfIdeal.isMaximalTorus_of_maximal_points (K := k) _ htorus
    e.symm.toMonoidHom e.symm.injective ?_ hmax
  ext g
  exact (Subgroup.mem_map_equiv (f := e.symm)).trans
    (CommHopfAlgCat.mem_quotientPointsSubgroup_iff_baseChangePointsMulEquiv_mem
      (K := k) T g).symm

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
    refine HopfIdeal.isMaximalTorus_baseChangeHopfIdeal_of_maximal_points k _ ?_ ?_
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
  intro i j hij
  obtain ⟨s, hs⟩ := exists_torusCharacter_ne (K := k) (hwt.ne hij)
  obtain ⟨t, rfl⟩ := (SplitTorus.pointsMulEquiv (R := R) (A := k)).surjective s
  have hcomm := (hp t).map (φ k)
  rw [hφ] at hcomm
  have hmat := hcomm.units_val
  rw [GeneralLinearGroup.coe_diagonal_apply] at hmat
  exact apply_eq_zero_of_commute_diagonal hmat fun h ↦ hs (Units.ext h)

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
