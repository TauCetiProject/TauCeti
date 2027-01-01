/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.DiagonalTorus.Basic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal.Centralizer
public import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Basic
import TauCeti.Algebra.AlgebraicGroup.Torus.SmoothConnected
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Separation
import TauCeti.Algebra.AlgebraicGroup.Hopf.KernelPoints
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.InnerAut

/-!
# Maximality of the projective diagonal torus

The rank-`r` diagonal torus in `PGL_{r+1}` is a split maximal torus over every field.
In fact, no reduced commutative closed subgroup properly contains it. This gives the
maximality needed to use the normalized diagonal torus in the root datum of `PGL`. Over an
arbitrary commutative ring the diagonal torus is a split maximal torus in the sense of
`TauCeti.SplitMaximalTorus`, because on every geometric fiber it is its own centralizer.

Over an algebraically closed extension, every matrix-algebra automorphism is inner.
Commuting with the projective diagonal torus forces its conjugating matrix to be diagonal.
Dividing its entries by its last entry puts it in the normalized projective torus.
Reduced finite-type point separation then recovers the defining ideal. No restriction on
the characteristic, including characteristics dividing `r + 1`, is necessary.

The kernel-quotient presentation follows the general-linear diagonal torus in
`GeneralLinear.DiagonalTorus.Maximal`. The point calculation uses
`Matrix.GeneralLinearGroup.isDiag_of_commute_innerAut_diagGL` and Skolem–Noether
(`Matrix.GeneralLinearGroup.innerAut_surjective`).

## Main declarations

* `TauCeti.ProjectiveGeneralLinear.splitMaximalTorus`: the split maximal torus of `PGL_{r+1}` over
  every commutative ring.

## Main results

* `mem_range_mapDomain_diagonalTorusCoordinateMap_of_forall_commute`: the diagonal torus is its own
  centralizer on geometric points.
* `TauCeti.ProjectiveGeneralLinear.eq_diagonalTorusDefiningIdeal_of_le_of_isCocomm`: over a field,
  no reduced commutative closed subgroup properly contains it.

## References

* J. S. Milne, *Algebraic Groups* (2017), §§12 and 21.1.
* J. E. Humphreys, *Linear Algebraic Groups* (1975), §16.1.
-/

public section

open CategoryTheory Matrix WithConv

namespace TauCeti.ProjectiveGeneralLinear

universe u w

noncomputable section

variable (r : ℕ) (R : Type u) [CommRing R]

/-- The Hopf ideal cutting out the normalized diagonal torus in `PGL_{r+1}`. -/
def diagonalTorusDefiningIdeal : HopfIdeal R (coordinateHopfAlgebra (r + 1) R) :=
  HopfIdeal.kerOfSurjective (diagonalTorusCoordinateMap r R).hom
    (diagonalTorusCoordinateMap_surjective r R)

/-- A coordinate function vanishes on the projective diagonal torus exactly when
restriction to the split-torus coordinates kills it. -/
@[simp]
theorem mem_diagonalTorusDefiningIdeal (x : coordinateHopfAlgebra (r + 1) R) :
    x ∈ diagonalTorusDefiningIdeal r R ↔ (diagonalTorusCoordinateMap r R).hom x = 0 := by
  rw [diagonalTorusDefiningIdeal, HopfIdeal.mem_kerOfSurjective]

/-- The quotient by the diagonal-torus ideal is the standard rank-`r` Laurent Hopf algebra. -/
def diagonalTorusCoordinateIso :
    FiniteTypeCommHopfAlgCat.quotient
        (FiniteTypeCommHopfAlgCat.of R (coordinateHopfAlgebra (r + 1) R))
        (diagonalTorusDefiningIdeal r R) ≅
      DiagonalizableGroup.coordinateRing R
        (SplitTorus.characterGroup (ULift.{u} (Fin r))) :=
  ObjectProperty.isoMk _ <|
    CommHopfAlgCat.Hom.quotientKerOfSurjectiveIso (diagonalTorusCoordinateMap r R)
      (diagonalTorusCoordinateMap_surjective r R)

/-- The quotient presentation agrees with the original diagonal-torus restriction map. -/
@[simp]
theorem mkQuotient_comp_diagonalTorusCoordinateIso_hom :
    FiniteTypeCommHopfAlgCat.mkQuotient
        (FiniteTypeCommHopfAlgCat.of R (coordinateHopfAlgebra (r + 1) R))
        (diagonalTorusDefiningIdeal r R) ≫ (diagonalTorusCoordinateIso r R).hom =
      ObjectProperty.homMk (diagonalTorusCoordinateMap r R) :=
  ObjectProperty.hom_ext _ (CommHopfAlgCat.Hom.mkQuotient_comp_quotientKerOfSurjectiveIso_hom _ _)

/-- The projective diagonal-torus quotient is a split torus of rank `r`. -/
theorem splitTorusCommHopfAlgProperty_quotient_diagonalTorusDefiningIdeal :
    splitTorusCommHopfAlgProperty R
      (FiniteTypeCommHopfAlgCat.quotient
        (FiniteTypeCommHopfAlgCat.of R (coordinateHopfAlgebra (r + 1) R))
        (diagonalTorusDefiningIdeal r R)) := by
  rw [splitTorusCommHopfAlgProperty_iff]
  exact ⟨r, ⟨(diagonalTorusCoordinateIso r R).symm⟩⟩

/-- Points of the projective diagonal torus are precisely the image of its split-torus
parametrization, over every commutative value algebra. -/
theorem quotientPointsSubgroup_diagonalTorusDefiningIdeal (A : CommAlgCat.{w} R) :
    CommHopfAlgCat.quotientPointsSubgroup (coordinateHopfAlgebra (r + 1) R)
        (diagonalTorusDefiningIdeal r R) A =
      ((CommHopfAlgCat.Hom.mapPointsFunctor (diagonalTorusCoordinateMap r R)).app A).hom.range :=
  HopfIdeal.quotientPointsSubgroup_kerOfSurjective_eq_range_mapPointsFunctor _ _ A

/-- On algebra-valued points, membership in the projective diagonal torus is conjugation
by a diagonal matrix with last entry one. This includes nonreduced value algebras. -/
@[simp↓]
theorem mem_quotientPointsSubgroup_diagonalTorusDefiningIdeal_iff
    (A : CommAlgCat.{w} R)
    (q : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra (r + 1) R) A) :
    q ∈ CommHopfAlgCat.quotientPointsSubgroup (coordinateHopfAlgebra (r + 1) R)
        (diagonalTorusDefiningIdeal r R) A ↔
      ∃ s : ULift.{u} (Fin r) → Aˣ, pointsMulEquiv (r + 1) R A q =
        Matrix.GeneralLinearGroup.innerAut (GeneralLinearGroup.diagonal (Fin.lastCases 1
            (fun i ↦ s (ULift.up i)))) := by
  rw [quotientPointsSubgroup_diagonalTorusDefiningIdeal]
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨SplitTorus.pointsMulEquiv p,
      pointsMulEquiv_mapPointsFunctor_diagonalTorusCoordinateMap r R A p⟩
  · rintro ⟨s, hs⟩
    refine ⟨SplitTorus.pointsMulEquiv.symm s, (pointsMulEquiv (r + 1) R A).injective ?_⟩
    rw [pointsMulEquiv_mapPointsFunctor_diagonalTorusCoordinateMap, MulEquiv.apply_symm_apply, hs]

/-- **The projective diagonal torus is its own centralizer on geometric points.** A point of
`PGL_{r+1}` over an algebraically closed field which commutes with every point of the diagonal torus
lies in the diagonal torus. The base ring is arbitrary. -/
theorem mem_range_mapDomain_diagonalTorusCoordinateMap_of_forall_commute
    {K : Type w} [Field K] [Algebra R K] [IsAlgClosed K]
    {q : WithConv (coordinateHopfAlgebra (r + 1) R →ₐ[R] K)}
    (hq : ∀ t : WithConv (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) →ₐ[R] K),
      Commute (BialgHom.mapDomain (A := K) (diagonalTorusCoordinateMap r R).hom t) q) :
    q ∈ (BialgHom.mapDomain (A := K) (diagonalTorusCoordinateMap r R).hom).range := by
  let e := pointsMulEquiv (r + 1) R (CommAlgCat.of R K)
  have he (t : WithConv (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) →ₐ[R] K)) :
      e (BialgHom.mapDomain (A := K) (diagonalTorusCoordinateMap r R).hom t) =
        Matrix.GeneralLinearGroup.innerAut (GeneralLinearGroup.diagonal
          (Fin.lastCases 1 fun i ↦ SplitTorus.pointsMulEquiv t (ULift.up i))) :=
    pointsMulEquiv_mapDomain_diagonalTorusCoordinateMap r R t
  -- A tuple of `r + 1` units, divided by its last entry, is a point of the torus.
  have he' (d : Fin (r + 1) → Kˣ) :
      e (BialgHom.mapDomain (A := K) (diagonalTorusCoordinateMap r R).hom
          (SplitTorus.pointsMulEquiv.symm fun i ↦ d i.down.castSucc / d (Fin.last r))) =
        Matrix.GeneralLinearGroup.innerAut (GeneralLinearGroup.diagonal d) := by
    rw [he, MulEquiv.apply_symm_apply, ← Matrix.GeneralLinearGroup.innerAut_diagGL_normalize]
  obtain ⟨g, hg⟩ := Matrix.GeneralLinearGroup.innerAut_surjective K (e q)
  have hdiag : (g : Matrix (Fin (r + 1)) (Fin (r + 1)) K).IsDiag :=
    g.isDiag_of_commute_innerAut_diagGL fun d ↦ by
      rw [hg, ← he']
      exact ((hq _).map e).symm
  obtain ⟨d, hd⟩ := TauCeti.mem_diagonalTorus_iff_exists_diagGL.mp
    (TauCeti.mem_diagonalTorus_iff.mpr hdiag)
  exact ⟨_, e.injective ((he' d).trans ((congrArg _ hd).trans hg))⟩

/-- **The split maximal torus of `PGL_{r+1}`** over every commutative ring: the diagonal torus
`diag(s₀, …, s_{r-1}, 1)`. -/
def splitMaximalTorus : SplitMaximalTorus R (coordinateHopfAlgebra (r + 1) R) r :=
  .ofCentralizer (diagonalTorusCoordinateMap r R) (diagonalTorusCoordinateMap_surjective r R)
    fun _ _ _ _ _ ↦ mem_range_mapDomain_diagonalTorusCoordinateMap_of_forall_commute r R

/-- The split maximal torus of `PGL_{r+1}` is embedded by the diagonal-torus coordinate map. -/
@[simp]
theorem splitMaximalTorus_coordinateMap :
    (splitMaximalTorus r R).coordinateMap = diagonalTorusCoordinateMap r R :=
  SplitMaximalTorus.ofCentralizer_coordinateMap _ _ _

/-- The split maximal torus of `PGL_{r+1}` is cut out by the diagonal-torus ideal. -/
@[simp]
theorem splitMaximalTorus_definingIdeal :
    (splitMaximalTorus r R).definingIdeal = diagonalTorusDefiningIdeal r R := by
  ext x
  rw [SplitMaximalTorus.mem_definingIdeal, splitMaximalTorus_coordinateMap,
    mem_diagonalTorusDefiningIdeal]

variable (k : Type u) [Field k]

/-- The diagonal torus of the projective general linear group is a torus over every field. -/
theorem torusCommHopfAlgProperty_quotient_diagonalTorusDefiningIdeal :
    torusCommHopfAlgProperty k
      (FiniteTypeCommHopfAlgCat.quotient
        (FiniteTypeCommHopfAlgCat.of k (coordinateHopfAlgebra (r + 1) k))
        (diagonalTorusDefiningIdeal r k)) :=
  (splitTorusCommHopfAlgProperty_quotient_diagonalTorusDefiningIdeal r k).torus k _

/-- No reduced commutative closed subgroup properly contains the diagonal torus of
`PGL_{r+1}`, over any field. -/
theorem eq_diagonalTorusDefiningIdeal_of_le_of_isCocomm
    (I : HopfIdeal k (coordinateHopfAlgebra (r + 1) k))
    [IsReduced (CommHopfAlgCat.quotient (coordinateHopfAlgebra (r + 1) k) I)]
    [Coalgebra.IsCocomm k (CommHopfAlgCat.quotient (coordinateHopfAlgebra (r + 1) k) I)]
    (hI : I ≤ diagonalTorusDefiningIdeal r k) : I = diagonalTorusDefiningIdeal r k := by
  apply le_antisymm hI
  apply HopfIdeal.le_of_quotientPointsSubgroup_le (K := AlgebraicClosure k)
  have hrange : CommHopfAlgCat.quotientPointsSubgroup (coordinateHopfAlgebra (r + 1) k)
      (diagonalTorusDefiningIdeal r k) (CommAlgCat.of k (AlgebraicClosure k)) =
        ((diagonalTorusCoordinateMap r k).hom.mapDomain (A := AlgebraicClosure k)).range :=
    HopfIdeal.quotientPointsSubgroup_kerOfSurjective_eq_range _ _ _
  intro q hq
  rw [hrange]
  refine mem_range_mapDomain_diagonalTorusCoordinateMap_of_forall_commute r k fun t ↦ ?_
  have ht := CommHopfAlgCat.quotientPointsSubgroup_le_of_le _ hI
    (CommAlgCat.of k (AlgebraicClosure k))
    (hrange.ge (MonoidHom.mem_range.mpr ⟨t, rfl⟩))
  exact congrArg Subtype.val ((CommHopfAlgCat.instIsMulCommutativeQuotientPointsSubgroup
    (coordinateHopfAlgebra (r + 1) k) I _).is_comm.comm ⟨_, ht⟩ ⟨q, hq⟩)

/-- The normalized rank-`r` diagonal torus is a maximal torus in `PGL_{r+1}` over every field. -/
@[grind =>]
theorem isMaximalTorus_diagonalTorusDefiningIdeal :
    HopfIdeal.IsMaximalTorus k (coordinateHopfAlgebra (r + 1) k)
      (diagonalTorusDefiningIdeal r k) := by
  rw [HopfIdeal.isMaximalTorus_iff]
  refine ⟨torusCommHopfAlgProperty_quotient_diagonalTorusDefiningIdeal r k, ?_⟩
  intro I hI hle
  let _ : IsReduced (CommHopfAlgCat.quotient (coordinateHopfAlgebra (r + 1) k) I) :=
    hI.geometricallyReduced.isReduced
  let _ : Coalgebra.IsCocomm k (CommHopfAlgCat.quotient (coordinateHopfAlgebra (r + 1) k) I) :=
    hI.isCocomm k _
  exact (eq_diagonalTorusDefiningIdeal_of_le_of_isCocomm r k I hle).ge

end

end TauCeti.ProjectiveGeneralLinear
