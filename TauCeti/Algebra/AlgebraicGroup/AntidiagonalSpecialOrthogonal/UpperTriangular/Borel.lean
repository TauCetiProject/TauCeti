/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AntidiagonalSpecialOrthogonal.UpperTriangular.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.Borel.Over
public import TauCeti.Algebra.AlgebraicGroup.Borel.Subgroup
import TauCeti.Algebra.AlgebraicGroup.AntidiagonalSpecialOrthogonal.Congruence.SplitForm.UpperTriangular
import TauCeti.Algebra.AlgebraicGroup.AntidiagonalSpecialOrthogonal.SplitForm.UpperTriangular.Borel
import TauCeti.Algebra.AlgebraicGroup.AntidiagonalSpecialOrthogonal.UpperTriangular.Conjugation
import TauCeti.Algebra.AlgebraicGroup.Smooth.GeometricallyReduced

/-!
# Borel subgroups of `SO_l^J`

Let `J_l` be the antidiagonal matrix and `SO_l^J = {g ∈ SL_l : g J_l gᵀ = J_l}`
(`TauCeti.AntidiagonalSpecialOrthogonal`). This file shows that the upper triangular subgroup of
`SO_l^J` is a Borel subgroup wherever `2` is invertible.

The ambient group of the Borel statements is `SO_l^J` itself, so the upper triangular subgroup is
described by a Hopf ideal of the coordinate Hopf algebra `O(SO_l^J)`:
`TauCeti.AntidiagonalSpecialOrthogonal.UpperTriangular.orthogonalHopfIdeal`, the image of the
upper triangular Hopf ideal of `GL_l` under restriction of functions `O(GL_l) → O(SO_l^J)`.

Where `2` is invertible, `SO_l^J` is isomorphic to `ker(det) ⊆ O(q_l)` for the standard split form
`q_l`, and the isomorphism identifies the two upper triangular subgroups
(`TauCeti.AntidiagonalSpecialOrthogonal.comapOfSurjective_orthogonalHopfIdeal_splitForm`). The upper
triangular subgroup of `ker(det) ⊆ O(q_l)` is a Borel subgroup over every commutative ring
(`TauCeti.AntidiagonalSpecialOrthogonal.SplitFormUpperTriangular.isBorelOver_orthogonalHopfIdeal`),
so that of `SO_l^J` is one over every commutative ring in which `2` is invertible. Smoothness and
geometric connectedness are part of this.

Over an algebraically closed field in which `2` is invertible, every reduced, connected, solvable
closed subgroup of `SO_l^J` is contained in a conjugate of the upper triangular subgroup by a
rational point of `SO_l^J`: its inverse image in `GL_l` is such a subgroup contained in `SO_l^J`,
and `TauCeti.AntidiagonalSpecialOrthogonal.UpperTriangular.exists_conjugate_definingHopfIdeal_le`
conjugates it into the upper triangular subgroup by a point of `SO_l^J`. The general results of
`TauCeti.Algebra.AlgebraicGroup.Borel.Conjugation` then identify the Borel subgroups with the
conjugates of the upper triangular subgroup, and show that any two of them are conjugate.

## Main declarations

In the namespace `TauCeti.AntidiagonalSpecialOrthogonal.UpperTriangular`:

* `map_baseChangeHopfIdeal_orthogonalHopfIdeal`: the Hopf ideal `orthogonalHopfIdeal` of the upper
  triangular subgroup commutes with base change along any `R → K`.
* `exists_conjugate_orthogonalHopfIdeal_le`: a reduced, connected, solvable closed subgroup of
  `SO_l^J` is contained in a conjugate of the upper triangular subgroup.
* `isBorelCandidate_orthogonalHopfIdeal`: the upper triangular subgroup is smooth, geometrically
  connected, and geometrically solvable.
* `isBorelOverAlgClosed_iff_exists_eq_conjugate`: over an algebraically closed field, the Borel
  subgroups of `SO_l^J` are exactly the conjugates of the upper triangular subgroup.
* `exists_conjugate_eq_of_isBorelOverAlgClosed`: any two Borel subgroups of `SO_l^J` over an
  algebraically closed field of characteristic not two are conjugate.
* `instSmoothCoordinateHopfAlgebra`,
  `geometricallyConnectedCommHopfAlgProperty_coordinateHopfAlgebra`: the coordinate algebra of the
  upper triangular subgroup is smooth where `2` is invertible, and geometrically connected over
  every field of characteristic not two.
* `isBorelOver_orthogonalHopfIdeal`: the upper triangular subgroup is a Borel subgroup of
  `SO_l^J` over every commutative ring in which `2` is invertible.
* `isBorel_orthogonalHopfIdeal`: the upper triangular subgroup is a Borel subgroup of `SO_l^J`
  over every field of characteristic not two.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), Theorem 11.1 and §23.
* J. S. Milne, *Algebraic Groups* (2017), Section 17.a and §24.6.
* The conjugacy argument follows the special-linear case in
  `TauCeti.Algebra.AlgebraicGroup.SpecialLinear.UpperTriangular.Borel` and the symplectic case in
  `TauCeti.Algebra.AlgebraicGroup.Symplectic.IsotropicFlag.Borel`.
-/

public section

open CategoryTheory WithConv

namespace TauCeti.AntidiagonalSpecialOrthogonal.UpperTriangular

open scoped TensorProduct

universe u v

noncomputable section

/-! ### Base change -/

section BaseChange

variable (R : Type u) (K : Type max u v) [CommRing R] [CommRing K] [Algebra R K] (l : ℕ)

/-- The base-change isomorphism of `O(SO_l^J)` carries the scalar extension of the Hopf ideal of
the upper triangular subgroup to the corresponding Hopf ideal over the new base. -/
@[simp]
theorem map_baseChangeHopfIdeal_orthogonalHopfIdeal :
    (CommHopfAlgCat.baseChangeHopfIdeal (K := K) (orthogonalHopfIdeal R l)).map
        (AntidiagonalSpecialOrthogonal.coordinateHopfAlgebraBaseChangeIso R l K).hom.hom =
      orthogonalHopfIdeal K l := by
  -- Restriction to `SO_l^J` intertwines the base-change isomorphisms of `O(GL_l)` and
  -- `O(SO_l^J)`, so the generators are the restrictions of the base-changed generators of the
  -- upper triangular Hopf ideal of `GL_l`.
  refine CommHopfAlgCat.map_baseChangeHopfIdeal_of_toIdeal_eq_span
    (orthogonalHopfIdeal R l) (orthogonalHopfIdeal K l)
    (AntidiagonalSpecialOrthogonal.coordinateHopfAlgebraBaseChangeIso R l K)
    (orthogonalHopfIdeal_toIdeal R l) (orthogonalHopfIdeal_toIdeal K l) ?_
  rw [Set.image_image, ← GeneralLinear.UpperTriangular.image_definingRelationSet_baseChange R K,
    Set.image_image]
  exact Set.image_congr fun x _ ↦
    AntidiagonalSpecialOrthogonal.coordinateHopfAlgebraBaseChangeIso_hom_tmul_coordinateMap
      R l K 1 x

end BaseChange

/-! ### Conjugation into the upper triangular subgroup -/

section Triangularization

variable {k : Type u} [Field k] [IsAlgClosed k] [Invertible (2 : k)] {l : ℕ}

/-- **Every reduced, connected, solvable closed subgroup of `SO_l^J` is contained in a conjugate
of the upper triangular subgroup** by a rational point of `SO_l^J`, over an algebraically closed
field in which `2` is invertible. The inequality of Hopf ideals reverses subgroup containment. -/
theorem exists_conjugate_orthogonalHopfIdeal_le
    (I : HopfIdeal k (AntidiagonalSpecialOrthogonal.coordinateHopfAlgebra k l))
    [IsReduced
      (CommHopfAlgCat.quotient (AntidiagonalSpecialOrthogonal.coordinateHopfAlgebra k l) I)]
    (hconn : geometricallyConnectedCommHopfAlgProperty k
      (CommHopfAlgCat.quotient (AntidiagonalSpecialOrthogonal.coordinateHopfAlgebra k l) I))
    (hsolv : geometricallySolvablePointsCommHopfAlgProperty k
      (CommHopfAlgCat.quotient (AntidiagonalSpecialOrthogonal.coordinateHopfAlgebra k l) I)) :
    ∃ g : WithConv (AntidiagonalSpecialOrthogonal.coordinateHopfAlgebra k l →ₐ[k] k),
      (orthogonalHopfIdeal k l).conjugate g ≤ I := by
  let f := AntidiagonalSpecialOrthogonal.coordinateMap k l
  have hf : Function.Surjective f.hom :=
    AntidiagonalSpecialOrthogonal.coordinateMap_hom_surjective k l
  let I' := I.comapOfSurjective f.hom hf
  -- The inverse image of `I` in `GL_l` cuts out the same group.
  let e := f.quotientIsoOfSurjective hf I
  have : IsReduced (CommHopfAlgCat.quotient (GeneralLinear.coordinateHopfAlgebra k l) I') :=
    isReduced_of_injective (CommHopfAlgCat.ofIso e).toAlgEquiv.toRingEquiv.toRingHom
      (CommHopfAlgCat.ofIso e).toAlgEquiv.injective
  have hconn' := (geometricallyConnectedCommHopfAlgProperty k).prop_of_iso e.symm hconn
  have hsolv' := (geometricallySolvablePointsCommHopfAlgProperty k).prop_of_iso e.symm hsolv
  have hle : AntidiagonalSpecialOrthogonal.definingHopfIdeal k l ≤ I' := fun x hx ↦ by
    rw [HopfIdeal.mem_comapOfSurjective,
      (AntidiagonalSpecialOrthogonal.coordinateMap_hom_eq_zero_iff k l x).mpr hx]
    exact zero_mem I
  obtain ⟨g, hg, hgI⟩ := exists_conjugate_definingHopfIdeal_le I' hle hconn' hsolv'
  -- The conjugating point of `GL_l` lies in `SO_l^J`, so it is the restriction of a point of
  -- `SO_l^J`.
  let g' : WithConv (AntidiagonalSpecialOrthogonal.coordinateHopfAlgebra k l →ₐ[k] k) :=
    (AntidiagonalSpecialOrthogonal.pointsMulEquiv k l (A := k)).symm ⟨_, hg⟩
  have hg' : toConv (g'.ofConv.comp (f.hom : GeneralLinear.coordinateHopfAlgebra k l →ₐ[k]
      AntidiagonalSpecialOrthogonal.coordinateHopfAlgebra k l)) = g := by
    have h := AntidiagonalSpecialOrthogonal.quotientPointsHom_pointsMulEquiv_symm
      (R := k) (A := k) l ⟨_, hg⟩
    rw [CommHopfAlgCat.quotientPointsHom_apply, MulEquiv.symm_apply_apply,
      ← AntidiagonalSpecialOrthogonal.coordinateMap_def] at h
    exact h
  refine ⟨g', ?_⟩
  rw [← HopfIdeal.comapOfSurjective_le_comapOfSurjective_iff f.hom hf,
    ← HopfIdeal.conjugate_comapOfSurjective, hg', comapOfSurjective_orthogonalHopfIdeal]
  exact hgI

end Triangularization

/-! ### Borel subgroups -/

section Borel

variable (k : Type u) [Field k] [Invertible (2 : k)] (l : ℕ)

/-- The split-form isomorphism, as an isomorphism of finite type commutative Hopf algebras. -/
private def finiteTypeIsoSplitForm :
    FiniteTypeCommHopfAlgCat.of k (AntidiagonalSpecialOrthogonal.coordinateHopfAlgebra k l) ≅
      FiniteTypeCommHopfAlgCat.of k (QuadraticOrthogonal.detKernelCoordinateHopfAlgebra k l
        (TauCeti.QuadraticForm.splitForm k l)) :=
  ObjectProperty.isoMk _ (coordinateHopfAlgebraIsoSplitForm k l)

/-- The upper triangular subgroup of `SO_l^J` is a Borel candidate over every field of
characteristic not two: it is smooth, geometrically connected, and geometrically solvable. -/
theorem isBorelCandidate_orthogonalHopfIdeal :
    HopfIdeal.IsBorelCandidate k
      (FiniteTypeCommHopfAlgCat.of k (AntidiagonalSpecialOrthogonal.coordinateHopfAlgebra k l))
      (orthogonalHopfIdeal k l) := by
  rw [← comapOfSurjective_orthogonalHopfIdeal_splitForm]
  exact (SplitFormUpperTriangular.isBorelCandidate_orthogonalHopfIdeal l k).comapOfIso
    (finiteTypeIsoSplitForm k l)

variable {k l}

/-- Over an algebraically closed field of characteristic not two, every Borel subgroup of
`SO_l^J` is contained in a conjugate of the upper triangular subgroup. -/
private theorem exists_conjugate_orthogonalHopfIdeal_le_of_isBorelOverAlgClosed [IsAlgClosed k]
    (I : HopfIdeal k (AntidiagonalSpecialOrthogonal.coordinateHopfAlgebra k l))
    (hI : HopfIdeal.IsBorelOverAlgClosed k
      (FiniteTypeCommHopfAlgCat.of k (AntidiagonalSpecialOrthogonal.coordinateHopfAlgebra k l))
      I) :
    ∃ g : WithConv (AntidiagonalSpecialOrthogonal.coordinateHopfAlgebra k l →ₐ[k] k),
      (orthogonalHopfIdeal k l).conjugate g ≤ I := by
  have hIcandidate := ((HopfIdeal.isBorelOverAlgClosed_iff _ _ _).mp hI).2.prop
  let _ : IsReduced
      (CommHopfAlgCat.quotient (AntidiagonalSpecialOrthogonal.coordinateHopfAlgebra k l) I) :=
    ((smoothCommHopfAlgProperty_iff_geometricallyReduced k _).mp hIcandidate.smooth).isReduced
  exact exists_conjugate_orthogonalHopfIdeal_le I hIcandidate.geometricallyConnected
    hIcandidate.geometricallySolvable

variable (k l) in
/-- **The upper triangular subgroup of `SO_l^J` is a Borel subgroup over an algebraically closed
field of characteristic not two**: it is maximal among smooth, connected, solvable closed
subgroups. -/
theorem isBorelOverAlgClosed_orthogonalHopfIdeal [IsAlgClosed k] :
    HopfIdeal.IsBorelOverAlgClosed k
      (FiniteTypeCommHopfAlgCat.of k (AntidiagonalSpecialOrthogonal.coordinateHopfAlgebra k l))
      (orthogonalHopfIdeal k l) := by
  rw [← comapOfSurjective_orthogonalHopfIdeal_splitForm]
  exact (SplitFormUpperTriangular.isBorelOverAlgClosed_orthogonalHopfIdeal k l).comapOfIso
    (finiteTypeIsoSplitForm k l)

/-- **The Borel subgroups of `SO_l^J` over an algebraically closed field of characteristic not
two are exactly the conjugates of the upper triangular subgroup.** The equality is an equality of
Hopf ideals, hence of closed subgroup schemes, rather than only of their rational points. -/
theorem isBorelOverAlgClosed_iff_exists_eq_conjugate [IsAlgClosed k]
    (I : HopfIdeal k (AntidiagonalSpecialOrthogonal.coordinateHopfAlgebra k l)) :
    HopfIdeal.IsBorelOverAlgClosed k
        (FiniteTypeCommHopfAlgCat.of k (AntidiagonalSpecialOrthogonal.coordinateHopfAlgebra k l))
        I ↔
      ∃ g : WithConv (AntidiagonalSpecialOrthogonal.coordinateHopfAlgebra k l →ₐ[k] k),
        I = (orthogonalHopfIdeal k l).conjugate g :=
  HopfIdeal.isBorelOverAlgClosed_iff_exists_eq_conjugate _
    (isBorelCandidate_orthogonalHopfIdeal k l)
    exists_conjugate_orthogonalHopfIdeal_le_of_isBorelOverAlgClosed I

/-- **Any two Borel subgroups of `SO_l^J` over an algebraically closed field of characteristic
not two are conjugate** by a rational point of `SO_l^J`. -/
theorem exists_conjugate_eq_of_isBorelOverAlgClosed
    {I J : HopfIdeal k (AntidiagonalSpecialOrthogonal.coordinateHopfAlgebra k l)}
    (hI : HopfIdeal.IsBorelOverAlgClosed k
      (FiniteTypeCommHopfAlgCat.of k (AntidiagonalSpecialOrthogonal.coordinateHopfAlgebra k l))
      I)
    (hJ : HopfIdeal.IsBorelOverAlgClosed k
      (FiniteTypeCommHopfAlgCat.of k (AntidiagonalSpecialOrthogonal.coordinateHopfAlgebra k l))
      J) :
    ∃ g : WithConv (AntidiagonalSpecialOrthogonal.coordinateHopfAlgebra k l →ₐ[k] k),
      I.conjugate g = J := by
  have : IsAlgClosed k := ((HopfIdeal.isBorelOverAlgClosed_iff _ _ _).mp hI).1
  exact HopfIdeal.exists_conjugate_eq_of_isBorelOverAlgClosed _
    (isBorelCandidate_orthogonalHopfIdeal k l)
    exists_conjugate_orthogonalHopfIdeal_le_of_isBorelOverAlgClosed hI hJ

end Borel

section Over

variable (R : Type u) [CommRing R] [Invertible (2 : R)] (l : ℕ)

/-- **The upper triangular subgroup of `SO_l^J` is a Borel subgroup over every commutative ring in
which `2` is invertible**: the split-form isomorphism carries it to the upper triangular Borel
subgroup of `ker(det) ⊆ O(q_l)`. -/
theorem isBorelOver_orthogonalHopfIdeal :
    HopfIdeal.IsBorelOver R (AntidiagonalSpecialOrthogonal.coordinateHopfAlgebra R l)
      (orthogonalHopfIdeal R l) := by
  rw [← comapOfSurjective_orthogonalHopfIdeal_splitForm]
  exact (SplitFormUpperTriangular.isBorelOver_orthogonalHopfIdeal R l).comapOfIso
    (coordinateHopfAlgebraIsoSplitForm R l)

/-- The coordinate Hopf algebra of the upper triangular subgroup of `SO_l^J` satisfies the
smoothness object property when `2` is invertible. -/
theorem smoothCommHopfAlgProperty_coordinateHopfAlgebra :
    smoothCommHopfAlgProperty R (coordinateHopfAlgebra R l) := by
  have h := (smoothCommHopfAlgProperty R).prop_of_iso
    ((AntidiagonalSpecialOrthogonal.coordinateMap R l).quotientIsoOfSurjective
      (AntidiagonalSpecialOrthogonal.coordinateMap_hom_surjective R l)
      (orthogonalHopfIdeal R l)).symm
    ((smoothCommHopfAlgProperty_iff _).mpr (isBorelOver_orthogonalHopfIdeal R l).smooth)
  rwa [comapOfSurjective_orthogonalHopfIdeal] at h

/-- **The upper triangular subgroup of `SO_l^J` is smooth** when `2` is invertible. -/
instance instSmoothCoordinateHopfAlgebra : Algebra.Smooth R (coordinateHopfAlgebra R l) :=
  (smoothCommHopfAlgProperty_iff _).mp (smoothCommHopfAlgProperty_coordinateHopfAlgebra R l)

end Over

variable (k : Type u) [Field k] [Invertible (2 : k)] (l : ℕ) in
/-- **The upper triangular subgroup of `SO_l^J` is geometrically connected** over every field of
characteristic not two. -/
theorem geometricallyConnectedCommHopfAlgProperty_coordinateHopfAlgebra :
    geometricallyConnectedCommHopfAlgProperty k (coordinateHopfAlgebra k l) := by
  have h := (geometricallyConnectedCommHopfAlgProperty k).prop_of_iso
    ((AntidiagonalSpecialOrthogonal.coordinateMap k l).quotientIsoOfSurjective
      (AntidiagonalSpecialOrthogonal.coordinateMap_hom_surjective k l)
      (orthogonalHopfIdeal k l)).symm
    (isBorelCandidate_orthogonalHopfIdeal k l).geometricallyConnected
  rwa [comapOfSurjective_orthogonalHopfIdeal] at h

variable (k : Type u) [Field k] [Invertible (2 : k)] (l : ℕ) in
/-- **The upper triangular subgroup of `SO_l^J` is a Borel subgroup over every field of
characteristic not two.** Its base change to an algebraic closure is smooth, connected, solvable,
and maximal among closed subgroups with those properties. -/
theorem isBorel_orthogonalHopfIdeal :
    HopfIdeal.IsBorel k (AntidiagonalSpecialOrthogonal.coordinateHopfAlgebra k l)
      (orthogonalHopfIdeal k l) :=
  (isBorelOver_orthogonalHopfIdeal k l).isBorel

end

end TauCeti.AntidiagonalSpecialOrthogonal.UpperTriangular
