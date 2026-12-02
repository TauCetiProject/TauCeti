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
import TauCeti.Algebra.AlgebraicGroup.AntidiagonalSpecialOrthogonal.UpperTriangular.Conjugation
import TauCeti.Algebra.AlgebraicGroup.AntidiagonalSpecialOrthogonal.UpperTriangular.Connected
import TauCeti.Algebra.AlgebraicGroup.AntidiagonalSpecialOrthogonal.UpperTriangular.Smooth
import TauCeti.Algebra.AlgebraicGroup.Smooth.GeometricallyReduced

/-!
# Borel subgroups of `SO_l^J`

Let `J_l` be the antidiagonal matrix and `SO_l^J = {g ∈ SL_l : g J_l gᵀ = J_l}`
(`TauCeti.AntidiagonalSpecialOrthogonal`). This file shows that the upper triangular subgroup of
`SO_l^J` is a Borel subgroup wherever `2` is invertible.

The ambient group of the Borel statements is `SO_l^J` itself, so the upper triangular subgroup is
described by a Hopf ideal of the coordinate Hopf algebra `O(SO_l^J)`:
`TauCeti.AntidiagonalSpecialOrthogonal.UpperTriangular.orthogonalHopfIdeal`, the image of the
upper triangular Hopf ideal of `GL_l` under restriction of functions `O(GL_l) → O(SO_l^J)`. Its
inverse image in `O(GL_l)` is the defining Hopf ideal
`TauCeti.AntidiagonalSpecialOrthogonal.UpperTriangular.definingHopfIdeal`, so its quotient is the
coordinate Hopf algebra of the upper triangular subgroup, which is smooth, geometrically
connected, and has solvable geometric points away from characteristic two. It is therefore a
Borel candidate.

Over an algebraically closed field in which `2` is invertible, every reduced, connected, solvable
closed subgroup of `SO_l^J` is contained in a conjugate of the upper triangular subgroup by a
rational point of `SO_l^J`: its inverse image in `GL_l` is such a subgroup contained in `SO_l^J`,
and `TauCeti.AntidiagonalSpecialOrthogonal.UpperTriangular.exists_conjugate_definingHopfIdeal_le`
conjugates it into the upper triangular subgroup by a point of `SO_l^J`. The general results of
`TauCeti.Algebra.AlgebraicGroup.Borel.Conjugation` then make the upper triangular subgroup a Borel
subgroup, identify the Borel subgroups with its conjugates, and show that any two of them are
conjugate. The Hopf ideal commutes with base change, so the upper triangular subgroup is a Borel
subgroup of `SO_l^J` over every commutative ring in which `2` is invertible, and in particular
over every field of characteristic not two.

## Main declarations

* `TauCeti.AntidiagonalSpecialOrthogonal.coordinateMap_hom_surjective`: restriction of functions
  `O(GL_l) → O(SO_l^J)` is surjective.

In the namespace `TauCeti.AntidiagonalSpecialOrthogonal.UpperTriangular`:

* `orthogonalHopfIdeal`: the Hopf ideal of `O(SO_l^J)` cutting out the upper triangular subgroup.
* `comapOfSurjective_orthogonalHopfIdeal`: its inverse image in `O(GL_l)` is
  `definingHopfIdeal`.
* `map_baseChangeHopfIdeal_orthogonalHopfIdeal`: it commutes with base change.
* `exists_conjugate_orthogonalHopfIdeal_le`: a reduced, connected, solvable closed subgroup of
  `SO_l^J` is contained in a conjugate of the upper triangular subgroup.
* `isBorelCandidate_orthogonalHopfIdeal`: the upper triangular subgroup is smooth, geometrically
  connected, and geometrically solvable.
* `isBorelOverAlgClosed_iff_exists_eq_conjugate`: over an algebraically closed field, the Borel
  subgroups of `SO_l^J` are exactly the conjugates of the upper triangular subgroup.
* `exists_conjugate_eq_of_isBorelOverAlgClosed`: any two Borel subgroups of `SO_l^J` over an
  algebraically closed field of characteristic not two are conjugate.
* `isBorelOver_orthogonalHopfIdeal`: the upper triangular subgroup is a Borel subgroup of
  `SO_l^J` over every commutative ring in which `2` is invertible.
* `isBorel_orthogonalHopfIdeal`: the upper triangular subgroup is a Borel subgroup of `SO_l^J`
  over every field of characteristic not two.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), Theorem 11.1 and §23.
* J. S. Milne, *Algebraic Groups* (2017), Section 17.a and §24.6.
* The argument follows the special-linear case in
  `TauCeti.Algebra.AlgebraicGroup.SpecialLinear.UpperTriangular.Borel` and the symplectic case in
  `TauCeti.Algebra.AlgebraicGroup.Symplectic.IsotropicFlag.Borel`.
-/

public section

open CategoryTheory WithConv

namespace TauCeti.AntidiagonalSpecialOrthogonal.UpperTriangular

open scoped TensorProduct

universe u v

noncomputable section

/-! ### The Hopf ideal of the upper triangular subgroup in `O(SO_l^J)` -/

section HopfIdeal

variable (R : Type u) [CommRing R] (l : ℕ)

/-- Restriction of functions from `GL_l` to `SO_l^J` is surjective. -/
theorem _root_.TauCeti.AntidiagonalSpecialOrthogonal.coordinateMap_hom_surjective :
    Function.Surjective (AntidiagonalSpecialOrthogonal.coordinateMap R l).hom := by
  rw [AntidiagonalSpecialOrthogonal.coordinateMap_def]
  exact CommHopfAlgCat.mkQuotient_surjective _ _

/-- **The Hopf ideal of `O(SO_l^J)` cutting out the upper triangular subgroup**: the image of the
upper triangular Hopf ideal of `GL_l` under restriction of functions from `GL_l` to `SO_l^J`. -/
noncomputable def orthogonalHopfIdeal :
    HopfIdeal R (AntidiagonalSpecialOrthogonal.coordinateHopfAlgebra R l) :=
  (GeneralLinear.UpperTriangular.definingHopfIdeal R l).map
    (AntidiagonalSpecialOrthogonal.coordinateMap R l).hom

/-- The Hopf ideal of the upper triangular subgroup in `O(SO_l^J)` is the image of the upper
triangular Hopf ideal of `GL_l`. -/
theorem orthogonalHopfIdeal_def :
    orthogonalHopfIdeal R l =
      (GeneralLinear.UpperTriangular.definingHopfIdeal R l).map
        (AntidiagonalSpecialOrthogonal.coordinateMap R l).hom :=
  (rfl)

/-- The underlying ideal of the Hopf ideal of the upper triangular subgroup in `O(SO_l^J)` is
generated by the restrictions of the matrix coordinates strictly below the diagonal. -/
theorem orthogonalHopfIdeal_toIdeal :
    (orthogonalHopfIdeal R l).toIdeal =
      Ideal.span ((AntidiagonalSpecialOrthogonal.coordinateMap R l).hom ''
        GeneralLinear.UpperTriangular.definingRelationSet R l) := by
  rw [orthogonalHopfIdeal, HopfIdeal.map_toIdeal,
    GeneralLinear.UpperTriangular.definingHopfIdeal_toIdeal, Ideal.map_span]
  rfl

/-- **The inverse image in `O(GL_l)` of the Hopf ideal of the upper triangular subgroup of
`SO_l^J` is its defining Hopf ideal**, the join of the defining Hopf ideal of `SO_l^J` and the
upper triangular Hopf ideal of `GL_l`. -/
theorem comapOfSurjective_orthogonalHopfIdeal :
    (orthogonalHopfIdeal R l).comapOfSurjective
        (AntidiagonalSpecialOrthogonal.coordinateMap R l).hom
        (AntidiagonalSpecialOrthogonal.coordinateMap_hom_surjective R l) =
      definingHopfIdeal R l := by
  rw [orthogonalHopfIdeal, HopfIdeal.comapOfSurjective_map, definingHopfIdeal_def, sup_comm]
  congr 1
  ext x
  rw [HopfIdeal.mem_kerOfSurjective, AntidiagonalSpecialOrthogonal.coordinateMap_apply,
    Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, HopfIdeal.mem_toIdeal]

end HopfIdeal

/-! ### Base change -/

section BaseChange

open AntidiagonalSpecialOrthogonal renaming
  baseChangeMap_coordinateMap_comp_coordinateHopfAlgebraBaseChangeIso_hom →
    baseChangeMap_coordinateMap_comp_baseChangeIso_hom

variable (R : Type u) (K : Type max u v) [CommRing R] [CommRing K] [Algebra R K] (l : ℕ)

/-- The base-change isomorphism of `O(SO_l^J)` carries the scalar extension of the Hopf ideal of
the upper triangular subgroup to the corresponding Hopf ideal over the new base. -/
@[simp]
theorem map_baseChangeHopfIdeal_orthogonalHopfIdeal :
    (CommHopfAlgCat.baseChangeHopfIdeal (K := K) (orthogonalHopfIdeal R l)).map
        (AntidiagonalSpecialOrthogonal.coordinateHopfAlgebraBaseChangeIso R l K).hom.hom =
      orthogonalHopfIdeal K l := by
  -- The base-change isomorphism of `O(SO_l^J)` is induced by that of `O(GL_l)`.
  have hcoord (x : GeneralLinear.coordinateHopfAlgebra R l) :
      (AntidiagonalSpecialOrthogonal.coordinateHopfAlgebraBaseChangeIso R l K).hom.hom
          (1 ⊗ₜ[R] (AntidiagonalSpecialOrthogonal.coordinateMap R l).hom x) =
        (AntidiagonalSpecialOrthogonal.coordinateMap K l).hom
          ((GeneralLinear.coordinateHopfAlgebraBaseChangeIso R K l).hom.hom (1 ⊗ₜ[R] x)) := by
    have h := congrArg (fun f ↦ f.hom (1 ⊗ₜ[R] x))
      (baseChangeMap_coordinateMap_comp_baseChangeIso_hom R l K)
    rwa [_root_.CommHopfAlgCat.comp_apply, _root_.CommHopfAlgCat.comp_apply,
      CommHopfAlgCat.baseChangeMap_apply_tmul] at h
  -- The base-change isomorphism of `O(GL_l)` matches the matrix coordinates.
  have hentry (i j : Fin l) :
      (GeneralLinear.coordinateHopfAlgebraBaseChangeIso R K l).hom.hom
          (1 ⊗ₜ[R] GeneralLinear.coordinateHopfAlgebraAlgEquiv R l
            (GeneralLinear.coordinateRingMap R l (MvPolynomial.X (i, j)))) =
        GeneralLinear.coordinateHopfAlgebraAlgEquiv K l
          (GeneralLinear.coordinateRingMap K l (MvPolynomial.X (i, j))) := by
    simpa using GeneralLinear.coordinateHopfAlgebraBaseChangeIso_hom_apply.{u, v}
      R K l 1 (MvPolynomial.X (i, j))
  refine CommHopfAlgCat.map_baseChangeHopfIdeal_of_toIdeal_eq_span
    (orthogonalHopfIdeal R l) (orthogonalHopfIdeal K l)
    (AntidiagonalSpecialOrthogonal.coordinateHopfAlgebraBaseChangeIso R l K)
    (orthogonalHopfIdeal_toIdeal R l) (orthogonalHopfIdeal_toIdeal K l) ?_
  rw [Set.image_image]
  ext x
  simp only [Set.mem_image, hcoord, GeneralLinear.UpperTriangular.mem_definingRelationSet_iff]
  constructor
  · rintro ⟨y, ⟨i, j, hji, rfl⟩, rfl⟩
    exact ⟨_, ⟨i, j, hji, rfl⟩, by rw [hentry]⟩
  · rintro ⟨y, ⟨i, j, hji, rfl⟩, rfl⟩
    exact ⟨_, ⟨i, j, hji, rfl⟩, by rw [hentry]⟩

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
  have hle : AntidiagonalSpecialOrthogonal.definingHopfIdeal k l ≤ I' := by
    intro x hx
    rw [HopfIdeal.mem_comapOfSurjective]
    have h0 : f.hom x = 0 := by
      rw [AntidiagonalSpecialOrthogonal.coordinateMap_apply, Ideal.Quotient.mkₐ_eq_mk,
        Ideal.Quotient.eq_zero_iff_mem, HopfIdeal.mem_toIdeal]
      exact hx
    rw [h0]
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

/-- The upper triangular subgroup of `SO_l^J` is a Borel candidate over every field of
characteristic not two: it is smooth, geometrically connected, and geometrically solvable. -/
theorem isBorelCandidate_orthogonalHopfIdeal :
    HopfIdeal.IsBorelCandidate k
      (FiniteTypeCommHopfAlgCat.of k (AntidiagonalSpecialOrthogonal.coordinateHopfAlgebra k l))
      (orthogonalHopfIdeal k l) := by
  let f : FiniteTypeCommHopfAlgCat.of k (GeneralLinear.coordinateHopfAlgebra k l) ⟶
      FiniteTypeCommHopfAlgCat.of k (AntidiagonalSpecialOrthogonal.coordinateHopfAlgebra k l) :=
    FiniteTypeCommHopfAlgCat.ofHom (AntidiagonalSpecialOrthogonal.coordinateMap k l).hom
  refine (HopfIdeal.isBorelCandidate_comapOfSurjective_iff f
    (AntidiagonalSpecialOrthogonal.coordinateMap_hom_surjective k l) _).mp ?_
  have hcomap : (orthogonalHopfIdeal k l).comapOfSurjective (FiniteTypeCommHopfAlgCat.toBialgHom f)
      (AntidiagonalSpecialOrthogonal.coordinateMap_hom_surjective k l) = definingHopfIdeal k l :=
    comapOfSurjective_orthogonalHopfIdeal k l
  rw [hcomap]
  refine HopfIdeal.IsBorelCandidate.mk (smoothCommHopfAlgProperty_coordinateHopfAlgebra k l)
    (geometricallyConnectedCommHopfAlgProperty_coordinateHopfAlgebra l k
      (Invertible.ne_zero (2 : k))) ?_
  rw [geometricallySolvablePointsCommHopfAlgProperty_iff]
  exact isSolvable_points k l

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
      (orthogonalHopfIdeal k l) :=
  HopfIdeal.isBorelOverAlgClosed_of_forall_exists_conjugate_le _
    (isBorelCandidate_orthogonalHopfIdeal k l)
    exists_conjugate_orthogonalHopfIdeal_le_of_isBorelOverAlgClosed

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

variable (R : Type u) [CommRing R] [Invertible (2 : R)] (l : ℕ) in
/-- **The upper triangular subgroup of `SO_l^J` is a Borel subgroup over every commutative ring in
which `2` is invertible**: it is smooth over the base, and on every geometric fiber it is the
upper triangular Borel subgroup of `SO_l^J`. -/
theorem isBorelOver_orthogonalHopfIdeal :
    HopfIdeal.IsBorelOver R (AntidiagonalSpecialOrthogonal.coordinateHopfAlgebra R l)
      (orthogonalHopfIdeal R l) := by
  let f := AntidiagonalSpecialOrthogonal.coordinateMap R l
  have hf : Function.Surjective f.hom :=
    AntidiagonalSpecialOrthogonal.coordinateMap_hom_surjective R l
  let e := f.quotientIsoOfSurjective hf (orthogonalHopfIdeal R l)
  have hsmooth : smoothCommHopfAlgProperty R
      (CommHopfAlgCat.quotient (AntidiagonalSpecialOrthogonal.coordinateHopfAlgebra R l)
        (orthogonalHopfIdeal R l)) := by
    refine (smoothCommHopfAlgProperty R).prop_of_iso e ?_
    rw [comapOfSurjective_orthogonalHopfIdeal]
    exact smoothCommHopfAlgProperty_coordinateHopfAlgebra R l
  refine HopfIdeal.IsBorelOver.mk ((smoothCommHopfAlgProperty_iff _).mp hsmooth)
    fun k _ _ _ ↦ ?_
  let _ : Invertible (2 : k) := (Invertible.map (algebraMap R k) 2).copy 2 (map_ofNat _ 2).symm
  let e' : FiniteTypeCommHopfAlgCat.baseChange (K := k)
        (FiniteTypeCommHopfAlgCat.of R (AntidiagonalSpecialOrthogonal.coordinateHopfAlgebra R l)) ≅
      FiniteTypeCommHopfAlgCat.of k (AntidiagonalSpecialOrthogonal.coordinateHopfAlgebra k l) :=
    ObjectProperty.isoMk _ (AntidiagonalSpecialOrthogonal.coordinateHopfAlgebraBaseChangeIso R l k)
  exact HopfIdeal.IsBorelOverAlgClosed.of_map_eq e'
    (map_baseChangeHopfIdeal_orthogonalHopfIdeal R k l)
    (isBorelOverAlgClosed_orthogonalHopfIdeal k l)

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
