/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Conjugation.Chevalley
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule
public import TauCeti.Algebra.AlgebraicGroup.Representation.SemisimplePoint.Faithful
public import TauCeti.Algebra.AlgebraicGroup.Representation.JordanDecomposition.Naturality
import TauCeti.LinearAlgebra.GeneralLinearGroup.Basic
import TauCeti.LinearAlgebra.JordanChevalley.Multiplicative
import TauCeti.LinearAlgebra.Matrix.Charpoly.Companion
import TauCeti.LinearAlgebra.Matrix.Charpoly.Semisimple

/-!
# Semisimple classes and the points of `Conj_{GLₙ}`

Let `χ : GLₙ ⟶ Conj_{GLₙ}` be the quotient map of the conjugation action of `GLₙ` on itself
(`TauCeti.HopfAlgebra.conjugationQuotientMap`). On points with values in a field `K`, `χ` sends
`g ∈ GLₙ(K)` to the algebra map `g ∘ val` from the conjugation invariants `O(GLₙ)^{GLₙ}` to `K`.
This file proves that, over a perfect field `K`, these points are exactly the semisimple
conjugacy classes of `GLₙ(K)`, with `χ(g)` the class of the semisimple part `g_s` of `g`
(`TauCeti.GeneralLinear.semisimpleConjClassesEquiv`). Over an algebraically closed field this is
the description of the geometric points of the conjugacy quotient of a reductive group by
semisimple classes, in the case of `GLₙ`.

The three ingredients hold more generally.

* Two semisimple points with the same image are conjugate, over every field `K` and every
  domain `k` as base (`TauCeti.GeneralLinear.isConj_iff_comp_val_eq_of_isSemisimplePoint`). By
  `TauCeti.GeneralLinear.comp_val_eq_iff_charpoly_eq` their matrices have the same
  characteristic polynomial, and semisimple matrices with the same characteristic polynomial
  are conjugate (`Matrix.GeneralLinearGroup.isConj_iff_charpoly_eq_of_isSemisimple`).
* Every `A`-point of `Conj_{GLₙ}` is `χ(g)` for some `g ∈ GLₙ(A)`, for every commutative
  `k`-algebra `A` (`TauCeti.GeneralLinear.exists_comp_val_eq`): the point prescribes a monic
  polynomial with invertible constant term, and `g` is its companion matrix.
* A point and its semisimple part have the same image
  (`TauCeti.GeneralLinear.comp_val_semisimplePart`), since a commuting unipotent factor does not
  change the characteristic polynomial (`LinearMap.GeneralLinearGroup.charpoly_semisimplePart`).
  So over a perfect field every point of `Conj_{GLₙ}` is the image of a semisimple point
  (`TauCeti.GeneralLinear.exists_isSemisimplePoint_comp_val_eq`).

Semisimplicity is that of `TauCeti.HopfAlgebra.IsSemisimplePoint`, a condition on every
representation; over a perfect field it is semisimplicity of the matrix
(`TauCeti.GeneralLinear.isSemisimplePoint_iff_isSemisimple_toLin'`), since the standard
representation is faithful.

The semisimple hypothesis cannot be dropped: `[[1, 1], [0, 1]]` and the identity of `GL₂` have
the same characteristic polynomial `(X - 1) ^ 2`, hence the same image, but are not conjugate.
Perfectness is used to take semisimple parts, which need not exist over an imperfect field: over
`𝔽₂(t)` the companion matrix of `(X ^ 2 - t) ^ 2` is not the product of commuting semisimple and
unipotent matrices.

## Main declarations

* `TauCeti.GeneralLinear.isConj_iff_comp_val_eq_of_isSemisimplePoint`: semisimple points are
  conjugate exactly when they have the same image in `Conj_{GLₙ}`.
* `TauCeti.GeneralLinear.exists_comp_val_eq`: every point of `Conj_{GLₙ}` comes from `GLₙ`.
* `TauCeti.GeneralLinear.comp_val_semisimplePart`: `χ(g_s) = χ(g)`.
* `TauCeti.GeneralLinear.semisimpleConjClassesEquiv`: the bijection between semisimple
  conjugacy classes and points of `Conj_{GLₙ}` over a perfect field, with
  `semisimpleConjClassesEquiv_mk` and `semisimpleConjClassesEquiv_symm_comp_val`.

## References

* R. Steinberg, *Regular elements of semisimple algebraic groups*, Publ. Math. IHÉS **25** (1965),
  §6.
* G. Böckle, M. Harris, C. Khare, J. A. Thorne, arXiv:1609.03491v2, §3 (the paragraph before
  Proposition 3.2).
-/

public section

open LinearMap WithConv Polynomial TauCeti.HopfAlgebra

namespace TauCeti.GeneralLinear

universe u

section Ring

variable {k : Type u} [CommRing k] {n : ℕ} {K : Type*} [Field K] [Algebra k K]

/-- On the standard representation, a point of `GLₙ` acts semisimply exactly when its matrix is
semisimple. -/
private theorem isSemisimple_endOfPoint_standardComodule_iff
    (x : WithConv (coordinateHopfAlgebra k n →ₐ[k] K)) :
    letI := standardComodule k n
    Module.End.IsSemisimple (Comodule.endOfPoint (Fin n → k) x.ofConv) ↔
      Module.End.IsSemisimple (pointToGeneralLinear n x : Matrix (Fin n) (Fin n) K).toLin' := by
  let _ := standardComodule k n
  refine LinearEquiv.isSemisimple_iff _ _ (TensorProduct.piScalarRight k K K (Fin n)) ?_
  rw [piScalarRight_comp_endOfPoint, Matrix.GeneralLinearGroup.coe_toLin, Matrix.toLin'_apply']

/-- A semisimple point of `GLₙ` has a semisimple matrix. -/
theorem isSemisimple_toLin'_of_isSemisimplePoint
    {x : WithConv (coordinateHopfAlgebra k n →ₐ[k] K)} (hx : IsSemisimplePoint x) :
    Module.End.IsSemisimple (pointToGeneralLinear n x : Matrix (Fin n) (Fin n) K).toLin' := by
  let _ := standardComodule k n
  exact (isSemisimple_endOfPoint_standardComodule_iff x).1
    ((isSemisimplePoint_iff_forall_isSemisimple_endOfPoint x).1 hx (FGComoduleCat.of (Fin n → k)))

/-- Points of `GL₀` are all equal. -/
private theorem eq_of_eq_zero {x y : WithConv (coordinateHopfAlgebra k 0 →ₐ[k] K)} : x = y :=
  (pointsMulEquiv (R := k) (A := K) 0).injective (Subsingleton.elim _ _)

/-- Algebra maps out of the conjugation invariants of `GL₀` are all equal: `O(GL₀)` is the base
ring. -/
private theorem algHom_ext_zero {A : Type*} [CommRing A] [Algebra k A]
    (φ ψ : conjugationInvariants k (coordinateHopfAlgebra k 0) →ₐ[k] A) : φ = ψ := by
  ext f
  have hf : (f : coordinateHopfAlgebra k 0) ∈ (⊤ : Subalgebra k (coordinateHopfAlgebra k 0)) :=
    Algebra.mem_top
  rw [← adjoin_coordinateHopfAlgebra_X_union_antipode_X k 0, Set.range_eq_empty,
    Set.range_eq_empty, Set.union_empty, Algebra.adjoin_empty, Algebra.mem_bot] at hf
  obtain ⟨r, hr⟩ := hf
  obtain rfl : f = algebraMap k _ r := Subtype.ext hr.symm
  rw [AlgHom.commutes, AlgHom.commutes]

end Ring

section Domain

variable {k : Type u} [CommRing k] [IsDomain k] {n : ℕ} {K : Type*} [Field K] [Algebra k K]

/-- Two points of `GLₙ` have the same image in `Conj_{GLₙ}` exactly when their invertible
matrices have the same characteristic polynomial. -/
private theorem comp_val_eq_iff_charpoly_pointToGeneralLinear_eq [NeZero n]
    {x y : WithConv (coordinateHopfAlgebra k n →ₐ[k] K)} :
    x.ofConv.comp (conjugationInvariants k (coordinateHopfAlgebra k n)).val =
        y.ofConv.comp (conjugationInvariants k (coordinateHopfAlgebra k n)).val ↔
      (pointToGeneralLinear n x : Matrix (Fin n) (Fin n) K).charpoly =
        (pointToGeneralLinear n y : Matrix (Fin n) (Fin n) K).charpoly := by
  rw [comp_val_eq_iff_charpoly_eq, map_genericMatrix_eq_coe_pointToGeneralLinear,
    map_genericMatrix_eq_coe_pointToGeneralLinear, toConv_ofConv, toConv_ofConv]

/-- **Semisimple points of `GLₙ` with the same image in `Conj_{GLₙ}` are conjugate.** Two
semisimple points of `GLₙ` with values in a field are conjugate exactly when they agree on the
conjugation invariants, that is, when their matrices have the same characteristic polynomial. No
algebraic closure is needed. -/
theorem isConj_iff_comp_val_eq_of_isSemisimplePoint
    {x y : WithConv (coordinateHopfAlgebra k n →ₐ[k] K)} (hx : IsSemisimplePoint x)
    (hy : IsSemisimplePoint y) :
    IsConj x y ↔
      x.ofConv.comp (conjugationInvariants k (coordinateHopfAlgebra k n)).val =
        y.ofConv.comp (conjugationInvariants k (coordinateHopfAlgebra k n)).val := by
  rcases eq_zero_or_neZero n with rfl | _
  · rw [eq_of_eq_zero (x := x) (y := y)]
    exact ⟨fun _ ↦ rfl, fun _ ↦ IsConj.refl y⟩
  rw [comp_val_eq_iff_charpoly_pointToGeneralLinear_eq,
    ← (pointsMulEquiv (R := k) (A := K) n).isConj_apply_iff, pointsMulEquiv_apply,
    pointsMulEquiv_apply]
  exact Matrix.GeneralLinearGroup.isConj_iff_charpoly_eq_of_isSemisimple _
    (isSemisimple_toLin'_of_isSemisimplePoint hx) (isSemisimple_toLin'_of_isSemisimplePoint hy)

/-- **Every point of `Conj_{GLₙ}` comes from `GLₙ`.** For every commutative `k`-algebra `A`, each
`A`-point of the conjugation quotient, an algebra map from the conjugation invariants to `A`, is
the image of a point of `GLₙ(A)`: the invertible companion matrix of the characteristic
polynomial that the point prescribes. -/
theorem exists_comp_val_eq {A : Type*} [CommRing A] [Algebra k A]
    (ψ : conjugationInvariants k (coordinateHopfAlgebra k n) →ₐ[k] A) :
    ∃ x : WithConv (coordinateHopfAlgebra k n →ₐ[k] A),
      x.ofConv.comp (conjugationInvariants k (coordinateHopfAlgebra k n)).val = ψ := by
  rcases eq_zero_or_neZero n with rfl | _
  · exact ⟨1, algHom_ext_zero _ _⟩
  nontriviality A
  -- The monic polynomial `p` whose lower coefficients are the values of `ψ` on `c₀, …, c_{n-1}`.
  set c : Fin n → A := fun i ↦ ψ (charpolyCoeffInvariant k n i)
  set p : A[X] := X ^ n + ∑ i : Fin n, C (c i) * X ^ (i : ℕ)
  have hp : p.Monic := monic_X_pow_add (degree_sum_fin_lt c)
  have hdeg : p.natDegree = n := by
    rw [natDegree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact degree_sum_fin_lt c),
      natDegree_X_pow]
  have hcoeff (i : Fin n) : p.coeff i = c i := by
    simp [p, coeff_X_pow, i.isLt.ne, Fin.val_inj]
  -- Its companion matrix is invertible, since `c₀` is a unit of the invariants.
  set M := Matrix.reindex (finCongr hdeg) (finCongr hdeg) p.companion
  have hM : M.charpoly = p := by rw [Matrix.charpoly_reindex, charpoly_companion hp]
  have hdet : IsUnit M.det := by
    rw [Matrix.det_reindex_self, det_companion hp, hdeg]
    refine (isUnit_neg_one.pow n).mul ?_
    rw [← Fin.val_zero n, hcoeff]
    exact (isUnit_charpolyCoeffInvariant_zero k n).map ψ
  set x : WithConv (coordinateHopfAlgebra k n →ₐ[k] A) :=
    generalLinearToPoint (R := k) n (Matrix.GeneralLinearGroup.mk'' M hdet)
  have hx : ((genericMatrix k n).map x.ofConv).charpoly = p := by
    rw [map_genericMatrix_eq_coe_pointToGeneralLinear, toConv_ofConv,
      pointToGeneralLinear_generalLinearToPoint, Matrix.GeneralLinearGroup.val_mk'', hM]
  refine ⟨x, ?_⟩
  -- Both maps agree on the generators `c₀, …, c_{n-1}`, which generate the invariants.
  have key : (x.ofConv.comp (conjugationInvariants k _).val).comp (charpolyCoeffAlgHom k n) =
      ψ.comp (charpolyCoeffAlgHom k n) := by
    ext i
    simp [Algebra.algHom, hx, hcoeff, c]
  ext f
  obtain ⟨z, rfl⟩ := charpolyCoeffAlgHom_surjective (R := k) (n := n) f
  exact AlgHom.congr_fun key z

/-- Semisimple points of `GLₙ` in the same conjugacy class have the same image in
`Conj_{GLₙ}`. -/
private theorem comp_val_eq_of_mk_eq {x y : WithConv (coordinateHopfAlgebra k n →ₐ[k] K)}
    (hx : IsSemisimplePoint x) (hy : IsSemisimplePoint y)
    (h : ConjClasses.mk x = ConjClasses.mk y) :
    x.ofConv.comp (conjugationInvariants k (coordinateHopfAlgebra k n)).val =
      y.ofConv.comp (conjugationInvariants k (coordinateHopfAlgebra k n)).val :=
  (isConj_iff_comp_val_eq_of_isSemisimplePoint hx hy).1 (ConjClasses.mk_eq_mk_iff_isConj.1 h)

end Domain

section PerfectField

variable {k K : Type u} [Field k] [Field K] [Algebra k K] [PerfectField K] {n : ℕ}

/-- Over a perfect field, a point of `GLₙ` is semisimple exactly when its matrix is
semisimple. -/
theorem isSemisimplePoint_iff_isSemisimple_toLin'
    {x : WithConv (coordinateHopfAlgebra k n →ₐ[k] K)} :
    IsSemisimplePoint x ↔
      Module.End.IsSemisimple (pointToGeneralLinear n x : Matrix (Fin n) (Fin n) K).toLin' := by
  let _ := standardComodule k n
  rw [isSemisimplePoint_iff_isSemisimple_pointsAction_of_isFaithful (FGComoduleCat.of (Fin n → k))
    (isFaithful_standardComodule k n), GeneralLinearGroup.isSemisimple_def,
    GeneralLinearGroup.val_ofLinearEquiv, Comodule.pointsAction_toLinearMap]
  exact isSemisimple_endOfPoint_standardComodule_iff x

/-- The semisimple part of a point of `GLₙ` has the same characteristic polynomial. -/
@[simp]
theorem charpoly_pointToGeneralLinear_semisimplePart
    (x : WithConv (coordinateHopfAlgebra k n →ₐ[k] K)) :
    (pointToGeneralLinear n (Point.semisimplePart k (coordinateHopfAlgebra k n) K x) :
        Matrix (Fin n) (Fin n) K).charpoly =
      (pointToGeneralLinear n x : Matrix (Fin n) (Fin n) K).charpoly := by
  let _ := standardComodule k n
  rw [← charpoly_endOfPoint_standardComodule, ← charpoly_endOfPoint_standardComodule]
  have h := Point.endOfPoint_semisimplePart k (coordinateHopfAlgebra k n) K x
    (FGComoduleCat.of (Fin n → k))
  rw [h, GeneralLinearGroup.charpoly_semisimplePart, GeneralLinearGroup.val_ofLinearEquiv,
    Comodule.pointsAction_toLinearMap]

/-- **A point and its semisimple part have the same image in `Conj_{GLₙ}`.** -/
@[simp]
theorem comp_val_semisimplePart (x : WithConv (coordinateHopfAlgebra k n →ₐ[k] K)) :
    (Point.semisimplePart k (coordinateHopfAlgebra k n) K x).ofConv.comp
        (conjugationInvariants k (coordinateHopfAlgebra k n)).val =
      x.ofConv.comp (conjugationInvariants k (coordinateHopfAlgebra k n)).val := by
  rcases eq_zero_or_neZero n with rfl | _
  · rw [eq_of_eq_zero (x := Point.semisimplePart _ _ _ x) (y := x)]
  rw [comp_val_eq_iff_charpoly_pointToGeneralLinear_eq,
    charpoly_pointToGeneralLinear_semisimplePart]

/-- **Every point of `Conj_{GLₙ}` over a perfect field is the image of a semisimple point.** -/
theorem exists_isSemisimplePoint_comp_val_eq
    (ψ : conjugationInvariants k (coordinateHopfAlgebra k n) →ₐ[k] K) :
    ∃ x : WithConv (coordinateHopfAlgebra k n →ₐ[k] K), IsSemisimplePoint x ∧
      x.ofConv.comp (conjugationInvariants k (coordinateHopfAlgebra k n)).val = ψ := by
  obtain ⟨y, rfl⟩ := exists_comp_val_eq ψ
  exact ⟨Point.semisimplePart k _ K y,
    isSemisimplePoint_semisimplePart y, comp_val_semisimplePart y⟩

/-- **`Conj_{GLₙ}(K)` is the set of semisimple conjugacy classes**, over a perfect field `K`:
sending the conjugacy class of a semisimple point of `GLₙ(K)` to its image in the conjugation
quotient is a bijection onto the `K`-points of `Conj_{GLₙ}`. The image of an arbitrary point is
the class of its semisimple part (`TauCeti.GeneralLinear.semisimpleConjClassesEquiv_symm_comp_val`).
-/
noncomputable def semisimpleConjClassesEquiv :
    {c : ConjClasses (WithConv (coordinateHopfAlgebra k n →ₐ[k] K)) //
        ∃ x, IsSemisimplePoint x ∧ ConjClasses.mk x = c} ≃
      (conjugationInvariants k (coordinateHopfAlgebra k n) →ₐ[k] K) where
  toFun c := c.property.choose.ofConv.comp (conjugationInvariants k (coordinateHopfAlgebra k n)).val
  invFun ψ := ⟨ConjClasses.mk (exists_isSemisimplePoint_comp_val_eq ψ).choose,
    _, (exists_isSemisimplePoint_comp_val_eq ψ).choose_spec.left, rfl⟩
  left_inv c := by
    obtain ⟨hx, hc⟩ := c.property.choose_spec
    obtain ⟨hy, hψ⟩ := Exists.choose_spec (exists_isSemisimplePoint_comp_val_eq
      (c.property.choose.ofConv.comp (conjugationInvariants k (coordinateHopfAlgebra k n)).val))
    refine Subtype.ext (hc ▸ ConjClasses.mk_eq_mk_iff_isConj.mpr ?_)
    exact (isConj_iff_comp_val_eq_of_isSemisimplePoint hy hx).mpr hψ
  right_inv ψ := by
    obtain ⟨hx, hψ⟩ := (exists_isSemisimplePoint_comp_val_eq ψ).choose_spec
    let c : {c : ConjClasses (WithConv (coordinateHopfAlgebra k n →ₐ[k] K)) //
        ∃ y, IsSemisimplePoint y ∧ ConjClasses.mk y = c} := ⟨ConjClasses.mk _, _, hx, rfl⟩
    obtain ⟨hy, hc⟩ := c.property.choose_spec
    exact (comp_val_eq_of_mk_eq hy hx hc).trans hψ

/-- The class of a semisimple point is sent to its image in `Conj_{GLₙ}`. -/
@[simp]
theorem semisimpleConjClassesEquiv_mk (x : WithConv (coordinateHopfAlgebra k n →ₐ[k] K))
    (hx : IsSemisimplePoint x) :
    semisimpleConjClassesEquiv ⟨ConjClasses.mk x, x, hx, rfl⟩ =
      x.ofConv.comp (conjugationInvariants k (coordinateHopfAlgebra k n)).val := by
  let c : {c : ConjClasses (WithConv (coordinateHopfAlgebra k n →ₐ[k] K)) //
      ∃ y, IsSemisimplePoint y ∧ ConjClasses.mk y = c} := ⟨ConjClasses.mk x, x, hx, rfl⟩
  obtain ⟨hy, hc⟩ := c.property.choose_spec
  rw [semisimpleConjClassesEquiv, Equiv.coe_fn_mk]
  exact comp_val_eq_of_mk_eq hy hx hc

/-- **The image of a point in `Conj_{GLₙ}` is the class of its semisimple part.** -/
@[simp]
theorem semisimpleConjClassesEquiv_symm_comp_val
    (x : WithConv (coordinateHopfAlgebra k n →ₐ[k] K)) :
    semisimpleConjClassesEquiv.symm
        (x.ofConv.comp (conjugationInvariants k (coordinateHopfAlgebra k n)).val) =
      ⟨ConjClasses.mk (Point.semisimplePart k _ K x), Point.semisimplePart k _ K x,
        isSemisimplePoint_semisimplePart x, rfl⟩ := by
  rw [Equiv.symm_apply_eq, semisimpleConjClassesEquiv_mk _ (isSemisimplePoint_semisimplePart x),
    comp_val_semisimplePart]

end PerfectField

end TauCeti.GeneralLinear
