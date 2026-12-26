/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.Oper.Basic
public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.Tangent.SpecialLinear
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Gauge.Groupoid
public import Mathlib.RingTheory.LaurentSeries

/-!
# Lifting `PGL₂`-opers to `SL₂`

Let `D` be a derivation of a commutative ring `B` in which `2` is invertible, and write `u'` for
`D u`. The `PGL₂`-oper in canonical form `D + [[0, q], [1, 0]]` on the trivial torsor has, for every
unit `u` of `B`, the lift

`D + [[-u' / (2 u), u q], [u⁻¹, u' / (2 u)]]`

to a connection on the trivial `SL₂`-torsor: its image in `PGL₂` is carried to the oper by the
class of the matrix `diag(u⁻¹, 1)`. For `u = 1` this is the lift given by the same matrix.
A lift here is an object of the homotopy fibre of the change-of-group functor
`Derivation.GaugeGroupoid.mapDomain` for the central isogeny `SL₂ → PGL₂`, that is, a connection on
the trivial `SL₂`-torsor together with a gauge transformation from its image to the given oper.

The lifts attached to `u` and `v` are isomorphic exactly when `u / v` is a square, since a class of
invertible matrices lifts to `SL₂` exactly when its determinant is a square. Over a local ring every
lift is isomorphic to one of these. So the isomorphism classes of lifts are the units modulo
squares.

* If every unit of the local ring `B` is a square, the lift is unique up to isomorphism.
* On the punctured disc the lift need not be unique. For Laurent series `B = k⸨X⸩` over a domain,
  the coordinate `X` has odd order, so it is not a square, and the lift attached to it,
  `D + [[-1 / (2 X), X q], [X⁻¹, 1 / (2 X)]]` for `D = d/dX`, is not isomorphic to
  `D + [[0, q], [1, 0]]`.

## Main declarations

* `TauCeti.SpecialLinear.operLift`: the lift attached to a unit.
* `TauCeti.SpecialLinear.isIsomorphic_operLift_iff`: when two of these lifts are isomorphic.
* `TauCeti.SpecialLinear.exists_isIsomorphic_operLift`: over a local ring, every lift is of this
  form up to isomorphism.
* `TauCeti.SpecialLinear.isIsomorphic_of_forall_isSquare`: uniqueness of the lift when all units are
  squares.
* `TauCeti.SpecialLinear.not_isIsomorphic_operLift_one_of_odd_order`: non-isomorphic lifts over
  Laurent series.

## References

* E. Frenkel and D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, [arXiv:math/0508382](https://arxiv.org/abs/math/0508382), §1.
* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Studies in Advanced
  Mathematics 103 (2007), §4.2.
-/

public section

open CategoryTheory Matrix WithConv Derivation

namespace TauCeti.SpecialLinear

open ProjectiveGeneralLinear (pointOfMatrix tangentOfMatrix operTangent)

universe u v

variable {R : Type u} [CommRing R] {B : Type v} [CommRing B] [Algebra R B]
  [Invertible (2 : B)] (D : Derivation R B B)

/-- The differential of `SL₂ → PGL₂` is bijective when `2` is invertible. -/
private theorem derivationComp_conjugationMap_two_bijective :
    Function.Bijective (derivationComp (B := B) (conjugationMap 2 R).hom) :=
  derivationComp_conjugationMap_bijective 2 (by exact_mod_cast isUnit_of_invertible (2 : B))

/-- The trace-zero connection matrix `[[-u' / (2u), u q], [u⁻¹, u' / (2u)]]` of a lift to `SL₂` of
the `PGL₂`-oper `D + [[0, q], [1, 0]]`, for a unit `u`. For `u = 1` it is `[[0, q], [1, 0]]`. -/
noncomputable def operLiftMatrix (u : Bˣ) (q : B) : LieAlgebra.SpecialLinear.sl (Fin 2) B :=
  ⟨!![-(⅟(2 : B) * D.logDeriv (.ofMul u)), u * q; ↑u⁻¹, ⅟(2 : B) * D.logDeriv (.ofMul u)], by
    rw [LieAlgebra.SpecialLinear.mem_sl_iff, trace_fin_two_of, neg_add_cancel]⟩

@[simp]
theorem coe_operLiftMatrix (u : Bˣ) (q : B) :
    (operLiftMatrix D u q : Matrix (Fin 2) (Fin 2) B) =
      !![-(⅟(2 : B) * D.logDeriv (.ofMul u)), u * q; ↑u⁻¹, ⅟(2 : B) * D.logDeriv (.ofMul u)] :=
  (rfl)

variable (R) in
/-- **The lift to `SL₂` of the `PGL₂`-oper `D + [[0, q], [1, 0]]` attached to a unit `u`**: the
connection `D + [[-u' / (2u), u q], [u⁻¹, u' / (2u)]]`, together with the gauge transformation of
`PGL₂` given by `diag(u⁻¹, 1)`. -/
noncomputable def operLift (u : Bˣ) (q : B) :
    CostructuredArrow (GaugeGroupoid.mapDomain D (conjugationMap 2 R).hom)
      (GaugeGroupoid.objEquiv D (operTangent R q)) :=
  GaugeGroupoid.mapDomainFiberMk ((tangentLieEquivSl 2).symm (operLiftMatrix D u q))
    (pointOfMatrix 2 (GL2Borel.mk u⁻¹ 1 0)) <| by
      rw [derivationComp_conjugationMap, LieEquiv.apply_symm_apply,
        ProjectiveGeneralLinear.pointGauge_pointOfMatrix_tangentOfMatrix,
        ProjectiveGeneralLinear.tangentOfMatrix_matrixGauge_GL2Borel_mk_eq_operTangent_iff,
        coe_operLiftMatrix]
      simp [← add_mul, ← mul_assoc]

@[simp]
theorem operLift_left (u : Bˣ) (q : B) :
    (operLift R D u q).left =
      GaugeGroupoid.objEquiv D ((tangentLieEquivSl 2).symm (operLiftMatrix D u q)) :=
  GaugeGroupoid.mapDomainFiberMk_left _ _ _

@[simp]
theorem gauge_operLift_hom (u : Bˣ) (q : B) :
    GaugeGroupoid.gauge (operLift R D u q).hom = pointOfMatrix 2 (GL2Borel.mk u⁻¹ 1 0) :=
  GaugeGroupoid.gauge_mapDomainFiberMk_hom _ _ _

/-- The image in `PGL₂` of the connection of a lift `TauCeti.SpecialLinear.operLift` is an oper for
the same Borel subgroup. -/
theorem isOper_derivationComp_operLiftMatrix (u : Bˣ) (q : B) :
    ProjectiveGeneralLinear.IsOper (derivationComp (B := B) (conjugationMap 2 R).hom
      ((tangentLieEquivSl 2).symm (operLiftMatrix D u q))) := by
  rw [derivationComp_conjugationMap, LieEquiv.apply_symm_apply,
    ProjectiveGeneralLinear.isOper_tangentOfMatrix_two_iff, coe_operLiftMatrix]
  exact u⁻¹.isUnit

/-- **Two lifts are isomorphic exactly when their units differ by a square.** -/
theorem isIsomorphic_operLift_iff {u v : Bˣ} {q : B} :
    IsIsomorphic (operLift R D u q) (operLift R D v q) ↔ IsSquare (u * v⁻¹) := by
  rw [GaugeGroupoid.isIsomorphic_mapDomainFiber_iff
      (derivationComp_conjugationMap_two_bijective (R := R)).injective,
    QuotientGroup.eq, gauge_operLift_hom, gauge_operLift_hom, ← map_inv, ← map_mul,
    pointOfMatrix_mem_range_mapDomain_conjugationMap_iff, isSquare_iff_exists_sq]
  simp [GL2Borel.det_mk, eq_comm]

/-- **Every lift of a `PGL₂`-oper to `SL₂` is one of the lifts attached to units**, up to
isomorphism, over a local ring. So the isomorphism classes of lifts are the units modulo
squares. -/
theorem exists_isIsomorphic_operLift [IsLocalRing B] {q : B}
    (a : CostructuredArrow (GaugeGroupoid.mapDomain D (conjugationMap 2 R).hom)
      (GaugeGroupoid.objEquiv D (operTangent R q))) :
    ∃ u : Bˣ, IsIsomorphic a (operLift R D u q) := by
  obtain ⟨g, hg⟩ := ProjectiveGeneralLinear.pointOfMatrix_surjective 2 (GaugeGroupoid.gauge a.hom)
  refine ⟨(GeneralLinearGroup.det g)⁻¹, ?_⟩
  rw [GaugeGroupoid.isIsomorphic_mapDomainFiber_iff
      (derivationComp_conjugationMap_two_bijective (R := R)).injective,
    QuotientGroup.eq, gauge_operLift_hom, ← hg, ← map_inv, ← map_mul,
    pointOfMatrix_mem_range_mapDomain_conjugationMap_iff]
  exact ⟨1, by simp [GL2Borel.det_mk]⟩

variable {D} in
/-- **Uniqueness of the lift**: over a local ring all of whose units are squares, any two lifts of a
`PGL₂`-oper in canonical form to `SL₂` are isomorphic. -/
theorem isIsomorphic_of_forall_isSquare [IsLocalRing B] (hB : ∀ u : Bˣ, IsSquare u) {q : B}
    (a a' : CostructuredArrow (GaugeGroupoid.mapDomain D (conjugationMap 2 R).hom)
      (GaugeGroupoid.objEquiv D (operTangent R q))) : IsIsomorphic a a' := by
  obtain ⟨u, ⟨hu⟩⟩ := exists_isIsomorphic_operLift D a
  obtain ⟨v, ⟨hv⟩⟩ := exists_isIsomorphic_operLift D a'
  obtain ⟨h⟩ := (isIsomorphic_operLift_iff (R := R) D (q := q)).mpr (hB (u * v⁻¹))
  exact ⟨hu ≪≫ h ≪≫ hv.symm⟩

section LaurentSeries

open scoped LaurentSeries

/-- **A `PGL₂`-oper over a punctured disc has two non-isomorphic lifts to `SL₂`.** Over the Laurent
series over a domain, a unit of odd order, such as the coordinate, is not a square, so its lift is
not isomorphic to the lift `D + [[0, q], [1, 0]]` attached to `1`. -/
theorem not_isIsomorphic_operLift_one_of_odd_order {k : Type v} [CommRing k] [IsDomain k]
    [Algebra R k⸨X⸩] [Invertible (2 : k⸨X⸩)] (D : Derivation R k⸨X⸩ k⸨X⸩) {u : k⸨X⸩ˣ}
    (hu : Odd (u : k⸨X⸩).order) (q : k⸨X⸩) :
    ¬ IsIsomorphic (operLift R D u q) (operLift R D 1 q) := by
  rw [isIsomorphic_operLift_iff, inv_one, mul_one]
  rintro ⟨r, rfl⟩
  rw [Units.val_mul, HahnSeries.order_mul r.ne_zero r.ne_zero] at hu
  exact Int.not_odd_iff_even.mpr ⟨_, rfl⟩ hu

end LaurentSeries

end TauCeti.SpecialLinear
