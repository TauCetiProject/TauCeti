/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Isomonodromy
public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.Oper.Scalar
import TauCeti.Algebra.AlgebraicGroup.LoopGroup.RegularConnection
import TauCeti.RingTheory.HahnSeries.PowerSeries

/-!
# The isomonodromy groupoid of `PGL₂`-opers

Let `B` be a commutative ring with a derivation `D`. A `PGL₂`-oper in canonical form is a connection
`D + [[0, q], [1, 0]]` on the trivial torsor, given by its coordinate `q ∈ B`. The **isomonodromy
groupoid** of `PGL₂`-opers in canonical form
(`TauCeti.ProjectiveGeneralLinear.OperTangentIsomonodromyGroupoid`) has the coordinates `q` as
objects, and its arrows `q ⟶ q'` are all points `g ∈ PGL₂(B)` carrying the connection with
coordinate `q` to that with coordinate `q'`. It is `Isom_Op`, in the notation of Frenkel and
Gaitsgory, in the canonical coordinate.

* If `2` is invertible in `B`, using the canonical coordinate loses nothing: the groupoid is
  equivalent to the isomonodromy groupoid of all opers on the trivial torsor, in the sense of
  `TauCeti.ProjectiveGeneralLinear.IsOper`
  (`TauCeti.ProjectiveGeneralLinear.coordinateOperEquivalence`). This predicate agrees with
  `Derivation.IsOper`, which is stated for a general group, by
  `TauCeti.ProjectiveGeneralLinear.derivationIsOper_iff_isOper`.
* It is not the groupoid of opers and oper isomorphisms: if `2` is not a zero divisor in `B`, the
  arrows given by upper triangular matrices are the identities
  (`TauCeti.ProjectiveGeneralLinear.gauge_mem_map_GL2Borel_iff`), but over the punctured formal disc
  over a `ℚ`-algebra `R` any two opers without a pole are isomorphic, and the automorphism group of
  each of them is isomorphic to `PGL₂(R)`. For the coordinates `0` and `1` an explicit isomorphism
  is in
  `TauCeti.ProjectiveGeneralLinear.pointGauge_operGaugeZeroOne`.
* Over a field `K` in which `2` is invertible, with a nonzero derivation, every connection on the
  trivial torsor is gauge equivalent to one in canonical form. So the isomonodromy groupoid is
  equivalent to the gauge groupoid of all connections on the trivial torsor
  (`TauCeti.ProjectiveGeneralLinear.operGaugeEquivalence`), in particular for `K⸨t⸩` with `d/dt`
  (`TauCeti.ProjectiveGeneralLinear.laurentOperGaugeEquivalence`). The equivalence is not bijective
  on objects: a quasi-inverse chooses an oper structure on every connection. The analogue
  for `PGLₙ`, in characteristic zero, is
  `TauCeti.ProjectiveGeneralLinear.operIsomonodromyGaugeEquivalence`, and the existence statement
  for vector bundles of any rank is `TauCeti.exists_isOperFlag`.

Coherent families over the isomonodromy groupoid therefore descend to the gauge groupoid, by
`TauCeti.EquivariantGroupoidLift.pullback` along the inverse of the last equivalence.

## Main definitions

* `TauCeti.ProjectiveGeneralLinear.OperTangentIsomonodromyGroupoid D`: the isomonodromy groupoid of
  `PGL₂`-opers in canonical form.
* `TauCeti.ProjectiveGeneralLinear.coordinateOperEquivalence D`: its equivalence with that of all
  opers on the trivial torsor, in the sense of `TauCeti.ProjectiveGeneralLinear.IsOper`.
* `TauCeti.ProjectiveGeneralLinear.operGaugeEquivalence`: its equivalence with the gauge groupoid,
  over a field in which `2` is invertible, with a nonzero derivation.
* `TauCeti.ProjectiveGeneralLinear.operTangentIsomonodromyGroupoidFunctor k`: the isomonodromy
  groupoids on the punctured formal disc, as a functor of the coefficient algebra.
* `TauCeti.ProjectiveGeneralLinear.operTangentIsomonodromyGroupoidToGauge k`: the comparison of this
  functor with the gauge groupoid functor.

## Main results

* `TauCeti.ProjectiveGeneralLinear.isIsomorphic_objEquiv_ofPowerSeries`: opers without a pole are
  isomorphic in the isomonodromy groupoid.
* `TauCeti.ProjectiveGeneralLinear.nonempty_mulEquiv_aut_ofPowerSeries`: their automorphisms.

## References

* E. Frenkel and D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, [arXiv:math/0508382](https://arxiv.org/abs/math/0508382), §4.1.
* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §10.1 and §10.3, where categories attached to two opers with isomorphic connections are compared.
* E. Frenkel and X. Zhu, *Any flat bundle on a punctured disc has an oper structure*,
  [arXiv:0811.3186](https://arxiv.org/abs/0811.3186), for the existence of oper structures for a
  general reductive group.
-/

public section

open CategoryTheory Derivation Matrix WithConv
open scoped LaurentSeries PowerSeries

namespace TauCeti.ProjectiveGeneralLinear

universe u v

section Coordinate

variable {R : Type u} [CommRing R] {B : Type v} [CommRing B] [Algebra R B]
  (D : Derivation R B B)

/-- **The isomonodromy groupoid of `PGL₂`-opers** in canonical form: its objects are the coordinates
`q ∈ B` of the connections `D + [[0, q], [1, 0]]`, and its arrows are all gauge transformations in
`PGL₂(B)` between them, upper triangular or not. -/
abbrev OperTangentIsomonodromyGroupoid : Type _ := D.IsomonodromyGroupoid (operTangent R (B := B))

variable {D} in
/-- **The arrows preserving the reductions to the Borel subgroup are the identities**, if `2` is not
a zero divisor: an arrow between opers in canonical form is given by an upper triangular matrix
exactly when it is an identity. -/
theorem gauge_mem_map_GL2Borel_iff (h2 : IsLeftRegular (2 : B))
    {a b : OperTangentIsomonodromyGroupoid D} (f : a ⟶ b) :
    IsomonodromyGroupoid.gauge f ∈ (GL2Borel B).map (pointOfMatrix (R := R) 2) ↔
      ∃ h : a = b, f = eqToHom h := by
  refine ⟨?_, ?_⟩
  · rintro ⟨g, hg, h⟩
    have hf := IsomonodromyGroupoid.pointGauge_gauge f
    rw [← h, pointGauge_operTangent_eq_iff D h2 hg] at hf
    refine ⟨(IsomonodromyGroupoid.objEquiv D _).symm.injective hf.2, ?_⟩
    ext1
    rw [IsomonodromyGroupoid.gauge_eqToHom, ← h, hf.1]
  · rintro ⟨rfl, rfl⟩
    rw [IsomonodromyGroupoid.gauge_eqToHom]
    exact one_mem _

variable {D} in
/-- **The target of an arrow between opers is determined by its source and its gauge
transformation.** -/
theorem eq_of_gauge_eq {p p₁ p₂ : B}
    {g₁ : IsomonodromyGroupoid.objEquiv D (operTangent R) p ⟶
      IsomonodromyGroupoid.objEquiv D (operTangent R) p₁}
    {g₂ : IsomonodromyGroupoid.objEquiv D (operTangent R) p ⟶
      IsomonodromyGroupoid.objEquiv D (operTangent R) p₂}
    (h : IsomonodromyGroupoid.gauge g₁ = IsomonodromyGroupoid.gauge g₂) : p₁ = p₂ := by
  have h₁ := IsomonodromyGroupoid.pointGauge_gauge g₁
  rw [h, IsomonodromyGroupoid.pointGauge_gauge, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    at h₁
  exact (operTangent_inj.1 h₁).symm

/-- **The canonical coordinate gives all opers.** If `2` is invertible in `B`, the isomonodromy
groupoid of opers in canonical form is equivalent to that of all `PGL₂`-opers on the trivial
torsor, in the sense of `TauCeti.ProjectiveGeneralLinear.IsOper`. -/
noncomputable def coordinateOperEquivalence [Invertible (2 : B)] :
    OperTangentIsomonodromyGroupoid D ≌ D.IsomonodromyGroupoid
      (Subtype.val : {d : Derivation R (coordinateHopfAlgebra 2 R)
        (Bialgebra.CounitAlgebra R (coordinateHopfAlgebra 2 R) B) // IsOper d} → _) :=
  let F := IsomonodromyGroupoid.reindex D
    (c := (Subtype.val : {d : Derivation R (coordinateHopfAlgebra 2 R)
        (Bialgebra.CounitAlgebra R (coordinateHopfAlgebra 2 R) B) // IsOper d} → _))
    (c' := operTangent R (B := B))
    (fun q ↦ ⟨operTangent R q, isOper_operTangent q⟩) fun _ ↦ rfl
  haveI : F.EssSurj := (IsomonodromyGroupoid.essSurj_reindex_iff _ _).mpr fun d ↦ by
    obtain ⟨q, ⟨g, -, hg⟩, -⟩ := d.property.existsUnique_operTangent D
    exact ⟨q, (pointOfMatrix 2 g)⁻¹,
      (congrArg _ hg.symm).trans (D.pointGauge_inv_pointGauge _ _)⟩
  haveI : F.IsEquivalence := {}
  F.asEquivalence

/-- The equivalence sends a coordinate `q` to the oper `D + [[0, q], [1, 0]]`. -/
@[simp]
theorem coordinateOperEquivalence_functor_obj_objEquiv [Invertible (2 : B)] (q : B) :
    (coordinateOperEquivalence D).functor.obj
        (IsomonodromyGroupoid.objEquiv D (operTangent R) q) =
      IsomonodromyGroupoid.objEquiv D Subtype.val ⟨operTangent R q, isOper_operTangent q⟩ :=
  IsomonodromyGroupoid.reindex_obj_objEquiv _ _ q

/-- The equivalence does not change the gauge transformations. -/
@[simp]
theorem gauge_coordinateOperEquivalence_functor_map [Invertible (2 : B)]
    {a b : OperTangentIsomonodromyGroupoid D} (f : a ⟶ b) :
    IsomonodromyGroupoid.gauge ((coordinateOperEquivalence D).functor.map f) =
      IsomonodromyGroupoid.gauge f :=
  IsomonodromyGroupoid.gauge_reindex_map _ _ f

end Coordinate

/-! ### The comparison with all connections -/

section Field

variable {R : Type u} [CommRing R] {K : Type v} [Field K] [Algebra R K] [Invertible (2 : K)]
  {D : Derivation R K K}

/-- **The isomonodromy groupoid of `PGL₂`-opers is equivalent to the gauge groupoid** of all
connections on the trivial `PGL₂`-torsor, over a field in which `2` is invertible, with a nonzero
derivation. The functor is the comparison functor, sending `q` to `D + [[0, q], [1, 0]]`. -/
noncomputable def operGaugeEquivalence (hD : D ≠ 0) :
    OperTangentIsomonodromyGroupoid D ≌ D.GaugeGroupoid (coordinateHopfAlgebra 2 R) :=
  haveI := IsomonodromyGroupoid.essSurj_toGaugeGroupoid_iff.mpr
    (exists_pointGauge_operTangent_eq hD)
  haveI : (IsomonodromyGroupoid.toGaugeGroupoid D (operTangent R (B := K))).IsEquivalence := {}
  (IsomonodromyGroupoid.toGaugeGroupoid D (operTangent R (B := K))).asEquivalence

/-- The equivalence with the gauge groupoid is the comparison functor. -/
@[simp]
theorem operGaugeEquivalence_functor (hD : D ≠ 0) :
    (operGaugeEquivalence hD).functor = IsomonodromyGroupoid.toGaugeGroupoid D (operTangent R) :=
  (rfl)

end Field

/-! ### The punctured formal disc -/

section Laurent

-- The coefficientwise algebra structure on Laurent series, as in `CommAlgCat.laurentSeries`.
attribute [local instance 1100] HahnSeries.instAlgebra

/-- **The isomonodromy groupoids of `PGL₂`-opers** in canonical form on the punctured formal disc,
as a functor from commutative `k`-algebras to groupoids: the objects over `S` are the Laurent series
`q ∈ S⸨t⸩`, and the arrows are loops in `PGL₂(S⸨t⸩)`. The comparison with the gauge groupoid is
`TauCeti.ProjectiveGeneralLinear.operTangentIsomonodromyGroupoidToGauge`. -/
@[expose] noncomputable def operTangentIsomonodromyGroupoidFunctor (k : Type u) [CommRing k] :
    CommAlgCat.{max u v} k ⥤ Grpd.{max u v, max u v} :=
  HopfAlgebra.isomonodromyGroupoidFunctor (F := CommAlgCat.laurentSeries k ⋙ forget _)
    (fun S (q : S⸨X⸩) ↦ operTangent k q) fun _ _ ↦ mapValue_operTangent _ _

/-- Over `S` the functor takes the value the isomonodromy groupoid of opers in canonical form over
`S⸨t⸩`. -/
theorem operTangentIsomonodromyGroupoidFunctor_obj (k : Type u) [CommRing k]
    (S : CommAlgCat.{max u v} k) :
    (operTangentIsomonodromyGroupoidFunctor.{u, v} k).obj S =
      Grpd.of (OperTangentIsomonodromyGroupoid (relativeLaurentSeriesDerivation k S)) :=
  (rfl)

/-- Base change along `f : S ⟶ S'` applies `f` to the coefficients of the coordinate `q`. -/
@[simp]
theorem operTangentIsomonodromyGroupoidFunctor_map_obj_objEquiv {k : Type u} [CommRing k]
    {S S' : CommAlgCat.{max u v} k} (f : S ⟶ S') (q : S⸨X⸩) :
    ((operTangentIsomonodromyGroupoidFunctor.{u, v} k).map f).obj
        (IsomonodromyGroupoid.objEquiv (relativeLaurentSeriesDerivation k S) (operTangent k) q) =
      IsomonodromyGroupoid.objEquiv (relativeLaurentSeriesDerivation k S') (operTangent k)
        (HahnSeries.mapAlgHom f.hom q) :=
  HopfAlgebra.isomonodromyGroupoidFunctor_map_obj_objEquiv
    (F := CommAlgCat.laurentSeries k ⋙ forget _) _
    (fun _ _ ↦ mapValue_operTangent _ _) f q

/-- Base change along `f : S ⟶ S'` acts on gauge transformations as the loop group functor. -/
@[simp]
theorem gauge_operTangentIsomonodromyGroupoidFunctor_map {k : Type u} [CommRing k]
    {S S' : CommAlgCat.{max u v} k} (f : S ⟶ S')
    {a b : (operTangentIsomonodromyGroupoidFunctor.{u, v} k).obj S} (g : a ⟶ b) :
    IsomonodromyGroupoid.gauge (((operTangentIsomonodromyGroupoidFunctor.{u, v} k).map f).map g) =
      (HopfAlgebra.loopGroup k (coordinateHopfAlgebra 2 k)).map f (IsomonodromyGroupoid.gauge g) :=
  HopfAlgebra.gauge_isomonodromyGroupoidFunctor_map
    (F := CommAlgCat.laurentSeries k ⋙ forget _) _
    (fun _ _ ↦ mapValue_operTangent _ _) f g

/-- **The comparison of the isomonodromy groupoids of `PGL₂`-opers** in canonical form with the
gauge groupoids on the punctured formal disc, natural in the coefficient algebra: it sends a
coordinate `q` to the connection `d + [[0, q], [1, 0]] dt`. -/
noncomputable def operTangentIsomonodromyGroupoidToGauge (k : Type u) [CommRing k] :
    operTangentIsomonodromyGroupoidFunctor.{u, v} k ⟶
      HopfAlgebra.gaugeGroupoidFunctor k (coordinateHopfAlgebra 2 k) :=
  HopfAlgebra.isomonodromyGroupoidToGauge (F := CommAlgCat.laurentSeries k ⋙ forget _) _
    fun _ _ ↦ mapValue_operTangent _ _

/-- Over `S` the comparison is the fully faithful functor
`Derivation.IsomonodromyGroupoid.toGaugeGroupoid`. -/
theorem operTangentIsomonodromyGroupoidToGauge_app (k : Type u) [CommRing k]
    (S : CommAlgCat.{max u v} k) :
    (operTangentIsomonodromyGroupoidToGauge.{u, v} k).app S =
      IsomonodromyGroupoid.toGaugeGroupoid (relativeLaurentSeriesDerivation k S)
        (operTangent k) :=
  HopfAlgebra.isomonodromyGroupoidToGauge_app (F := CommAlgCat.laurentSeries k ⋙ forget _) _
    (fun _ _ ↦ mapValue_operTangent _ _) S

/-- The comparison sends a coordinate `q` to the connection `d + [[0, q], [1, 0]] dt`. -/
@[simp]
theorem operTangentIsomonodromyGroupoidToGauge_app_obj_objEquiv {k : Type u} [CommRing k]
    (S : CommAlgCat.{max u v} k) (q : S⸨X⸩) :
    ((operTangentIsomonodromyGroupoidToGauge.{u, v} k).app S).obj
        (IsomonodromyGroupoid.objEquiv (relativeLaurentSeriesDerivation k S) (operTangent k) q) =
      GaugeGroupoid.objEquiv (relativeLaurentSeriesDerivation k S) (operTangent k q) :=
  HopfAlgebra.isomonodromyGroupoidToGauge_app_obj_objEquiv
    (F := CommAlgCat.laurentSeries k ⋙ forget _) _
    (fun _ _ ↦ mapValue_operTangent _ _) S q

/-- The comparison does not change the gauge transformations. -/
@[simp]
theorem gauge_operTangentIsomonodromyGroupoidToGauge_app_map {k : Type u} [CommRing k]
    (S : CommAlgCat.{max u v} k)
    {a b : (operTangentIsomonodromyGroupoidFunctor.{u, v} k).obj S} (g : a ⟶ b) :
    GaugeGroupoid.gauge (((operTangentIsomonodromyGroupoidToGauge.{u, v} k).app S).map g) =
      IsomonodromyGroupoid.gauge g :=
  HopfAlgebra.gauge_isomonodromyGroupoidToGauge_app_map
    (F := CommAlgCat.laurentSeries k ⋙ forget _) _
    (fun _ _ ↦ mapValue_operTangent _ _) S g

/-- **The rank-one comparison on the punctured formal disc** over a field `K` in which `2` is
invertible: the isomonodromy groupoid of `PGL₂`-opers over `K⸨t⸩` is equivalent to the gauge
groupoid of all connections on the trivial `PGL₂`-torsor. -/
noncomputable def laurentOperGaugeEquivalence (k : Type u) [CommRing k] (K : Type v) [Field K]
    [Algebra k K] [Invertible (2 : K)] :
    OperTangentIsomonodromyGroupoid (relativeLaurentSeriesDerivation k K) ≌
      (relativeLaurentSeriesDerivation k K).GaugeGroupoid (coordinateHopfAlgebra 2 k) :=
  operGaugeEquivalence fun h ↦ by simpa using congr($h (HahnSeries.single 1 1))

/-- The rank-one comparison is given by the comparison functor. -/
@[simp]
theorem laurentOperGaugeEquivalence_functor (k : Type u) [CommRing k] (K : Type v) [Field K]
    [Algebra k K] [Invertible (2 : K)] :
    (laurentOperGaugeEquivalence k K).functor =
      IsomonodromyGroupoid.toGaugeGroupoid (relativeLaurentSeriesDerivation k K)
        (operTangent k) :=
  operGaugeEquivalence_functor _

variable {k : Type u} [CommRing k] {R : Type v} [CommRing R] [Algebra k R] [Algebra ℚ R]

/-- **Opers without a pole are isomorphic in the isomonodromy groupoid**, over a `ℚ`-algebra: for
power series `q` and `q'`, some loop in `PGL₂(R⸨t⸩)` carries the connection of the oper with
coordinate `q` to that of the oper with coordinate `q'`. By
`TauCeti.ProjectiveGeneralLinear.gauge_mem_map_GL2Borel_iff` it is not upper triangular if
`q ≠ q'`. -/
theorem isIsomorphic_objEquiv_ofPowerSeries (q q' : R⟦X⟧) :
    IsIsomorphic
      (IsomonodromyGroupoid.objEquiv (relativeLaurentSeriesDerivation k R) (operTangent k)
        (q : R⸨X⸩))
      (IsomonodromyGroupoid.objEquiv (relativeLaurentSeriesDerivation k R) (operTangent k)
        (q' : R⸨X⸩)) := by
  have h := HopfAlgebra.isIsomorphic_objEquiv_mapValue_ofPowerSeriesAlg (operTangent k q)
    (operTangent k q')
  rw [mapValue_operTangent, mapValue_operTangent, HahnSeries.coe_ofPowerSeriesAlg] at h
  exact IsomonodromyGroupoid.isIsomorphic_objEquiv_iff.mpr
    (GaugeGroupoid.isIsomorphic_objEquiv_iff.mp h)

/-- **The automorphisms of an oper without a pole** in the isomonodromy groupoid on the punctured
disc over a `ℚ`-algebra `R` form a group isomorphic to `PGL₂(R)`: they are those of its connection,
which extends to the disc
(`TauCeti.HopfAlgebra.nonempty_mulEquiv_aut_mapValue_ofPowerSeriesAlg`). -/
theorem nonempty_mulEquiv_aut_ofPowerSeries (q : R⟦X⟧) :
    Nonempty (WithConv (coordinateHopfAlgebra 2 k →ₐ[k] R) ≃*
      Aut (IsomonodromyGroupoid.objEquiv (relativeLaurentSeriesDerivation k R) (operTangent k)
        (q : R⸨X⸩))) := by
  have h := HopfAlgebra.nonempty_mulEquiv_aut_mapValue_ofPowerSeriesAlg (operTangent k q)
  rw [mapValue_operTangent, HahnSeries.coe_ofPowerSeriesAlg] at h
  exact h.map fun e ↦ (e.trans (GaugeGroupoid.stabilizerMulEquivAut _ _).symm).trans
    (IsomonodromyGroupoid.stabilizerMulEquivAut _ (operTangent k) (q : R⸨X⸩))

end Laurent

end TauCeti.ProjectiveGeneralLinear
