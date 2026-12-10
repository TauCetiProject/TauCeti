/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Parabolic.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Quotient
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Borel.Basic
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.StandardComodule
import TauCeti.Algebra.AlgebraicGroup.Parabolic.ProjectiveOrbit
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Transitive
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Smooth
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.UpperTriangular.Borel

/-!
# `SL₂/B` is the projective line

Let `B` be the upper-triangular closed subgroup scheme of `SL₂`, cut out by
`SpecialLinear.Borel.definingHopfIdeal`, and let `SL₂` act on `k²` by its standard
representation. The line through the first basis vector `e₀` has stabilizer `B`, and its orbit
is the whole projective line `ℙ(k²)`. This file proves that the homogeneous quotient `SL₂/B` is
the projective line, as fppf sheaves, and derives the characterization of parabolic subgroups of
`SL₂` by properness of their homogeneous quotients.

**Cosets.** Over every commutative ring `R` and every `R`-algebra `A`, two `A`-points of `SL₂` lie
in the same left coset of `B` exactly when their first columns differ by a unit of `A`
(`SL2Borel.inv_mul_mem_iff_exists_col_zero_eq_smul`). In terms of the representation, their
matrix coefficients at `e₀` differ by one common unit. This is the coset criterion under which a
projective orbit represents a homogeneous quotient, so over an algebraically closed field `SL₂/B`
is represented by the projective orbit scheme of the line `[e₀]`.

**The orbit.** Over a field, `SL₂` acts transitively on the nonzero vectors of `k²`, so the
orbit of `[e₀]` passes through every line. An orbit through every line is the whole projective
space (`Comodule.range_projectiveOrbitMap_eq_univ_of_forall_exists_span_eq`), and the orbit
scheme of `[e₀]` is the projective line itself. Hence `SL₂/B ≅ ℙ(k²)` and `SL₂/B` is proper.

**Parabolic subgroups.** Since `SL₂/B` is proper, the general reduction
`HopfIdeal.IsBorelOverAlgClosed.isProper_projectiveOrbitToSpec_iff_isParabolicOverAlgClosed`
applies: a smooth closed subgroup `H` of `SL₂` is parabolic exactly when `SL₂/H` is proper, and
without smoothness, `SL₂/H` is proper exactly when `H` contains a Borel subgroup.

## Main declarations

All declarations below are in the `TauCeti.SpecialLinear.Borel` namespace.

* `coset_eq_iff_exists_units_matrixCoefficient`: the matrix coefficients at `e₀` detect the left
  cosets of `B`.
* `fppfHomogeneousQuotientIsoProjectiveOrbitPoints`: `SL₂/B` is represented by the projective
  orbit scheme of `[e₀]`.
* `range_projectiveOrbitMap_single_zero`: the orbit of `[e₀]` is the whole projective line.
* `isProper_projectiveOrbitToSpec_single_zero`: the orbit scheme of `[e₀]` is proper.
* `fppfHomogeneousQuotientIsoProjectiveLine`: **`SL₂/B` is the projective line `ℙ(k²)`**, with
  `fppfHomogeneousQuotientProjection_comp_fppfHomogeneousQuotientIsoProjectiveLine_hom`
  describing it on cosets.
* `isProper_projectiveOrbitToSpec_iff_exists_le`: `SL₂/H` is proper exactly when `H` contains a
  Borel subgroup.
* `isProper_projectiveOrbitToSpec_iff_isParabolicOverAlgClosed`: for smooth `H`, `SL₂/H` is
  proper exactly when `H` is parabolic.

## References

* J. S. Milne, *Algebraic Groups* (2017), §7.e and Theorem 17.16.
* J. E. Humphreys, *Linear Algebraic Groups*, GTM 21, §21.3 and §28.3.
-/

public section

open CategoryTheory AlgebraicGeometry
open scoped MatrixGroups

namespace TauCeti.SpecialLinear.Borel

universe u

attribute [local instance] SpecialLinear.standardComodule

section CommRing

variable {R : Type u} [CommRing R]

/-- **The matrix coefficients at `e₀` detect the cosets of the Borel subgroup.** Over every
commutative ring and every algebra `A` over it, two `A`-points of `SL₂` lie in the same left coset
of the upper-triangular subgroup exactly when all their matrix coefficients at `e₀ = (1, 0)` in the
standard representation differ by one common unit of `A`. -/
theorem coset_eq_iff_exists_units_matrixCoefficient (A : Type u) [CommRing A] [Algebra R A]
    (g h : HopfAlgebra.points (R := R) (H := SpecialLinear.coordinateHopfAlgebra R 2)
      (CommAlgCat.of R A)) :
    (QuotientGroup.mk g : HopfAlgebra.points (R := R)
        (H := SpecialLinear.coordinateHopfAlgebra R 2) (CommAlgCat.of R A) ⧸
          CommHopfAlgCat.quotientPointsSubgroup (SpecialLinear.coordinateHopfAlgebra R 2)
            (definingHopfIdeal R) (CommAlgCat.of R A)) = QuotientGroup.mk h ↔
      ∃ c : Aˣ, ∀ φ : Module.Dual R (Fin 2 → R),
        h.ofConv (Comodule.matrixCoefficient (C := SpecialLinear.coordinateHopfAlgebra R 2) φ
            (Pi.single 0 1)) =
          c * g.ofConv (Comodule.matrixCoefficient
            (C := SpecialLinear.coordinateHopfAlgebra R 2) φ (Pi.single 0 1)) := by
  rw [QuotientGroup.eq, mem_definingPointsSubgroup_iff, map_mul, map_inv,
    SL2Borel.inv_mul_mem_iff_exists_col_zero_eq_smul]
  -- The points of `SL₂` with values in `CommAlgCat.of R A` are the algebra maps to `A`, at which
  -- the matrix coefficients at `e₀` are `φ` applied to the first columns.
  have hcoeff (a : HopfAlgebra.points (R := R) (H := SpecialLinear.coordinateHopfAlgebra R 2)
      (CommAlgCat.of R A)) (φ : Module.Dual R (Fin 2 → R)) :
      a.ofConv (Comodule.matrixCoefficient (C := SpecialLinear.coordinateHopfAlgebra R 2) φ
          (Pi.single 0 1)) =
        ∑ i, algebraMap R A (φ (Pi.single i 1)) *
          (SpecialLinear.pointsMulEquiv (R := R) (A := A) 2 a : Matrix (Fin 2) (Fin 2) A) i 0 :=
    SpecialLinear.ofConv_matrixCoefficient_single (A := A) a φ 0
  refine exists_congr fun c ↦ ⟨fun hc φ ↦ ?_, fun hc ↦ funext fun i ↦ ?_⟩
  · have hcol (i : Fin 2) :
        (SpecialLinear.pointsMulEquiv (R := R) (A := A) 2 h : Matrix (Fin 2) (Fin 2) A) i 0 =
          c * (SpecialLinear.pointsMulEquiv (R := R) (A := A) 2 g :
            Matrix (Fin 2) (Fin 2) A) i 0 := congrFun hc i
    rw [hcoeff, hcoeff]
    simp_rw [hcol, Finset.mul_sum, mul_left_comm (c : A)]
  · -- The coordinate functionals recover the entries of the first columns.
    have hi := hc (LinearMap.proj i)
    rw [hcoeff, hcoeff] at hi
    simpa [Pi.single_apply] using hi

end CommRing

section AlgClosed

variable (k : Type u) [Field k] [IsAlgClosed k]

omit [IsAlgClosed k] in
/-- The standard representation of `SL₂` over a field moves the line `[e₀]` to every line: every
nonzero vector of `k²` is the image of `e₀` under a rational point. -/
theorem exists_span_basePointsRepresentation_single_zero_eq {v : Fin 2 → k} (hv : v ≠ 0) :
    ∃ g : WithConv (SpecialLinear.coordinateHopfAlgebra k 2 →ₐ[k] k),
      k ∙ Comodule.basePointsRepresentation (Fin 2 → k) g (Pi.single 0 1) = k ∙ v := by
  obtain ⟨s, hs⟩ := SpecialLinear.exists_specialLinearGroup_mulVec k 2 le_rfl hv
    (Pi.single_ne_zero_iff.mpr one_ne_zero)
  refine ⟨(SpecialLinear.pointsMulEquiv (R := k) (A := k) 2).symm s, ?_⟩
  rw [SpecialLinear.basePointsRepresentation_eq_mulVec, MulEquiv.apply_symm_apply, hs]

/-- **`SL₂/B` is represented by the orbit of `[e₀]`.** Over an algebraically closed field, the
homogeneous quotient of `SL₂` by its upper-triangular subgroup is isomorphic, as an fppf sheaf, to
the sheaf of points of the projective orbit scheme of the line through `e₀ = (1, 0)`. -/
noncomputable def fppfHomogeneousQuotientIsoProjectiveOrbitPoints :
    CommHopfAlgCat.fppfHomogeneousQuotient (SpecialLinear.coordinateHopfAlgebra k 2)
        (definingHopfIdeal k) ≅
      Comodule.projectiveOrbitPointsSheaf (H := SpecialLinear.coordinateHopfAlgebra k 2)
        (Pi.single 0 1 : Fin 2 → k) (Module.isUnimodular_single k 0) :=
  Comodule.fppfHomogeneousQuotientIsoProjectiveOrbitPoints (definingHopfIdeal k)
    (Pi.single 0 1) (Module.isUnimodular_single k 0)
    fun A g h ↦ coset_eq_iff_exists_units_matrixCoefficient A g h

/-- **The orbit of `[e₀]` is the projective line.** The orbit of the line through `e₀ = (1, 0)`
under `SL₂` is the whole projective line `ℙ(k²)`, nonclosed points included. -/
theorem range_projectiveOrbitMap_single_zero :
    Set.range (Comodule.projectiveOrbitMap (H := SpecialLinear.coordinateHopfAlgebra k 2)
      (Pi.single 0 1 : Fin 2 → k) (Module.isUnimodular_single k 0)) = Set.univ :=
  Comodule.range_projectiveOrbitMap_eq_univ_of_forall_exists_span_eq _ _
    fun _ hv ↦ exists_span_basePointsRepresentation_single_zero_eq k hv

/-- **The orbit scheme of `[e₀]` is proper.** The projective orbit scheme of the line through
`e₀ = (1, 0)` under `SL₂` is proper over the base field. -/
instance isProper_projectiveOrbitToSpec_single_zero :
    IsProper (Comodule.projectiveOrbitToSpec (H := SpecialLinear.coordinateHopfAlgebra k 2)
      (Pi.single 0 1 : Fin 2 → k) (Module.isUnimodular_single k 0)) :=
  Comodule.isProper_projectiveOrbitToSpec_of_forall_exists_span_eq _ _
    fun _ hv ↦ exists_span_basePointsRepresentation_single_zero_eq k hv

/-- The orbit scheme of `[e₀]` is the projective line: its inclusion into `ℙ(k²)` is an
isomorphism. -/
instance isIso_projectiveOrbitι_single_zero :
    IsIso (Comodule.projectiveOrbitι (H := SpecialLinear.coordinateHopfAlgebra k 2)
      (Pi.single 0 1 : Fin 2 → k) (Module.isUnimodular_single k 0)) :=
  Comodule.isIso_projectiveOrbitι_of_forall_exists_span_eq _ _
    fun _ hv ↦ exists_span_basePointsRepresentation_single_zero_eq k hv

/-- **`SL₂/B` is the projective line.** Over an algebraically closed field, the homogeneous
quotient of `SL₂` by its upper-triangular subgroup is isomorphic, as an fppf sheaf, to the sheaf
of points of the projective line `ℙ(k²) = Proj (Sym (k²)^∨)` of lines in `k²`. The isomorphism
sends the coset of a point `g` to the line through its first column `g e₀`. -/
noncomputable def fppfHomogeneousQuotientIsoProjectiveLine :
    CommHopfAlgCat.fppfHomogeneousQuotient (SpecialLinear.coordinateHopfAlgebra k 2)
        (definingHopfIdeal k) ≅
      CommAlgCat.pointsSheaf
        (Over.mk (SymmetricAlgebra.projToSpec k (Module.Dual k (Fin 2 → k)))) :=
  fppfHomogeneousQuotientIsoProjectiveOrbitPoints k ≪≫
    (CommAlgCat.pointsSheafFunctor k).mapIso
      (Over.isoMk (asIso (Comodule.projectiveOrbitι (H := SpecialLinear.coordinateHopfAlgebra k 2)
        (Pi.single 0 1 : Fin 2 → k) (Module.isUnimodular_single k 0)))
        (Comodule.projectiveOrbitToSpec_def _ _).symm)

/-- The isomorphism `SL₂/B ≅ ℙ(k²)` restricts along the projection `SL₂ ⟶ SL₂/B` to the orbit
map of `[e₀]` followed by the inclusion of its orbit scheme: an `A`-point `g` of `SL₂` goes to the
`A`-point `Spec A ⟶ SL₂ ⟶ ℙ(k²)` of the projective line given by the line through `g e₀`. -/
@[reassoc]
theorem fppfHomogeneousQuotientProjection_comp_fppfHomogeneousQuotientIsoProjectiveLine_hom :
    CommHopfAlgCat.fppfHomogeneousQuotientProjection (SpecialLinear.coordinateHopfAlgebra k 2)
        (definingHopfIdeal k) ≫ (fppfHomogeneousQuotientIsoProjectiveLine k).hom.hom =
      Comodule.toProjectiveOrbitPoints (H := SpecialLinear.coordinateHopfAlgebra k 2)
          (Pi.single 0 1 : Fin 2 → k) (Module.isUnimodular_single k 0) ≫
        ((CommAlgCat.pointsSheafFunctor k).map
          (Over.homMk (Comodule.projectiveOrbitι (H := SpecialLinear.coordinateHopfAlgebra k 2)
            (Pi.single 0 1 : Fin 2 → k) (Module.isUnimodular_single k 0))
            (Comodule.projectiveOrbitToSpec_def _ _).symm)).hom := by
  rw [fppfHomogeneousQuotientIsoProjectiveLine, fppfHomogeneousQuotientIsoProjectiveOrbitPoints,
    Iso.trans_hom, ObjectProperty.FullSubcategory.comp_hom,
    Comodule.fppfHomogeneousQuotientIsoProjectiveOrbitPoints_hom,
    Comodule.fppfHomogeneousQuotientProjection_comp_toProjectiveOrbitPoints_assoc,
    Functor.mapIso_hom]
  -- The forward morphism of `Over.isoMk e w` is `Over.homMk e.hom w` by construction.
  rfl

/-- **Proper is containing a Borel subgroup, for `SL₂`.** Over an algebraically closed field, a
projective orbit scheme representing `SL₂/H` is proper over the base field exactly when the
closed subgroup `H` cut out by `I` contains a Borel subgroup. -/
theorem isProper_projectiveOrbitToSpec_iff_exists_le
    (I : HopfIdeal k (FiniteTypeCommHopfAlgCat.of k (SpecialLinear.coordinateHopfAlgebra k 2)))
    {M : Type u} [AddCommGroup M] [Module k M]
    [Comodule k (SpecialLinear.coordinateHopfAlgebra k 2) M] [Module.Finite k M]
    {m : M} {hm : Module.IsUnimodular k m}
    (e : CommHopfAlgCat.fppfHomogeneousQuotient (SpecialLinear.coordinateHopfAlgebra k 2) I ≅
      Comodule.projectiveOrbitPointsSheaf (H := SpecialLinear.coordinateHopfAlgebra k 2) m hm) :
    IsProper (Comodule.projectiveOrbitToSpec (H := SpecialLinear.coordinateHopfAlgebra k 2)
        m hm) ↔
      ∃ B : HopfIdeal k (FiniteTypeCommHopfAlgCat.of k (SpecialLinear.coordinateHopfAlgebra k 2)),
        HopfIdeal.IsBorelOverAlgClosed k
          (FiniteTypeCommHopfAlgCat.of k (SpecialLinear.coordinateHopfAlgebra k 2)) B ∧ I ≤ B :=
  (SpecialLinear.UpperTriangular.isBorelOverAlgClosed_definingHopfIdeal k 2)
    |>.isProper_projectiveOrbitToSpec_iff_exists_le
      (fppfHomogeneousQuotientIsoProjectiveOrbitPoints k) I e

/-- **Proper is parabolic, for `SL₂`.** Over an algebraically closed field, a smooth closed
subgroup `H` of `SL₂` cut out by `I` is parabolic exactly when a projective orbit scheme
representing `SL₂/H` is proper over the base field. -/
theorem isProper_projectiveOrbitToSpec_iff_isParabolicOverAlgClosed
    (I : HopfIdeal k (FiniteTypeCommHopfAlgCat.of k (SpecialLinear.coordinateHopfAlgebra k 2)))
    (hI : smoothCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient
      (FiniteTypeCommHopfAlgCat.of k (SpecialLinear.coordinateHopfAlgebra k 2)) I).obj)
    {M : Type u} [AddCommGroup M] [Module k M]
    [Comodule k (SpecialLinear.coordinateHopfAlgebra k 2) M] [Module.Finite k M]
    {m : M} {hm : Module.IsUnimodular k m}
    (e : CommHopfAlgCat.fppfHomogeneousQuotient (SpecialLinear.coordinateHopfAlgebra k 2) I ≅
      Comodule.projectiveOrbitPointsSheaf (H := SpecialLinear.coordinateHopfAlgebra k 2) m hm) :
    IsProper (Comodule.projectiveOrbitToSpec (H := SpecialLinear.coordinateHopfAlgebra k 2)
        m hm) ↔
      HopfIdeal.IsParabolicOverAlgClosed k
        (FiniteTypeCommHopfAlgCat.of k (SpecialLinear.coordinateHopfAlgebra k 2)) I :=
  (SpecialLinear.UpperTriangular.isBorelOverAlgClosed_definingHopfIdeal k 2)
    |>.isProper_projectiveOrbitToSpec_iff_isParabolicOverAlgClosed
      (fppfHomogeneousQuotientIsoProjectiveOrbitPoints k) I hI e

end AlgClosed

end TauCeti.SpecialLinear.Borel
