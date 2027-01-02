/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Points
public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Basic
public import TauCeti.Algebra.Category.CommAlgCat.LaurentPolynomial
public import TauCeti.CategoryTheory.CosetPresheaf
import TauCeti.Algebra.AlgebraicGroup.Trivial

/-!
# Polynomial loop groups

Let `G` be the affine group over a commutative ring `k` with coordinate Hopf algebra `H`. For a
commutative `k`-algebra `R`, the **polynomial loop group** and the **positive polynomial loop
group** of `G` are

  `L_poly G(R) = G(R[t, t⁻¹])`, `L_poly⁺G(R) = G(R[t])`,

the points of `G` on the punctured affine line and on the affine line over `R`. Both are group
functors of `R` on all commutative `k`-algebras, nonreduced ones included, and contravariant
functors of `H`. The coefficient inclusions `R[t] → R[t, t⁻¹]`, `R[t] → R⟦t⟧` and
`R[t, t⁻¹] → R⸨t⸩` induce injective natural homomorphisms

  `L_poly⁺G → L_poly G`, `L_poly⁺G → L⁺G`, `L_poly G → LG`

to the formal loop groups of `TauCeti.Algebra.AlgebraicGroup.LoopGroup.Basic`, forming a
commutative square with `L⁺G → LG`. This square is a pullback: a polynomial loop is a positive
formal loop exactly when it is a positive polynomial loop, because inside `R⸨t⸩` the Laurent
polynomials and the power series intersect in the polynomials. Consequently the map of coset
functors

  `G(R[t, t⁻¹]) / G(R[t]) → G(R⸨t⸩) / G(R⟦t⟧)`

induced by `L_poly G → LG` is injective at every `R`. It is equivariant for the left action of
`G(R[t, t⁻¹])` and natural in `R`. The positive polynomial loop group meets the congruence
subgroup `K_N(R)` of `G(R⟦t⟧)` in the kernel of reduction modulo `t ^ N` on `G(R[t])`, and
evaluation at `t = 0` is a natural retraction `G(R[t]) → G(R)` of the constant loops.

At each `R`, the inclusion `L_poly⁺G(R) → L_poly G(R)`, evaluation at `t = 0` and the constant
loops are the maps `TauCeti.Cocharacter.ofPolyPoint`, `TauCeti.Cocharacter.evalZeroPoint` and
`TauCeti.Cocharacter.constPolyPoint` of points over the affine line; this file makes them natural
transformations of group functors.

The positive polynomial loops form a subgroup that is in general not normal, so the cosets are
the functor of left cosets `TauCeti.CategoryTheory.cosetPresheaf`, not a quotient group.

## Main definitions

* `TauCeti.HopfAlgebra.polynomialLoopGroup k H`: the polynomial loop group `L_poly G`, a functor
  `CommAlgCat k ⥤ GrpCat`.
* `TauCeti.HopfAlgebra.positivePolynomialLoopGroup k H`: the positive polynomial loop group
  `L_poly⁺G`.
* `TauCeti.HopfAlgebra.positivePolynomialLoopToPolynomialLoop k H`,
  `TauCeti.HopfAlgebra.positivePolynomialLoopToPositiveLoop k H` and
  `TauCeti.HopfAlgebra.polynomialLoopToLoop k H`: the natural inclusions.
* `TauCeti.HopfAlgebra.positivePolynomialLoopEvalZero k H` and
  `TauCeti.HopfAlgebra.constantPositivePolynomialLoop k H`: evaluation at `t = 0` and the
  constant loops.
* `TauCeti.HopfAlgebra.polynomialLoopCosetToLoopCoset k H`: the comparison
  `G(R[t, t⁻¹]) / G(R[t]) → G(R⸨t⸩) / G(R⟦t⟧)` of coset functors.
* `TauCeti.CommHopfAlgCat.polynomialLoopGroupFunctor k`,
  `TauCeti.CommHopfAlgCat.positivePolynomialLoopGroupFunctor k` and the inclusions
  `TauCeti.CommHopfAlgCat.polynomialLoopToLoop k`,
  `TauCeti.CommHopfAlgCat.positivePolynomialLoopToPositiveLoop k`: the same, natural in both the
  commutative Hopf algebra and the coefficient algebra.

## Main results

* `TauCeti.HopfAlgebra.positivePolynomialLoopToPolynomialLoop_comp_polynomialLoopToLoop`: the
  square of inclusions commutes.
* `TauCeti.HopfAlgebra.comap_range_positiveLoopToLoop_app`: the square is a pullback;
  `TauCeti.HopfAlgebra.comap_range_mapValue_ofPowerSeriesAlg` states this for unbundled algebras.
* `TauCeti.HopfAlgebra.polynomialLoopCosetToLoopCoset_app_injective`: the comparison of coset
  functors is injective.
* `TauCeti.HopfAlgebra.polynomialLoopCosetToLoopCoset_app_bijective_iff`: it is bijective at `R`
  exactly when every formal loop over `R` is a polynomial loop times a positive formal loop.
* `TauCeti.HopfAlgebra.comap_congruenceSubgroup_span_X_pow`: `L_poly⁺G(R) ∩ K_N(R)` is the kernel
  of reduction modulo `t ^ N` on `G(R[t])`.
* `TauCeti.HopfAlgebra.constantPositivePolynomialLoop_comp_positivePolynomialLoopEvalZero`:
  evaluation at `t = 0` retracts the constant loops.

## References

* K. Česnavičius, *The affine Grassmannian as a presheaf quotient*, Theorem 19, for the
  comparison of polynomial and formal loop cosets.
-/

public section

open CategoryTheory WithConv
open scoped Polynomial LaurentPolynomial LaurentSeries

universe u v w w'

-- The coefficientwise `k`-algebra structure on Laurent series, as in `CommAlgCat.laurentSeries`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti

namespace HopfAlgebra

section PolynomialLoopGroups

variable (k : Type u) [CommRing k] (H : Type v) [Semiring H] [_root_.HopfAlgebra k H]

/-- The **polynomial loop group** `L_poly G` of the affine group with coordinate Hopf algebra `H`:
the group functor `R ↦ G(R[t, t⁻¹])` of points on the punctured affine line, on commutative
`k`-algebras `R`. -/
noncomputable abbrev polynomialLoopGroup : CommAlgCat.{w} k ⥤ GrpCat.{max v w} :=
  CommAlgCat.laurentPolynomial k ⋙ pointsFunctor (H := H)

/-- The **positive polynomial loop group** `L_poly⁺G` of the affine group with coordinate Hopf
algebra `H`: the group functor `R ↦ G(R[t])` of points on the affine line, on commutative
`k`-algebras `R`. -/
noncomputable abbrev positivePolynomialLoopGroup : CommAlgCat.{w} k ⥤ GrpCat.{max v w} :=
  CommAlgCat.polynomial k ⋙ pointsFunctor (H := H)

/-- The group `L_poly G(R)` is the group of points of `H` in `R[t, t⁻¹]`. -/
lemma polynomialLoopGroup_obj (R : CommAlgCat.{w} k) :
    (polynomialLoopGroup k H).obj R = points (H := H) (CommAlgCat.of k R[T;T⁻¹]) :=
  (rfl)

/-- The group `L_poly⁺G(R)` is the group of points of `H` in `R[t]`. -/
lemma positivePolynomialLoopGroup_obj (R : CommAlgCat.{w} k) :
    (positivePolynomialLoopGroup k H).obj R = points (H := H) (CommAlgCat.of k R[X]) :=
  (rfl)

/-- A morphism `f : R ⟶ S` acts on polynomial loops by applying `f` to the coefficients of their
values. -/
lemma polynomialLoopGroup_map_apply {R S : CommAlgCat.{w} k} (f : R ⟶ S)
    (g : (polynomialLoopGroup k H).obj R) :
    (polynomialLoopGroup k H).map f g = AlgHom.mapValue (AddMonoidAlgebra.mapAlgHom ℤ f.hom) g :=
  (rfl)

/-- A morphism `f : R ⟶ S` acts on positive polynomial loops by applying `f` to the coefficients
of their values. -/
lemma positivePolynomialLoopGroup_map_apply {R S : CommAlgCat.{w} k} (f : R ⟶ S)
    (g : (positivePolynomialLoopGroup k H).obj R) :
    (positivePolynomialLoopGroup k H).map f g = AlgHom.mapValue (Polynomial.mapAlgHom f.hom) g :=
  (rfl)

/-- The natural homomorphism `L_poly⁺G → L_poly G` induced by the inclusion `R[t] → R[t, t⁻¹]`. -/
noncomputable def positivePolynomialLoopToPolynomialLoop :
    positivePolynomialLoopGroup.{u, v, w} k H ⟶ polynomialLoopGroup k H :=
  Functor.whiskerRight (CommAlgCat.toLaurent k) (pointsFunctor (H := H))

/-- The homomorphism `L_poly⁺G → L_poly G` is the points functor whiskered with
`R[t] → R[t, t⁻¹]`. -/
theorem positivePolynomialLoopToPolynomialLoop_def :
    positivePolynomialLoopToPolynomialLoop.{u, v, w} k H =
      Functor.whiskerRight (CommAlgCat.toLaurent k) (pointsFunctor (H := H)) :=
  (rfl)

/-- The homomorphism `L_poly⁺G(R) → L_poly G(R)` is the inclusion
`TauCeti.Cocharacter.ofPolyPoint` of points over `R[t]` into points over `R[t, t⁻¹]`. -/
lemma positivePolynomialLoopToPolynomialLoop_app_hom (R : CommAlgCat.{w} k) :
    ((positivePolynomialLoopToPolynomialLoop k H).app R).hom = Cocharacter.ofPolyPoint R := by
  rw [positivePolynomialLoopToPolynomialLoop_def, whiskerRight_pointsFunctor_app_hom,
    CommAlgCat.toLaurent_app_hom, Cocharacter.ofPolyPoint_def]

/-- A positive polynomial loop is determined by the polynomial loop it defines. -/
theorem positivePolynomialLoopToPolynomialLoop_app_injective (R : CommAlgCat.{w} k) :
    Function.Injective ((positivePolynomialLoopToPolynomialLoop k H).app R) :=
  whiskerRight_pointsFunctor_app_injective (CommAlgCat.toLaurent_app_injective k R)

/-- The natural homomorphism `L_poly⁺G → L⁺G` induced by the inclusion `R[t] → R⟦t⟧`. -/
noncomputable def positivePolynomialLoopToPositiveLoop :
    positivePolynomialLoopGroup.{u, v, w} k H ⟶ positiveLoopGroup k H :=
  Functor.whiskerRight (CommAlgCat.coeToPowerSeries k) (pointsFunctor (H := H))

/-- The homomorphism `L_poly⁺G → L⁺G` is the points functor whiskered with `R[t] → R⟦t⟧`. -/
theorem positivePolynomialLoopToPositiveLoop_def :
    positivePolynomialLoopToPositiveLoop.{u, v, w} k H =
      Functor.whiskerRight (CommAlgCat.coeToPowerSeries k) (pointsFunctor (H := H)) :=
  (rfl)

/-- The homomorphism `L_poly⁺G(R) → L⁺G(R)` composes a positive polynomial loop with
`R[t] → R⟦t⟧`. -/
lemma positivePolynomialLoopToPositiveLoop_app_hom (R : CommAlgCat.{w} k) :
    ((positivePolynomialLoopToPositiveLoop k H).app R).hom =
      AlgHom.mapValue ((Polynomial.coeToPowerSeries.algHom R).restrictScalars k) := by
  rw [positivePolynomialLoopToPositiveLoop_def, whiskerRight_pointsFunctor_app_hom,
    CommAlgCat.coeToPowerSeries_app_hom]

/-- A positive polynomial loop is determined by the positive formal loop it defines. -/
theorem positivePolynomialLoopToPositiveLoop_app_injective (R : CommAlgCat.{w} k) :
    Function.Injective ((positivePolynomialLoopToPositiveLoop k H).app R) :=
  whiskerRight_pointsFunctor_app_injective (CommAlgCat.coeToPowerSeries_app_injective k R)

/-- The natural homomorphism `L_poly G → LG` induced by the inclusion `R[t, t⁻¹] → R⸨t⸩`. -/
noncomputable def polynomialLoopToLoop : polynomialLoopGroup.{u, v, w} k H ⟶ loopGroup k H :=
  Functor.whiskerRight (CommAlgCat.toLaurentSeries k) (pointsFunctor (H := H))

/-- The homomorphism `L_poly G → LG` is the points functor whiskered with `R[t, t⁻¹] → R⸨t⸩`. -/
theorem polynomialLoopToLoop_def :
    polynomialLoopToLoop.{u, v, w} k H =
      Functor.whiskerRight (CommAlgCat.toLaurentSeries k) (pointsFunctor (H := H)) :=
  (rfl)

/-- The homomorphism `L_poly G(R) → LG(R)` composes a polynomial loop with
`R[t, t⁻¹] → R⸨t⸩`. -/
lemma polynomialLoopToLoop_app_hom (R : CommAlgCat.{w} k) :
    ((polynomialLoopToLoop k H).app R).hom =
      AlgHom.mapValue (LaurentPolynomial.toLaurentSeriesAlgHom (R := R) k) := by
  rw [polynomialLoopToLoop_def, whiskerRight_pointsFunctor_app_hom,
    CommAlgCat.toLaurentSeries_app_hom]

/-- A polynomial loop is determined by the formal loop it defines. -/
theorem polynomialLoopToLoop_app_injective (R : CommAlgCat.{w} k) :
    Function.Injective ((polynomialLoopToLoop k H).app R) :=
  whiskerRight_pointsFunctor_app_injective (CommAlgCat.toLaurentSeries_app_injective k R)

/-- The square of inclusions of loop groups commutes: a positive polynomial loop defines the same
formal loop through `L_poly G` and through `L⁺G`. -/
@[reassoc]
theorem positivePolynomialLoopToPolynomialLoop_comp_polynomialLoopToLoop :
    positivePolynomialLoopToPolynomialLoop.{u, v, w} k H ≫ polynomialLoopToLoop k H =
      positivePolynomialLoopToPositiveLoop k H ≫ positiveLoopToLoop k H := by
  rw [positivePolynomialLoopToPolynomialLoop_def, polynomialLoopToLoop_def,
    positivePolynomialLoopToPositiveLoop_def, positiveLoopToLoop_def, ← Functor.whiskerRight_comp,
    ← Functor.whiskerRight_comp, CommAlgCat.toLaurent_comp_toLaurentSeries]

/-- The square of inclusions of loop groups commutes on each positive polynomial loop. -/
theorem positivePolynomialLoopToPolynomialLoop_comp_polynomialLoopToLoop_app_apply
    (R : CommAlgCat.{w} k) (g : (positivePolynomialLoopGroup k H).obj R) :
    (polynomialLoopToLoop k H).app R ((positivePolynomialLoopToPolynomialLoop k H).app R g) =
      (positiveLoopToLoop k H).app R ((positivePolynomialLoopToPositiveLoop k H).app R g) :=
  ConcreteCategory.congr_hom
    (NatTrans.congr_app (positivePolynomialLoopToPolynomialLoop_comp_polynomialLoopToLoop k H) R) g

variable {k H} in
/-- The square of inclusions of loop groups commutes, for unbundled algebras: reading a point over
`R[t]` over `R[t, t⁻¹]` and then over `R⸨t⸩` is reading it over `R⟦t⟧` and then over `R⸨t⸩`. -/
theorem mapValue_toLaurentSeriesAlgHom_ofPolyPoint {R : Type w} [CommRing R] [Algebra k R]
    (p : WithConv (H →ₐ[k] R[X])) :
    AlgHom.mapValue (LaurentPolynomial.toLaurentSeriesAlgHom k) (Cocharacter.ofPolyPoint R p) =
      AlgHom.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k)
        (AlgHom.mapValue ((Polynomial.coeToPowerSeries.algHom R).restrictScalars k) p) := by
  rw [Cocharacter.ofPolyPoint_def, AlgHom.mapValue_mapValue, AlgHom.mapValue_mapValue,
    LaurentPolynomial.toLaurentSeriesAlgHom_comp_toLaurentAlg]

/-- **Polynomial loops meet positive formal loops in positive polynomial loops**, for unbundled
algebras: a point over `R[t, t⁻¹]` is a point over `R⟦t⟧` exactly when it is a point over `R[t]`.
This holds because `R[t, t⁻¹] ∩ R⟦t⟧ = R[t]` inside `R⸨t⸩`. -/
theorem comap_range_mapValue_ofPowerSeriesAlg (R : Type w) [CommRing R] [Algebra k R] :
    (AlgHom.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k) :
        WithConv (H →ₐ[k] PowerSeries R) →* WithConv (H →ₐ[k] R⸨X⸩)).range.comap
        (AlgHom.mapValue (LaurentPolynomial.toLaurentSeriesAlgHom k)) =
      (Cocharacter.ofPolyPoint R : WithConv (H →ₐ[k] R[X]) →* _).range := by
  ext g
  rw [Subgroup.mem_comap, MonoidHom.mem_range, MonoidHom.mem_range, ← MonoidHom.mem_mrange,
    ← MonoidHom.mem_mrange, Cocharacter.ofPolyPoint_def,
    AlgHom.mem_mrange_mapValue_iff
      (by simpa only [HahnSeries.coe_ofPowerSeriesAlg] using HahnSeries.ofPowerSeries_injective),
    AlgHom.mem_mrange_mapValue_iff
      (by simpa only [AlgHom.coe_restrictScalars', Polynomial.coe_toLaurentAlg] using
        Polynomial.toLaurent_injective)]
  refine forall_congr' fun h ↦ ?_
  simpa using LaurentPolynomial.toLaurentSeries_mem_range_ofPowerSeries_iff

/-- **Polynomial loops meet positive formal loops in positive polynomial loops.** A polynomial loop
`g ∈ G(R[t, t⁻¹])` is a positive formal loop, in `G(R⟦t⟧)`, exactly when it is a positive
polynomial loop, in `G(R[t])`: the square of inclusions of loop groups is a pullback. -/
theorem comap_range_positiveLoopToLoop_app (R : CommAlgCat.{w} k) :
    ((positiveLoopToLoop k H).app R).hom.range.comap ((polynomialLoopToLoop k H).app R).hom =
      ((positivePolynomialLoopToPolynomialLoop k H).app R).hom.range := by
  rw [positiveLoopToLoop_app_hom, polynomialLoopToLoop_app_hom,
    positivePolynomialLoopToPolynomialLoop_app_hom]
  exact comap_range_mapValue_ofPowerSeriesAlg k H R

/-- **Positive polynomial loops in the congruence subgroups.** A positive polynomial loop lies in
the congruence subgroup `K_N(R)` of `G(R⟦t⟧)` exactly when it reduces to `1` modulo `t ^ N`, that
is, lies in the congruence subgroup of `G(R[t])` of level `(t ^ N)`. -/
theorem comap_congruenceSubgroup_span_X_pow (R : CommAlgCat.{w} k) (N : ℕ) :
    (congruenceSubgroup k H (Ideal.span {(PowerSeries.X : PowerSeries R) ^ N})).comap
        ((positivePolynomialLoopToPositiveLoop k H).app R).hom =
      congruenceSubgroup k H (Ideal.span {(Polynomial.X : R[X]) ^ N}) := by
  -- A polynomial is divisible by `t ^ N` in `R[t]` iff it is so in `R⟦t⟧`.
  have hN : (Ideal.span {(PowerSeries.X : PowerSeries R) ^ N}).comap
      ((Polynomial.coeToPowerSeries.algHom (R := R) R).restrictScalars k) =
        Ideal.span {(Polynomial.X : R[X]) ^ N} := by
    ext p
    simp [Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff, Polynomial.X_pow_dvd_iff,
      Polynomial.coeToPowerSeries.algHom_apply]
  rw [positivePolynomialLoopToPositiveLoop_app_hom, ← hN]
  exact comap_mapValue_congruenceSubgroup _ _

/-- **Evaluation at `t = 0`**, `G(R[t]) → G(R)`, natural in `R`. -/
noncomputable def positivePolynomialLoopEvalZero :
    positivePolynomialLoopGroup.{u, v, w} k H ⟶ pointsFunctor (H := H) :=
  Functor.whiskerRight (CommAlgCat.polynomialEvalZero k) (pointsFunctor (H := H)) ≫
    (Functor.leftUnitor _).hom

/-- Evaluation at `t = 0` on `G(R[t])` is `TauCeti.Cocharacter.evalZeroPoint`. -/
lemma positivePolynomialLoopEvalZero_app_hom (R : CommAlgCat.{w} k) :
    ((positivePolynomialLoopEvalZero k H).app R).hom = Cocharacter.evalZeroPoint R := by
  rw [positivePolynomialLoopEvalZero, NatTrans.comp_app, Functor.leftUnitor_hom_app]
  -- The unitor component is `𝟙 (pointsFunctor.obj R)`; unfold `𝟭 _ ⋙ pointsFunctor` to match it.
  dsimp only [Functor.comp_obj, Functor.id_obj]
  rw [Category.comp_id, whiskerRight_pointsFunctor_app_hom, CommAlgCat.polynomialEvalZero_app_hom,
    Cocharacter.evalZeroPoint_def]

/-- The **constant loops** `G(R) → G(R[t])`, natural in `R`. -/
noncomputable def constantPositivePolynomialLoop :
    pointsFunctor (H := H) ⟶ positivePolynomialLoopGroup.{u, v, w} k H :=
  (Functor.leftUnitor _).inv ≫
    Functor.whiskerRight (CommAlgCat.polynomialC k) (pointsFunctor (H := H))

/-- The constant loops `G(R) → G(R[t])` are `TauCeti.Cocharacter.constPolyPoint`. -/
lemma constantPositivePolynomialLoop_app_hom (R : CommAlgCat.{w} k) :
    ((constantPositivePolynomialLoop k H).app R).hom = Cocharacter.constPolyPoint R := by
  rw [constantPositivePolynomialLoop, NatTrans.comp_app, Functor.leftUnitor_inv_app]
  -- The unitor component is `𝟙 (pointsFunctor.obj R)`; unfold `𝟭 _ ⋙ pointsFunctor` to match it.
  dsimp only [Functor.comp_obj, Functor.id_obj]
  rw [Category.id_comp, whiskerRight_pointsFunctor_app_hom, CommAlgCat.polynomialC_app_hom,
    Cocharacter.constPolyPoint_def]

/-- Evaluation at `t = 0` retracts the constant loops: `G(R)` is a natural retract of
`G(R[t])`. -/
@[reassoc (attr := simp)]
theorem constantPositivePolynomialLoop_comp_positivePolynomialLoopEvalZero :
    constantPositivePolynomialLoop.{u, v, w} k H ≫ positivePolynomialLoopEvalZero k H = 𝟙 _ := by
  rw [constantPositivePolynomialLoop, positivePolynomialLoopEvalZero, Category.assoc,
    ← Category.assoc (Functor.whiskerRight _ _), ← Functor.whiskerRight_comp,
    CommAlgCat.polynomialC_comp_polynomialEvalZero, Functor.whiskerRight_id',
    Category.id_comp, Iso.inv_hom_id]

/-- The comparison `G(R[t, t⁻¹]) / G(R[t]) → G(R⸨t⸩) / G(R⟦t⟧)` of the functors of left cosets
of the positive loops, induced by the inclusion of polynomial loops into formal loops. -/
noncomputable def polynomialLoopCosetToLoopCoset :
    CategoryTheory.cosetPresheaf.{w'} (positivePolynomialLoopToPolynomialLoop.{u, v, w} k H) ⟶
      CategoryTheory.cosetPresheaf.{w'} (positiveLoopToLoop k H) :=
  CategoryTheory.cosetPresheaf.map (polynomialLoopToLoop k H) fun R g ⟨q, hq⟩ ↦
    ⟨(positivePolynomialLoopToPositiveLoop k H).app R q, by
      rw [← hq, positivePolynomialLoopToPolynomialLoop_comp_polynomialLoopToLoop_app_apply]⟩

/-- The comparison of loop cosets sends the coset of a polynomial loop to the coset of the formal
loop it defines. -/
@[simp]
theorem polynomialLoopCosetToLoopCoset_app_mk (R : CommAlgCat.{w} k)
    (g : (polynomialLoopGroup k H).obj R) :
    (polynomialLoopCosetToLoopCoset.{u, v, w, w'} k H).app R
        (CategoryTheory.cosetPresheaf.mk _ R g) =
      CategoryTheory.cosetPresheaf.mk _ R ((polynomialLoopToLoop k H).app R g) :=
  CategoryTheory.cosetPresheaf.map_app_mk _ _ R g

/-- The comparison of loop cosets is equivariant for the left action of `G(R[t, t⁻¹])`. -/
@[simp]
theorem polynomialLoopCosetToLoopCoset_app_smul (R : CommAlgCat.{w} k)
    (x : (polynomialLoopGroup k H).obj R)
    (q : (CategoryTheory.cosetPresheaf.{w'}
      (positivePolynomialLoopToPolynomialLoop.{u, v, w} k H)).obj R) :
    (polynomialLoopCosetToLoopCoset k H).app R (x • q) =
      (polynomialLoopToLoop k H).app R x • (polynomialLoopCosetToLoopCoset k H).app R q :=
  CategoryTheory.cosetPresheaf.map_app_smul _ _ R x q

/-- **The comparison of loop cosets is injective**: two polynomial loops that differ on the right
by a positive formal loop differ on the right by a positive polynomial loop. -/
theorem polynomialLoopCosetToLoopCoset_app_injective (R : CommAlgCat.{w} k) :
    Function.Injective ((polynomialLoopCosetToLoopCoset.{u, v, w, w'} k H).app R) :=
  (CategoryTheory.cosetPresheaf.map_app_injective_iff _ _ R).2 fun g hg ↦ by
    rw [← comap_range_positiveLoopToLoop_app]
    exact hg

open CategoryTheory (cosetPresheaf) in
/-- A formal loop represents a coset in the polynomial image exactly when it factors as
a polynomial loop times a positive formal loop. -/
theorem mk_mem_range_polynomialLoopCosetToLoopCoset_app_iff (R : CommAlgCat.{w} k)
    (g : (loopGroup k H).obj R) :
    cosetPresheaf.mk _ R g ∈ Set.range ((polynomialLoopCosetToLoopCoset.{u, v, w, w'} k H).app R) ↔
      ∃ (p : (polynomialLoopGroup k H).obj R) (q : (positiveLoopGroup k H).obj R),
        (polynomialLoopToLoop k H).app R p * (positiveLoopToLoop k H).app R q = g := by
  constructor
  · rintro ⟨x, hx⟩
    induction x using cosetPresheaf.induction_on with | h p =>
    rw [polynomialLoopCosetToLoopCoset_app_mk, cosetPresheaf.mk_eq_mk_iff] at hx
    obtain ⟨q, hq⟩ := hx
    exact ⟨p, q, eq_inv_mul_iff_mul_eq.1 hq⟩
  · rintro ⟨p, q, rfl⟩
    refine ⟨cosetPresheaf.mk _ _ p, ?_⟩
    rw [polynomialLoopCosetToLoopCoset_app_mk, cosetPresheaf.mk_mul_of_mem]
    exact ⟨q, rfl⟩

/-- **Bijectivity on cosets is loop factorization.** The comparison
`G(R[t, t⁻¹]) / G(R[t]) → G(R⸨t⸩) / G(R⟦t⟧)` is bijective exactly when every formal loop over `R` is
the product of a polynomial loop and a positive formal loop. -/
theorem polynomialLoopCosetToLoopCoset_app_bijective_iff (R : CommAlgCat.{w} k) :
    Function.Bijective ((polynomialLoopCosetToLoopCoset.{u, v, w, w'} k H).app R) ↔
      ∀ g : (loopGroup k H).obj R, ∃ (p : (polynomialLoopGroup k H).obj R)
        (q : (positiveLoopGroup k H).obj R),
        (polynomialLoopToLoop k H).app R p * (positiveLoopToLoop k H).app R q = g := by
  refine ⟨fun h g ↦ ?_, fun h ↦ ⟨polynomialLoopCosetToLoopCoset_app_injective _ _ _, fun x ↦ ?_⟩⟩
  · exact (mk_mem_range_polynomialLoopCosetToLoopCoset_app_iff.{u, v, w, w'} k H R g).1 (h.2 _)
  · induction x using CategoryTheory.cosetPresheaf.induction_on with | h g =>
    exact (mk_mem_range_polynomialLoopCosetToLoopCoset_app_iff k H R g).2 (h g)

end PolynomialLoopGroups

section TrivialGroup

variable (k : Type u) [CommRing k]

/-- For the trivial group `G = 1`, with coordinate Hopf algebra `k`, the polynomial loop group is
trivial. -/
noncomputable example (R : CommAlgCat.{w} k) : (polynomialLoopGroup k k).obj R ≃* PUnit.{1} :=
  TrivialGroup.pointsMulEquiv

/-- For the trivial group, the positive polynomial loop group is trivial. -/
noncomputable example (R : CommAlgCat.{w} k) :
    (positivePolynomialLoopGroup k k).obj R ≃* PUnit.{1} :=
  TrivialGroup.pointsMulEquiv

end TrivialGroup

end HopfAlgebra

namespace CommHopfAlgCat

variable (k : Type u) [CommRing k]

/-- The polynomial loop group as a functor of the commutative Hopf algebra `H` and of the
coefficient algebra `R`: `(H, R) ↦ L_poly G(R) = G(R[t, t⁻¹])`, contravariant in `H`. -/
@[expose] noncomputable def polynomialLoopGroupFunctor :
    (_root_.CommHopfAlgCat.{v} k)ᵒᵖ ⥤ CommAlgCat.{w} k ⥤ GrpCat.{max v w} :=
  pointsFunctor ⋙ (Functor.whiskeringLeft _ _ _).obj (CommAlgCat.laurentPolynomial k)

/-- The positive polynomial loop group as a functor of the commutative Hopf algebra `H` and of
the coefficient algebra `R`: `(H, R) ↦ L_poly⁺G(R) = G(R[t])`, contravariant in `H`. -/
@[expose] noncomputable def positivePolynomialLoopGroupFunctor :
    (_root_.CommHopfAlgCat.{v} k)ᵒᵖ ⥤ CommAlgCat.{w} k ⥤ GrpCat.{max v w} :=
  pointsFunctor ⋙ (Functor.whiskeringLeft _ _ _).obj (CommAlgCat.polynomial k)

/-- The homomorphisms `L_poly⁺G(R) → L_poly G(R)`, natural in both `H` and `R`. -/
noncomputable def positivePolynomialLoopToPolynomialLoop :
    positivePolynomialLoopGroupFunctor.{u, v, w} k ⟶ polynomialLoopGroupFunctor k :=
  Functor.whiskerLeft pointsFunctor
    ((Functor.whiskeringLeft _ _ _).map (CommAlgCat.toLaurent k))

/-- The homomorphisms `L_poly⁺G(R) → L⁺G(R)`, natural in both `H` and `R`. -/
noncomputable def positivePolynomialLoopToPositiveLoop :
    positivePolynomialLoopGroupFunctor.{u, v, w} k ⟶ positiveLoopGroupFunctor k :=
  Functor.whiskerLeft pointsFunctor
    ((Functor.whiskeringLeft _ _ _).map (CommAlgCat.coeToPowerSeries k))

/-- The homomorphisms `L_poly G(R) → LG(R)`, natural in both `H` and `R`. -/
noncomputable def polynomialLoopToLoop :
    polynomialLoopGroupFunctor.{u, v, w} k ⟶ loopGroupFunctor k :=
  Functor.whiskerLeft pointsFunctor
    ((Functor.whiskeringLeft _ _ _).map (CommAlgCat.toLaurentSeries k))

/-- At a commutative Hopf algebra `H`, `polynomialLoopGroupFunctor` is the polynomial loop group
of `H`. -/
lemma polynomialLoopGroupFunctor_obj (H : (_root_.CommHopfAlgCat.{v} k)ᵒᵖ) :
    (polynomialLoopGroupFunctor.{u, v, w} k).obj H = HopfAlgebra.polynomialLoopGroup k H.unop :=
  (rfl)

/-- At a commutative Hopf algebra `H`, `positivePolynomialLoopGroupFunctor` is the positive
polynomial loop group of `H`. -/
lemma positivePolynomialLoopGroupFunctor_obj (H : (_root_.CommHopfAlgCat.{v} k)ᵒᵖ) :
    (positivePolynomialLoopGroupFunctor.{u, v, w} k).obj H =
      HopfAlgebra.positivePolynomialLoopGroup k H.unop :=
  (rfl)

/-- A morphism of commutative Hopf algebras acts on polynomial loops by pre-composition. -/
lemma polynomialLoopGroupFunctor_map_app_apply {H K : (_root_.CommHopfAlgCat.{v} k)ᵒᵖ}
    (φ : H ⟶ K) (R : CommAlgCat.{w} k) (g : (HopfAlgebra.polynomialLoopGroup k H.unop).obj R) :
    ((polynomialLoopGroupFunctor k).map φ).app R g = BialgHom.mapDomain φ.unop.hom g :=
  (rfl)

/-- A morphism of commutative Hopf algebras acts on positive polynomial loops by
pre-composition. -/
lemma positivePolynomialLoopGroupFunctor_map_app_apply {H K : (_root_.CommHopfAlgCat.{v} k)ᵒᵖ}
    (φ : H ⟶ K) (R : CommAlgCat.{w} k)
    (g : (HopfAlgebra.positivePolynomialLoopGroup k H.unop).obj R) :
    ((positivePolynomialLoopGroupFunctor k).map φ).app R g = BialgHom.mapDomain φ.unop.hom g :=
  (rfl)

/-- At a commutative Hopf algebra `H`, `positivePolynomialLoopToPolynomialLoop` is
`HopfAlgebra.positivePolynomialLoopToPolynomialLoop`. -/
lemma positivePolynomialLoopToPolynomialLoop_app (H : (_root_.CommHopfAlgCat.{v} k)ᵒᵖ) :
    (positivePolynomialLoopToPolynomialLoop.{u, v, w} k).app H =
      HopfAlgebra.positivePolynomialLoopToPolynomialLoop k H.unop :=
  (rfl)

/-- At a commutative Hopf algebra `H`, `positivePolynomialLoopToPositiveLoop` is
`HopfAlgebra.positivePolynomialLoopToPositiveLoop`. -/
lemma positivePolynomialLoopToPositiveLoop_app (H : (_root_.CommHopfAlgCat.{v} k)ᵒᵖ) :
    (positivePolynomialLoopToPositiveLoop.{u, v, w} k).app H =
      HopfAlgebra.positivePolynomialLoopToPositiveLoop k H.unop :=
  (rfl)

/-- At a commutative Hopf algebra `H`, `polynomialLoopToLoop` is
`HopfAlgebra.polynomialLoopToLoop`. -/
lemma polynomialLoopToLoop_app (H : (_root_.CommHopfAlgCat.{v} k)ᵒᵖ) :
    (polynomialLoopToLoop.{u, v, w} k).app H = HopfAlgebra.polynomialLoopToLoop k H.unop :=
  (rfl)

end CommHopfAlgCat

end TauCeti
