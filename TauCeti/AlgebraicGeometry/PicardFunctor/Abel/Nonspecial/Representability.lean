/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import TauCeti.AlgebraicGeometry.Curves.Genus.BaseChange
public import TauCeti.AlgebraicGeometry.Hilbert.Curve.RelativeDivisor
public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Basic
public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Nonspecial.Locus
import TauCeti.AlgebraicGeometry.Hilbert.Curve.Geometry
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.StandardSmooth
import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Nonspecial.Divisor

/-!
# The nonspecial locus of the Hilbert scheme represents the nonspecial Picard classes

Let `X` be a smooth proper geometrically connected curve of genus `g` over a field `k`. The Hilbert
scheme of finite closed subschemes of `X` of degree `g` represents the functor of relative effective
Cartier divisors of degree `g`. Its nonspecial locus (`nonspecialDivisorScheme`) is the open
subscheme of the divisors `D` for which `𝒪(D)` has a one-dimensional space of global sections and
vanishing first cohomology.

By the Abel map, this open subscheme represents the functor of the classes in `Pic(X_T) / Pic(T)`
which are rank-one nonspecial at every point of `T` (`relativePicardRankOneNonspecialSubfunctor`,
`nonspecialDivisorSchemeRepresentableBy`). This holds over every field `k`, for every scheme `T`
over `k`, without a rational point on `X`. The open subscheme is the locus of the Hilbert scheme
where the class of the universal divisor is nonspecial (`range_nonspecialDivisorSchemeι`), and the
universal class pulls back to the Abel class of the classified divisor
(`map_nonspecialDivisorClass_eq_abelMap`).

The Jacobian Challenge represents its cohomology chart of the Picard functor by an open subscheme
of the Hilbert scheme in the same way.

## References

* S. L. Kleiman, *The Picard scheme*, in *FGA Explained*, Theorem 4.8.
* [The Stacks Project, Tag 0B9I](https://stacks.math.columbia.edu/tag/0B9I)
* J. S. Milne, *Jacobian Varieties*, in *Arithmetic Geometry*, §4.
* A. Delaval, J. Xu and S. Xu, [Jacobian Challenge: Representing the Picard cohomology chart by a
  Hilbert open][ChartRepresentability].

[ChartRepresentability]: https://github.com/frenzymath/Jacobian-Challenge/blob/c4254cce15b3e284a0a3ae1d73936f2ee195d272/Jacobian/AlgebraicGeometry/Picard/ChartRepresentability.lean
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

section Subfunctor

variable {X S : Scheme.{u}} (f : X ⟶ S) [QuasiCompact f] [QuasiSeparated f]

/-- The subfunctor of the relative Picard presheaf consisting of the classes which are rank-one
nonspecial at every point of the test scheme. -/
def relativePicardRankOneNonspecialSubfunctor :
    Subfunctor (relativePicardPresheaf f ⋙ forget CommGrpCat) where
  obj T := {x | relativePicardRankOneNonspecialLocus f (T := T.unop) x = Set.univ}
  map φ x hx := by
    have h := relativePicardRankOneNonspecialLocus_map f φ.unop x
    exact h.trans ((congrArg _ hx).trans Set.preimage_univ)

/-- A relative Picard class belongs to the nonspecial subfunctor exactly when its rank-one
nonspecial locus is the whole test scheme. -/
@[simp]
theorem mem_relativePicardRankOneNonspecialSubfunctor_obj_iff {T : Over S}
    {x : (relativePicardPresheaf f).obj (op T)} :
    x ∈ (relativePicardRankOneNonspecialSubfunctor f).obj (op T) ↔
      relativePicardRankOneNonspecialLocus f x = Set.univ := Iff.rfl

end Subfunctor

section Curve

variable (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
  [IsProper (X ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
  [GeometricallyConnected (X ↘ Spec (.of k))]

local notation "f" => (X ↘ Spec (CommRingCat.of k))

/-- The Hilbert functors of the curve are representable. -/
local instance isRepresentable_hilbertFunctor_curve (d : ℕ) :
    (hilbertFunctor f d).IsRepresentable :=
  Hilbert.isRepresentable_hilbertFunctor_of_smoothOfRelativeDimension_one_of_isProper f _

private abbrev divisorScheme : Over (Spec (.of k)) := (hilbertFunctor f (X.genus k)).reprX

private abbrev divisorRep :
    (relativeEffectiveCartierDegreeSubfunctor f (X.genus k)).toFunctor.RepresentableBy
      (divisorScheme k X) :=
  relativeEffectiveCartierDegreeSubfunctorRepresentableByHilbert f _

/-- The Abel class of the universal divisor of degree the genus. -/
private def universalAbelClass : (relativePicardPresheaf f).obj (op (divisorScheme k X)) :=
  (abelMap f).app (op (divisorScheme k X)) (ULift.up ((divisorRep k X).homEquiv (𝟙 _)).val)

private theorem map_universalAbelClass {T : Over (Spec (.of k))} (a : T ⟶ divisorScheme k X) :
    (relativePicardPresheaf f).map a.op (universalAbelClass k X) =
      (abelMap f).app (op T) (ULift.up ((divisorRep k X).homEquiv a).val) := by
  refine (relativePicardPresheaf_map_abelMap_app f a _).trans ?_
  rw [(divisorRep k X).homEquiv_eq a]
  -- The value of the pullback of a divisor of degree the genus is the pullback of its value.
  rfl

/-- The open subset of the Hilbert scheme where the universal divisor is nonspecial. -/
private def nonspecialDivisorOpens : (divisorScheme k X).left.Opens :=
  ⟨relativePicardRankOneNonspecialLocus f (universalAbelClass k X),
    isOpen_relativePicardRankOneNonspecialLocus _⟩

/-- The scheme of nonspecial effective divisors of degree the genus on a smooth proper geometrically
connected curve: the open subscheme of the Hilbert scheme of finite closed subschemes of degree the
genus, on which the universal divisor `D` has `h⁰(𝒪(D)) = 1` and `h¹(𝒪(D)) = 0`. -/
def nonspecialDivisorScheme : Over (Spec (.of k)) :=
  Over.mk ((nonspecialDivisorOpens k X).ι ≫ (divisorScheme k X).hom)

/-- The inclusion of the nonspecial locus in the Hilbert scheme. -/
def nonspecialDivisorSchemeι : nonspecialDivisorScheme k X ⟶ (hilbertFunctor f (X.genus k)).reprX :=
  Over.homMk (nonspecialDivisorOpens k X).ι

/-- The nonspecial divisors form an open subscheme of the Hilbert scheme. -/
instance isOpenImmersion_nonspecialDivisorSchemeι_left :
    IsOpenImmersion (nonspecialDivisorSchemeι k X).left :=
  inferInstanceAs (IsOpenImmersion (nonspecialDivisorOpens k X).ι)

/-- The scheme of nonspecial divisors of degree the genus is smooth over the ground field, of
relative dimension the genus. -/
theorem smoothOfRelativeDimension_nonspecialDivisorScheme :
    SmoothOfRelativeDimension (X.genus k) (nonspecialDivisorScheme k X).hom := by
  have h := Hilbert.smoothOfRelativeDimension_reprX_hilbertFunctor_of_isProper f (X.genus k)
  exact IsZariskiLocalAtSource.comp h (nonspecialDivisorOpens k X).ι

/-- The scheme of nonspecial divisors is the locus of the Hilbert scheme where the Abel class of the
universal divisor of degree the genus is rank-one nonspecial. -/
theorem range_nonspecialDivisorSchemeι :
    Set.range (nonspecialDivisorSchemeι k X).left = relativePicardRankOneNonspecialLocus f
      ((abelMap f).app (op (hilbertFunctor f (X.genus k)).reprX) (ULift.up
        ((relativeEffectiveCartierDegreeSubfunctorRepresentableByHilbert f (X.genus k)).homEquiv
          (𝟙 _)).val)) :=
  (nonspecialDivisorOpens k X).range_ι

private theorem locus_eq_univ_iff {T : Over (Spec (.of k))} (a : T ⟶ divisorScheme k X) :
    relativePicardRankOneNonspecialLocus f
      ((relativePicardPresheaf f).map a.op (universalAbelClass k X)) = Set.univ ↔
        Set.range a.left ⊆ Set.range (nonspecialDivisorSchemeι k X).left := by
  have h : Set.range (nonspecialDivisorSchemeι k X).left =
    relativePicardRankOneNonspecialLocus f (universalAbelClass k X) :=
      (nonspecialDivisorOpens k X).range_ι
  rw [h, relativePicardRankOneNonspecialLocus_map, Set.preimage_eq_univ_iff]

/-- The class in the relative Picard presheaf of the universal nonspecial divisor of degree the
genus. -/
def nonspecialDivisorClass : (relativePicardPresheaf f).obj (op (nonspecialDivisorScheme k X)) :=
  (relativePicardPresheaf f).map (nonspecialDivisorSchemeι k X).op (universalAbelClass k X)

private theorem map_nonspecialDivisorClass {T : Over (Spec (.of k))}
    (a : T ⟶ nonspecialDivisorScheme k X) :
    (relativePicardPresheaf f).map a.op (nonspecialDivisorClass k X) =
      (relativePicardPresheaf f).map (a ≫ nonspecialDivisorSchemeι k X).op
        (universalAbelClass k X) := by
  simp [nonspecialDivisorClass]

/-- The pullback of the universal nonspecial divisor class along `a` is the Abel class of the
divisor of degree the genus classified by `a ≫ nonspecialDivisorSchemeι k X`. -/
theorem map_nonspecialDivisorClass_eq_abelMap {T : Over (Spec (.of k))}
    (a : T ⟶ nonspecialDivisorScheme k X) :
    (relativePicardPresheaf f).map a.op (nonspecialDivisorClass k X) =
      (abelMap f).app (op T) (ULift.up
        ((relativeEffectiveCartierDegreeSubfunctorRepresentableByHilbert f (X.genus k)).homEquiv
          (a ≫ nonspecialDivisorSchemeι k X)).val) :=
  (map_nonspecialDivisorClass k X a).trans (map_universalAbelClass k X _)

/-- The universal nonspecial divisor class is nonspecial at every point. -/
@[simp]
theorem relativePicardRankOneNonspecialLocus_nonspecialDivisorClass :
    relativePicardRankOneNonspecialLocus f (nonspecialDivisorClass k X) = Set.univ :=
  (locus_eq_univ_iff k X _).2 subset_rfl

/-- Pullbacks of the universal nonspecial divisor class along distinct morphisms are distinct. -/
theorem map_nonspecialDivisorClass_injective (T : Over (Spec (.of k))) :
    Function.Injective fun a : T ⟶ nonspecialDivisorScheme k X ↦
      (relativePicardPresheaf f).map a.op (nonspecialDivisorClass k X) := by
  intro a b hab
  have hloc : relativePicardRankOneNonspecialLocus f
      ((relativePicardPresheaf f).map a.op (nonspecialDivisorClass k X)) = Set.univ := by
    simp
  have h := (existsUnique_abelMap_app_eq_of_relativePicardRankOneNonspecialLocus_eq_univ
    hloc).unique (map_nonspecialDivisorClass_eq_abelMap k X a).symm
    ((map_nonspecialDivisorClass_eq_abelMap k X b).symm.trans hab.symm)
  have h' := (divisorRep k X).homEquiv.injective h
  apply Over.OverMorphism.ext
  rw [← cancel_mono (nonspecialDivisorSchemeι k X).left]
  exact congrArg (·.left) h'

/-- Every relative Picard class which is nonspecial at every point is a pullback of the universal
nonspecial divisor class. -/
theorem exists_map_nonspecialDivisorClass_eq {T : Over (Spec (.of k))}
    {x : (relativePicardPresheaf f).obj (op T)}
    (hx : relativePicardRankOneNonspecialLocus f x = Set.univ) :
    ∃ a : T ⟶ nonspecialDivisorScheme k X,
      (relativePicardPresheaf f).map a.op (nonspecialDivisorClass k X) = x := by
  obtain ⟨D, hD, -⟩ :=
    existsUnique_abelMap_app_eq_of_relativePicardRankOneNonspecialLocus_eq_univ hx
  let b : T ⟶ divisorScheme k X := (divisorRep k X).homEquiv.symm D
  have hb : (relativePicardPresheaf f).map b.op (universalAbelClass k X) = x := by
    rw [map_universalAbelClass, Equiv.apply_symm_apply, hD]
  have hr := (locus_eq_univ_iff k X b).1 (hb ▸ hx)
  let a : T ⟶ nonspecialDivisorScheme k X :=
    Over.homMk (IsOpenImmersion.lift (nonspecialDivisorSchemeι k X).left b.left hr) (by
      rw [← Over.w (nonspecialDivisorSchemeι k X), IsOpenImmersion.lift_fac_assoc, Over.w b])
  have ha : a ≫ nonspecialDivisorSchemeι k X = b :=
    Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ hr)
  exact ⟨a, by rw [map_nonspecialDivisorClass, ha, hb]⟩

/-- On a smooth proper geometrically connected curve over a field, the scheme of nonspecial divisors
of degree the genus represents the functor of the relative Picard classes which are rank-one
nonspecial at every point. The universal element is the class of the universal divisor. -/
def nonspecialDivisorSchemeRepresentableBy :
    (relativePicardRankOneNonspecialSubfunctor f).toFunctor.RepresentableBy
      (nonspecialDivisorScheme k X) where
  homEquiv {T} := Equiv.ofBijective
    (fun a ↦ ⟨(relativePicardPresheaf f).map a.op (nonspecialDivisorClass k X),
      (relativePicardRankOneNonspecialSubfunctor f).map a.op
        (relativePicardRankOneNonspecialLocus_nonspecialDivisorClass k X)⟩)
    ⟨fun _ _ h ↦ map_nonspecialDivisorClass_injective k X T (congrArg Subtype.val h),
      fun x ↦ (exists_map_nonspecialDivisorClass_eq k X x.property).imp fun _ h ↦ Subtype.ext h⟩
  homEquiv_comp a b :=
    Subtype.ext (Functor.map_comp_apply (relativePicardPresheaf f) b.op a.op _)

/-- The representation sends a morphism to the pullback of the universal nonspecial class. -/
theorem nonspecialDivisorSchemeRepresentableBy_homEquiv_apply_val {T : Over (Spec (.of k))}
    (a : T ⟶ nonspecialDivisorScheme k X) :
    ((nonspecialDivisorSchemeRepresentableBy k X).homEquiv a).val =
      (relativePicardPresheaf f).map a.op (nonspecialDivisorClass k X) :=
  (rfl)

end Curve

end

end TauCeti.AlgebraicGeometry
