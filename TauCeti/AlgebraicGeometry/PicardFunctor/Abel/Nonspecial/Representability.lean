/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import TauCeti.AlgebraicGeometry.Hilbert.Curve.RelativeDivisor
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
which are rank-one nonspecial at every point of `T` (`relativePicardNonspecialSubfunctor`,
`nonspecialDivisorSchemeRepresentableBy`). This holds over every field `k`, for every scheme `T`
over `k`, without a rational point on `X`.

## References

* S. L. Kleiman, *The Picard scheme*, in *FGA Explained*, Theorem 4.8.
* [The Stacks Project, Tag 0B9I](https://stacks.math.columbia.edu/tag/0B9I)
* J. S. Milne, *Jacobian Varieties*, in *Arithmetic Geometry*.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules
open Module (finrank)

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

section Subfunctor

variable {X S : Scheme.{u}} (f : X ⟶ S) [QuasiCompact f] [QuasiSeparated f]

/-- The subfunctor of the relative Picard presheaf consisting of the classes which are rank-one
nonspecial at every point of the test scheme. -/
def relativePicardNonspecialSubfunctor :
    Subfunctor (relativePicardPresheaf f ⋙ forget CommGrpCat) where
  obj T := {x | relativePicardNonspecialLocus f (T := T.unop) x = Set.univ}
  map φ x hx := by
    have h := relativePicardNonspecialLocus_map f φ.unop x
    exact h.trans ((congrArg _ hx).trans Set.preimage_univ)

/-- A relative Picard class belongs to the nonspecial subfunctor exactly when its rank-one
nonspecial locus is the whole test scheme. -/
@[simp]
theorem mem_relativePicardNonspecialSubfunctor_obj_iff {T : Over S}
    {x : (relativePicardPresheaf f).obj (op T)} :
    x ∈ (relativePicardNonspecialSubfunctor f).obj (op T) ↔
      relativePicardNonspecialLocus f x = Set.univ := Iff.rfl

end Subfunctor

section Curve

variable (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
  [IsProper (X ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
  [GeometricallyConnected (X ↘ Spec (.of k))]

local notation "f" => (X ↘ Spec (CommRingCat.of k))

private abbrev genusRank : ℕ := finrank k (Cohomology (InvertibleSheaf.trivial X).obj 1)

/-- The Hilbert functors of the curve are representable. -/
local instance isRepresentable_hilbertFunctor_curve (d : ℕ) :
    (hilbertFunctor f d).IsRepresentable :=
  Hilbert.isRepresentable_hilbertFunctor_of_smoothOfRelativeDimension_one_of_isProper f _

private abbrev divisorScheme : Over (Spec (.of k)) := (hilbertFunctor f (genusRank k X)).reprX

private abbrev divisorRep :
    (relativeEffectiveCartierDegreeSubfunctor f (genusRank k X)).toFunctor.RepresentableBy
      (divisorScheme k X) :=
  relativeEffectiveCartierDegreeSubfunctorRepresentableByHilbert f _

/-- The Abel class of the universal divisor of degree the genus. -/
private def universalAbelClass : (relativePicardPresheaf f).obj (op (divisorScheme k X)) :=
  (abelMap f).app (op (divisorScheme k X)) (ULift.up ((divisorRep k X).homEquiv (𝟙 _)).val)

omit [GeometricallyConnected (X ↘ Spec (.of k))] in
private theorem map_universalAbelClass {T : Over (Spec (.of k))} (a : T ⟶ divisorScheme k X) :
    (relativePicardPresheaf f).map a.op (universalAbelClass k X) =
      (abelMap f).app (op T) (ULift.up ((divisorRep k X).homEquiv a).val) := by
  refine (relativePicardPresheaf_map_abelMap_app f a _).trans ?_
  rw [(divisorRep k X).homEquiv_eq a]
  rfl

/-- The open subset of the Hilbert scheme where the universal divisor is nonspecial. -/
private def nonspecialDivisorOpens : (divisorScheme k X).left.Opens :=
  ⟨relativePicardNonspecialLocus f (universalAbelClass k X),
    isOpen_relativePicardNonspecialLocus _⟩

/-- The scheme of nonspecial effective divisors of degree the genus on a smooth proper geometrically
connected curve: the open subscheme of the Hilbert scheme of finite closed subschemes of degree the
genus, on which the universal divisor `D` has `h⁰(𝒪(D)) = 1` and `h¹(𝒪(D)) = 0`. -/
def nonspecialDivisorScheme : Over (Spec (.of k)) :=
  Over.mk ((nonspecialDivisorOpens k X).ι ≫ (divisorScheme k X).hom)

/-- The inclusion of the nonspecial locus in the Hilbert scheme. -/
def nonspecialDivisorSchemeι : nonspecialDivisorScheme k X ⟶
    (hilbertFunctor f (finrank k (Cohomology (InvertibleSheaf.trivial X).obj 1))).reprX :=
  Over.homMk (nonspecialDivisorOpens k X).ι

/-- The nonspecial divisors form an open subscheme of the Hilbert scheme. -/
instance isOpenImmersion_nonspecialDivisorSchemeι_left :
    IsOpenImmersion (nonspecialDivisorSchemeι k X).left :=
  inferInstanceAs (IsOpenImmersion (nonspecialDivisorOpens k X).ι)

/-- The scheme of nonspecial divisors of degree the genus is smooth over the ground field, of
relative dimension the genus. -/
theorem smoothOfRelativeDimension_nonspecialDivisorScheme :
    SmoothOfRelativeDimension (finrank k (Cohomology (InvertibleSheaf.trivial X).obj 1))
      (nonspecialDivisorScheme k X).hom := by
  have h := Hilbert.smoothOfRelativeDimension_reprX_hilbertFunctor_of_isProper f (genusRank k X)
  exact IsZariskiLocalAtSource.comp h (nonspecialDivisorOpens k X).ι

private theorem locus_eq_univ_iff {T : Over (Spec (.of k))} (a : T ⟶ divisorScheme k X) :
    relativePicardNonspecialLocus f
      ((relativePicardPresheaf f).map a.op (universalAbelClass k X)) = Set.univ ↔
        Set.range a.left ⊆ Set.range (nonspecialDivisorSchemeι k X).left := by
  have h : Set.range (nonspecialDivisorSchemeι k X).left =
    relativePicardNonspecialLocus f (universalAbelClass k X) :=
      (nonspecialDivisorOpens k X).range_ι
  rw [h, relativePicardNonspecialLocus_map, Set.preimage_eq_univ_iff]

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

/-- The universal nonspecial divisor class is nonspecial at every point. -/
@[simp]
theorem relativePicardNonspecialLocus_nonspecialDivisorClass :
    relativePicardNonspecialLocus f (nonspecialDivisorClass k X) = Set.univ :=
  (locus_eq_univ_iff k X _).2 subset_rfl

/-- Pullbacks of the universal nonspecial divisor class along distinct morphisms are distinct. -/
theorem map_nonspecialDivisorClass_injective (T : Over (Spec (.of k))) :
    Function.Injective fun a : T ⟶ nonspecialDivisorScheme k X ↦
      (relativePicardPresheaf f).map a.op (nonspecialDivisorClass k X) := by
  intro a b hab
  have hloc : relativePicardNonspecialLocus f
      ((relativePicardPresheaf f).map a.op (nonspecialDivisorClass k X)) = Set.univ := by
    rw [relativePicardNonspecialLocus_map, relativePicardNonspecialLocus_nonspecialDivisorClass,
      Set.preimage_univ]
  have h := (existsUnique_abelMap_app_eq_of_relativePicardNonspecialLocus_eq_univ hloc).unique
    (((map_nonspecialDivisorClass k X a).trans (map_universalAbelClass k X _)).symm)
    (((map_nonspecialDivisorClass k X b).trans (map_universalAbelClass k X _)).symm.trans hab.symm)
  have h' := (divisorRep k X).homEquiv.injective h
  apply Over.OverMorphism.ext
  rw [← cancel_mono (nonspecialDivisorSchemeι k X).left]
  exact congrArg (·.left) h'

/-- Every relative Picard class which is nonspecial at every point is a pullback of the universal
nonspecial divisor class. -/
theorem exists_map_nonspecialDivisorClass_eq {T : Over (Spec (.of k))}
    {x : (relativePicardPresheaf f).obj (op T)}
    (hx : relativePicardNonspecialLocus f x = Set.univ) :
    ∃ a : T ⟶ nonspecialDivisorScheme k X,
      (relativePicardPresheaf f).map a.op (nonspecialDivisorClass k X) = x := by
  obtain ⟨D, hD, -⟩ := existsUnique_abelMap_app_eq_of_relativePicardNonspecialLocus_eq_univ hx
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

private theorem map_comp_nonspecialDivisorClass {T W : Over (Spec (.of k))} (a : W ⟶ T)
    (b : T ⟶ nonspecialDivisorScheme k X) :
    (relativePicardPresheaf f).map (a ≫ b).op (nonspecialDivisorClass k X) =
      (relativePicardPresheaf f).map a.op
        ((relativePicardPresheaf f).map b.op (nonspecialDivisorClass k X)) := by
  simp

/-- On a smooth proper geometrically connected curve over a field, the scheme of nonspecial divisors
of degree the genus represents the functor of the relative Picard classes which are rank-one
nonspecial at every point. The universal element is the class of the universal divisor. -/
def nonspecialDivisorSchemeRepresentableBy :
    (relativePicardNonspecialSubfunctor f).toFunctor.RepresentableBy
      (nonspecialDivisorScheme k X) where
  homEquiv {T} := Equiv.ofBijective
    (fun a ↦ ⟨(relativePicardPresheaf f).map a.op (nonspecialDivisorClass k X),
      (relativePicardNonspecialSubfunctor f).map a.op
        (relativePicardNonspecialLocus_nonspecialDivisorClass k X)⟩)
    ⟨fun _ _ h ↦ map_nonspecialDivisorClass_injective k X T (congrArg Subtype.val h),
      fun x ↦ (exists_map_nonspecialDivisorClass_eq k X x.property).imp fun _ h ↦ Subtype.ext h⟩
  homEquiv_comp a b := Subtype.ext (map_comp_nonspecialDivisorClass k X a b)

/-- The representation sends a morphism to the pullback of the universal nonspecial class. -/
theorem nonspecialDivisorSchemeRepresentableBy_homEquiv_apply_val {T : Over (Spec (.of k))}
    (a : T ⟶ nonspecialDivisorScheme k X) :
    ((nonspecialDivisorSchemeRepresentableBy k X).homEquiv a).val =
      (relativePicardPresheaf f).map a.op (nonspecialDivisorClass k X) := by
  rfl

end Curve

end

end TauCeti.AlgebraicGeometry
