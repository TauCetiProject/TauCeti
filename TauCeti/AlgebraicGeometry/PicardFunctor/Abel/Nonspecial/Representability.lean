/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import TauCeti.AlgebraicGeometry.Curves.Genus.BaseChange
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.Basic
public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Basic
public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Nonspecial.Locus
import TauCeti.AlgebraicGeometry.Curves.Nonspecial.Twist
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.Smooth
import TauCeti.AlgebraicGeometry.Hilbert.RelativeDivisor
import TauCeti.AlgebraicGeometry.Morphisms.OpenImmersion
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.StandardSmooth
import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Degree
import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Nonspecial.Divisor

/-!
# The scheme of rank-one nonspecial divisors represents the rank-one nonspecial Picard classes

Let `X` be a smooth proper geometrically connected curve of genus `g` over a field `k`, and let `D`
be a scheme over `k` representing the functor of relative effective Cartier divisors of degree `d`,
such as the Hilbert scheme of finite closed subschemes of `X` of degree `d`
(`relativeEffectiveCartierDegreeSubfunctorRepresentableByHilbert`). Its rank-one nonspecial locus
(`rankOneNonspecialDivisorScheme`) is the open subscheme of the divisors `E` for which `𝒪(E)` has a
one-dimensional space of global sections and vanishing first cohomology. By Riemann–Roch it is
empty unless `d = g`.

By the Abel map, for `d = g` this open subscheme represents the functor of the classes in
`Pic(X_T) / Pic(T)` which are rank-one nonspecial at every point of `T`
(`relativePicardRankOneNonspecialSubfunctor`, `rankOneNonspecialDivisorSchemeRepresentableBy`). This
holds over every field `k`, for every scheme `T` over `k`, without a rational point on `X`. The open
subscheme is the locus of `D` where the class of the universal divisor is rank-one nonspecial
(`range_rankOneNonspecialDivisorSchemeι`), and the universal class pulls back to the Abel class of
the classified divisor (`map_rankOneNonspecialDivisorClass_eq_abelMap`). For `d = g` the open
subscheme is nonempty (`nonempty_rankOneNonspecialDivisorScheme`).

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

section Curve

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [IsProper (X ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
  [GeometricallyConnected (X ↘ Spec (.of k))]

local notation "f" => (X ↘ Spec (CommRingCat.of k))

variable {d : ℕ} {D : Over (Spec (.of k))}
  (rD : (relativeEffectiveCartierDegreeSubfunctor (X ↘ Spec (.of k)) d).toFunctor.RepresentableBy
    D)

/-- The Abel class of the universal divisor of degree `d`. -/
private def universalAbelClass : (relativePicardPresheaf f).obj (op D) :=
  (abelMap f).app (op D) (ULift.up (rD.homEquiv (𝟙 D)).val)

omit [GeometricallyConnected f] in
private theorem map_universalAbelClass {T : Over (Spec (.of k))} (a : T ⟶ D) :
    (relativePicardPresheaf f).map a.op (universalAbelClass rD) =
      (abelMap f).app (op T) (ULift.up (rD.homEquiv a).val) :=
  relativePicardPresheaf_map_abelMap_homEquiv_id f rD a

/-- The open subset of the divisor scheme where the universal divisor is rank-one
nonspecial. -/
private def rankOneNonspecialDivisorOpens : D.left.Opens :=
  ⟨relativePicardRankOneNonspecialLocus f (universalAbelClass rD),
    isOpen_relativePicardRankOneNonspecialLocus _⟩

/-- The scheme of rank-one nonspecial effective divisors of degree `d` on a smooth proper
geometrically connected curve: the open subscheme of a scheme `D` representing the effective
divisors of degree `d`, on which the universal divisor `E` has `h⁰(𝒪(E)) = 1` and `h¹(𝒪(E)) = 0`. -/
def rankOneNonspecialDivisorScheme : Over (Spec (.of k)) :=
  Over.mk ((rankOneNonspecialDivisorOpens rD).ι ≫ D.hom)

/-- The inclusion of the rank-one nonspecial locus in the scheme of effective divisors. -/
def rankOneNonspecialDivisorSchemeι : rankOneNonspecialDivisorScheme rD ⟶ D :=
  Over.homMk (rankOneNonspecialDivisorOpens rD).ι

/-- The rank-one nonspecial divisors form an open subscheme of the scheme of effective divisors. -/
instance isOpenImmersion_rankOneNonspecialDivisorSchemeι_left :
    IsOpenImmersion (rankOneNonspecialDivisorSchemeι rD).left :=
  inferInstanceAs (IsOpenImmersion (rankOneNonspecialDivisorOpens rD).ι)

/-- The scheme of rank-one nonspecial divisors of degree `d` is smooth over the ground field, of
relative dimension `d`. -/
theorem smoothOfRelativeDimension_rankOneNonspecialDivisorScheme :
    SmoothOfRelativeDimension d (rankOneNonspecialDivisorScheme rD).hom := by
  have h := smoothOfRelativeDimension_of_representableBy_relativeEffectiveCartierDegreeSubfunctor d
    (fun _ _ ↦ inferInstance) rD
  exact IsZariskiLocalAtSource.comp h (rankOneNonspecialDivisorOpens rD).ι

/-- The scheme of rank-one nonspecial divisors is the locus of the scheme of effective divisors
where the Abel class of the universal divisor is rank-one nonspecial. -/
theorem range_rankOneNonspecialDivisorSchemeι :
    Set.range (rankOneNonspecialDivisorSchemeι rD).left = relativePicardRankOneNonspecialLocus f
      ((abelMap f).app (op D) (ULift.up (rD.homEquiv (𝟙 D)).val)) :=
  (rankOneNonspecialDivisorOpens rD).range_ι

/-- The Abel class of the divisor classified by `a : T ⟶ D` is rank-one nonspecial at the points of
`T` which `a` sends to the scheme of rank-one nonspecial divisors. -/
theorem relativePicardRankOneNonspecialLocus_abelMap_app_homEquiv {T : Over (Spec (.of k))}
    (a : T ⟶ D) :
    relativePicardRankOneNonspecialLocus f
        ((abelMap f).app (op T) (ULift.up (rD.homEquiv a).val)) =
      a.left ⁻¹' Set.range (rankOneNonspecialDivisorSchemeι rD).left := by
  rw [← map_universalAbelClass, relativePicardRankOneNonspecialLocus_map,
    range_rankOneNonspecialDivisorSchemeι, universalAbelClass]

/-- The class in the relative Picard presheaf of the universal rank-one nonspecial divisor. -/
def rankOneNonspecialDivisorClass :
    (relativePicardPresheaf f).obj (op (rankOneNonspecialDivisorScheme rD)) :=
  (relativePicardPresheaf f).map (rankOneNonspecialDivisorSchemeι rD).op (universalAbelClass rD)

/-- The pullback of the universal rank-one nonspecial divisor class along `a` is the Abel class of
the divisor classified by `a ≫ rankOneNonspecialDivisorSchemeι rD`. -/
theorem map_rankOneNonspecialDivisorClass_eq_abelMap {T : Over (Spec (.of k))}
    (a : T ⟶ rankOneNonspecialDivisorScheme rD) :
    (relativePicardPresheaf f).map a.op (rankOneNonspecialDivisorClass rD) =
      (abelMap f).app (op T)
        (ULift.up (rD.homEquiv (a ≫ rankOneNonspecialDivisorSchemeι rD)).val) := by
  rw [← map_universalAbelClass]
  simp [rankOneNonspecialDivisorClass]

/-- The universal rank-one nonspecial divisor class is rank-one nonspecial at every point. -/
@[simp]
theorem relativePicardRankOneNonspecialLocus_rankOneNonspecialDivisorClass :
    relativePicardRankOneNonspecialLocus f (rankOneNonspecialDivisorClass rD) = Set.univ := by
  rw [rankOneNonspecialDivisorClass, map_universalAbelClass,
    relativePicardRankOneNonspecialLocus_abelMap_app_homEquiv, Set.preimage_range]

variable (hd : X.genus k = d)

include hd in
/-- Pullbacks of the universal rank-one nonspecial divisor class of degree the genus along distinct
morphisms are distinct. -/
theorem map_rankOneNonspecialDivisorClass_injective (T : Over (Spec (.of k))) :
    Function.Injective fun a : T ⟶ rankOneNonspecialDivisorScheme rD ↦
      (relativePicardPresheaf f).map a.op (rankOneNonspecialDivisorClass rD) := by
  subst hd
  intro a b hab
  have hloc : relativePicardRankOneNonspecialLocus f
      ((relativePicardPresheaf f).map a.op (rankOneNonspecialDivisorClass rD)) = Set.univ := by
    simp
  have h := (existsUnique_abelMap_app_eq_of_relativePicardRankOneNonspecialLocus_eq_univ
    hloc).unique (map_rankOneNonspecialDivisorClass_eq_abelMap rD a).symm
    ((map_rankOneNonspecialDivisorClass_eq_abelMap rD b).symm.trans hab.symm)
  have h' := rD.homEquiv.injective h
  apply Over.OverMorphism.ext
  rw [← cancel_mono (rankOneNonspecialDivisorSchemeι rD).left]
  exact congrArg (·.left) h'

include hd in
/-- Every relative Picard class which is rank-one nonspecial at every point is a pullback of the
universal rank-one nonspecial divisor class of degree the genus. -/
theorem exists_map_rankOneNonspecialDivisorClass_eq {T : Over (Spec (.of k))}
    {x : (relativePicardPresheaf f).obj (op T)}
    (hx : relativePicardRankOneNonspecialLocus f x = Set.univ) :
    ∃ a : T ⟶ rankOneNonspecialDivisorScheme rD,
      (relativePicardPresheaf f).map a.op (rankOneNonspecialDivisorClass rD) = x := by
  subst hd
  obtain ⟨E, hE, -⟩ :=
    existsUnique_abelMap_app_eq_of_relativePicardRankOneNonspecialLocus_eq_univ hx
  let b : T ⟶ D := rD.homEquiv.symm E
  have hb : (abelMap f).app (op T) (ULift.up (rD.homEquiv b).val) = x := by
    rw [Equiv.apply_symm_apply, hE]
  have hr : Set.range b.left ⊆ Set.range (rankOneNonspecialDivisorSchemeι rD).left := by
    rw [← Set.preimage_eq_univ_iff, ← relativePicardRankOneNonspecialLocus_abelMap_app_homEquiv,
      hb, hx]
  let a : T ⟶ rankOneNonspecialDivisorScheme rD :=
    (overHomEquivOfIsOpenImmersion (rankOneNonspecialDivisorSchemeι rD)).symm ⟨b, hr⟩
  have ha : a ≫ rankOneNonspecialDivisorSchemeι rD = b :=
    overHomEquivOfIsOpenImmersion_symm_comp _ ⟨b, hr⟩
  exact ⟨a, by rw [map_rankOneNonspecialDivisorClass_eq_abelMap, ha, hb]⟩

include hd in
/-- On a smooth proper geometrically connected curve of genus `g` over a field, the open scheme of
effective divisors `E` of degree `g` with `h⁰(𝒪(E)) = 1` and `h¹(𝒪(E)) = 0` is nonempty. No rational
point is assumed. -/
theorem nonempty_rankOneNonspecialDivisorScheme :
    Nonempty (rankOneNonspecialDivisorScheme rD).left := by
  -- Over a separable closure `K`, some line bundle has `h⁰ = 1` and `h¹ = 0`.
  let K := SeparableClosure k
  let g : Spec (.of K) ⟶ Spec (.of k) := Spec.algebraMap k K
  let _ : (pullback g f).Over (Spec (.of K)) := ⟨pullback.fst _ _⟩
  have : IsProper (pullback g f ↘ Spec (.of K)) := inferInstanceAs (IsProper (pullback.fst g f))
  have : SmoothOfRelativeDimension 1 (pullback g f ↘ Spec (.of K)) :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.fst g f))
  have : GeometricallyConnected (pullback g f ↘ Spec (.of K)) :=
    inferInstanceAs (GeometricallyConnected (pullback.fst g f))
  have := QuasiCompact.compactSpace_of_compactSpace (pullback g f ↘ Spec (.of K))
  have := quasiSeparatedSpace_of_quasiSeparated (pullback g f ↘ Spec (.of K))
  obtain ⟨L, h₀, h₁⟩ := InvertibleSheaf.exists_nonspecial_finrank_cohomology_zero_eq_one
    (k := K) (X := pullback g f)
  have hL : relativePicardRankOneNonspecialLocus f (T := Over.mk g)
      (QuotientGroup.mk (LineBundleClass.mk L)) = Set.univ :=
    (relativePicardRankOneNonspecialLocus_mk f (T := Over.mk g) L).trans
      (L.rankOneNonspecialLocus_eq_univ_of_field h₀ h₁)
  obtain ⟨e, -⟩ := exists_map_rankOneNonspecialDivisorClass_eq rD hd hL
  obtain ⟨y⟩ : Nonempty (Spec (.of K)) := inferInstance
  exact ⟨e.left y⟩

/-- On a smooth proper geometrically connected curve over a field, the scheme of rank-one nonspecial
divisors of degree the genus represents the functor of the relative Picard classes which are
rank-one nonspecial at every point. The universal element is the class of the universal divisor. -/
def rankOneNonspecialDivisorSchemeRepresentableBy :
    (relativePicardRankOneNonspecialSubfunctor f).toFunctor.RepresentableBy
      (rankOneNonspecialDivisorScheme rD) where
  homEquiv {T} := Equiv.ofBijective
    (fun a ↦ ⟨(relativePicardPresheaf f).map a.op (rankOneNonspecialDivisorClass rD),
      (relativePicardRankOneNonspecialSubfunctor f).map a.op
        ((mem_relativePicardRankOneNonspecialSubfunctor_obj_iff f).mpr
          (relativePicardRankOneNonspecialLocus_rankOneNonspecialDivisorClass rD))⟩)
    ⟨fun _ _ h ↦ map_rankOneNonspecialDivisorClass_injective rD hd T (congrArg Subtype.val h),
      fun x ↦ (exists_map_rankOneNonspecialDivisorClass_eq rD hd
        ((mem_relativePicardRankOneNonspecialSubfunctor_obj_iff f).mp x.property)).imp
          fun _ h ↦ Subtype.ext h⟩
  homEquiv_comp a b :=
    Subtype.ext (Functor.map_comp_apply (relativePicardPresheaf f) b.op a.op _)

/-- The representation sends a morphism to the pullback of the universal nonspecial class. -/
theorem rankOneNonspecialDivisorSchemeRepresentableBy_homEquiv_apply_val {T : Over (Spec (.of k))}
    (a : T ⟶ rankOneNonspecialDivisorScheme rD) :
    ((rankOneNonspecialDivisorSchemeRepresentableBy rD hd).homEquiv a).val =
      (relativePicardPresheaf f).map a.op (rankOneNonspecialDivisorClass rD) :=
  (rfl)

end Curve

end

end TauCeti.AlgebraicGeometry
