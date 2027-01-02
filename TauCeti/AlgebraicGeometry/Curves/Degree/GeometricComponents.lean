/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IntersectionNumber.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.RelativelyAmple.AmpleLocus
public import TauCeti.AlgebraicGeometry.Morphisms.RelativeDimension
import TauCeti.AlgebraicGeometry.Curves.Degree.Components
import TauCeti.AlgebraicGeometry.Fibers.Composition

/-!
# The degree criterion for ampleness on geometric components

Let `X` be a proper scheme of dimension at most one over a field `k`, possibly reducible and
nonreduced. A line bundle on `X` is ample if and only if it has positive degree on every
irreducible component of dimension one
(`LineBundleClass.isAmple_iff_forall_irreducibleComponents_intersectionNumber_pos`).
The components of `X` may split after an extension of the base field, and the degrees on the
pieces are what a family of curves sees on its geometric fibres. This file states the criterion
after such an extension and in a family.

* For an extension `K` of `k`, a line bundle on `X` is ample if and only if its pullback to the
  base change `X_K` has positive degree on every irreducible component of `X_K` of dimension one
  (`LineBundleClass.isAmple_iff_forall_irreducibleComponents_intersectionNumber_pos_of_isPullback`).
  For `K` algebraically closed these are the one-dimensional geometric irreducible components of
  `X`. Ampleness passes to `X_K` because `X_K ⟶ X` is affine, and descends because `k → K` is
  faithfully flat.
* For a proper morphism `f : X ⟶ S` of finite presentation, a point `x : Spec Ω ⟶ S` with values
  in a field, along which the fibre of `f` has dimension at most one, lies in the ample locus of a
  line bundle exactly when the line bundle has positive degree on every one-dimensional
  irreducible component of that fibre
  (`LineBundleClass.mem_ampleLocus_iff_forall_irreducibleComponents_intersectionNumber_pos`).
  The other fibres of `f` may have any dimension.
* Hence, if `f` moreover has relative dimension at most one, a line bundle on `X` is relatively
  ample exactly when it has positive degree on every one-dimensional irreducible component of
  every geometric fibre
  (`LineBundleClass.isRelativelyAmple_iff_forall_irreducibleComponents_intersectionNumber_pos`).
  Neither flatness of `f` nor a Noetherian hypothesis on `S` is needed.

The total degree does not detect ampleness: on two lines meeting in a point, a line bundle of
degrees `1` and `0` on the two lines has total degree `1` and is not ample.

## References

* [The Stacks Project, Tag 0B5Y](https://stacks.math.columbia.edu/tag/0B5Y), the
  degree criterion on a proper scheme of dimension at most one over a field.
* [The Stacks Project, Tag 0D2P](https://stacks.math.columbia.edu/tag/0D2P): ampleness of a line
  bundle relative to the base is local on the base in the fpqc topology.
* A. Grothendieck, *EGA IV₃*, 9.6.4, for the ample locus of a proper morphism of finite
  presentation.
-/

public section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
open AlgebraicGeometry.Scheme.IdealSheafData

universe u

namespace TauCeti.AlgebraicGeometry.LineBundleClass

section Family

variable {X S : Scheme.{u}} (a : LineBundleClass X) {f : X ⟶ S} [IsProper f]
  [LocallyOfFinitePresentation f]

/-- **The ample locus of a family with a fibre of dimension at most one.** Let `f : X ⟶ S` be
proper and of finite presentation, and let `Y` be the fibre of `f` along a point `x : Spec Ω ⟶ S`
with values in a field `Ω`. If `Y` has dimension at most one, the image of `x` lies in the ample
locus of a line-bundle class `a` on `X` exactly when the pullback of `a` to `Y` has positive
degree on every irreducible component of `Y` of dimension one, with its reduced structure. The
other fibres of `f` may have any dimension. -/
theorem mem_ampleLocus_iff_forall_irreducibleComponents_intersectionNumber_pos
    {Ω : Type u} [Field Ω] {Y : Scheme.{u}}
    [Y.Over (Spec (.of Ω))] {g : Y ⟶ X} {x : Spec (.of Ω) ⟶ S}
    (H : IsPullback g (Y ↘ Spec (.of Ω)) f x) (hY : topologicalKrullDim Y ≤ 1)
    (p : Spec (.of Ω)) :
    x p ∈ ampleLocus f a ↔ ∀ Z : Closeds Y, (Z : Set Y) ∈ irreducibleComponents Y →
      topologicalKrullDim (vanishingIdeal Z).subscheme = 1 →
        0 < intersectionNumber Ω (vanishingIdeal Z).subschemeι (pullback g a) := by
  have : IsProper (Y ↘ Spec (.of Ω)) := MorphismProperty.of_isPullback H inferInstance
  rw [mem_ampleLocus, ← isAmple_pullback_fiberι_iff_of_isPullback H a p,
    isAmple_pullback_iff_of_isIso,
    isAmple_iff_forall_irreducibleComponents_intersectionNumber_pos (k := Ω) _ hY]

variable (f) in
/-- **Relative ampleness on a family of curves is positivity on geometric components.** Let
`f : X ⟶ S` be proper, of finite presentation and of relative dimension at most one. A
line-bundle class on `X` is relatively ample exactly when, on the fibre of `f` along every
geometric point `x : Spec Ω ⟶ S` with `Ω` algebraically closed, its pullback has positive degree
on every irreducible component of dimension one, with its reduced structure. -/
theorem isRelativelyAmple_iff_forall_irreducibleComponents_intersectionNumber_pos
    [RelativeDimensionLE 1 f] :
    a.IsRelativelyAmple f ↔
      ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ S) (Y : Scheme.{u})
        [Y.Over (Spec (.of Ω))] (g : Y ⟶ X), IsPullback g (Y ↘ Spec (.of Ω)) f x →
          ∀ Z : Closeds Y, (Z : Set Y) ∈ irreducibleComponents Y →
            topologicalKrullDim (vanishingIdeal Z).subscheme = 1 →
              0 < intersectionNumber Ω (vanishingIdeal Z).subschemeι (pullback g a) := by
  rw [← ampleLocus_eq_top_iff]
  -- A fibre of `f` has dimension at most one, by `RelativeDimensionLE.of_isPullback`.
  refine ⟨fun h Ω _ _ x Y _ g H ↦ ?_, fun h ↦ top_unique fun s _ ↦ ?_⟩
  · obtain ⟨p⟩ : Nonempty (Spec (.of Ω)) := inferInstance
    exact (a.mem_ampleLocus_iff_forall_irreducibleComponents_intersectionNumber_pos H
      ((relativeDimensionLE_iff_of_field _).mp (.of_isPullback H)) p).mp (h ▸ Opens.mem_top _)
  · -- The fibre along the geometric point over `s`.
    let x := S.fromSpecAlgebraicClosure s
    let : (Limits.pullback f x).Over (Spec (.of (AlgebraicClosure (S.residueField s)))) :=
      ⟨pullback.snd f x⟩
    have H := IsPullback.of_hasPullback f x
    obtain ⟨p⟩ : Nonempty (Spec (.of (AlgebraicClosure (S.residueField s)))) := inferInstance
    have hp := (a.mem_ampleLocus_iff_forall_irreducibleComponents_intersectionNumber_pos H
      ((relativeDimensionLE_iff_of_field _).mp (.of_isPullback H)) p).mpr (h _ x _ _ H)
    rwa [S.fromSpecAlgebraicClosure_apply] at hp

end Family

section Field

variable {k K : Type u} [Field k] [Field K] {X Y : Scheme.{u}} [Y.Over (Spec (.of K))]
  {f : X ⟶ Spec (.of k)} [IsProper f] {x : Spec (.of K) ⟶ Spec (.of k)} {g : Y ⟶ X}

/-- **The degree criterion on geometric components.** Let `f : X ⟶ Spec k` be proper, with `k` a
field and `X` of dimension at most one, let `x : Spec K ⟶ Spec k` be a morphism with `K` a field,
for instance an algebraic closure of `k`, and let `g : Y ⟶ X` be the base change of `x` along `f`.
A line-bundle class on `X` is ample if and only if its pullback to `Y` has positive degree on
every irreducible component of `Y` of dimension one, with its reduced structure. -/
theorem isAmple_iff_forall_irreducibleComponents_intersectionNumber_pos_of_isPullback
    (a : LineBundleClass X) (H : IsPullback g (Y ↘ Spec (.of K)) f x)
    (hX : topologicalKrullDim X ≤ 1) :
    a.IsAmple ↔ ∀ Z : Closeds Y, (Z : Set Y) ∈ irreducibleComponents Y →
      topologicalKrullDim (vanishingIdeal Z).subscheme = 1 →
        0 < intersectionNumber K (vanishingIdeal Z).subschemeι (pullback g a) := by
  have : RelativeDimensionLE 1 f := (relativeDimensionLE_iff_of_field f).mpr hX
  simpa only [mem_ampleLocus, isAmple_pullback_iff_of_isIso] using
    a.mem_ampleLocus_iff_forall_irreducibleComponents_intersectionNumber_pos H
      ((relativeDimensionLE_iff_of_field _).mp (.of_isPullback H)) default

end Field

end TauCeti.AlgebraicGeometry.LineBundleClass
