/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Restriction
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.EulerCharacteristic
import TauCeti.AlgebraicGeometry.IdealSheaf.SubschemeMap
import TauCeti.AlgebraicGeometry.IntersectionNumber.ProjectionFormula
import TauCeti.AlgebraicGeometry.LineBundle.BaseChange
import TauCeti.AlgebraicGeometry.LineBundle.LocalRing
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank

/-!
# Fibre classes on a surface

Let `X` be a projective scheme over a field `k`, for instance a surface, and let `f : X ⟶ C` be a
morphism to a scheme `C`, typically a curve. If `D = V(I)` is a closed subscheme of `C` whose
inverse image `F = f⁻¹ D = V(I.comap f)` is an effective Cartier divisor of dimension at most one,
then `F` is a union of fibres of `f`, and every class pulled back from `C` is trivial on `F` as soon
as it is trivial on `D`. Since the surface intersection with `𝒪_X(F)` is the degree on `F`, such a
class meets `F` trivially:

`𝒪_X(F) · f^* b = 0` whenever `b` restricts trivially to `D`.

When `D` is an effective Cartier divisor on `C` with trivial Picard group, for instance a
`k`-rational point, a closed point, or any finite set of closed points of a curve, the class
`𝒪_X(F) = f^* 𝒪_C(D)` is itself pulled back from `C`, so two such fibres of `f` do not meet
numerically, and in particular a fibre class is isotropic: `F · F = 0`.

Curves on `X` meet pulled-back classes through their own degree. A section `σ` of `f` meets
`f^* b` in the degree of `b` on `C`, and so meets the fibre over a `k`-rational point once. A curve
`i : C ⟶ X` whose composite with `g : X ⟶ C'` is finite flat of rank `n` meets `g^* b` in `n`
times the degree of `b` on `C'`, and so meets the fibre of `g` over a `k`-rational point `n` times.

For a product `X = C ×_k C'` of schemes over `k`, with projections `f` and `g`, the fibre
`F₁ = f⁻¹(P)` over a `k`-rational point `P` of `C` is a copy of `C'`, on which `g` restricts to an
isomorphism. The surface intersection of `𝒪_X(F₁)` with a class pulled back from `C'` is therefore
its degree on `C'`. For `k`-rational points `P` of `C` and `P'` of `C'`, the two fibre classes
`F₁ = {P} × C'` and `F₂ = C × {P'}` satisfy

`F₁ · F₁ = 0`, `F₂ · F₂ = 0`, `F₁ · F₂ = 1`,

the intersection table of the two rulings of `ℙ¹ ×_k ℙ¹`, and of the vertical and horizontal fibre
classes of a product of curves used in the proof of the Weil bound via surfaces. In that proof the
diagonal of `C ×_k C` is a section of both projections, and the graph of the `q`-power Frobenius
is a section of the first projection covering the second factor with rank `q`, so the results on
curves give their intersections with `F₁` and `F₂`.

## Main results

* `Chow.classIntersectionNumber_inv_mk_toInvertibleSheaf_pullback_eq_zero`:
  `𝒪_X(f⁻¹ D) · f^* b = 0` when `b` is trivial on `D`.
* `Chow.classIntersectionNumber_inv_mk_toInvertibleSheaf_comap_eq_zero` and
  `Chow.classIntersectionNumber_inv_mk_toInvertibleSheaf_comap_self_eq_zero`: two fibres over
  effective Cartier divisors meet trivially when the first divisor has trivial Picard group; in
  particular `F · F = 0`.
* `Chow.classIntersectionNumber_inv_mk_toInvertibleSheaf_ker_pullback_of_comp_eq_id` and
  `Chow.classIntersectionNumber_inv_mk_toInvertibleSheaf_ker_comap_eq_one_of_comp_eq_id`: a
  section `σ` of `f` has `σ(C) · f^* b = deg b`, and meets the fibre over a rational point once.
* `Chow.classIntersectionNumber_inv_mk_toInvertibleSheaf_ker_pullback_of_finrank_eq` and
  `Chow.classIntersectionNumber_inv_mk_toInvertibleSheaf_ker_comap_eq_of_finrank_eq`: a curve
  mapping to `C'` finitely and flatly with rank `n` has `i(C) · g^* b = n · deg b`, and meets the
  fibre over a rational point `n` times.
* `Chow.classIntersectionNumber_inv_mk_toInvertibleSheaf_pullback_inv_of_isPullback`: on a product
  `C ×_k C'`, the fibre over a rational point of `C` pairs with `g^* a` as the degree of `a` on
  `C'`.
* `Chow.classIntersectionNumber_inv_mk_toInvertibleSheaf_self_eq_zero_of_isPullback` and
  `Chow.classIntersectionNumber_inv_mk_toInvertibleSheaf_comap_comap_eq_one_of_isPullback`: the
  fibre classes over rational points of the two factors satisfy `F₁ · F₁ = 0` and `F₁ · F₂ = 1`;
  applied to the flipped square, the first also gives `F₂ · F₂ = 0`.

## References

* R. Hartshorne, *Algebraic Geometry*, Chapter V, Section 1 (Example 1.4.3 for `ℙ¹ × ℙ¹`) and
  Exercise 1.10 (the fibre classes of a product of curves in the proof of the Weil bound).
* J. S. Milne, *Algebraic Geometry*, Chapter 11, Example 11.55.
* The vanishing of the self-intersection of a fibre over a closed point follows the private lemma
  `fiber_self_intersection` in
  [QPainleve's elementary transformations of rulings](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/Chow/RationalSurface/Ruling/ElementaryTransform.lean)
  (Apache-2.0), here for an arbitrary morphism and an arbitrary closed subscheme of the target.
-/

public section

open CategoryTheory Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

noncomputable section

namespace TauCeti.AlgebraicGeometry.Chow

section Fiber

variable (k : Type u) [Field k] {X C : Scheme.{u}} [X.Over (Spec (.of k))] [X.IsProjectiveOver k]
  (f : X ⟶ C) {I : C.IdealSheafData} (hF : (I.comap f).IsEffectiveCartier)

/-- **A divisor made of fibres meets pulled-back classes trivially.** Let `f : X ⟶ C` be a morphism
from a projective scheme over `k`, and `D = V(I)` a closed subscheme of `C` whose inverse image
`F = V(I.comap f)` is an effective Cartier divisor of dimension at most one. If a line-bundle class
`b` on `C` restricts trivially to `D`, then `𝒪_X(F) · f^* b = 0`: the restriction of `f^* b` to `F`
is pulled back from `D`. -/
theorem classIntersectionNumber_inv_mk_toInvertibleSheaf_pullback_eq_zero
    (hdim : topologicalKrullDim (I.comap f).subscheme ≤ 1) {b : LineBundleClass C}
    (hb : LineBundleClass.pullback I.subschemeι b = 1) :
    classIntersectionNumber k X (LineBundleClass.mk hF.toInvertibleSheaf)⁻¹
      (LineBundleClass.pullback f b) = 0 := by
  have h := classIntersectionNumber_inv_mk_toInvertibleSheaf_inv k (I.comap f) hF hdim
    (LineBundleClass.pullback f b⁻¹)
  rw [LineBundleClass.intersectionNumber_pullback,
    ← Scheme.IdealSheafData.subschemeMap_subschemeι _ I f (I.le_map_comap f),
    LineBundleClass.intersectionNumber_def, ← LineBundleClass.pullback_comp,
    LineBundleClass.pullback_inv I.subschemeι, hb, inv_one, LineBundleClass.pullback_one,
    LineBundleClass.eulerDegree_one, neg_zero, LineBundleClass.pullback_inv, inv_inv] at h
  exact h

/-- **Fibres over divisors with trivial Picard group do not meet numerically.** Let `f : X ⟶ C` be
a morphism from a projective scheme over `k`, let `D = V(I)` be a closed subscheme of `C` with
trivial Picard group, for instance a point or a finite set of closed points, whose inverse image
`F = V(I.comap f)` is an effective Cartier divisor of dimension at most one, and let `D' = V(J)` be
an effective Cartier divisor of `C` whose inverse image `F' = V(J.comap f)` is an effective Cartier
divisor. Then `F · F' = 0`, since `𝒪_X(F') = f^* 𝒪_C(D')` is trivial on `F`. -/
theorem classIntersectionNumber_inv_mk_toInvertibleSheaf_comap_eq_zero
    (hdim : topologicalKrullDim (I.comap f).subscheme ≤ 1)
    [Subsingleton (LineBundleClass I.subscheme)] {J : C.IdealSheafData} (hJ : J.IsEffectiveCartier)
    (hF' : (J.comap f).IsEffectiveCartier) :
    classIntersectionNumber k X (LineBundleClass.mk hF.toInvertibleSheaf)⁻¹
      (LineBundleClass.mk hF'.toInvertibleSheaf)⁻¹ = 0 := by
  rw [← hJ.pullback_mk_toInvertibleSheaf hF', ← LineBundleClass.pullback_inv]
  exact classIntersectionNumber_inv_mk_toInvertibleSheaf_pullback_eq_zero k f hF hdim
    (Subsingleton.elim _ _)

/-- **A fibre class is isotropic.** Let `f : X ⟶ C` be a morphism from a projective scheme over
`k`, and `D = V(I)` an effective Cartier divisor of `C` with trivial Picard group, for instance a
closed point of a regular curve, whose inverse image `F = V(I.comap f)` is an effective Cartier
divisor of dimension at most one, such as the fibre of a fibration of a surface over a curve. Then
`F · F = 0`. -/
theorem classIntersectionNumber_inv_mk_toInvertibleSheaf_comap_self_eq_zero
    (hdim : topologicalKrullDim (I.comap f).subscheme ≤ 1)
    [Subsingleton (LineBundleClass I.subscheme)] (hI : I.IsEffectiveCartier) :
    classIntersectionNumber k X (LineBundleClass.mk hF.toInvertibleSheaf)⁻¹
      (LineBundleClass.mk hF.toInvertibleSheaf)⁻¹ = 0 :=
  classIntersectionNumber_inv_mk_toInvertibleSheaf_comap_eq_zero k f hF hdim hI hF

end Fiber

section Curve

variable (k : Type u) [Field k] {X C C' : Scheme.{u}} [X.Over (Spec (.of k))]
  [X.IsProjectiveOver k] [C.Over (Spec (.of k))] [C'.Over (Spec (.of k))] [IsIntegral C]

/-- **A section meets pulled-back classes in their degree.** Let `f : X ⟶ C` be a morphism from a
projective scheme over `k` to an integral scheme `C` of dimension at most one, and let `σ` be a
section of `f` over `k` which is a closed immersion whose image `σ(C)` is an effective Cartier
divisor. Then for every line-bundle class `b` on `C`, `𝒪_X(σ(C)) · f^* b` is the degree of `b`.
For instance, the diagonal of `C ×_k C` and the graph of a morphism `C ⟶ C'` in `C ×_k C'` are
sections of the first projection. -/
theorem classIntersectionNumber_inv_mk_toInvertibleSheaf_ker_pullback_of_comp_eq_id
    (σ : C ⟶ X) [IsClosedImmersion σ] [σ.IsOver (Spec (.of k))] (hΓ : σ.ker.IsEffectiveCartier)
    {f : X ⟶ C} (hσ : σ ≫ f = 𝟙 C) (hC : topologicalKrullDim C ≤ 1) (b : LineBundleClass C) :
    classIntersectionNumber k X (LineBundleClass.mk hΓ.toInvertibleSheaf)⁻¹
      (LineBundleClass.pullback f b) = LineBundleClass.eulerDegree k b := by
  rw [classIntersectionNumber_inv_mk_ker k σ (comp_over σ (Spec (.of k))).symm hΓ hC,
    LineBundleClass.intersectionNumber_pullback, hσ, LineBundleClass.intersectionNumber_def,
    LineBundleClass.pullback_id]

/-- **A section meets the fibre over a rational point once.** Let `f : X ⟶ C` be a morphism from
a projective scheme over `k` to an integral scheme `C` of dimension at most one with
finite-dimensional `H⁰(C, 𝒪)` and `H¹(C, 𝒪)`, and let `σ` be a section of `f` as in
`Chow.classIntersectionNumber_inv_mk_toInvertibleSheaf_ker_pullback_of_comp_eq_id`. If `I` is an
effective Cartier divisor of `C` cutting out a `k`-rational point `P`, whose inverse image
`F = f⁻¹(P)` is an effective Cartier divisor, then `σ(C) · F = 1`. -/
theorem classIntersectionNumber_inv_mk_toInvertibleSheaf_ker_comap_eq_one_of_comp_eq_id
    [FiniteDimensional k (Cohomology (InvertibleSheaf.trivial C).obj 0)]
    [FiniteDimensional k (Cohomology (InvertibleSheaf.trivial C).obj 1)]
    (σ : C ⟶ X) [IsClosedImmersion σ] [σ.IsOver (Spec (.of k))] (hΓ : σ.ker.IsEffectiveCartier)
    {f : X ⟶ C} (hσ : σ ≫ f = 𝟙 C) (hC : topologicalKrullDim C ≤ 1) {I : C.IdealSheafData}
    [IsIso (I.subschemeι ≫ C ↘ Spec (.of k))] (hI : I.IsEffectiveCartier)
    (hF : (I.comap f).IsEffectiveCartier) :
    classIntersectionNumber k X (LineBundleClass.mk hΓ.toInvertibleSheaf)⁻¹
      (LineBundleClass.mk hF.toInvertibleSheaf)⁻¹ = 1 := by
  rw [← hI.pullback_mk_toInvertibleSheaf hF, ← LineBundleClass.pullback_inv,
    classIntersectionNumber_inv_mk_toInvertibleSheaf_ker_pullback_of_comp_eq_id k σ hΓ hσ hC,
    hI.eulerDegree_inv_mk_toInvertibleSheaf k I default, Scheme.Hom.finrank_eq_one_of_isIso]
  simp

variable [IsIntegral C'] [IsProper (C' ↘ Spec (.of k))] [RelativeDimensionLE 1 (C' ↘ Spec (.of k))]
  [FiniteDimensional k (Cohomology (InvertibleSheaf.trivial C).obj 0)]
  [FiniteDimensional k (Cohomology (InvertibleSheaf.trivial C).obj 1)]
  [FiniteDimensional k (Cohomology (InvertibleSheaf.trivial C').obj 0)]
  [FiniteDimensional k (Cohomology (InvertibleSheaf.trivial C').obj 1)]

/-- **A curve covering `C'` meets pulled-back classes in a multiple of their degree.** Let `X` be a
projective scheme over `k` with a morphism `g : X ⟶ C'` over `k` to an integral proper curve, and
let `i : C ⟶ X` be a closed immersion over `k` of an integral scheme of dimension at most one whose
image is an effective Cartier divisor. If `i ≫ g` is finite flat of constant rank `n`, then for
every line-bundle class `b` on `C'`, `𝒪_X(i(C)) · g^* b = n · deg b`. For instance the graph of
the `q`-power Frobenius of a curve over `𝔽_q` covers the second factor with `n = q`. -/
theorem classIntersectionNumber_inv_mk_toInvertibleSheaf_ker_pullback_of_finrank_eq
    (i : C ⟶ X) [IsClosedImmersion i] [i.IsOver (Spec (.of k))] (hΓ : i.ker.IsEffectiveCartier)
    (hC : topologicalKrullDim C ≤ 1) (g : X ⟶ C') [g.IsOver (Spec (.of k))] [IsFinite (i ≫ g)]
    [Flat (i ≫ g)] {n : ℕ} (hn : ∀ x, (i ≫ g).finrank x = n) (b : LineBundleClass C') :
    classIntersectionNumber k X (LineBundleClass.mk hΓ.toInvertibleSheaf)⁻¹
      (LineBundleClass.pullback g b) = n * LineBundleClass.eulerDegree k b := by
  rw [classIntersectionNumber_inv_mk_ker k i (comp_over i (Spec (.of k))).symm hΓ hC,
    LineBundleClass.intersectionNumber_pullback_of_finrank_eq k (i ≫ g) (𝟙 C') hn g
      (Category.comp_id _).symm,
    LineBundleClass.intersectionNumber_def, LineBundleClass.pullback_id]

/-- **A curve covering `C'` with degree `n` meets the fibre over a rational point `n` times.** In
the situation of `Chow.classIntersectionNumber_inv_mk_toInvertibleSheaf_ker_pullback_of_finrank_eq`,
let `I'` be an effective Cartier divisor of `C'` cutting out a `k`-rational point `P'`, whose
inverse image `F = g⁻¹(P')` is an effective Cartier divisor. Then `i(C) · F = n`. -/
theorem classIntersectionNumber_inv_mk_toInvertibleSheaf_ker_comap_eq_of_finrank_eq
    (i : C ⟶ X) [IsClosedImmersion i] [i.IsOver (Spec (.of k))] (hΓ : i.ker.IsEffectiveCartier)
    (hC : topologicalKrullDim C ≤ 1) (g : X ⟶ C') [g.IsOver (Spec (.of k))] [IsFinite (i ≫ g)]
    [Flat (i ≫ g)] {n : ℕ} (hn : ∀ x, (i ≫ g).finrank x = n) {I' : C'.IdealSheafData}
    [IsIso (I'.subschemeι ≫ C' ↘ Spec (.of k))] (hI' : I'.IsEffectiveCartier)
    (hF : (I'.comap g).IsEffectiveCartier) :
    classIntersectionNumber k X (LineBundleClass.mk hΓ.toInvertibleSheaf)⁻¹
      (LineBundleClass.mk hF.toInvertibleSheaf)⁻¹ = n := by
  rw [← hI'.pullback_mk_toInvertibleSheaf hF, ← LineBundleClass.pullback_inv,
    classIntersectionNumber_inv_mk_toInvertibleSheaf_ker_pullback_of_finrank_eq k i hΓ hC g hn,
    hI'.eulerDegree_inv_mk_toInvertibleSheaf k I' default, Scheme.Hom.finrank_eq_one_of_isIso]
  simp

end Curve

section Product

variable (k : Type u) [Field k] {X C C' : Scheme.{u}} [X.Over (Spec (.of k))] [X.IsProjectiveOver k]
  [C.Over (Spec (.of k))] [C'.Over (Spec (.of k))] {f : X ⟶ C} {g : X ⟶ C'}

/-- **The fibre of a product over a rational point pairs with classes as their degree.** Let
`X = C ×_k C'` be a projective scheme over `k`, the fibre product of `C` and `C'` over `k` with
projections `f` and `g`, and let `I` cut out a `k`-rational point `P` of `C`, that is let `V(I)` map
isomorphically to `Spec k`. If the fibre `F = f⁻¹(P)` is an effective Cartier divisor and `C'` has
dimension at most one, then `F` is a copy of `C'`, and for every line-bundle class `a` on `C'`,
`𝒪_X(F) · (g^* a)⁻¹` is minus the degree of `a` on `C'`. -/
theorem classIntersectionNumber_inv_mk_toInvertibleSheaf_pullback_inv_of_isPullback
    (h : IsPullback f g (C ↘ Spec (.of k)) (C' ↘ Spec (.of k))) [g.IsOver (Spec (.of k))]
    {I : C.IdealSheafData} [IsIso (I.subschemeι ≫ C ↘ Spec (.of k))]
    (hF : (I.comap f).IsEffectiveCartier) (hC' : topologicalKrullDim C' ≤ 1)
    (a : LineBundleClass C') :
    classIntersectionNumber k X (LineBundleClass.mk hF.toInvertibleSheaf)⁻¹
      (LineBundleClass.pullback g a)⁻¹ = -LineBundleClass.eulerDegree k a := by
  -- The fibre `F` is the base change of the rational point `V(I) ≅ Spec k` along `C' ⟶ Spec k`.
  have : IsIso ((I.comap f).subschemeι ≫ g) :=
    ((Scheme.IdealSheafData.isPullback_comap_subschemeι I f).flip.paste_vert h).isIso_snd_of_isIso
  have hdim : topologicalKrullDim (I.comap f).subscheme ≤ 1 := by
    rwa [((I.comap f).subschemeι ≫ g).homeomorph.isHomeomorph.topologicalKrullDim_eq]
  rw [classIntersectionNumber_inv_mk_toInvertibleSheaf_inv k _ hF hdim,
    LineBundleClass.intersectionNumber_pullback, LineBundleClass.intersectionNumber_def,
    LineBundleClass.eulerDegree_pullback_of_isIso _ (by
      rw [Category.assoc, comp_over g (Spec (.of k)),
        Scheme.IdealSheafData.over_eq_subschemeι_comp])]

/-- **The fibres of a product over rational points are isotropic.** Let `X = C ×_k C'` be a
projective scheme over `k`, the fibre product of `C` and `C'` over `k` with projections `f` and `g`,
let `C'` have dimension at most one, and let `I` be an effective Cartier divisor of `C` cutting out
a `k`-rational point `P`. If the fibre `F = f⁻¹(P) ≅ C'` is an effective Cartier divisor, then
`F · F = 0`. -/
theorem classIntersectionNumber_inv_mk_toInvertibleSheaf_self_eq_zero_of_isPullback
    (h : IsPullback f g (C ↘ Spec (.of k)) (C' ↘ Spec (.of k))) {I : C.IdealSheafData}
    [IsIso (I.subschemeι ≫ C ↘ Spec (.of k))] (hI : I.IsEffectiveCartier)
    (hF : (I.comap f).IsEffectiveCartier) (hC' : topologicalKrullDim C' ≤ 1) :
    classIntersectionNumber k X (LineBundleClass.mk hF.toInvertibleSheaf)⁻¹
      (LineBundleClass.mk hF.toInvertibleSheaf)⁻¹ = 0 := by
  have : IsIso ((I.comap f).subschemeι ≫ g) :=
    ((Scheme.IdealSheafData.isPullback_comap_subschemeι I f).flip.paste_vert h).isIso_snd_of_isIso
  have hdim : topologicalKrullDim (I.comap f).subscheme ≤ 1 := by
    rwa [((I.comap f).subschemeι ≫ g).homeomorph.isHomeomorph.topologicalKrullDim_eq]
  -- The rational point `V(I) ≅ Spec k` has a single point, so its Picard group is trivial.
  have : Subsingleton I.subscheme :=
    (I.subschemeι ≫ C ↘ Spec (.of k)).homeomorph.injective.subsingleton
  have : Subsingleton (LineBundleClass I.subscheme) :=
    ⟨fun a b ↦ by
      obtain ⟨t⟩ : Nonempty I.subscheme :=
        (I.subschemeι ≫ C ↘ Spec (.of k)).homeomorph.nonempty_congr.mpr inferInstance
      have ht (y : I.subscheme) : y ⤳ t := by rw [Subsingleton.elim y t]
      rw [LineBundleClass.eq_one_of_forall_specializes ht a,
        LineBundleClass.eq_one_of_forall_specializes ht b]⟩
  exact classIntersectionNumber_inv_mk_toInvertibleSheaf_comap_self_eq_zero k f hF hdim hI

/-- **The two fibre classes of a product meet once.** Let `X = C ×_k C'` be a projective scheme over
`k`, the fibre product of `C` and `C'` over `k` with projections `f` and `g`, where `C'` has
dimension at most one and finite-dimensional `H⁰(C', 𝒪)` and `H¹(C', 𝒪)`. Let `I` cut out a
`k`-rational point `P` of `C`, and let `I'` be an effective Cartier divisor of `C'` cutting out a
`k`-rational point `P'`. If the fibres `F₁ = f⁻¹(P) = {P} × C'` and `F₂ = g⁻¹(P') = C × {P'}` are
effective Cartier divisors, then `F₁ · F₂ = 1`: they meet transversally in the single rational point
`(P, P')`. -/
theorem classIntersectionNumber_inv_mk_toInvertibleSheaf_comap_comap_eq_one_of_isPullback
    [FiniteDimensional k (Cohomology (InvertibleSheaf.trivial C').obj 0)]
    [FiniteDimensional k (Cohomology (InvertibleSheaf.trivial C').obj 1)]
    (h : IsPullback f g (C ↘ Spec (.of k)) (C' ↘ Spec (.of k))) [g.IsOver (Spec (.of k))]
    {I : C.IdealSheafData} [IsIso (I.subschemeι ≫ C ↘ Spec (.of k))]
    {I' : C'.IdealSheafData} [IsIso (I'.subschemeι ≫ C' ↘ Spec (.of k))]
    (hI' : I'.IsEffectiveCartier) (hF : (I.comap f).IsEffectiveCartier)
    (hF' : (I'.comap g).IsEffectiveCartier) (hC' : topologicalKrullDim C' ≤ 1) :
    classIntersectionNumber k X (LineBundleClass.mk hF.toInvertibleSheaf)⁻¹
      (LineBundleClass.mk hF'.toInvertibleSheaf)⁻¹ = 1 := by
  rw [← hI'.pullback_mk_toInvertibleSheaf hF',
    classIntersectionNumber_inv_mk_toInvertibleSheaf_pullback_inv_of_isPullback k h hF hC',
    LineBundleClass.eulerDegree_mk, hI'.eulerDegree_toInvertibleSheaf k I' default,
    Scheme.Hom.finrank_eq_one_of_isIso]
  simp

end Product

end TauCeti.AlgebraicGeometry.Chow
