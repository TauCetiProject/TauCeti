/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.Basic
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.One
public import Mathlib.CategoryTheory.Subfunctor.Image
import TauCeti.AlgebraicGeometry.Hilbert.Basic
import TauCeti.CategoryTheory.Yoneda

/-!
# Relative effective Cartier divisors of degree zero and one are representable

Let `f : X ⟶ S` be a proper family of curves. The symmetric power `Symᵈ X` should represent the
functor `Div^d_{X/S}` of relative effective Cartier divisors of degree `d`. This file proves the
two cases `d = 0` and `d = 1`, where `Sym⁰ X = S` and `Sym¹ X = X`.

* **Degree zero.** A relative effective Cartier divisor `D` on `X_T` over `T` is finite flat over
  `T`, and its rank vanishes exactly off its image. So `D` has degree zero exactly when it is
  empty, and `Div⁰_{X/S}` is the one-point functor, represented by `S`.
* **Degree one.** When `f` is moreover smooth of relative dimension one, sending a `T`-point `x`
  of `X` over `S` to its graph `Γₓ ⊆ X_T` is a natural transformation `graphDivisor` from the
  functor of points of `X` to `Div_{X/S}`. It is injective, and its image is exactly `Div¹_{X/S}`
  (a degree-one divisor is the image of a unique section of `X_T ⟶ T`). So it corestricts to a
  natural isomorphism `Hom_S(-, X) ≅ Div¹_{X/S}`, and `X` represents `Div¹_{X/S}`.

## Main declarations

* `TauCeti.AlgebraicGeometry.mem_relativeEffectiveCartierDegreeSubfunctor_zero_obj_iff`: the
  divisors of degree zero are the empty divisor;
* the instances `Unique` on the values of `Div⁰_{X/S}` and
  `(relativeEffectiveCartierDegreeSubfunctor f 0).toFunctor.IsRepresentable`;
* `isIso_hom_of_representableBy_relativeEffectiveCartierDegreeSubfunctor_zero`, in the namespace
  `TauCeti.AlgebraicGeometry`: any scheme representing `Div⁰_{X/S}` is isomorphic to `S` over `S`;
* `TauCeti.AlgebraicGeometry.range_graphDivisor`: the image of the graph divisor is
  `Div¹_{X/S}`;
* `TauCeti.AlgebraicGeometry.graphDivisorDegreeOne`: the graph divisor as a natural
  transformation `Hom_S(-, X) ⟶ Div¹_{X/S}`, which is an isomorphism;
* `TauCeti.AlgebraicGeometry.curveDegreeOneRepresentableBy`: the curve represents `Div¹_{X/S}`,
  through the graph divisor of degree one;
* `TauCeti.AlgebraicGeometry.graphDivisorDegreeOne_app_basePoint`: under it, the base point
  given by a section `x₀` corresponds to the degree-one divisor `x₀_T` on every base change;
* the instance `(relativeEffectiveCartierDegreeSubfunctor f 1).toFunctor.IsRepresentable`.

## References

* S. Kleiman, *The Picard scheme*, in *Fundamental Algebraic Geometry: Grothendieck's FGA
  Explained*, Section 9.3.
* The Stacks Project, *Picard Schemes of Curves*, section *Moduli of divisors on smooth curves*.
-/

public section

open CategoryTheory Limits Opposite

universe u

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

noncomputable section

variable {S X : Scheme.{u}} (f : X ⟶ S) [IsProper f] [RelativeDimensionLE 1 f]

section DegreeZero

/-- **The only divisor of degree zero is the empty divisor.** For a proper `f : X ⟶ S` with
fibres of dimension at most one, a relative effective Cartier divisor on `X_T` over `T` has
degree zero exactly when it is the empty divisor `⊤`. -/
lemma mem_relativeEffectiveCartierDegreeSubfunctor_zero_obj_iff {T : (Over S)ᵒᵖ}
    {D : (relativeEffectiveCartierSubfunctor f).toFunctor.obj T} :
    D ∈ (relativeEffectiveCartierDegreeSubfunctor f 0).obj T ↔
      D.val = (⊤ : (pullback T.unop.hom f).IdealSheafData) := by
  have hD := (mem_relativeEffectiveCartierSubfunctor_obj_iff f).mp D.property
  rw [mem_relativeEffectiveCartierDegreeSubfunctor_obj_iff,
    ← Scheme.IdealSheafData.isFiniteLocallyFreeOfDegree_zero_iff,
    Scheme.IdealSheafData.isFiniteLocallyFreeOfDegree_iff]
  exact ⟨fun h ↦ ⟨hD.isFinite, hD.flat, h⟩, fun h ↦ h.2.2⟩

/-- On every base change, the empty divisor is the unique divisor of degree zero. -/
instance (T : (Over S)ᵒᵖ) :
    Unique ((relativeEffectiveCartierDegreeSubfunctor f 0).toFunctor.obj T) where
  default := ⟨⟨(⊤ : (pullback T.unop.hom f).IdealSheafData),
      top_mem_relativeEffectiveCartierSubfunctor_obj f T⟩,
    (mem_relativeEffectiveCartierDegreeSubfunctor_zero_obj_iff f).mpr rfl⟩
  uniq D := Subtype.ext <| Subtype.ext <|
    (mem_relativeEffectiveCartierDegreeSubfunctor_zero_obj_iff f).mp D.property

/-- **`S` represents `Div⁰_{X/S}`**: the functor of divisors of degree zero is represented by the
terminal object `S` of the category of `S`-schemes. -/
instance : (relativeEffectiveCartierDegreeSubfunctor f 0).toFunctor.IsRepresentable :=
  (Functor.RepresentableBy.ofIsTerminal
    (relativeEffectiveCartierDegreeSubfunctor f 0).toFunctor Over.mkIdTerminal).isRepresentable

variable {f} in
/-- **A representing object of `Div⁰_{X/S}` is `S`**: the structure morphism of a scheme
representing the functor of divisors of degree zero is an isomorphism. -/
lemma isIso_hom_of_representableBy_relativeEffectiveCartierDegreeSubfunctor_zero {H : Over S}
    (e : (relativeEffectiveCartierDegreeSubfunctor f 0).toFunctor.RepresentableBy H) :
    IsIso H.hom := by
  let i : H ≅ Over.mk (𝟙 S) := e.uniqueUpToIso
    (Functor.RepresentableBy.ofIsTerminal _ Over.mkIdTerminal)
  -- `(Over.mk (𝟙 S)).hom` is `𝟙 S` by definition (`Over.mk_hom`).
  have : IsIso (Over.mk (𝟙 S)).hom := inferInstanceAs (IsIso (𝟙 S))
  rw [← Over.w i.hom]
  infer_instance

end DegreeZero

section DegreeOne

variable [SmoothOfRelativeDimension 1 f]

/-- **The graphs of points are exactly the divisors of degree one**: for a smooth proper `f` of
relative dimension one, the image of the graph divisor `Hom_S(-, X) ⟶ Div_{X/S}` is the
subfunctor `Div¹_{X/S}` of relative effective Cartier divisors of degree one. -/
theorem range_graphDivisor :
    Subfunctor.range (graphDivisor f) = relativeEffectiveCartierDegreeSubfunctor f 1 := by
  have := SmoothOfRelativeDimension.smooth 1 f
  ext T D
  have hD := (mem_relativeEffectiveCartierSubfunctor_obj_iff f).mp D.property
  simp only [Subfunctor.range_obj, Set.mem_range,
    mem_relativeEffectiveCartierDegreeSubfunctor_obj_iff]
  rw [← Pi.one_def, ← exists_ker_graphSection_eq_iff_finrank_eq_one hD]
  refine exists_congr fun x ↦ ?_
  rw [Subtype.ext_iff, graphDivisor_app_apply_val]

/-- The **graph divisor of degree one**: for a smooth proper `f : X ⟶ S` of relative dimension
one, the natural transformation from the functor of points `T ↦ Hom_S(T, X)` of `X` to the
functor `Div¹_{X/S}` of relative effective Cartier divisors of degree one, sending a `T`-point to
its graph. It is an isomorphism, so `X` represents `Div¹_{X/S}`. -/
def graphDivisorDegreeOne :
    yoneda.obj (Over.mk f) ⟶ (relativeEffectiveCartierDegreeSubfunctor f 1).toFunctor :=
  Subfunctor.lift (graphDivisor f) (range_graphDivisor f).le

/-- Composing the graph divisor of degree one with the inclusion `Div¹_{X/S} ⟶ Div_{X/S}` gives
the graph divisor. -/
@[reassoc (attr := simp)]
lemma graphDivisorDegreeOne_ι :
    graphDivisorDegreeOne f ≫ (relativeEffectiveCartierDegreeSubfunctor f 1).ι = graphDivisor f :=
  Subfunctor.lift_ι _ _

-- As for `graphDivisor_app_apply_val`, the source and target are spelled out in their
-- simp-normal form, so that the left-hand side passes the `simpNF` linter.
/-- The divisor underlying the graph divisor of degree one of `x` is the graph divisor of `x`. -/
@[simp]
lemma graphDivisorDegreeOne_app_apply_val {T : (Over S)ᵒᵖ} (x : T.unop ⟶ Over.mk f) :
    (ConcreteCategory.hom (C := Type u) (X := T.unop ⟶ Over.mk f)
      (Y := (relativeEffectiveCartierDegreeSubfunctor f 1).obj T)
      ((graphDivisorDegreeOne f).app T) x).val = (graphDivisor f).app T x :=
  (rfl)

/-- **`X` represents `Div¹_{X/S}`**: the graph divisor of degree one is an isomorphism. -/
instance : IsIso (graphDivisorDegreeOne f) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro T
  rw [isIso_iff_bijective]
  refine ⟨fun x y h ↦ graphDivisor_app_injective T (congrArg Subtype.val h), fun D ↦ ?_⟩
  obtain ⟨x, hx⟩ := (range_graphDivisor f).ge T D.property
  exact ⟨x, Subtype.ext hx⟩

/-- **`X` represents `Div¹_{X/S}`**, through the graph divisor of degree one. -/
instance : (relativeEffectiveCartierDegreeSubfunctor f 1).toFunctor.IsRepresentable :=
  .mk' (asIso (graphDivisorDegreeOne f))

/-- The curve `X` represents the relative effective Cartier divisors of degree one: a point of `X`
corresponds to its graph. -/
def curveDegreeOneRepresentableBy :
    (relativeEffectiveCartierDegreeSubfunctor f 1).toFunctor.RepresentableBy (Over.mk f) :=
  (Functor.RepresentableBy.yoneda (Over.mk f)).ofIso (asIso (graphDivisorDegreeOne f))

/-- A point of the curve represents its graph divisor of degree one. -/
@[simp↓]
theorem curveDegreeOneRepresentableBy_homEquiv {T : Over S} (x : T ⟶ Over.mk f) :
    (curveDegreeOneRepresentableBy f).homEquiv x = (graphDivisorDegreeOne f).app (op T) x := by
  simp only [curveDegreeOneRepresentableBy, Functor.RepresentableBy.ofIso_homEquiv_apply,
    Functor.RepresentableBy.coyoneda_homEquiv, Equiv.refl_apply, asIso_hom]

/-- Under the isomorphism `Hom_S(-, X) ≅ Div¹_{X/S}`, the base point `T ⟶ S ⟶ X` given by a
section `x₀` of `f` corresponds to the degree-one divisor of the base-changed section
`x₀_T : T ⟶ X_T`. -/
lemma graphDivisorDegreeOne_app_basePoint {x₀ : S ⟶ X} (hx₀ : x₀ ≫ f = 𝟙 S) (T : Over S) :
    (graphDivisorDegreeOne f).app (op T) (basePoint hx₀ T) =
      relativeEffectiveCartierDegreeOneSection f x₀ hx₀ (op T) :=
  Subtype.ext <| Subtype.ext <| by
    rw [graphDivisorDegreeOne_app_apply_val, graphDivisor_app_apply_val, graphSection_basePoint,
      relativeEffectiveCartierDegreeOneSection_val]

end DegreeOne

end

end TauCeti.AlgebraicGeometry
