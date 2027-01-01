/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Grp.Translation.Basic
public import TauCeti.NumberTheory.Height.LineBundle.NeronTate.Basic
import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Translation
import TauCeti.NumberTheory.Height.LineBundle.NeronTate.Quadratic

/-!
# The Néron–Tate height under morphisms of varieties and extensions of the field of values

A morphism `f : A ⟶ B` between the underlying varieties of two abelian varieties is a homomorphism
followed by a translation. Since the polar form of the Néron–Tate height is biadditive, pullback
along `f` changes the Néron–Tate height by a constant:
`h^NT_(f^* c)(P) = h^NT_c(f(P)) - h^NT_c(f(0))`. The constant is determined by the value `0` at the
origin.

The Néron–Tate height is also compatible with extension of the field of values `Ω`. In particular it
is invariant under the automorphisms of `Ω` over the base field `K`.

## Main results

* `TauCeti.AlgebraicGeometry.AbelianVariety.neronTateHeight_pullback_left`: pullback along a
  morphism of varieties.
* `TauCeti.AlgebraicGeometry.AbelianVariety.neronTateHeight_pullback_mulLeft`: pullback along
  translation by a `K`-point.
* `TauCeti.AlgebraicGeometry.AbelianVariety.neronTateHeight_map`: extension of the field of values.

## References

* B. Conrad, *Chow's K/k-image and K/k-trace, and the Lang–Néron theorem*, Enseign. Math. 52
  (2006), §9.
-/

public section

open CategoryTheory AlgebraicGeometry CartesianMonoidalCategory MonoidalCategory
open scoped CategoryTheory.MonObj

universe u

namespace TauCeti.AlgebraicGeometry.AbelianVariety

open scoped Hom

variable {K : Type u} [Field K] [Height.GeneralizedGlobalField K]
  {A B : AbelianVariety K} (Ω : Type u) [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]

/-- **Pullback of the Néron–Tate height along a morphism of varieties.** For a morphism `f : A ⟶ B`
of schemes over `K`, not necessarily a homomorphism,
`h^NT_(f^* c)(P) = h^NT_c(f(P)) - h^NT_c(f(0))`. -/
theorem neronTateHeight_pullback_left (f : A.toOver ⟶ B.toOver) (c : LineBundleClass B.toScheme)
    (P : A.Points Ω) :
    A.neronTateHeight Ω (LineBundleClass.pullback f.left c) P =
      B.neronTateHeight Ω c (.ofMul (P.toMul ≫ f)) -
        B.neronTateHeight Ω c (.ofMul ((0 : A.Points Ω).toMul ≫ f)) := by
  -- Write `f(P) = φ(P) + b` with a homomorphism `φ` and `b = f(0)`.
  let φ := (translationMulEquiv A B f).1
  let b : B.Points Ω := .ofMul ((0 : A.Points Ω).toMul ≫ f)
  have hf (Q : A.Points Ω) : (.ofMul (Q.toMul ≫ f) : B.Points Ω) = Points.mapHom Ω φ Q + b := by
    have h (R : A.Points Ω) : (.ofMul (R.toMul ≫ f) : B.Points Ω) =
        .ofMul (toUnit _ ≫ (translationMulEquiv A B f).2) + Points.mapHom Ω φ R := by
      refine Additive.toMul.injective ?_
      conv_lhs => rw [← (translationMulEquiv A B).symm_apply_apply f]
      rw [translationMulEquiv_symm_apply, toMul_ofMul, ← Category.assoc, comp_leftTranslation_hom,
        toMul_add, toMul_ofMul, Points.toMul_mapHom]
    rw [h Q, show b = _ from h 0, map_zero, add_zero, add_comm]
  obtain ⟨q, l, hq, hl, -, h'⟩ := exists_neronTateHeight_eq_add Ω c
  -- `h_c(φ(Q) + b) - h_c(b)` is `q(φ(Q))` plus a function of `Q` that doubling multiplies by `2`.
  have key := neronTateHeight_eq_add Ω (c := LineBundleClass.pullback f.left c)
    (q := q ∘ Points.mapHom Ω φ)
    (l := fun Q ↦ l (Points.mapHom Ω φ Q) +
      QuadraticMap.polar (B.neronTateHeight Ω c) (Points.mapHom Ω φ Q) b)
    (fun Q ↦ by simp only [Function.comp_apply, map_nsmul, hq])
    (fun Q ↦ by
      have := polar_neronTateHeight_add_left Ω c (Points.mapHom Ω φ Q) (Points.mapHom Ω φ Q) b
      rw [map_nsmul, hl, two_nsmul, this]
      ring) ?_
  · rw [key, hf P]
    simp only [Pi.add_apply, Function.comp_apply, QuadraticMap.polar, h']
    ring
  · rw [weilHeight_pullback_left, ← mk_neronTateHeight, HeightClass.pullback_mk,
      HeightClass.mk_eq_mk_iff]
    refine ⟨|B.neronTateHeight Ω c b|, fun Q ↦ le_of_eq ?_⟩
    rw [← abs_neg (B.neronTateHeight Ω c b)]
    congr 1
    simp only [Pi.add_apply, Function.comp_apply, QuadraticMap.polar, hf, h']
    ring

/-- **The Néron–Tate height of a translate.** For the translation `t_a` of `A` by a `K`-point `a`,
`h^NT_(t_a^* c)(P) = h^NT_c(a + P) - h^NT_c(a)`. -/
theorem neronTateHeight_pullback_mulLeft (a : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver)
    (c : LineBundleClass A.toScheme) (P : A.Points Ω) :
    A.neronTateHeight Ω (LineBundleClass.pullback (MonObj.mulLeft a).left c) P =
      A.neronTateHeight Ω c (.ofMul (toUnit _ ≫ a) + P) -
        A.neronTateHeight Ω c (.ofMul (toUnit _ ≫ a)) := by
  have h (Q : A.Points Ω) : (.ofMul (Q.toMul ≫ MonObj.mulLeft a) : A.Points Ω) =
      .ofMul (toUnit _ ≫ a) + Q := by
    rw [MonObj.comp_mulLeft, ofMul_mul, ofMul_toMul]
  rw [neronTateHeight_pullback_left, h, h, add_zero]

/-- **Extension of the field of values.** The Néron–Tate height of a point does not change if the
point is considered over a larger algebraic extension of `K`. For an automorphism `f` of `Ω` over
`K`, this is the invariance of the Néron–Tate height under the action of `f` on `A(Ω)`. -/
@[simp]
theorem neronTateHeight_map {Ω' : Type u} [Field Ω'] [Algebra K Ω'] [Algebra.IsAlgebraic K Ω']
    (f : Ω →ₐ[K] Ω') (c : LineBundleClass A.toScheme) (P : A.Points Ω) :
    A.neronTateHeight Ω' c (Points.map f P) = A.neronTateHeight Ω c P := by
  obtain ⟨q, l, hq, hl, h, h'⟩ := exists_neronTateHeight_eq_add Ω' c
  have key := neronTateHeight_eq_add Ω (c := c) (q := q ∘ Points.map f) (l := l ∘ Points.map f)
    (fun Q ↦ by simp only [Function.comp_apply, map_nsmul, hq])
    (fun Q ↦ by simp only [Function.comp_apply, map_nsmul, hl])
    (by rw [← pullback_map_weilHeight Ω f, ← h, HeightClass.pullback_mk, Pi.add_comp])
  rw [key, h']
  simp only [Pi.add_apply, Function.comp_apply]

end TauCeti.AlgebraicGeometry.AbelianVariety
