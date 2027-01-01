/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.HeckeSum.BaseChange
public import TauCeti.AlgebraicGeometry.ModularCurve.MultiplicativeLevel.WeakArithmeticForm

/-!
# Hecke sums of arithmetic modular forms under extension of the field

Let `f` be a weak arithmetic modular form over a ring `K`, a rule on elliptic curves with a marking
`μ_N ↪ E[N]`. Over a field `F` which is a `K`-algebra, a primitive section `ζ` of `μ_N` identifies
the markings of `E` with the points of exact order `N`
(`TauCeti.MuMarkedWeierstrassCurve.ofPoint`). So `f` gives a function on the elliptic curves over
`F` with a point of exact order `N`, and this function has a Hecke sum
(`TauCeti.PointedWeierstrassCurve.heckeSum`).

This file shows that the values of `f` at pointed curves and their Hecke sums commute with
homomorphisms of `K`-algebras `F → L` between fields. For the Hecke sums over quotients by subgroups
of order `n`, the points of order dividing `n` have to be defined over `F`.

## Main results

* `TauCeti.MuMarkedWeierstrassCurve.map_ofPoint_eq_ofPoint_mapExactOrder`: the marked curve of a
  pointed curve commutes with base change.
* `TauCeti.IsWeakArithmeticForm.apply_ofPoint_mapExactOrder`: the value at a base change.
* `TauCeti.IsWeakArithmeticForm.heckeSum_ofPoint_mapExactOrder`: the Hecke sum at a base change.

## References

* N. M. Katz, *p-adic properties of modular schemes and modular forms*, in *Modular functions of
  one variable III*, Lecture Notes in Math. 350, Springer, 1973, §§1.2 and 1.11.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry WeierstrassCurve
open TauCeti.GroupScheme TauCeti.MuMarkedWeierstrassCurve TauCeti.PointedWeierstrassCurve

universe u

namespace TauCeti

variable {F L : Type u} [Field F] [DecidableEq F] [Field L] [DecidableEq L] {N : ℕ} [NeZero N]
  {ζ : 𝟙_ (Over (Spec (.of F))) ⟶ (mu (Spec (.of F)) N).X} (hζ : IsPrimitiveSection ζ)

/-- **The marked curve of a pointed curve commutes with base change** to a field, where the
primitive section is replaced by its image. -/
@[simp]
theorem MuMarkedWeierstrassCurve.map_ofPoint_eq_ofPoint_mapExactOrder (φ : F →+* L)
    (X : exactOrder F N) :
    (ofPoint hζ X).map φ =
      ofPoint (hζ.pullback (Spec.map (CommRingCat.ofHom φ))) (mapExactOrder φ X) :=
  map_ofPoint _ hζ X.property φ rfl

namespace IsWeakArithmeticForm

variable {K : Type u} [CommRing K] [Algebra K F] [Algebra K L] {k : ℤ}
  {f : ∀ A : CommAlgCat.{u} K, MuMarkedWeierstrassCurve A N → A} (hf : IsWeakArithmeticForm k f)

include hf

/-- **The value of a weak arithmetic modular form at a base change** of a pointed curve is the image
of its value at the curve. -/
theorem apply_ofPoint_mapExactOrder (φ : F →ₐ[K] L) (X : exactOrder F N) :
    f (.of K L) (ofPoint (hζ.pullback (Spec.map (CommRingCat.ofHom (φ : F →+* L))))
      (mapExactOrder (φ : F →+* L) X)) = φ (f (.of K F) (ofPoint hζ X)) := by
  rw [← map_ofPoint_eq_ofPoint_mapExactOrder]
  exact hf.apply_map (A := .of K F) (B := .of K L) φ _

/-- **The Hecke sum of a weak arithmetic modular form at a base change** of a pointed curve is the
image of its Hecke sum at the curve, if the curve has `n²` points of order dividing `n` over the
smaller field. -/
theorem heckeSum_ofPoint_mapExactOrder (n : ℕ) [NeZero n] (φ : F →ₐ[K] L) (X : exactOrder F N)
    (hX : Nat.card (AddSubgroup.torsionBy X.val.curve.toAffine.Point (n : ℤ)) = n ^ 2) :
    heckeSum n (fun Y ↦ f (.of K L)
        (ofPoint (hζ.pullback (Spec.map (CommRingCat.ofHom (φ : F →+* L)))) Y))
      (mapExactOrder (φ : F →+* L) X) =
        φ (heckeSum n (fun Y ↦ f (.of K F) (ofPoint hζ Y)) X) :=
  heckeSum_mapExactOrder (φ : F →+* L) n ((hf.hasWeight (.of K L)).comp (ofPoint _))
    (hf.apply_ofPoint_mapExactOrder hζ φ) X hX

end IsWeakArithmeticForm

end TauCeti

end
