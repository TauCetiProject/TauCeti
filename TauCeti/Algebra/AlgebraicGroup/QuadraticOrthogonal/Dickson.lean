/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Yoneda
public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.ZModTwo
public import TauCeti.Algebra.AlgebraicGroup.Hopf.Map
public import TauCeti.Algebra.AlgebraicGroup.QuadraticOrthogonal.Basic
public import TauCeti.LinearAlgebra.CliffordAlgebra.Even.Split.Determinant
public import TauCeti.LinearAlgebra.QuadraticForm.Split

/-!
# The Dickson invariant of the split orthogonal group scheme

Let `R` be a commutative ring, `n ≥ 1`, and `q_{2n}(x) = Σ_{i < n} x_i x_{2n-1-i}` the standard
split form on `R^{2n}` (`TauCeti.QuadraticForm.splitForm`). This file constructs the Dickson
invariant of its orthogonal group scheme `O(q_{2n})` (`TauCeti.QuadraticOrthogonal`) as a
homomorphism of group schemes
```text
D_q : O(q_{2n}) → ℤ/2ℤ
```
to the constant group, and proves that it is surjective and that `det = (-1)^{D_q}`. Nothing is
assumed of `2`.

In the basis `e₁, …, eₙ, fₙ, …, f₁` of the split even space `M* × M`, `M = Rⁿ`, where `eᵢ` is the
`i`-th dual coordinate functional and `fᵢ` the `i`-th coordinate vector, `q_{2n}` is the form
`TauCeti.splitEvenForm R n` (`TauCeti.splitFormIsometryEquiv`). So the points of `O(q_{2n})` with
values in an `R`-algebra `A` are the orthogonal automorphisms `g` of `TauCeti.splitEvenForm A n`
(`TauCeti.QuadraticOrthogonal.splitPointsMulEquiv`), and each has a Dickson invariant
`TauCeti.splitEvenDickson g`, an idempotent of `A`. A point of the constant group `ℤ/2ℤ` with values
in `A` is the same as an idempotent of `A`, the value of the indicator function of the nontrivial
element, and the group law is `(d, d') ↦ d + d' - 2dd'`
(`TauCeti.ConstantGroup.zmodTwoPointsEquiv`). Since the Dickson invariant is multiplicative in this
sense and compatible with base change, it is a natural transformation of the functors of points,
hence a morphism of group schemes (`CommHopfAlgCat.homOfPointsMap`).

The swap of `e₁` and `f₁` is an orthogonal automorphism with Dickson invariant `1`, and for an
idempotent `d` the automorphism equal to the swap where `d = 1` and to the identity where `d = 0`
has Dickson invariant `d` (`TauCeti.splitEvenDickson_splitEvenMixedSwap`). So `D_q` is surjective
on points with values in every `R`-algebra.

## Main definitions

* `TauCeti.QuadraticOrthogonal.splitPointsMulEquiv`: the points of `O(q_{2n})` with values in `A`
  are the orthogonal automorphisms of `TauCeti.splitEvenForm A n`.
* `TauCeti.QuadraticOrthogonal.splitDicksonMap`: the coordinate morphism
  `O(ℤ/2ℤ) ⟶ O(O(q_{2n}))` of the Dickson invariant.

## Main results

* `TauCeti.QuadraticOrthogonal.splitDicksonMap_delta`: on a point `g` of `O(q_{2n})`, the indicator
  function of the nontrivial element of `ℤ/2ℤ` pulls back to the Dickson invariant of `g`.
* `TauCeti.QuadraticOrthogonal.mapDomain_splitDicksonMap_surjective`: `D_q` is surjective on points
  with values in every `R`-algebra.
* `TauCeti.QuadraticOrthogonal.mapDomain_splitDicksonMap_eq_one_iff`: a point lies in the kernel of
  `D_q` exactly when its Dickson invariant is `0`.
* `TauCeti.QuadraticOrthogonal.det_eq_one_sub_two_mul_splitDicksonMap_delta`: `det = (-1)^{D_q}`,
  that is `det g = 1 - 2 D_q(g)`.
* `TauCeti.QuadraticOrthogonal.splitDicksonMap_delta_eq_invOf_two_mul`: when `2` is invertible,
  `D_q(g) = (1 - det g) / 2`, so `D_q` is determined by `det`.

## References

* B. Conrad, *Reductive group schemes*, Appendix C: the definition (C.2.2) of `D_q` on p. 313,
  Proposition C.2.8 (p. 316), Corollary C.3.2 (p. 320), `det = (-1)^{D_q}`, and Remark C.3.3
  (p. 320), the swap has Dickson invariant `1`.
-/

public section

open CategoryTheory Matrix WithConv
open TauCeti.QuadraticForm (splitForm baseChangeForm_splitForm)

namespace TauCeti

namespace QuadraticOrthogonal

universe u w

/-! ### Points of the split orthogonal group scheme -/

section Points

variable (R : Type u) [CommRing R] (n : ℕ)

/-- **The points of `O(q_{2n})` are the orthogonal automorphisms of the split even form.** For an
`R`-algebra `A`, a point of the orthogonal group scheme of the standard split form `q_{2n}` with
values in `A`, transported along `TauCeti.splitFormIsometryEquiv`, is an orthogonal automorphism
of `TauCeti.splitEvenForm A n`. -/
noncomputable def splitPointsMulEquiv (A : Type w) [CommRing A] [Algebra R A] :
    HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R (2 * n) (splitForm R (2 * n)))
        (CommAlgCat.of R A) ≃*
      QuadraticMap.orthogonalGroup (splitEvenForm A n) :=
  (pointsMulEquivOrthogonalGroup R (2 * n) (splitForm R (2 * n)) A).trans
    ((MulEquiv.subgroupCongr
      (congrArg QuadraticMap.orthogonalGroup (baseChangeForm_splitForm R (2 * n) A))).trans
      (QuadraticMap.IsometryEquiv.orthogonalGroupCongr (splitFormIsometryEquiv A n)))

variable {R n} {A : Type w} [CommRing A] [Algebra R A]

/-- A point of `O(q_{2n})` acts on the split even space by its matrix, in the coordinates of
`TauCeti.splitFormIsometryEquiv`. -/
theorem splitPointsMulEquiv_apply
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R (2 * n) (splitForm R (2 * n)))
      (CommAlgCat.of R A)) (v : SplitEvenSpace A n) :
    (splitPointsMulEquiv R n A p : SplitEvenSpace A n ≃ₗ[A] SplitEvenSpace A n) v =
      splitFormIsometryEquiv A n
        (((pointsMulEquiv R (2 * n) (splitForm R (2 * n)) A p : GL (Fin (2 * n)) A) :
          Matrix (Fin (2 * n)) (Fin (2 * n)) A) *ᵥ (splitFormIsometryEquiv A n).symm v) := by
  rw [splitPointsMulEquiv, MulEquiv.trans_apply, MulEquiv.trans_apply,
    QuadraticMap.IsometryEquiv.coe_orthogonalGroupCongr_apply, MulEquiv.subgroupCongr_apply,
    pointsMulEquivOrthogonalGroup_apply]

/-- The determinant of a point of `O(q_{2n})` is the determinant of its orthogonal automorphism of
the split even space. -/
theorem det_pointsMulEquiv_eq_det_splitPointsMulEquiv
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R (2 * n) (splitForm R (2 * n)))
      (CommAlgCat.of R A)) :
    (((pointsMulEquiv R (2 * n) (splitForm R (2 * n)) A p : GL (Fin (2 * n)) A) :
        Matrix (Fin (2 * n)) (Fin (2 * n)) A)).det =
      LinearMap.det ((splitPointsMulEquiv R n A p : SplitEvenSpace A n ≃ₗ[A] SplitEvenSpace A n) :
        SplitEvenSpace A n →ₗ[A] SplitEvenSpace A n) := by
  have h : ((splitPointsMulEquiv R n A p : SplitEvenSpace A n ≃ₗ[A] SplitEvenSpace A n) :
      SplitEvenSpace A n →ₗ[A] SplitEvenSpace A n) =
      ((splitFormIsometryEquiv A n).toLinearEquiv : (Fin (2 * n) → A) →ₗ[A] SplitEvenSpace A n) ∘ₗ
        Matrix.mulVecLin
          ((pointsMulEquiv R (2 * n) (splitForm R (2 * n)) A p : GL (Fin (2 * n)) A) :
            Matrix (Fin (2 * n)) (Fin (2 * n)) A) ∘ₗ
          ((splitFormIsometryEquiv A n).toLinearEquiv.symm :
            SplitEvenSpace A n →ₗ[A] (Fin (2 * n) → A)) :=
    LinearMap.ext fun v ↦ splitPointsMulEquiv_apply p v
  rw [h, LinearMap.det_conj, Matrix.det_mulVecLin]

/-- **The orthogonal automorphism of a point of `O(q_{2n})` commutes with base change.** For an
`A`-algebra `B` over `R`, the automorphism of the image of a point `p` in the points with values in
`B` is the base change of the automorphism of `p`, along
`TauCeti.splitEvenSpaceBaseChange A B n`. -/
theorem splitEvenSpaceBaseChange_splitPointsMulEquiv {B : Type*} [CommRing B] [Algebra R B]
    [Algebra A B] [IsScalarTower R A B]
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R (2 * n) (splitForm R (2 * n)))
      (CommAlgCat.of R A)) (v : SplitEvenSpace A n) :
    splitEvenSpaceBaseChange A B n
        ((splitPointsMulEquiv R n A p : SplitEvenSpace A n ≃ₗ[A] SplitEvenSpace A n) v) =
      (splitPointsMulEquiv R n B
          (AlgHom.mapValue (H := coordinateHopfAlgebra R (2 * n) (splitForm R (2 * n)))
            (IsScalarTower.toAlgHom R A B) p) :
        SplitEvenSpace B n ≃ₗ[B] SplitEvenSpace B n) (splitEvenSpaceBaseChange A B n v) := by
  set y := (splitFormIsometryEquiv A n).symm v
  have hv : v = splitFormIsometryEquiv A n y :=
    ((splitFormIsometryEquiv A n).apply_symm_apply v).symm
  have hy : (splitFormIsometryEquiv B n).symm (splitEvenSpaceBaseChange A B n v) =
      algebraMap A B ∘ y := by
    rw [hv, splitEvenSpaceBaseChange_splitFormIsometryEquiv,
      QuadraticMap.IsometryEquiv.symm_apply_apply]
  rw [splitPointsMulEquiv_apply, splitPointsMulEquiv_apply, hy, coe_pointsMulEquiv_mapValue,
    splitEvenSpaceBaseChange_splitFormIsometryEquiv]
  congr 1
  funext i
  exact RingHom.map_mulVec (algebraMap A B) _ y i

end Points

/-! ### The Dickson invariant as a morphism of group schemes -/

section Dickson

/-- The nontrivial element of `ℤ/2ℤ`, written multiplicatively. -/
local notation "τ" => Multiplicative.ofAdd (1 : ZMod 2)

variable (R : Type u) [CommRing R] (n : ℕ) [NeZero n]

/-- The Dickson invariant on the points of `O(q_{2n})` with values in `A`, as a homomorphism to
the points of the constant group `ℤ/2ℤ`. -/
private noncomputable def splitDicksonPointsHom (A : Type w) [CommRing A] [Algebra R A] :
    HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R (2 * n) (splitForm R (2 * n)))
        (CommAlgCat.of R A) →*
      HopfAlgebra.points (R := R)
        (H := _root_.CommHopfAlgCat.of R (ConstantGroup.coordinateRing R (Multiplicative (ZMod 2))))
        (CommAlgCat.of R A) where
  toFun p := (ConstantGroup.zmodTwoPointsEquiv R).symm
    ⟨splitEvenDickson (splitPointsMulEquiv R n A p), isIdempotentElem_splitEvenDickson _⟩
  map_one' := by
    rw [Equiv.symm_apply_eq]
    refine Subtype.ext ?_
    simp only [ConstantGroup.coe_zmodTwoPointsEquiv_one, _root_.map_one, splitEvenDickson_one]
  map_mul' p p' := by
    rw [Equiv.symm_apply_eq]
    refine Subtype.ext ?_
    simp only [Subtype.coe_mk, ConstantGroup.coe_zmodTwoPointsEquiv_mul, Equiv.apply_symm_apply,
      _root_.map_mul, splitEvenDickson_mul]

private theorem splitDicksonPointsHom_delta {A : Type w} [CommRing A] [Algebra R A]
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R (2 * n) (splitForm R (2 * n)))
      (CommAlgCat.of R A)) :
    (splitDicksonPointsHom R n A p).ofConv (ConstantGroup.delta R (Multiplicative (ZMod 2)) τ) =
      splitEvenDickson (splitPointsMulEquiv R n A p) := by
  rw [splitDicksonPointsHom, MonoidHom.coe_mk, OneHom.coe_mk,
    ConstantGroup.zmodTwoPointsEquiv_symm_apply_delta]

/-- The Dickson invariant on points commutes with change of the value algebra. -/
private theorem mapValue_splitDicksonPointsHom {A : Type w} [CommRing A] [Algebra R A]
    {B : Type*} [CommRing B] [Algebra R B] (φ : A →ₐ[R] B)
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R (2 * n) (splitForm R (2 * n)))
      (CommAlgCat.of R A)) :
    AlgHom.mapValue
        (H := _root_.CommHopfAlgCat.of R (ConstantGroup.coordinateRing R (Multiplicative (ZMod 2))))
        φ (splitDicksonPointsHom R n A p) =
      splitDicksonPointsHom R n B
        (AlgHom.mapValue (H := coordinateHopfAlgebra R (2 * n) (splitForm R (2 * n))) φ p) := by
  apply ConstantGroup.zmodTwo_point_ext R
  rw [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply, splitDicksonPointsHom_delta,
    splitDicksonPointsHom_delta]
  -- Make `B` an `A`-algebra through `φ`, so that `φ` is the scalar-tower map `A → B`.
  let _ : Algebra A B := φ.toRingHom.toAlgebra
  have : IsScalarTower R A B := .of_algebraMap_eq fun r ↦ (φ.commutes r).symm
  have hφ : IsScalarTower.toAlgHom R A B = φ := AlgHom.ext fun _ ↦ rfl
  have h := splitEvenDickson_of_splitEvenSpaceBaseChange _ _
    (splitEvenSpaceBaseChange_splitPointsMulEquiv (B := B) p)
  rw [hφ] at h
  exact h.symm

/-- The Dickson invariant, naturally on the functor of points of `O(q_{2n})`. -/
private noncomputable def splitDicksonPointsMap :
    HopfAlgebra.pointsFunctor.{u, u, u} (R := R)
        (H := coordinateHopfAlgebra R (2 * n) (splitForm R (2 * n))) ⟶
      HopfAlgebra.pointsFunctor (R := R)
        (H := _root_.CommHopfAlgCat.of R (ConstantGroup.coordinateRing R (Multiplicative (ZMod 2))))
    where
  app A := GrpCat.ofHom (splitDicksonPointsHom R n A)
  naturality {A B} f := by
    ext p
    -- Evaluate categorical composition before rewriting the functor's action on points.
    change splitDicksonPointsHom R n B ((HopfAlgebra.pointsFunctor.map f) p) =
      (HopfAlgebra.pointsFunctor.map f) (splitDicksonPointsHom R n A p)
    exact (congrArg (splitDicksonPointsHom R n B)
        (HopfAlgebra.pointsFunctor_map_eq_mapValue f p)).trans
      ((mapValue_splitDicksonPointsHom R n f.hom p).symm.trans
        (HopfAlgebra.pointsFunctor_map_eq_mapValue f (splitDicksonPointsHom R n A p)).symm)

/-- On a point with values in `A`, the natural transformation `splitDicksonPointsMap` is the
homomorphism `splitDicksonPointsHom` at `A`. -/
private theorem splitDicksonPointsMap_app_apply (A : CommAlgCat.{u} R)
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R (2 * n) (splitForm R (2 * n)))
      A) :
    (splitDicksonPointsMap R n).app A p = splitDicksonPointsHom R n A p :=
  -- The component at `A` is `GrpCat.ofHom (splitDicksonPointsHom R n A)` by definition. Its source
  -- is `HopfAlgebra.pointsFunctor.obj A` rather than a `GrpCat.of`, so `simp` cannot match
  -- `GrpCat.ofHom_apply`, while elaborating it against the goal unfolds the component.
  GrpCat.ofHom_apply _ _

/-- **The Dickson invariant of the split orthogonal group scheme.** For `n ≥ 1`, the coordinate
morphism `O(ℤ/2ℤ) ⟶ O(O(q_{2n}))` of the homomorphism of group schemes `D_q : O(q_{2n}) → ℤ/2ℤ` to
the constant group, which sends a point `g` to its Dickson invariant `TauCeti.splitEvenDickson`:
the indicator function of the nontrivial element of `ℤ/2ℤ` pulls back to the Dickson invariant
(`TauCeti.QuadraticOrthogonal.splitDicksonMap_delta`). -/
noncomputable def splitDicksonMap :
    _root_.CommHopfAlgCat.of R (ConstantGroup.coordinateRing R (Multiplicative (ZMod 2))) ⟶
      coordinateHopfAlgebra R (2 * n) (splitForm R (2 * n)) :=
  CommHopfAlgCat.homOfPointsMap (splitDicksonPointsMap R n)

variable {R n} {A : Type w} [CommRing A] [Algebra R A]

/-- **On points, `D_q` is the Dickson invariant**: for a point `g` of `O(q_{2n})` with values in an
`R`-algebra `A` in any universe, the indicator function of the nontrivial element of `ℤ/2ℤ`, pulled
back along `D_q` and evaluated at `g`, is the Dickson invariant of the orthogonal automorphism of
the split even space given by `g`. -/
@[simp]
theorem splitDicksonMap_delta
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R (2 * n) (splitForm R (2 * n)))
      (CommAlgCat.of R A)) :
    p.ofConv ((splitDicksonMap R n).hom (ConstantGroup.delta R (Multiplicative (ZMod 2)) τ)) =
      splitEvenDickson (splitPointsMulEquiv R n A p) := by
  -- The point map of `D_q` is the natural transformation it was recovered from. By naturality it
  -- sends `p` to the Dickson invariant of the image of the universal point `AlgHom.id` under the
  -- value map of `p`, and that image is `p` itself.
  have hp : (CommHopfAlgCat.Hom.mapPointsFunctor (splitDicksonMap R n)).app (CommAlgCat.of R A) p =
      splitDicksonPointsHom R n A
        (AlgHom.mapValue (H := coordinateHopfAlgebra R (2 * n) (splitForm R (2 * n))) p.ofConv
          (toConv (AlgHom.id R _))) := by
    rw [splitDicksonMap, CommHopfAlgCat.mapPointsFunctor_homOfPointsMap_app,
      splitDicksonPointsMap_app_apply, mapValue_splitDicksonPointsHom]
  rw [← CommHopfAlgCat.Hom.mapPointsFunctor_app_apply_apply, hp, splitDicksonPointsHom_delta]
  simp [AlgHom.mapValue_apply]

/-- **`det = (-1)^{D_q}` on `O(q_{2n})`**: the determinant of a point `g` of `O(q_{2n})` with values
in any `R`-algebra is `1 - 2 D_q(g)`, with `D_q(g)` the idempotent of
`TauCeti.QuadraticOrthogonal.splitDicksonMap_delta`. Nothing is assumed of `2`. -/
theorem det_eq_one_sub_two_mul_splitDicksonMap_delta
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R (2 * n) (splitForm R (2 * n)))
      (CommAlgCat.of R A)) :
    (((pointsMulEquiv R (2 * n) (splitForm R (2 * n)) A p : GL (Fin (2 * n)) A) :
        Matrix (Fin (2 * n)) (Fin (2 * n)) A)).det =
      1 - 2 * p.ofConv
        ((splitDicksonMap R n).hom (ConstantGroup.delta R (Multiplicative (ZMod 2)) τ)) := by
  rw [det_pointsMulEquiv_eq_det_splitPointsMulEquiv, det_eq_one_sub_two_mul_splitEvenDickson,
    splitDicksonMap_delta]

/-- **When `2` is invertible, `D_q` is determined by `det`**: for a point `g` of `O(q_{2n})` with
values in an `R`-algebra in which `2` is invertible, `D_q(g) = (1 - det g) / 2`. -/
theorem splitDicksonMap_delta_eq_invOf_two_mul [Invertible (2 : A)]
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R (2 * n) (splitForm R (2 * n)))
      (CommAlgCat.of R A)) :
    p.ofConv ((splitDicksonMap R n).hom (ConstantGroup.delta R (Multiplicative (ZMod 2)) τ)) =
      ⅟2 * (1 - (((pointsMulEquiv R (2 * n) (splitForm R (2 * n)) A p : GL (Fin (2 * n)) A) :
        Matrix (Fin (2 * n)) (Fin (2 * n)) A)).det) := by
  rw [det_eq_one_sub_two_mul_splitDicksonMap_delta]
  simp

/-- **The kernel of `D_q` on points**: a point `g` of `O(q_{2n})` with values in an `R`-algebra is
sent by `D_q` to the identity of `ℤ/2ℤ` exactly when the Dickson invariant of its orthogonal
automorphism of the split even space is `0`. -/
theorem mapDomain_splitDicksonMap_eq_one_iff
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R (2 * n) (splitForm R (2 * n)))
      (CommAlgCat.of R A)) :
    BialgHom.mapDomain (A := A) (splitDicksonMap R n).hom p = 1 ↔
      splitEvenDickson (splitPointsMulEquiv R n A p) = 0 := by
  -- A point of `ℤ/2ℤ` is determined by its idempotent, which is `0` for the identity point, and
  -- the idempotent of the image of `p` is its Dickson invariant.
  rw [← (ConstantGroup.zmodTwoPointsEquiv R).injective.eq_iff, ← Subtype.coe_inj,
    ConstantGroup.coe_zmodTwoPointsEquiv_one, ConstantGroup.coe_zmodTwoPointsEquiv_apply,
    BialgHom.mapDomain_apply_apply, splitDicksonMap_delta]

end Dickson

/-! ### Surjectivity -/

section Surjective

variable {A : Type w} [CommRing A] {n : ℕ} [NeZero n]

/-- **`D_q` is surjective**: for `n ≥ 1`, the Dickson invariant `O(q_{2n}) → ℤ/2ℤ` is surjective on
points with values in every `R`-algebra. The point of `ℤ/2ℤ` given by an idempotent `ε` is the image
of the orthogonal automorphism that swaps `e₁` and `f₁` where `ε = 1` and is the identity where
`ε = 0` (`TauCeti.splitEvenMixedSwap`). -/
theorem mapDomain_splitDicksonMap_surjective {R : Type u} [CommRing R] [Algebra R A] :
    Function.Surjective (BialgHom.mapDomain (A := A) (splitDicksonMap R n).hom) := by
  intro x
  have hε : IsIdempotentElem (x.ofConv (ConstantGroup.delta R (Multiplicative (ZMod 2))
      (Multiplicative.ofAdd 1))) :=
    (ConstantGroup.isIdempotentElem_delta R _ _).map x.ofConv
  refine ⟨(splitPointsMulEquiv R n A).symm (splitEvenMixedSwap 0 hε),
    ConstantGroup.zmodTwo_point_ext R ?_⟩
  rw [BialgHom.mapDomain_apply_apply, splitDicksonMap_delta, MulEquiv.apply_symm_apply,
    splitEvenDickson_splitEvenMixedSwap]

end Surjective

end QuadraticOrthogonal

end TauCeti
