/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Yoneda
public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.Basic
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
element, and the group law is `(d, d') ↦ d + d' - 2dd'`. Since the Dickson invariant is
multiplicative in this sense and compatible with base change, it is a natural transformation of
the functors of points, hence a morphism of group schemes (`CommHopfAlgCat.homOfPointsMap`).

The swap of `e₁` and `f₁` is an orthogonal automorphism with Dickson invariant `1`, and for an
idempotent `d` the automorphism equal to the swap where `d = 1` and to the identity where `d = 0`
has Dickson invariant `d` (`TauCeti.splitEvenDickson_splitEvenMixedSwap`). So `D_q` is surjective
on points with values in every `R`-algebra.

## Main definitions

* `TauCeti.splitFormIsometryEquiv`: the isometry from `q_{2n}` on `A^{2n}` to
  `TauCeti.splitEvenForm A n`.
* `TauCeti.QuadraticOrthogonal.splitPointsMulEquiv`: the points of `O(q_{2n})` with values in `A`
  are the orthogonal automorphisms of `TauCeti.splitEvenForm A n`.
* `TauCeti.QuadraticOrthogonal.splitDicksonMap`: the coordinate morphism
  `O(ℤ/2ℤ) ⟶ O(O(q_{2n}))` of the Dickson invariant.

## Main results

* `TauCeti.QuadraticOrthogonal.splitDicksonMap_delta`: on a point `g` of `O(q_{2n})`, the indicator
  function of the nontrivial element of `ℤ/2ℤ` pulls back to the Dickson invariant of `g`.
* `TauCeti.QuadraticOrthogonal.mapDomain_splitDicksonMap_surjective`: `D_q` is surjective on points
  with values in every `R`-algebra.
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
open QuadraticForm (baseChangeForm)
open TauCeti.QuadraticForm (splitForm splitForm_apply baseChangeForm_splitForm)

namespace TauCeti

/-! ### The split form in coordinates -/

section Coordinates

variable (A : Type*) [CommRing A] (n : ℕ)

/-- The positions of the basis `splitEvenDualBasis` among the coordinates of `A^{2n}`: the `i`-th
dual coordinate functional sits at position `i` and the `i`-th coordinate vector at position
`2n - 1 - i`. -/
private def splitIndexEquiv : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
  ((Equiv.refl _).sumCongr Fin.revPerm).trans (finSumFinEquiv.trans (finCongr (two_mul n).symm))

private theorem splitIndexEquiv_inl (i : Fin n) :
    splitIndexEquiv n (.inl i) = Fin.castLE (by omega) i :=
  Fin.ext rfl

private theorem splitIndexEquiv_inr (i : Fin n) :
    splitIndexEquiv n (.inr i) = (Fin.castLE (by omega) i).rev := by
  ext
  simp only [splitIndexEquiv, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr,
    Fin.revPerm_apply, finSumFinEquiv_apply_right, finCongr_apply, Fin.val_cast, Fin.val_natAdd,
    Fin.val_rev, Fin.val_castLE]
  omega

/-- The basis `splitEvenDualBasis` of the split even space, indexed by the coordinates of
`A^{2n}`. -/
private noncomputable def splitCoordBasis : Module.Basis (Fin (2 * n)) A (SplitEvenSpace A n) :=
  (splitEvenDualBasis A n).reindex (splitIndexEquiv n)

private theorem splitCoordBasis_equivFun_symm_fst (x : Fin (2 * n) → A) (y : Fin n → A) :
    ((splitCoordBasis A n).equivFun.symm x).1 y = ∑ i, x (Fin.castLE (by omega) i) * y i := by
  rw [Module.Basis.equivFun_symm_apply, splitCoordBasis, ← (splitIndexEquiv n).sum_comp,
    Fintype.sum_sum_type]
  simp only [Module.Basis.reindex_apply, Equiv.symm_apply_apply]
  simp [splitIndexEquiv_inl, Prod.fst_sum, LinearMap.sum_apply]

private theorem splitCoordBasis_equivFun_symm_snd (x : Fin (2 * n) → A) (i : Fin n) :
    ((splitCoordBasis A n).equivFun.symm x).2 i = x (Fin.castLE (by omega) i).rev := by
  rw [Module.Basis.equivFun_symm_apply, splitCoordBasis, ← (splitIndexEquiv n).sum_comp,
    Fintype.sum_sum_type]
  simp only [Module.Basis.reindex_apply, Equiv.symm_apply_apply]
  simp [splitIndexEquiv_inr, Prod.snd_sum, Pi.single_apply]

/-- **The standard split form `q_{2n}` in coordinates.** The linear equivalence from `A^{2n}` to
the split even space `M* × M`, `M = Aⁿ`, sending the standard basis to `e₁, …, eₙ, fₙ, …, f₁`,
where `eᵢ` is the `i`-th dual coordinate functional and `fᵢ` the `i`-th coordinate vector, is an
isometry from `q_{2n}(x) = Σ_{i < n} x_i x_{2n-1-i}` to `TauCeti.splitEvenForm A n`. -/
noncomputable def splitFormIsometryEquiv :
    (splitForm A (2 * n)).IsometryEquiv (splitEvenForm A n) where
  toLinearEquiv := (splitCoordBasis A n).equivFun.symm
  map_app' x := by
    change splitEvenForm A n ((splitCoordBasis A n).equivFun.symm x) = splitForm A (2 * n) x
    have h₁ (i : Fin n) : 2 * ((Fin.castLE (by omega) i : Fin (2 * n)) : ℕ) < 2 * n := by
      rw [Fin.val_castLE]
      omega
    have h₂ (i : Fin n) : ¬ 2 * (((Fin.castLE (by omega) i : Fin (2 * n)).rev : Fin (2 * n)) : ℕ) <
        2 * n := by
      rw [Fin.val_rev, Fin.val_castLE]
      omega
    rw [splitEvenForm_apply, splitCoordBasis_equivFun_symm_fst, splitForm_apply,
      ← (splitIndexEquiv n).sum_comp, Fintype.sum_sum_type]
    simp only [splitIndexEquiv_inl, splitIndexEquiv_inr, splitCoordBasis_equivFun_symm_snd, h₁, h₂,
      ↓reduceIte, Finset.sum_const_zero, add_zero]

/-- The dual-coordinate part of the image of `x`: the functional `y ↦ Σ_{i < n} x_i y_i`. -/
theorem splitFormIsometryEquiv_apply_fst (x : Fin (2 * n) → A) (y : Fin n → A) :
    (splitFormIsometryEquiv A n x).1 y = ∑ i, x (Fin.castLE (by omega) i) * y i :=
  splitCoordBasis_equivFun_symm_fst A n x y

/-- The coordinate part of the image of `x`: its `i`-th entry is `x_{2n-1-i}`. -/
theorem splitFormIsometryEquiv_apply_snd (x : Fin (2 * n) → A) (i : Fin n) :
    (splitFormIsometryEquiv A n x).2 i = x (Fin.castLE (by omega) i).rev :=
  splitCoordBasis_equivFun_symm_snd A n x i

/-- The coordinate isometry commutes with base change along an algebra `A → B`. -/
theorem splitEvenSpaceBaseChange_splitFormIsometryEquiv (B : Type*) [CommRing B] [Algebra A B]
    (x : Fin (2 * n) → A) :
    splitEvenSpaceBaseChange A B n (splitFormIsometryEquiv A n x) =
      splitFormIsometryEquiv B n (algebraMap A B ∘ x) := by
  refine Prod.ext (LinearMap.ext fun y ↦ ?_) (funext fun i ↦ ?_)
  · rw [splitEvenSpaceBaseChange_fst_apply, splitFormIsometryEquiv_apply_fst]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [splitFormIsometryEquiv_apply_fst, Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj])
      (by simp), Pi.single_eq_same, mul_one, Algebra.smul_def, Function.comp_apply]
  · rw [splitEvenSpaceBaseChange_snd, splitFormIsometryEquiv_apply_snd,
      splitFormIsometryEquiv_apply_snd, Function.comp_apply]

end Coordinates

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

/-- The orthogonal automorphism of a point of `O(q_{2n})` commutes with base change along a
morphism of value algebras. -/
private theorem splitEvenSpaceBaseChange_splitPointsMulEquiv {B : Type*} [CommRing B]
    [Algebra R B] (φ : A →ₐ[R] B)
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R (2 * n) (splitForm R (2 * n)))
      (CommAlgCat.of R A)) (v : SplitEvenSpace A n) :
    letI := φ.toRingHom.toAlgebra
    splitEvenSpaceBaseChange A B n
        ((splitPointsMulEquiv R n A p : SplitEvenSpace A n ≃ₗ[A] SplitEvenSpace A n) v) =
      (splitPointsMulEquiv R n B
          (AlgHom.mapValue (H := coordinateHopfAlgebra R (2 * n) (splitForm R (2 * n))) φ p) :
        SplitEvenSpace B n ≃ₗ[B] SplitEvenSpace B n) (splitEvenSpaceBaseChange A B n v) := by
  let _ : Algebra A B := φ.toRingHom.toAlgebra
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

/-! ### Points of the constant group `ℤ/2ℤ` -/

section ConstantTwo

/-- The nontrivial element of `ℤ/2ℤ`, written multiplicatively. -/
local notation "τ" => Multiplicative.ofAdd (1 : ZMod 2)

variable {R : Type u} [CommRing R] {A : Type w} [CommRing A] [Algebra R A]

private theorem eq_one_or_eq_tau (x : Multiplicative (ZMod 2)) : x = 1 ∨ x = τ := by
  revert x
  decide

private theorem one_ne_tau : (1 : Multiplicative (ZMod 2)) ≠ τ := by
  decide

/-- The algebra map `(ℤ/2ℤ → R) → A`, `f ↦ f 0 • (1 - e) + f 1 • e`, of an idempotent `e`. -/
private noncomputable def idempotentFunctionAlgHom (e : A) (he : IsIdempotentElem e) :
    (Multiplicative (ZMod 2) → R) →ₐ[R] A :=
  AlgHom.ofLinearMap
    ((LinearMap.proj (R := R) (φ := fun _ : Multiplicative (ZMod 2) ↦ R) 1).smulRight (1 - e) +
      (LinearMap.proj (R := R) (φ := fun _ : Multiplicative (ZMod 2) ↦ R) τ).smulRight e)
    (by simp)
    (fun f g ↦ by
      simp only [LinearMap.add_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
        Pi.mul_apply, Algebra.smul_def, map_mul]
      linear_combination (algebraMap R A (f τ) - algebraMap R A (f 1)) *
        (algebraMap R A (g 1) - algebraMap R A (g τ)) * he.eq)

/-- The point of the constant group `ℤ/2ℤ` with values in `A` given by an idempotent `e`: it is
the nontrivial element where `e = 1` and the identity where `e = 0`. -/
private noncomputable def idempotentPoint (e : A) (he : IsIdempotentElem e) :
    WithConv (ConstantGroup.coordinateRing R (Multiplicative (ZMod 2)) →ₐ[R] A) :=
  toConv ((idempotentFunctionAlgHom e he).comp
    (ConstantGroup.functionAlgEquiv R (Multiplicative (ZMod 2))).toAlgHom)

private theorem idempotentPoint_delta (e : A) (he : IsIdempotentElem e) :
    (idempotentPoint (R := R) e he).ofConv
        (ConstantGroup.delta R (Multiplicative (ZMod 2)) τ) = e := by
  simp [idempotentPoint, idempotentFunctionAlgHom, one_ne_tau]

private theorem delta_one :
    ConstantGroup.delta R (Multiplicative (ZMod 2)) 1 =
      1 - ConstantGroup.delta R (Multiplicative (ZMod 2)) τ := by
  apply (ConstantGroup.functionAlgEquiv R (Multiplicative (ZMod 2))).injective
  funext x
  rcases eq_one_or_eq_tau x with rfl | rfl <;> simp [one_ne_tau, one_ne_tau.symm]

private theorem isIdempotentElem_delta :
    IsIdempotentElem (ConstantGroup.delta R (Multiplicative (ZMod 2)) τ) := by
  have h : ConstantGroup.functionAlgEquiv R (Multiplicative (ZMod 2))
      (ConstantGroup.delta R (Multiplicative (ZMod 2)) τ *
        ConstantGroup.delta R (Multiplicative (ZMod 2)) τ) =
      ConstantGroup.functionAlgEquiv R (Multiplicative (ZMod 2))
        (ConstantGroup.delta R (Multiplicative (ZMod 2)) τ) := by
    rw [map_mul, ConstantGroup.functionAlgEquiv_delta, ← Pi.single_mul, mul_one]
  exact (ConstantGroup.functionAlgEquiv R (Multiplicative (ZMod 2))).injective h

/-- A point of the constant group `ℤ/2ℤ` is determined by its value on the indicator function of
the nontrivial element. -/
private theorem constantTwo_point_ext
    {p p' : WithConv (ConstantGroup.coordinateRing R (Multiplicative (ZMod 2)) →ₐ[R] A)}
    (h : p.ofConv (ConstantGroup.delta R (Multiplicative (ZMod 2)) τ) =
      p'.ofConv (ConstantGroup.delta R (Multiplicative (ZMod 2)) τ)) : p = p' := by
  set F := ConstantGroup.functionAlgEquiv R (Multiplicative (ZMod 2))
  have hf (f : ConstantGroup.coordinateRing R (Multiplicative (ZMod 2))) :
      f = F f 1 • 1 + (F f τ - F f 1) • ConstantGroup.delta R (Multiplicative (ZMod 2)) τ := by
    apply F.injective
    funext x
    rcases eq_one_or_eq_tau x with rfl | rfl <;> simp [F, one_ne_tau]
  apply WithConv.ofConv_injective
  refine AlgHom.ext fun f ↦ ?_
  rw [hf f]
  simp only [map_add, map_smul, _root_.map_one, h]

/-- The value of a convolution product of points of `ℤ/2ℤ` on the indicator function of the
nontrivial element: `(p p')(δ) = (1 - p(δ)) p'(δ) + p(δ) (1 - p'(δ))`. -/
private theorem mul_ofConv_delta
    (p p' : WithConv (ConstantGroup.coordinateRing R (Multiplicative (ZMod 2)) →ₐ[R] A)) :
    (p * p').ofConv (ConstantGroup.delta R (Multiplicative (ZMod 2)) τ) =
      (1 - p.ofConv (ConstantGroup.delta R (Multiplicative (ZMod 2)) τ)) *
          p'.ofConv (ConstantGroup.delta R (Multiplicative (ZMod 2)) τ) +
        p.ofConv (ConstantGroup.delta R (Multiplicative (ZMod 2)) τ) *
          (1 - p'.ofConv (ConstantGroup.delta R (Multiplicative (ZMod 2)) τ)) := by
  rw [AlgHom.convMul_apply, ConstantGroup.comul_delta, map_sum,
    Fintype.sum_eq_add 1 τ one_ne_tau fun x hx ↦ ((eq_one_or_eq_tau x).elim hx.1 hx.2).elim]
  simp only [Algebra.TensorProduct.lift_tmul, inv_one, one_mul, inv_mul_cancel, delta_one,
    map_sub, _root_.map_one]

private theorem one_ofConv_delta :
    (1 : WithConv (ConstantGroup.coordinateRing R (Multiplicative (ZMod 2)) →ₐ[R] A)).ofConv
      (ConstantGroup.delta R (Multiplicative (ZMod 2)) τ) = 0 := by
  rw [AlgHom.convOne_apply, ConstantGroup.counit_apply, ConstantGroup.functionAlgEquiv_delta]
  simp [one_ne_tau]

end ConstantTwo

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
  toFun p := idempotentPoint (splitEvenDickson (splitPointsMulEquiv R n A p))
    (isIdempotentElem_splitEvenDickson _)
  map_one' := constantTwo_point_ext <| by
    rw [idempotentPoint_delta, _root_.map_one (splitPointsMulEquiv R n A), splitEvenDickson_one,
      one_ofConv_delta]
  map_mul' p p' := constantTwo_point_ext <| by
    rw [idempotentPoint_delta, _root_.map_mul (splitPointsMulEquiv R n A), splitEvenDickson_mul,
      mul_ofConv_delta, idempotentPoint_delta, idempotentPoint_delta]
    ring

private theorem splitDicksonPointsHom_delta {A : Type w} [CommRing A] [Algebra R A]
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R (2 * n) (splitForm R (2 * n)))
      (CommAlgCat.of R A)) :
    (splitDicksonPointsHom R n A p).ofConv (ConstantGroup.delta R (Multiplicative (ZMod 2)) τ) =
      splitEvenDickson (splitPointsMulEquiv R n A p) :=
  idempotentPoint_delta _ _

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
  apply constantTwo_point_ext
  rw [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply, splitDicksonPointsHom_delta,
    splitDicksonPointsHom_delta]
  let _ : Algebra A B := φ.toRingHom.toAlgebra
  exact (splitEvenDickson_of_splitEvenSpaceBaseChange _ _
    (splitEvenSpaceBaseChange_splitPointsMulEquiv φ p)).symm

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
theorem splitDicksonMap_delta
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R (2 * n) (splitForm R (2 * n)))
      (CommAlgCat.of R A)) :
    p.ofConv ((splitDicksonMap R n).hom (ConstantGroup.delta R (Multiplicative (ZMod 2)) τ)) =
      splitEvenDickson (splitPointsMulEquiv R n A p) := by
  -- Every point is the image of the universal point `AlgHom.id` under its own value map, so the
  -- formula follows from the natural transformation at the universal point.
  have h := CommHopfAlgCat.mapPointsFunctor_homOfPointsMap_app (splitDicksonPointsMap R n)
    (CommAlgCat.of R A) p
  rw [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply] at h
  have happ : (splitDicksonPointsMap R n).app
      (CommAlgCat.of R (coordinateHopfAlgebra R (2 * n) (splitForm R (2 * n))))
      (toConv (AlgHom.id R (coordinateHopfAlgebra R (2 * n) (splitForm R (2 * n))))) =
      splitDicksonPointsHom R n (coordinateHopfAlgebra R (2 * n) (splitForm R (2 * n)))
        (toConv (AlgHom.id R (coordinateHopfAlgebra R (2 * n) (splitForm R (2 * n))))) := rfl
  rw [happ, mapValue_splitDicksonPointsHom, AlgHom.mapValue_apply, ofConv_toConv,
    AlgHom.comp_id, toConv_ofConv] at h
  rw [← splitDicksonPointsHom_delta, ← h]
  rfl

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
  rw [det_eq_one_sub_two_mul_splitDicksonMap_delta, sub_sub_cancel, ← mul_assoc, invOf_mul_self,
    one_mul]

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
    isIdempotentElem_delta.map x.ofConv
  refine ⟨(splitPointsMulEquiv R n A).symm (splitEvenMixedSwap 0 hε), constantTwo_point_ext ?_⟩
  rw [BialgHom.mapDomain_apply_apply, splitDicksonMap_delta, MulEquiv.apply_symm_apply,
    splitEvenDickson_splitEvenMixedSwap]

end Surjective

end QuadraticOrthogonal

end TauCeti
