/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight
public import TauCeti.AlgebraicGeometry.EllipticCurve.VariableChange.Basic

import TauCeti.RingTheory.Flat.Amitsur.Basic
import TauCeti.RingTheory.Flat.Amitsur.Unit
import TauCeti.RingTheory.TensorProduct.Maps

/-!
# Faithfully flat descent of Weierstrass curves

Let `S` be a faithfully flat `R`-algebra and `W` a Weierstrass curve over `S`. Descent data on `W`
relative to `R → S` are given by a change of variables `C` over `S ⊗[R] S` which carries the
second pullback of `W` to the first, `C • W₂ = W₁`, and which satisfies the cocycle condition
`C₁₂ * C₂₃ = C₁₃` over `S ⊗[R] (S ⊗[R] S)`
(`WeierstrassCurve.VariableChange.IsDescentCocycle`). This file shows that, Zariski-locally on
`R`, a change of variables over `S` carries `W` to the base change of a Weierstrass curve over `R`,
compatibly with `C`
(`WeierstrassCurve.VariableChange.IsDescentCocycle.exists_notMem_and_smul_map_eq_map`).

The group of changes of variables is an iterated extension of additive groups by the multiplicative
group, and the cocycle is split one step at a time. The unit `u` of `C` is a unit cocycle, so it is
a coboundary Zariski-locally on `R` (`TauCeti.Amitsur.exists_notMem_and_mul_eq_algebraMap`). This
is the only step which needs a localization, and the obstruction is the invertible module of
invariant differentials. Once `u = 1`, the coefficients `r` and `s` are additive cocycles, hence
coboundaries by exactness of the Amitsur complex
(`TauCeti.Amitsur.exists_includeLeftSubRight_eq`), and once they vanish so is `t`. When `C = 1`,
the two pullbacks of `W` agree, and its coefficients lie in `R`.

This splitting is the faithfully flat analogue of the dévissage for Galois cocycles in
`TauCeti.AlgebraicGeometry.EllipticCurve.Twist.Descent`
(`WeierstrassCurve.VariableChange.exists_eq_mul_map_inv`), whose order of steps it follows.

## Main definitions

* `WeierstrassCurve.VariableChange.evalPair`: the value of a change of variables over `S ⊗[R] S`
  at a pair of points of `S`.
* `WeierstrassCurve.VariableChange.IsDescentCocycle`: the cocycle condition for a change of
  variables over `S ⊗[R] S`.

## Main results

* `WeierstrassCurve.VariableChange.IsDescentCocycle.baseChange` and
  `WeierstrassCurve.VariableChange.IsDescentCocycle.conj`: descent cocycles are stable under base
  change and under a change of presentation.
* `WeierstrassCurve.VariableChange.IsDescentCocycle.exists_map_mul_eq_map`: a descent cocycle whose
  unit is a coboundary is a coboundary.
* `WeierstrassCurve.exists_map_eq_of_map_eq`: a Weierstrass curve over `S` whose two pullbacks to
  `S ⊗[R] S` agree is the base change of a Weierstrass curve over `R`, whenever `R → S` is effective
  for descent of elements.
* `WeierstrassCurve.VariableChange.IsDescentCocycle.exists_notMem_and_smul_map_eq_map`: descent of
  Weierstrass curves, Zariski-locally on the base.

## References

* P. Deligne, *Courbes elliptiques : formulaire d'après J. Tate*, in Modular Functions of One
  Variable IV, Lecture Notes in Mathematics 476, Springer, 1975.
* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, 2.2.
-/

public section

universe v w

open TensorProduct Algebra.TensorProduct

namespace WeierstrassCurve

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

namespace VariableChange

/-! ### Values at a pair of points -/

section EvalPair

variable {T T' : Type*} [CommRing T] [Algebra R T] [CommRing T'] [Algebra R T']

/-- The **value** `C(x, y)` of a change of variables `C` over `S ⊗[R] S` at a pair of points `x`,
`y` of `S` with values in an `R`-algebra `T`: the image of `C` under `a ⊗ b ↦ x a * y b`. -/
def evalPair (C : VariableChange (S ⊗[R] S)) (x y : S →ₐ[R] T) : VariableChange T :=
  C.map ((productMap x y : S ⊗[R] S →ₐ[R] T) : S ⊗[R] S →+* T)

/-- The defining equation of the value at a pair of points. -/
theorem evalPair_def (C : VariableChange (S ⊗[R] S)) (x y : S →ₐ[R] T) :
    C.evalPair x y = C.map ((productMap x y : S ⊗[R] S →ₐ[R] T) : S ⊗[R] S →+* T) :=
  (rfl)

@[simp]
theorem coe_evalPair_u (C : VariableChange (S ⊗[R] S)) (x y : S →ₐ[R] T) :
    ((C.evalPair x y).u : T) = productMap x y (C.u : S ⊗[R] S) :=
  (rfl)

@[simp]
theorem evalPair_r (C : VariableChange (S ⊗[R] S)) (x y : S →ₐ[R] T) :
    (C.evalPair x y).r = productMap x y C.r :=
  (rfl)

@[simp]
theorem evalPair_s (C : VariableChange (S ⊗[R] S)) (x y : S →ₐ[R] T) :
    (C.evalPair x y).s = productMap x y C.s :=
  (rfl)

@[simp]
theorem evalPair_t (C : VariableChange (S ⊗[R] S)) (x y : S →ₐ[R] T) :
    (C.evalPair x y).t = productMap x y C.t :=
  (rfl)

/-- The image of `C` under an `R`-algebra homomorphism `ψ` out of `S ⊗[R] S` is its value at the
images under `ψ` of the two coordinate points of `S` in `S ⊗[R] S`. -/
@[simp]
theorem evalPair_comp_includeLeft_comp_includeRight (C : VariableChange (S ⊗[R] S))
    (ψ : S ⊗[R] S →ₐ[R] T) :
    C.evalPair (ψ.comp includeLeft) (ψ.comp includeRight) = C.map (ψ : S ⊗[R] S →+* T) := by
  rw [evalPair_def, AlgHom.productMap_comp_includeLeft_includeRight]

/-- The value of `C` at the two coordinate points of `S` in `S ⊗[R] S` is `C`. -/
@[simp]
theorem evalPair_includeLeft_includeRight (C : VariableChange (S ⊗[R] S)) :
    C.evalPair (includeLeft : S →ₐ[R] S ⊗[R] S) includeRight = C := by
  simpa only [AlgHom.id_comp, AlgHom.id_toRingHom, map_id] using
    C.evalPair_comp_includeLeft_comp_includeRight (.id R (S ⊗[R] S))

/-- Values at pairs of points are compatible with `R`-algebra homomorphisms. -/
@[simp]
theorem map_evalPair (C : VariableChange (S ⊗[R] S)) (x y : S →ₐ[R] T) (ψ : T →ₐ[R] T') :
    (C.evalPair x y).map (ψ : T →+* T') = C.evalPair (ψ.comp x) (ψ.comp y) := by
  rw [evalPair_def, evalPair_def, map_map, ← comp_productMap, AlgHom.comp_toRingHom]

/-- The value at a pair of points of the trivial change of variables is trivial. -/
@[simp]
theorem evalPair_one (x y : S →ₐ[R] T) : (1 : VariableChange (S ⊗[R] S)).evalPair x y = 1 :=
  map_one _

/-- Values at a pair of points are multiplicative. -/
@[simp]
theorem evalPair_mul (C C' : VariableChange (S ⊗[R] S)) (x y : S →ₐ[R] T) :
    (C * C').evalPair x y = C.evalPair x y * C'.evalPair x y :=
  map_mul _ _ _

/-- Values at a pair of points are compatible with inverses. -/
@[simp]
theorem evalPair_inv (C : VariableChange (S ⊗[R] S)) (x y : S →ₐ[R] T) :
    C⁻¹.evalPair x y = (C.evalPair x y)⁻¹ :=
  map_inv _ _

/-- The value at `(x, y)` of the first pullback of a change of variables over `S`. -/
@[simp]
theorem evalPair_map_includeLeft (D : VariableChange S) (x y : S →ₐ[R] T) :
    (D.map ((includeLeft : S →ₐ[R] S ⊗[R] S) : S →+* S ⊗[R] S)).evalPair x y =
      D.map (x : S →+* T) := by
  ext <;> simp [VariableChange.map]

/-- The value at `(x, y)` of the second pullback of a change of variables over `S`. -/
@[simp]
theorem evalPair_map_includeRight (D : VariableChange S) (x y : S →ₐ[R] T) :
    (D.map ((includeRight : S →ₐ[R] S ⊗[R] S) : S →+* S ⊗[R] S)).evalPair x y =
      D.map (y : S →+* T) := by
  ext <;> simp [VariableChange.map]

/-- **Values of a base change.** Let `j : S → S'` be a map over `R → R'`. The base change of `C` to
`S' ⊗[R'] S'` is its value at the points `a ↦ j a ⊗ 1` and `a ↦ 1 ⊗ j a` of `S`, and the value of
this base change at a pair of points `x`, `y` of `S'` is the value of `C` at `x ∘ j` and `y ∘ j`. -/
theorem evalPair_evalPair_comp (C : VariableChange (S ⊗[R] S)) {R' S' : Type*} [CommRing R']
    [CommRing S'] [Algebra R R'] [Algebra R' S'] [Algebra R S'] [IsScalarTower R R' S']
    [Algebra R' T] [IsScalarTower R R' T] (j : S →ₐ[R] S') (x y : S' →ₐ[R'] T) :
    (C.evalPair (((includeLeft : S' →ₐ[R'] S' ⊗[R'] S').restrictScalars R).comp j)
      (((includeRight : S' →ₐ[R'] S' ⊗[R'] S').restrictScalars R).comp j)).evalPair x y =
        C.evalPair ((x.restrictScalars R).comp j) ((y.restrictScalars R).comp j) := by
  rw [evalPair_def _ x y, ← AlgHom.coe_restrictScalars R, map_evalPair]
  congr 1 <;> ext <;> simp

end EvalPair

/-- A change of variables `C` over `S ⊗[R] S` is a **descent cocycle** if
`C(x₁, x₂) * C(x₂, x₃) = C(x₁, x₃)`, where `x₁`, `x₂`, `x₃` are the three coordinate points of `S`
in `S ⊗[R] (S ⊗[R] S)`. The same identity then holds at any three points of `S`
(`IsDescentCocycle.evalPair_mul_evalPair`). -/
def IsDescentCocycle (C : VariableChange (S ⊗[R] S)) : Prop :=
  C.evalPair (T := S ⊗[R] (S ⊗[R] S)) includeLeft (includeRight.comp includeLeft) *
      C.evalPair (includeRight.comp includeLeft) (includeRight.comp includeRight) =
    C.evalPair includeLeft (includeRight.comp includeRight)

theorem isDescentCocycle_iff {C : VariableChange (S ⊗[R] S)} : C.IsDescentCocycle ↔
    C.evalPair (T := S ⊗[R] (S ⊗[R] S)) includeLeft (includeRight.comp includeLeft) *
        C.evalPair (includeRight.comp includeLeft) (includeRight.comp includeRight) =
      C.evalPair includeLeft (includeRight.comp includeRight) :=
  Iff.rfl

/-- The cocycle condition in the form `C₁₂ * C₂₃ = C₁₃`, for the three images of `C` in
`S ⊗[R] (S ⊗[R] S)`. -/
theorem isDescentCocycle_iff_map {C : VariableChange (S ⊗[R] S)} : C.IsDescentCocycle ↔
    C.map (Algebra.TensorProduct.map (.id R S) (includeLeft : S →ₐ[R] S ⊗[R] S) :
          S ⊗[R] S →+* S ⊗[R] (S ⊗[R] S)) *
        C.map ((includeRight : S ⊗[R] S →ₐ[R] S ⊗[R] (S ⊗[R] S)) : S ⊗[R] S →+* _) =
      C.map (Algebra.TensorProduct.map (.id R S) (includeRight : S →ₐ[R] S ⊗[R] S) :
        S ⊗[R] S →+* S ⊗[R] (S ⊗[R] S)) := by
  simp only [isDescentCocycle_iff, ← evalPair_comp_includeLeft_comp_includeRight,
    map_comp_includeLeft, map_comp_includeRight, AlgHom.comp_id]

namespace IsDescentCocycle

variable {C : VariableChange (S ⊗[R] S)}

/-- The cocycle condition at three points `x`, `y`, `z` of `S` with values in an `R`-algebra. -/
theorem evalPair_mul_evalPair (hC : C.IsDescentCocycle) {T : Type*} [CommRing T] [Algebra R T]
    (x y z : S →ₐ[R] T) : C.evalPair x y * C.evalPair y z = C.evalPair x z := by
  let ψ : S ⊗[R] (S ⊗[R] S) →ₐ[R] T := productMap x (productMap y z)
  have hx : ψ.comp includeLeft = x := productMap_left _ _
  have hy : ψ.comp (includeRight.comp includeLeft) = y := by
    rw [← AlgHom.comp_assoc, productMap_right, productMap_left]
  have hz : ψ.comp (includeRight.comp includeRight) = z := by
    rw [← AlgHom.comp_assoc, productMap_right, productMap_right]
  have h := congrArg (fun C ↦ VariableChange.map C (ψ : S ⊗[R] (S ⊗[R] S) →+* T))
    (isDescentCocycle_iff.mp hC)
  simpa only [map_mul, map_evalPair, hx, hy, hz] using h

/-- Descent cocycles are stable under base change along a commutative square of rings formed by
`R → R'` and `j : S → S'`: the base change of `C` is its value at the points `a ↦ j a ⊗ 1` and
`a ↦ 1 ⊗ j a` of `S` in `S' ⊗[R'] S'`. -/
theorem baseChange (hC : C.IsDescentCocycle) {R' S' : Type*} [CommRing R'] [CommRing S']
    [Algebra R R'] [Algebra R' S'] [Algebra R S'] [IsScalarTower R R' S'] (j : S →ₐ[R] S') :
    (C.evalPair (((includeLeft : S' →ₐ[R'] S' ⊗[R'] S').restrictScalars R).comp j)
      (((includeRight : S' →ₐ[R'] S' ⊗[R'] S').restrictScalars R).comp j)).IsDescentCocycle := by
  simp only [isDescentCocycle_iff, evalPair_evalPair_comp]
  exact hC.evalPair_mul_evalPair _ _ _

/-- **Descent cocycles are stable under a change of presentation.** If a change of variables `D`
over `S` is applied to the curve on which `C` is a descent cocycle, then `C` is replaced by the
cohomologous cocycle `D₁ * C * D₂⁻¹`, where `D₁` and `D₂` are the pullbacks of `D` to `S ⊗[R] S`. -/
theorem conj (hC : C.IsDescentCocycle) (D : VariableChange S) :
    (D.map ((includeLeft : S →ₐ[R] S ⊗[R] S) : S →+* S ⊗[R] S) * C *
      (D.map ((includeRight : S →ₐ[R] S ⊗[R] S) : S →+* S ⊗[R] S))⁻¹).IsDescentCocycle := by
  simp only [isDescentCocycle_iff, evalPair_mul, evalPair_inv, evalPair_map_includeLeft,
    evalPair_map_includeRight]
  rw [← isDescentCocycle_iff.mp hC]
  group

/-! ### Splitting a cocycle -/

-- A splitting of the cohomologous cocycle `D₁ * C * D₂⁻¹` gives one of `C`.
private theorem exists_of_conj (D : VariableChange S)
    (h : ∃ D' : VariableChange S, D'.map ((includeLeft : S →ₐ[R] S ⊗[R] S) : S →+* S ⊗[R] S) *
        (D.map ((includeLeft : S →ₐ[R] S ⊗[R] S) : S →+* S ⊗[R] S) * C *
          (D.map ((includeRight : S →ₐ[R] S ⊗[R] S) : S →+* S ⊗[R] S))⁻¹) =
      D'.map ((includeRight : S →ₐ[R] S ⊗[R] S) : S →+* S ⊗[R] S)) :
    ∃ D : VariableChange S, D.map ((includeLeft : S →ₐ[R] S ⊗[R] S) : S →+* S ⊗[R] S) * C =
      D.map ((includeRight : S →ₐ[R] S ⊗[R] S) : S →+* S ⊗[R] S) := by
  obtain ⟨D', hD'⟩ := h
  exact ⟨D' * D, by rw [map_mul, map_mul, ← hD']; group⟩

variable [Module.FaithfullyFlat R S]

-- `TauCeti.Amitsur.exists_includeLeftSubRight_eq` for the coefficients of a cocycle.
private theorem exists_tmul_sub_tmul_eq {c : S ⊗[R] S}
    (h : Algebra.TensorProduct.map (.id R S) (includeLeft : S →ₐ[R] S ⊗[R] S) c + 1 ⊗ₜ c =
      Algebra.TensorProduct.map (.id R S) (includeRight : S →ₐ[R] S ⊗[R] S) c) :
    ∃ b : S, b ⊗ₜ 1 - 1 ⊗ₜ b = c :=
  TauCeti.Amitsur.exists_includeLeftSubRight_eq c (by
    rw [AlgHom.lTensor_toLinearMap_apply, AlgHom.lTensor_toLinearMap_apply, ← h, sub_add_cancel_left,
      neg_add_cancel])

private theorem exists_map_mul_eq_map_of_u_r_s (hC : C.IsDescentCocycle) (hu : C.u = 1)
    (hr : C.r = 0) (hs : C.s = 0) : ∃ D : VariableChange S,
      D.map ((includeLeft : S →ₐ[R] S ⊗[R] S) : S →+* S ⊗[R] S) * C =
        D.map ((includeRight : S →ₐ[R] S ⊗[R] S) : S →+* S ⊗[R] S) := by
  obtain ⟨b, hb⟩ := exists_tmul_sub_tmul_eq (c := C.t) (by
    simpa [mul_def, hu, hr] using congrArg VariableChange.t (isDescentCocycle_iff_map.mp hC))
  refine ⟨⟨1, 0, 0, -b⟩, ?_⟩
  ext
  · simp [mul_def, VariableChange.map, hu]
  · simp [mul_def, VariableChange.map, hr]
  · simp [mul_def, VariableChange.map, hs]
  · simp only [mul_def, VariableChange.map, hu, hr, ← hb]
    simp only [neg_tmul, tmul_neg, RingHom.coe_coe, includeLeft_apply,
      includeRight_apply, Units.val_one, one_pow, mul_one, zero_mul,
      _root_.map_zero]
    abel

private theorem exists_map_mul_eq_map_of_u (hC : C.IsDescentCocycle) (hu : C.u = 1) :
    ∃ D : VariableChange S, D.map ((includeLeft : S →ₐ[R] S ⊗[R] S) : S →+* S ⊗[R] S) * C =
      D.map ((includeRight : S →ₐ[R] S ⊗[R] S) : S →+* S ⊗[R] S) := by
  obtain ⟨b, hb⟩ := exists_tmul_sub_tmul_eq (c := C.r) (by
    simpa [mul_def, hu] using congrArg VariableChange.r (isDescentCocycle_iff_map.mp hC))
  obtain ⟨b', hb'⟩ := exists_tmul_sub_tmul_eq (c := C.s) (by
    simpa [mul_def, hu, add_comm] using congrArg VariableChange.s (isDescentCocycle_iff_map.mp hC))
  refine exists_of_conj ⟨1, -b, -b', 0⟩ (exists_map_mul_eq_map_of_u_r_s (hC.conj _) ?_ ?_ ?_)
  · rw [mul_inv_u]
    simp [mul_def, VariableChange.map, hu]
  · rw [mul_inv_r]
    simp [mul_def, VariableChange.map, hu, ← hb, tmul_neg, neg_tmul, sub_eq_add_neg]
  · rw [mul_inv_s]
    simp [mul_def, VariableChange.map, hu, ← hb', tmul_neg, neg_tmul, sub_eq_add_neg]

/-- **Descent cocycles with unit a coboundary are coboundaries.** Let `S` be faithfully flat over
`R` and let `C` be a descent cocycle whose unit satisfies `u (1 ⊗ m) = m ⊗ 1` for a unit `m` of `S`.
Then there is a change of variables `D` over `S` with `D₁ * C = D₂`, where `D₁` and `D₂` are the
pullbacks of `D` to `S ⊗[R] S`. -/
theorem exists_map_mul_eq_map (hC : C.IsDescentCocycle) (m : Sˣ)
    (hm : (C.u : S ⊗[R] S) * (1 ⊗ₜ (m : S)) = (m : S) ⊗ₜ 1) : ∃ D : VariableChange S,
      D.map ((includeLeft : S →ₐ[R] S ⊗[R] S) : S →+* S ⊗[R] S) * C =
        D.map ((includeRight : S →ₐ[R] S ⊗[R] S) : S →+* S ⊗[R] S) := by
  refine exists_of_conj ⟨m⁻¹, 0, 0, 0⟩ (exists_map_mul_eq_map_of_u (hC.conj _) ?_)
  rw [mul_inv_u, mul_inv_eq_one]
  refine Units.ext ?_
  have h₁ : ((↑m⁻¹ : S) ⊗ₜ[R] (1 : S)) * ((m : S) ⊗ₜ 1) = 1 := by
    simp [Algebra.TensorProduct.one_def]
  have h₂ : ((1 : S) ⊗ₜ[R] (m : S)) * (1 ⊗ₜ (↑m⁻¹ : S)) = 1 := by
    simp [Algebra.TensorProduct.one_def]
  simp only [mul_def, VariableChange.map, Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass,
    RingHom.coe_coe, includeLeft_apply, includeRight_apply]
  linear_combination ((↑m⁻¹ : S) ⊗ₜ[R] (1 : S)) * (1 ⊗ₜ (↑m⁻¹ : S)) * hm -
    ((↑m⁻¹ : S) ⊗ₜ[R] (1 : S)) * C.u * h₂ + (1 ⊗ₜ (↑m⁻¹ : S)) * h₁

end IsDescentCocycle

end VariableChange

/-! ### Descent of Weierstrass curves -/

/-- **Descent of Weierstrass equations.** Suppose that `R → S` is effective for descent of elements,
that is, that the elements `b` of `S` with `b ⊗ 1 = 1 ⊗ b` are those of `R`, for instance that `S`
is faithfully flat over `R` (`Algebra.IsEffective.of_faithfullyFlat`). Then a Weierstrass curve over
`S` whose two pullbacks to `S ⊗[R] S` are equal is the base change of a Weierstrass curve over `R`.
-/
theorem exists_map_eq_of_map_eq (hRS : Algebra.IsEffective R S) {W : WeierstrassCurve S}
    (h : W.map ((includeLeft : S →ₐ[R] S ⊗[R] S) : S →+* S ⊗[R] S) =
      W.map ((includeRight : S →ₐ[R] S ⊗[R] S) : S →+* S ⊗[R] S)) :
    ∃ W₀ : WeierstrassCurve R, W₀.map (algebraMap R S) = W := by
  have key {b : S} (hb : b ⊗ₜ[R] (1 : S) = 1 ⊗ₜ b) : ∃ a, algebraMap R S a = b :=
    (hRS _).mp (by rw [includeLeftSubRight_apply, hb, sub_self])
  obtain ⟨a₁, h₁⟩ := key (by simpa using congrArg WeierstrassCurve.a₁ h)
  obtain ⟨a₂, h₂⟩ := key (by simpa using congrArg WeierstrassCurve.a₂ h)
  obtain ⟨a₃, h₃⟩ := key (by simpa using congrArg WeierstrassCurve.a₃ h)
  obtain ⟨a₄, h₄⟩ := key (by simpa using congrArg WeierstrassCurve.a₄ h)
  obtain ⟨a₆, h₆⟩ := key (by simpa using congrArg WeierstrassCurve.a₆ h)
  exact ⟨⟨a₁, a₂, a₃, a₄, a₆⟩, WeierstrassCurve.ext h₁ h₂ h₃ h₄ h₆⟩

-- `exists_notMem_and_smul_map_eq_map` when the unit of the cocycle is a coboundary.
private theorem exists_smul_eq_map [Module.FaithfullyFlat R S] {C : VariableChange (S ⊗[R] S)}
    (hC : C.IsDescentCocycle) {W : WeierstrassCurve S}
    (hW : C • W.map ((includeRight : S →ₐ[R] S ⊗[R] S) : S →+* S ⊗[R] S) =
      W.map ((includeLeft : S →ₐ[R] S ⊗[R] S) : S →+* S ⊗[R] S)) (m : Sˣ)
    (hm : (C.u : S ⊗[R] S) * (1 ⊗ₜ (m : S)) = (m : S) ⊗ₜ 1) :
    ∃ (W₀ : WeierstrassCurve R) (D : VariableChange S), D • W = W₀.map (algebraMap R S) ∧
      D.map ((includeLeft : S →ₐ[R] S ⊗[R] S) : S →+* S ⊗[R] S) * C =
        D.map ((includeRight : S →ₐ[R] S ⊗[R] S) : S →+* S ⊗[R] S) := by
  obtain ⟨D, hD⟩ := hC.exists_map_mul_eq_map m hm
  obtain ⟨W₀, hW₀⟩ := exists_map_eq_of_map_eq (.of_faithfullyFlat R S) (W := D • W) (by
    rw [← map_variableChange, ← map_variableChange, ← hW, ← hD, mul_smul])
  exact ⟨W₀, D, hW₀.symm, hD⟩

-- `exists_notMem_and_smul_map_eq_map` for a base change `S' / R'` of `S / R` over which the unit of
-- the cocycle becomes a coboundary. The rings are kept abstract for the sake of elaboration.
private theorem exists_smul_map_eq_map {C : VariableChange (S ⊗[R] S)} (hC : C.IsDescentCocycle)
    {W : WeierstrassCurve S}
    (hW : C • W.map ((includeRight : S →ₐ[R] S ⊗[R] S) : S →+* S ⊗[R] S) =
      W.map ((includeLeft : S →ₐ[R] S ⊗[R] S) : S →+* S ⊗[R] S))
    {R' S' : Type*} [CommRing R'] [CommRing S'] [Algebra R R'] [Algebra R' S'] [Algebra R S']
    [IsScalarTower R R' S'] [Module.FaithfullyFlat R' S'] (j : S →ₐ[R] S') {m : S}
    (hj : IsUnit (j m)) (hm : (C.u : S ⊗[R] S) * (1 ⊗ₜ m) = m ⊗ₜ 1) :
    ∃ (W₀ : WeierstrassCurve R') (D : VariableChange S'),
      D • W.map (j : S →+* S') = W₀.map (algebraMap R' S') ∧
        ∀ {T : Type w} [CommRing T] [Algebra R T] [Algebra R' T] [IsScalarTower R R' T]
          (x y : S' →ₐ[R'] T), D.map (x : S' →+* T) *
            C.evalPair ((x.restrictScalars R).comp j) ((y.restrictScalars R).comp j) =
              D.map (y : S' →+* T) := by
  let x₁ := ((includeLeft : S' →ₐ[R'] S' ⊗[R'] S').restrictScalars R).comp j
  let x₂ := ((includeRight : S' →ₐ[R'] S' ⊗[R'] S').restrictScalars R).comp j
  let κ : S ⊗[R] S →ₐ[R] S' ⊗[R'] S' := productMap x₁ x₂
  have h₁ : (κ : S ⊗[R] S →+* S' ⊗[R'] S').comp
      ((includeLeft : S →ₐ[R] S ⊗[R] S) : S →+* S ⊗[R] S) =
      ((includeLeft : S' →ₐ[R'] S' ⊗[R'] S') : S' →+* S' ⊗[R'] S').comp (j : S →+* S') := by
    rw [← AlgHom.comp_toRingHom, productMap_left, AlgHom.comp_toRingHom,
      AlgHom.coe_restrictScalars]
  have h₂ : (κ : S ⊗[R] S →+* S' ⊗[R'] S').comp
      ((includeRight : S →ₐ[R] S ⊗[R] S) : S →+* S ⊗[R] S) =
      ((includeRight : S' →ₐ[R'] S' ⊗[R'] S') : S' →+* S' ⊗[R'] S').comp (j : S →+* S') := by
    rw [← AlgHom.comp_toRingHom, productMap_right, AlgHom.comp_toRingHom,
      AlgHom.coe_restrictScalars]
  obtain ⟨W₀, D, hD, hDC⟩ := exists_smul_eq_map (hC.baseChange j) (W := W.map (j : S →+* S')) (by
      have h := congrArg (WeierstrassCurve.map · (κ : S ⊗[R] S →+* S' ⊗[R'] S')) hW
      rwa [← map_variableChange, map_map, map_map, h₁, h₂, ← map_map, ← map_map] at h) hj.unit (by
      simpa [κ, x₁, x₂] using congrArg κ hm)
  refine ⟨W₀, D, hD, fun {T} _ _ _ _ x y ↦ ?_⟩
  simpa only [VariableChange.evalPair_mul, VariableChange.evalPair_evalPair_comp,
    VariableChange.evalPair_map_includeLeft,
    VariableChange.evalPair_map_includeRight] using congrArg (fun D ↦ D.evalPair x y) hDC

/-- **Descent of Weierstrass curves, Zariski-locally on the base.** Let `S` be faithfully flat over
`R`, let `C` be a descent cocycle over `S ⊗[R] S` and let `W` be a Weierstrass curve over `S` with
`C • W₂ = W₁`, where `W₁` and `W₂` are its two pullbacks to `S ⊗[R] S`. For every proper ideal `I`
of `R`, for instance a prime, there is `f ∉ I` such that, over the base change `S' = R' ⊗[R] S` to
`R' = R[1/f]`, a change of variables `D` carries `W` to the base change of a Weierstrass curve `W₀`
over `R'`, compatibly with `C`: at every pair of points `x`, `y` of `S'` with values in an
`R'`-algebra, `D(x) * C(x, y) = D(y)`. -/
theorem VariableChange.IsDescentCocycle.exists_notMem_and_smul_map_eq_map
    [Module.FaithfullyFlat R S] {C : VariableChange (S ⊗[R] S)} (hC : C.IsDescentCocycle)
    {W : WeierstrassCurve S}
    (hW : C • W.map ((includeRight : S →ₐ[R] S ⊗[R] S) : S →+* S ⊗[R] S) =
      W.map ((includeLeft : S →ₐ[R] S ⊗[R] S) : S →+* S ⊗[R] S)) {I : Ideal R} (hI : I ≠ ⊤) :
    ∃ f ∉ I, ∀ (R' : Type v) [CommRing R'] [Algebra R R'] [IsLocalization.Away f R'],
      ∃ (W₀ : WeierstrassCurve R') (D : VariableChange (R' ⊗[R] S)),
        D • W.map ((includeRight : S →ₐ[R] R' ⊗[R] S) : S →+* R' ⊗[R] S) =
            W₀.map (algebraMap R' (R' ⊗[R] S)) ∧
          ∀ {T : Type w} [CommRing T] [Algebra R T] [Algebra R' T] [IsScalarTower R R' T]
            (x y : R' ⊗[R] S →ₐ[R'] T),
            D.map (x : R' ⊗[R] S →+* T) * C.evalPair ((x.restrictScalars R).comp includeRight)
              ((y.restrictScalars R).comp includeRight) = D.map (y : R' ⊗[R] S →+* T) := by
  obtain ⟨f, hf, m, n, hmn, hm⟩ := TauCeti.Amitsur.exists_notMem_and_mul_eq_algebraMap C.u.isUnit
    (by
      simpa [mul_def, VariableChange.map] using
        congrArg (fun C ↦ (C.u : S ⊗[R] (S ⊗[R] S))) (isDescentCocycle_iff_map.mp hC)) hI
  refine ⟨f, hf, fun R' _ _ _ ↦ ?_⟩
  refine exists_smul_map_eq_map hC hW _ (isUnit_of_mul_isUnit_left (y := includeRight n) ?_) hm
  rw [← _root_.map_mul, hmn, AlgHom.commutes, IsScalarTower.algebraMap_apply R R']
  exact (IsLocalization.Away.algebraMap_isUnit f).map _

end WeierstrassCurve
