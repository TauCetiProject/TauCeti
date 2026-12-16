/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Projectivization.Action
public import TauCeti.Dynamics.RationalMap.Basic

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
import TauCeti.LinearAlgebra.Projectivization.Basic

/-!
# The action of a rational map on the points of the projective line

A rational self-map `f` of `ℙ¹` over a field `K` with homogeneous lift `F = (F₀, F₁)` acts on the
points of `ℙ¹(K) = ℙ K (Fin 2 → K)` by `[x] ↦ [F(x)] = [F₀(x) : F₁(x)]`. This is well defined
because `F(x) ≠ 0` for `x ≠ 0` and `F(c x) = cᵈ F(x)`, and it does not depend on the lift, since
scaling `F` by `c ∈ Kˣ` scales `F(x)` by `c`. Composition of lifts evaluates as composition of
maps, so the action is a monoid homomorphism `TauCeti.RationalMap.toEnd` from the monoid of
rational maps to the monoid `Function.End (ℙ K (Fin 2 → K))` of self-maps of `ℙ¹(K)`. In
particular the point map of the `n`-th power `f ^ n` is the `n`-th iterate of the point map of
`f`, which is what orbits, periodic points and preperiodic points of `f` are taken with respect
to.

Over an infinite field a rational map is determined by its action on `ℙ¹(K)`: if lifts `F` and
`G` give the same point everywhere, then `F₀ G₁ - G₀ F₁` vanishes at every `(t, 1)`, so the
dehomogenizations satisfy `F₀(X, 1) G₁(X, 1) = G₀(X, 1) F₁(X, 1)`, and this identity determines a
map of positive degree (`TauCeti.RationalMap.mk_eq_mk_of_aeval_X_one_mul_eq`). Over a finite
field `K` with `q` elements this fails: `z ↦ z ^ q` fixes every point of `ℙ¹(K)` but is not the
identity map, as its degree is `q`. So the action is injective exactly when `K` is infinite.

## Main definitions

* `TauCeti.RationalMap.toEnd`: the action of rational maps on `ℙ¹(K)`, as a monoid homomorphism
  `RationalMap K →* Function.End (ℙ K (Fin 2 → K))`.

## Main results

* `TauCeti.RationalMap.toEnd_mk`: the class of a lift `F` sends `[x]` to `[F(x)]`.
* `TauCeti.RationalMap.toEnd_mul_apply`, `TauCeti.RationalMap.toEnd_pow`: the action of a
  composite is the composite of the actions, and `f ^ n` acts by the `n`-th iterate.
* `TauCeti.RationalMap.toEnd_ofPolynomial_mk`, `TauCeti.RationalMap.toEnd_ofPolynomial_mk_one_zero`:
  the polynomial map `z ↦ p(z)` sends `[x : 1]` to `[p(x) : 1]`, and fixes `∞ = [1 : 0]` when
  `p` has positive degree.
* `TauCeti.RationalMap.toEnd_mk_ofConst`, `TauCeti.RationalMap.toEnd_mk_ofGL`: a constant map
  sends every point to its value, and the map of `γ ∈ GL₂(K)` acts by `γ`.
* `TauCeti.RationalMap.toEnd_injective`: over an infinite field a rational map is determined by
  its action on `ℙ¹(K)`.
* `TauCeti.RationalMap.toEnd_ofPolynomial_X_pow_card`: over a finite field with `q` elements,
  `z ↦ z ^ q` acts as the identity.
* `TauCeti.RationalMap.toEnd_injective_iff`: the action is injective exactly when `K` is infinite.

## References

* J. H. Silverman, *Lecture Notes on Arithmetic Dynamics*, Arizona Winter School (2010), §2.1.
* R. Rumely, *The minimal resultant locus*, Acta Arith. 169 (2015), §0.
-/

public section

open MvPolynomial
open scoped LinearAlgebra.Projectivization Polynomial

namespace TauCeti

namespace RationalMap

variable {K : Type*} [Field K] {d e : ℕ}

/-- The self-map `[x] ↦ [F(x)]` of `ℙ¹(K)` induced by a homogeneous lift `F`. -/
private noncomputable def pointMap (F : HomogeneousLift K d) :
    ℙ K (Fin 2 → K) → ℙ K (Fin 2 → K) :=
  Projectivization.lift (fun v ↦ Projectivization.mk K (F.eval v) (F.eval_ne_zero v.property)) <| by
    rintro ⟨v, hv⟩ ⟨w, hw⟩ t (rfl : v = t • w)
    exact (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr ⟨t ^ d, (F.eval_smul t w).symm⟩

private theorem pointMap_mk (F : HomogeneousLift K d) {x : Fin 2 → K} (hx : x ≠ 0) :
    pointMap F (Projectivization.mk K x hx) =
      Projectivization.mk K (F.eval x) (F.eval_ne_zero hx) :=
  (rfl)

/-- Scaling a lift does not change its map of `ℙ¹(K)`. -/
private theorem pointMap_smul (c : Kˣ) (F : HomogeneousLift K d) :
    pointMap (c • F) = pointMap F := by
  funext P
  induction P using Projectivization.ind with | h x hx =>
  rw [pointMap_mk, pointMap_mk, Projectivization.mk_eq_mk_iff]
  exact ⟨c, by rw [HomogeneousLift.smul_eval, Units.smul_def]⟩

/-- The point map of a rational map, descended from the point maps of its lifts. -/
private noncomputable def toEndFun : RationalMap K → ℙ K (Fin 2 → K) → ℙ K (Fin 2 → K) :=
  lift (fun _ F ↦ pointMap F) fun _ ↦ pointMap_smul

private theorem toEndFun_mk (F : HomogeneousLift K d) : toEndFun (mk F) = pointMap F :=
  lift_mk _ _ F

private theorem toEndFun_one : toEndFun (1 : RationalMap K) = id := by
  funext P
  induction P using Projectivization.ind with | h x hx =>
  rw [← mk_id, toEndFun_mk, pointMap_mk, id_eq]
  congr 1
  exact HomogeneousLift.eval_id x

private theorem toEndFun_mul (f g : RationalMap K) :
    toEndFun (f * g) = toEndFun f ∘ toEndFun g := by
  induction f with | mk d F => induction g with | mk e G =>
  funext P
  induction P using Projectivization.ind with | h x hx =>
  rw [← mk_comp, toEndFun_mk, toEndFun_mk, toEndFun_mk, Function.comp_apply, pointMap_mk,
    pointMap_mk, pointMap_mk]
  congr 1
  exact HomogeneousLift.eval_comp F G x

/-- The **action of rational maps on `ℙ¹(K)`**: the rational map with lift `F` sends the point
`[x]` to `[F(x)] = [F₀(x) : F₁(x)]`. It is a monoid homomorphism to `Function.End (ℙ¹(K))`, whose
multiplication is composition, so the `n`-th power of a map acts by the `n`-th iterate of its
action (`TauCeti.RationalMap.toEnd_pow`). -/
noncomputable def toEnd : RationalMap K →* Function.End (ℙ K (Fin 2 → K)) where
  toFun := toEndFun
  map_one' := toEndFun_one
  map_mul' := toEndFun_mul

/-- The rational map with lift `F` sends `[x]` to `[F(x)] = [F₀(x) : F₁(x)]`. -/
@[simp]
theorem toEnd_mk (F : HomogeneousLift K d) {x : Fin 2 → K} (hx : x ≠ 0) :
    toEnd (mk F) (Projectivization.mk K x hx) =
      Projectivization.mk K (F.eval x) (F.eval_ne_zero hx) :=
  congrFun (toEndFun_mk F) _

/-- The action of a composite `f * g` is the composite of the actions: first `g`, then `f`. -/
theorem toEnd_mul_apply (f g : RationalMap K) (P : ℙ K (Fin 2 → K)) :
    toEnd (f * g) P = toEnd f (toEnd g P) :=
  congrFun (toEndFun_mul f g) P

/-- The identity map acts as the identity of `ℙ¹(K)`. -/
theorem toEnd_one_apply (P : ℙ K (Fin 2 → K)) : toEnd (1 : RationalMap K) P = P :=
  congrFun toEndFun_one P

/-- **The `n`-th power of a rational map acts by the `n`-th iterate of its action.** -/
theorem toEnd_pow (f : RationalMap K) (n : ℕ) : toEnd (f ^ n) = (toEnd f)^[n] := by
  induction n with
  | zero =>
    -- The unit of `Function.End` is `id` (`Function.End.one_def`), the zeroth iterate.
    rw [pow_zero, map_one]
    exact Function.End.one_def
  | succ n ih =>
    -- Multiplication in `Function.End` is composition (`Function.End.mul_def`).
    rw [pow_succ', map_mul, ih]
    exact (Function.iterate_succ' (toEnd f) n).symm

/-- The constant map with value `[c]` sends every point of `ℙ¹(K)` to `[c]`. -/
@[simp]
theorem toEnd_mk_ofConst (c : Fin 2 → K) (hc : c ≠ 0) (P : ℙ K (Fin 2 → K)) :
    toEnd (mk (HomogeneousLift.ofConst c hc)) P = Projectivization.mk K c hc := by
  induction P using Projectivization.ind with | h x hx =>
  rw [toEnd_mk]
  congr 1
  exact HomogeneousLift.eval_ofConst c hc x

/-- The map of the linear lift of `γ ∈ GL₂(K)` acts on `ℙ¹(K)` by Mathlib's action of `γ`. -/
@[simp]
theorem toEnd_mk_ofGL (γ : GL (Fin 2) K) (P : ℙ K (Fin 2 → K)) :
    toEnd (mk (HomogeneousLift.ofGL γ)) P = γ • P := by
  induction P using Projectivization.ind with | h x hx =>
  rw [toEnd_mk, Projectivization.smul_mk]
  congr 1
  exact HomogeneousLift.eval_ofGL γ x

/-- The polynomial map `z ↦ p(z)` sends `[x : 1]` to `[p(x) : 1]`. -/
@[simp]
theorem toEnd_ofPolynomial_mk (p : K[X]) (x : K) :
    toEnd (ofPolynomial p) (Projectivization.mk K ![x, 1] (by simp)) =
      Projectivization.mk K ![p.eval x, 1] (by simp) := by
  rw [← mk_ofPolynomial, toEnd_mk]
  congr 1
  exact HomogeneousLift.eval_ofPolynomial p x

/-- A polynomial map `z ↦ p(z)` of positive degree fixes `∞ = [1 : 0]`. -/
theorem toEnd_ofPolynomial_mk_one_zero {p : K[X]} (hp : p.natDegree ≠ 0) :
    toEnd (ofPolynomial p) (Projectivization.mk K ![1, 0] (by simp)) =
      Projectivization.mk K ![1, 0] (by simp) := by
  rw [← mk_ofPolynomial, toEnd_mk, Projectivization.mk_eq_mk_iff']
  refine ⟨p.leadingCoeff, ?_⟩
  rw [HomogeneousLift.eval_ofPolynomial_one_zero, zero_pow hp]
  simp

/-! ### Faithfulness over infinite fields -/

/-- **Over an infinite field, a rational map is determined by its action on `ℙ¹(K)`.** -/
theorem toEnd_injective [Infinite K] : Function.Injective (toEnd (K := K)) := by
  intro f g h
  induction f with | mk d F => induction g with | mk e G =>
  -- At every point the values `F(x)` and `G(x)` are proportional.
  have hdet (x : Fin 2 → K) (hx : x ≠ 0) :
      F.eval x 0 * G.eval x 1 = G.eval x 0 * F.eval x 1 := by
    have hP := congrFun h (Projectivization.mk K x hx)
    rw [toEnd_mk, toEnd_mk, Projectivization.mk_eq_mk_iff_det_eq_zero, Matrix.det_fin_two] at hP
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hP
    linear_combination hP
  rcases eq_or_ne d 0 with rfl | hd
  · rcases eq_or_ne e 0 with rfl | he
    · -- Two constant maps with the same value at a point are equal.
      have hP := congrFun h (Projectivization.mk K ![1, 0] (by simp))
      rw [F.eq_ofConst, G.eq_ofConst, toEnd_mk_ofConst, toEnd_mk_ofConst,
        Projectivization.mk_eq_mk_iff] at hP
      obtain ⟨c, hc⟩ := hP
      refine (mk_eq_mk_iff.mpr ⟨c, ?_⟩).symm
      rw [G.eq_ofConst, F.eq_ofConst]
      ext i : 2
      simp [← hc, MvPolynomial.smul_eq_C_mul, Units.smul_def]
    · -- Otherwise the dehomogenizations satisfy `F₀ G₁ = G₀ F₁`, which determines the map.
      refine (mk_eq_mk_of_aeval_X_one_mul_eq he (Polynomial.funext fun t ↦ ?_)).symm
      simpa using (hdet ![t, 1] (by simp)).symm
  · refine mk_eq_mk_of_aeval_X_one_mul_eq hd (Polynomial.funext fun t ↦ ?_)
    simpa using hdet ![t, 1] (by simp)

/-! ### Finite fields -/

/-- **Over a finite field with `q` elements, `z ↦ z ^ q` fixes every point of `ℙ¹(K)`**, by
Fermat's little theorem `x ^ q = x`. -/
theorem toEnd_ofPolynomial_X_pow_card [Fintype K] :
    toEnd (ofPolynomial (Polynomial.X ^ Fintype.card K : K[X])) = 1 := by
  classical
  funext P
  rw [Function.End.one_def, id_eq]
  obtain ⟨z, rfl⟩ := (OnePoint.equivProjectivization K).surjective P
  induction z using OnePoint.rec with
  | infty =>
    rw [OnePoint.equivProjectivization_apply_infinity]
    exact toEnd_ofPolynomial_mk_one_zero (by simp [Fintype.card_ne_zero])
  | coe t =>
    rw [OnePoint.equivProjectivization_apply_coe, toEnd_ofPolynomial_mk]
    simp [FiniteField.pow_card]

/-- Over a finite field the action on `ℙ¹(K)` is not injective: `z ↦ z ^ q` and the identity
act identically, but have the different degrees `q` and `1`. -/
theorem not_injective_toEnd [Finite K] : ¬ Function.Injective (toEnd (K := K)) := by
  intro h
  have := Fintype.ofFinite K
  have hq := congrArg degree (h ((toEnd_ofPolynomial_X_pow_card (K := K)).trans (map_one _).symm))
  rw [degree_ofPolynomial, Polynomial.natDegree_X_pow, degree_one] at hq
  exact (Fintype.one_lt_card (α := K)).ne' hq

/-- **A rational map is determined by its action on `ℙ¹(K)` exactly when `K` is infinite.** -/
theorem toEnd_injective_iff : Function.Injective (toEnd (K := K)) ↔ Infinite K := by
  refine ⟨fun h ↦ ?_, fun _ ↦ toEnd_injective⟩
  by_contra hK
  have : Finite K := not_infinite_iff_finite.mp hK
  exact not_injective_toEnd h

end RationalMap

end TauCeti
