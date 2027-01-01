/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.RootDatum
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Over
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Reflection
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Basic
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.ConjugatesBy.Cocharacter
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.BaseChange
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.BaseChange
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.WeightSpace
import TauCeti.Algebra.AlgebraicGroup.Tangent.Smooth
import TauCeti.LinearAlgebra.RootSystem.Base.Integral
import TauCeti.LinearAlgebra.RootSystem.Indivisible
import TauCeti.RingTheory.Localization.Away.Polynomial

/-!
# Weyl elements of a system of root groups

Let `T` be a split maximal torus of an affine group `G` of finite type over a commutative ring `R`,
let `P` be a root datum on the character lattice of `T`, and let `x_i : 𝔾ₐ → G` be a system of root
groups (`TauCeti.SplitMaximalTorus.RootGroups`). For a root `α_i` and a unit `u`, the
*Weyl element*

`n_i(u) = x_i(u) x_{-i}(-u⁻¹) x_i(u)`

is the analogue of the matrix `[[0, u], [-u⁻¹, 0]]` of `SL₂`, and of Steinberg's element
`TauCeti.DynkinType.ChevalleyDatum.weylElement` of a Chevalley datum. This file proves that `n_i(u)`
normalizes `T` and acts on it through the reflection `s_i` of `P`:

`n_i(u) t n_i(u)⁻¹ = s_i(t) = α_i^∨(α_i(t))⁻¹ t`.

Only the defining relations of a system of root groups are used: the action of `T` on each root
group and the relation between opposite root groups. From the latter one obtains the identities
`n_i(u) = α_i^∨(u) n_i(1)`, `n_i(u)⁻¹ = n_i(-u)` and `n_i(u)² = α_i^∨(-1)` of `SL₂`, and that
`n_i(u)` conjugates `x_i(a)` to `x_{-i}(-u⁻² a)` and `x_{-i}(b)` to `x_i(-u² b)`. The latter holds
for every `a`, not only when `1 - a u⁻¹` is a unit: it is checked after the injective base change
`A → A[t][((t + a - u)(t + u))⁻¹]`, where `a = (a + t) + (-t)` splits it into two such cases.

Consequently, over a base with connected spectrum, every reflection of `P` is induced by a rational
point of the normalizer of `T`, that is, it belongs to the Weyl group `BialgHom.weylGroup` of `T`.
If moreover `P` is reduced and `G` is smooth with a connected fiber over some field, then the Weyl
group of `T` is the Weyl group of `P`: this holds in the fiber, and the Weyl group of `T` can only
grow in passing to a fiber. This covers smooth connected groups over a field and reductive groups
over a base with connected spectrum. It is not proved here that `P` is reduced.

## Main definitions

* `TauCeti.SplitMaximalTorus.RootGroups.weylElement`: the Weyl element `n_i(u)`.

## Main results

* `TauCeti.SplitMaximalTorus.RootGroups.weylElement_eq_corootPoints_mul`:
  `n_i(u) = α_i^∨(u) n_i(1)`.
* `TauCeti.SplitMaximalTorus.RootGroups.weylElement_mul_self`: `n_i(u)² = α_i^∨(-1)`.
* `TauCeti.SplitMaximalTorus.RootGroups.weylElement_mul_rootPoints_self` and
  `TauCeti.SplitMaximalTorus.RootGroups.weylElement_mul_rootPoints_reflectionPerm_self`: `n_i(u)`
  exchanges the root groups of `α_i` and `-α_i`.
* `TauCeti.SplitMaximalTorus.RootGroups.weylElement_reflectionPerm_self`: `n_{-i}(u) = n_i(-u⁻¹)`.
* `TauCeti.SplitMaximalTorus.RootGroups.conjugatesBy_weylElement`: `n_i(u)` acts on `T` through the
  reflection `s_i`.
* `TauCeti.SplitMaximalTorus.RootGroups.exists_mem_closure_conjugatesBy_inv`: every element of the
  Weyl group of `P` lifts to a product of the `n_i(1)` for simple roots `α_i`.
* `TauCeti.SplitMaximalTorus.RootGroups.weylElement_mul_pointsHom_cocharacter`: `n_i(u)` acts on the
  cocharacters of `T` through the coreflection of `α_i`.
* `TauCeti.SplitMaximalTorus.RootGroups.normalizerCharacterHom_weylElement`: a rational Weyl element
  normalizes `T` and induces `s_i` on its characters.
* `TauCeti.SplitMaximalTorus.RootGroups.reflection_mem_weylGroup`: the reflections of `P` lie in
  the Weyl group of `T`. `TauCeti.SplitMaximalTorus.RootGroups.exists_mem_weylGroup_reflection` is
  the same in terms of the action on the characters.
* `TauCeti.SplitMaximalTorus.RootGroups.weylGroup_eq_map_weylGroup_of_connectedSpace_fiber`: the
  Weyl group of `T` is the Weyl group of `P`, over a base ring with connected spectrum, for `G`
  smooth with a connected fiber and `P` reduced.
* `TauCeti.SplitMaximalTorus.RootGroups.weylGroup_eq_map_weylGroup` and
  `TauCeti.SplitMaximalTorus.RootGroups.weylGroup_eq_map_weylGroup_of_reductive`: the special cases
  of a smooth connected group over a field and of a reductive group.

## References

* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XX, Théorème 3.1 (the Weyl
  elements of a root and their action on the torus).
* T. A. Springer, *Linear Algebraic Groups*, 2nd ed. (1998), §8.1.
-/

public section

open CategoryTheory RootPairing TauCeti TauCeti.DiagonalizableGroup WithConv
open scoped TensorProduct

universe u v w

namespace TauCeti.SplitMaximalTorus

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R} [Algebra.FiniteType R H] {r : ℕ}
variable {ι : Type v} {Y : Type w} [AddCommGroup Y]

namespace RootGroups

variable {T : SplitMaximalTorus R H r} {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y}
  (D : T.RootGroups P)
variable {A : Type*} [CommRing A] [Algebra R A]

/-- The Weyl element `n_i(u) = x_i(u) x_{-i}(-u⁻¹) x_i(u)` of the root `α_i` at a unit `u`. -/
noncomputable def weylElement (i : ι) (u : Aˣ) : WithConv (H →ₐ[R] A) :=
  D.rootPoints i (.ofAdd (u : A)) * D.rootPoints (P.reflectionPerm i i) (.ofAdd (-(↑u⁻¹ : A))) *
    D.rootPoints i (.ofAdd (u : A))

/-- The Weyl element is `x_i(u) x_{-i}(-u⁻¹) x_i(u)`. -/
theorem weylElement_def (i : ι) (u : Aˣ) :
    D.weylElement i u = D.rootPoints i (.ofAdd (u : A)) *
      D.rootPoints (P.reflectionPerm i i) (.ofAdd (-(↑u⁻¹ : A))) *
        D.rootPoints i (.ofAdd (u : A)) :=
  (rfl)

/-- The Weyl elements are natural in the ring of values. -/
-- Not `@[simp]`: `AlgHom.mapValue_apply` already simplifies the left-hand side.
theorem mapValue_weylElement {B : Type*} [CommRing B] [Algebra R B] (φ : A →ₐ[R] B) (i : ι)
    (u : Aˣ) :
    AlgHom.mapValue φ (D.weylElement i u) = D.weylElement i (Units.map φ.toMonoidHom u) := by
  simp only [weylElement_def, map_mul, mapValue_rootPoints, map_neg, Units.coe_map,
    Units.coe_map_inv, RingHom.coe_toMonoidHom, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]

/-- The inverse of the Weyl element at `u` is the Weyl element at `-u`. -/
@[simp]
theorem weylElement_inv (i : ι) (u : Aˣ) : (D.weylElement i u)⁻¹ = D.weylElement i (-u) := by
  simp only [weylElement_def, mul_inv_rev, ← map_inv, ← ofAdd_neg, Units.val_neg, inv_neg,
    neg_neg, mul_assoc]

/-- The Weyl elements at `u` and `-u` are inverse to each other. -/
@[simp]
theorem weylElement_mul_weylElement_neg (i : ι) (u : Aˣ) :
    D.weylElement i u * D.weylElement i (-u) = 1 := by
  rw [← weylElement_inv, mul_inv_cancel]

/-- The Weyl elements at `-u` and `u` are inverse to each other. -/
@[simp]
theorem weylElement_neg_mul_weylElement (i : ι) (u : Aˣ) :
    D.weylElement i (-u) * D.weylElement i u = 1 := by
  rw [← weylElement_inv, inv_mul_cancel]

/-- **The Weyl elements of a root differ by its coroot:** `n_i(u) = α_i^∨(u) n_i(1)`. -/
theorem weylElement_eq_corootPoints_mul (i : ι) (u : Aˣ) :
    D.weylElement i u = T.corootPoints P i u * D.weylElement i 1 := by
  rw [← mul_inv_eq_iff_eq_mul, weylElement_inv]
  -- `x_{-i}(-u⁻¹) x_i(u - 1) = x_i(u² - u) α_i^∨(u) x_{-i}(-1)`, since `1 - (u - 1) u⁻¹ = u⁻¹`.
  have h₁ := D.opposite_mul_rootPoints i ((u : A) - 1) (-(↑u⁻¹ : A)) u⁻¹ (by
    rw [mul_neg, sub_mul, Units.mul_inv]; ring)
  rw [inv_inv, map_inv, inv_inv] at h₁
  -- `α_i^∨(u) x_i(-1) = x_i(-u²) α_i^∨(u)`.
  have h₂ := D.corootPoints_mul_rootPoints i i u (-1)
  rw [P.pairing_same] at h₂
  have hx : D.rootPoints i (.ofAdd (u : A)) * D.rootPoints i (.ofAdd ((u : A) * ((u : A) - 1))) =
      D.rootPoints i (.ofAdd ((u : A) * u)) := by
    rw [← map_mul, ← ofAdd_add]
    ring_nf
  have hy : D.rootPoints (P.reflectionPerm i i) (.ofAdd ((u : A) * -(↑u⁻¹ : A))) =
      (D.rootPoints (P.reflectionPerm i i) (.ofAdd 1))⁻¹ := by
    rw [mul_neg, Units.mul_inv, ofAdd_neg, map_inv]
  calc D.weylElement i u * D.weylElement i (-1)
      = D.rootPoints i (.ofAdd (u : A)) *
          (D.rootPoints (P.reflectionPerm i i) (.ofAdd (-(↑u⁻¹ : A))) *
            D.rootPoints i (.ofAdd ((u : A) - 1))) *
          D.rootPoints (P.reflectionPerm i i) (.ofAdd 1) * D.rootPoints i (.ofAdd (-1)) := by
        simp only [weylElement_def, Units.val_neg, Units.val_one, inv_neg, inv_one, neg_neg,
          sub_eq_add_neg, ofAdd_add, map_mul, mul_assoc]
    _ = D.rootPoints i (.ofAdd ((u : A) * u)) * (T.corootPoints P i u *
          D.rootPoints i (.ofAdd (-1))) := by
        rw [h₁, hy, ← hx]
        group
    _ = T.corootPoints P i u := by
        rw [h₂, ← mul_assoc, ← map_mul, ← ofAdd_add,
          show (u : A) * u + ↑(u ^ (2 : ℤ)) * -1 = 0 by simp; ring, ofAdd_zero, map_one,
          one_mul]

/-- **The torus acts on the Weyl elements through the root:** `t n_i(u) t⁻¹ = n_i(α_i(t) u)`. -/
theorem mapDomain_mul_weylElement (i : ι)
    (t : WithConv (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) →ₐ[R] A)) (u : Aˣ) :
    T.coordinateMap.hom.mapDomain t * D.weylElement i u =
      D.weylElement i (pointsMulEquiv t (.ofAdd (P.root i)) * u) *
        T.coordinateMap.hom.mapDomain t := by
  have hα : t.ofConv (MonoidAlgebra.single (.ofAdd (P.root i)) 1) =
      (pointsMulEquiv t (.ofAdd (P.root i)) : A) := by
    rw [pointsMulEquiv_apply, charOfPoint_apply_coe]
  have hα' : t.ofConv (MonoidAlgebra.single (.ofAdd (P.root (P.reflectionPerm i i))) 1) =
      (↑(pointsMulEquiv t (.ofAdd (P.root i)))⁻¹ : A) := by
    rw [root_reflectionPerm, reflection_apply_self, ofAdd_neg, pointsMulEquiv_apply,
      charOfPoint_apply_inv_coe]
  have key (j : ι) (a : A) (g : WithConv (H →ₐ[R] A)) :
      T.coordinateMap.hom.mapDomain t * (D.rootPoints j (.ofAdd a) * g) =
        D.rootPoints j (.ofAdd (t.ofConv (MonoidAlgebra.single (.ofAdd (P.root j)) 1) * a)) *
          (T.coordinateMap.hom.mapDomain t * g) := by
    rw [← mul_assoc, D.mapDomain_mul_rootPoints, mul_assoc]
  simp only [weylElement_def, mul_assoc, key, D.mapDomain_mul_rootPoints, hα, hα', Units.val_mul,
    mul_inv_rev, mul_neg, mul_comm (↑u⁻¹ : A)]

/-- The coroot acts on the Weyl elements of its root by
`α_i^∨(c) n_i(u) α_i^∨(c)⁻¹ = n_i(c² u)`. -/
theorem corootPoints_mul_weylElement (i : ι) (c u : Aˣ) :
    T.corootPoints P i c * D.weylElement i u =
      D.weylElement i (c ^ 2 * u) * T.corootPoints P i c := by
  rw [corootPoints_def, cocharacter_def, BialgHom.pointsHom_cocharacter, mapDomain_mul_weylElement,
    pointsMulEquiv_cocharPoints_symm_zpowersHom, LinearMap.pairing_coweightCocharacter, toAdd_ofAdd,
    P.root_coroot_eq_pairing, P.pairing_same, zpow_two, pow_two]

/-- **The square of a Weyl element is the coroot at `-1`:** `n_i(u)² = α_i^∨(-1)`. -/
@[simp]
theorem weylElement_mul_self (i : ι) (u : Aˣ) :
    D.weylElement i u * D.weylElement i u = T.corootPoints P i (-1) := by
  -- First `n_i(1)² = α_i^∨(-1)`: by `n_i(1)⁻¹ = n_i(-1) = α_i^∨(-1) n_i(1)`.
  have hone : D.weylElement i (1 : Aˣ) * D.weylElement i 1 = T.corootPoints P i (-1) := by
    have h := D.weylElement_eq_corootPoints_mul i (-1 : Aˣ)
    rw [← weylElement_inv] at h
    rw [← inv_inj, mul_inv_rev]
    nth_rw 1 [h]
    rw [mul_inv_cancel_right, ← map_inv, inv_neg_one]
  -- Then `n_i(1) = α_i^∨(u) n_i(1) α_i^∨(u)`, so `n_i(u)² = (α_i^∨(u) n_i(1))² = n_i(1)²`.
  have h₃ := D.corootPoints_mul_weylElement i u 1
  rw [mul_one, D.weylElement_eq_corootPoints_mul i (u ^ 2), map_pow, pow_two, mul_assoc,
    mul_assoc, mul_right_inj, ← mul_assoc] at h₃
  calc D.weylElement i u * D.weylElement i u
      = T.corootPoints P i u * D.weylElement i 1 * T.corootPoints P i u * D.weylElement i 1 := by
        rw [D.weylElement_eq_corootPoints_mul i u, ← mul_assoc]
    _ = T.corootPoints P i (-1) := by rw [← h₃, hone]

/-- The case of `weylElement_mul_rootPoints_self` in which `1 - a u⁻¹` is a unit `w`. -/
private theorem weylElement_mul_rootPoints_self_of_eq (i : ι) (u w : Aˣ) (a : A)
    (hw : (w : A) = 1 - a * ↑u⁻¹) :
    D.weylElement i u * D.rootPoints i (.ofAdd a) =
      D.rootPoints (P.reflectionPerm i i) (.ofAdd (-((↑u⁻¹ : A) ^ 2 * a))) * D.weylElement i u := by
  -- `x_{-i}(-u⁻¹) x_i(a) = x_i(a / w) α_i^∨(w)⁻¹ x_{-i}(-u⁻¹ / w)`.
  have h₁ := D.opposite_mul_rootPoints i a (-(↑u⁻¹ : A)) w (by rw [hw]; ring)
  -- `x_{-i}(-a u⁻² / w) x_i(-u) = x_i(-w u) α_i^∨(w) x_{-i}(-a u⁻²)`.
  have h₂ := D.opposite_mul_rootPoints i (-(u : A)) (-(↑w⁻¹ : A) * (↑u⁻¹ : A) ^ 2 * a) w⁻¹ (by
    linear_combination (-((↑w⁻¹ : A) * ↑u⁻¹ * a)) * Units.mul_inv u + Units.mul_inv w -
      (↑w⁻¹ : A) * hw)
  -- `α_i^∨(w)⁻¹ x_i(-w u) = x_i(-u / w) α_i^∨(w)⁻¹`.
  have h₃ := D.corootPoints_mul_rootPoints i i w⁻¹ ((w : A) * -↑u)
  rw [P.pairing_same, map_inv] at h₃
  rw [map_inv, inv_inv, inv_inv] at h₂
  rw [← mul_inv_eq_iff_eq_mul, weylElement_inv]
  have hy : D.rootPoints (P.reflectionPerm i i) (.ofAdd ((↑w⁻¹ : A) * -↑u⁻¹)) *
      D.rootPoints (P.reflectionPerm i i) (.ofAdd (↑u⁻¹ : A)) =
      D.rootPoints (P.reflectionPerm i i) (.ofAdd (-(↑w⁻¹ : A) * (↑u⁻¹ : A) ^ 2 * a)) := by
    rw [← map_mul, ← ofAdd_add]
    congr 2
    linear_combination (-(↑u⁻¹ : A)) * Units.mul_inv w + (↑u⁻¹ : A) * ↑w⁻¹ * hw
  calc D.weylElement i u * D.rootPoints i (.ofAdd a) * D.weylElement i (-u)
      = D.rootPoints i (.ofAdd (u : A)) *
          (D.rootPoints (P.reflectionPerm i i) (.ofAdd (-(↑u⁻¹ : A))) *
            D.rootPoints i (.ofAdd a)) *
          D.rootPoints (P.reflectionPerm i i) (.ofAdd (↑u⁻¹ : A)) *
          D.rootPoints i (.ofAdd (-(u : A))) := by
        have hx : D.rootPoints i (.ofAdd (u : A)) * D.rootPoints i (.ofAdd a) *
            D.rootPoints i (.ofAdd (-(u : A))) = D.rootPoints i (.ofAdd a) := by
          rw [← map_mul, ← map_mul, ← ofAdd_add, ← ofAdd_add, add_neg_cancel_comm]
        conv_rhs => rw [← hx]
        simp only [weylElement_def, Units.val_neg, inv_neg, neg_neg, mul_assoc]
    _ = D.rootPoints i (.ofAdd (u : A)) * D.rootPoints i (.ofAdd (↑w⁻¹ * a)) *
          (T.corootPoints P i w)⁻¹ * (D.rootPoints (P.reflectionPerm i i)
            (.ofAdd (-(↑w⁻¹ : A) * (↑u⁻¹ : A) ^ 2 * a)) * D.rootPoints i (.ofAdd (-(u : A)))) := by
        rw [h₁, ← hy]
        simp only [mul_assoc]
    _ = D.rootPoints i (.ofAdd (u : A)) * D.rootPoints i (.ofAdd (↑w⁻¹ * a)) *
          ((T.corootPoints P i w)⁻¹ * D.rootPoints i (.ofAdd ((w : A) * -↑u))) *
          T.corootPoints P i w * D.rootPoints (P.reflectionPerm i i)
            (.ofAdd ((w : A) * (-(↑w⁻¹ : A) * (↑u⁻¹ : A) ^ 2 * a))) := by
        rw [h₂]
        simp only [mul_assoc]
    _ = D.rootPoints (P.reflectionPerm i i) (.ofAdd (-((↑u⁻¹ : A) ^ 2 * a))) := by
        rw [h₃]
        simp only [mul_assoc, inv_mul_cancel_left]
        rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, ← ofAdd_add, ← ofAdd_add,
          zpow_two, Units.val_mul]
        rw [show (u : A) + ↑w⁻¹ * a + ↑w⁻¹ * ↑w⁻¹ * (↑w * -↑u) = 0 by
          linear_combination (↑w⁻¹ * ↑u : A) * hw - (↑w⁻¹ * a : A) * Units.mul_inv u -
            (↑u + ↑w⁻¹ * ↑u : A) * Units.mul_inv w, ofAdd_zero, map_one, one_mul]
        congr 2
        linear_combination (-((↑u⁻¹ : A) ^ 2 * a)) * Units.mul_inv w

open Polynomial in
/-- **A Weyl element maps its root group to the opposite one:**
`n_i(u) x_i(a) n_i(u)⁻¹ = x_{-i}(-u⁻² a)`. -/
theorem weylElement_mul_rootPoints_self (i : ι) (u : Aˣ) (a : A) :
    D.weylElement i u * D.rootPoints i (.ofAdd a) =
      D.rootPoints (P.reflectionPerm i i) (.ofAdd (-((↑u⁻¹ : A) ^ 2 * a))) * D.weylElement i u := by
  -- Over `A' = A[t][((t + a - u)(t + u))⁻¹]`, the decomposition `a = (a + t) + (-t)` reduces the
  -- claim to `weylElement_mul_rootPoints_self_of_eq`, and `A → A'` is injective.
  let f : A[X] := (X + C (a - u)) * (X + C (u : A))
  let φ : A →ₐ[R] Localization.Away f := IsScalarTower.toAlgHom R A (Localization.Away f)
  have hφ : Function.Injective φ := by
    simp only [φ, IsScalarTower.coe_toAlgHom']
    exact IsLocalization.Away.algebraMap_injective_of_monic (p := f) _
      ((monic_X_add_C _).mul (monic_X_add_C _))
  have hC (c : A) : algebraMap A[X] (Localization.Away f) (C c) = φ c := by
    rw [← algebraMap_eq (R := A)]
    exact (IsScalarTower.algebraMap_apply A A[X] _ c).symm
  have hunit := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away f) f
  rw [map_mul] at hunit
  set t := algebraMap A[X] (Localization.Away f) X
  set U := Units.map φ.toMonoidHom u
  have hUi : (↑U⁻¹ : Localization.Away f) = φ ↑u⁻¹ := Units.coe_map_inv _ u
  have hu : φ u * φ ↑u⁻¹ = 1 := by rw [← map_mul, Units.mul_inv, map_one]
  have h₁ : IsUnit (1 - (φ a + t) * ↑U⁻¹) := by
    have : 1 - (φ a + t) * ↑U⁻¹ =
        -algebraMap A[X] (Localization.Away f) (X + C (a - u)) * ↑U⁻¹ := by
      rw [map_add, hC, map_sub, hUi]
      linear_combination -hu
    rw [this]
    exact (isUnit_of_mul_isUnit_left hunit).neg.mul U⁻¹.isUnit
  have h₂ : IsUnit (1 - (-t) * ↑U⁻¹) := by
    have : 1 - (-t) * ↑U⁻¹ = algebraMap A[X] (Localization.Away f) (X + C (u : A)) * ↑U⁻¹ := by
      rw [map_add, hC, hUi]
      linear_combination -hu
    rw [this]
    exact (isUnit_of_mul_isUnit_right hunit).mul U⁻¹.isUnit
  refine AlgHom.mapValue_injective hφ ?_
  obtain ⟨w₁, hw₁⟩ := h₁
  obtain ⟨w₂, hw₂⟩ := h₂
  simp only [map_mul, mapValue_weylElement, mapValue_rootPoints]
  rw [show φ a = (φ a + t) + -t by ring, ofAdd_add, map_mul, ← mul_assoc,
    D.weylElement_mul_rootPoints_self_of_eq i U w₁ _ hw₁, mul_assoc,
    D.weylElement_mul_rootPoints_self_of_eq i U w₂ _ hw₂, ← mul_assoc, ← map_mul, ← ofAdd_add,
    map_neg, map_mul, map_pow, ← hUi]
  congr 3
  ring

/-- **A Weyl element maps the opposite root group to its root group:**
`n_i(u) x_{-i}(b) n_i(u)⁻¹ = x_i(-u² b)`. -/
theorem weylElement_mul_rootPoints_reflectionPerm_self (i : ι) (u : Aˣ) (b : A) :
    D.weylElement i u * D.rootPoints (P.reflectionPerm i i) (.ofAdd b) =
      D.rootPoints i (.ofAdd (-((u : A) ^ 2 * b))) * D.weylElement i u := by
  -- `n_i(u) x_i(-u² b) = x_{-i}(b) n_i(u)`, and `n_i(u)² = α_i^∨(-1)` commutes with `x_i`.
  have h := D.weylElement_mul_rootPoints_self i u (-((u : A) ^ 2 * b))
  rw [show -((↑u⁻¹ : A) ^ 2 * -((u : A) ^ 2 * b)) = b by
    linear_combination ((u : A) * ↑u⁻¹ + 1) * b * Units.mul_inv u] at h
  have hc := D.corootPoints_mul_rootPoints i i (-1) (-((u : A) ^ 2 * b))
  rw [P.pairing_same, even_two.neg_one_zpow, Units.val_one, one_mul,
    ← D.weylElement_mul_self i u] at hc
  rw [← mul_inv_eq_iff_eq_mul] at h
  rw [← h]
  simp only [← mul_assoc, hc, mul_inv_cancel_right]

/-- The Weyl elements of the opposite root: `n_{-i}(u) = n_i(-u⁻¹)`. -/
@[simp]
theorem weylElement_reflectionPerm_self (i : ι) (u : Aˣ) :
    D.weylElement (P.reflectionPerm i i) u = D.weylElement i (-u⁻¹) := by
  -- With `v = -u⁻¹`, `n_i(v)` swaps `x_i(v)` and `x_{-i}(u)` under conjugation.
  have h₁ := D.weylElement_mul_rootPoints_self i (-u⁻¹) (-(↑u⁻¹ : A))
  have h₂ := D.weylElement_mul_rootPoints_reflectionPerm_self i (-u⁻¹) (u : A)
  simp only [Units.val_neg, inv_neg, inv_inv] at h₁ h₂
  rw [show -((-(u : A)) ^ 2 * -↑u⁻¹) = u by linear_combination (u : A) * Units.mul_inv u] at h₁
  rw [show -((-(↑u⁻¹ : A)) ^ 2 * u) = -↑u⁻¹ by
    linear_combination (-(↑u⁻¹ : A)) * Units.mul_inv u] at h₂
  -- `n_i(v) (x_{-i}(u) x_i(v) x_{-i}(u)) = (x_i(v) x_{-i}(u) x_i(v)) n_i(v) = n_i(v) n_i(v)`.
  have hσ : P.reflectionPerm (P.reflectionPerm i i) (P.reflectionPerm i i) = i :=
    P.indexNeg.neg_neg i
  refine mul_left_cancel (a := D.weylElement i (-u⁻¹)) ?_
  rw [D.weylElement_def (P.reflectionPerm i i), hσ, ← mul_assoc, ← mul_assoc, h₂,
    mul_assoc _ _ (D.rootPoints i _), h₁, mul_assoc, mul_assoc, h₂]
  conv_rhs => arg 1; rw [weylElement_def]
  simp only [Units.val_neg, inv_neg, inv_inv, neg_neg, mul_assoc]

/-- The Weyl element at a unit `u` is also `x_{-i}(-u⁻¹) x_i(u) x_{-i}(-u⁻¹)`, and hence
`x_{-i}(-u⁻¹) x_i(u) n_i(1) = α_i^∨(-u) x_i(-u⁻¹)`. -/
theorem opposite_mul_rootPoints_mul_weylElement (i : ι) (u : Aˣ) :
    D.rootPoints (P.reflectionPerm i i) (.ofAdd (-(↑u⁻¹ : A))) * D.rootPoints i (.ofAdd (u : A)) *
      D.weylElement i 1 =
        T.corootPoints P i (-u) * D.rootPoints i (.ofAdd (-(↑u⁻¹ : A))) := by
  have hn := D.weylElement_reflectionPerm_self i (-u⁻¹)
  have hσ : P.reflectionPerm (P.reflectionPerm i i) (P.reflectionPerm i i) = i :=
    P.indexNeg.neg_neg i
  rw [weylElement_def, hσ] at hn
  simp only [Units.val_neg, inv_neg, inv_inv, neg_neg] at hn
  have h1 := D.weylElement_mul_rootPoints_self i (1 : Aˣ) (-(↑u⁻¹ : A))
  simp only [inv_one, Units.val_one, one_pow, one_mul, neg_neg] at h1
  have hc : T.corootPoints P i (-u) = D.weylElement i u * D.weylElement i 1 := by
    rw [D.weylElement_eq_corootPoints_mul i u, mul_assoc, D.weylElement_mul_self, ← map_mul,
      mul_neg_one]
  rw [hc, mul_assoc (D.weylElement i u), h1, ← hn]
  simp only [mul_assoc]
  rw [← mul_assoc (D.rootPoints (P.reflectionPerm i i) _) (D.rootPoints (P.reflectionPerm i i) _),
    ← map_mul, ← ofAdd_add, neg_add_cancel, ofAdd_zero, map_one, one_mul]

/-- **A Weyl element acts on the torus through the reflection of its root:**
`n_i(u) t n_i(u)⁻¹ = s_i(t)`. -/
theorem weylElement_mul_mapDomain (i : ι)
    (t : WithConv (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) →ₐ[R] A)) (u : Aˣ) :
    D.weylElement i u * T.coordinateMap.hom.mapDomain t =
      T.coordinateMap.hom.mapDomain (pointsMap (MulDistribMulAction.toMulAut P.Aut
        (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) (Equiv.reflection P i)).toMonoidHom t) *
        D.weylElement i u := by
  rw [mapDomain_pointsMap_reflection, mul_assoc, mapDomain_mul_weylElement,
    D.weylElement_eq_corootPoints_mul i (_ * u), D.weylElement_eq_corootPoints_mul i u, map_mul]
  simp only [mul_assoc, inv_mul_cancel_left]

/-- **A Weyl element acts on the torus through the reflection of its root**, in the sense of
`BialgHom.ConjugatesBy`: `n_i(u) t n_i(u)⁻¹ = s_i(t)` for all points `t` of `T` with values in
algebras over the ring of values of `n_i(u)`. -/
theorem conjugatesBy_weylElement (i : ι) (u : Aˣ) :
    T.coordinateMap.hom.ConjugatesBy (D.weylElement i u) (MulDistribMulAction.toMulAut P.Aut
      (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) (Equiv.reflection P i)).toMonoidHom :=
  (BialgHom.conjugatesBy_iff _).mpr fun t ↦ by
    rw [mapValue_weylElement]
    exact D.weylElement_mul_mapDomain i t _

/-- The inverse of a Weyl element also acts on the torus through the reflection of its root, here
written as an element of the Weyl group of `P`. -/
theorem conjugatesBy_weylElement_inv (i : ι) (u : Aˣ) :
    T.coordinateMap.hom.ConjugatesBy (D.weylElement i u)⁻¹
      (MulDistribMulAction.toMulAut P.Aut (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))
        (weylGroup.ofIdx P i : P.weylGroup)).toMonoidHom := by
  rw [weylElement_inv, weylGroup.coe_ofIdx]
  exact D.conjugatesBy_weylElement i (-u)

/-- **The elements of the Weyl group lift to rational points.** For every `w` in the Weyl group of
`P` and every base of `P`, some product `n` of the Weyl elements `n_i(1)` of the simple roots
satisfies `(w χ)(t) = χ(n⁻¹ t n)` for all characters `χ` and points `t` of `T`. -/
theorem exists_mem_closure_conjugatesBy_inv [Finite ι] (b : P.Base) (w : P.weylGroup) :
    ∃ n ∈ Subgroup.closure (Set.range fun i : b.support ↦ D.weylElement (i : ι) (1 : Rˣ)),
      T.coordinateMap.hom.ConjugatesBy n⁻¹ (MulDistribMulAction.toMulAut P.Aut
        (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) w).toMonoidHom := by
  have := b.isReduced
  obtain ⟨l, rfl⟩ := exists_wordProd_eq P b w
  induction l with
  | nil =>
    refine ⟨1, one_mem _, ?_⟩
    rw [inv_one, wordProd_nil, Subgroup.coe_one, map_one]
    exact BialgHom.conjugatesBy_one
  | cons i l ih =>
    obtain ⟨n, hn, hnw⟩ := ih
    refine ⟨D.weylElement i 1 * n, mul_mem (Subgroup.subset_closure ⟨i, rfl⟩) hn, ?_⟩
    rw [wordProd_cons, Subgroup.coe_mul, map_mul]
    exact (D.conjugatesBy_weylElement_inv i 1).mul_inv hnw

/-- **A Weyl element acts on cocharacters through the coreflection:**
`n_i(u) λ_y(c) = λ_{s_i y}(c) n_i(u)`. -/
theorem weylElement_mul_pointsHom_cocharacter (i : ι) (u c : Aˣ) (y : Y) :
    D.weylElement i u * Cocharacter.pointsHom A (T.cocharacter P y) c =
      Cocharacter.pointsHom A (T.cocharacter P (P.coreflection i y)) c * D.weylElement i u := by
  -- The pairing is invariant: `⟨s_i χ, y⟩ = ⟨χ, s_i y⟩`.
  have h : (P.toLinearMap.coweightCocharacter y).comp (MulDistribMulAction.toMulAut P.Aut
      (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) (Equiv.reflection P i)).toMonoidHom =
      P.toLinearMap.coweightCocharacter (P.coreflection i y) := by
    ext χ
    simp [RootPairing.reflection_apply, RootPairing.coreflection_apply, mul_comm]
  rw [cocharacter_def, cocharacter_def, ← h]
  exact (D.conjugatesBy_weylElement i u).mul_pointsHom_cocharacter _ c

/-- A rational Weyl element normalizes the torus. -/
theorem weylElement_mem_normalizerPoints (i : ι) (u : Rˣ) :
    D.weylElement i u ∈ BialgHom.normalizerPoints T.coordinateMap.hom T.surjective :=
  BialgHom.mem_normalizerPoints_of_comp_eq _ _ _ _
    (BialgHom.conjugatesBy_toMonoidHom_iff_comp_pointConjugationAlgHom.mp
      (D.conjugatesBy_weylElement i u).inv)

/-- **A rational Weyl element induces the reflection of its root on the characters of the
torus.** -/
@[simp]
theorem normalizerCharacterHom_weylElement [ConnectedSpace (PrimeSpectrum R)] (i : ι) (u : Rˣ) :
    BialgHom.normalizerCharacterHom T.coordinateMap.hom T.surjective
        ⟨D.weylElement i u, D.weylElement_mem_normalizerPoints i u⟩ =
      MulDistribMulAction.toMulAut P.Aut (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))
        (Equiv.reflection P i) := by
  rw [BialgHom.normalizerCharacterHom_of_comp_eq _ _ _ _
    (BialgHom.conjugatesBy_toMonoidHom_iff_comp_pointConjugationAlgHom.mp
      (D.conjugatesBy_weylElement i u).inv), ← MulAut.inv_def, ← map_inv, Equiv.reflection_inv]

include D in
/-- **The reflections of the root datum belong to the Weyl group of the torus.** -/
theorem reflection_mem_weylGroup [ConnectedSpace (PrimeSpectrum R)] (i : ι) :
    MulDistribMulAction.toMulAut P.Aut (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))
        (Equiv.reflection P i) ∈ BialgHom.weylGroup T.coordinateMap.hom T.surjective :=
  (BialgHom.mem_weylGroup_iff_exists_normalizerCharacterHom_eq _ _).mpr
    ⟨_, D.normalizerCharacterHom_weylElement i 1⟩

include D in
/-- The reflection in a root is the action on the characters of an element of the Weyl group of the
torus. This is the form in which `TauCeti.AbsoluteRootData.ofSplit` needs the reflections. -/
theorem exists_mem_weylGroup_reflection [ConnectedSpace (PrimeSpectrum R)] (i : ι) :
    ∃ w : MulAut (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)),
      w ∈ BialgHom.weylGroup T.coordinateMap.hom T.surjective ∧
      ∀ x, w (Multiplicative.ofAdd x) = Multiplicative.ofAdd (P.reflection i x) :=
  ⟨_, D.reflection_mem_weylGroup i, fun x ↦ by
    rw [MulDistribMulAction.toMulAut_apply, MulDistribMulAction.toMulEquiv_apply,
      ← Multiplicative.ofAdd_smul, RootPairing.Equiv.reflection_smul]⟩

/-- **The Weyl group of the torus is the Weyl group of the root datum.** Let `G` be a smooth
connected affine group over a field with a system of root groups for `T` and `P`. If `P` is
reduced, then the automorphisms of the characters of `T` induced by rational points normalizing `T`
are exactly the elements of the Weyl group of `P`. -/
theorem weylGroup_eq_map_weylGroup {k : Type u} [Field k] {G : CommHopfAlgCat.{u} k}
    [Algebra.FiniteType k G] [Algebra.Smooth k G] [ConnectedSpace (PrimeSpectrum G)]
    {T : SplitMaximalTorus k G r} {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y}
    [P.IsReduced] (D : T.RootGroups P) :
    BialgHom.weylGroup T.coordinateMap.hom T.surjective =
      P.weylGroup.map
        (MulDistribMulAction.toMulAut P.Aut (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))) := by
  have hroots := D.nontrivialAdjointWeights_eq_range_root
  have := BialgHom.finite_index_of_range_root_subset_nontrivialAdjointWeights hroots.ge
  have : Module.Finite ℤ Y := .equiv P.flip.toLinearMap.toPerfPair.symm
  obtain ⟨b⟩ := P.nonempty_base_int
  exact BialgHom.weylGroup_eq_map_weylGroup (M := ULift.{u} (Fin r) →₀ ℤ) b hroots
    D.reflection_mem_weylGroup

include D in
/-- **The Weyl group of the torus is the Weyl group of the root datum**, over a base ring `R` with
connected spectrum. Let `G` be a smooth affine group over `R` with a system of root groups for `T`
and `P`, and suppose that the fiber of `G` over some field `K` under `R` is connected. If `P` is
reduced, then the automorphisms of the characters of `T` induced by points of `G(R)` normalizing `T`
are exactly the elements of the Weyl group of `P`. -/
theorem weylGroup_eq_map_weylGroup_of_connectedSpace_fiber [ConnectedSpace (PrimeSpectrum R)]
    [Algebra.Smooth R H] [P.IsReduced] (K : Type u) [Field K] [Algebra R K]
    [ConnectedSpace (PrimeSpectrum (K ⊗[R] H))] :
    BialgHom.weylGroup T.coordinateMap.hom T.surjective =
      P.weylGroup.map
        (MulDistribMulAction.toMulAut P.Aut (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))) := by
  refine le_antisymm (fun w hw ↦ ?_)
    (BialgHom.map_weylGroup_le_weylGroup D.reflection_mem_weylGroup)
  rw [← (D.baseChange K).weylGroup_eq_map_weylGroup]
  exact BialgHom.mem_weylGroup_of_baseChange T.surjective (T.baseChange K).surjective
    (baseChange_coordinateMap_hom_one_tmul K T) hw

include D in
/-- **The Weyl group of the torus of a reductive group is the Weyl group of the root datum**, over a
base ring `R` with connected spectrum. Let `G` be a reductive group over `R` with a system of root
groups for `T` and `P`. If `P` is reduced, then the automorphisms of the characters of `T` induced
by points of `G(R)` normalizing `T` are exactly the elements of the Weyl group of `P`. -/
theorem weylGroup_eq_map_weylGroup_of_reductive [ConnectedSpace (PrimeSpectrum R)] [P.IsReduced]
    (hG : reductiveCommHopfAlgPropertyOver R (FiniteTypeCommHopfAlgCat.of R H)) :
    BialgHom.weylGroup T.coordinateMap.hom T.surjective =
      P.weylGroup.map
        (MulDistribMulAction.toMulAut P.Aut (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))) := by
  have : Algebra.Smooth R H := hG.smooth
  have : Nontrivial R := PrimeSpectrum.nonempty_iff_nontrivial.mp inferInstance
  -- The fiber over a residue field of `R` is connected.
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R
  let _ : Field (R ⧸ m) := Ideal.Quotient.field m
  have : ConnectedSpace (PrimeSpectrum ((R ⧸ m) ⊗[R] H)) :=
    (hG.fiber (R ⧸ m)).geometricallyConnected.connectedSpace
  exact D.weylGroup_eq_map_weylGroup_of_connectedSpace_fiber (R ⧸ m)

end RootGroups

end TauCeti.SplitMaximalTorus
