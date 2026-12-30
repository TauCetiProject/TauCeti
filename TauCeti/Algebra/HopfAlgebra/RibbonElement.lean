/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.BalancingElement
public import TauCeti.Algebra.HopfAlgebra.DrinfeldElement

import Mathlib.RingTheory.HopfAlgebra.GroupLike
import TauCeti.Algebra.HopfAlgebra.Basic

/-!
# Ribbon elements of quasitriangular Hopf algebras

Let `H` be a Hopf algebra with antipode `S` and an R-matrix `R`, and let `u` be the Drinfeld
element of `R`. Conjugation by `u` is `S²`, but `u` is in general not group-like:
`Δ(u) = (u ⊗ u) (R₂₁ R)⁻¹`. A balancing element `v` of `R` is a central unit with the same
comultiplication, `Δ(v) = (v ⊗ v) (R₂₁ R)⁻¹`. So the quotient `g = u v⁻¹`, the pivot of `v`, is
group-like, and conjugation by it is still `S²`. Conversely, if `g` is a group-like unit and
conjugation by `g` is `S²`, then `g⁻¹ u` is a balancing element with pivot `g`. The balancing
elements of `R` therefore correspond to the group-like units which implement `S²`, and these do
not depend on `R`.

A ribbon element of `R` is a balancing element `v` with `S(v) = v`. Every balancing element
satisfies `S(v) v = S(u) u`, so a balancing element is a ribbon element if and only if
`v² = u S(u)`. This identity is often part of the definition of a ribbon element, as is
`ε(v) = 1`, which holds for every balancing element.

## Main definitions

* `TauCeti.RMatrix.BalancingElement.pivot`: the unit `g = u v⁻¹` of a balancing element `v`.
* `TauCeti.RMatrix.BalancingElement.ofPivot`: the balancing element `g⁻¹ u` of a group-like unit
  `g` which implements `S²`.
* `TauCeti.RMatrix.RibbonElement`: the ribbon elements of an R-matrix.
* `TauCeti.RMatrix.RibbonElement.ofIsGroupLikeElem`: a central group-like unit of square `1`, as a
  ribbon element of an R-matrix with monodromy `1`.
* `TauCeti.RMatrix.RibbonElement.map`: the image of a ribbon element under a surjective bialgebra
  morphism.

## Main statements

* `TauCeti.RMatrix.BalancingElement.isGroupLikeElem_pivot`: the pivot is group-like.
* `TauCeti.RMatrix.BalancingElement.antipode_antipode_eq`: `S²(h) = g h g⁻¹` for the pivot `g`.
* `TauCeti.RMatrix.BalancingElement.pivot_ofPivot` and
  `TauCeti.RMatrix.BalancingElement.ofPivot_pivot`: `pivot` and `ofPivot` are inverse to each
  other.
* `TauCeti.RMatrix.BalancingElement.antipode_v_mul_v`: `S(v) v = S(u) u`.
* `TauCeti.RMatrix.BalancingElement.antipode_v_eq_iff`: `S(v) = v` if and only if `v² = u S(u)`.
* `TauCeti.RMatrix.RibbonElement.v_sq`: `v² = u S(u)` for a ribbon element `v`.

## References

* N. Yu. Reshetikhin, V. G. Turaev, *Ribbon graphs and their invariants derived from quantum
  groups*, Comm. Math. Phys. 127 (1990), 1-26.
* C. Kassel, *Quantum Groups*, Graduate Texts in Mathematics 155, Springer, 1995,
  Section XIV.6.
* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Mathematical Surveys and
  Monographs 205, AMS, 2015, Sections 8.10 and 8.11.
-/

public noncomputable section

namespace TauCeti.RMatrix

open _root_.HopfAlgebra

variable {k H H' : Type*} [CommSemiring k] [Semiring H] [HopfAlgebra k H] [Semiring H']
  [HopfAlgebra k H'] {r : RMatrix k H}

namespace BalancingElement

variable (b : r.BalancingElement)

/-! ### The pivot of a balancing element -/

/-- The pivot `g = u v⁻¹` of a balancing element `v`, where `u` is the Drinfeld element. It is a
group-like unit, and conjugation by it is the square of the antipode. -/
def pivot : Hˣ :=
  r.drinfeldElement * b.v⁻¹

/-- The pivot of a balancing element `v` is `u v⁻¹`, where `u` is the Drinfeld element. -/
theorem pivot_def : b.pivot = r.drinfeldElement * b.v⁻¹ :=
  (rfl)

/-- The pivot of a balancing element `v` is the product `u v⁻¹` in `H`. -/
theorem coe_pivot : (b.pivot : H) = r.drinfeldElement * ↑b.v⁻¹ := by
  rw [pivot_def, Units.val_mul]

/-- The inverse of the pivot of a balancing element `v` is `v u⁻¹`. -/
theorem coe_pivot_inv : (↑b.pivot⁻¹ : H) = b.v * ↑r.drinfeldElement⁻¹ := by
  rw [pivot_def, mul_inv_rev, inv_inv, Units.val_mul]

/-- The Drinfeld element is the product `g v` of the pivot and the balancing element. -/
@[simp]
theorem pivot_mul_v : b.pivot * b.v = r.drinfeldElement := by
  rw [pivot_def, inv_mul_cancel_right]

/-- The pivot `u v⁻¹` of a balancing element is group-like. -/
@[simp]
theorem isGroupLikeElem_pivot : IsGroupLikeElem k (b.pivot : H) where
  counit_eq_one := by
    rw [coe_pivot, Bialgebra.counit_mul, counit_drinfeldElement, counit_v_inv, mul_one]
  comul_eq_tmul_self := by
    rw [coe_pivot, Bialgebra.comul_mul, r.comul_drinfeldElement, b.comul_v_inv, mul_assoc,
      Units.inv_mul_cancel_left, Algebra.TensorProduct.tmul_mul_tmul]

/-- The square of the antipode is conjugation by the pivot of a balancing element. -/
theorem antipode_antipode_eq (h : H) :
    antipode k (antipode k h) = b.pivot * h * ↑b.pivot⁻¹ := by
  rw [r.antipode_antipode_eq, coe_pivot, coe_pivot_inv]
  simp only [mul_assoc]
  rw [← mul_assoc (↑b.v⁻¹ : H),
    ((Set.mem_center_iff.1 (Set.units_inv_mem_center b.v_mem_center)).comm h).eq, mul_assoc,
    Units.inv_mul_cancel_left]

/-- `S(v) v = S(u) u` for a balancing element `v`, where `u` is the Drinfeld element. -/
theorem antipode_v_mul_v :
    antipode k (b.v : H) * b.v = antipode k (r.drinfeldElement : H) * r.drinfeldElement := by
  -- Write `u = g v` for the pivot `g`, which is group-like, so that `S(g) g = 1`.
  rw [← b.pivot_mul_v, Units.val_mul, antipode_mul_antidistrib, mul_assoc,
    ← mul_assoc (antipode k (b.pivot : H)), b.isGroupLikeElem_pivot.antipode_mul_cancel, one_mul]

/-- The antipode fixes a balancing element `v` if and only if `v² = u S(u)`, where `u` is the
Drinfeld element. -/
theorem antipode_v_eq_iff :
    antipode k (b.v : H) = b.v ↔
      (b.v : H) ^ 2 = r.drinfeldElement * antipode k (r.drinfeldElement : H) := by
  rw [← r.commute_antipode_drinfeldElement.eq, ← b.antipode_v_mul_v, sq, b.v.mul_left_inj,
    eq_comm]

/-- The pivot of the image of a balancing element under a surjective bialgebra morphism `f` is
the image of its pivot. -/
@[simp]
theorem pivot_map (f : H →ₐc[k] H') (hf : Function.Surjective f) :
    (b.map f hf).pivot = Units.map (f : H →* H') b.pivot := by
  ext
  simp [coe_pivot]

/-! ### Balancing elements from group-like units -/

section OfPivot

variable (r) (g : Hˣ) (hg : IsGroupLikeElem k (g : H))
  (hS : ∀ h : H, antipode k (antipode k h) = g * h * ↑g⁻¹)

/-- The balancing element `g⁻¹ u` defined by a group-like unit `g` such that conjugation by `g` is
the square of the antipode, where `u` is the Drinfeld element. Its pivot is `g`. If the square of
the antipode is the identity, then `g = 1` gives the Drinfeld element itself. -/
def ofPivot : r.BalancingElement where
  v := g⁻¹ * r.drinfeldElement
  v_mem_center := Semigroup.mem_center_iff.2 fun h => by
    rw [Units.val_mul, mul_assoc, ← r.antipode_antipode_mul_drinfeldElement, hS]
    simp only [mul_assoc]
    rw [Units.inv_mul_cancel_left]
  comul_v := by
    rw [Units.val_mul, Bialgebra.comul_mul, r.comul_drinfeldElement,
      hg.unitsInv.comul_eq_tmul_self, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul]

/-- The balancing element defined by a group-like unit `g` which implements `S²` is `g⁻¹ u`. -/
@[simp]
theorem ofPivot_v : (ofPivot r g hg hS).v = g⁻¹ * r.drinfeldElement :=
  (rfl)

/-- The pivot of the balancing element `g⁻¹ u` is `g`. -/
@[simp]
theorem pivot_ofPivot : (ofPivot r g hg hS).pivot = g := by
  rw [pivot_def, ofPivot_v, mul_inv_rev, inv_inv, mul_inv_cancel_left]

end OfPivot

/-- A balancing element is the balancing element defined by its pivot. -/
@[simp]
theorem ofPivot_pivot :
    ofPivot r b.pivot b.isGroupLikeElem_pivot b.antipode_antipode_eq = b := by
  refine BalancingElement.ext ?_
  rw [ofPivot_v, ← b.pivot_mul_v, inv_mul_cancel_left]

end BalancingElement

/-! ### Ribbon elements -/

/-- A ribbon element of an R-matrix `R` of a Hopf algebra `H`: a central unit `v` of `H` with
`Δ(v) = (v ⊗ v) (R₂₁ R)⁻¹` and `S(v) = v`. That is, a balancing element fixed by the antipode. -/
@[ext]
structure RibbonElement (r : RMatrix k H) extends r.BalancingElement where
  /-- The antipode fixes a ribbon element. -/
  antipode_v : antipode k (v : H) = v

namespace RibbonElement

attribute [simp] antipode_v

variable (t : r.RibbonElement)

/-- The square of a ribbon element is `u S(u)`, where `u` is the Drinfeld element. -/
theorem v_sq : (t.v : H) ^ 2 = r.drinfeldElement * antipode k (r.drinfeldElement : H) :=
  t.toBalancingElement.antipode_v_eq_iff.1 t.antipode_v

/-- The antipode fixes the inverse of a ribbon element. -/
@[simp]
theorem antipode_v_inv : antipode k (↑t.v⁻¹ : H) = ↑t.v⁻¹ := by
  refine Units.eq_inv_of_mul_eq_one_left ?_
  rw [← t.antipode_v, ← antipode_mul_antidistrib, Units.inv_mul, antipode_one]

/-- A central group-like unit of square `1` is a ribbon element of an R-matrix whose monodromy
`R₂₁ R` is `1`. In particular `1` is a ribbon element of such an R-matrix. -/
def ofIsGroupLikeElem (hr : r.monodromy = 1) (v : Hˣ) (hc : (v : H) ∈ Set.center H)
    (hv : IsGroupLikeElem k (v : H)) (hsq : (v : H) ^ 2 = 1) : r.RibbonElement where
  toBalancingElement := .ofIsGroupLikeElem hr v hc hv
  antipode_v := by
    rw [BalancingElement.ofIsGroupLikeElem_v, ← v.mul_left_inj, hv.antipode_mul_cancel, ← sq, hsq]

/-- The balancing element underlying the ribbon element defined by a central group-like unit. -/
@[simp]
theorem toBalancingElement_ofIsGroupLikeElem (hr : r.monodromy = 1) (v : Hˣ)
    (hc : (v : H) ∈ Set.center H) (hv : IsGroupLikeElem k (v : H)) (hsq : (v : H) ^ 2 = 1) :
    (ofIsGroupLikeElem hr v hc hv hsq).toBalancingElement = .ofIsGroupLikeElem hr v hc hv :=
  (rfl)

/-- The image of a ribbon element under a surjective bialgebra morphism `f`, as a ribbon element
of the R-matrix `(f ⊗ f) R`. -/
def map (f : H →ₐc[k] H') (hf : Function.Surjective f) : (r.map f hf).RibbonElement where
  toBalancingElement := t.toBalancingElement.map f hf
  antipode_v := by
    rw [BalancingElement.map_v, Units.coe_map, MonoidHom.coe_ofClass,
      ← BialgHomClass.map_antipode, t.antipode_v]

/-- The balancing element underlying the image of a ribbon element is the image of its balancing
element. -/
@[simp]
theorem toBalancingElement_map (f : H →ₐc[k] H') (hf : Function.Surjective f) :
    (t.map f hf).toBalancingElement = t.toBalancingElement.map f hf :=
  (rfl)

end RibbonElement

end TauCeti.RMatrix
