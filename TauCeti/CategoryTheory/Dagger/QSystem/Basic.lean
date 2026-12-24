/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import TauCeti.CategoryTheory.Dagger.Frobenius
import Mathlib.Tactic.CategoryTheory.Monoidal.PureCoherence

/-!
# Q-systems in dagger monoidal categories

A monoid object `Q` of a dagger monoidal category, with multiplication `m : Q ⊗ Q ⟶ Q` and unit
`i : 𝟙_ C ⟶ Q`, is a *Q-system* when it is a dagger Frobenius object,
`m†m = (m ⊗ 1)(1 ⊗ m†) = (1 ⊗ m)(m† ⊗ 1)`, and moreover `m m† = 1`. These are the separable
conventions: the unit is not required to be an isometry. Equivalently, `Q` is a special Frobenius
object for the comonoid structure given by the daggers of `m` and `i`.

If `f f† = 0` implies `f = 0` in the ambient category, then the Frobenius equations follow from the
monoid axioms and `m m† = 1`.

## Implementation notes

Mathematically, a Q-system on an object `b` of a C*-bicategory is a Q-system in the dagger monoidal
category of endomorphisms of `b`, and a Q-system in a C*-tensor category is the case of a bicategory
with one object. The axioms use nothing beyond the dagger monoidal structure, so the definition is
made for a monoid object of an arbitrary dagger monoidal category.

Composition in Mathlib is written in diagrammatic order, so `m m†` is `dagger μ ≫ μ`.

## Main declarations

* `TauCeti.IsQSystem`: the condition on a monoid object, compared with
  `TauCeti.SpecialFrobeniusObj` in `TauCeti.IsQSystem.iff_specialFrobeniusObj`.
* `TauCeti.IsQSystem.of_dagger_mul_comp_mul`: the Frobenius equations follow from the monoid axioms
  and `m m† = 1`, if `f f† = 0` implies `f = 0` in the ambient category.
* `TauCeti.IsQSystem.mul_dagger_comp_self`: the separability projection `m†m` is idempotent. It is
  self-adjoint, and a map of bimodules by `TauCeti.DaggerFrobeniusObj.whiskerLeft_mul_dagger_mul`
  and `TauCeti.DaggerFrobeniusObj.whiskerRight_mul_dagger_mul`.

## References

* Q. Chen, R. Hernández Palomares, C. Jones and D. Penneys, *Q-system completion for
  C*-2-categories*, arXiv:2105.12010, Definition 3.1 and Facts 3.4.
* M. Bischoff, Y. Kawahigashi, R. Longo and K.-H. Rehren, *Tensor categories and endomorphisms of
  von Neumann algebras*, arXiv:1407.4793, §3.1; the proof of
  `TauCeti.IsQSystem.of_dagger_mul_comp_mul` is that of Lemma 3.7.
-/

public section

universe v u

open CategoryTheory MonoidalCategory
open scoped MonObj

namespace TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [DaggerCategory C]

/-- A monoid object `Q` of a dagger monoidal category is a *Q-system* when its multiplication `m`
satisfies the Frobenius equations `m†m = (m ⊗ 1)(1 ⊗ m†) = (1 ⊗ m)(m† ⊗ 1)` and is separable,
`m m† = 1`. No condition is put on the norm of the unit. -/
class IsQSystem (Q : C) [MonObj Q] : Prop extends DaggerFrobeniusObj Q where
  /-- The multiplication of a Q-system is a coisometry, `m m† = 1`. -/
  dagger_mul_comp_mul (Q) : dagger μ[Q] ≫ μ[Q] = 𝟙 Q

attribute [reassoc (attr := simp)] IsQSystem.dagger_mul_comp_mul

/-! ### Q-systems -/

namespace IsQSystem

variable (Q : C) [MonObj Q]

/-- The tensor unit is a Q-system. -/
instance [DaggerMonoidalCategory C] : IsQSystem (𝟙_ C) where
  dagger_mul_comp_mul := by simp

/-- A monoid object is a Q-system exactly when it is a special Frobenius object for the comonoid
structure given by the daggers. -/
theorem iff_specialFrobeniusObj [DaggerMonoidalCategory C] :
    IsQSystem Q ↔ letI := MonObj.daggerComonObj Q; SpecialFrobeniusObj Q := by
  let := MonObj.daggerComonObj Q
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := DaggerFrobeniusObj.frobeniusObj Q
    exact { comul_mul := by
              simpa only [MonObj.daggerComonObj_comul] using dagger_mul_comp_mul Q }
  · have := (DaggerFrobeniusObj.iff_frobeniusObj Q).2 h.toFrobeniusObj
    exact { dagger_mul_comp_mul := by
              simpa only [MonObj.daggerComonObj_comul] using SpecialFrobeniusObj.comul_mul Q }

/-- The separability projection `m†m` of a Q-system is idempotent. It is self-adjoint for every
monoid object, by `simp`. -/
@[reassoc]
theorem mul_dagger_comp_self [IsQSystem Q] :
    (μ[Q] ≫ dagger μ[Q]) ≫ μ[Q] ≫ dagger μ[Q] = μ[Q] ≫ dagger μ[Q] := by
  simp

/-- The closed loop of the self-duality of a Q-system is `i†i`. -/
@[reassoc]
theorem copairing_comp_pairing [IsQSystem Q] :
    (η[Q] ≫ dagger μ[Q]) ≫ μ[Q] ≫ dagger η[Q] = η[Q] ≫ dagger η[Q] := by
  simp

/-! ### The Frobenius equations from separability -/

section OfSeparable

/-- Left multiplication on the first factor of `Q ⊗ Q`. -/
private def act : Q ⊗ (Q ⊗ Q) ⟶ Q ⊗ Q := (α_ Q Q Q).inv ≫ μ[Q] ▷ Q

omit [DaggerCategory C] in
private theorem act_assoc :
    Q ◁ act Q ≫ act Q = (α_ Q Q (Q ⊗ Q)).inv ≫ μ[Q] ▷ (Q ⊗ Q) ≫ act Q := by
  have h : Q ◁ act Q ≫ act Q = 𝟙 _ ⊗≫ (Q ◁ μ[Q] ≫ μ[Q]) ▷ Q := by
    simp only [act]; monoidal
  rw [h, MonObj.mul_assoc_flip]
  simp only [act]
  monoidal

variable [DaggerMonoidalCategory C]

private theorem dagger_act_assoc :
    dagger (act Q) ≫ Q ◁ dagger (act Q) =
      dagger (act Q) ≫ dagger μ[Q] ▷ (Q ⊗ Q) ≫ (α_ Q Q (Q ⊗ Q)).hom := by
  simpa using congrArg dagger (act_assoc Q)

/-- The compression `y ↦ (m ⊗ 1)(1 ⊗ y)(m† ⊗ 1)` of endomorphisms of `Q ⊗ Q` is idempotent when
`m m† = 1`. -/
private theorem compress_compress (h : dagger μ[Q] ≫ μ[Q] = 𝟙 Q) (y : Q ⊗ Q ⟶ Q ⊗ Q) :
    dagger (act Q) ≫ Q ◁ (dagger (act Q) ≫ Q ◁ y ≫ act Q) ≫ act Q =
      dagger (act Q) ≫ Q ◁ y ≫ act Q := by
  calc
    _ = (dagger (act Q) ≫ Q ◁ dagger (act Q)) ≫ Q ◁ Q ◁ y ≫ Q ◁ act Q ≫ act Q := by simp
    _ = dagger (act Q) ≫ dagger μ[Q] ▷ (Q ⊗ Q) ≫ (Q ⊗ Q) ◁ y ≫ μ[Q] ▷ (Q ⊗ Q) ≫ act Q := by
      rw [dagger_act_assoc, act_assoc]; simp
    _ = dagger (act Q) ≫ (dagger μ[Q] ≫ μ[Q]) ▷ (Q ⊗ Q) ≫ Q ◁ y ≫ act Q := by
      rw [whisker_exchange_assoc]; simp
    _ = _ := by rw [h]; simp

variable [Preadditive C] [MonoidalPreadditive C] [DaggerPreadditive C]

/-- **The Frobenius equations follow from separability.** If `f f† = 0` implies `f = 0` in the
ambient category, as in every C*-tensor category, then a monoid object with `m m† = 1` is a
Q-system. -/
theorem of_dagger_mul_comp_mul
    (hC : ∀ {X Y : C} (f : X ⟶ Y), dagger f ≫ f = 0 → f = 0)
    (h : dagger μ[Q] ≫ μ[Q] = 𝟙 Q) : IsQSystem Q := by
  -- `t = (m ⊗ 1)(1 ⊗ m†)` and `p = m†m`; we show that `x = t - p` vanishes.
  let t : Q ⊗ Q ⟶ Q ⊗ Q := Q ◁ dagger μ[Q] ≫ act Q
  let p : Q ⊗ Q ⟶ Q ⊗ Q := μ[Q] ≫ dagger μ[Q]
  let x : Q ⊗ Q ⟶ Q ⊗ Q := t - p
  have hmt : dagger μ[Q] ≫ t = dagger μ[Q] := by
    simp only [t, act]
    rw [MonObj.dagger_mul_comp_whiskerLeft_dagger_mul_assoc, Iso.hom_inv_id_assoc,
      ← comp_whiskerRight, h, id_whiskerRight, Category.comp_id]
  have hpt : p ≫ t = p := by simp only [p, Category.assoc, hmt]
  have hp : dagger p = p := by simp [p]
  have hpp : p ≫ p = p := by simp [p, reassoc_of% h]
  have htp : dagger t ≫ p = p := by simpa [hp] using congrArg dagger hpt
  have htt : dagger t ≫ t = dagger (act Q) ≫ Q ◁ p ≫ act Q := by simp [t, p]
  have hxx : dagger x ≫ x = dagger (act Q) ≫ Q ◁ p ≫ act Q - p := by
    simp only [x, dagger_sub, hp, Preadditive.sub_comp, Preadditive.comp_sub, htt, htp, hpt, hpp]
    abel
  have hv : Q ◁ x ≫ act Q = 0 := by
    refine hC _ ?_
    have hsub (a b : Q ⊗ Q ⟶ Q ⊗ Q) : Q ◁ (a - b) = Q ◁ a - Q ◁ b := by
      simpa using (tensorLeft Q).map_sub (f := a) (g := b)
    calc
      _ = dagger (act Q) ≫ Q ◁ (dagger x ≫ x) ≫ act Q := by simp
      _ = 0 := by
        rw [hxx, hsub, Preadditive.sub_comp, Preadditive.comp_sub, compress_compress Q h, sub_self]
  have hx : x = 0 := by
    calc
      x = (λ_ _).inv ≫ η[Q] ▷ (Q ⊗ Q) ≫ Q ◁ x ≫ act Q := by
        rw [← whisker_exchange_assoc]; simp [act, ← comp_whiskerRight]
      _ = 0 := by simp [hv]
  exact { mul_comp_dagger_mul := (sub_eq_zero.1 hx).symm, dagger_mul_comp_mul := h }

end OfSeparable

end IsQSystem

end TauCeti
