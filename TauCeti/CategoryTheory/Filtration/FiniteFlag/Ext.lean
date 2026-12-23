/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Noetherian.Defs
public import TauCeti.Algebra.Homology.Ext.Basic
public import TauCeti.CategoryTheory.Filtration.FiniteFlag.Closure
import Mathlib.RingTheory.Noetherian.Basic
import TauCeti.CategoryTheory.Exact.ExtOrthogonal

/-!
# Extensions and factors of finite flags

In an abelian category a nonzero extension from a filtered object is detected
in the same degree on some allowed factor. The allowed class need not be
closed under isomorphisms.

In a linear abelian category, the groups `Extⁿ(X, M)` and `Extⁿ(M, Y)` are Noetherian modules for an
object `M` with a finite flag if they are so for its factors.
-/

public section

namespace TauCeti.ExactStructure

open CategoryTheory CategoryTheory.Abelian

universe t

/-- A nonzero extension from an object with a finite flag yields a nonzero extension
of the same degree from some allowed factor, including in degree zero. -/
lemma hasFiniteFlag.exists_ext_ne_zero {C : Type*} [Category* C] [Abelian C] [HasExt.{t} C]
    {P : ObjectProperty C} {M N : C} {n : ℕ} (hM : (abelian C).hasFiniteFlag P M)
    {x : Ext.{t} M N n} (hx : x ≠ 0) : ∃ Z, P Z ∧ ∃ y : Ext.{t} Z N n, y ≠ 0 := by
  by_contra! h
  let Q := ObjectProperty.singleton N
  have hle : P ≤ Q.extLeftOrthogonal n := by
    intro Z hZ
    rw [ObjectProperty.extLeftOrthogonal_iff]
    intro Y hY
    obtain rfl := (ObjectProperty.singleton_iff N Y).mp hY
    exact h Z hZ
  have ho := hasFiniteFlag_le (Q.isExtensionClosed_extLeftOrthogonal n) hle M hM
  exact hx (ObjectProperty.extLeftOrthogonal_iff.mp ho
    ((ObjectProperty.singleton_iff N N).mpr rfl) x)

/-- In each degree, Ext vanishing on pairs of factors implies vanishing between
finite flags by those factors. Neither factor class needs to be closed under isomorphism. -/
lemma hasFiniteFlag.ext_eq_zero {C : Type*} [Category* C] [Abelian C] [HasExt.{t} C]
    {P Q : ObjectProperty C} {M N : C} {n : ℕ} (hM : (abelian C).hasFiniteFlag P M)
    (hN : (abelian C).hasFiniteFlag Q N)
    (h : ∀ ⦃X Y⦄, P X → Q Y → ∀ x : Ext.{t} X Y n, x = 0) (x : Ext.{t} M N n) :
    x = 0 := by
  let F := (abelian C).hasFiniteFlag P
  have he : (abelian C).IsExtensionClosed (F.extRightOrthogonal.{t} n) :=
    (isExtensionClosed_abelian_iff _).mpr inferInstance
  have hle : Q ≤ F.extRightOrthogonal.{t} n := by
    intro Y hY
    rw [ObjectProperty.extRightOrthogonal_iff]
    intro Z hZ y
    by_contra hy
    obtain ⟨X, hX, z, hz⟩ := hZ.exists_ext_ne_zero hy
    exact hz (h hX hY z)
  exact ObjectProperty.extRightOrthogonal_iff.mp (hasFiniteFlag_le he hle N hN) hM x

section Linear

variable {C : Type*} [Category* C] [Abelian C] [HasExt.{t} C] (k : Type*) [CommRing k] [Linear k C]
  {P : ObjectProperty C} {M : C} {n : ℕ}

/-- If `Extⁿ(X, W)` is a Noetherian module for every allowed factor `W`, then so is `Extⁿ(X, M)`
for every object `M` with a finite flag. -/
theorem hasFiniteFlag.isNoetherian_ext_of_tgt (hM : (abelian C).hasFiniteFlag P M) {X : C}
    (h : ∀ ⦃W⦄, P W → IsNoetherian k (Ext.{t} X W n)) : IsNoetherian k (Ext.{t} X M n) := by
  refine hM.induction_on (motive := fun Z => IsNoetherian k (Ext.{t} X Z n)) (fun hZ => ?_) ?_
  · have := subsingleton_ext_of_isZero_right.{t} X hZ n
    infer_instance
  · intro S hS ih h₃
    have := h h₃
    exact isNoetherian_of_range_eq_ker _ _
      (exact_postcompOfLinear k ((abelian_conflation S).mp hS) X n).linearMap_ker_eq.symm

/-- If `Extⁿ(W, Y)` is a Noetherian module for every allowed factor `W`, then so is `Extⁿ(M, Y)`
for every object `M` with a finite flag. -/
theorem hasFiniteFlag.isNoetherian_ext_of_src (hM : (abelian C).hasFiniteFlag P M) {Y : C}
    (h : ∀ ⦃W⦄, P W → IsNoetherian k (Ext.{t} W Y n)) : IsNoetherian k (Ext.{t} M Y n) := by
  refine hM.induction_on (motive := fun Z => IsNoetherian k (Ext.{t} Z Y n)) (fun hZ => ?_) ?_
  · have := subsingleton_ext_of_isZero_left.{t} hZ Y n
    infer_instance
  · intro S hS ih h₃
    have := h h₃
    exact isNoetherian_of_range_eq_ker _ _
      (exact_precompOfLinear k ((abelian_conflation S).mp hS) Y n).linearMap_ker_eq.symm

end Linear

end TauCeti.ExactStructure
