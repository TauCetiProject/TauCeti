/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Transvection.Basic

/-!
# Transvections along a fixed vector

An endomorphism fixing a vector and acting trivially modulo its span is determined by
a functional on the quotient, provided the vector has trivial annihilator. In particular
this recovers the translation parameter on the orthogonal complement of a boundary cycle
from the action on that complement, without choosing a splitting of the null line.
-/

public section

open Submodule

namespace LinearMap

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Recover the unique functional on the quotient defining a transvection along a vector
with trivial annihilator. -/
theorem existsUnique_transvection_of_sub_mem_span {v : M}
    (hv : Function.Injective fun r : R ↦ r • v) {g : M →ₗ[R] M} (hfix : g v = v)
    (h : ∀ x, g x - x ∈ R ∙ v) :
    ∃! f : (M ⧸ R ∙ v) →ₗ[R] R, g = transvection (f.comp (R ∙ v).mkQ) v := by
  choose c hc using fun x ↦ mem_span_singleton.mp (h x)
  let d : M →ₗ[R] R :=
    { toFun := c
      map_add' := fun x y ↦ hv (by dsimp only; rw [add_smul, hc, hc, hc, map_add]; abel)
      map_smul' := fun r x ↦ hv (by
        change c (r • x) • v = (r * c x) • v
        rw [mul_smul, hc, hc, map_smul, smul_sub]) }
  have hd : d v = 0 := hv (by change c v • v = (0 : R) • v; rw [hc, hfix, sub_self, zero_smul])
  refine ⟨liftQSpanSingleton v d hd, ?_, ?_⟩
  · ext x
    change g x = x + c x • v
    rw [hc, add_sub_cancel]
  · intro f hf
    ext x
    apply hv
    change f (Submodule.Quotient.mk x) • v = c x • v
    rw [hc, hf, transvection.apply, add_sub_cancel_left]
    rfl

open Multiplicative

variable {A : Type*} [Group A]

/-- Pulling a character back by an integral transvection multiplies each value by a power
of the value on the direction vector. -/
theorem transvection.map_ofAdd (a : Multiplicative M →* A) (f : M →ₗ[ℤ] ℤ) (v x : M) :
    a (ofAdd (transvection f v x)) = a (ofAdd x) * a (ofAdd v) ^ f x := by
  rw [transvection.apply, ofAdd_add, map_mul, ofAdd_zsmul, map_zpow]

/-- When the period along the direction vector has infinite order, the transformed
character determines the translating functional. -/
theorem transvection.injective_map_ofAdd (a : Multiplicative M →* A) {v : M}
    (ha : Function.Injective fun n : ℤ ↦ a (ofAdd v) ^ n) :
    Function.Injective fun f : M →ₗ[ℤ] ℤ ↦ fun x ↦ a (ofAdd (transvection f v x)) := by
  intro f g h
  ext x
  apply ha
  exact mul_left_cancel (a := a (ofAdd x)) (by
    simpa only [transvection.map_ofAdd] using congrFun h x)

end LinearMap
