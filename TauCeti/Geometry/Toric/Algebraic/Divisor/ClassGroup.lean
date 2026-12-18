/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# The class group of a family of ray vectors

Let `v : ι → N` be a family of vectors in a lattice `N`, such as the primitive generators of the
rays of a fan. An invariant divisor `D = ∑ a_j D_j` is recorded by its integer coefficients
`a : ι → ℤ`, and the divisor of the character `χ ^ u`, for `u : N →+ ℤ`, has coefficients
`u (v j)` (`TauCeti.Toric.characterDivisor`). The class group of `v` is the cokernel of the
character map

  `M → ℤ ^ ι → ClassGroup v → 0`,

the presentation of the divisor class group of a toric variety (Cox–Little–Schenck,
Theorem 4.1.3). This file defines it and its universal property; the fan
(`TauCeti.Toric.Fan.ClassGroup`) and the ray cycle of a smooth complete toric surface
(`TauCeti.Toric.RayCycle`) both use it. For a finite family of vectors in a finite-rank free lattice
`N`, when the divisors of characters determine the character (for instance when the vectors `v j`
span `N` rationally), the class group has rank `#ι - rank N`.

## Main declarations

* `TauCeti.Toric.characterDivisor`: the coefficients `u (v j)` of the divisor of a character.
* `TauCeti.Toric.ClassGroup`: the integer coefficients modulo the divisors of characters.
* `TauCeti.Toric.divisorClass`: the class of an invariant divisor, with
  `TauCeti.Toric.divisorClass_eq_zero_iff`, `TauCeti.Toric.divisorClass_eq_divisorClass_iff` and
  the exactness `TauCeti.Toric.exact_characterDivisor_divisorClass`.
* `TauCeti.Toric.ClassGroup.lift` and `TauCeti.Toric.ClassGroup.hom_ext`: the universal property
  of the class group as the cokernel of the character map.
* `TauCeti.Toric.ClassGroup.equivOfEq`: equal families of vectors have the same class group.
* `TauCeti.Toric.ClassGroup.congr`: an equivalence of index sets compatible with the families
  identifies their class groups.
* For a finite family of vectors, Mathlib's finiteness instances make the class group a finitely
  generated `ℤ`-module.
* `TauCeti.Toric.finrank_classGroup_add_finrank_of_injective`: for a finite family in a
  finite-rank free lattice with an injective character map, the class group has rank
  `#ι - rank N`.

## References

* D. Cox, J. Little and H. Schenck, *Toric Varieties*, Theorem 4.1.3.
* W. Fulton, *Introduction to Toric Varieties*, §3.4.
-/

public section

noncomputable section

namespace TauCeti.Toric

variable {ι N : Type*} [AddCommGroup N] (v : ι → N)

/-- The coefficients of the divisor of the character `χ ^ u` along the invariant divisors of a
family of ray vectors `v`: the coefficient at `j` is `u (v j)`. -/
def characterDivisor : (N →+ ℤ) →ₗ[ℤ] (ι → ℤ) :=
  LinearMap.pi fun j ↦ (AddMonoidHom.eval (v j)).toIntLinearMap

/-- The coefficient of the divisor of a character `u` at `j` is `u (v j)`. -/
@[simp]
theorem characterDivisor_apply (u : N →+ ℤ) (j : ι) : characterDivisor v u j = u (v j) := by
  simp [characterDivisor]

/-- The class group of a family of ray vectors `v`: the integer coefficients of invariant divisors
modulo the coefficients of the divisors of characters. -/
abbrev ClassGroup : Type _ :=
  (ι → ℤ) ⧸ LinearMap.range (characterDivisor v)

/-- The class of the invariant divisor with integer coefficients `a`. -/
def divisorClass : (ι → ℤ) →ₗ[ℤ] ClassGroup v :=
  Submodule.mkQ _

variable {v}

/-- The class of an invariant divisor is its image in the quotient by the divisors of
characters. -/
theorem divisorClass_apply (a : ι → ℤ) : divisorClass v a = Submodule.Quotient.mk a := by
  rw [divisorClass, Submodule.mkQ_apply]

/-- Every element of the class group is the class of an invariant divisor. -/
theorem divisorClass_surjective : Function.Surjective (divisorClass v) :=
  Submodule.mkQ_surjective _

/-- An invariant divisor has zero class exactly when its coefficients are those of the divisor of
a character. -/
theorem divisorClass_eq_zero_iff {a : ι → ℤ} :
    divisorClass v a = 0 ↔ ∃ u, characterDivisor v u = a := by
  rw [divisorClass, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]

/-- The divisor of a character has zero class. -/
@[simp]
theorem divisorClass_characterDivisor (u : N →+ ℤ) :
    divisorClass v (characterDivisor v u) = 0 :=
  divisorClass_eq_zero_iff.2 ⟨u, rfl⟩

/-- Two invariant divisors have the same class exactly when they differ by the divisor of a
character. -/
theorem divisorClass_eq_divisorClass_iff {a b : ι → ℤ} :
    divisorClass v a = divisorClass v b ↔ ∃ u, a = b + characterDivisor v u := by
  rw [← sub_eq_zero, ← map_sub, divisorClass_eq_zero_iff]
  exact exists_congr fun u ↦ by rw [eq_comm, sub_eq_iff_eq_add']

/-- The presentation `M → ℤ ^ ι → ClassGroup v → 0` is exact at `ℤ ^ ι`: the invariant divisors of
zero class are exactly the divisors of characters. -/
theorem exact_characterDivisor_divisorClass :
    Function.Exact (characterDivisor v) (divisorClass v) := fun _ ↦
  divisorClass_eq_zero_iff

variable {A : Type*} [AddCommGroup A]

/-- A linear map on the integer coefficients that vanishes on the divisors of characters descends
to the class group. -/
def ClassGroup.lift (f : (ι → ℤ) →ₗ[ℤ] A) (hf : ∀ u, f (characterDivisor v u) = 0) :
    ClassGroup v →ₗ[ℤ] A :=
  Submodule.liftQ _ f <| by
    rintro _ ⟨u, rfl⟩
    exact hf u

/-- The map induced on the class group sends the class of a divisor to the value on the
divisor. -/
@[simp]
theorem ClassGroup.lift_divisorClass (f : (ι → ℤ) →ₗ[ℤ] A)
    (hf : ∀ u, f (characterDivisor v u) = 0) (a : ι → ℤ) :
    ClassGroup.lift f hf (divisorClass v a) = f a := by
  rw [ClassGroup.lift, divisorClass_apply, Submodule.liftQ_apply]

/-- Composing a lifted map with `divisorClass` recovers the original map on divisors. -/
@[simp]
theorem ClassGroup.lift_comp_divisorClass (f : (ι → ℤ) →ₗ[ℤ] A)
    (hf : ∀ u, f (characterDivisor v u) = 0) :
    ClassGroup.lift f hf ∘ₗ divisorClass v = f :=
  LinearMap.ext (ClassGroup.lift_divisorClass f hf)

/-- Two linear maps out of the class group agree when they agree on the class of every invariant
divisor. -/
@[ext]
theorem ClassGroup.hom_ext {f g : ClassGroup v →ₗ[ℤ] A}
    (h : f ∘ₗ divisorClass v = g ∘ₗ divisorClass v) : f = g :=
  Submodule.linearMap_qext _ h

/-- Equal families of vectors have the same class group: the identification of the quotients of
`ι → ℤ` by the same divisors of characters. -/
def ClassGroup.equivOfEq {w : ι → N} (h : v = w) : ClassGroup v ≃ₗ[ℤ] ClassGroup w :=
  Submodule.quotEquivOfEq _ _ (by rw [h])

/-- The identification of the class groups of equal families is the identity on divisors. -/
@[simp]
theorem ClassGroup.equivOfEq_divisorClass {w : ι → N} (h : v = w) (a : ι → ℤ) :
    ClassGroup.equivOfEq h (divisorClass v a) = divisorClass w a := by
  rw [ClassGroup.equivOfEq, divisorClass_apply, Submodule.quotEquivOfEq_mk, ← divisorClass_apply]

/-- The inverse identification of the class groups of equal families is the identity on
divisors. -/
@[simp]
theorem ClassGroup.equivOfEq_symm_divisorClass {w : ι → N} (h : v = w) (a : ι → ℤ) :
    (ClassGroup.equivOfEq h).symm (divisorClass w a) = divisorClass v a := by
  rw [(ClassGroup.equivOfEq h).symm_apply_eq, ClassGroup.equivOfEq_divisorClass]

/-- An equivalence `e : ι ≃ ι'` of index sets carrying the family `v` to `w`, in the sense that
`w (e j) = v j`, identifies the class groups by reindexing the coefficients of divisors along
`e`. -/
def ClassGroup.congr {ι' : Type*} {w : ι' → N} (e : ι ≃ ι') (h : ∀ j, w (e j) = v j) :
    ClassGroup v ≃ₗ[ℤ] ClassGroup w :=
  Submodule.Quotient.equiv _ _ (LinearEquiv.funCongrLeft ℤ ℤ e.symm) <| by
    have hc : (LinearEquiv.funCongrLeft ℤ ℤ e.symm).toLinearMap ∘ₗ characterDivisor v =
        characterDivisor w := by
      ext u j
      simp [← h]
    rw [← hc, LinearMap.range_comp]

/-- The identification of class groups along an equivalence of index sets reindexes the
coefficients of a divisor. -/
@[simp]
theorem ClassGroup.congr_divisorClass {ι' : Type*} {w : ι' → N} (e : ι ≃ ι')
    (h : ∀ j, w (e j) = v j) (a : ι → ℤ) :
    ClassGroup.congr e h (divisorClass v a) = divisorClass w (a ∘ e.symm) := by
  rw [ClassGroup.congr, divisorClass_apply, Submodule.Quotient.equiv_apply, Submodule.mapQ_apply,
    divisorClass_apply]
  exact congrArg _ (funext fun j ↦ by simp)

/-- The inverse identification of class groups along an equivalence of index sets reindexes the
coefficients of a divisor back along `e`. -/
@[simp]
theorem ClassGroup.congr_symm_divisorClass {ι' : Type*} {w : ι' → N} (e : ι ≃ ι')
    (h : ∀ j, w (e j) = v j) (b : ι' → ℤ) :
    (ClassGroup.congr e h).symm (divisorClass w b) = divisorClass v (b ∘ e) := by
  rw [LinearEquiv.symm_apply_eq, ClassGroup.congr_divisorClass, Function.comp_assoc,
    Equiv.self_comp_symm, Function.comp_id]

/-- For a finite family of vectors in a finite-rank free lattice, if the divisor of a character
determines the character, the class group has rank the number of vectors minus the rank of the
lattice. -/
theorem finrank_classGroup_add_finrank_of_injective [Module.Free ℤ N] [Module.Finite ℤ N] [Finite ι]
    (hv : Function.Injective (characterDivisor v)) :
    Module.finrank ℤ (ClassGroup v) + Module.finrank ℤ N = Nat.card ι := by
  have := Fintype.ofFinite ι
  rw [Nat.card_eq_fintype_card, ← Module.finrank_pi ℤ,
    ← Submodule.finrank_quotient_add_finrank (LinearMap.range (characterDivisor v)),
    LinearMap.finrank_range_of_inj hv, (addMonoidHomLequivInt ℤ).finrank_eq,
    Module.finrank_linearMap_self]

end TauCeti.Toric
