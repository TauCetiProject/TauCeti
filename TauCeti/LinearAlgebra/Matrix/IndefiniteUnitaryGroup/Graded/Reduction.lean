/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.UnipotentChar
import Mathlib.GroupTheory.QuotientGroup.Basic
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Reduction

/-!
# Reduction of graded unipotent characters

At split primes the reduction of a unitary matrix can retain only one place from each
conjugate pair. A Bessel character on the integral unipotent group then descends if its
additive character is trivial on elements that vanish at both halves of the residue level.
The unitary equation ensures that a matrix reducing to the identity at one half also
reduces to the identity at the other. The descended character is extended by zero on
the ambient residue general linear group for use in conjugacy averages.

The reduction and zero extension are the construction of `New.Filling.reducedChar` in
[`New/Spanning/Unfolding/Moments.lean` of lsernau/grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Unfolding/Moments.lean
-/

public section

open Matrix

namespace TauCeti

variable {R S X : Type*} [CommRing R] [StarRing R] [CommRing S] [Fintype X] [DecidableEq X]
  {s : ℕ} {N : R}

/-- Reduce the entries of an element in the second term of the graded unipotent filtration.
For an odd string this is the reduction of the full graded unipotent group. -/
def gradedUnipotentReduction (f : R →+* S) :
    gradedUnipotentFiltration X s N 2 →* GL (X ⊕ Fin s) S :=
  (GeneralLinearGroup.map f).comp
    ((unitaryGroupOf (gradedGram X s N)).subtype.comp (gradedUnipotentFiltration X s N 2).subtype)

/-- The matrix of a reduced element is obtained by entrywise reduction. -/
@[simp] theorem coe_gradedUnipotentReduction (f : R →+* S)
    (u : gradedUnipotentFiltration X s N 2) :
    (gradedUnipotentReduction f u : Matrix (X ⊕ Fin s) (X ⊕ Fin s) S) =
      ((u.val : GL (X ⊕ Fin s) R) : Matrix (X ⊕ Fin s) (X ⊕ Fin s) R).map f := (rfl)

/-- A character trivial on the joint kernel of `f` and `f ∘ star` induces a unipotent character
trivial on the kernel of reduction via `f` alone, if the reduced Gram matrix is invertible. -/
theorem ker_gradedUnipotentReduction_le_ker {M : Type*} [Monoid M]
    (f : R →+* S) (c : R) (ψ : AddChar R M) (hA : IsUnit ((gradedGram X s N).map f))
    (hψ : ∀ t, f t = 0 → f (star t) = 0 → ψ t = 1) :
    (gradedUnipotentReduction f).ker ≤ (gradedUnipotentCharHom X s N c ψ).ker := by
  intro u hu
  have h := congrArg (fun g : GL (X ⊕ Fin s) S ↦ (g : Matrix (X ⊕ Fin s) (X ⊕ Fin s) S))
    (MonoidHom.mem_ker.mp hu)
  simp only [coe_gradedUnipotentReduction, Units.val_one] at h
  have hstar := Matrix.unitaryGroupOf.conjTranspose_map_eq_one u.val f hA h
  rw [MonoidHom.mem_ker, gradedUnipotentCharHom_apply, gradedUnipotentChar_apply]
  apply hψ
  · rw [AddMonoidHom.map_trace, Matrix.map_mul, h, Matrix.mul_one, ← AddMonoidHom.map_trace,
      trace_gradedShift, map_zero]
  · rw [← Matrix.trace_conjTranspose, AddMonoidHom.map_trace, Matrix.conjTranspose_mul,
      Matrix.map_mul, hstar, Matrix.one_mul, ← AddMonoidHom.map_trace, Matrix.trace_conjTranspose,
      trace_gradedShift, star_zero, map_zero]

/-- The character of the reduction image induced by the integral graded unipotent character. -/
noncomputable def gradedReducedUnipotentChar {M : Type*} [Monoid M]
    (f : R →+* S) (c : R) (ψ : AddChar R M) (hA : IsUnit ((gradedGram X s N).map f))
    (hψ : ∀ t, f t = 0 → f (star t) = 0 → ψ t = 1) :
    (gradedUnipotentReduction (X := X) (s := s) (N := N) f).range →* M :=
  (QuotientGroup.lift _ (gradedUnipotentCharHom X s N c ψ)
    (ker_gradedUnipotentReduction_le_ker f c ψ hA hψ)).comp
      (QuotientGroup.quotientKerEquivRange (gradedUnipotentReduction f)).symm.toMonoidHom

/-- On the reduction of an integral unipotent element, the reduced character has its original
value. This determines the character on the entire reduction image. -/
@[simp] theorem gradedReducedUnipotentChar_rangeRestrict {M : Type*} [Monoid M]
    (f : R →+* S) (c : R) (ψ : AddChar R M) (hA : IsUnit ((gradedGram X s N).map f))
    (hψ : ∀ t, f t = 0 → f (star t) = 0 → ψ t = 1) (u : gradedUnipotentFiltration X s N 2) :
    gradedReducedUnipotentChar f c ψ hA hψ ((gradedUnipotentReduction f).rangeRestrict u) =
      gradedUnipotentCharHom X s N c ψ u := by
  let r := gradedUnipotentReduction (X := X) (s := s) (N := N) f
  have h : QuotientGroup.quotientKerEquivRange r (QuotientGroup.mk u) = r.rangeRestrict u := (rfl)
  dsimp only [r] at h
  rw [gradedReducedUnipotentChar, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    ← h, MulEquiv.symm_apply_apply, QuotientGroup.lift_mk']

section ZeroExtension

variable {M : Type*} [MonoidWithZero M] (f : R →+* S) (c : R) (ψ : AddChar R M)
  (hA : IsUnit ((gradedGram X s N).map f)) (hψ : ∀ t, f t = 0 → f (star t) = 0 → ψ t = 1)

/-- The residue character on the ambient general linear group, extended by zero off the image. -/
noncomputable def gradedReducedUnipotentCharZeroExtend : GL (X ⊕ Fin s) S → M :=
  Function.extend (gradedUnipotentReduction f).range.subtype
    (gradedReducedUnipotentChar f c ψ hA hψ) 0

/-- The zero extension agrees with the reduced character on the image. -/
@[simp] theorem gradedReducedUnipotentCharZeroExtend_coe
    (g : (gradedUnipotentReduction (X := X) (s := s) (N := N) f).range) :
    gradedReducedUnipotentCharZeroExtend f c ψ hA hψ g.val =
      gradedReducedUnipotentChar f c ψ hA hψ g := by
  unfold gradedReducedUnipotentCharZeroExtend
  exact Subtype.val_injective.extend_apply _ _ g

/-- On a reduced unipotent element, the extended character recovers the integral character. -/
@[simp] theorem gradedReducedUnipotentCharZeroExtend_reduce
    (u : gradedUnipotentFiltration X s N 2) :
    gradedReducedUnipotentCharZeroExtend f c ψ hA hψ (gradedUnipotentReduction f u) =
      gradedUnipotentChar X s N c ψ u.val := by
  rw [← MonoidHom.coe_rangeRestrict (gradedUnipotentReduction f) u,
    gradedReducedUnipotentCharZeroExtend_coe, gradedReducedUnipotentChar_rangeRestrict,
    gradedUnipotentCharHom_apply]

/-- The extended character is zero off the image of the integral unipotent group. -/
theorem gradedReducedUnipotentCharZeroExtend_eq_zero_of_notMem {g : GL (X ⊕ Fin s) S}
    (hg : g ∉ (gradedUnipotentReduction (N := N) f).range) :
    gradedReducedUnipotentCharZeroExtend f c ψ hA hψ g = 0 := by
  unfold gradedReducedUnipotentCharZeroExtend
  exact Function.extend_apply' _ _ _ (fun ⟨u, hu⟩ ↦ hg (hu ▸ u.property))

/-- The support of the extended character is precisely the reduction image. -/
@[simp] theorem gradedReducedUnipotentCharZeroExtend_ne_zero_iff [Nontrivial M]
    (g : GL (X ⊕ Fin s) S) :
    gradedReducedUnipotentCharZeroExtend f c ψ hA hψ g ≠ 0 ↔
      g ∈ (gradedUnipotentReduction (N := N) f).range := by
  constructor
  · intro h
    by_contra hg
    exact h (gradedReducedUnipotentCharZeroExtend_eq_zero_of_notMem f c ψ hA hψ hg)
  · intro hg
    rw [← Subtype.coe_mk g hg, gradedReducedUnipotentCharZeroExtend_coe]
    exact ((Group.isUnit (⟨g, hg⟩ : (gradedUnipotentReduction f).range)).map
      (gradedReducedUnipotentChar f c ψ hA hψ)).ne_zero

end ZeroExtension

end TauCeti
