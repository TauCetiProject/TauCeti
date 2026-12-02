/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.UnipotentChar
import Mathlib.Algebra.Notation.Support
import TauCeti.GroupTheory.QuotientGroup.KerEquiv
import TauCeti.Logic.Function.Extend

/-!
# Reduction of graded unipotent characters

At split primes the reduction of a unitary matrix can retain only one place from each
conjugate pair. If right multiplication by the reduced Gram matrix is injective, the
unitary equation ensures that a matrix reducing to the identity at one place also does
so at its conjugate, as in `New.Filling.reduction_eq_one_iff` in
[`New/Spanning/Unfolding/BesselLevelStructure.lean` of lsernau/grh-lean][level].

Thus the Bessel character on the second term of the graded unipotent filtration (the
full graded unipotent group for odd string length) descends to its reduction image if the
additive character is trivial on the joint kernel of reduction and reduction after star.
Its extension by zero is a function on the ambient residue general linear group, with
support exactly the image when the codomain is nontrivial.

The descent and zero extension follow `New.Filling.reducedChar` in
[`New/Spanning/Unfolding/Moments.lean` of lsernau/grh-lean][short-proof].

[level]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Unfolding/BesselLevelStructure.lean
[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Unfolding/Moments.lean
-/

public section

open Matrix

namespace TauCeti

variable {R S X : Type*} [CommRing R] [StarRing R] [CommRing S] [Fintype X] [DecidableEq X]
  {s : ℕ} {N : R}

/-- A character trivial on the joint kernel of `f` and `f ∘ star` induces a unipotent character
trivial on the kernel of reduction via `f` alone, if the reduced Gram matrix is right regular. -/
theorem ker_gradedUnipotentReduction_le_ker {M : Type*} [Monoid M]
    (f : R →+* S) (c : R) (ψ : AddChar R M) (hA : IsRightRegular ((gradedGram X s N).map f))
    (hψ : ∀ t, f t = 0 → f (star t) = 0 → ψ t = 1) :
    (gradedUnipotentReduction f).ker ≤ (gradedUnipotentCharHom X s N c ψ).ker := by
  intro u hu
  let U : Matrix (X ⊕ Fin s) (X ⊕ Fin s) R := (u.val : GL (X ⊕ Fin s) R)
  let E := gradedShift X s N c
  have hE : E.trace = 0 := trace_gradedShift N c
  have h : U.map f = 1 := by
    have h := congrArg (fun g : GL (X ⊕ Fin s) S ↦ (g : Matrix (X ⊕ Fin s) (X ⊕ Fin s) S))
      (MonoidHom.mem_ker.mp hu)
    simpa only [coe_gradedUnipotentReduction, Units.val_one] using h
  have hstar : Uᴴ.map f = 1 := Matrix.unitaryGroupOf.conjTranspose_map_eq_one u.val f hA h
  rw [MonoidHom.mem_ker, gradedUnipotentCharHom_apply, gradedUnipotentChar_apply]
  apply hψ
  · calc
      f (E * U).trace = (E.map f).trace := by
        simp only [AddMonoidHom.map_trace, Matrix.map_mul, h, Matrix.mul_one]
      _ = 0 := by rw [← AddMonoidHom.map_trace, hE, map_zero]
  · calc
      f (star (E * U).trace) = (Eᴴ.map f).trace := by
        rw [← Matrix.trace_conjTranspose, AddMonoidHom.map_trace, Matrix.conjTranspose_mul,
          Matrix.map_mul, hstar, Matrix.one_mul]
      _ = 0 := by rw [← AddMonoidHom.map_trace, Matrix.trace_conjTranspose, hE, star_zero, map_zero]

/-- The character on the reduction image induced by the character on the second term of the
integral graded unipotent filtration. -/
noncomputable def gradedReducedUnipotentChar {M : Type*} [Monoid M]
    (f : R →+* S) (c : R) (ψ : AddChar R M) (hA : IsRightRegular ((gradedGram X s N).map f))
    (hψ : ∀ t, f t = 0 → f (star t) = 0 → ψ t = 1) :
    (gradedUnipotentReduction (X := X) (s := s) (N := N) f).range →* M :=
  (QuotientGroup.lift _ (gradedUnipotentCharHom X s N c ψ)
    (ker_gradedUnipotentReduction_le_ker f c ψ hA hψ)).comp
      (QuotientGroup.quotientKerEquivRange (gradedUnipotentReduction f)).symm.toMonoidHom

/-- On reductions of elements of the second filtration term, the descended character recovers
its integral value. -/
@[simp] theorem gradedReducedUnipotentChar_rangeRestrict {M : Type*} [Monoid M]
    (f : R →+* S) (c : R) (ψ : AddChar R M) (hA : IsRightRegular ((gradedGram X s N).map f))
    (hψ : ∀ t, f t = 0 → f (star t) = 0 → ψ t = 1) (u : gradedUnipotentFiltration X s N 2) :
    gradedReducedUnipotentChar f c ψ hA hψ ((gradedUnipotentReduction f).rangeRestrict u) =
      gradedUnipotentCharHom X s N c ψ u := by
  rw [gradedReducedUnipotentChar, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    TauCeti.QuotientGroup.quotientKerEquivRange_symm_apply, QuotientGroup.lift_mk']

/-- The descended character is the unique monoid homomorphism on the reduction image whose
pullback is the character on the second term of the integral filtration. -/
theorem gradedReducedUnipotentChar_unique {M : Type*} [Monoid M]
    (f : R →+* S) (c : R) (ψ : AddChar R M) (hA : IsRightRegular ((gradedGram X s N).map f))
    (hψ : ∀ t, f t = 0 → f (star t) = 0 → ψ t = 1)
    (χ : (gradedUnipotentReduction (X := X) (s := s) (N := N) f).range →* M)
    (hχ : χ.comp (gradedUnipotentReduction f).rangeRestrict = gradedUnipotentCharHom X s N c ψ) :
    χ = gradedReducedUnipotentChar f c ψ hA hψ := by
  apply MonoidHom.ext
  intro g
  obtain ⟨u, rfl⟩ := (gradedUnipotentReduction f).rangeRestrict_surjective g
  rw [gradedReducedUnipotentChar_rangeRestrict]
  exact DFunLike.congr_fun hχ u

section ZeroExtension

variable {M : Type*} [MonoidWithZero M] (f : R →+* S) (c : R) (ψ : AddChar R M)
  (hA : IsRightRegular ((gradedGram X s N).map f)) (hψ : ∀ t, f t = 0 → f (star t) = 0 → ψ t = 1)

/-- The function obtained by extending the reduction-image character by zero to the ambient
general linear group. -/
noncomputable def gradedReducedUnipotentCharZeroExtend : GL (X ⊕ Fin s) S → M :=
  Function.extend Subtype.val (gradedReducedUnipotentChar f c ψ hA hψ) 0

/-- The zero extension agrees with the reduced character on the image. -/
@[simp] theorem gradedReducedUnipotentCharZeroExtend_coe
    (g : (gradedUnipotentReduction (X := X) (s := s) (N := N) f).range) :
    gradedReducedUnipotentCharZeroExtend f c ψ hA hψ g.val =
      gradedReducedUnipotentChar f c ψ hA hψ g := by
  unfold gradedReducedUnipotentCharZeroExtend
  exact Subtype.val_injective.extend_apply _ _ g

/-- On reductions of elements of the second filtration term, the zero extension recovers the
integral character. -/
@[simp] theorem gradedReducedUnipotentCharZeroExtend_gradedUnipotentReduction
    (u : gradedUnipotentFiltration X s N 2) :
    gradedReducedUnipotentCharZeroExtend f c ψ hA hψ (gradedUnipotentReduction f u) =
      gradedUnipotentChar X s N c ψ u.val := by
  rw [← MonoidHom.coe_rangeRestrict (gradedUnipotentReduction f) u,
    gradedReducedUnipotentCharZeroExtend_coe, gradedReducedUnipotentChar_rangeRestrict,
    gradedUnipotentCharHom_apply]

/-- The zero extension takes value `1` at the identity of the residue general linear group. -/
@[simp] theorem gradedReducedUnipotentCharZeroExtend_one :
    gradedReducedUnipotentCharZeroExtend f c ψ hA hψ 1 = 1 := by
  simpa only [map_one, Subgroup.coe_one, gradedUnipotentChar_one] using
    gradedReducedUnipotentCharZeroExtend_gradedUnipotentReduction f c ψ hA hψ 1

/-- The zero extension vanishes off the reduction image of the second filtration term. -/
theorem gradedReducedUnipotentCharZeroExtend_eq_zero_of_notMem {g : GL (X ⊕ Fin s) S}
    (hg : g ∉ (gradedUnipotentReduction (N := N) f).range) :
    gradedReducedUnipotentCharZeroExtend f c ψ hA hψ g = 0 := by
  unfold gradedReducedUnipotentCharZeroExtend
  exact Function.extend_subtypeVal_eq _ _ fun h ↦ (hg h).elim

/-- In a nontrivial codomain, the support of the zero extension is exactly the reduction
image of the second filtration term. -/
theorem gradedReducedUnipotentCharZeroExtend_ne_zero_iff [Nontrivial M]
    (g : GL (X ⊕ Fin s) S) :
    gradedReducedUnipotentCharZeroExtend f c ψ hA hψ g ≠ 0 ↔
      g ∈ (gradedUnipotentReduction (N := N) f).range := by
  have hs : Function.support (gradedReducedUnipotentChar f c ψ hA hψ) = Set.univ :=
    Function.support_eq_univ fun u ↦ ((Group.isUnit u).map
      (gradedReducedUnipotentChar f c ψ hA hψ)).ne_zero
  rw [← Function.mem_support, gradedReducedUnipotentCharZeroExtend,
    Function.support_extend_zero Subtype.val_injective, hs, Subtype.coe_image_univ]
  rfl

/-- In a nontrivial codomain, the zero extension vanishes exactly off the reduction image. -/
@[simp] theorem gradedReducedUnipotentCharZeroExtend_eq_zero_iff [Nontrivial M]
    (g : GL (X ⊕ Fin s) S) :
    gradedReducedUnipotentCharZeroExtend f c ψ hA hψ g = 0 ↔
      g ∉ (gradedUnipotentReduction (N := N) f).range := by
  rw [← gradedReducedUnipotentCharZeroExtend_ne_zero_iff f c ψ hA hψ g, not_ne_iff]

end ZeroExtension

end TauCeti
