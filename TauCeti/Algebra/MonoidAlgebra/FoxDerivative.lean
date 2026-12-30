/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.LinearAlgebra.Basis.Basic
public import TauCeti.Algebra.MonoidAlgebra.Augmentation.Basic
import TauCeti.Algebra.MonoidAlgebra.Exactness
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.PresentedGroup
import TauCeti.RepresentationTheory.OfMulAction

/-!
# Fox derivatives and the augmentation ideal of a free group algebra

Let `F = F(ι)` be the free group on a type `ι` and `R` a commutative ring. For a generator `t`,
the **Fox derivative** `∂/∂t : R[F] → R[F]` is the `R`-linear map determined by the product rule
`∂(x y) = (∂x) ε(y) + x ∂y`, where `ε` is the augmentation, and the values
`∂(s)/∂t = δ_{st}` on the generators (`MonoidAlgebra.foxDerivative`). On group
elements it is the one-cocycle of the left regular action of `F` on `R[F]` with value `1` on `t`
and `0` on the other generators, that is the free cocycle `Representation.freeCocycle` of that
representation (`MonoidAlgebra.foxDerivative_single`).

The Fox derivatives detect the coefficients of a combination of the elements `s - 1`:
`∂(∑ₛ cₛ (s - 1))/∂t = c_t`. So these elements are linearly independent over `R[F]`; since they
generate the augmentation ideal `I_F`, they form a basis of it. Thus `I_F` is a free `R[F]`-module
on the generators, and `0 → R[F]^{(ι)} → R[F] → R → 0` is a free resolution of the trivial module
of length one.

## Main definitions

* `MonoidAlgebra.foxDerivative`: the Fox derivative `∂/∂t` on `R[F(ι)]`.
* `MonoidAlgebra.basisKerAugmentationFreeGroup`: the basis `(s - 1)_{s ∈ ι}` of the
  augmentation ideal of `R[F(ι)]`.

## Main statements

* `MonoidAlgebra.foxDerivative_mul`: the product rule `∂(x y) = (∂x) ε(y) + x ∂y`, and
  `MonoidAlgebra.foxDerivative_single_mul` its form `∂(u v) = ∂u + u ∂v` on group elements.
* `MonoidAlgebra.foxDerivative_single_of`: `∂(s)/∂t = δ_{st}` on the generators.
* `MonoidAlgebra.foxDerivative_unique`: these two properties characterise `∂/∂t` among
  `R`-linear maps.
* `MonoidAlgebra.linearIndependent_single_of_sub_one`: the elements `s - 1` are linearly
  independent over `R[F(ι)]`.
* `MonoidAlgebra.basisKerAugmentationFreeGroup_repr_apply`: the coordinates of an element
  of the augmentation ideal in the basis `(s - 1)ₛ` are its Fox derivatives.
* `MonoidAlgebra.hasFiniteSupport_foxDerivative`: for each `x`, only finitely many of its
  Fox derivatives are nonzero.
* `MonoidAlgebra.finsum_foxDerivative_mul_sub_one`: the fundamental formula
  `∑ᶠ s, (∂x/∂s) (s - 1) = x - ε(x)` for an arbitrary type of generators.

## References

* R. H. Fox, *Free differential calculus. I. Derivation in the free group ring*, Annals of
  Mathematics 57 (1953), 547–560.
* K. S. Brown, *Cohomology of Groups*, Graduate Texts in Mathematics 87, Springer, 1982,
  Chapter IV, §2, Exercise 3, and Chapter VIII, §6.
-/

public section

namespace MonoidAlgebra

variable (R : Type*) [CommRing R] {ι : Type*}

/-- The **Fox derivative** `∂/∂t` on the group algebra of the free group `F(ι)`, with respect to
the generator `t`. It is the `R`-linear map sending a group element `w` to the value at `w` of the
one-cocycle of the left regular action that is `1` on `t` and `0` on the other generators; it is
characterised by the product rule `MonoidAlgebra.foxDerivative_mul` and its values
`MonoidAlgebra.foxDerivative_single_of` on the generators
(`MonoidAlgebra.foxDerivative_unique`). -/
noncomputable def foxDerivative (t : ι) :
    MonoidAlgebra R (FreeGroup ι) →ₗ[R] MonoidAlgebra R (FreeGroup ι) :=
  Finsupp.linearCombination R
      (Representation.freeCocycle (Representation.leftRegular R (FreeGroup ι))
        (Finsupp.single t 1)) ∘ₗ
    (coeffLinearEquiv R).toLinearMap

variable {R}

/-- The Fox derivative `∂/∂t` of `r w`, for a group element `w`, is `r` times the value at `w`
of the free cocycle `Representation.freeCocycle` of the left regular representation that is `1` on
`t` and `0` on the other generators. -/
theorem foxDerivative_single (t : ι) (w : FreeGroup ι) (r : R) :
    foxDerivative R t (single w r) =
      r • Representation.freeCocycle (Representation.leftRegular R (FreeGroup ι))
        (Finsupp.single t 1) w := by
  simp [foxDerivative]

/-- The Fox derivative of a generator: `∂(s)/∂t` is `1` if `s = t` and `0` otherwise. -/
theorem foxDerivative_single_of (t s : ι) :
    foxDerivative R t (single (FreeGroup.of s) 1) = Finsupp.single t 1 s := by
  simp [foxDerivative_single]

/-- The Fox derivative of a generator with respect to itself is `1`. -/
@[simp]
theorem foxDerivative_single_of_self (t : ι) :
    foxDerivative R t (single (FreeGroup.of t) 1) = 1 := by
  rw [foxDerivative_single_of, Finsupp.single_eq_same]

/-- The Fox derivative of a generator with respect to another generator vanishes. -/
@[simp]
theorem foxDerivative_single_of_of_ne {t s : ι} (h : s ≠ t) :
    foxDerivative R t (single (FreeGroup.of s) 1) = 0 := by
  rw [foxDerivative_single_of, Finsupp.single_eq_of_ne h]

/-- **The product rule for Fox derivatives**, `∂(x y) = (∂x) ε(y) + x ∂y`, where `ε` is the
augmentation. -/
theorem foxDerivative_mul (t : ι) (x y : MonoidAlgebra R (FreeGroup ι)) :
    foxDerivative R t (x * y) =
      augmentation R (FreeGroup ι) y • foxDerivative R t x + x * foxDerivative R t y := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x x' hx hx' => simp only [add_mul, map_add, hx, hx', smul_add]; abel
  | single v a =>
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add y y' hy hy' => simp only [mul_add, map_add, hy, hy', add_smul]; abel
    | single w b =>
      have h : single v a = a • single v (1 : R) := by rw [smul_single', mul_one]
      simp only [single_mul_single, foxDerivative_single, Representation.freeCocycle_mul,
        Representation.leftRegular_apply_eq_single_mul, augmentation_single]
      rw [h, smul_mul_smul_comm]
      module

/-- The product rule for Fox derivatives on group elements, `∂(u v) = ∂u + u ∂v`. -/
@[simp]
theorem foxDerivative_single_mul (t : ι) (u v : FreeGroup ι) :
    foxDerivative R t (single (u * v) 1) =
      foxDerivative R t (single u 1) + single u 1 * foxDerivative R t (single v 1) := by
  have h : single (u * v) (1 : R) = single u 1 * single v 1 := by rw [single_mul_single, mul_one]
  rw [h, foxDerivative_mul, augmentation_single, one_smul]

/-- An `R`-linear map on `R[F(ι)]` satisfying the product rule of Fox derivatives vanishes
at `1`. -/
private theorem map_one_eq_zero_of_mul
    {D : MonoidAlgebra R (FreeGroup ι) →ₗ[R] MonoidAlgebra R (FreeGroup ι)}
    (hmul : ∀ x y, D (x * y) = augmentation R (FreeGroup ι) y • D x + x * D y) : D 1 = 0 := by
  simpa using hmul 1 1

/-- The Fox derivative of `1` vanishes. -/
@[simp]
theorem foxDerivative_one (t : ι) : foxDerivative R t 1 = 0 :=
  map_one_eq_zero_of_mul (foxDerivative_mul t)

/-- The Fox derivative of a multiple `r • 1` of the identity vanishes. -/
@[simp]
theorem foxDerivative_single_one (t : ι) (r : R) :
    foxDerivative R t (single (1 : FreeGroup ι) r) = 0 := by
  have h : single (1 : FreeGroup ι) r = r • 1 := by rw [one_def, smul_single', mul_one]
  rw [h, map_smul, foxDerivative_one, smul_zero]

/-- **The Fox derivative is unique**: an `R`-linear map `D` on `R[F(ι)]` with
`D(x y) = (D x) ε(y) + x D y` and `D(s) = δ_{st}` for the generators `s` is the Fox
derivative `∂/∂t`. -/
theorem foxDerivative_unique {t : ι}
    (D : MonoidAlgebra R (FreeGroup ι) →ₗ[R] MonoidAlgebra R (FreeGroup ι))
    (hmul : ∀ x y, D (x * y) = augmentation R (FreeGroup ι) y • D x + x * D y)
    (hof : ∀ s, D (single (FreeGroup.of s) 1) = Finsupp.single t 1 s) :
    D = foxDerivative R t := by
  -- The difference `E = D - ∂/∂t` satisfies the product rule and vanishes on the generators,
  -- hence on every group element.
  set E := D - foxDerivative R t with hE
  have hEmul (x y : MonoidAlgebra R (FreeGroup ι)) :
      E (x * y) = augmentation R (FreeGroup ι) y • E x + x * E y := by
    simp only [hE, LinearMap.sub_apply, hmul, foxDerivative_mul, smul_sub, mul_sub]
    abel
  have hE1 : E 1 = 0 := map_one_eq_zero_of_mul hEmul
  have key (w : FreeGroup ι) : E (single w 1) = 0 := by
    induction w with
    | one => rwa [← one_def]
    | of s => simp [hE, hof, foxDerivative_single_of]
    | inv_of s hs =>
      simpa [single_mul_single, ← one_def, hE1, hs, augmentation_single] using
        (hEmul (single (FreeGroup.of s)⁻¹ 1) (single (FreeGroup.of s) 1)).symm
    | mul u v hu hv =>
      have h : single (u * v) (1 : R) = single u 1 * single v 1 := by
        rw [single_mul_single, mul_one]
      simp only [h, hEmul, hu, hv, smul_zero, mul_zero, add_zero]
  refine sub_eq_zero.1 (lhom_ext' fun w ↦ LinearMap.ext_ring ?_)
  simpa [hE] using key w

/-- The Fox derivative of `c (s - 1)` is `c` times `δ_{st}`. -/
theorem foxDerivative_mul_single_of_sub_one (t s : ι) (c : MonoidAlgebra R (FreeGroup ι)) :
    foxDerivative R t (c * (single (FreeGroup.of s) 1 - 1)) = c * Finsupp.single t 1 s := by
  simp [foxDerivative_mul, foxDerivative_single_of]

/-- **The inverse rule for Fox derivatives**, `∂(w⁻¹) = -w⁻¹ ∂w` for a group element `w`. -/
@[simp]
theorem foxDerivative_single_inv (t : ι) (w : FreeGroup ι) :
    foxDerivative R t (single w⁻¹ 1) = -(single w⁻¹ 1 * foxDerivative R t (single w 1)) := by
  have := foxDerivative_mul (R := R) t (single w⁻¹ 1) (single w 1)
  simp only [single_mul_single, inv_mul_cancel, mul_one, ← one_def, foxDerivative_one,
    augmentation_single, one_smul] at this
  exact eq_neg_of_add_eq_zero_left this.symm

/-- **The elements `s - 1` are linearly independent** in the group algebra of the free group on
the generators `s`: the Fox derivative `∂/∂t` recovers the coefficient of `t - 1`. -/
theorem linearIndependent_single_of_sub_one :
    LinearIndependent (MonoidAlgebra R (FreeGroup ι))
      fun s : ι ↦ single (FreeGroup.of s) (1 : R) - 1 := by
  refine linearIndependent_iff.2 fun c hc ↦ Finsupp.ext fun t ↦ ?_
  have := congrArg (foxDerivative R t) hc
  rw [Finsupp.linearCombination_apply, map_finsuppSum, map_zero] at this
  classical
  simpa [smul_eq_mul, foxDerivative_mul_single_of_sub_one, Finsupp.single_apply,
    Finsupp.sum_ite_self_eq] using this

variable (R ι)

/-- **The augmentation ideal of a free group algebra is free on the generators**: the elements
`s - 1`, for the generators `s` of `F(ι)`, form a basis of the kernel of the augmentation
`R[F(ι)] → R` as a left `R[F(ι)]`-module. -/
noncomputable def basisKerAugmentationFreeGroup :
    Module.Basis ι (MonoidAlgebra R (FreeGroup ι)) (RingHom.ker (augmentation R (FreeGroup ι))) :=
  (Module.Basis.span linearIndependent_single_of_sub_one).map <| .ofEq _ _ <| by
    rw [TauCeti.MonoidAlgebra.ker_augmentation_eq_span_of_closure_eq_top R
        (FreeGroup.closure_range_of ι),
      ← Set.range_comp, Ideal.submodule_span_eq, Function.comp_def]

/-- The basis vector of the augmentation ideal of `R[F(ι)]` at a generator `s` is `s - 1`. -/
@[simp]
theorem coe_basisKerAugmentationFreeGroup (s : ι) :
    (basisKerAugmentationFreeGroup R ι s : MonoidAlgebra R (FreeGroup ι)) =
      single (FreeGroup.of s) 1 - 1 := by
  simp [basisKerAugmentationFreeGroup]

/-- **The coordinates of an element of the augmentation ideal are its Fox derivatives**: an
element `x` of augmentation zero is `∑ₛ (∂x/∂s) (s - 1)`. -/
@[simp]
theorem basisKerAugmentationFreeGroup_repr_apply
    (x : RingHom.ker (augmentation R (FreeGroup ι))) (t : ι) :
    (basisKerAugmentationFreeGroup R ι).repr x t = foxDerivative R t x := by
  classical
  conv_rhs => rw [← (basisKerAugmentationFreeGroup R ι).linearCombination_repr x]
  rw [Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum, map_sum]
  simp [Finsupp.single_apply, foxDerivative_mul_single_of_sub_one]

variable {R ι}

/-- Only finitely many Fox derivatives of `x` are nonzero, even when `ι` is infinite. -/
theorem hasFiniteSupport_foxDerivative (x : MonoidAlgebra R (FreeGroup ι)) :
    Function.HasFiniteSupport fun s ↦ foxDerivative R s x := by
  let y : RingHom.ker (augmentation R (FreeGroup ι)) :=
    ⟨x - algebraMap R _ (augmentation R (FreeGroup ι) x), by simp⟩
  refine ((basisKerAugmentationFreeGroup R ι).repr y).hasFiniteSupport.subset fun s hs ↦ ?_
  simpa [y, Algebra.algebraMap_eq_smul_one] using hs

/-- **The fundamental formula of Fox calculus**: `∑ᶠ s, (∂x/∂s) (s - 1) = x - ε(x)`, where `ε`
is the augmentation. This is the expansion of `x - ε(x)` in the basis
`MonoidAlgebra.basisKerAugmentationFreeGroup`. The sum has finite support by
`MonoidAlgebra.hasFiniteSupport_foxDerivative`; for a finite type of generators,
`finsum_eq_sum_of_fintype` gives the usual sum. -/
theorem finsum_foxDerivative_mul_sub_one (x : MonoidAlgebra R (FreeGroup ι)) :
    ∑ᶠ s, foxDerivative R s x * (single (FreeGroup.of s) 1 - 1) =
      x - algebraMap R _ (augmentation R (FreeGroup ι) x) := by
  let y : RingHom.ker (augmentation R (FreeGroup ι)) :=
    ⟨x - algebraMap R _ (augmentation R (FreeGroup ι) x), by simp⟩
  have h := congrArg Subtype.val ((basisKerAugmentationFreeGroup R ι).linearCombination_repr y)
  rw [Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum] at h
  rw [finsum_eq_sum_of_support_subset (s := ((basisKerAugmentationFreeGroup R ι).repr y).support)]
  · simpa [y, Algebra.algebraMap_eq_smul_one] using h
  · intro s hs
    simpa [y, Algebra.algebraMap_eq_smul_one] using left_ne_zero_of_mul (Function.mem_support.mp hs)

end MonoidAlgebra
