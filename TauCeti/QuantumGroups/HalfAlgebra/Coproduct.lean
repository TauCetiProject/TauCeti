/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
public import TauCeti.QuantumGroups.HalfAlgebra.Grading
public import TauCeti.RingTheory.GradedAlgebra.BraidedTensorProduct.Grading

import TauCeti.Algebra.FreeAlgebra
import TauCeti.LinearAlgebra.BilinearForm.TensorProduct
import TauCeti.RingTheory.GradedAlgebra.Generators

/-!
# Braided bialgebra structure on the half quantum algebra

For a matrix `χ : I → I → R` over a commutative semiring, assigning each generator `θᵢ` degree
`Finsupp.single i 1` in `I →₀ ℕ` yields the multiplicative character `halfChar c` for `c : I → R`
and the bicharacter `halfBichar χ : AddChar (I →₀ ℕ) (AddChar (I →₀ ℕ) R)`. Equipping
`T ⊗_χ T = BraidedTensorProduct R (freeGrading R I) (freeGrading R I) (halfBichar χ)` with the
braided tensor product multiplication, the assignment `θᵢ ↦ θᵢ ⊗ 1 + 1 ⊗ θᵢ` extends to a graded
algebra homomorphism `freeHalfDelta χ : T → T ⊗_χ T`.

This file establishes the braided coproduct, counit, and Lusztig's pairing identity on `T` and its
quotient `f`:

* `freeHalfDelta χ` is coassociative (`freeHalfDeltaGraded_coassoc`), has left and right counit
  `algebraMapInv` (`freeCounitLeft_comp_freeHalfDelta`, `freeCounitRight_comp_freeHalfDelta`),
  intertwines `Lᵢ` on the left tensor factor (`freeHalfDelta_freeRemove` for symmetric `χ`) and
  `Rᵢ` on the right (`freeHalfDelta_freeRemoveRight`), and satisfies Lusztig's pairing identity
  `B(x y, z) = (B ⊗ B)(x ⊗ y, r(z))` (`freePairing_mul_left_halfDelta`).
* Over a field `K` and symmetric `χ`, nondegeneracy of `halfPairingTensor χ hχ` implies
  `r(J) ⊆ J ⊗ T + T ⊗ J` (`freeHalfDelta_mem_radical_sup`), so `freeHalfDelta` descends to a
  graded algebra map `halfDelta χ hχ : f → f ⊗_χ f` satisfying coassociativity, counit identities,
  skew-derivative compatibility, and the pairing identity (`halfPairing_mul_left_halfDelta`).

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §1.2.
* I. Heckenberger, *Lusztig isomorphisms for Drinfel'd doubles of bosonizations of Nichols
  algebras of diagonal type*, J. Algebra 323 (2010), 2130–2182.
* S. Majid, *Foundations of Quantum Group Theory*, Cambridge University Press, 1995, §9.2.
-/

public section

noncomputable section

open DirectSum FreeAlgebra TensorProduct
open scoped DirectSum TensorProduct

namespace TauCeti

/-! ### Characters and bicharacters on multidegrees -/

section Bicharacter

variable {R I : Type*} [CommMonoid R]

/-- The additive character `β ↦ ∏ i, c i ^ β i` on multidegrees `I →₀ ℕ` attached to `c : I → R`. -/
def halfChar (c : I → R) : AddChar (I →₀ ℕ) R where
  toFun β := β.prod fun i n => c i ^ n
  map_zero_eq_one' := by simp
  map_add_eq_mul' _ _ := Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

theorem halfChar_apply (c : I → R) (β : I →₀ ℕ) :
    halfChar c β = β.prod fun i n => c i ^ n :=
  (rfl)

@[simp]
theorem halfChar_single (c : I → R) (i : I) :
    halfChar c (Finsupp.single i 1) = c i := by
  rw [halfChar_apply]
  simp

@[simp]
theorem halfChar_one : (halfChar (1 : I → R) : AddChar (I →₀ ℕ) R) = 1 := by
  ext β
  rw [halfChar_apply]
  simp

theorem halfChar_mul (c d : I → R) (β : I →₀ ℕ) :
    halfChar (c * d) β = halfChar c β * halfChar d β := by
  classical
  simp only [halfChar_apply, Pi.mul_apply, mul_pow]
  exact Finsupp.prod_mul

/-- The bicharacter on `I →₀ ℕ` attached to `χ : I → I → R`, sending `(α, β)` to
`∏ j, (∏ i, χ i j ^ α i) ^ β j`. On simple roots,
`halfBichar χ (single i 1) (single j 1) = χ i j`. -/
def halfBichar (χ : I → I → R) : AddChar (I →₀ ℕ) (AddChar (I →₀ ℕ) R) where
  toFun α := halfChar fun j => halfChar (fun i => χ i j) α
  map_zero_eq_one' := by
    ext β
    rw [one_apply, halfChar_apply]
    simp
  map_add_eq_mul' α₁ α₂ := by
    ext β
    rw [mul_apply]
    simpa only [halfChar_apply, AddChar.map_add_eq_mul, Pi.mul_apply] using
      (halfChar_mul (fun j => halfChar (fun i => χ i j) α₁)
        (fun j => halfChar (fun i => χ i j) α₂) β)

theorem halfBichar_apply (χ : I → I → R) (α β : I →₀ ℕ) :
    halfBichar χ α β = β.prod fun j n => (α.prod fun i m => χ i j ^ m) ^ n :=
  (rfl)

@[simp]
theorem halfBichar_single_left (χ : I → I → R) (i : I) (β : I →₀ ℕ) :
    halfBichar χ (Finsupp.single i 1) β = halfChar (χ i) β := by
  rw [halfBichar_apply, halfChar_apply]
  simp

@[simp]
theorem halfBichar_single_right (χ : I → I → R) (α : I →₀ ℕ) (j : I) :
    halfBichar χ α (Finsupp.single j 1) = halfChar (fun i => χ i j) α := by
  rw [halfBichar_apply, halfChar_apply]
  simp

theorem halfBichar_single_single (χ : I → I → R) (i j : I) :
    halfBichar χ (Finsupp.single i 1) (Finsupp.single j 1) = χ i j := by
  simp

/-- Transposing the matrix `χ` swaps the two multidegree arguments of `halfBichar`. -/
theorem halfBichar_transpose (χ : I → I → R) (α β : I →₀ ℕ) :
    halfBichar (fun i j => χ j i) α β = halfBichar χ β α := by
  classical
  induction α using Finsupp.induction with
  | zero => simp
  | single_add i n α hsupp hn ih =>
    rw [AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, mul_apply, ih]
    congr 1
    clear hsupp hn α ih
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finsupp.single_add, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, mul_apply, ih]
      congr 1
      simp only [halfBichar_single_left, halfBichar_single_right]

/-- A symmetric parameter matrix `χ` induces a symmetric bicharacter `halfBichar χ`. -/
theorem halfBichar_symm {χ : I → I → R} (hχ : ∀ i j, χ i j = χ j i) (α β : I →₀ ℕ) :
    halfBichar χ α β = halfBichar χ β α := by
  rw [← halfBichar_transpose, show (fun i j => χ j i) = χ from funext fun i => funext fun j =>
    (hχ i j).symm]

/-- Two matrices satisfying `χ i j * ψ i j = 1` induce mutually inverse bicharacters. -/
theorem halfBichar_mul_inv {χ ψ : I → I → R} (hχψ : ∀ i j, χ i j * ψ i j = 1) (α β : I →₀ ℕ) :
    halfBichar χ α β * halfBichar ψ α β = 1 := by
  classical
  induction α using Finsupp.induction with
  | zero => simp
  | single_add i n α hsupp hn ih =>
    rw [AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, mul_apply, mul_apply]
    calc
      halfBichar χ (Finsupp.single i n) β * halfBichar χ α β *
          (halfBichar ψ (Finsupp.single i n) β * halfBichar ψ α β)
        = (halfBichar χ (Finsupp.single i n) β * halfBichar ψ (Finsupp.single i n) β) *
            (halfBichar χ α β * halfBichar ψ α β) := by ac_rfl
      _ = (halfBichar χ (Finsupp.single i n) β * halfBichar ψ (Finsupp.single i n) β) * 1 := by
          rw [ih]
      _ = halfBichar χ (Finsupp.single i n) β * halfBichar ψ (Finsupp.single i n) β := mul_one _
      _ = 1 := by
        clear hsupp hn α ih
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Finsupp.single_add, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul,
            mul_apply, mul_apply]
          have h1 : halfBichar χ (Finsupp.single i 1) β * halfBichar ψ (Finsupp.single i 1) β =
              1 := by
            rw [halfBichar_single_left, halfBichar_single_left, ← halfChar_mul]
            have hmul : χ i * ψ i = 1 := funext fun j => hχψ i j
            simp [hmul]
          calc
            halfBichar χ (Finsupp.single i n) β * halfBichar χ (Finsupp.single i 1) β *
                (halfBichar ψ (Finsupp.single i n) β * halfBichar ψ (Finsupp.single i 1) β)
              = (halfBichar χ (Finsupp.single i n) β * halfBichar ψ (Finsupp.single i n) β) *
                  (halfBichar χ (Finsupp.single i 1) β * halfBichar ψ (Finsupp.single i 1) β) := by
                ac_rfl
            _ = 1 := by rw [ih, h1, mul_one]

/-- Paired matrices `χ` and `ψ` with `χ j i * ψ i j = 1` induce paired bicharacters
`halfBichar χ α β * halfBichar ψ β α = 1`. -/
theorem halfBichar_mul_swap_inv {χ ψ : I → I → R} (hχψ : ∀ i j, χ j i * ψ i j = 1)
    (α β : I →₀ ℕ) :
    halfBichar χ α β * halfBichar ψ β α = 1 := by
  rw [← halfBichar_transpose ψ α β]
  exact halfBichar_mul_inv (fun i j => hχψ j i) α β

/-- If `χ` is symmetric and `χ i j * ψ i j = 1` for all `i, j`, then `ψ` is also symmetric. -/
theorem halfBichar_inv_symm {χ ψ : I → I → R} (hχ : ∀ i j, χ i j = χ j i)
    (hχψ : ∀ i j, χ i j * ψ i j = 1) (i j : I) : ψ i j = ψ j i := by
  calc
    ψ i j = ψ i j * (χ j i * ψ j i) := by rw [hχψ j i, mul_one]
    _ = (χ i j * ψ i j) * ψ j i := by rw [hχ i j]; ac_rfl
    _ = ψ j i := by rw [hχψ i j, one_mul]

end Bicharacter

/-! ### Braided coproduct on the free algebra -/

section FreeCoproduct

variable {R I : Type*} [CommSemiring R] [DecidableEq I]

/-- Diagonal scaling `freeHalfScale c` on `FreeAlgebra R I` as a graded algebra homomorphism. -/
def freeHalfScaleGraded (c : I → R) : freeGrading R I →ₐᵍ[R] freeGrading R I where
  toAlgHom := freeHalfScale c
  map_mem {_ _} hx := freeHalfScale_mem_freeGrading c hx

@[simp]
theorem freeHalfScaleGraded_toAlgHom (c : I → R) :
    (freeHalfScaleGraded c : freeGrading R I →ₐᵍ[R] freeGrading R I).toAlgHom = freeHalfScale c :=
  (rfl)

@[simp]
theorem freeHalfScaleGraded_apply (c : I → R) (x : FreeAlgebra R I) :
    freeHalfScaleGraded c x = freeHalfScale c x :=
  (rfl)

/-- The braided coproduct `r : T →ₐ[R] T ⊗_χ T` on the free algebra, characterized by
`r(θᵢ) = θᵢ ⊗ₜ 1 + 1 ⊗ₜ θᵢ`. -/
def freeHalfDelta (χ : I → I → R) :
    FreeAlgebra R I →ₐ[R]
      BraidedTensorProduct R (freeGrading R I) (freeGrading R I) (halfBichar χ) :=
  FreeAlgebra.lift R fun i =>
    BraidedTensorProduct.tmul (freeGrading R I) (freeGrading R I) (halfBichar χ)
      (FreeAlgebra.ι R i) 1 +
    BraidedTensorProduct.tmul (freeGrading R I) (freeGrading R I) (halfBichar χ)
      1 (FreeAlgebra.ι R i)

@[simp]
theorem freeHalfDelta_ι (χ : I → I → R) (i : I) :
    freeHalfDelta χ (ι R i) =
      BraidedTensorProduct.tmul (freeGrading R I) (freeGrading R I) (halfBichar χ) (ι R i) 1 +
      BraidedTensorProduct.tmul (freeGrading R I) (freeGrading R I) (halfBichar χ) 1 (ι R i) :=
  FreeAlgebra.lift_ι_apply _ _

theorem freeHalfDelta_mem_grading (χ : I → I → R) {β : I →₀ ℕ} {x : FreeAlgebra R I}
    (hx : x ∈ freeGrading R I β) :
    freeHalfDelta χ x ∈
      BraidedTensorProduct.grading (freeGrading R I) (freeGrading R I) (halfBichar χ) β := by
  rw [freeGrading_def] at hx
  refine TauCeti.GradedAlgebra.map_mem_of_mem_wordSpan (freeHalfDelta χ)
    (AddMonoidHom.id (I →₀ ℕ)) (fun i => ?_) hx
  rw [AddMonoidHom.id_apply, freeHalfDelta_ι]
  refine add_mem ?_ ?_
  · simpa only [add_zero] using
      BraidedTensorProduct.tmul_mem_grading (freeGrading R I) (freeGrading R I) (halfBichar χ)
        (ι_mem_freeGrading i) (SetLike.one_mem_graded (freeGrading R I))
  · simpa only [zero_add] using
      BraidedTensorProduct.tmul_mem_grading (freeGrading R I) (freeGrading R I) (halfBichar χ)
        (SetLike.one_mem_graded (freeGrading R I)) (ι_mem_freeGrading i)

/-- The braided coproduct `freeHalfDelta χ` as a graded algebra homomorphism. -/
def freeHalfDeltaGraded (χ : I → I → R) :
    freeGrading R I →ₐᵍ[R]
      BraidedTensorProduct.grading (freeGrading R I) (freeGrading R I) (halfBichar χ) where
  toAlgHom := freeHalfDelta χ
  map_mem {_ _} hx := freeHalfDelta_mem_grading χ hx

@[simp]
theorem freeHalfDeltaGraded_toAlgHom (χ : I → I → R) :
    (freeHalfDeltaGraded χ).toAlgHom = freeHalfDelta χ :=
  (rfl)

@[simp]
theorem freeHalfDeltaGraded_apply (χ : I → I → R) (x : FreeAlgebra R I) :
    freeHalfDeltaGraded χ x = freeHalfDelta χ x :=
  (rfl)

/-- **Braided coassociativity on the free algebra**:
`(assoc ∘ (r ⊗ id) ∘ r) = (id ⊗ r) ∘ r`. -/
theorem freeHalfDeltaGraded_coassoc (χ : I → I → R) :
    (BraidedTensorProduct.assocGraded (freeGrading R I) (freeGrading R I) (freeGrading R I)
        (halfBichar χ)).comp
      ((BraidedTensorProduct.mapGraded (halfBichar χ) (freeHalfDeltaGraded χ)
        (.id R (freeGrading R I))).comp (freeHalfDeltaGraded χ)) =
    (BraidedTensorProduct.mapGraded (halfBichar χ) (.id R (freeGrading R I))
      (freeHalfDeltaGraded χ)).comp (freeHalfDeltaGraded χ) := by
  apply GradedAlgHom.coe_toAlgHom_injective
  ext i
  simp [map_add, add_assoc]

/-- Algebra-homomorphism form of braided coassociativity on the free algebra. -/
theorem freeHalfDelta_coassoc (χ : I → I → R) (x : FreeAlgebra R I) :
    BraidedTensorProduct.assocGraded (freeGrading R I) (freeGrading R I) (freeGrading R I)
        (halfBichar χ)
      (BraidedTensorProduct.mapGraded (halfBichar χ) (freeHalfDeltaGraded χ)
        (.id R (freeGrading R I)) (freeHalfDelta χ x)) =
    BraidedTensorProduct.mapGraded (halfBichar χ) (.id R (freeGrading R I))
      (freeHalfDeltaGraded χ) (freeHalfDelta χ x) :=
  DFunLike.congr_fun (freeHalfDeltaGraded_coassoc χ) x

/-- The left counit evaluation `ε ⊗ id : T ⊗_χ T →ₐ[R] T`, sending `a ⊗ₜ b ↦ ε(a) • b`. -/
def freeCounitLeft (χ : I → I → R) :
    BraidedTensorProduct R (freeGrading R I) (freeGrading R I) (halfBichar χ) →ₐ[R]
      FreeAlgebra R I :=
  BraidedTensorProduct.lift (freeGrading R I) (freeGrading R I) (halfBichar χ)
    ((Algebra.ofId R (FreeAlgebra R I)).comp FreeAlgebra.algebraMapInv)
    (AlgHom.id R (FreeAlgebra R I))
    fun i j a ha b _ => by
      by_cases hi : i = 0
      · subst hi
        simp [Algebra.commutes]
      · simp [algebraMapInv_eq_zero_of_mem_freeGrading hi ha]

/-- The right counit evaluation `id ⊗ ε : T ⊗_χ T →ₐ[R] T`, sending `a ⊗ₜ b ↦ ε(b) • a`. -/
def freeCounitRight (χ : I → I → R) :
    BraidedTensorProduct R (freeGrading R I) (freeGrading R I) (halfBichar χ) →ₐ[R]
      FreeAlgebra R I :=
  BraidedTensorProduct.lift (freeGrading R I) (freeGrading R I) (halfBichar χ)
    (AlgHom.id R (FreeAlgebra R I))
    ((Algebra.ofId R (FreeAlgebra R I)).comp FreeAlgebra.algebraMapInv)
    fun i j _ _ b hb => by
      by_cases hj : j = 0
      · subst hj
        simp [Algebra.commutes]
      · simp [algebraMapInv_eq_zero_of_mem_freeGrading hj hb]

@[simp]
theorem freeCounitLeft_tmul (χ : I → I → R) (a b : FreeAlgebra R I) :
    freeCounitLeft χ
      (BraidedTensorProduct.tmul (freeGrading R I) (freeGrading R I) (halfBichar χ) a b) =
      (algebraMapInv a : R) • b := by
  simp [freeCounitLeft, Algebra.algebraMap_eq_smul_one]

@[simp]
theorem freeCounitRight_tmul (χ : I → I → R) (a b : FreeAlgebra R I) :
    freeCounitRight χ
      (BraidedTensorProduct.tmul (freeGrading R I) (freeGrading R I) (halfBichar χ) a b) =
      (algebraMapInv b : R) • a := by
  simp [freeCounitRight, Algebra.algebraMap_eq_smul_one]

/-- Left counit identity on `FreeAlgebra`: `(ε ⊗ id) ∘ r = id`. -/
@[simp]
theorem freeCounitLeft_comp_freeHalfDelta (χ : I → I → R) :
    (freeCounitLeft χ).comp (freeHalfDelta χ) = AlgHom.id R (FreeAlgebra R I) := by
  ext i
  simp [algebraMapInv_ι]

/-- Right counit identity on `FreeAlgebra`: `(id ⊗ ε) ∘ r = id`. -/
@[simp]
theorem freeCounitRight_comp_freeHalfDelta (χ : I → I → R) :
    (freeCounitRight χ).comp (freeHalfDelta χ) = AlgHom.id R (FreeAlgebra R I) := by
  ext i
  simp [algebraMapInv_ι]

@[simp]
theorem freeCounitLeft_freeHalfDelta (χ : I → I → R) (x : FreeAlgebra R I) :
    freeCounitLeft χ (freeHalfDelta χ x) = x :=
  AlgHom.congr_fun (freeCounitLeft_comp_freeHalfDelta χ) x

@[simp]
theorem freeCounitRight_freeHalfDelta (χ : I → I → R) (x : FreeAlgebra R I) :
    freeCounitRight χ (freeHalfDelta χ x) = x :=
  AlgHom.congr_fun (freeCounitRight_comp_freeHalfDelta χ) x

/-- The braided coproduct intertwines diagonal scalings on both tensor factors. -/
theorem freeHalfDelta_freeHalfScale (χ : I → I → R) (c : I → R) (x : FreeAlgebra R I) :
    freeHalfDelta χ (freeHalfScale c x) =
      BraidedTensorProduct.mapGraded (halfBichar χ)
        (freeHalfScaleGraded c) (freeHalfScaleGraded c) (freeHalfDelta χ x) := by
  have h : (freeHalfDelta χ).comp (freeHalfScale c) =
      ((BraidedTensorProduct.mapGraded (halfBichar χ)
        (freeHalfScaleGraded c) (freeHalfScaleGraded c)).toAlgHom).comp (freeHalfDelta χ) := by
    ext i
    simp [map_add, BraidedTensorProduct.smul_tmul, BraidedTensorProduct.tmul_smul]
  exact AlgHom.congr_fun h x

section SkewDerivativeCompat

private def freeRemoveTensor (χ : I → I → R) (k : I) :
    BraidedTensorProduct R (freeGrading R I) (freeGrading R I) (halfBichar χ) →ₗ[R]
      BraidedTensorProduct R (freeGrading R I) (freeGrading R I) (halfBichar χ) :=
  (BraidedTensorProduct.ofLinearEquiv (freeGrading R I) (freeGrading R I)
      (halfBichar χ)).toLinearMap ∘ₗ
    (freeRemove χ k).toLinearMap.rTensor (FreeAlgebra R I) ∘ₗ
    (BraidedTensorProduct.ofLinearEquiv (freeGrading R I) (freeGrading R I)
      (halfBichar χ)).symm.toLinearMap

private theorem freeRemoveTensor_eq (χ : I → I → R) (k : I)
    (u : BraidedTensorProduct R (freeGrading R I) (freeGrading R I) (halfBichar χ)) :
    BraidedTensorProduct.ofLinearEquiv (freeGrading R I) (freeGrading R I) (halfBichar χ)
        ((freeRemove χ k).toLinearMap.rTensor (FreeAlgebra R I) u.toTensorProduct) =
      freeRemoveTensor χ k u := by
  simp [freeRemoveTensor]

@[simp]
private theorem freeRemoveTensor_tmul (χ : I → I → R) (k : I) (a b : FreeAlgebra R I) :
    freeRemoveTensor χ k
      (BraidedTensorProduct.tmul (freeGrading R I) (freeGrading R I) (halfBichar χ) a b) =
      BraidedTensorProduct.tmul (freeGrading R I) (freeGrading R I) (halfBichar χ)
        (freeRemove χ k a) b := by
  simp [freeRemoveTensor]

private theorem freeRemoveTensor_mul {χ : I → I → R} (hχ : ∀ i j, χ i j = χ j i) (k : I)
    (u v : BraidedTensorProduct R (freeGrading R I) (freeGrading R I) (halfBichar χ)) :
    freeRemoveTensor χ k (u * v) =
      freeRemoveTensor χ k u * v +
        BraidedTensorProduct.mapGraded (halfBichar χ)
          (freeHalfScaleGraded (χ k)) (freeHalfScaleGraded (χ k)) u *
        freeRemoveTensor χ k v := by
  induction u using BraidedTensorProduct.inductionOn with
  | add u₁ u₂ h₁ h₂ => simp only [add_mul, map_add, h₁, h₂]; abel
  | tmul a₁ b₁ =>
    induction a₁ using DirectSum.Decomposition.inductionOn (freeGrading R I) with
    | zero => simp
    | add x y hx hy => simp only [BraidedTensorProduct.add_tmul, add_mul, map_add, hx, hy]; abel
    | @homogeneous α₁ a₁ =>
      induction b₁ using DirectSum.Decomposition.inductionOn (freeGrading R I) with
      | zero => simp
      | add x y hx hy =>
        simp only [BraidedTensorProduct.tmul_add, add_mul, map_add, hx, hy]; abel
      | @homogeneous β₁ b₁ =>
        induction v using BraidedTensorProduct.inductionOn with
        | add v₁ v₂ h₁ h₂ => simp only [mul_add, map_add, h₁, h₂]; abel
        | tmul a₂ b₂ =>
          induction a₂ using DirectSum.Decomposition.inductionOn (freeGrading R I) with
          | zero => simp
          | add x y hx hy =>
            simp only [BraidedTensorProduct.add_tmul, mul_add, map_add, hx, hy]; abel
          | @homogeneous α₂ a₂ =>
            induction b₂ using DirectSum.Decomposition.inductionOn (freeGrading R I) with
            | zero => simp
            | add x y hx hy =>
              simp only [BraidedTensorProduct.tmul_add, mul_add, map_add, hx, hy]; abel
            | @homogeneous β₂ b₂ =>
              rw [BraidedTensorProduct.tmul_coe_mul_coe_tmul, map_smul, freeRemoveTensor_tmul,
                SigmaDerivation.leibniz,
                add_comm (freeHalfScale (χ k) ↑a₁ * freeRemove χ k ↑a₂),
                BraidedTensorProduct.add_tmul, smul_add, freeRemoveTensor_tmul,
                BraidedTensorProduct.tmul_coe_mul_coe_tmul,
                BraidedTensorProduct.mapGraded_tmul, freeHalfScaleGraded_apply,
                freeHalfScaleGraded_apply, freeRemoveTensor_tmul,
                freeHalfScale_of_mem_freeGrading (χ k) b₁.property, ← halfChar_apply,
                BraidedTensorProduct.tmul_smul, smul_mul_assoc]
              congr 1
              by_cases hk : α₂ k = 0
              · simp [freeRemove_eq_zero_of_apply_eq_zero χ hk a₂.property]
              · have ha₂' := freeRemove_mem_freeGrading_sub χ hk a₂.property
                rw [BraidedTensorProduct.tmul_mul_tmul_of_mem _ _ _ _ b₁.property ha₂' _,
                  smul_smul]
                congr 2
                have hadd : Finsupp.single k 1 + (α₂ - Finsupp.single k 1) = α₂ := by
                  ext j
                  by_cases hj : j = k
                  · subst hj
                    have hpos : 0 < α₂ j := Nat.pos_of_ne_zero hk
                    simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
                    omega
                  · simp [Finsupp.single_eq_of_ne hj]
                symm
                calc
                  halfChar (χ k) β₁ * halfBichar χ β₁ (α₂ - Finsupp.single k 1)
                    = halfBichar χ β₁ (Finsupp.single k 1) *
                        halfBichar χ β₁ (α₂ - Finsupp.single k 1) := by
                        rw [halfBichar_single_right]
                        exact congrArg (· * _) (congrArg (fun c => halfChar c β₁)
                          (funext fun j => hχ k j))
                  _ = halfBichar χ β₁ (Finsupp.single k 1 + (α₂ - Finsupp.single k 1)) := by
                        rw [← AddChar.map_add_eq_mul]
                  _ = halfBichar χ β₁ α₂ := by rw [hadd]

/-- The left skew derivative `Lₖ` intertwines `freeHalfDelta` on the first tensor factor:
`(Lₖ ⊗ id) (r x) = r (Lₖ x)` whenever `χ` is symmetric. -/
theorem freeHalfDelta_freeRemove {χ : I → I → R} (hχ : ∀ i j, χ i j = χ j i) (k : I)
    (x : FreeAlgebra R I) :
    BraidedTensorProduct.ofLinearEquiv (freeGrading R I) (freeGrading R I) (halfBichar χ)
        ((freeRemove χ k).toLinearMap.rTensor (FreeAlgebra R I)
          (freeHalfDelta χ x).toTensorProduct) =
      freeHalfDelta χ (freeRemove χ k x) := by
  rw [freeRemoveTensor_eq]
  induction x using FreeAlgebra.induction with
  | grade0 r => simp [BraidedTensorProduct.algebraMap_def]
  | grade1 j =>
    rw [freeHalfDelta_ι, map_add, freeRemoveTensor_tmul, freeRemoveTensor_tmul, freeRemove_ι]
    split_ifs <;> simp
  | mul x y hx hy =>
    rw [map_mul, freeRemoveTensor_mul hχ k, hx, hy, ← freeHalfDelta_freeHalfScale,
      SigmaDerivation.leibniz, map_add, map_mul, map_mul, add_comm]
  | add x y hx hy => simp [hx, hy]

private def freeRemoveRightTensor (χ : I → I → R) (k : I) :
    BraidedTensorProduct R (freeGrading R I) (freeGrading R I) (halfBichar χ) →ₗ[R]
      BraidedTensorProduct R (freeGrading R I) (freeGrading R I) (halfBichar χ) :=
  (BraidedTensorProduct.ofLinearEquiv (freeGrading R I) (freeGrading R I)
      (halfBichar χ)).toLinearMap ∘ₗ
    (freeRemoveRight χ k).lTensor (FreeAlgebra R I) ∘ₗ
    (BraidedTensorProduct.ofLinearEquiv (freeGrading R I) (freeGrading R I)
      (halfBichar χ)).symm.toLinearMap

private theorem freeRemoveRightTensor_eq (χ : I → I → R) (k : I)
    (u : BraidedTensorProduct R (freeGrading R I) (freeGrading R I) (halfBichar χ)) :
    BraidedTensorProduct.ofLinearEquiv (freeGrading R I) (freeGrading R I) (halfBichar χ)
        ((freeRemoveRight χ k).lTensor (FreeAlgebra R I) u.toTensorProduct) =
      freeRemoveRightTensor χ k u := by
  simp [freeRemoveRightTensor]

@[simp]
private theorem freeRemoveRightTensor_tmul (χ : I → I → R) (k : I) (a b : FreeAlgebra R I) :
    freeRemoveRightTensor χ k
      (BraidedTensorProduct.tmul (freeGrading R I) (freeGrading R I) (halfBichar χ) a b) =
      BraidedTensorProduct.tmul (freeGrading R I) (freeGrading R I) (halfBichar χ)
        a (freeRemoveRight χ k b) := by
  simp [freeRemoveRightTensor]

private theorem freeRemoveRightTensor_mul (χ : I → I → R) (k : I)
    (u v : BraidedTensorProduct R (freeGrading R I) (freeGrading R I) (halfBichar χ)) :
    freeRemoveRightTensor χ k (u * v) =
      u * freeRemoveRightTensor χ k v +
        freeRemoveRightTensor χ k u *
          BraidedTensorProduct.mapGraded (halfBichar χ)
            (freeHalfScaleGraded (χ k)) (freeHalfScaleGraded (χ k)) v := by
  induction u using BraidedTensorProduct.inductionOn with
  | add u₁ u₂ h₁ h₂ => simp only [add_mul, map_add, h₁, h₂]; abel
  | tmul a₁ b₁ =>
    induction a₁ using DirectSum.Decomposition.inductionOn (freeGrading R I) with
    | zero => simp
    | add x y hx hy => simp only [BraidedTensorProduct.add_tmul, add_mul, map_add, hx, hy]; abel
    | @homogeneous α₁ a₁ =>
      induction b₁ using DirectSum.Decomposition.inductionOn (freeGrading R I) with
      | zero => simp
      | add x y hx hy =>
        simp only [BraidedTensorProduct.tmul_add, add_mul, map_add, hx, hy]; abel
      | @homogeneous β₁ b₁ =>
        induction v using BraidedTensorProduct.inductionOn with
        | add v₁ v₂ h₁ h₂ => simp only [mul_add, map_add, h₁, h₂]; abel
        | tmul a₂ b₂ =>
          induction a₂ using DirectSum.Decomposition.inductionOn (freeGrading R I) with
          | zero => simp
          | add x y hx hy =>
            simp only [BraidedTensorProduct.add_tmul, mul_add, map_add, hx, hy]; abel
          | @homogeneous α₂ a₂ =>
            induction b₂ using DirectSum.Decomposition.inductionOn (freeGrading R I) with
            | zero => simp
            | add x y hx hy =>
              simp only [BraidedTensorProduct.tmul_add, mul_add, map_add, hx, hy]; abel
            | @homogeneous β₂ b₂ =>
              rw [BraidedTensorProduct.tmul_coe_mul_coe_tmul, map_smul,
                freeRemoveRightTensor_tmul, freeRemoveRight_mul, BraidedTensorProduct.tmul_add,
                smul_add, freeRemoveRightTensor_tmul,
                BraidedTensorProduct.tmul_coe_mul_coe_tmul,
                BraidedTensorProduct.mapGraded_tmul, freeHalfScaleGraded_apply,
                freeHalfScaleGraded_apply, freeRemoveRightTensor_tmul,
                freeHalfScale_of_mem_freeGrading (χ k) a₂.property, ← halfChar_apply,
                BraidedTensorProduct.smul_tmul, mul_smul_comm]
              congr 1
              by_cases hk : β₁ k = 0
              · simp [freeRemoveRight_eq_zero_of_apply_eq_zero χ hk b₁.property]
              · have hb₁' := freeRemoveRight_mem_freeGrading_sub χ hk b₁.property
                rw [BraidedTensorProduct.tmul_mul_tmul_of_mem _ _ _ _ hb₁' a₂.property _,
                  smul_smul]
                congr 2
                have hadd : Finsupp.single k 1 + (β₁ - Finsupp.single k 1) = β₁ := by
                  ext j
                  by_cases hj : j = k
                  · subst hj
                    have hpos : 0 < β₁ j := Nat.pos_of_ne_zero hk
                    simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
                    omega
                  · simp [Finsupp.single_eq_of_ne hj]
                symm
                calc
                  halfChar (χ k) α₂ * halfBichar χ (β₁ - Finsupp.single k 1) α₂
                    = halfBichar χ (Finsupp.single k 1) α₂ *
                        halfBichar χ (β₁ - Finsupp.single k 1) α₂ := by
                        rw [halfBichar_single_left]
                  _ = halfBichar χ (Finsupp.single k 1 + (β₁ - Finsupp.single k 1)) α₂ := by
                        rw [← mul_apply, ← AddChar.map_add_eq_mul]
                  _ = halfBichar χ β₁ α₂ := by rw [hadd]

/-- The right skew derivative `Rₖ` intertwines `freeHalfDelta` on the second tensor factor:
`(id ⊗ Rₖ) (r x) = r (Rₖ x)`. -/
theorem freeHalfDelta_freeRemoveRight (χ : I → I → R) (k : I) (x : FreeAlgebra R I) :
    BraidedTensorProduct.ofLinearEquiv (freeGrading R I) (freeGrading R I) (halfBichar χ)
        ((freeRemoveRight χ k).lTensor (FreeAlgebra R I) (freeHalfDelta χ x).toTensorProduct) =
      freeHalfDelta χ (freeRemoveRight χ k x) := by
  rw [freeRemoveRightTensor_eq]
  induction x using FreeAlgebra.induction with
  | grade0 r => simp [BraidedTensorProduct.algebraMap_def]
  | grade1 j =>
    rw [freeHalfDelta_ι, map_add, freeRemoveRightTensor_tmul, freeRemoveRightTensor_tmul,
      freeRemoveRight_ι]
    split_ifs <;> simp
  | mul x y hx hy =>
    rw [map_mul, freeRemoveRightTensor_mul χ k, hx, hy, ← freeHalfDelta_freeHalfScale,
      freeRemoveRight_mul, map_add, map_mul, map_mul]
  | add x y hx hy => simp [hx, hy]

end SkewDerivativeCompat

end FreeCoproduct

/-! ### Tensor product pairing and Lusztig's coproduct-pairing identity -/

section FreePairingTensor

variable {R I : Type*} [CommSemiring R] [DecidableEq I]

/-- The tensor product bilinear form `B ⊗ B` on `T ⊗_χ T`. -/
def freePairingTensor (χ : I → I → R) :
    LinearMap.BilinForm R
      (BraidedTensorProduct R (freeGrading R I) (freeGrading R I) (halfBichar χ)) :=
  ((freePairing χ).tmul (freePairing χ)).compl₁₂
    (BraidedTensorProduct.ofLinearEquiv (freeGrading R I) (freeGrading R I)
      (halfBichar χ)).symm.toLinearMap
    (BraidedTensorProduct.ofLinearEquiv (freeGrading R I) (freeGrading R I)
      (halfBichar χ)).symm.toLinearMap

@[simp]
theorem freePairingTensor_tmul (χ : I → I → R) (x₁ y₁ x₂ y₂ : FreeAlgebra R I) :
    freePairingTensor χ
        (BraidedTensorProduct.tmul (freeGrading R I) (freeGrading R I) (halfBichar χ) x₁ y₁)
        (BraidedTensorProduct.tmul (freeGrading R I) (freeGrading R I) (halfBichar χ) x₂ y₂) =
      freePairing χ x₁ x₂ * freePairing χ y₁ y₂ := by
  simp [freePairingTensor, LinearMap.BilinForm.tensorDistrib_tmul, mul_comm]

theorem isSymm_freePairingTensor {χ : I → I → R} (hχ : ∀ i j, χ i j = χ j i) :
    (freePairingTensor χ).IsSymm := by
  refine ⟨fun u v => ?_⟩
  induction u using BraidedTensorProduct.inductionOn with
  | add u₁ u₂ h₁ h₂ => simp [h₁, h₂]
  | tmul x₁ y₁ =>
    induction v using BraidedTensorProduct.inductionOn with
    | add v₁ v₂ h₁ h₂ => simp [h₁, h₂]
    | tmul x₂ y₂ =>
      simp only [freePairingTensor_tmul]
      rw [(isSymm_freePairing χ hχ).eq x₁ x₂, (isSymm_freePairing χ hχ).eq y₁ y₂]

private theorem freePairingTensor_one_tmul (χ : I → I → R) (y : FreeAlgebra R I)
    (w : BraidedTensorProduct R (freeGrading R I) (freeGrading R I) (halfBichar χ)) :
    freePairingTensor χ
        (BraidedTensorProduct.tmul (freeGrading R I) (freeGrading R I) (halfBichar χ) 1 y) w =
      freePairing χ y (freeCounitLeft χ w) := by
  induction w using BraidedTensorProduct.inductionOn with
  | tmul a b => simp [freePairingTensor_tmul]
  | add w₁ w₂ h₁ h₂ => simp [h₁, h₂]

private theorem freePairingTensor_ι_mul_tmul (χ : I → I → R) (i : I) (u y : FreeAlgebra R I)
    (w : BraidedTensorProduct R (freeGrading R I) (freeGrading R I) (halfBichar χ)) :
    freePairingTensor χ
        (BraidedTensorProduct.tmul (freeGrading R I) (freeGrading R I) (halfBichar χ)
          (ι R i * u) y) w =
      freePairingTensor χ
        (BraidedTensorProduct.tmul (freeGrading R I) (freeGrading R I) (halfBichar χ) u y)
        (BraidedTensorProduct.ofLinearEquiv (freeGrading R I) (freeGrading R I) (halfBichar χ)
          ((freeRemove χ i).toLinearMap.rTensor (FreeAlgebra R I) w.toTensorProduct)) := by
  induction w using BraidedTensorProduct.inductionOn with
  | tmul a b =>
    simp [freePairingTensor_tmul]
  | add w₁ w₂ h₁ h₂ => simp [h₁, h₂]

/-- **Lusztig's coproduct-pairing identity on `FreeAlgebra`**:
`B(x y, z) = (B ⊗ B)(x ⊗ₜ y, r(z))` when `χ` is symmetric. -/
theorem freePairing_mul_left_halfDelta {χ : I → I → R} (hχ : ∀ i j, χ i j = χ j i)
    (x y z : FreeAlgebra R I) :
    freePairing χ (x * y) z =
      freePairingTensor χ
        (BraidedTensorProduct.tmul (freeGrading R I) (freeGrading R I) (halfBichar χ) x y)
        (freeHalfDelta χ z) := by
  induction x using FreeAlgebra.induction_ι_mul generalizing y z with
  | one =>
    rw [one_mul, freePairingTensor_one_tmul, freeCounitLeft_freeHalfDelta]
  | smul r a ha =>
    simp only [smul_mul_assoc, map_smul, LinearMap.smul_apply, BraidedTensorProduct.smul_tmul, ha]
  | add a b ha hb =>
    simp only [add_mul, map_add, LinearMap.add_apply, BraidedTensorProduct.add_tmul, ha, hb]
  | ι_mul i a ha =>
    rw [mul_assoc, freePairing_ι_mul_left, ha, freePairingTensor_ι_mul_tmul,
      freeHalfDelta_freeRemove hχ]

end FreePairingTensor

/-! ### Descent of the braided coproduct to `Half` -/

section HalfCoproduct

variable {K I : Type*} [Field K] [DecidableEq I]
  (χ : I → I → K) (hχ : ∀ i j, χ i j = χ j i)

/-- The tensor product bilinear form `halfPairing χ hχ ⊗ halfPairing χ hχ` on `f ⊗_χ f`. -/
def halfPairingTensor :
    LinearMap.BilinForm K
      (BraidedTensorProduct K (halfGrading χ hχ) (halfGrading χ hχ) (halfBichar χ)) :=
  ((halfPairing χ hχ).tmul (halfPairing χ hχ)).compl₁₂
    (BraidedTensorProduct.ofLinearEquiv (halfGrading χ hχ) (halfGrading χ hχ)
      (halfBichar χ)).symm.toLinearMap
    (BraidedTensorProduct.ofLinearEquiv (halfGrading χ hχ) (halfGrading χ hχ)
      (halfBichar χ)).symm.toLinearMap

@[simp]
theorem halfPairingTensor_tmul (x₁ y₁ x₂ y₂ : Half χ hχ) :
    halfPairingTensor χ hχ
        (BraidedTensorProduct.tmul (halfGrading χ hχ) (halfGrading χ hχ) (halfBichar χ) x₁ y₁)
        (BraidedTensorProduct.tmul (halfGrading χ hχ) (halfGrading χ hχ) (halfBichar χ) x₂ y₂) =
      halfPairing χ hχ x₁ x₂ * halfPairing χ hχ y₁ y₂ := by
  simp [halfPairingTensor, LinearMap.BilinForm.tensorDistrib_tmul, mul_comm]

theorem isSymm_halfPairingTensor : (halfPairingTensor χ hχ).IsSymm := by
  refine ⟨fun u v => ?_⟩
  induction u using BraidedTensorProduct.inductionOn with
  | add u₁ u₂ h₁ h₂ => simp [h₁, h₂]
  | tmul x₁ y₁ =>
    induction v using BraidedTensorProduct.inductionOn with
    | add v₁ v₂ h₁ h₂ => simp [h₁, h₂]
    | tmul x₂ y₂ =>
      simp only [halfPairingTensor_tmul]
      rw [(isSymm_halfPairing χ hχ).eq x₁ x₂, (isSymm_halfPairing χ hχ).eq y₁ y₂]

theorem halfPairingTensor_nondegenerate : (halfPairingTensor χ hχ).Nondegenerate := by
  have hraw := (halfPairing_nondegenerate χ hχ).tmul_of_field (halfPairing_nondegenerate χ hχ)
  let e := BraidedTensorProduct.ofLinearEquiv (halfGrading χ hχ) (halfGrading χ hχ)
    (halfBichar χ)
  have hcongr : halfPairingTensor χ hχ =
      LinearMap.BilinForm.congr e ((halfPairing χ hχ).tmul (halfPairing χ hχ)) := by
    ext u v
    simp [halfPairingTensor, LinearMap.BilinForm.congr_apply, e]
  rw [hcongr]
  exact LinearMap.BilinForm.Nondegenerate.congr e hraw

theorem halfPairingTensor_separatingLeft : (halfPairingTensor χ hχ).SeparatingLeft :=
  (halfPairingTensor_nondegenerate χ hχ).1

@[simp]
theorem halfPairingTensor_mapGraded
    (u v : BraidedTensorProduct K (freeGrading K I) (freeGrading K I) (halfBichar χ)) :
    halfPairingTensor χ hχ
        (BraidedTensorProduct.mapGraded (halfBichar χ)
          (halfMkGraded χ hχ) (halfMkGraded χ hχ) u)
        (BraidedTensorProduct.mapGraded (halfBichar χ)
          (halfMkGraded χ hχ) (halfMkGraded χ hχ) v) =
      freePairingTensor χ u v := by
  induction u using BraidedTensorProduct.inductionOn with
  | add u₁ u₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply]; rw [h₁, h₂]
  | tmul a₁ b₁ =>
    induction v using BraidedTensorProduct.inductionOn with
    | add v₁ v₂ h₁ h₂ => simp only [map_add]; rw [h₁, h₂]
    | tmul a₂ b₂ =>
      simp [BraidedTensorProduct.mapGraded_tmul, halfMkGraded_apply, halfPairing_halfMk]

/-- The braided coproduct annihilates the radical modulo `f ⊗_χ f`:
`r(z) ∈ ker (halfMk ⊗ halfMk)` whenever `z ∈ halfRadical χ`. -/
theorem freeHalfDelta_mem_ker_mapGraded {z : FreeAlgebra K I} (hz : z ∈ halfRadical χ) :
    BraidedTensorProduct.mapGraded (halfBichar χ) (halfMkGraded χ hχ) (halfMkGraded χ hχ)
        (freeHalfDelta χ z) = 0 := by
  refine halfPairingTensor_separatingLeft χ hχ _ fun w => ?_
  rw [(isSymm_halfPairingTensor χ hχ).eq]
  induction w using BraidedTensorProduct.inductionOn with
  | add w₁ w₂ h₁ h₂ => simp [h₁, h₂]
  | tmul a b =>
    obtain ⟨a₀, rfl⟩ := halfMk_surjective χ hχ a
    obtain ⟨b₀, rfl⟩ := halfMk_surjective χ hχ b
    rw [← halfMkGraded_apply χ hχ a₀, ← halfMkGraded_apply χ hχ b₀,
      ← BraidedTensorProduct.mapGraded_tmul (halfBichar χ), halfPairingTensor_mapGraded,
      ← freePairing_mul_left_halfDelta hχ]
    exact (mem_halfRadical_iff_right hχ).mp hz (a₀ * b₀)

include hχ in
/-- `freeHalfDelta χ` maps the radical `J` into `J ⊗ T + T ⊗ J`. -/
theorem freeHalfDelta_mem_radical_sup {z : FreeAlgebra K I} (hz : z ∈ halfRadical χ) :
    freeHalfDelta χ z ∈
      Submodule.map₂ (BraidedTensorProduct.tmulBilinear (freeGrading K I) (freeGrading K I)
        (halfBichar χ)) (halfRadical χ) ⊤ ⊔
      Submodule.map₂ (BraidedTensorProduct.tmulBilinear (freeGrading K I) (freeGrading K I)
        (halfBichar χ)) ⊤ (halfRadical χ) := by
  have hker := BraidedTensorProduct.restrictScalars_ker_mapGraded (halfBichar χ)
    (halfMkGraded_surjective χ hχ) (halfMkGraded_surjective χ hχ)
  have hrad : LinearMap.ker (halfMkGraded χ hχ).toAlgHom.toLinearMap = halfRadical χ := by
    ext x
    simp [halfMkGraded_toAlgHom]
  rw [hrad] at hker
  have hmem : freeHalfDelta χ z ∈ (RingHom.ker
      (BraidedTensorProduct.mapGraded (halfBichar χ)
        (halfMkGraded χ hχ) (halfMkGraded χ hχ))).restrictScalars K :=
    freeHalfDelta_mem_ker_mapGraded χ hχ hz
  rwa [hker] at hmem

/-- The braided coproduct `r : f →ₐ[K] f ⊗_χ f` descended to the half quantum algebra. -/
def halfDelta :
    Half χ hχ →ₐ[K]
      BraidedTensorProduct K (halfGrading χ hχ) (halfGrading χ hχ) (halfBichar χ) :=
  halfLift χ hχ
    ((BraidedTensorProduct.mapGraded (halfBichar χ)
      (halfMkGraded χ hχ) (halfMkGraded χ hχ)).toAlgHom.comp (freeHalfDelta χ))
    fun _ hx => by
      simpa only [AlgHom.comp_apply, GradedAlgHom.coe_toAlgHom] using
        freeHalfDelta_mem_ker_mapGraded χ hχ hx

@[simp]
theorem halfDelta_halfMk (x : FreeAlgebra K I) :
    halfDelta χ hχ (halfMk χ hχ x) =
      BraidedTensorProduct.mapGraded (halfBichar χ) (halfMkGraded χ hχ) (halfMkGraded χ hχ)
        (freeHalfDelta χ x) :=
  halfLift_halfMk χ hχ _ _ x

@[simp]
theorem halfDelta_generator (i : I) :
    halfDelta χ hχ (halfGenerator χ hχ i) =
      BraidedTensorProduct.tmul (halfGrading χ hχ) (halfGrading χ hχ) (halfBichar χ)
        (halfGenerator χ hχ i) 1 +
      BraidedTensorProduct.tmul (halfGrading χ hχ) (halfGrading χ hχ) (halfBichar χ)
        1 (halfGenerator χ hχ i) := by
  rw [← halfMk_ι, halfDelta_halfMk, freeHalfDelta_ι, map_add,
    BraidedTensorProduct.mapGraded_tmul, BraidedTensorProduct.mapGraded_tmul]
  simp

theorem halfDelta_mem_grading {β : I →₀ ℕ} {x : Half χ hχ} (hx : x ∈ halfGrading χ hχ β) :
    halfDelta χ hχ x ∈
      BraidedTensorProduct.grading (halfGrading χ hχ) (halfGrading χ hχ) (halfBichar χ) β := by
  obtain ⟨a, ha, rfl⟩ := (mem_halfGrading_iff χ hχ).mp hx
  rw [halfDelta_halfMk]
  exact Graded.map_mem
    (BraidedTensorProduct.mapGraded (halfBichar χ) (halfMkGraded χ hχ) (halfMkGraded χ hχ))
    (freeHalfDelta_mem_grading χ ha)

/-- The descended braided coproduct `halfDelta χ hχ` as a graded algebra homomorphism. -/
def halfDeltaGraded :
    halfGrading χ hχ →ₐᵍ[K]
      BraidedTensorProduct.grading (halfGrading χ hχ) (halfGrading χ hχ) (halfBichar χ) where
  toAlgHom := halfDelta χ hχ
  map_mem {_ _} hx := halfDelta_mem_grading χ hχ hx

@[simp]
theorem halfDeltaGraded_toAlgHom : (halfDeltaGraded χ hχ).toAlgHom = halfDelta χ hχ :=
  (rfl)

@[simp]
theorem halfDeltaGraded_apply (x : Half χ hχ) : halfDeltaGraded χ hχ x = halfDelta χ hχ x :=
  (rfl)

/-- **Braided coassociativity on `Half`**:
`(assoc ∘ (r ⊗ id) ∘ r) = (id ⊗ r) ∘ r`. -/
theorem halfDeltaGraded_coassoc :
    (BraidedTensorProduct.assocGraded (halfGrading χ hχ) (halfGrading χ hχ) (halfGrading χ hχ)
        (halfBichar χ)).comp
      ((BraidedTensorProduct.mapGraded (halfBichar χ) (halfDeltaGraded χ hχ)
        (.id K (halfGrading χ hχ))).comp (halfDeltaGraded χ hχ)) =
    (BraidedTensorProduct.mapGraded (halfBichar χ) (.id K (halfGrading χ hχ))
      (halfDeltaGraded χ hχ)).comp (halfDeltaGraded χ hχ) := by
  apply GradedAlgHom.coe_toAlgHom_injective
  ext i
  simp [map_add, add_assoc]

/-- Algebra-homomorphism form of braided coassociativity on `Half`. -/
theorem halfDelta_coassoc (x : Half χ hχ) :
    BraidedTensorProduct.assocGraded (halfGrading χ hχ) (halfGrading χ hχ) (halfGrading χ hχ)
        (halfBichar χ)
      (BraidedTensorProduct.mapGraded (halfBichar χ) (halfDeltaGraded χ hχ)
        (.id K (halfGrading χ hχ)) (halfDelta χ hχ x)) =
    BraidedTensorProduct.mapGraded (halfBichar χ) (.id K (halfGrading χ hχ))
      (halfDeltaGraded χ hχ) (halfDelta χ hχ x) :=
  DFunLike.congr_fun (halfDeltaGraded_coassoc χ hχ) x

/-- The left counit evaluation `ε ⊗ id : f ⊗_χ f →ₐ[K] f`, sending `a ⊗ₜ b ↦ ε(a) • b`. -/
def halfCounitLeft :
    BraidedTensorProduct K (halfGrading χ hχ) (halfGrading χ hχ) (halfBichar χ) →ₐ[K]
      Half χ hχ :=
  BraidedTensorProduct.lift (halfGrading χ hχ) (halfGrading χ hχ) (halfBichar χ)
    ((Algebra.ofId K (Half χ hχ)).comp (halfAugmentation χ hχ))
    (AlgHom.id K (Half χ hχ))
    fun i j a ha b _ => by
      by_cases hi : i = 0
      · subst hi
        simp [Algebra.commutes]
      · simp [halfAugmentation_eq_zero_of_mem_halfGrading χ hχ hi ha]

/-- The right counit evaluation `id ⊗ ε : f ⊗_χ f →ₐ[K] f`, sending `a ⊗ₜ b ↦ ε(b) • a`. -/
def halfCounitRight :
    BraidedTensorProduct K (halfGrading χ hχ) (halfGrading χ hχ) (halfBichar χ) →ₐ[K]
      Half χ hχ :=
  BraidedTensorProduct.lift (halfGrading χ hχ) (halfGrading χ hχ) (halfBichar χ)
    (AlgHom.id K (Half χ hχ))
    ((Algebra.ofId K (Half χ hχ)).comp (halfAugmentation χ hχ))
    fun i j _ _ b hb => by
      by_cases hj : j = 0
      · subst hj
        simp [Algebra.commutes]
      · simp [halfAugmentation_eq_zero_of_mem_halfGrading χ hχ hj hb]

@[simp]
theorem halfCounitLeft_tmul (a b : Half χ hχ) :
    halfCounitLeft χ hχ
      (BraidedTensorProduct.tmul (halfGrading χ hχ) (halfGrading χ hχ) (halfBichar χ) a b) =
      (halfAugmentation χ hχ a : K) • b := by
  simp [halfCounitLeft, Algebra.algebraMap_eq_smul_one]

@[simp]
theorem halfCounitRight_tmul (a b : Half χ hχ) :
    halfCounitRight χ hχ
      (BraidedTensorProduct.tmul (halfGrading χ hχ) (halfGrading χ hχ) (halfBichar χ) a b) =
      (halfAugmentation χ hχ b : K) • a := by
  simp [halfCounitRight, Algebra.algebraMap_eq_smul_one]

/-- Left counit identity on `Half`: `(ε ⊗ id) ∘ r = id`. -/
@[simp]
theorem halfCounitLeft_comp_halfDelta :
    (halfCounitLeft χ hχ).comp (halfDelta χ hχ) = AlgHom.id K (Half χ hχ) := by
  ext i
  simp

/-- Right counit identity on `Half`: `(id ⊗ ε) ∘ r = id`. -/
@[simp]
theorem halfCounitRight_comp_halfDelta :
    (halfCounitRight χ hχ).comp (halfDelta χ hχ) = AlgHom.id K (Half χ hχ) := by
  ext i
  simp

@[simp]
theorem halfCounitLeft_halfDelta (x : Half χ hχ) :
    halfCounitLeft χ hχ (halfDelta χ hχ x) = x :=
  AlgHom.congr_fun (halfCounitLeft_comp_halfDelta χ hχ) x

@[simp]
theorem halfCounitRight_halfDelta (x : Half χ hχ) :
    halfCounitRight χ hχ (halfDelta χ hχ x) = x :=
  AlgHom.congr_fun (halfCounitRight_comp_halfDelta χ hχ) x

/-- **Lusztig's coproduct-pairing identity on `Half`**:
`B(x y, z) = (B ⊗ B)(x ⊗ₜ y, r(z))`. -/
theorem halfPairing_mul_left_halfDelta (x y z : Half χ hχ) :
    halfPairing χ hχ (x * y) z =
      halfPairingTensor χ hχ
        (BraidedTensorProduct.tmul (halfGrading χ hχ) (halfGrading χ hχ) (halfBichar χ) x y)
        (halfDelta χ hχ z) := by
  obtain ⟨x₀, rfl⟩ := halfMk_surjective χ hχ x
  obtain ⟨y₀, rfl⟩ := halfMk_surjective χ hχ y
  obtain ⟨z₀, rfl⟩ := halfMk_surjective χ hχ z
  rw [← map_mul, halfPairing_halfMk, freePairing_mul_left_halfDelta hχ, halfDelta_halfMk,
    ← halfMkGraded_apply χ hχ x₀, ← halfMkGraded_apply χ hχ y₀,
    ← BraidedTensorProduct.mapGraded_tmul (halfBichar χ), halfPairingTensor_mapGraded]

/-- The left skew derivative `halfRemove χ hχ k` intertwines `halfDelta` on the first tensor
factor: `(Lₖ ⊗ id) (r x) = r (Lₖ x)`. -/
theorem halfDelta_halfRemove (k : I) (x : Half χ hχ) :
    BraidedTensorProduct.ofLinearEquiv (halfGrading χ hχ) (halfGrading χ hχ) (halfBichar χ)
        ((halfRemove χ hχ k).toLinearMap.rTensor (Half χ hχ)
          (halfDelta χ hχ x).toTensorProduct) =
      halfDelta χ hχ (halfRemove χ hχ k x) := by
  obtain ⟨a, rfl⟩ := halfMk_surjective χ hχ x
  rw [halfRemove_halfMk, halfDelta_halfMk, halfDelta_halfMk, ← freeHalfDelta_freeRemove hχ k a]
  set u := freeHalfDelta χ a
  induction u using BraidedTensorProduct.inductionOn with
  | add u₁ u₂ h₁ h₂ => simp only [map_add, BraidedTensorProduct.toTensorProduct_add]; rw [h₁, h₂]
  | tmul p q =>
    simp [halfRemove_halfMk, BraidedTensorProduct.mapGraded_tmul, halfMkGraded_apply]

/-- The right skew derivative `halfRemoveRight χ hχ k` intertwines `halfDelta` on the second tensor
factor: `(id ⊗ Rₖ) (r x) = r (Rₖ x)`. -/
theorem halfDelta_halfRemoveRight (k : I) (x : Half χ hχ) :
    BraidedTensorProduct.ofLinearEquiv (halfGrading χ hχ) (halfGrading χ hχ) (halfBichar χ)
        ((halfRemoveRight χ hχ k).lTensor (Half χ hχ)
          (halfDelta χ hχ x).toTensorProduct) =
      halfDelta χ hχ (halfRemoveRight χ hχ k x) := by
  obtain ⟨a, rfl⟩ := halfMk_surjective χ hχ x
  rw [halfRemoveRight_halfMk, halfDelta_halfMk, halfDelta_halfMk,
    ← freeHalfDelta_freeRemoveRight χ k a]
  set u := freeHalfDelta χ a
  induction u using BraidedTensorProduct.inductionOn with
  | add u₁ u₂ h₁ h₂ => simp only [map_add, BraidedTensorProduct.toTensorProduct_add]; rw [h₁, h₂]
  | tmul p q =>
    simp [halfRemoveRight_halfMk, BraidedTensorProduct.mapGraded_tmul, halfMkGraded_apply]

/-- Diagonal scaling `halfScale χ hχ c` as a graded algebra homomorphism on `Half χ hχ`. -/
def halfScaleGraded (c : I → K) : halfGrading χ hχ →ₐᵍ[K] halfGrading χ hχ where
  toAlgHom := halfScale χ hχ c
  map_mem {_ _} hx := halfScale_mem_halfGrading χ hχ c hx

@[simp]
theorem halfScaleGraded_toAlgHom (c : I → K) :
    (halfScaleGraded χ hχ c : halfGrading χ hχ →ₐᵍ[K] halfGrading χ hχ).toAlgHom =
      halfScale χ hχ c :=
  (rfl)

@[simp]
theorem halfScaleGraded_apply (c : I → K) (x : Half χ hχ) :
    halfScaleGraded χ hχ c x = halfScale χ hχ c x :=
  (rfl)

theorem halfDelta_halfScale (c : I → K) (x : Half χ hχ) :
    halfDelta χ hχ (halfScale χ hχ c x) =
      BraidedTensorProduct.mapGraded (halfBichar χ)
        (halfScaleGraded χ hχ c) (halfScaleGraded χ hχ c) (halfDelta χ hχ x) := by
  have h : (halfDelta χ hχ).comp (halfScale χ hχ c) =
      ((BraidedTensorProduct.mapGraded (halfBichar χ)
        (halfScaleGraded χ hχ c) (halfScaleGraded χ hχ c)).toAlgHom).comp (halfDelta χ hχ) := by
    ext i
    simp [map_add, BraidedTensorProduct.smul_tmul, BraidedTensorProduct.tmul_smul]
  exact AlgHom.congr_fun h x

end HalfCoproduct

end TauCeti
