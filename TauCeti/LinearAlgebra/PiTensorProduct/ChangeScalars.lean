/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Epi
public import Mathlib.LinearAlgebra.TensorPower.Basic
import TauCeti.Algebra.Algebra.Epi

/-!
# Indexed tensor products over a ring and over an algebra

Let `A` be a commutative algebra over a commutative semiring `R` and let `M i` be a family of
`A`-modules. The tensor product of the family over `R` maps to the tensor product over `A`, by

`⨂[R] i, M i → ⨂[A] i, M i`,     `⨂ₜ[R] mᵢ ↦ ⨂ₜ[A] mᵢ`.

If `A` is epi over `R` (`Algebra.IsEpi R A`) and the family is nonempty, then this map is an
equivalence: the scalars of `A` can be moved between the factors already over `R`. This covers
quotient rings, such as `ZMod n` over `ℤ` (`Algebra.isEpi_of_surjective_algebraMap`), and
localizations. For the empty family the map is `algebraMap R A : R → A`, so the hypothesis that the
family is nonempty cannot be dropped.

For the binary tensor product the corresponding statement is Mathlib's
`TensorProduct.equivOfCompatibleSMul`.

## Main definitions

* `PiTensorProduct.changeScalars`: the `R`-linear map `⨂[R] i, M i → ⨂[A] i, M i`.
* `PiTensorProduct.changeScalarsEquiv`: this map as an equivalence, for a nonempty family and an
  epi algebra `A`.

## Main results

* `PiTensorProduct.changeScalars_map`: naturality for factorwise `A`-linear maps.
* `PiTensorProduct.changeScalars_bijective`: bijectivity, for a nonempty family and an epi algebra
  `A`.
* `TensorPower.changeScalars_mulEquiv`: compatibility with the concatenation of tensors.
-/

public section

open scoped TensorProduct

namespace PiTensorProduct

variable (R A : Type*) [CommSemiring R] [CommSemiring A] [Algebra R A]
  {ι : Type*} (M : ι → Type*) [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
  [∀ i, Module A (M i)] [∀ i, IsScalarTower R A (M i)]

/-- **The map from the tensor product over `R` to the tensor product over an `R`-algebra `A`** of a
family of `A`-modules: it sends the pure tensor `⨂ₜ[R] i, m i` to `⨂ₜ[A] i, m i`. -/
noncomputable def changeScalars : (⨂[R] i, M i) →ₗ[R] ⨂[A] i, M i :=
  lift ((tprod A).restrictScalars R)

variable {M}

@[simp]
theorem changeScalars_tprod (m : ∀ i, M i) : changeScalars R A M (tprod R m) = tprod A m := by
  simp [changeScalars]

/-- Change of scalars is natural for factorwise `A`-linear maps. -/
theorem changeScalars_map {N : ι → Type*} [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)]
    [∀ i, Module A (N i)] [∀ i, IsScalarTower R A (N i)] (f : ∀ i, M i →ₗ[A] N i)
    (t : ⨂[R] i, M i) :
    changeScalars R A N (map (fun i ↦ (f i).restrictScalars R) t) =
      map f (changeScalars R A M t) := by
  refine LinearMap.congr_fun (f := changeScalars R A N ∘ₗ map fun i ↦ (f i).restrictScalars R)
    (g := (map f).restrictScalars R ∘ₗ changeScalars R A M) ?_ t
  ext m
  simp

section IsEpi

variable {R A} [Algebra.IsEpi R A]

open Function in
/-- The inverse of `changeScalars`: a scalar of `A` is absorbed by the factor of index `i₀`. -/
private theorem exists_leftInverse_changeScalars (i₀ : ι) :
    ∃ ψ : (⨂[A] i, M i) →+ ⨂[R] i, M i, ∀ m, ψ (tprod A m) = tprod R m := by
  classical
  refine ⟨liftAddHom (fun p ↦ tprod R (update p.2 i₀ (p.1 • p.2 i₀))) ?_ ?_ ?_ ?_ ?_, fun m ↦ ?_⟩
  · intro a m i hi
    refine (tprod R).map_coord_zero i ?_
    obtain rfl | hne := eq_or_ne i i₀ <;> simp [*]
  · exact fun m ↦ (tprod R).map_coord_zero i₀ (by simp)
  · intro inst a m i x y
    obtain rfl : inst = fun a b ↦ Classical.propDecidable (a = b) := Subsingleton.elim _ _
    obtain rfl | hne := eq_or_ne i i₀
    · simp [smul_add]
    · simp [update_comm hne, update_of_ne hne.symm]
  · exact fun a b m ↦ by simp [add_smul]
  · intro inst a m i b
    obtain rfl : inst = fun a b ↦ Classical.propDecidable (a = b) := Subsingleton.elim _ _
    obtain rfl | hne := eq_or_ne i i₀
    · simp [mul_smul, smul_comm a]
    · -- both sides are bilinear in the scalars `b` and `a`, which act on different factors
      let Φ : A →ₗ[R] A →ₗ[R] ⨂[R] i, M i := LinearMap.mk₂ R
        (fun x y ↦ tprod R (update (update m i (x • m i)) i₀ (y • m i₀)))
        (fun x x' y ↦ by simp [update_comm hne, add_smul])
        (fun c x y ↦ by simp [update_comm hne, smul_assoc])
        (fun x y y' ↦ by simp [add_smul]) (fun c x y ↦ by simp [smul_assoc])
      simpa [Φ, update_of_ne hne.symm] using Algebra.IsEpi.linearMap_apply_apply_eq Φ b a
  · -- `tprod A m` is the class of the generator `(1, m)`, on which `liftAddHom φ` is `φ (1, m)`
    exact (show _ = tprod R (update m i₀ ((1 : A) • m i₀)) from rfl).trans (by simp)

variable [Nonempty ι]

/-- **The tensor products over `R` and over `A` agree** for a nonempty family of `A`-modules when
`A` is epi over `R`. -/
theorem changeScalars_bijective :
    Function.Bijective (changeScalars R A M) := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨ψ, hψ⟩ := exists_leftInverse_changeScalars (R := R) (A := A) (M := M) i₀
  -- a scalar is absorbed by the factor of index `i₀`, so every tensor is a sum of pure tensors
  have hR (r : R) (m : ∀ i, M i) : r • tprod R m = tprod R (Function.update m i₀ (r • m i₀)) := by
    simp
  have hA (a : A) (m : ∀ i, M i) : a • tprod A m = tprod A (Function.update m i₀ (a • m i₀)) := by
    simp
  refine ⟨Function.LeftInverse.injective (g := ψ) fun t ↦ ?_, fun t ↦ ?_⟩
  · induction t using PiTensorProduct.induction_on with
    | smul_tprod r m => rw [hR, changeScalars_tprod, hψ]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  · induction t using PiTensorProduct.induction_on with
    | smul_tprod a m => exact ⟨_, (changeScalars_tprod R A _).trans (hA a m).symm⟩
    | add x y hx hy =>
      obtain ⟨x, rfl⟩ := hx
      obtain ⟨y, rfl⟩ := hy
      exact ⟨x + y, map_add _ x y⟩

variable (R A M) in
/-- **The equivalence `⨂[R] i, M i ≃ ⨂[A] i, M i`**, `⨂ₜ[R] mᵢ ↦ ⨂ₜ[A] mᵢ`, for a nonempty family
of modules over an `R`-algebra `A` which is epi over `R`. -/
noncomputable def changeScalarsEquiv : (⨂[R] i, M i) ≃ₗ[R] ⨂[A] i, M i :=
  .ofBijective (changeScalars R A M) changeScalars_bijective

@[simp]
theorem changeScalarsEquiv_apply (t : ⨂[R] i, M i) :
    changeScalarsEquiv R A M t = changeScalars R A M t :=
  (rfl)

@[simp]
theorem changeScalarsEquiv_symm_changeScalars (t : ⨂[R] i, M i) :
    (changeScalarsEquiv R A M).symm (changeScalars R A M t) = t :=
  (changeScalarsEquiv R A M).symm_apply_apply t

@[simp]
theorem changeScalars_changeScalarsEquiv_symm (t : ⨂[A] i, M i) :
    changeScalars R A M ((changeScalarsEquiv R A M).symm t) = t :=
  (changeScalarsEquiv R A M).apply_symm_apply t

@[simp]
theorem changeScalarsEquiv_symm_tprod (m : ∀ i, M i) :
    (changeScalarsEquiv R A M).symm (tprod A m) = tprod R m := by
  rw [LinearEquiv.symm_apply_eq, changeScalarsEquiv_apply, changeScalars_tprod]

end IsEpi

end PiTensorProduct

namespace TensorPower

variable (R A : Type*) [CommSemiring R] [CommSemiring A] [Algebra R A] {M : Type*}
  [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M] {h k : ℕ}

/-- **Change of scalars is compatible with the concatenation of tensors.** -/
theorem changeScalars_mulEquiv (s : ⨂[R]^h M) (t : ⨂[R]^k M) :
    PiTensorProduct.changeScalars R A (fun _ ↦ M) (mulEquiv (s ⊗ₜ[R] t)) =
      mulEquiv (PiTensorProduct.changeScalars R A (fun _ ↦ M) s ⊗ₜ[A]
        PiTensorProduct.changeScalars R A (fun _ ↦ M) t) := by
  induction s using PiTensorProduct.induction_on with
  | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
  | smul_tprod r x =>
    induction t using PiTensorProduct.induction_on with
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
    | smul_tprod r' y =>
      simp only [map_smul, PiTensorProduct.changeScalars_tprod, ← TensorProduct.smul_tmul',
        TensorProduct.tmul_smul, ← gMul_def, tprod_mul_tprod]
      simp only [← algebraMap_smul A r, ← algebraMap_smul A r', map_smul, ← gMul_def,
        tprod_mul_tprod]

end TensorPower
