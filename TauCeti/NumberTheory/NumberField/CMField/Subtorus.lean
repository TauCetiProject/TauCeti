/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Hom.Rat
public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.RingTheory.TensorProduct.Maps
public import TauCeti.NumberTheory.NumberField.CMField.Basic

/-!
# The subtorus `x ι_E(x) ∈ 𝔾_m` of `Res_{E/ℚ} 𝔾_m` for a CM field `E`

Let `E` be a CM field with complex conjugation `ι_E`. The elements `x` of `Res_{E/ℚ} 𝔾_m` with
`x ι_E(x) ∈ 𝔾_m` form a subtorus; on `R`-points, for a commutative `ℚ`-algebra `R`, it is the
subgroup `TauCeti.cmSubtorusUnits E R` of the units `x` of `E ⊗_ℚ R` with
`x · (ι_E ⊗ id)(x) = 1 ⊗ r` for a unit `r` of `R`.

## Main definitions

* `TauCeti.complexConjBaseChange E R`: the involutive algebra automorphism `ι_E ⊗ id` of
  `E ⊗_ℚ R`.
* `TauCeti.complexConjBaseChangeLeft E R`: the same involution of `R ⊗_ℚ E`, with the factors in the
  other order, as a homomorphism of `R`-algebras.
* `TauCeti.cmSubtorusUnits E R`: the `R`-points of the subtorus `x ι_E(x) ∈ 𝔾_m` of
  `Res_{E/ℚ} 𝔾_m`.

## Main results

* `TauCeti.complexConjBaseChange_apply_apply`, `TauCeti.complexConjBaseChange_symm`: `ι_E ⊗ id`
  is an involution.
* `TauCeti.complexConjBaseChangeLeft_apply_apply`: so is `id ⊗ ι_E`.
* `TauCeti.liftEquiv_complexConjBaseChangeLeft`: evaluation at a complex embedding turns the
  conjugation of `ℝ ⊗_ℚ E` into complex conjugation.
* `AlgHom.liftEquivRight_conjEmbedding`: evaluation at `φ ∘ ι_E` is evaluation at `φ` after the
  conjugation of `R ⊗_ℚ E`.
* `TauCeti.comm_complexConjBaseChange`: exchanging the factors turns `complexConjBaseChange` into
  `complexConjBaseChangeLeft`.
* `TauCeti.mem_cmSubtorusUnits`: membership in `cmSubtorusUnits E R`.
-/

public section

noncomputable section

open scoped TensorProduct ComplexConjugate

namespace TauCeti

variable (E : Type*) [Field E] [CharZero E] [NumberField.IsCMField E] [Algebra.IsIntegral ℚ E]
variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- The `ℚ`-algebra automorphism `ι_E ⊗ id` of `E ⊗_ℚ R` induced by complex conjugation `ι_E` of
the CM field `E`; it is an involution (`TauCeti.complexConjBaseChange_symm`). -/
def complexConjBaseChange : E ⊗[ℚ] R ≃ₐ[ℚ] E ⊗[ℚ] R :=
  Algebra.TensorProduct.congr
    ((NumberField.IsCMField.complexConj E).restrictScalars ℚ : E ≃ₐ[ℚ] E) AlgEquiv.refl

/-- `complexConjBaseChange E R` unfolds to `Algebra.TensorProduct.map` of `ι_E` and the identity. -/
theorem complexConjBaseChange_def (x : E ⊗[ℚ] R) : complexConjBaseChange E R x =
    Algebra.TensorProduct.map
      ((NumberField.IsCMField.complexConj E).restrictScalars ℚ : E →ₐ[ℚ] E) (AlgHom.id ℚ R) x :=
  (rfl)

variable {E R}

/-- `ι_E ⊗ id` sends `e ⊗ r` to `ι_E(e) ⊗ r`. -/
@[simp]
theorem complexConjBaseChange_tmul (e : E) (r : R) :
    complexConjBaseChange E R (e ⊗ₜ r) = NumberField.IsCMField.complexConj E e ⊗ₜ r :=
  (rfl)

/-- `ι_E ⊗ id` is an involution of `E ⊗_ℚ R`. -/
@[simp]
theorem complexConjBaseChange_apply_apply (x : E ⊗[ℚ] R) :
    complexConjBaseChange E R (complexConjBaseChange E R x) = x := by
  induction x using TensorProduct.inductionOn with
  | tmul e r => rw [complexConjBaseChange_tmul, complexConjBaseChange_tmul,
      NumberField.IsCMField.complexConj_apply_apply]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- `ι_E ⊗ id` is its own inverse. -/
@[simp]
theorem complexConjBaseChange_symm :
    (complexConjBaseChange E R).symm = complexConjBaseChange E R :=
  AlgEquiv.ext fun x ↦ (AlgEquiv.symm_apply_eq _).2 (complexConjBaseChange_apply_apply x).symm

variable (E R)

/-- The conjugation `id ⊗ ι_E` of `R ⊗_ℚ E`, for a CM field `E` and a commutative `ℚ`-algebra `R`.
It is `TauCeti.complexConjBaseChange` with the factors in the other order
(`TauCeti.comm_complexConjBaseChange`), and it is `R`-linear for the left factor `R`. -/
abbrev complexConjBaseChangeLeft : R ⊗[ℚ] E →ₐ[R] R ⊗[ℚ] E :=
  Algebra.TensorProduct.lTensor (S := R) R
    ((NumberField.IsCMField.complexConj E).restrictScalars ℚ : E →ₐ[ℚ] E)

variable {E R}

/-- `id ⊗ ι_E` is an involution of `R ⊗_ℚ E`. -/
@[simp]
theorem complexConjBaseChangeLeft_apply_apply (x : R ⊗[ℚ] E) :
    complexConjBaseChangeLeft E R (complexConjBaseChangeLeft E R x) = x := by
  induction x using TensorProduct.inductionOn with
  | tmul r e => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- Evaluation at an embedding `φ` of a CM field turns the conjugation of `ℝ ⊗[ℚ] E` into complex
conjugation. -/
@[simp]
theorem liftEquiv_complexConjBaseChangeLeft (φ : E →+* ℂ) (x : ℝ ⊗[ℚ] E) :
    AlgHom.liftEquiv ℚ ℝ E ℂ φ.toRatAlgHom (complexConjBaseChangeLeft E ℝ x) =
      conj (AlgHom.liftEquiv ℚ ℝ E ℂ φ.toRatAlgHom x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r a => simp

/-- Evaluation at the embedding `φ ∘ conj` is evaluation at `φ` after the conjugation of
`R ⊗_ℚ E`. -/
theorem _root_.AlgHom.liftEquivRight_conjEmbedding (φ : E →ₐ[ℚ] R) :
    Algebra.TensorProduct.liftEquivRight ℚ R E R φ.conjEmbedding =
      (Algebra.TensorProduct.liftEquivRight ℚ R E R φ).comp (complexConjBaseChangeLeft E R) := by
  ext x
  simp [Algebra.TensorProduct.liftEquivRight_apply]

/-- Exchanging the factors of `E ⊗_ℚ R` turns `ι_E ⊗ id` into `id ⊗ ι_E`. -/
theorem comm_complexConjBaseChange (x : E ⊗[ℚ] R) :
    Algebra.TensorProduct.comm ℚ E R (complexConjBaseChange E R x) =
      complexConjBaseChangeLeft E R (Algebra.TensorProduct.comm ℚ E R x) := by
  have h : (complexConjBaseChangeLeft E R).restrictScalars ℚ =
      Algebra.TensorProduct.map (AlgHom.id ℚ R)
        ((NumberField.IsCMField.complexConj E).restrictScalars ℚ : E →ₐ[ℚ] E) := by
    ext <;> simp
  rw [complexConjBaseChange_def, Algebra.TensorProduct.comm_comp_map_apply, ← h,
    AlgHom.restrictScalars_apply]

variable (E R)

/-- **The `R`-points of the subtorus `x ι_E(x) ∈ 𝔾_m` of `Res_{E/ℚ} 𝔾_m`.** The units `x` of
`E ⊗_ℚ R` for which `x · (ι_E ⊗ id)(x) = 1 ⊗ r` for some unit `r` of `R`: the preimage of the
image of `Rˣ` under `x ↦ x · (ι_E ⊗ id)(x)`. -/
def cmSubtorusUnits : Subgroup (E ⊗[ℚ] R)ˣ :=
  (Units.map (Algebra.TensorProduct.includeRight : R →ₐ[ℚ] E ⊗[ℚ] R).toMonoidHom).range.comap
    (MonoidHom.id _ * Units.map (complexConjBaseChange E R : E ⊗[ℚ] R →* E ⊗[ℚ] R))

variable {E R}

/-- A unit `x` of `E ⊗_ℚ R` lies in `cmSubtorusUnits E R` iff `x · (ι_E ⊗ id)(x) = 1 ⊗ r` for
some unit `r` of `R`. -/
@[simp]
theorem mem_cmSubtorusUnits {x : (E ⊗[ℚ] R)ˣ} :
    x ∈ cmSubtorusUnits E R ↔
      ∃ r : Rˣ, (x : E ⊗[ℚ] R) * complexConjBaseChange E R x = (1 : E) ⊗ₜ (r : R) := by
  simp [cmSubtorusUnits, Units.ext_iff, eq_comm]

end TauCeti
