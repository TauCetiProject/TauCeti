/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.FreeAlgebra.BaseChange
public import TauCeti.QuantumGroups.HalfAlgebra.Basic
public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct

import Mathlib.RingTheory.Flat.Equalizer
import TauCeti.Algebra.FreeAlgebra
import TauCeti.LinearAlgebra.BilinearForm.BaseChange

/-!
# Scalar extension of Lusztig's half algebra

The form on the free algebra commutes with scalar extension. When the extended coefficient ring
is free over the original ring, taking the radical also commutes with extension. For symmetric
parameters this gives the canonical algebra isomorphism between the scalar extension of the half
algebra and the half algebra of the extended parameters. This identification preserves the
descended form, augmentation, skew derivatives and diagonal scalings.

The free pairing and radical construction are from G. Lusztig, *Introduction to Quantum Groups*,
Birkhäuser, 1993, §1.2.
-/

public section

noncomputable section

namespace TauCeti

open FreeAlgebra
open scoped TensorProduct

section Free

variable {R : Type*} (S : Type*) {I : Type*}
variable [CommSemiring R] [CommSemiring S] [Algebra R S]
variable (χ : I → I → R)

local notation "χₛ" => fun i j => algebraMap R S (χ i j)
local notation "extend" => FreeAlgebra.lift R (FreeAlgebra.ι S : I → FreeAlgebra S I)

/-- Diagonal scaling commutes with extending the coefficients of a free representative. -/
theorem freeHalfScale_lift_ι (c : I → R) (x : FreeAlgebra R I) :
    freeHalfScale (fun j => algebraMap R S (c j)) (extend x) = extend (freeHalfScale c x) := by
  have h :
      ((freeHalfScale (fun j => algebraMap R S (c j))).restrictScalars R).comp extend =
        (extend).comp (freeHalfScale c) := by
    ext i
    simp [algebraMap_smul]
  exact DFunLike.congr_fun h x

variable [DecidableEq I]

/-- The left skew derivative commutes with extending the coefficients of a free representative. -/
theorem freeRemove_lift_ι (i : I) (x : FreeAlgebra R I) :
    freeRemove χₛ i (extend x) = extend (freeRemove χ i x) := by
  induction x using FreeAlgebra.induction_ι_mul with
  | one => simp
  | smul r x hx =>
    simp only [map_smul, ← algebraMap_smul S r, hx]
  | add x y hx hy => simp [hx, hy]
  | ι_mul j x hx =>
    simp only [map_mul, lift_ι_apply, freeRemove_ι_mul, hx, map_add, map_smul,
      algebraMap_smul, apply_ite, map_zero]

/-- The right skew derivative commutes with extending the coefficients of a free representative. -/
theorem freeRemoveRight_lift_ι (i : I) (x : FreeAlgebra R I) :
    freeRemoveRight χₛ i (extend x) = extend (freeRemoveRight χ i x) := by
  induction x using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply R S]
    simp
  | grade1 j => by_cases h : i = j <;> simp [h]
  | add x y hx hy => simp [hx, hy]
  | mul x y hx hy => simp [freeRemoveRight_mul, freeHalfScale_lift_ι, hx, hy]

/-- Extending both arguments of the free pairing applies the scalar map to its value. -/
theorem freePairing_lift_ι_lift_ι (x y : FreeAlgebra R I) :
    freePairing χₛ (extend x) (extend y) = algebraMap R S (freePairing χ x y) := by
  induction x using FreeAlgebra.induction_ι_mul generalizing y with
  | one => simp
  | smul r x hx =>
    simp only [map_smul, ← algebraMap_smul S r, LinearMap.smul_apply, hx, smul_eq_mul, map_mul]
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | ι_mul i x hx =>
    simp [freePairing_ι_mul_left, freeRemove_lift_ι, hx]

/-- Under free-algebra base change, the free pairing is the base change of the original form. -/
theorem freePairing_baseChange (x y : S ⊗[R] FreeAlgebra R I) :
    freePairing χₛ (FreeAlgebra.baseChange R S x) (FreeAlgebra.baseChange R S y) =
      (freePairing χ).baseChange S x y := by
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | tmul s x =>
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | tmul t y =>
      simp only [FreeAlgebra.baseChange_tmul, map_smul, LinearMap.smul_apply,
        freePairing_lift_ι_lift_ι, LinearMap.BilinForm.baseChange_tmul]
      simp [Algebra.smul_def, mul_assoc, mul_comm, mul_left_comm]

end Free

section Radical

variable {R : Type*} (S : Type*) {I : Type*}
variable [CommRing R] [CommRing S] [Algebra R S] [Module.Free R S] [DecidableEq I]
variable (χ : I → I → R)

local notation "χₛ" => fun i j => algebraMap R S (χ i j)
local notation "extend" => FreeAlgebra.lift R (FreeAlgebra.ι S : I → FreeAlgebra S I)

/-- Under free-algebra base change, the extended radical is the radical of the extended pairing. -/
theorem freeAlgebra_baseChange_mem_halfRadical_iff (x : S ⊗[R] FreeAlgebra R I) :
    FreeAlgebra.baseChange R S x ∈ halfRadical χₛ ↔ x ∈ (halfRadical χ).baseChange S := by
  have hker : LinearMap.ker (freePairing χ) = halfRadical χ :=
    Submodule.ext fun y => by simp [mem_halfRadical, LinearMap.ext_iff]
  rw [← hker, ← LinearMap.BilinForm.ker_baseChange]
  simp only [mem_halfRadical, LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.zero_apply]
  simpa only [freePairing_baseChange] using
    (FreeAlgebra.baseChange R S (X := I)).surjective.forall
      (p := fun y => freePairing χₛ (FreeAlgebra.baseChange R S x) y = 0)

variable (hχ : ∀ i j, χ i j = χ j i)

local notation "hχₛ" => fun i j => congrArg (algebraMap R S) (hχ i j)

private def halfBaseChangeHom : S ⊗[R] Half χ hχ →ₐ[S] Half χₛ hχₛ :=
  AlgHom.liftEquiv R S _ _ (halfLift χ hχ ((halfMk χₛ hχₛ).restrictScalars R |>.comp extend)
    fun x hx => by
      simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, halfMk_eq_zero_iff]
      simpa using (freeAlgebra_baseChange_mem_halfRadical_iff S χ (1 ⊗ₜ[R] x)).mpr
        (Submodule.tmul_mem_baseChange_of_mem 1 hx))

private theorem halfBaseChangeHom_baseChange_halfMk (x : S ⊗[R] FreeAlgebra R I) :
    halfBaseChangeHom S χ hχ ((halfMk χ hχ).toLinearMap.baseChange S x) =
      halfMk χₛ hχₛ (FreeAlgebra.baseChange R S x) := by
  induction x using TensorProduct.inductionOn with
  | tmul s x => simp [halfBaseChangeHom]
  | add x y hx hy => simp [hx, hy]

/-- The extension of a symmetric half algebra along a free scalar extension is the half
algebra for the extended parameter matrix. In particular this applies to any field extension. -/
def halfBaseChange : S ⊗[R] Half χ hχ ≃ₐ[S] Half χₛ hχₛ := by
  let e := FreeAlgebra.baseChange R S (X := I)
  let π := (halfMk χ hχ).toLinearMap.baseChange S
  have hπ : Function.Surjective π :=
    (halfMk χ hχ).toLinearMap.baseChange_surjective S (halfMk_surjective χ hχ)
  refine AlgEquiv.ofBijective (halfBaseChangeHom S χ hχ) ⟨?_, ?_⟩
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨w, rfl⟩ := hπ x
    rw [halfBaseChangeHom_baseChange_halfMk, halfMk_eq_zero_iff,
      freeAlgebra_baseChange_mem_halfRadical_iff] at hx
    have hker : LinearMap.ker (halfMk χ hχ).toLinearMap = halfRadical χ :=
      Submodule.ext fun x => halfMk_eq_zero_iff χ hχ x
    have hw : w ∈ LinearMap.ker π := by
      simpa only [π, LinearMap.ker_baseChange, hker] using hx
    exact LinearMap.mem_ker.mp hw
  · intro y
    obtain ⟨z, rfl⟩ := halfMk_surjective χₛ hχₛ y
    obtain ⟨w, rfl⟩ := e.surjective z
    exact ⟨π w, halfBaseChangeHom_baseChange_halfMk S χ hχ w⟩

/-- The comparison of half algebras commutes with the quotient map after scalar extension. -/
@[simp]
theorem halfBaseChange_baseChange_halfMk (x : S ⊗[R] FreeAlgebra R I) :
    halfBaseChange S χ hχ ((halfMk χ hχ).toLinearMap.baseChange S x) =
      halfMk χₛ hχₛ (FreeAlgebra.baseChange R S x) :=
  halfBaseChangeHom_baseChange_halfMk S χ hχ x

/-- The half-algebra scalar extension isomorphism on a representative. -/
@[simp]
theorem halfBaseChange_tmul_halfMk (s : S) (x : FreeAlgebra R I) :
    halfBaseChange S χ hχ (s ⊗ₜ[R] halfMk χ hχ x) = s • halfMk χₛ hχₛ (extend x) := by
  rw [← AlgHom.toLinearMap_apply (halfMk χ hχ) x, ← LinearMap.baseChange_tmul,
    halfBaseChange_baseChange_halfMk, FreeAlgebra.baseChange_tmul, map_smul]

/-- The half-algebra scalar extension isomorphism sends the simple generators to one another. -/
@[simp]
theorem halfBaseChange_one_tmul_generator (i : I) :
    halfBaseChange S χ hχ ((1 : S) ⊗ₜ[R] halfGenerator χ hχ i) = halfGenerator χₛ hχₛ i := by
  rw [← halfMk_ι χ hχ i, halfBaseChange_tmul_halfMk, one_smul, lift_ι_apply, halfMk_ι]

/-- The half-algebra isomorphism identifies the descended pairing with its scalar extension. -/
theorem halfPairing_halfBaseChange (x y : S ⊗[R] Half χ hχ) :
    halfPairing χₛ hχₛ (halfBaseChange S χ hχ x) (halfBaseChange S χ hχ y) =
      (halfPairing χ hχ).baseChange S x y := by
  let π := (halfMk χ hχ).toLinearMap
  have hπ := π.baseChange_surjective S (halfMk_surjective χ hχ)
  obtain ⟨a, rfl⟩ := hπ x
  obtain ⟨b, rfl⟩ := hπ y
  have hform : (halfPairing χ hχ).compl₁₂ π π = freePairing χ :=
    LinearMap.ext₂ (halfPairing_halfMk χ hχ)
  rw [halfBaseChange_baseChange_halfMk, halfBaseChange_baseChange_halfMk, halfPairing_halfMk,
    freePairing_baseChange, ← hform, LinearMap.BilinForm.baseChange_compl₁₂,
    LinearMap.compl₁₂_apply]

/-- Scalar extension intertwines the skew derivation adjoint to left multiplication. -/
theorem halfRemove_halfBaseChange (i : I) (x : S ⊗[R] Half χ hχ) :
    halfRemove χₛ hχₛ i (halfBaseChange S χ hχ x) =
      halfBaseChange S χ hχ ((halfRemove χ hχ i).toLinearMap.baseChange S x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp [hx, hy]
  | tmul s x =>
    obtain ⟨x, rfl⟩ := halfMk_surjective χ hχ x
    simp [freeRemove_lift_ι]

/-- Scalar extension intertwines the skew derivation adjoint to right multiplication. -/
theorem halfRemoveRight_halfBaseChange (i : I) (x : S ⊗[R] Half χ hχ) :
    halfRemoveRight χₛ hχₛ i (halfBaseChange S χ hχ x) =
      halfBaseChange S χ hχ ((halfRemoveRight χ hχ i).baseChange S x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp [hx, hy]
  | tmul s x =>
    obtain ⟨x, rfl⟩ := halfMk_surjective χ hχ x
    simp [freeRemoveRight_lift_ι]

/-- Scalar extension intertwines diagonal scaling with the scaling by the extended family. -/
theorem halfScale_halfBaseChange (c : I → R) (x : S ⊗[R] Half χ hχ) :
    halfScale χₛ hχₛ (fun i => algebraMap R S (c i)) (halfBaseChange S χ hχ x) =
      halfBaseChange S χ hχ ((halfScale χ hχ c).toLinearMap.baseChange S x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp [hx, hy]
  | tmul s x =>
    obtain ⟨x, rfl⟩ := halfMk_surjective χ hχ x
    simp [freeHalfScale_lift_ι]

/-- Scalar extension identifies the augmentation with the extended augmentation. -/
theorem halfAugmentation_halfBaseChange (x : S ⊗[R] Half χ hχ) :
    halfAugmentation χₛ hχₛ (halfBaseChange S χ hχ x) =
      Algebra.TensorProduct.rid R S S ((halfAugmentation χ hχ).toLinearMap.baseChange S x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp [hx, hy]
  | tmul s x =>
    obtain ⟨x, rfl⟩ := halfMk_surjective χ hχ x
    simp [Algebra.smul_def, mul_comm]

end Radical

end TauCeti
