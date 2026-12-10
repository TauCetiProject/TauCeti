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
import TauCeti.Algebra.TensorProduct.BaseChange
import TauCeti.LinearAlgebra.BilinearForm.BaseChange
import TauCeti.RingTheory.TensorProduct.AlgEquiv
import TauCeti.RingTheory.TensorProduct.IsBaseChange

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
@[simp]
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
@[simp]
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
@[simp]
theorem freeRemoveRight_lift_ι (i : I) (x : FreeAlgebra R I) :
    freeRemoveRight χₛ i (extend x) = extend (freeRemoveRight χ i x) := by
  induction x using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply R S]
    simp
  | grade1 j => by_cases h : i = j <;> simp [h]
  | add x y hx hy => simp [hx, hy]
  | mul x y hx hy => simp [freeRemoveRight_mul, hx, hy]

/-- Extending both arguments of the free pairing applies the scalar map to its value. -/
@[simp]
theorem freePairing_lift_ι_lift_ι (x y : FreeAlgebra R I) :
    freePairing χₛ (extend x) (extend y) = algebraMap R S (freePairing χ x y) := by
  induction x using FreeAlgebra.induction_ι_mul generalizing y with
  | one => simp
  | smul r x hx =>
    simp only [map_smul, ← algebraMap_smul S r, LinearMap.smul_apply, hx, smul_eq_mul, map_mul]
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | ι_mul i x hx =>
    simp [freePairing_ι_mul_left, hx]

/-- Under free-algebra base change, the free pairing is the base change of the original form. -/
@[simp↓]
theorem freePairing_baseChangeEquiv (x y : S ⊗[R] FreeAlgebra R I) :
    freePairing χₛ (FreeAlgebra.baseChangeEquiv R S x) (FreeAlgebra.baseChangeEquiv R S y) =
      (freePairing χ).baseChange S x y := by
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | tmul s x =>
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | tmul t y =>
      simp [LinearMap.smul_apply]
      simp [Algebra.smul_def, mul_assoc, mul_comm, mul_left_comm]

/-- Pulling the extended free pairing back along the free-algebra comparison gives the
base-changed free pairing. -/
@[simp]
theorem freePairing_compl₁₂_baseChangeEquiv :
    (freePairing χₛ).compl₁₂ (FreeAlgebra.baseChangeEquiv R S).toLinearMap
      (FreeAlgebra.baseChangeEquiv R S).toLinearMap = (freePairing χ).baseChange S :=
  LinearMap.ext₂ (freePairing_baseChangeEquiv S χ)

variable [Module.Free R S] in
/-- Under free-algebra base change, the extended radical is the radical of the extended pairing. -/
@[simp↓]
theorem freeAlgebra_baseChangeEquiv_mem_halfRadical_iff (x : S ⊗[R] FreeAlgebra R I) :
    FreeAlgebra.baseChangeEquiv R S x ∈ halfRadical χₛ ↔ x ∈ (halfRadical χ).baseChange S := by
  rw [← ker_freePairing χ, ← LinearMap.BilinForm.ker_baseChange]
  simp only [mem_halfRadical, LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.zero_apply]
  simpa only [freePairing_baseChangeEquiv] using
    (FreeAlgebra.baseChangeEquiv R S (X := I)).surjective.forall
      (p := fun y => freePairing χₛ (FreeAlgebra.baseChangeEquiv R S x) y = 0)

variable [Module.Free R S] in
/-- The extended radical pulls back to the base-changed radical along the free-algebra
comparison. -/
@[simp]
theorem comap_halfRadical_baseChangeEquiv :
    (halfRadical χₛ).comap (FreeAlgebra.baseChangeEquiv R S).toLinearMap =
      (halfRadical χ).baseChange S :=
  Submodule.ext (freeAlgebra_baseChangeEquiv_mem_halfRadical_iff S χ)

end Free

section Half

variable {R : Type*} (S : Type*) {I : Type*}
variable [CommRing R] [CommRing S] [Algebra R S] [Module.Free R S] [DecidableEq I]
variable (χ : I → I → R)

local notation "χₛ" => fun i j => algebraMap R S (χ i j)
local notation "extend" => FreeAlgebra.lift R (FreeAlgebra.ι S : I → FreeAlgebra S I)

variable (hχ : ∀ i j, χ i j = χ j i)

local notation "hχₛ" => fun i j => congrArg (algebraMap R S) (hχ i j)

private def halfBaseChangeHom : Half χ hχ →ₐ[R] Half χₛ hχₛ :=
  halfLift χ hχ ((halfMk χₛ hχₛ).restrictScalars R |>.comp extend)
    fun x hx => by
      simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, halfMk_eq_zero_iff]
      simpa only [FreeAlgebra.baseChangeEquiv_tmul, one_smul] using
        (freeAlgebra_baseChangeEquiv_mem_halfRadical_iff S χ (1 ⊗ₜ[R] x)).mpr
          (Submodule.tmul_mem_baseChange_of_mem 1 hx)

private theorem halfBaseChangeHom_liftEquiv_baseChange_halfMk (x : S ⊗[R] FreeAlgebra R I) :
    (halfBaseChangeHom S χ hχ).liftEquiv R S _ _ ((halfMk χ hχ).toLinearMap.baseChange S x) =
      halfMk χₛ hχₛ (FreeAlgebra.baseChangeEquiv R S x) := by
  have hfree : (extend).toLinearMap.liftBaseChange S =
      (FreeAlgebra.baseChangeEquiv R S).toLinearMap := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro s z
    simp
  have h := LinearMap.liftBaseChange_comp_baseChange S
    (h₂ := (halfBaseChangeHom S χ hχ).toLinearMap) (f := (halfMk χ hχ).toLinearMap)
    (f' := (halfMk χₛ hχₛ).toLinearMap) (h₁ := (extend).toLinearMap) (by
      apply LinearMap.ext
      intro z
      simp [halfBaseChangeHom])
  rw [hfree] at h
  simpa only [← AlgHom.liftEquiv_toLinearMap, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    AlgEquiv.toLinearMap_apply] using LinearMap.congr_fun h x

private theorem isBaseChange_halfBaseChangeHom :
    IsBaseChange S (halfBaseChangeHom S χ hχ).toLinearMap := by
  apply IsBaseChange.iff_liftEquiv_bijective.mpr
  let e := FreeAlgebra.baseChangeEquiv R S (X := I)
  let π := (halfMk χ hχ).toLinearMap.baseChange S
  have hπ : Function.Surjective π :=
    (halfMk χ hχ).toLinearMap.baseChange_surjective S (halfMk_surjective χ hχ)
  refine ⟨?_, ?_⟩
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨w, rfl⟩ := hπ x
    rw [halfBaseChangeHom_liftEquiv_baseChange_halfMk, halfMk_eq_zero_iff,
      freeAlgebra_baseChangeEquiv_mem_halfRadical_iff] at hx
    have hw : w ∈ LinearMap.ker π := by
      simpa [π, LinearMap.ker_baseChange] using hx
    exact LinearMap.mem_ker.mp hw
  · intro y
    obtain ⟨z, rfl⟩ := halfMk_surjective χₛ hχₛ y
    obtain ⟨w, rfl⟩ := e.surjective z
    exact ⟨π w, halfBaseChangeHom_liftEquiv_baseChange_halfMk S χ hχ w⟩

/-- The extension of a symmetric half algebra along a free scalar extension is the half
algebra for the extended parameter matrix. In particular this applies to any field extension. -/
def halfBaseChangeEquiv : S ⊗[R] Half χ hχ ≃ₐ[S] Half χₛ hχₛ :=
  (isBaseChange_halfBaseChangeHom S χ hχ).algEquiv

/-- The comparison of half algebras commutes with the quotient map after scalar extension. -/
@[simp]
theorem halfBaseChangeEquiv_baseChange_halfMk (x : S ⊗[R] FreeAlgebra R I) :
    halfBaseChangeEquiv S χ hχ ((halfMk χ hχ).toLinearMap.baseChange S x) =
      halfMk χₛ hχₛ (FreeAlgebra.baseChangeEquiv R S x) := by
  rw [← AlgEquiv.toAlgHom_apply, halfBaseChangeEquiv, IsBaseChange.toAlgHom_algEquiv]
  exact halfBaseChangeHom_liftEquiv_baseChange_halfMk S χ hχ x

/-- The half-algebra scalar extension isomorphism on a representative. -/
@[simp]
theorem halfBaseChangeEquiv_tmul_halfMk (s : S) (x : FreeAlgebra R I) :
    halfBaseChangeEquiv S χ hχ (s ⊗ₜ[R] halfMk χ hχ x) = s • halfMk χₛ hχₛ (extend x) := by
  simpa only [LinearMap.baseChange_tmul, AlgHom.toLinearMap_apply, FreeAlgebra.baseChangeEquiv_tmul,
    map_smul] using halfBaseChangeEquiv_baseChange_halfMk S χ hχ (s ⊗ₜ[R] x)

/-- Scalar extension sends a pure tensor with a simple generator to a scaled generator. -/
@[simp]
theorem halfBaseChangeEquiv_tmul_generator (s : S) (i : I) :
    halfBaseChangeEquiv S χ hχ (s ⊗ₜ[R] halfGenerator χ hχ i) = s • halfGenerator χₛ hχₛ i := by
  simpa only [lift_ι_apply, halfMk_ι] using halfBaseChangeEquiv_tmul_halfMk S χ hχ s (ι R i)

/-- The inverse scalar extension isomorphism sends a simple generator to its tensor with one. -/
@[simp]
theorem halfBaseChangeEquiv_symm_generator (i : I) :
    (halfBaseChangeEquiv S χ hχ).symm (halfGenerator χₛ hχₛ i) = 1 ⊗ₜ[R] halfGenerator χ hχ i := by
  exact (halfBaseChangeEquiv S χ hχ).symm_apply_eq.mpr
    (by simp only [halfBaseChangeEquiv_tmul_generator, one_smul])

/-- The inverse comparison acts on quotient representatives by inverse free-algebra base change. -/
@[simp]
theorem halfBaseChangeEquiv_symm_halfMk (z : FreeAlgebra S I) :
    (halfBaseChangeEquiv S χ hχ).symm (halfMk χₛ hχₛ z) =
      (halfMk χ hχ).toLinearMap.baseChange S ((FreeAlgebra.baseChangeEquiv R S).symm z) :=
  (halfBaseChangeEquiv S χ hχ).symm_apply_eq.mpr (by simp)

/-- The half-algebra isomorphism identifies the descended pairing with its scalar extension. -/
@[simp↓]
theorem halfPairing_halfBaseChangeEquiv (x y : S ⊗[R] Half χ hχ) :
    halfPairing χₛ hχₛ (halfBaseChangeEquiv S χ hχ x) (halfBaseChangeEquiv S χ hχ y) =
      (halfPairing χ hχ).baseChange S x y := by
  let π := (halfMk χ hχ).toLinearMap
  have hπ := π.baseChange_surjective S (halfMk_surjective χ hχ)
  obtain ⟨a, rfl⟩ := hπ x
  obtain ⟨b, rfl⟩ := hπ y
  have h := congrArg (fun B : LinearMap.BilinForm R (FreeAlgebra R I) => B.baseChange S a b)
    (halfPairing_compl₁₂_halfMk χ hχ)
  simpa only [π, halfBaseChangeEquiv_baseChange_halfMk, halfPairing_halfMk,
    freePairing_baseChangeEquiv, LinearMap.BilinForm.baseChange_compl₁₂, LinearMap.compl₁₂_apply]
    using h.symm

/-- Pulling the extended half-algebra pairing back along the comparison gives the base-changed
pairing. -/
@[simp]
theorem halfPairing_compl₁₂_halfBaseChangeEquiv :
    (halfPairing χₛ hχₛ).compl₁₂ (halfBaseChangeEquiv S χ hχ).toLinearMap
      (halfBaseChangeEquiv S χ hχ).toLinearMap = (halfPairing χ hχ).baseChange S :=
  LinearMap.ext₂ (halfPairing_halfBaseChangeEquiv S χ hχ)

private theorem halfBaseChangeEquiv_toLinearMap :
    (halfBaseChangeEquiv S χ hχ).toLinearMap =
      (halfBaseChangeHom S χ hχ).toLinearMap.liftBaseChange S := by
  rw [← AlgHom.liftEquiv_toLinearMap, ← IsBaseChange.toAlgHom_algEquiv
    (isBaseChange_halfBaseChangeHom S χ hχ)]
  rfl

private theorem halfBaseChangeEquiv_naturality {M N : Type*}
    [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N] [Module S N]
    [IsScalarTower R S N] (g : M →ₗ[R] N)
    (f : Half χ hχ →ₗ[R] M) (f' : Half χₛ hχₛ →ₗ[S] N)
    (comm : ∀ z, g (f (halfMk χ hχ z)) = f' (halfBaseChangeHom S χ hχ (halfMk χ hχ z)))
    (x : S ⊗[R] Half χ hχ) :
    f' (halfBaseChangeEquiv S χ hχ x) = g.liftBaseChange S (f.baseChange S x) := by
  have h := LinearMap.liftBaseChange_comp_baseChange S
    (h₂ := g) (f := f) (f' := f') (h₁ := (halfBaseChangeHom S χ hχ).toLinearMap) (by
      apply LinearMap.ext
      intro z
      obtain ⟨z, rfl⟩ := halfMk_surjective χ hχ z
      exact comm z)
  rw [← halfBaseChangeEquiv_toLinearMap] at h
  simpa only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply] using (LinearMap.congr_fun h x).symm

/-- Scalar extension intertwines the skew derivation adjoint to left multiplication. -/
@[simp↓]
theorem halfRemove_halfBaseChangeEquiv (i : I) (x : S ⊗[R] Half χ hχ) :
    halfRemove χₛ hχₛ i (halfBaseChangeEquiv S χ hχ x) =
      halfBaseChangeEquiv S χ hχ ((halfRemove χ hχ i).toLinearMap.baseChange S x) := by
  simpa only [← halfBaseChangeEquiv_toLinearMap, AlgEquiv.toLinearMap_apply,
    SigmaDerivation.coe_toLinearMap] using
    halfBaseChangeEquiv_naturality S χ hχ (halfBaseChangeHom S χ hχ).toLinearMap
      (halfRemove χ hχ i).toLinearMap (halfRemove χₛ hχₛ i).toLinearMap
      (fun z => by simp [halfBaseChangeHom]) x

/-- Scalar extension intertwines the skew derivation adjoint to right multiplication. -/
@[simp↓]
theorem halfRemoveRight_halfBaseChangeEquiv (i : I) (x : S ⊗[R] Half χ hχ) :
    halfRemoveRight χₛ hχₛ i (halfBaseChangeEquiv S χ hχ x) =
      halfBaseChangeEquiv S χ hχ ((halfRemoveRight χ hχ i).baseChange S x) := by
  simpa only [← halfBaseChangeEquiv_toLinearMap, AlgEquiv.toLinearMap_apply] using
    halfBaseChangeEquiv_naturality S χ hχ (halfBaseChangeHom S χ hχ).toLinearMap
      (halfRemoveRight χ hχ i) (halfRemoveRight χₛ hχₛ i)
      (fun z => by simp [halfBaseChangeHom]) x

/-- Scalar extension intertwines diagonal scaling with the scaling by the extended family. -/
@[simp↓]
theorem halfScale_halfBaseChangeEquiv (c : I → R) (x : S ⊗[R] Half χ hχ) :
    halfScale χₛ hχₛ (fun i => algebraMap R S (c i)) (halfBaseChangeEquiv S χ hχ x) =
      halfBaseChangeEquiv S χ hχ ((halfScale χ hχ c).toLinearMap.baseChange S x) := by
  simpa only [← halfBaseChangeEquiv_toLinearMap, AlgEquiv.toLinearMap_apply,
    AlgHom.toLinearMap_apply] using
    halfBaseChangeEquiv_naturality S χ hχ (halfBaseChangeHom S χ hχ).toLinearMap
      (halfScale χ hχ c).toLinearMap
      (halfScale χₛ hχₛ (fun i => algebraMap R S (c i))).toLinearMap
      (fun z => by simp [halfBaseChangeHom]) x

/-- Scalar extension identifies the augmentation with the extended augmentation. -/
@[simp↓]
theorem halfAugmentation_halfBaseChangeEquiv (x : S ⊗[R] Half χ hχ) :
    halfAugmentation χₛ hχₛ (halfBaseChangeEquiv S χ hχ x) =
      Algebra.TensorProduct.rid R S S ((halfAugmentation χ hχ).toLinearMap.baseChange S x) := by
  have hscalar : (Algebra.ofId R S).toLinearMap.liftBaseChange S =
      (Algebra.TensorProduct.rid R S S).toLinearMap := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro s r
    simp [Algebra.smul_def, mul_comm]
  simpa only [hscalar, AlgEquiv.toLinearMap_apply, AlgHom.toLinearMap_apply] using
    halfBaseChangeEquiv_naturality S χ hχ (Algebra.ofId R S).toLinearMap
      (halfAugmentation χ hχ).toLinearMap (halfAugmentation χₛ hχₛ).toLinearMap
      (fun z => by simp [halfBaseChangeHom]) x

end Half

end TauCeti
