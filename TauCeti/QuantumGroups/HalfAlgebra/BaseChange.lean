/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.FreeAlgebra.BaseChange
public import TauCeti.QuantumGroups.HalfAlgebra.Basic
public import TauCeti.QuantumGroups.HalfAlgebra.Reversal
public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
public import Mathlib.RingTheory.IsTensorProduct

import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree
import TauCeti.Algebra.FreeAlgebra
import TauCeti.Algebra.TensorProduct.BaseChange
import TauCeti.LinearAlgebra.BilinearForm.BaseChange
import TauCeti.RingTheory.TensorProduct.AlgEquiv
import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# Scalar extension of Lusztig's half algebra

The form on the free algebra commutes with scalar extension. Every coefficient map induces a
map of half algebras for symmetric parameters. For an injective coefficient map this embeds
the original half as the subalgebra generated over the original coefficients by the simple
generators. When the extended coefficient ring is free over the original ring, taking the
radical commutes with extension, giving a scalar-extension isomorphism. This identification
preserves the descended form, augmentation, skew derivatives and diagonal scalings.
For the same extensions, and without symmetry, elements satisfying the relations in the radical over
the original ring satisfy those over the extended ring
(`lift_one_tmul_eq_zero_of_mem_halfRadical`).
Without freeness, scalars that are independent over the original ring are independent over the
image of the original half (`LinearIndependent.eq_zero_of_sum_smul_halfMap_eq_zero`).

The parameters over the extended ring need not be written as images. If parameters `χ'` are the
images of `χ`, then an algebra map between the two half algebras which preserves the generators
commutes with the skew derivatives (`halfRemove_map_of_generator`,
`halfRemoveRight_map_of_generator`). Without a hypothesis on the parameters it commutes with the
reversal and intertwines diagonal scalings (`halfReverse_map_of_generator`,
`halfScale_map_of_generator`).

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
theorem diagScale_lift_ι (c : I → R) (x : FreeAlgebra R I) :
    diagScale (fun j => algebraMap R S (c j)) (extend x) = extend (diagScale c x) := by
  have h :
      ((diagScale (fun j => algebraMap R S (c j))).restrictScalars R).comp extend =
        (extend).comp (diagScale c) := by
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

/-- Extending coefficients sends the radical into the radical of the extended form. -/
theorem lift_ι_mem_halfRadical {x : FreeAlgebra R I} (hx : x ∈ halfRadical χ) :
    extend x ∈ halfRadical χₛ := by
  rw [mem_halfRadical] at hx ⊢
  intro y
  obtain ⟨z, rfl⟩ := (FreeAlgebra.baseChangeEquiv R S (X := I)).surjective y
  have hx' : FreeAlgebra.baseChangeEquiv R S (1 ⊗ₜ[R] x) = extend x := by simp
  rw [← hx', freePairing_baseChangeEquiv]
  induction z using TensorProduct.inductionOn with
  | tmul s w => simp [hx w]
  | add z w hz hw => simp [hz, hw]

/-- Along an injective coefficient map, radical membership is reflected by coefficient
extension. -/
theorem lift_ι_mem_halfRadical_iff (hinj : Function.Injective (algebraMap R S))
    (x : FreeAlgebra R I) :
    extend x ∈ halfRadical χₛ ↔ x ∈ halfRadical χ := by
  refine ⟨fun h => mem_halfRadical.mpr fun y => hinj ?_, lift_ι_mem_halfRadical S χ⟩
  simpa only [freePairing_lift_ι_lift_ι, map_zero] using mem_halfRadical.mp h (extend y)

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

variable [Module.Free R S] in
/-- Let `S` be free as an `R`-module. If the elements `g i` of an `R`-algebra satisfy the relations
in the radical of the form for `χ`, then the elements `1 ⊗ g i` of its extension to `S` satisfy the
relations in the radical of the form for the extended parameters. -/
theorem lift_one_tmul_eq_zero_of_mem_halfRadical {A : Type*} [Semiring A] [Algebra R A] {g : I → A}
    (hg : ∀ x ∈ halfRadical χ, FreeAlgebra.lift R g x = 0) {x : FreeAlgebra S I}
    (hx : x ∈ halfRadical χₛ) : FreeAlgebra.lift S (fun i => (1 : S) ⊗ₜ[R] g i) x = 0 := by
  obtain ⟨w, rfl⟩ := (FreeAlgebra.baseChangeEquiv R S (X := I)).surjective x
  let φ := (FreeAlgebra.lift S fun i => (1 : S) ⊗ₜ[R] g i).comp
    (FreeAlgebra.baseChangeEquiv R S).toAlgHom
  have hφ : (φ.restrictScalars R).comp Algebra.TensorProduct.includeRight =
      Algebra.TensorProduct.includeRight.comp (FreeAlgebra.lift R g) := by
    ext i
    simp [φ]
  have hle : (halfRadical χ).baseChange S ≤ LinearMap.ker φ.toLinearMap := by
    refine Submodule.baseChange_le_iff_le_comap.mpr fun y hy => ?_
    have h : φ (1 ⊗ₜ y) = 1 ⊗ₜ FreeAlgebra.lift R g y := DFunLike.congr_fun hφ y
    simpa [hg y hy] using h
  exact hle ((freeAlgebra_baseChangeEquiv_mem_halfRadical_iff S χ w).mp hx)

end Free

section Half

variable {R : Type*} (S : Type*) {I : Type*}
variable [CommRing R] [CommRing S] [Algebra R S] [DecidableEq I]
variable (χ : I → I → R)

local notation "χₛ" => fun i j => algebraMap R S (χ i j)
local notation "extend" => FreeAlgebra.lift R (FreeAlgebra.ι S : I → FreeAlgebra S I)

variable (hχ : ∀ i j, χ i j = χ j i)

local notation "hχₛ" => fun i j => congrArg (algebraMap R S) (hχ i j)

/-- Extending coefficients gives a homomorphism of half algebras. -/
def halfMap : Half χ hχ →ₐ[R] Half χₛ hχₛ :=
  halfLift χ hχ ((halfMk χₛ hχₛ).restrictScalars R |>.comp extend)
    fun x hx => by simpa only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, halfMk_eq_zero_iff]
      using lift_ι_mem_halfRadical S χ hx

/-- The coefficient map on half algebras acts by coefficient extension on representatives. -/
@[simp]
theorem halfMap_halfMk (x : FreeAlgebra R I) :
    halfMap S χ hχ (halfMk χ hχ x) = halfMk χₛ hχₛ (extend x) := by
  simp only [halfMap, halfLift_halfMk, AlgHom.comp_apply, AlgHom.restrictScalars_apply]

/-- The coefficient map sends each simple generator to its counterpart. -/
@[simp]
theorem halfMap_generator (i : I) :
    halfMap S χ hχ (halfGenerator χ hχ i) = halfGenerator χₛ hχₛ i := by
  rw [← halfMk_ι, halfMap_halfMk, lift_ι_apply, halfMk_ι]

/-- An injective map of coefficients induces an injection of half algebras. -/
theorem halfMap_injective (hinj : Function.Injective (algebraMap R S)) :
    Function.Injective (halfMap S χ hχ) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨y, rfl⟩ := halfMk_surjective χ hχ x
  simpa only [halfMap_halfMk, halfMk_eq_zero_iff, lift_ι_mem_halfRadical_iff S χ hinj] using hx

/-- The image of the coefficient map is the subalgebra generated over the original
coefficients by the simple generators. -/
theorem halfMap_range :
    (halfMap S χ hχ).range = Algebra.adjoin R (Set.range (halfGenerator χₛ hχₛ)) := by
  rw [← Algebra.map_top, ← adjoin_range_halfGenerator χ hχ, AlgHom.map_adjoin]
  simp only [← Set.range_comp, Function.comp_def, halfMap_generator]

/-- The descended pairing evaluated on two images is obtained by mapping the original value. -/
@[simp]
theorem halfPairing_halfMap (x y : Half χ hχ) :
    halfPairing χₛ hχₛ (halfMap S χ hχ x) (halfMap S χ hχ y) =
      algebraMap R S (halfPairing χ hχ x y) := by
  obtain ⟨x, rfl⟩ := halfMk_surjective χ hχ x
  obtain ⟨y, rfl⟩ := halfMk_surjective χ hχ y
  simp

/-- Coefficient extension intertwines the skew derivation adjoint to left multiplication. -/
@[simp↓]
theorem halfRemove_halfMap (i : I) (x : Half χ hχ) :
    halfRemove χₛ hχₛ i (halfMap S χ hχ x) = halfMap S χ hχ (halfRemove χ hχ i x) := by
  obtain ⟨z, rfl⟩ := halfMk_surjective χ hχ x
  simp only [halfMap_halfMk, halfRemove_halfMk, freeRemove_lift_ι]

/-- Coefficient extension intertwines the skew derivation adjoint to right multiplication. -/
@[simp↓]
theorem halfRemoveRight_halfMap (i : I) (x : Half χ hχ) :
    halfRemoveRight χₛ hχₛ i (halfMap S χ hχ x) =
      halfMap S χ hχ (halfRemoveRight χ hχ i x) := by
  obtain ⟨z, rfl⟩ := halfMk_surjective χ hχ x
  simp only [halfMap_halfMk, halfRemoveRight_halfMk, freeRemoveRight_lift_ι]

/-- Coefficient extension intertwines diagonal scaling with scaling by the extended family. -/
@[simp↓]
theorem halfScale_halfMap (c : I → R) (x : Half χ hχ) :
    halfScale χₛ hχₛ (fun i => algebraMap R S (c i)) (halfMap S χ hχ x) =
      halfMap S χ hχ (halfScale χ hχ c x) := by
  obtain ⟨z, rfl⟩ := halfMk_surjective χ hχ x
  simp only [halfMap_halfMk, halfScale_halfMk, diagScale_lift_ι]

/-- The augmentation of the coefficient-extension image is the extended augmentation value. -/
@[simp↓]
theorem halfAugmentation_halfMap (x : Half χ hχ) :
    halfAugmentation χₛ hχₛ (halfMap S χ hχ x) =
      algebraMap R S (halfAugmentation χ hχ x) := by
  obtain ⟨z, rfl⟩ := halfMk_surjective χ hχ x
  simp only [halfMap_halfMk, halfAugmentation_halfMk, algebraMapInv_lift_ι]

private theorem halfMap_liftEquiv_baseChange_halfMk (x : S ⊗[R] FreeAlgebra R I) :
    (halfMap S χ hχ).liftEquiv R S _ _ ((halfMk χ hχ).toLinearMap.baseChange S x) =
      halfMk χₛ hχₛ (FreeAlgebra.baseChangeEquiv R S x) := by
  have hfree : (extend).toLinearMap.liftBaseChange S =
      (FreeAlgebra.baseChangeEquiv R S).toLinearMap := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro s z
    simp
  have h := LinearMap.liftBaseChange_comp_baseChange S
    (h₂ := (halfMap S χ hχ).toLinearMap) (f := (halfMk χ hχ).toLinearMap)
    (f' := (halfMk χₛ hχₛ).toLinearMap) (h₁ := (extend).toLinearMap) (by
      apply LinearMap.ext
      intro z
      simp)
  rw [hfree] at h
  simpa only [← AlgHom.liftEquiv_toLinearMap, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    AlgEquiv.toLinearMap_apply] using LinearMap.congr_fun h x

variable {S χ hχ} in
/-- Scalars that are independent over `R` stay independent over the image of the half algebra. -/
theorem _root_.LinearIndependent.eq_zero_of_sum_smul_halfMap_eq_zero {κ : Type*} [Fintype κ]
    {t : κ → S} (ht : LinearIndependent R t) {z : κ → Half χ hχ}
    (hz : ∑ k, t k • halfMap S χ hχ (z k) = 0) : z = 0 := by
  funext k
  refine (halfPairing_nondegenerate χ hχ).1 (z k) fun y => ?_
  refine Fintype.linearIndependent_iff.1 ht (fun k => halfPairing χ hχ (z k) y) ?_ k
  have h := congrArg (fun w => halfPairing χₛ hχₛ w (halfMap S χ hχ y)) hz
  simp only [map_sum, map_smul, map_zero, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.zero_apply, halfPairing_halfMap] at h
  refine (Finset.sum_congr rfl fun k _ => ?_).trans h
  rw [smul_eq_mul, Algebra.smul_def, mul_comm]

variable [Module.Free R S]

/-- When the extended coefficient ring is free, the coefficient map exhibits scalar extension
of the half algebra. -/
theorem isBaseChange_halfMap :
    IsBaseChange S (halfMap S χ hχ).toLinearMap := by
  apply IsBaseChange.iff_liftEquiv_bijective.mpr
  let e := FreeAlgebra.baseChangeEquiv R S (X := I)
  let π := (halfMk χ hχ).toLinearMap.baseChange S
  have hπ : Function.Surjective π :=
    (halfMk χ hχ).toLinearMap.baseChange_surjective S (halfMk_surjective χ hχ)
  refine ⟨?_, ?_⟩
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨w, rfl⟩ := hπ x
    rw [halfMap_liftEquiv_baseChange_halfMk, halfMk_eq_zero_iff,
      freeAlgebra_baseChangeEquiv_mem_halfRadical_iff] at hx
    have hw : w ∈ LinearMap.ker π := by
      simpa [π, LinearMap.ker_baseChange] using hx
    exact LinearMap.mem_ker.mp hw
  · intro y
    obtain ⟨z, rfl⟩ := halfMk_surjective χₛ hχₛ y
    obtain ⟨w, rfl⟩ := e.surjective z
    exact ⟨π w, halfMap_liftEquiv_baseChange_halfMk S χ hχ w⟩

/-- The extension of a symmetric half algebra along a free scalar extension is the half
algebra for the extended parameter matrix. In particular this applies to any field extension. -/
def halfBaseChangeEquiv : S ⊗[R] Half χ hχ ≃ₐ[S] Half χₛ hχₛ :=
  (isBaseChange_halfMap S χ hχ).algEquiv

/-- The comparison of half algebras commutes with the quotient map after scalar extension. -/
@[simp]
theorem halfBaseChangeEquiv_baseChange_halfMk (x : S ⊗[R] FreeAlgebra R I) :
    halfBaseChangeEquiv S χ hχ ((halfMk χ hχ).toLinearMap.baseChange S x) =
      halfMk χₛ hχₛ (FreeAlgebra.baseChangeEquiv R S x) := by
  rw [← AlgEquiv.toAlgHom_apply, halfBaseChangeEquiv, IsBaseChange.toAlgHom_algEquiv]
  exact halfMap_liftEquiv_baseChange_halfMk S χ hχ x

/-- The half-algebra scalar extension isomorphism sends a pure tensor to a scaled image of
the coefficient map. -/
@[simp]
theorem halfBaseChangeEquiv_tmul (s : S) (x : Half χ hχ) :
    halfBaseChangeEquiv S χ hχ (s ⊗ₜ[R] x) = s • halfMap S χ hχ x :=
  (isBaseChange_halfMap S χ hχ).algEquiv_tmul s x

/-- The inverse scalar extension isomorphism sends a simple generator to its tensor with one. -/
@[simp]
theorem halfBaseChangeEquiv_symm_generator (i : I) :
    (halfBaseChangeEquiv S χ hχ).symm (halfGenerator χₛ hχₛ i) = 1 ⊗ₜ[R] halfGenerator χ hχ i := by
  exact (halfBaseChangeEquiv S χ hχ).symm_apply_eq.mpr
    (by simp only [halfBaseChangeEquiv_tmul, halfMap_generator, one_smul])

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
      (halfMap S χ hχ).toLinearMap.liftBaseChange S := by
  rw [← AlgHom.liftEquiv_toLinearMap, ← IsBaseChange.toAlgHom_algEquiv
    (isBaseChange_halfMap S χ hχ)]
  rfl

private theorem halfBaseChangeEquiv_naturality {M N : Type*}
    [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N] [Module S N]
    [IsScalarTower R S N] (g : M →ₗ[R] N)
    (f : Half χ hχ →ₗ[R] M) (f' : Half χₛ hχₛ →ₗ[S] N)
    (comm : ∀ z, g (f z) = f' (halfMap S χ hχ z))
    (x : S ⊗[R] Half χ hχ) :
    f' (halfBaseChangeEquiv S χ hχ x) = g.liftBaseChange S (f.baseChange S x) := by
  have h := LinearMap.liftBaseChange_comp_baseChange S
    (h₂ := g) (f := f) (f' := f') (h₁ := (halfMap S χ hχ).toLinearMap) (by
      apply LinearMap.ext
      intro z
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
    halfBaseChangeEquiv_naturality S χ hχ (halfMap S χ hχ).toLinearMap
      (halfRemove χ hχ i).toLinearMap (halfRemove χₛ hχₛ i).toLinearMap
      (fun z => (halfRemove_halfMap S χ hχ i z).symm) x

/-- Scalar extension intertwines the skew derivation adjoint to right multiplication. -/
@[simp↓]
theorem halfRemoveRight_halfBaseChangeEquiv (i : I) (x : S ⊗[R] Half χ hχ) :
    halfRemoveRight χₛ hχₛ i (halfBaseChangeEquiv S χ hχ x) =
      halfBaseChangeEquiv S χ hχ ((halfRemoveRight χ hχ i).baseChange S x) := by
  simpa only [← halfBaseChangeEquiv_toLinearMap, AlgEquiv.toLinearMap_apply] using
    halfBaseChangeEquiv_naturality S χ hχ (halfMap S χ hχ).toLinearMap
      (halfRemoveRight χ hχ i) (halfRemoveRight χₛ hχₛ i)
      (fun z => (halfRemoveRight_halfMap S χ hχ i z).symm) x

/-- Scalar extension intertwines diagonal scaling with the scaling by the extended family. -/
@[simp↓]
theorem halfScale_halfBaseChangeEquiv (c : I → R) (x : S ⊗[R] Half χ hχ) :
    halfScale χₛ hχₛ (fun i => algebraMap R S (c i)) (halfBaseChangeEquiv S χ hχ x) =
      halfBaseChangeEquiv S χ hχ ((halfScale χ hχ c).toLinearMap.baseChange S x) := by
  simpa only [← halfBaseChangeEquiv_toLinearMap, AlgEquiv.toLinearMap_apply,
    AlgHom.toLinearMap_apply] using
    halfBaseChangeEquiv_naturality S χ hχ (halfMap S χ hχ).toLinearMap
      (halfScale χ hχ c).toLinearMap
      (halfScale χₛ hχₛ (fun i => algebraMap R S (c i))).toLinearMap
      (fun z => (halfScale_halfMap S χ hχ c z).symm) x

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
      (fun z => (halfAugmentation_halfMap S χ hχ z).symm) x

end Half

section MapOfGenerator

variable {R S I : Type*} [CommRing R] [CommRing S] [Algebra R S] [DecidableEq I]
  {χ : I → I → R} {hχ : ∀ i j, χ i j = χ j i} {χ' : I → I → S} {hχ' : ∀ i j, χ' i j = χ' j i}
  {ρ : Half χ hχ →ₐ[R] Half χ' hχ'}

/-- If the parameters `χ'` are the images of `χ`, an algebra map of half algebras which preserves
the generators is `halfMap`. -/
private theorem eq_halfMap (hχχ' : ∀ i j, χ' i j = algebraMap R S (χ i j))
    (hρ : ∀ i, ρ (halfGenerator χ hχ i) = halfGenerator χ' hχ' i)
    {P : ∀ (χ' : I → I → S) (hχ' : ∀ i j, χ' i j = χ' j i),
      (Half χ hχ →ₐ[R] Half χ' hχ') → Prop}
    (hP : P _ (fun i j => congrArg (algebraMap R S) (hχ i j)) (halfMap S χ hχ)) : P χ' hχ' ρ := by
  obtain rfl : χ' = fun i j => algebraMap R S (χ i j) := funext₂ hχχ'
  obtain rfl : ρ = halfMap S χ hχ :=
    half_algHom_ext_generators χ hχ fun i => by rw [hρ, halfMap_generator]
  exact hP

variable (hχχ' : ∀ i j, χ' i j = algebraMap R S (χ i j))
  (hρ : ∀ i, ρ (halfGenerator χ hχ i) = halfGenerator χ' hχ' i)

include hχχ' hρ

/-- If the parameters `χ'` over `S` are the images of the parameters `χ` over `R`, an algebra map of
half algebras which preserves the generators commutes with `Rᵢ`. -/
theorem halfRemoveRight_map_of_generator (i : I) (x : Half χ hχ) :
    halfRemoveRight χ' hχ' i (ρ x) = ρ (halfRemoveRight χ hχ i x) :=
  eq_halfMap hχχ' hρ (P := fun χ' hχ' ρ =>
    halfRemoveRight χ' hχ' i (ρ x) = ρ (halfRemoveRight χ hχ i x)) (halfRemoveRight_halfMap ..)

/-- If the parameters `χ'` over `S` are the images of the parameters `χ` over `R`, an algebra map of
half algebras which preserves the generators commutes with `Lᵢ`. -/
theorem halfRemove_map_of_generator (i : I) (x : Half χ hχ) :
    halfRemove χ' hχ' i (ρ x) = ρ (halfRemove χ hχ i x) :=
  eq_halfMap hχχ' hρ (P := fun χ' hχ' ρ =>
    halfRemove χ' hχ' i (ρ x) = ρ (halfRemove χ hχ i x)) (halfRemove_halfMap ..)

omit hχχ' in
/-- An algebra map of half algebras which preserves the generators intertwines the diagonal scaling
by `c` over `R` with the diagonal scaling by the image of `c` in `S`. -/
theorem halfScale_map_of_generator {c : I → R} {c' : I → S}
    (hc : ∀ i, c' i = algebraMap R S (c i)) (x : Half χ hχ) :
    halfScale χ' hχ' c' (ρ x) = ρ (halfScale χ hχ c x) :=
  DFunLike.congr_fun (half_algHom_ext_generators χ hχ
    (f := ((halfScale χ' hχ' c').restrictScalars R).comp ρ) (g := ρ.comp (halfScale χ hχ c))
    fun i => by simp [hρ, hc, algebraMap_smul]) x

omit hχχ' in
/-- An algebra map of half algebras which preserves the generators commutes with the reversal. -/
theorem halfReverse_map_of_generator (x : Half χ hχ) :
    halfReverse χ' hχ' (ρ x) = ρ (halfReverse χ hχ x) := by
  have h : ((halfReverseOpHom χ' hχ').restrictScalars R).comp ρ =
      (AlgHom.op ρ).comp (halfReverseOpHom χ hχ) :=
    half_algHom_ext_generators χ hχ fun j => by simp [hρ]
  simpa using congrArg MulOpposite.unop (DFunLike.congr_fun h x)

end MapOfGenerator

section RingHom

variable {R S I : Type*} [CommRing R] [CommRing S] [DecidableEq I]
variable (χ : I → I → R) (hχ : ∀ i j, χ i j = χ j i)

/-- Extension of coefficients of half algebras along a ring homomorphism `τ`, as a ring
homomorphism: `halfMap` for the algebra structure given by `τ`. -/
def halfMapRingHom (τ : R →+* S) :
    Half χ hχ →+* Half (fun i j ↦ τ (χ i j)) (fun i j ↦ congrArg τ (hχ i j)) :=
  letI := τ.toAlgebra
  (halfMap S χ hχ).toRingHom

/-- Extension of coefficients along a ring homomorphism fixes the simple generators. -/
@[simp]
theorem halfMapRingHom_generator (τ : R →+* S) (i : I) :
    halfMapRingHom χ hχ τ (halfGenerator χ hχ i) = halfGenerator _ _ i :=
  let := τ.toAlgebra
  halfMap_generator S χ hχ i

/-- Extension of coefficients along `τ` acts by `τ` on scalars. -/
@[simp]
theorem halfMapRingHom_algebraMap (τ : R →+* S) (r : R) :
    halfMapRingHom χ hχ τ (algebraMap R _ r) = algebraMap S _ (τ r) := by
  let := τ.toAlgebra
  exact ((halfMap S χ hχ).commutes r).trans (IsScalarTower.algebraMap_apply R S _ r)

/-- For an `R`-algebra `S`, extension of coefficients along `algebraMap R S` is `halfMap`. -/
theorem halfMapRingHom_algebraMap_eq_halfMap [Algebra R S] :
    halfMapRingHom χ hχ (algebraMap R S) = (halfMap S χ hχ).toRingHom :=
  half_ringHom_ext χ hχ
    (fun r ↦ (halfMapRingHom_algebraMap χ hχ _ r).trans
      (((halfMap S χ hχ).commutes r).trans (IsScalarTower.algebraMap_apply R S _ r)).symm)
    fun i ↦ (halfMapRingHom_generator χ hχ _ i).trans (halfMap_generator S χ hχ i).symm

/-- `halfMapRingHom τ` is `halfMap` for the algebra structure given by `τ`. -/
private theorem halfMapRingHom_eq_halfMap (τ : R →+* S) (x : Half χ hχ) :
    halfMapRingHom χ hχ τ x =
      letI := τ.toAlgebra
      halfMap S χ hχ x := by
  let := τ.toAlgebra
  exact RingHom.congr_fun (halfMapRingHom_algebraMap_eq_halfMap χ hχ) x

/-- Extension of scalars along `τ` commutes with the left skew derivatives. -/
@[simp↓]
theorem halfRemove_halfMapRingHom (τ : R →+* S) (i : I) (x : Half χ hχ) :
    halfRemove (fun i j => τ (χ i j)) (fun i j => congrArg τ (hχ i j)) i
      (halfMapRingHom χ hχ τ x) = halfMapRingHom χ hχ τ (halfRemove χ hχ i x) := by
  let := τ.toAlgebra
  rw [halfMapRingHom_eq_halfMap, halfMapRingHom_eq_halfMap]
  exact halfRemove_halfMap S χ hχ i x

/-- Extension of scalars along `τ` commutes with the right skew derivatives. -/
@[simp↓]
theorem halfRemoveRight_halfMapRingHom (τ : R →+* S) (i : I) (x : Half χ hχ) :
    halfRemoveRight (fun i j => τ (χ i j)) (fun i j => congrArg τ (hχ i j)) i
      (halfMapRingHom χ hχ τ x) = halfMapRingHom χ hχ τ (halfRemoveRight χ hχ i x) := by
  let := τ.toAlgebra
  rw [halfMapRingHom_eq_halfMap, halfMapRingHom_eq_halfMap]
  exact halfRemoveRight_halfMap S χ hχ i x

/-- Extension of scalars along `τ` applies `τ` to the values of the form. -/
@[simp]
theorem halfPairing_halfMapRingHom (τ : R →+* S) (x y : Half χ hχ) :
    halfPairing (fun i j => τ (χ i j)) (fun i j => congrArg τ (hχ i j))
      (halfMapRingHom χ hχ τ x) (halfMapRingHom χ hχ τ y) = τ (halfPairing χ hχ x y) := by
  let := τ.toAlgebra
  rw [halfMapRingHom_eq_halfMap, halfMapRingHom_eq_halfMap]
  exact halfPairing_halfMap S χ hχ x y

end RingHom

end TauCeti
