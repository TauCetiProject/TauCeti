/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.Normalization

import Mathlib.Data.Finsupp.Order
import TauCeti.LinearAlgebra.TensorProduct.Separation

/-!
# The canonical element of Lusztig's form

Let `f` be the half algebra of a symmetric braiding `χ` over a field, with Lusztig's form `B` whose
generator norms `cᵢ = B(θᵢ, θᵢ)` are nonzero. The form is nondegenerate on each multidegree
component `f_ν`, which is finite-dimensional, so it has a canonical element

`Θ_ν = ∑_b b* ⊗ b ∈ f_ν ⊗ f_ν`,

where `b` runs over a basis of `f_ν` and `b*` over the dual basis. Lusztig's quasi-`R`-matrix is
built from these elements by placing the two factors in the two halves of the quantum group; its
component of degree `ν` also carries a sign and a power of the parameter depending on `ν`, which
are not part of `Θ_ν`. The quantum Casimir is also built from the `Θ_ν`.

## Main definitions

* `TauCeti.halfCanonicalElement χ hχ c hc ν`: the canonical element `Θ_ν`.

## Main results

* `TauCeti.halfCanonicalElement_eq_sum`: `Θ_ν` is computed by every basis of `f_ν`.
* `TauCeti.lid_rTensor_halfCanonicalElement`: contracting the first factor with `x` gives the
  degree-`ν` component of `x`.
* `TauCeti.comm_halfCanonicalElement`: `Θ_ν` is symmetric.
* `TauCeti.rTensor_halfRemove_halfCanonicalElement` and
  `TauCeti.rTensor_halfRemoveRight_halfCanonicalElement`: the skew derivatives of the first factor
  are multiplications by generators on the second,
  `cᵢ (Lᵢ ⊗ 1) Θ_(ν + αᵢ) = (1 ⊗ θᵢ ·) Θ_ν` and `cᵢ (Rᵢ ⊗ 1) Θ_(ν + αᵢ) = (1 ⊗ · θᵢ) Θ_ν`.
  The versions ending in `_eq_zero` treat the degrees in which `αᵢ` does not occur.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §4.1 and §6.1.
* T. Tanisaki, *Modules over quantized coordinate algebras and PBW-bases*, §4.
-/

public section

noncomputable section

namespace TauCeti

open TensorProduct

variable {K I : Type*} [Field K] [DecidableEq I]
  (χ : I → I → K) (hχ : ∀ i j, χ i j = χ j i) (c : I → K) (hc : ∀ i, IsUnit (c i))

local notation "B" => halfPairingWithNorms χ hχ c
local notation "V" => halfGradedPiece χ hχ
local notation "π" => GradedAlgebra.proj (halfGradedPiece χ hχ)

/-- The canonical element `Θ_ν = ∑_b b* ⊗ b` of the form with generator norms `c` on the
multidegree component `ν`. -/
def halfCanonicalElement (ν : I →₀ ℕ) : Half χ hχ ⊗[K] Half χ hχ :=
  ∑ i, ((B).restrict (V ν)).dualBasis (halfPairingWithNorms_restrict_nondegenerate χ hχ c hc ν)
    (Module.finBasis K (V ν)) i ⊗ₜ[K] (Module.finBasis K (V ν) i : Half χ hχ)

variable {χ hχ c}

/-- Contracting the first factor of `∑ b* ⊗ b` with `x` gives the degree-`ν` component of `x`. -/
private theorem lid_rTensor_sum_dualBasis {ν : I →₀ ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (b : Module.Basis κ K (V ν)) (x : Half χ hχ) :
    TensorProduct.lid K _ ((B x).rTensor (Half χ hχ)
      (∑ i, ((B).restrict (V ν)).dualBasis
        (halfPairingWithNorms_restrict_nondegenerate χ hχ c hc ν) b i ⊗ₜ[K] (b i : Half χ hχ))) =
      π ν x := by
  have hB := halfPairingWithNorms_restrict_nondegenerate χ hχ c hc ν
  simp only [map_sum, LinearMap.rTensor_tmul, TensorProduct.lid_tmul]
  induction x using DirectSum.Decomposition.inductionOn (V) with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, LinearMap.add_apply, add_smul, Finset.sum_add_distrib, hx, hy]
  | @homogeneous μ x =>
    by_cases h : μ = ν
    · subst h
      have hr (i : κ) : B x (((B).restrict (V μ)).dualBasis hB b i : Half χ hχ) = b.repr x i := by
        rw [(isSymm_halfPairingWithNorms χ hχ c).eq]
        change (B).restrict (V μ) (((B).restrict (V μ)).dualBasis hB b i) x = _
        conv_lhs => rw [← b.sum_repr x]
        simp only [map_sum, map_smul, LinearMap.BilinForm.apply_dualBasis_left, smul_eq_mul,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      simp only [hr, GradedAlgebra.proj_apply, DirectSum.decompose_coe, DirectSum.of_eq_same]
      exact_mod_cast congrArg Subtype.val (b.sum_repr x)
    · rw [GradedAlgebra.proj_apply, DirectSum.decompose_of_mem_ne (V) x.property h]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [halfPairingWithNorms_eq_zero_of_mem_halfGradedPiece_of_ne χ hχ c h x.property
        (Subtype.property _), zero_smul]

/-- **The reproducing property.** Contracting the first factor of `Θ_ν` with `x` gives the
degree-`ν` component of `x`. -/
@[simp]
theorem lid_rTensor_halfCanonicalElement (ν : I →₀ ℕ) (x : Half χ hχ) :
    TensorProduct.lid K _ ((B x).rTensor (Half χ hχ) (halfCanonicalElement χ hχ c hc ν)) =
      π ν x :=
  lid_rTensor_sum_dualBasis hc _ x

include hc in
/-- Two tensors with the same contractions of the first factor are equal. -/
private theorem eq_of_forall_lid_rTensor_eq {s t : Half χ hχ ⊗[K] Half χ hχ}
    (h : ∀ x, TensorProduct.lid K _ ((B x).rTensor (Half χ hχ) s) =
      TensorProduct.lid K _ ((B x).rTensor (Half χ hχ) t)) : s = t := by
  rw [← sub_eq_zero]
  refine tensor_eq_zero_of_forall_rTensor_eq_zero (fun x => B x)
    (halfPairingWithNorms_nondegenerate χ hχ c hc).2 _ fun x => ?_
  rw [map_sub, sub_eq_zero]
  exact (TensorProduct.lid K _).injective (h x)

/-- The reproducing property characterizes `Θ_ν`. -/
theorem eq_halfCanonicalElement_iff {ν : I →₀ ℕ} {t : Half χ hχ ⊗[K] Half χ hχ} :
    t = halfCanonicalElement χ hχ c hc ν ↔
      ∀ x, TensorProduct.lid K _ ((B x).rTensor (Half χ hχ) t) = π ν x :=
  ⟨by rintro rfl; simp, fun h => eq_of_forall_lid_rTensor_eq hc fun x => by simp [h]⟩

/-- The canonical element is computed by every basis of the multidegree component. -/
theorem halfCanonicalElement_eq_sum {ν : I →₀ ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (b : Module.Basis κ K (V ν)) :
    halfCanonicalElement χ hχ c hc ν =
      ∑ i, (((B).restrict (V ν)).dualBasis
        (halfPairingWithNorms_restrict_nondegenerate χ hχ c hc ν) b i : Half χ hχ) ⊗ₜ[K]
          (b i : Half χ hχ) :=
  ((eq_halfCanonicalElement_iff hc).mpr (lid_rTensor_sum_dualBasis hc b)).symm

/-- In degree zero the canonical element is `1 ⊗ 1`. -/
@[simp]
theorem halfCanonicalElement_zero : halfCanonicalElement χ hχ c hc 0 = 1 ⊗ₜ[K] 1 := by
  refine ((eq_halfCanonicalElement_iff hc).mpr fun x => ?_).symm
  rw [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, halfPairingWithNorms_one_right]
  induction x using DirectSum.Decomposition.inductionOn (V) with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, add_smul, hx, hy]
  | @homogeneous μ x =>
    by_cases h : μ = 0
    · subst h
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp
        ((halfGradedPiece_zero χ hχ).le x.property)
      rw [GradedAlgebra.proj_apply, DirectSum.decompose_of_mem_same _ x.property, ← hr]
      simp
    · rw [GradedAlgebra.proj_apply, DirectSum.decompose_of_mem_ne (V) x.property h,
        halfAugmentation_eq_zero_of_mem χ hχ h x.property, zero_smul]

/-- The canonical element is symmetric. -/
@[simp]
theorem comm_halfCanonicalElement (ν : I →₀ ℕ) :
    TensorProduct.comm K _ _ (halfCanonicalElement χ hχ c hc ν) =
      halfCanonicalElement χ hχ c hc ν := by
  classical
  have hB := halfPairingWithNorms_restrict_nondegenerate χ hχ c hc ν
  have hs : ((B).restrict (V ν)).IsSymm :=
    ⟨fun x y => (isSymm_halfPairingWithNorms χ hχ c).eq (x : Half χ hχ) y⟩
  conv_lhs => rw [halfCanonicalElement_eq_sum hc
    (((B).restrict (V ν)).dualBasis hB (Module.finBasis K (V ν))),
    LinearMap.BilinForm.dualBasis_involutive hB hs]
  rw [halfCanonicalElement_eq_sum hc (Module.finBasis K (V ν)), map_sum]
  simp only [TensorProduct.comm_tmul]

/-- Left multiplication by `θᵢ` shifts the multidegree projections. -/
private theorem proj_generator_mul (ν : I →₀ ℕ) (i : I) (x : Half χ hχ) :
    π (ν + Finsupp.single i 1) (halfGenerator χ hχ i * x) = halfGenerator χ hχ i * π ν x := by
  let : AddLeftCancelMonoid (I →₀ ℕ) := { add_left_cancel := fun _ _ _ => add_left_cancel }
  rw [add_comm, GradedAlgebra.proj_apply, GradedAlgebra.proj_apply,
    DirectSum.coe_decompose_mul_add_of_left_mem _ (halfGenerator_mem_halfGradedPiece χ hχ i)]

/-- Right multiplication by `θᵢ` shifts the multidegree projections. -/
private theorem proj_mul_generator (ν : I →₀ ℕ) (i : I) (x : Half χ hχ) :
    π (ν + Finsupp.single i 1) (x * halfGenerator χ hχ i) = π ν x * halfGenerator χ hχ i := by
  let : AddRightCancelMonoid (I →₀ ℕ) := { add_right_cancel := fun _ _ _ => add_right_cancel }
  rw [GradedAlgebra.proj_apply, GradedAlgebra.proj_apply,
    DirectSum.coe_decompose_mul_add_of_right_mem _ (halfGenerator_mem_halfGradedPiece χ hχ i)]

/-- A left multiple of `θᵢ` has no component in a degree not involving `αᵢ`. -/
private theorem proj_generator_mul_eq_zero {ν : I →₀ ℕ} {i : I} (hν : ν i = 0) (x : Half χ hχ) :
    π ν (halfGenerator χ hχ i * x) = 0 := by
  rw [GradedAlgebra.proj_apply]
  exact DirectSum.coe_decompose_mul_of_left_mem_of_not_le _
    (halfGenerator_mem_halfGradedPiece χ hχ i) (by simp [hν])

/-- A right multiple of `θᵢ` has no component in a degree not involving `αᵢ`. -/
private theorem proj_mul_generator_eq_zero {ν : I →₀ ℕ} {i : I} (hν : ν i = 0) (x : Half χ hχ) :
    π ν (x * halfGenerator χ hχ i) = 0 := by
  rw [GradedAlgebra.proj_apply]
  exact DirectSum.coe_decompose_mul_of_right_mem_of_not_le _
    (halfGenerator_mem_halfGradedPiece χ hχ i) (by simp [hν])

/-- Contracting `cᵢ (Lᵢ ⊗ 1) Θ_ν` with `x` gives the degree-`ν` component of `θᵢ x`. -/
private theorem lid_rTensor_smul_halfRemove (ν : I →₀ ℕ) (i : I) (x : Half χ hχ) :
    TensorProduct.lid K _ ((B x).rTensor (Half χ hχ)
      (c i • (halfRemove χ hχ i).toLinearMap.rTensor (Half χ hχ)
        (halfCanonicalElement χ hχ c hc ν))) = π ν (halfGenerator χ hχ i * x) := by
  have h : c i • (B x) ∘ₗ (halfRemove χ hχ i).toLinearMap = B (halfGenerator χ hχ i * x) :=
    LinearMap.ext fun y => by simp
  rw [map_smul, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp, ← LinearMap.smul_apply,
    ← LinearMap.rTensor_smul, h, lid_rTensor_halfCanonicalElement]

/-- Contracting `cᵢ (Rᵢ ⊗ 1) Θ_ν` with `x` gives the degree-`ν` component of `x θᵢ`. -/
private theorem lid_rTensor_smul_halfRemoveRight (ν : I →₀ ℕ) (i : I) (x : Half χ hχ) :
    TensorProduct.lid K _ ((B x).rTensor (Half χ hχ)
      (c i • (halfRemoveRight χ hχ i).rTensor (Half χ hχ)
        (halfCanonicalElement χ hχ c hc ν))) = π ν (x * halfGenerator χ hχ i) := by
  have h : c i • (B x) ∘ₗ halfRemoveRight χ hχ i = B (x * halfGenerator χ hχ i) :=
    LinearMap.ext fun y => by simp [halfPairingWithNorms_mul_generator_left]
  rw [map_smul, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp, ← LinearMap.smul_apply,
    ← LinearMap.rTensor_smul, h, lid_rTensor_halfCanonicalElement]

/-- **The left skew derivative on the first factor is left multiplication on the second**:
`cᵢ (Lᵢ ⊗ 1) Θ_(ν + αᵢ) = (1 ⊗ θᵢ ·) Θ_ν`. -/
theorem rTensor_halfRemove_halfCanonicalElement (ν : I →₀ ℕ) (i : I) :
    c i • (halfRemove χ hχ i).toLinearMap.rTensor (Half χ hχ)
        (halfCanonicalElement χ hχ c hc (ν + Finsupp.single i 1)) =
      (LinearMap.mulLeft K (halfGenerator χ hχ i)).lTensor (Half χ hχ)
        (halfCanonicalElement χ hχ c hc ν) := by
  refine eq_of_forall_lid_rTensor_eq hc fun x => ?_
  rw [lid_rTensor_smul_halfRemove, proj_generator_mul,
    ← lid_rTensor_halfCanonicalElement hc ν x]
  generalize halfCanonicalElement χ hχ c hc ν = t
  induction t with
  | tmul a b => simp
  | add a b ha hb => simp only [map_add, mul_add, ha, hb]

/-- **The right skew derivative on the first factor is right multiplication on the second**:
`cᵢ (Rᵢ ⊗ 1) Θ_(ν + αᵢ) = (1 ⊗ · θᵢ) Θ_ν`. -/
theorem rTensor_halfRemoveRight_halfCanonicalElement (ν : I →₀ ℕ) (i : I) :
    c i • (halfRemoveRight χ hχ i).rTensor (Half χ hχ)
        (halfCanonicalElement χ hχ c hc (ν + Finsupp.single i 1)) =
      (LinearMap.mulRight K (halfGenerator χ hχ i)).lTensor (Half χ hχ)
        (halfCanonicalElement χ hχ c hc ν) := by
  refine eq_of_forall_lid_rTensor_eq hc fun x => ?_
  rw [lid_rTensor_smul_halfRemoveRight, proj_mul_generator,
    ← lid_rTensor_halfCanonicalElement hc ν x]
  generalize halfCanonicalElement χ hχ c hc ν = t
  induction t with
  | tmul a b => simp
  | add a b ha hb => simp only [map_add, add_mul, ha, hb]

/-- The left skew derivative `Lᵢ` kills the first factor of `Θ_ν` when `αᵢ` does not occur in
`ν`. -/
theorem rTensor_halfRemove_halfCanonicalElement_eq_zero {ν : I →₀ ℕ} {i : I} (hν : ν i = 0) :
    (halfRemove χ hχ i).toLinearMap.rTensor (Half χ hχ) (halfCanonicalElement χ hχ c hc ν) = 0 := by
  refine (hc i).smul_left_cancel.mp <| eq_of_forall_lid_rTensor_eq hc fun x => ?_
  rw [lid_rTensor_smul_halfRemove,
    proj_generator_mul_eq_zero hν]
  simp

/-- The right skew derivative `Rᵢ` kills the first factor of `Θ_ν` when `αᵢ` does not occur in
`ν`. -/
theorem rTensor_halfRemoveRight_halfCanonicalElement_eq_zero {ν : I →₀ ℕ} {i : I}
    (hν : ν i = 0) :
    (halfRemoveRight χ hχ i).rTensor (Half χ hχ) (halfCanonicalElement χ hχ c hc ν) = 0 := by
  refine (hc i).smul_left_cancel.mp <| eq_of_forall_lid_rTensor_eq hc fun x => ?_
  rw [lid_rTensor_smul_halfRemoveRight,
    proj_mul_generator_eq_zero hν]
  simp

end TauCeti
