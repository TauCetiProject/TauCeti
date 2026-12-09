/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import TauCeti.NumberTheory.NumberField.InfinitePlace.ArchimedeanWeight
public import TauCeti.RepresentationTheory.ClassicalGroups.SymmetricPower.Basic
public import TauCeti.RepresentationTheory.Tensor.Pi.Basic
import TauCeti.LinearAlgebra.PiTensorProduct.Basis.Basic

/-!
# Algebraic coefficient systems on subgroups of `SL₂(𝓞_F)`

Let `F` be a number field and `Γ` a subgroup of `SL₂(𝓞_F)`, for instance a congruence subgroup.
Every complex embedding `σ : F →+* ℂ` turns `Γ` into a group of complex matrices of determinant
one, by applying `σ` to the entries; this is the standard representation of `Γ` on `ℂ²` through
`σ`. For a tuple `t` of natural numbers indexed by the complex embeddings of `F`, the algebraic
coefficient system of weight `t` is the representation of `Γ` on
`V_t = ⨂_σ Sym^{t_σ}(ℂ²)`, on which `Γ` acts on the factor at `σ` through `σ`.

When `t` is the embedding tuple of an archimedean weight `κ`, the two conjugate embeddings of a
complex place carry the same exponent `n = κ_v / 2 - 1`, and their two factors form
`Sym^n(ℂ²) ⊗ conj Sym^n(ℂ²)`. For an imaginary quadratic field and the constant tuple `n` this is
the Bianchi coefficient system `E_n`. The group cohomology `H^i(Γ, V_t)` is the cohomology of the
arithmetic quotient with these coefficients, whose growth in `t` Fu's sharp bound controls.

## Main definitions

* `TauCeti.embeddingStdRep σ Γ`: the homomorphism `Γ → GL₂(ℂ)` applying `σ` to the entries.
* `TauCeti.weightRep Γ t`: the representation of `Γ` on `⨂_σ Sym^{t_σ}(ℂ²)`.

## Main results

* `TauCeti.det_embeddingStdRep`: the matrices of `embeddingStdRep σ Γ` have determinant one.
* `TauCeti.weightRep_ρ_apply_tprod`: `γ` acts on a pure tensor `⨂_σ v_σ` by
  `⨂_σ Sym^{t_σ}(σ(γ)) v_σ`.
* `TauCeti.finrank_weightRep`: `dim V_t = ∏_σ (t_σ + 1)`.
* `TauCeti.weightRep_ρ_of_coe_eq_neg_one`: `-1 ∈ Γ` acts on `V_t` by `(-1) ^ ∑_σ t_σ`.
* `TauCeti.weightRep_zero_ρ`: at `t = 0` the action is trivial on a one-dimensional space.
* `TauCeti.finrank_weightRep_embeddingTuple_le`: the coefficient system of an archimedean weight
  `κ` has dimension at most `Δ(κ)`.

## References

* W. Fu, *Sharp bounds for multiplicities of Bianchi modular forms*, Ann. of Math. (2) 200
  (2024), 123–152, §1 and §7.
* S. Marshall, *Bounds for the multiplicities of cohomological automorphic forms on `GL₂`*, Ann.
  of Math. (2) 175 (2012), 1629–1651, §2.
-/

public section

open Matrix NumberField
open scoped MatrixGroups TensorProduct

namespace TauCeti

variable {F : Type*} [Field F]

/-- The standard representation on `ℂ²` of a subgroup `Γ` of `SL₂(𝓞_F)` through the complex
embedding `σ : F →+* ℂ`: a matrix of `Γ` acts by the matrix obtained by applying `σ` to its
entries. -/
noncomputable def embeddingStdRep (σ : F →+* ℂ) (Γ : Subgroup SL(2, 𝓞 F)) : Γ →* GL (Fin 2) ℂ :=
  SpecialLinearGroup.toGL.comp
    ((SpecialLinearGroup.map (σ.comp (algebraMap (𝓞 F) F))).comp Γ.subtype)

variable (σ : F →+* ℂ) {Γ : Subgroup SL(2, 𝓞 F)}

/-- The entries of `embeddingStdRep σ Γ γ` are the `σ`-images of the entries of `γ`. -/
@[simp]
theorem coe_embeddingStdRep_apply (γ : Γ) (i j : Fin 2) :
    (embeddingStdRep σ Γ γ : Matrix (Fin 2) (Fin 2) ℂ) i j = σ ((γ : SL(2, 𝓞 F)) i j) :=
  (rfl)

/-- The matrices of `embeddingStdRep σ Γ` have determinant one. -/
@[simp]
theorem det_embeddingStdRep (γ : Γ) :
    (embeddingStdRep σ Γ γ : Matrix (Fin 2) (Fin 2) ℂ).det = 1 :=
  (SpecialLinearGroup.map (σ.comp (algebraMap (𝓞 F) F)) (γ : SL(2, 𝓞 F))).prop

/-- The element `-1` of `Γ` acts on `ℂ²` by `-1` through every embedding. -/
theorem embeddingStdRep_of_coe_eq_neg_one {γ : Γ} (hγ : (γ : SL(2, 𝓞 F)) = -1) :
    embeddingStdRep σ Γ γ = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hγ]

/-- The algebraic coefficient system `V_t = ⨂_σ Sym^{t_σ}(ℂ²)` of weight `t`, indexed by the
complex embeddings `σ` of `F`, on which a subgroup `Γ ≤ SL₂(𝓞_F)` acts on the factor at `σ`
through `σ`. The tuple `t` is arbitrary: conjugate embeddings may carry different exponents. -/
@[expose]
noncomputable def weightRep (Γ : Subgroup SL(2, 𝓞 F)) (t : (F →+* ℂ) → ℕ) : Rep ℂ Γ :=
  Rep.of (X := ⨂[ℂ] σ : F →+* ℂ, Sym[ℂ]^(t σ) (Fin 2 → ℂ))
    (Representation.piTensorProduct fun σ ↦ (symPowerRep ℂ 2 (t σ)).comp (embeddingStdRep σ Γ))

variable (Γ) (t : (F →+* ℂ) → ℕ)

/-- An element of `Γ` acts on `V_t` by the tensor product of its symmetric powers through the
embeddings of `F`. -/
theorem weightRep_ρ_apply (γ : Γ) :
    (weightRep Γ t).ρ γ =
      PiTensorProduct.map fun σ ↦ symPowerRep ℂ 2 (t σ) (embeddingStdRep σ Γ γ) :=
  Representation.piTensorProduct_apply _ γ

/-- An element `γ` of `Γ` acts on a pure tensor `⨂_σ v_σ` by `⨂_σ Sym^{t_σ}(σ(γ)) v_σ`. -/
@[simp]
theorem weightRep_ρ_apply_tprod (γ : Γ) (v : ∀ σ : F →+* ℂ, Sym[ℂ]^(t σ) (Fin 2 → ℂ)) :
    (weightRep Γ t).ρ γ (PiTensorProduct.tprod ℂ v) =
      PiTensorProduct.tprod ℂ fun σ ↦ symPowerRep ℂ 2 (t σ) (embeddingStdRep σ Γ γ) (v σ) :=
  Representation.piTensorProduct_apply_tprod _ γ v

/-- The coefficient system of weight `0` is the trivial representation: every `Sym⁰(ℂ²)` is a line
on which `Γ` acts trivially, so `V_0` is the one-dimensional trivial representation. -/
theorem weightRep_zero_ρ : (weightRep Γ 0).ρ = 1 := by
  ext γ : 1
  -- the exponent `(0 : (F →+* ℂ) → ℕ) σ` reduces to `0`, where `Sym⁰` carries the trivial action
  have h (σ : F →+* ℂ) :
      symPowerRep ℂ 2 ((0 : (F →+* ℂ) → ℕ) σ) (embeddingStdRep σ Γ γ) = 1 :=
    DFunLike.congr_fun (Representation.symmetricPower_zero (stdRep ℂ 2)) _
  rw [weightRep_ρ_apply]
  simp_rw [h]
  exact PiTensorProduct.map_one

variable [NumberField F]

/-- The coefficient system `V_t` has dimension `∏_σ (t_σ + 1)`. -/
@[simp]
theorem finrank_weightRep : Module.finrank ℂ (weightRep Γ t) = ∏ σ, (t σ + 1) := by
  -- the carrier of `weightRep Γ t` is by definition the tensor product of the symmetric powers
  change Module.finrank ℂ (⨂[ℂ] σ : F →+* ℂ, Sym[ℂ]^(t σ) (Fin 2 → ℂ)) = _
  simp [SymmetricPower.finrank_eq, Nat.multichoose_two]

/-- An element `γ` of `Γ` equal to `-1` in `SL₂(𝓞_F)` acts on `V_t` by `(-1) ^ ∑_σ t_σ`. -/
theorem weightRep_ρ_of_coe_eq_neg_one {γ : Γ} (hγ : (γ : SL(2, 𝓞 F)) = -1) :
    (weightRep Γ t).ρ γ = (-1 : ℂ) ^ (∑ σ, t σ) • LinearMap.id := by
  have hs : (-1 : GL (Fin 2) ℂ) = GeneralLinearGroup.scalar (Fin 2) (-1) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [weightRep_ρ_apply]
  -- the carrier of `weightRep Γ t` is by definition the tensor product of the symmetric powers
  change _ = (-1 : ℂ) ^ (∑ σ, t σ) •
    (LinearMap.id : (⨂[ℂ] σ : F →+* ℂ, Sym[ℂ]^(t σ) (Fin 2 → ℂ)) →ₗ[ℂ] _)
  refine PiTensorProduct.ext (MultilinearMap.ext fun v ↦ ?_)
  simp only [LinearMap.compMultilinearMap_apply, PiTensorProduct.map_tprod,
    embeddingStdRep_of_coe_eq_neg_one _ hγ, hs, symPowerRep_scalar, Units.val_neg, Units.val_one,
    MultilinearMap.map_smul_univ, RingHom.id_apply, Finset.prod_pow_eq_pow_sum,
    LinearMap.smul_apply, LinearMap.id_apply]

/-- The coefficient system of an archimedean weight `κ` has dimension at most `Δ(κ)`. -/
theorem finrank_weightRep_embeddingTuple_le (κ : ArchimedeanWeight F) :
    Module.finrank ℂ (weightRep Γ κ.embeddingTuple) ≤ κ.delta := by
  rw [finrank_weightRep]
  exact κ.prod_embeddingTuple_add_one_le_delta

end TauCeti
