/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.DeterminantLine.Gluing
import TauCeti.LinearAlgebra.Determinant.Surjective
import TauCeti.RingTheory.PicardGroup.Contraction

/-!
# Stabilizer-first determinant lines and the sign of gluing

Let `D : E → F` be an operator with finite-dimensional kernel, stabilized by finitely many
directions `ι : V → F` so that `D.coprod ι : E × V → F` is onto, with kernel `K`. The normalized
stabilization isomorphism `det K ⊗ (det V)^* ≃ det D`
(`ContinuousLinearMap.detLineStabilizationEquiv`) puts the stabilizing directions last. In Floer
theory the moduli space cut out by a stabilized operator is usually oriented with the stabilizing
directions first, through

`det V ⊗ det D ≃ det K`.

This file defines that isomorphism (`ContinuousLinearMap.detLineStabilizerFirstEquiv`): it contracts
`det V` against `(det V)^*` and multiplies by the sign `(-1) ^ (dim V * ind D)` of moving `V` past a
space of dimension `ind D`. The sign is the one that makes it the evident isomorphism for a
surjective `D`: then `0 → ker D → K → V → 0` is exact, and the isomorphism sends the exterior
product of a basis of `V`, tensored with that of a basis of `ker D`, to the exterior product of
lifts of the first basis followed by the second, with no sign
(`coe_detLineStabilizerFirstEquiv_tmul_detLineEquivOfSurjective_symm`, in the namespace
`ContinuousLinearMap`).

**The sign of gluing.** Let `D₁`, `D₂` and `D` be stabilized by `V₁`, `V₂` and `V₁ × V₂`, with
stabilized kernels `K₁`, `K₂` and `K`, and let `g : K₁ × K₂ ≃ K` be a gluing isomorphism. It glues
the determinant lines of the operators themselves, by `det D₁ ⊗ det D₂ ≃ det D`
(`ContinuousLinearMap.detLineGluingEquiv`), and those of the stabilized kernels, by
`det K₁ ⊗ det K₂ ≃ det (K₁ × K₂) ≃ det K`. Stabilizer first, the two ways around the square

`det V₁ ⊗ det D₁ ⊗ det V₂ ⊗ det D₂ → det K`

differ by the sign `(-1) ^ (dim V₂ * ind D₁)` of moving `V₂` past `det D₁`
(`ContinuousLinearMap.detLineStabilizerFirstEquiv_detLineGluingEquiv`). So orientations of the
determinant lines which are coherent for gluing orient the spaces of solutions of the stabilized
problems coherently only up to this sign. It is `1` when the second piece is not stabilized or the
first has even index.

The index of `D₁` enters only through its parity, and the exponents are written with
`dim ker D₁ + dim coker D₁` in place of `ind D₁`, as in
`ContinuousLinearMap.detLineGluingEquiv_comm`.

## Main definitions

* `ContinuousLinearMap.detLineStabilizerFirstEquiv`: the isomorphism `det V ⊗ det D ≃ det K`.

## Main results

* `ContinuousLinearMap.detLineStabilizerFirstEquiv_tmul`: its value through the stabilizer-last
  isomorphism `ContinuousLinearMap.detLineStabilizationEquiv`.
* `coe_detLineStabilizerFirstEquiv_tmul_detLineEquivOfSurjective_symm`, in the namespace
  `ContinuousLinearMap`: its value on exterior products, for a surjective operator.
* `ContinuousLinearMap.detLineStabilizerFirstEquiv_detLineGluingEquiv`: the sign
  `(-1) ^ (dim V₂ * ind D₁)` of stabilizer-first gluing.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Section 3.1 and Lemma 3.1 (the
  stabilizer-first convention and the sign of gluing).
* A. Floer and H. Hofer, *Coherent orientations for periodic orbit problems in symplectic
  geometry*, Math. Z. 212 (1993), 13–38 (gluing of determinant lines of stabilized operators).
-/

public section

open Module TensorProduct

namespace ContinuousLinearMap

-- Stabilized kernels `(D₁.coprod D₂).ker` are finite-dimensional when `D₁.ker` and `Λ` are.
attribute [local instance] finiteDimensional_ker_coprod

section Stabilization

variable {𝕜 E Λ F : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup Λ] [Module 𝕜 Λ] [TopologicalSpace Λ] [AddCommGroup F] [Module 𝕜 F]
  [TopologicalSpace F] [ContinuousAdd F] {D₁ : E →L[𝕜] F} {D₂ : Λ →L[𝕜] F}
  [FiniteDimensional 𝕜 D₁.ker] [FiniteDimensional 𝕜 Λ]

variable (D₁ D₂) in
/-- **The stabilizer-first determinant line of a stabilized operator.** If `D₁.coprod D₂` is onto,
with kernel `K`, for a finite-dimensional stabilizing space `Λ`, this is the isomorphism
`det Λ ⊗ det D₁ ≃ det K`: read `det D₁` as `det K ⊗ (det Λ)^*` by the normalized stabilization
isomorphism `ContinuousLinearMap.detLineStabilizationEquiv`, contract `det Λ` with its dual, and
multiply by the sign `(-1) ^ (dim Λ * ind D₁)`, written as
`(-1) ^ (dim Λ * (dim ker D₁ + dim coker D₁))`. The sign moves `Λ` from the last place to the
first. For surjective `D₁` the result is the exterior product of lifts of a basis of `Λ` followed by
a basis of `ker D₁`
(`ContinuousLinearMap.coe_detLineStabilizerFirstEquiv_tmul_detLineEquivOfSurjective_symm`). -/
noncomputable def detLineStabilizerFirstEquiv (h : Function.Surjective (D₁.coprod D₂)) :
    TauCeti.detLine 𝕜 Λ ⊗[𝕜] (D₁ : E →ₗ[𝕜] F).detLine ≃ₗ[𝕜]
      TauCeti.detLine 𝕜 (D₁.coprod D₂).ker :=
  ((detLineStabilizationEquiv D₁ D₂ h).symm ≪≫ₗ TensorProduct.comm 𝕜 _ _).lTensor _ ≪≫ₗ
    Module.Invertible.leftCancelDualEquiv 𝕜 _ _ ≪≫ₗ
    LinearEquiv.smulOfUnit
      ((-1) ^ (finrank 𝕜 Λ * (finrank 𝕜 D₁.ker + finrank 𝕜 (F ⧸ D₁.range))))

/-- The stabilizer-first isomorphism sends `c ⊗ x`, where `x ∈ det D₁` is the image of `k ⊗ φ` under
the stabilizer-last isomorphism `ContinuousLinearMap.detLineStabilizationEquiv`, to `φ c • k` times
the sign `(-1) ^ (dim Λ * ind D₁)`. -/
@[simp]
theorem detLineStabilizerFirstEquiv_tmul (h : Function.Surjective (D₁.coprod D₂))
    (c : TauCeti.detLine 𝕜 Λ) (k : TauCeti.detLine 𝕜 (D₁.coprod D₂).ker)
    (φ : Dual 𝕜 (TauCeti.detLine 𝕜 Λ)) :
    detLineStabilizerFirstEquiv D₁ D₂ h (c ⊗ₜ detLineStabilizationEquiv D₁ D₂ h (k ⊗ₜ φ)) =
      (-1 : 𝕜) ^ (finrank 𝕜 Λ * (finrank 𝕜 D₁.ker + finrank 𝕜 (F ⧸ D₁.range))) • φ c • k := by
  simp [detLineStabilizerFirstEquiv, LinearEquiv.smulOfUnit, Units.smul_def, smul_comm (φ c)]

/-- **The stabilizer-first isomorphism of a surjective operator.** Let `D₁` be onto, let
`x = u₁ ∧ ⋯ ∧ uₙ` be an element of the determinant line of `ker D₁`, read in `det D₁`, and let
`c` be the exterior product of the parameter components of vectors `v₁, …, vₛ` of the stabilized
kernel, with `s = dim Λ`. Then `c ⊗ x` goes to `v₁ ∧ ⋯ ∧ vₛ ∧ (u₁, 0) ∧ ⋯ ∧ (uₙ, 0)`, with no
sign: stabilizing directions first. -/
theorem coe_detLineStabilizerFirstEquiv_tmul_detLineEquivOfSurjective_symm
    (hD₁ : Function.Surjective D₁) (h : Function.Surjective (D₁.coprod D₂)) {n s : ℕ}
    (hn : finrank 𝕜 D₁.ker = n) (hs : finrank 𝕜 Λ = s) (u : Fin n → D₁.ker)
    (v : Fin s → (D₁.coprod D₂).ker) {x : TauCeti.detLine 𝕜 D₁.ker}
    (hx : (x : ExteriorAlgebra 𝕜 D₁.ker) = ExteriorAlgebra.ιMulti 𝕜 n u)
    {c : TauCeti.detLine 𝕜 Λ}
    (hc : (c : ExteriorAlgebra 𝕜 Λ) = ExteriorAlgebra.ιMulti 𝕜 s (parameterProj D₁ D₂ ∘ v)) :
    (detLineStabilizerFirstEquiv D₁ D₂ h
        (c ⊗ₜ (LinearMap.detLineEquivOfSurjective (f := (D₁ : E →ₗ[𝕜] F)) hD₁).symm x) :
        ExteriorAlgebra 𝕜 (D₁.coprod D₂).ker) =
      ExteriorAlgebra.ιMulti 𝕜 (s + n) (Fin.append v (kerCoprodHom D₁ D₂ ∘ u)) := by
  subst hn
  have hcoker : finrank 𝕜 (F ⧸ D₁.range) = 0 :=
    LinearMap.finrank_quotient_range_eq_zero_of_surjective (f := (D₁ : E →ₗ[𝕜] F)) hD₁
  have hr : finrank 𝕜 (parameterProj D₁ D₂).range = s := by
    rw [LinearMap.range_eq_top.2 (parameterProj_surjective_of_surjective D₁ D₂ hD₁), finrank_top,
      hs]
  subst hr
  have hK : finrank 𝕜 (D₁.coprod D₂).ker =
      finrank 𝕜 D₁.ker + finrank 𝕜 (parameterProj D₁ D₂).range :=
    (finrank_ker_add_finrank_range_parameterProj D₁ D₂).symm
  obtain rfl : x = exteriorPower.ιMulti 𝕜 _ u := Subtype.ext hx
  obtain ⟨β, hβ⟩ := TauCeti.exists_detLine_coe_eq_ιMulti hK
    (Fin.append (kerCoprodHom D₁ D₂ ∘ u) v)
  let z : Fin (finrank 𝕜 (F ⧸ D₁.range)) → Λ := fun i ↦ (Fin.cast hcoker i).elim0
  -- Stabilizer-last, the kernel vectors followed by `v` are sent to `x`, times `φ c`.
  have hstab (φ : Dual 𝕜 (TauCeti.detLine 𝕜 Λ)) : detLineStabilizationEquiv D₁ D₂ h (β ⊗ₜ φ) =
      φ c • (LinearMap.detLineEquivOfSurjective (f := (D₁ : E →ₗ[𝕜] F)) hD₁).symm
        (exteriorPower.ιMulti 𝕜 _ u) := by
    have hone : (-1 : 𝕜) ^ (finrank 𝕜 (F ⧸ D₁.range) * finrank 𝕜 Λ) = 1 := by simp [hcoker]
    rw [← map_smul, LinearEquiv.eq_symm_apply, detLineStabilizationEquiv_apply, hone, one_smul,
      LinearMap.detLineEquivOfSurjective_apply hD₁ (parameterToCoker D₁ D₂ ∘ z)]
    refine detLineCoprodEquiv_tmul h u v z hβ ?_ φ
    rw [hc, TauCeti.ExteriorAlgebra.ιMulti_append_of_eq_zero_right hcoker]
  -- Test against a functional `φ` and a generator `c₀` with `φ c₀ = 1`.
  obtain ⟨φ, c₀, hφ⟩ : ∃ (φ : Dual 𝕜 (TauCeti.detLine 𝕜 Λ)) (c₀ : TauCeti.detLine 𝕜 Λ),
      φ c₀ = 1 := by
    obtain ⟨c₀, φ, -, h⟩ := TauCeti.exists_detLine_coe_eq_ιMulti_and_apply_eq_one rfl
      (finBasis 𝕜 Λ).linearIndependent
    exact ⟨φ, c₀, h⟩
  have hsign := detLineStabilizerFirstEquiv_tmul h c₀ β φ
  rw [hstab, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
    Module.Invertible.apply_smul_eq_self hφ, hφ, one_smul] at hsign
  have hexp : finrank 𝕜 Λ * (finrank 𝕜 D₁.ker + finrank 𝕜 (F ⧸ D₁.range)) =
      finrank 𝕜 Λ * finrank 𝕜 D₁.ker := by simp [hcoker]
  rw [hsign, hexp, Submodule.coe_smul, hβ, ← ExteriorAlgebra.ιMulti_mul_ιMulti,
    ExteriorAlgebra.ιMulti_mul_ιMulti_anticomm, ← ExteriorAlgebra.ιMulti_mul_ιMulti, hs,
    Units.smul_def, ← Int.cast_smul_eq_zsmul 𝕜, smul_smul, Units.val_pow_eq_pow_val,
    Units.val_neg, Units.val_one, Int.cast_pow, Int.cast_neg, Int.cast_one, ← mul_pow,
    neg_one_mul, neg_neg, one_pow, one_smul]

end Stabilization

section Gluing

/-- The signs of stabilizer-first gluing. With `kᵢ = dim Kᵢ` and `sᵢ = dim Sᵢ`, and with `nᵢ` and
`n` of the parity of the indices of `Dᵢ` and `D`, the exponents
`s₁ (k₂ + s₂) + (s₁ + s₂) n` and `s₂ n₁ + s₁ n₁ + s₂ n₂` have the same parity. -/
private theorem neg_one_pow_glue_stabilizerFirst {R : Type*} [Monoid R] [HasDistribNeg R]
    {k₁ k₂ s₁ s₂ n₁ n₂ n : ℕ} (e₁ : Even (k₁ + s₁) ↔ Even n₁) (e₂ : Even (k₂ + s₂) ↔ Even n₂)
    (e : Even (k₁ + k₂ + (s₁ + s₂)) ↔ Even n) :
    (-1 : R) ^ (s₁ * (k₂ + s₂)) * (-1) ^ ((s₁ + s₂) * n) =
      (-1) ^ (s₂ * n₁) * ((-1) ^ (s₁ * n₁) * (-1) ^ (s₂ * n₂)) := by
  rw [← pow_add, ← pow_add, ← pow_add]
  refine neg_one_pow_congr ?_
  simp only [Nat.even_add, Nat.even_mul] at e₁ e₂ e ⊢
  grind

variable {𝕜 E₁ S₁ F₁ E₂ S₂ F₂ E F : Type*} [Field 𝕜]
  [AddCommGroup E₁] [Module 𝕜 E₁] [TopologicalSpace E₁]
  [AddCommGroup S₁] [Module 𝕜 S₁] [TopologicalSpace S₁]
  [AddCommGroup F₁] [Module 𝕜 F₁] [TopologicalSpace F₁] [ContinuousAdd F₁]
  [AddCommGroup E₂] [Module 𝕜 E₂] [TopologicalSpace E₂]
  [AddCommGroup S₂] [Module 𝕜 S₂] [TopologicalSpace S₂]
  [AddCommGroup F₂] [Module 𝕜 F₂] [TopologicalSpace F₂] [ContinuousAdd F₂]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [ContinuousAdd F]
  {D₁ : E₁ →L[𝕜] F₁} {ι₁ : S₁ →L[𝕜] F₁} {D₂ : E₂ →L[𝕜] F₂} {ι₂ : S₂ →L[𝕜] F₂}
  [FiniteDimensional 𝕜 D₁.ker] [FiniteDimensional 𝕜 S₁]
  [FiniteDimensional 𝕜 D₂.ker] [FiniteDimensional 𝕜 S₂]
  {D : E →L[𝕜] F} {j : S₁ × S₂ →L[𝕜] F} [FiniteDimensional 𝕜 D.ker]

/-- **The sign of stabilizer-first gluing.** Let `g : K₁ × K₂ ≃ K` be a gluing isomorphism of the
stabilized kernels of `D₁`, `D₂` and `D`, with stabilizing spaces `S₁`, `S₂` and `S₁ × S₂`. Gluing
`x₁ ∈ det D₁` to `x₂ ∈ det D₂` (`ContinuousLinearMap.detLineGluingEquiv`) and then stabilizing by
`c₁ ∧ c₂`, for `cᵢ ∈ det Sᵢ`, is `(-1) ^ (dim S₂ * ind D₁)` times stabilizing `xᵢ` by `cᵢ` and then
transporting the exterior product of the results along `g`. The sign, written as
`(-1) ^ (dim S₂ * (dim ker D₁ + dim coker D₁))`, moves `S₂` past `det D₁`. -/
theorem detLineStabilizerFirstEquiv_detLineGluingEquiv
    (h₁ : Function.Surjective (D₁.coprod ι₁)) (h₂ : Function.Surjective (D₂.coprod ι₂))
    (h : Function.Surjective (D.coprod j))
    (g : ((D₁.coprod ι₁).ker × (D₂.coprod ι₂).ker) ≃ₗ[𝕜] (D.coprod j).ker)
    (c₁ : TauCeti.detLine 𝕜 S₁) (c₂ : TauCeti.detLine 𝕜 S₂)
    (x₁ : (D₁ : E₁ →ₗ[𝕜] F₁).detLine) (x₂ : (D₂ : E₂ →ₗ[𝕜] F₂).detLine) :
    detLineStabilizerFirstEquiv D j h
        (TauCeti.detLineProdEquiv 𝕜 S₁ S₂ (c₁ ⊗ₜ c₂) ⊗ₜ
          detLineGluingEquiv h₁ h₂ h g (x₁ ⊗ₜ x₂)) =
      (-1 : 𝕜) ^ (finrank 𝕜 S₂ * (finrank 𝕜 D₁.ker + finrank 𝕜 (F₁ ⧸ D₁.range))) •
        g.detLineCongr (TauCeti.detLineProdEquiv 𝕜 _ _
          (detLineStabilizerFirstEquiv D₁ ι₁ h₁ (c₁ ⊗ₜ x₁) ⊗ₜ
            detLineStabilizerFirstEquiv D₂ ι₂ h₂ (c₂ ⊗ₜ x₂))) := by
  obtain ⟨y₁, rfl⟩ := (detLineStabilizationEquiv D₁ ι₁ h₁).surjective x₁
  obtain ⟨y₂, rfl⟩ := (detLineStabilizationEquiv D₂ ι₂ h₂).surjective x₂
  have hsign : (-1 : 𝕜) ^ (finrank 𝕜 S₁ * (finrank 𝕜 (D₂.coprod ι₂).ker + finrank 𝕜 S₂)) *
      (-1) ^ (finrank 𝕜 (S₁ × S₂) * (finrank 𝕜 D.ker + finrank 𝕜 (F ⧸ D.range))) =
      (-1) ^ (finrank 𝕜 S₂ * (finrank 𝕜 D₁.ker + finrank 𝕜 (F₁ ⧸ D₁.range))) *
        ((-1) ^ (finrank 𝕜 S₁ * (finrank 𝕜 D₁.ker + finrank 𝕜 (F₁ ⧸ D₁.range))) *
          (-1) ^ (finrank 𝕜 S₂ * (finrank 𝕜 D₂.ker + finrank 𝕜 (F₂ ⧸ D₂.range)))) := by
    have e := even_finrank_ker_coprod_add_iff h
    rw [← g.finrank_eq, Module.finrank_prod, Module.finrank_prod] at e
    rw [Module.finrank_prod]
    exact neg_one_pow_glue_stabilizerFirst (even_finrank_ker_coprod_add_iff h₁)
      (even_finrank_ker_coprod_add_iff h₂) e
  induction y₁ using TensorProduct.inductionOn with
  | add s t hs ht => simp only [map_add, add_tmul, tmul_add, smul_add, hs, ht]
  | tmul k₁ φ₁ =>
    induction y₂ using TensorProduct.inductionOn with
    | add s t hs ht => simp only [map_add, tmul_add, smul_add, hs, ht]
    | tmul k₂ φ₂ =>
      rw [detLineGluingEquiv_detLineStabilizationEquiv_tmul,
        TauCeti.detLineTensorDualProdEquiv_tmul, LinearEquiv.rTensor_tmul, tmul_smul, map_smul,
        detLineStabilizerFirstEquiv_tmul, detLineStabilizerFirstEquiv_tmul,
        detLineStabilizerFirstEquiv_tmul, TauCeti.detLineDualProdEquiv_tmul_apply]
      simp only [tmul_smul, ← smul_tmul', map_smul, smul_smul]
      congr 1
      linear_combination (φ₁ c₁ * φ₂ c₂) * hsign

/-- Stabilizer-first gluing has no sign when `dim S₂ * ind D₁` is even: for instance when the
second operator is not stabilized, or when the first has even index. -/
theorem detLineStabilizerFirstEquiv_detLineGluingEquiv_of_even
    (h₁ : Function.Surjective (D₁.coprod ι₁)) (h₂ : Function.Surjective (D₂.coprod ι₂))
    (h : Function.Surjective (D.coprod j))
    (g : ((D₁.coprod ι₁).ker × (D₂.coprod ι₂).ker) ≃ₗ[𝕜] (D.coprod j).ker)
    (heven : Even (finrank 𝕜 S₂ * (finrank 𝕜 D₁.ker + finrank 𝕜 (F₁ ⧸ D₁.range))))
    (c₁ : TauCeti.detLine 𝕜 S₁) (c₂ : TauCeti.detLine 𝕜 S₂)
    (x₁ : (D₁ : E₁ →ₗ[𝕜] F₁).detLine) (x₂ : (D₂ : E₂ →ₗ[𝕜] F₂).detLine) :
    detLineStabilizerFirstEquiv D j h
        (TauCeti.detLineProdEquiv 𝕜 S₁ S₂ (c₁ ⊗ₜ c₂) ⊗ₜ
          detLineGluingEquiv h₁ h₂ h g (x₁ ⊗ₜ x₂)) =
      g.detLineCongr (TauCeti.detLineProdEquiv 𝕜 _ _
        (detLineStabilizerFirstEquiv D₁ ι₁ h₁ (c₁ ⊗ₜ x₁) ⊗ₜ
          detLineStabilizerFirstEquiv D₂ ι₂ h₂ (c₂ ⊗ₜ x₂))) := by
  rw [detLineStabilizerFirstEquiv_detLineGluingEquiv, heven.neg_one_pow, one_smul]

end Gluing

end ContinuousLinearMap
