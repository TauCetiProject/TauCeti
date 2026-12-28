/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Kashiwara.WeightSpace
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.Semilinear
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.Separation

/-!
# Kashiwara's map from the half algebra to `V(λ)`

Let `κ : f → U` be Kashiwara's embedding, `θᵢ ↦ fᵢ = Fᵢ Kᵢ`, of the half algebra `f` of the
bicharacter `q^(-(αᵢ, αⱼ))`, and let `u_λ` be the highest vector of `V(λ)`. Kashiwara's map
`π_λ : f → V(λ)`, `P ↦ κ(P) u_λ`, relates the crystal lattice of `f` to those of the modules `V(λ)`
(Kashiwara, *On crystal bases*, (8.1)). This file computes its kernel and its image: for `q ≠ 0` it
is onto, and for `λ` dominant its kernel is the left ideal `Σᵢ f θᵢ^(⟨λ, hᵢ⟩ + 1)`.

The map `P ↦ P⁻ u_λ`, with Lusztig's `θᵢ ↦ Fᵢ`, has this kernel
(`negativeHalf_smul_highestVector_eq_zero_iff`). The two maps differ by the automorphism
`Φ : Eᵢ ↦ Kᵢ⁻¹ Eᵢ, Fᵢ ↦ Fᵢ Kᵢ` of `U`, which fixes the torus: `κ(P) = Φ(P⁻)`. Both `Φ` and `Φ⁻¹`
preserve the left ideal which defines `V(λ)`, so they induce maps of `V(λ)` fixing `u_λ`, and
`Φ(x) u_λ = 0` if and only if `x u_λ = 0`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.span_integrableRelations_le_comap_kashiwaraEquiv`,
  `TauCeti.QuantizedEnvelopingAlgebra.span_integrableRelations_le_comap_kashiwaraEquiv_symm`: `Φ`
  and `Φ⁻¹` preserve the left ideal which defines `V(λ)`.
* `TauCeti.QuantizedEnvelopingAlgebra.kashiwaraEquiv_smul_highestVector_eq_zero_iff`: the
  annihilator of `u_λ` is stable under `Φ`.
* `TauCeti.QuantizedEnvelopingAlgebra.halfEquivInv_mem_integrableKernel_iff`: the identification of
  the half algebras of `q^((αᵢ, αⱼ))` and `q^(-(αᵢ, αⱼ))` matches the two left ideals
  `Σᵢ f θᵢ^(⟨λ, hᵢ⟩ + 1)`.
* `TauCeti.QuantizedEnvelopingAlgebra.kashiwaraEmbedding_smul_highestVector_eq_zero_iff`: for `λ`
  dominant and `q ≠ 0`, `κ(P) u_λ = 0` exactly when `P ∈ Σᵢ f θᵢ^(⟨λ, hᵢ⟩ + 1)`.
* `TauCeti.QuantizedEnvelopingAlgebra.exists_kashiwaraEmbedding_smul_highestVector_eq`: every
  vector of `V(λ)` is `κ(P) u_λ` for some `P`.
* `TauCeti.QuantizedEnvelopingAlgebra.ker_kashiwaraEmbeddingSMul_highestVector`,
  `TauCeti.QuantizedEnvelopingAlgebra.kashiwaraEmbeddingSMul_highestVector_surjective`: the same
  statements for the linear map `π_λ` (`kashiwaraEmbeddingSMul`).

The weights of `κ(P) u_λ` are given by `kashiwaraEmbedding_smul_mem_weightSpace`.
For generic `q`, the image of each graded piece under `π_λ` is the corresponding weight space.
The projection is injective in degrees `ν` with `νᵢ ≤ ⟨λ, hᵢ⟩`. For dominant `λ` and nonzero
`q`, simple divided powers also generate its kernel when the corresponding factorials are nonzero.

## References

* M. Kashiwara, *On crystal bases*, in: Representations of groups (Banff, 1994), CMS Conf. Proc. 16,
  1995, §8.1.
* M. Kashiwara, *Global crystal bases of quantum groups*, Duke Math. J. 69 (1993), §3.3.
-/

public section

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  (D : CartanDatum ι X Y) {q : K} {lam : X}

local notation "U" => QuantizedEnvelopingAlgebra D q

/-! ### Kashiwara's change of generators on `V(λ)` -/

/-- The automorphism `Φ : Eᵢ ↦ Kᵢ⁻¹ Eᵢ, Fᵢ ↦ Fᵢ Kᵢ` of `U` preserves the left ideal which defines
`V(λ)`. -/
theorem span_integrableRelations_le_comap_kashiwaraEquiv :
    Submodule.span U (integrableRelations D q lam) ≤
      (Submodule.span U (integrableRelations D q lam)).comap
        (kashiwaraEquiv D q : U →+* U).toSemilinearMap :=
  span_integrableRelations_le_comap_of_map_k (fun c => (kashiwaraEquiv D q).commutes c)
    (kashiwaraEquiv_k D q)
    (fun i => by
      rw [RingHom.coe_coe, kashiwaraEquiv_e, normalizedE_def]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
    (fun i => map_f_pow_mem_span_of_map_f (y := D.simpleTorus i) (by
      rw [RingHom.coe_coe, kashiwaraEquiv_f, normalizedF_def, simpleK_def]))

/-- The inverse automorphism `Eᵢ ↦ Kᵢ Eᵢ, Fᵢ ↦ Fᵢ Kᵢ⁻¹` of `U` preserves the left ideal which
defines `V(λ)`. -/
theorem span_integrableRelations_le_comap_kashiwaraEquiv_symm :
    Submodule.span U (integrableRelations D q lam) ≤
      (Submodule.span U (integrableRelations D q lam)).comap
        ((kashiwaraEquiv D q).symm : U →+* U).toSemilinearMap :=
  span_integrableRelations_le_comap_of_map_k (fun c => (kashiwaraEquiv D q).symm.commutes c)
    (kashiwaraEquiv_symm_k D q)
    (fun i => by
      rw [RingHom.coe_coe, kashiwaraEquiv_symm_e]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
    (fun i => map_f_pow_mem_span_of_map_f (y := -D.simpleTorus i) (by
      rw [RingHom.coe_coe, kashiwaraEquiv_symm_f, simpleKInv_def]))

/-- The annihilator of `u_λ` is stable under the automorphism `Φ : Eᵢ ↦ Kᵢ⁻¹ Eᵢ, Fᵢ ↦ Fᵢ Kᵢ`:
`Φ(x) u_λ = 0` if and only if `x u_λ = 0`. -/
@[simp]
theorem kashiwaraEquiv_smul_highestVector_eq_zero_iff (x : U) :
    kashiwaraEquiv D q x • highestVector D q lam = 0 ↔ x • highestVector D q lam = 0 := by
  constructor
  · intro h
    have h' := congrArg (IrreducibleIntegrable.semilinearMap
      (span_integrableRelations_le_comap_kashiwaraEquiv_symm D (lam := lam))) h
    rwa [IrreducibleIntegrable.semilinearMap_smul_highestVector, map_zero, RingHom.coe_coe,
      AlgEquiv.symm_apply_apply] at h'
  · intro h
    have h' := congrArg (IrreducibleIntegrable.semilinearMap
      (span_integrableRelations_le_comap_kashiwaraEquiv D (lam := lam))) h
    rwa [IrreducibleIntegrable.semilinearMap_smul_highestVector, map_zero, RingHom.coe_coe] at h'

/-! ### The kernel and the image of `P ↦ κ(P) u_λ` -/

/-- An algebra map between half algebras which fixes the generators maps
`Σᵢ f θᵢ^(⟨λ, hᵢ⟩ + 1)` into the corresponding left ideal. -/
private theorem map_mem_integrableKernel {q' : K}
    (g : Half (cartanBraiding D q) (cartanBraiding_symm D q) →ₐ[K]
      Half (cartanBraiding D q') (cartanBraiding_symm D q'))
    (hg : ∀ i, g (halfGenerator _ (cartanBraiding_symm D q) i) =
      halfGenerator _ (cartanBraiding_symm D q') i)
    {x : Half (cartanBraiding D q) (cartanBraiding_symm D q)}
    (hx : x ∈ integrableKernel D q lam) : g x ∈ integrableKernel D q' lam := by
  rw [integrableKernel_def] at hx
  induction hx using Submodule.iSup_induction' with
  | mem i y hy =>
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [smul_eq_mul, map_mul, map_pow, hg]
    exact Submodule.smul_mem _ (g a) (halfGenerator_pow_mem_integrableKernel D q' lam i)
  | zero => simp
  | add y y' _ _ h h' => rw [map_add]; exact add_mem h h'

/-- The identification `θᵢ ↦ θᵢ` of the half algebras of `q^((αᵢ, αⱼ))` and `q^(-(αᵢ, αⱼ))` maps
`Σᵢ f θᵢ^(⟨λ, hᵢ⟩ + 1)` onto the corresponding left ideal. -/
theorem halfEquivInv_mem_integrableKernel_iff (hq : q ≠ 0)
    {x : Half (cartanBraiding D q) (cartanBraiding_symm D q)} :
    halfEquivInv (cartanBraiding_symm D q) (cartanBraiding_symm D q⁻¹)
        (cartanBraiding_inv_mul_cancel D hq) x ∈ integrableKernel D q⁻¹ lam ↔
      x ∈ integrableKernel D q lam := by
  refine ⟨fun h => ?_, map_mem_integrableKernel D (halfEquivInv _ _ _).toAlgHom (by simp)⟩
  simpa using map_mem_integrableKernel D (q' := q)
    (halfEquivInv _ _ (cartanBraiding_inv_mul_cancel D hq)).symm.toAlgHom (by simp) h

/-- **The kernel of Kashiwara's map `f → V(λ)`**: for `λ` dominant and `q ≠ 0`, `κ(P) u_λ = 0`
exactly when `P ∈ Σᵢ f θᵢ^(⟨λ, hᵢ⟩ + 1)`, where `κ` is Kashiwara's embedding of the half algebra
of the bicharacter `q^(-(αᵢ, αⱼ))` (Kashiwara, *On crystal bases*, §8.1). -/
theorem kashiwaraEmbedding_smul_highestVector_eq_zero_iff (hq : q ≠ 0) (hlam : D.IsDominant lam)
    (P : Half (cartanBraiding D q⁻¹) (cartanBraiding_symm D q⁻¹)) :
    kashiwaraEmbedding D hq P • highestVector D q lam = 0 ↔ P ∈ integrableKernel D q⁻¹ lam := by
  rw [kashiwaraEmbedding_apply, kashiwaraEquiv_smul_highestVector_eq_zero_iff,
    negativeHalf_smul_highestVector_eq_zero_iff hq hlam,
    ← halfEquivInv_mem_integrableKernel_iff D hq, AlgEquiv.apply_symm_apply]

/-- For `q ≠ 0`, every vector of `V(λ)` is `κ(P) u_λ` for some `P` in the half algebra of the
bicharacter `q^(-(αᵢ, αⱼ))`, where `κ` is Kashiwara's embedding. -/
theorem exists_kashiwaraEmbedding_smul_highestVector_eq (hq : q ≠ 0)
    (v : IrreducibleIntegrable D q lam) :
    ∃ P : Half (cartanBraiding D q⁻¹) (cartanBraiding_symm D q⁻¹),
      kashiwaraEmbedding D hq P • highestVector D q lam = v := by
  obtain ⟨x, rfl⟩ := exists_smul_highestVector_eq v
  obtain ⟨y, hy⟩ := exists_negativeHalf_smul_highestVector_eq
    ((kashiwaraEquiv D q).symm x • highestVector D q lam)
  refine ⟨halfEquivInv (cartanBraiding_symm D q) (cartanBraiding_symm D q⁻¹)
    (cartanBraiding_inv_mul_cancel D hq) y, ?_⟩
  have h0 : (negativeHalf D q y - (kashiwaraEquiv D q).symm x) • highestVector D q lam = 0 := by
    rw [sub_smul, hy, sub_self]
  rw [← kashiwaraEquiv_smul_highestVector_eq_zero_iff, map_sub, AlgEquiv.apply_symm_apply,
    sub_smul, sub_eq_zero] at h0
  rwa [kashiwaraEmbedding_apply, AlgEquiv.symm_apply_apply]

/-- **The kernel of `π_λ`**: for `λ` dominant and `q ≠ 0`, the kernel of Kashiwara's map
`π_λ : f → V(λ)`, `P ↦ κ(P) u_λ`, is the left ideal `Σᵢ f θᵢ^(⟨λ, hᵢ⟩ + 1)`. -/
theorem ker_kashiwaraEmbeddingSMul_highestVector (hq : q ≠ 0) (hlam : D.IsDominant lam) :
    LinearMap.ker (kashiwaraEmbeddingSMul D hq (highestVector D q lam)) =
      (integrableKernel D q⁻¹ lam).restrictScalars K := by
  ext P
  simp [kashiwaraEmbedding_smul_highestVector_eq_zero_iff D hq hlam]

/-- For `q ≠ 0`, Kashiwara's map `π_λ : f → V(λ)`, `P ↦ κ(P) u_λ`, is onto. -/
theorem kashiwaraEmbeddingSMul_highestVector_surjective (hq : q ≠ 0) :
    Function.Surjective (kashiwaraEmbeddingSMul D hq (highestVector D q lam)) := fun v => by
  simpa using exists_kashiwaraEmbedding_smul_highestVector_eq D hq v

local notation "Hₖ" => Half (cartanBraiding D q⁻¹) (cartanBraiding_symm D q⁻¹)
local notation "𝒢" => halfGradedPiece (cartanBraiding D q) (cartanBraiding_symm D q)
local notation "𝒢ₖ" => halfGradedPiece (cartanBraiding D q⁻¹) (cartanBraiding_symm D q⁻¹)
local notation "u" => highestVector D q lam

/-- For generic `q`, the image of the degree-`ν` piece under `π_λ` is the weight space of
weight `λ - ν`. -/
theorem map_kashiwaraEmbeddingSMul_highestVector_halfGradedPiece
    (hq : IsGenericQuantumParameter q) (ν : ι →₀ ℕ) :
    (𝒢ₖ ν).map (kashiwaraEmbeddingSMul D hq.ne_zero u) =
      weightSpace D q (IrreducibleIntegrable D q lam) (lam - D.degreeWeight ν) := by
  let e := halfEquivInv (cartanBraiding_symm D q) (cartanBraiding_symm D q⁻¹)
    (cartanBraiding_inv_mul_cancel D hq.ne_zero)
  let c : K := q ^ (D.kashiwaraExponent ν + D.pairing lam (D.degreeTorus ν))
  rw [weightSpace_eq_map_negativeHalfSmul hq highestVector_mem_weightSpace e_smul_highestVector
    span_highestVector (sub_add_cancel lam _),
    ← Submodule.map_smul (negativeHalfSmul u) (𝒢 ν) c (zpow_ne_zero _ hq.ne_zero)]
  ext m
  simp only [Submodule.mem_map, LinearMap.smul_apply, negativeHalfSmul_apply,
    kashiwaraEmbeddingSMul_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨e.symm x, halfEquivInv_symm_mem_halfGradedPiece _ _ _ hx, ?_⟩
    rw [kashiwaraEmbedding_smul_of_mem_halfGradedPiece D hq.ne_zero highestVector_mem_weightSpace
      hx, negativeHalfInv_apply]
  · rintro ⟨x, hx, rfl⟩
    have hx' : e x ∈ 𝒢ₖ ν := halfEquivInv_mem_halfGradedPiece _ _ _ hx
    refine ⟨e x, hx', ?_⟩
    rw [kashiwaraEmbedding_smul_of_mem_halfGradedPiece D hq.ne_zero highestVector_mem_weightSpace
      hx', negativeHalfInv_apply, e.symm_apply_apply]

/-- For dominant `λ` and nonzero `q`, the kernel of `π_λ` is generated by the simple divided
powers `θᵢ^(⟨λ, hᵢ⟩ + 1)` when the corresponding quantum factorials are nonzero. -/
theorem ker_kashiwaraEmbeddingSMul_highestVector_eq_iSup_span_dividedPower
    (hq : q ≠ 0) (hlam : D.IsDominant lam)
    (hfactorial : ∀ i, quantumFactorial (q ^ D.symmetrizer i) ((D.coweight lam i).toNat + 1) ≠ 0) :
    LinearMap.ker (kashiwaraEmbeddingSMul D hq u) =
      (⨆ i, Submodule.span Hₖ
        {quantumDividedPower (q ^ D.symmetrizer i) (halfGenerator _ (cartanBraiding_symm D q⁻¹) i)
          ((D.coweight lam i).toNat + 1)}).restrictScalars K := by
  rw [ker_kashiwaraEmbeddingSMul_highestVector D hq hlam, integrableKernel_def]
  congr 1
  congr 1
  funext i
  have hunit : IsUnit (algebraMap K Hₖ
      (quantumFactorial (q ^ D.symmetrizer i) ((D.coweight lam i).toNat + 1))⁻¹) :=
    (inv_ne_zero (hfactorial i)).isUnit.map _
  rw [quantumDividedPower_def, ← algebraMap_smul Hₖ, Submodule.span_singleton_smul_eq hunit]

/-- In the stable range `νᵢ ≤ ⟨λ, hᵢ⟩`, the projection is injective on the degree-`ν` piece. -/
theorem injOn_kashiwaraEmbeddingSMul_highestVector_halfGradedPiece (hq : q ≠ 0)
    {ν : ι →₀ ℕ} (hν : ∀ i, (ν i : ℤ) ≤ D.coweight lam i) :
    Set.InjOn (kashiwaraEmbeddingSMul D hq u) (𝒢ₖ ν : Set Hₖ) := by
  rw [Set.injOn_iff_map_eq_zero]
  intro x hx h0
  have hlam := D.isDominant_iff.mpr fun i => (Int.natCast_nonneg _).trans (hν i)
  rw [← LinearMap.mem_ker, ker_kashiwaraEmbeddingSMul_highestVector D hq hlam,
    Submodule.restrictScalars_mem] at h0
  have hν' (i : ι) : ν i ≤ (D.coweight lam i).toNat := by
    have := hν i
    omega
  have hz := decompose_eq_zero_of_mem_integrableKernel h0 hν'
  simpa only [DirectSum.decompose_of_mem_same 𝒢ₖ hx] using hz

end TauCeti.QuantizedEnvelopingAlgebra
