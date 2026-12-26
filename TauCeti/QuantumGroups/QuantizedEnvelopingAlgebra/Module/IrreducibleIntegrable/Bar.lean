/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Bar.Half
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.Semilinear

import TauCeti.Algebra.Module.LinearMap.Semilinear.Tower
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Kashiwara.WeightSpace

/-!
# The bar involutions of `V(λ)`

Let `σ` be an involution of the field `K` with `σ q = q⁻¹`. The bar maps of `U` of Lusztig and
Kashiwara preserve the left ideal which defines the module `V(λ)`, so they induce maps of `V(λ)`
which fix the highest-weight vector `u_λ`. Kashiwara's is `κ(x) u_λ ↦ κ(bar x) u_λ`, where `κ` is
his embedding of the half algebra and `bar` is the bar involution of the half algebra.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.IrreducibleIntegrable.lusztigBar`: Lusztig's `ψ_λ`.
* `TauCeti.QuantizedEnvelopingAlgebra.IrreducibleIntegrable.kashiwaraBar`: Kashiwara's bar map.
* `lusztigBarₛₗ`, `kashiwaraBarₛₗ` in the same namespace: the same maps, as maps which are
  semilinear over the field.

## Main results

* `eq_lusztigBar`, `eq_kashiwaraBar` in the namespace
  `TauCeti.QuantizedEnvelopingAlgebra.IrreducibleIntegrable`: each is the only additive map,
  semilinear along `σ`, which fixes `u_λ` and commutes with every `Fᵢ`, respectively every `fᵢ`.
* `kashiwaraBar_negativeHalf_smul` in the same namespace: Kashiwara's bar map on `x⁻ w`, for a
  weight vector `w`.
* `kashiwaraBar_negativeHalf_smul_highestVector` in the same namespace: the comparison of the two.

## References

* M. Kashiwara, *Global crystal bases of quantum groups*, Duke Math. J. 69 (1993), 455–485,
  (4.2.2).
* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Chapter 19.
-/

public section

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K} {lam : X}

local notation "U" => QuantizedEnvelopingAlgebra D q

/-! ### The bar maps of `V(λ)` -/

section Bar

variable (D) {σ : K →+* K} (hq : q ≠ 0) (hσ : σ q = q⁻¹) (hσ₂ : Function.Involutive σ)

/-- Lusztig's bar map of `U` preserves the left ideal which defines `V(λ)`. -/
theorem span_integrableRelations_le_comap_lusztigBar :
    Submodule.span U (integrableRelations D q lam) ≤
      (Submodule.span U (integrableRelations D q lam)).comap
        (lusztigBar D hq hσ hσ₂ : U →+* U).toSemilinearMap :=
  span_integrableRelations_le_comap hσ (lusztigBar_algebraMap D hq hσ hσ₂)
    (lusztigBar_k D hq hσ hσ₂)
    (fun i => by
      rw [RingHom.coe_coe, lusztigBar_e]
      exact Submodule.mem_span_singleton_self _)
    (fun i n => by
      rw [RingHom.coe_coe, map_pow, lusztigBar_f]
      exact Submodule.mem_span_singleton_self _)

/-- Kashiwara's bar map of `U` preserves the left ideal which defines `V(λ)`. -/
theorem span_integrableRelations_le_comap_kashiwaraBar :
    Submodule.span U (integrableRelations D q lam) ≤
      (Submodule.span U (integrableRelations D q lam)).comap
        (kashiwaraBar D hq hσ hσ₂ : U →+* U).toSemilinearMap := by
  refine span_integrableRelations_le_comap hσ (kashiwaraBar_algebraMap D hq hσ hσ₂)
    (kashiwaraBar_k D hq hσ hσ₂) (fun i => ?_) (kashiwaraBar_f_pow_mem_span D hq hσ hσ₂)
  rw [RingHom.coe_coe, kashiwaraBar_e, normalizedE_def, ← mul_assoc]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

namespace IrreducibleIntegrable

variable (lam)

/-- **Lusztig's bar map `ψ_λ` of `V(λ)`**, `x u_λ ↦ ψ(x) u_λ`. -/
noncomputable def lusztigBar :
    IrreducibleIntegrable D q lam
      →ₛₗ[(QuantizedEnvelopingAlgebra.lusztigBar D hq hσ hσ₂ : U →+* U)]
        IrreducibleIntegrable D q lam :=
  semilinearMap (span_integrableRelations_le_comap_lusztigBar D hq hσ hσ₂)

/-- **Kashiwara's bar map of `V(λ)`**, `x u_λ ↦ bar(x) u_λ`, where `bar` is
Kashiwara's bar involution of `U`. -/
noncomputable def kashiwaraBar :
    IrreducibleIntegrable D q lam
      →ₛₗ[(QuantizedEnvelopingAlgebra.kashiwaraBar D hq hσ hσ₂ : U →+* U)]
        IrreducibleIntegrable D q lam :=
  semilinearMap (span_integrableRelations_le_comap_kashiwaraBar D hq hσ hσ₂)

variable {lam}

@[simp]
theorem lusztigBar_highestVector :
    lusztigBar D lam hq hσ hσ₂ (highestVector D q lam) = highestVector D q lam :=
  semilinearMap_highestVector _

@[simp]
theorem kashiwaraBar_highestVector :
    kashiwaraBar D lam hq hσ hσ₂ (highestVector D q lam) = highestVector D q lam :=
  semilinearMap_highestVector _

/-- `ψ_λ (x w) = ψ(x) ψ_λ(w)` for `x` in `U`. -/
theorem lusztigBar_smul (x : U) (w : IrreducibleIntegrable D q lam) :
    lusztigBar D lam hq hσ hσ₂ (x • w) =
      QuantizedEnvelopingAlgebra.lusztigBar D hq hσ hσ₂ x • lusztigBar D lam hq hσ hσ₂ w :=
  LinearMap.map_smulₛₗ _ x w

/-- Kashiwara's bar map of `V(λ)` is semilinear along his bar involution of `U`. -/
theorem kashiwaraBar_smul (x : U) (w : IrreducibleIntegrable D q lam) :
    kashiwaraBar D lam hq hσ hσ₂ (x • w) =
      QuantizedEnvelopingAlgebra.kashiwaraBar D hq hσ hσ₂ x • kashiwaraBar D lam hq hσ hσ₂ w :=
  LinearMap.map_smulₛₗ _ x w

/-- `ψ_λ` is an involution. -/
@[simp]
theorem lusztigBar_lusztigBar (w : IrreducibleIntegrable D q lam) :
    lusztigBar D lam hq hσ hσ₂ (lusztigBar D lam hq hσ hσ₂ w) = w :=
  semilinearMap_semilinearMap _
    (fun x => by
      rw [RingHom.coe_coe, QuantizedEnvelopingAlgebra.lusztigBar_lusztigBar]) w

/-- Kashiwara's bar map of `V(λ)` is an involution. -/
@[simp]
theorem kashiwaraBar_kashiwaraBar (w : IrreducibleIntegrable D q lam) :
    kashiwaraBar D lam hq hσ hσ₂ (kashiwaraBar D lam hq hσ hσ₂ w) = w :=
  semilinearMap_semilinearMap _
    (fun x => by
      rw [RingHom.coe_coe, QuantizedEnvelopingAlgebra.kashiwaraBar_kashiwaraBar]) w

/-- `ψ_λ` is semilinear along `σ`. -/
@[simp]
theorem lusztigBar_scalar_smul (c : K) (w : IrreducibleIntegrable D q lam) :
    lusztigBar D lam hq hσ hσ₂ (c • w) = σ c • lusztigBar D lam hq hσ hσ₂ w :=
  LinearMap.map_smulₛₗ_of_tower_of_map_algebraMap (lusztigBar_algebraMap D hq hσ hσ₂) _ c w

/-- Kashiwara's bar map of `V(λ)` is semilinear along `σ`. -/
@[simp]
theorem kashiwaraBar_scalar_smul (c : K) (w : IrreducibleIntegrable D q lam) :
    kashiwaraBar D lam hq hσ hσ₂ (c • w) = σ c • kashiwaraBar D lam hq hσ hσ₂ w :=
  LinearMap.map_smulₛₗ_of_tower_of_map_algebraMap (kashiwaraBar_algebraMap D hq hσ hσ₂) _ c w

variable (lam) in
/-- Lusztig's bar map `ψ_λ` of `V(λ)`, as a map which is semilinear over the field. -/
noncomputable def lusztigBarₛₗ :
    IrreducibleIntegrable D q lam →ₛₗ[σ] IrreducibleIntegrable D q lam :=
  (lusztigBar D lam hq hσ hσ₂).restrictScalarsₛₗ (lusztigBar_algebraMap D hq hσ hσ₂)

@[simp]
theorem lusztigBarₛₗ_apply (w : IrreducibleIntegrable D q lam) :
    lusztigBarₛₗ D lam hq hσ hσ₂ w = lusztigBar D lam hq hσ hσ₂ w :=
  LinearMap.restrictScalarsₛₗ_apply _ _ w

variable (lam) in
/-- Kashiwara's bar map of `V(λ)`, as a map which is semilinear over the field. -/
noncomputable def kashiwaraBarₛₗ :
    IrreducibleIntegrable D q lam →ₛₗ[σ] IrreducibleIntegrable D q lam :=
  (kashiwaraBar D lam hq hσ hσ₂).restrictScalarsₛₗ (kashiwaraBar_algebraMap D hq hσ hσ₂)

@[simp]
theorem kashiwaraBarₛₗ_apply (w : IrreducibleIntegrable D q lam) :
    kashiwaraBarₛₗ D lam hq hσ hσ₂ w = kashiwaraBar D lam hq hσ hσ₂ w :=
  LinearMap.restrictScalarsₛₗ_apply _ _ w

/-- `ψ_λ` preserves the weight spaces. -/
theorem lusztigBar_mem_weightSpace {mu : X} {w : IrreducibleIntegrable D q lam}
    (hw : w ∈ weightSpace D q (IrreducibleIntegrable D q lam) mu) :
    lusztigBar D lam hq hσ hσ₂ w ∈ weightSpace D q (IrreducibleIntegrable D q lam) mu :=
  map_mem_weightSpace_of_semilinear hσ (lusztigBar_algebraMap D hq hσ hσ₂)
    (lusztigBar_k D hq hσ hσ₂) _ hw

/-- Kashiwara's bar map of `V(λ)` preserves the weight spaces. -/
theorem kashiwaraBar_mem_weightSpace {mu : X} {w : IrreducibleIntegrable D q lam}
    (hw : w ∈ weightSpace D q (IrreducibleIntegrable D q lam) mu) :
    kashiwaraBar D lam hq hσ hσ₂ w ∈ weightSpace D q (IrreducibleIntegrable D q lam) mu :=
  map_mem_weightSpace_of_semilinear hσ (kashiwaraBar_algebraMap D hq hσ hσ₂)
    (kashiwaraBar_k D hq hσ hσ₂) _ hw

/-- `ψ_λ (x⁻ u_λ) = (bar x)⁻ u_λ` for `x` in the half algebra. -/
theorem lusztigBar_negativeHalf_smul_highestVector
    (x : Half (cartanBraiding D q) (cartanBraiding_symm D q)) :
    lusztigBar D lam hq hσ hσ₂ (negativeHalf D q x • highestVector D q lam) =
      negativeHalf D q (halfBar _ (cartanBraiding_symm D q) σ
        (map_cartanBraiding_mul_cartanBraiding D hq hσ) x) • highestVector D q lam := by
  rw [lusztigBar_smul, lusztigBar_highestVector, lusztigBar_negativeHalf]

/-- **Kashiwara's bar map of `V(λ)`** is `κ(x) u_λ ↦ κ(bar x) u_λ`, for `x` in the half algebra of
the bicharacter `q^(-(αᵢ, αⱼ))` and Kashiwara's embedding `κ`. -/
theorem kashiwaraBar_kashiwaraEmbedding_smul_highestVector
    (x : Half (cartanBraiding D q⁻¹) (cartanBraiding_symm D q⁻¹)) :
    kashiwaraBar D lam hq hσ hσ₂ (kashiwaraEmbedding D hq x • highestVector D q lam) =
      kashiwaraEmbedding D hq (halfBar _ (cartanBraiding_symm D q⁻¹) σ
        (map_cartanBraiding_mul_cartanBraiding D (inv_ne_zero hq) (by rw [map_inv₀, hσ])) x) •
          highestVector D q lam := by
  rw [kashiwaraBar_smul, kashiwaraBar_highestVector,
    QuantizedEnvelopingAlgebra.kashiwaraBar_kashiwaraEmbedding]

/-- The formula for Kashiwara's bar map of `V(λ)` on the half algebra of the bicharacter
`q^((αᵢ, αⱼ))`, which maps to `U` by `x ↦ x⁻` followed by the automorphism `Fᵢ ↦ fᵢ = Fᵢ Kᵢ`. -/
theorem kashiwaraBar_kashiwaraEquiv_negativeHalf_smul_highestVector
    (x : Half (cartanBraiding D q) (cartanBraiding_symm D q)) :
    kashiwaraBar D lam hq hσ hσ₂
        (kashiwaraEquiv D q (negativeHalf D q x) • highestVector D q lam) =
      kashiwaraEquiv D q (negativeHalf D q (halfBar _ (cartanBraiding_symm D q) σ
        (map_cartanBraiding_mul_cartanBraiding D hq hσ) x)) • highestVector D q lam := by
  rw [kashiwaraBar_smul, kashiwaraBar_highestVector,
    QuantizedEnvelopingAlgebra.kashiwaraBar_kashiwaraEquiv_negativeHalf]

/-- `ψ_λ` is the only additive map of `V(λ)`, semilinear along `σ`, which fixes `u_λ` and commutes
with every `Fᵢ`. -/
theorem eq_lusztigBar {g : IrreducibleIntegrable D q lam →+ IrreducibleIntegrable D q lam}
    (hu : g (highestVector D q lam) = highestVector D q lam)
    (hc : ∀ (c : K) w, g (c • w) = σ c • g w) (hf : ∀ i w, g (f D q i • w) = f D q i • g w)
    (w : IrreducibleIntegrable D q lam) : g w = lusztigBar D lam hq hσ hσ₂ w := by
  refine (LinearMap.congr_fun (f := { g with map_smul' := hc })
    (g := lusztigBarₛₗ D lam hq hσ hσ₂) (semilinear_ext_of_f_smul (hu.trans (by simp))
      fun i _ w _ (h : g w = _) => ?_) w).trans (lusztigBarₛₗ_apply D hq hσ hσ₂ w)
  refine (hf i w).trans ?_
  rw [h, lusztigBarₛₗ_apply, lusztigBarₛₗ_apply, lusztigBar_smul _ _ _ _ (f D q i), lusztigBar_f]

/-- Kashiwara's bar map of `V(λ)` is the only additive map, semilinear along `σ`, which fixes `u_λ`
and commutes with every `fᵢ`. -/
theorem eq_kashiwaraBar {g : IrreducibleIntegrable D q lam →+ IrreducibleIntegrable D q lam}
    (hu : g (highestVector D q lam) = highestVector D q lam)
    (hc : ∀ (c : K) w, g (c • w) = σ c • g w)
    (hf : ∀ i w, g (normalizedF D q i • w) = normalizedF D q i • g w)
    (w : IrreducibleIntegrable D q lam) : g w = kashiwaraBar D lam hq hσ hσ₂ w := by
  refine (LinearMap.congr_fun (f := { g with map_smul' := hc })
    (g := kashiwaraBarₛₗ D lam hq hσ hσ₂) (semilinear_ext_of_f_smul (hu.trans (by simp))
      fun i mu w hw (h : g w = _) => ?_) w).trans (kashiwaraBarₛₗ_apply D hq hσ hσ₂ w)
  have hF : f D q i • w = ((q ^ D.symmetrizer i) ^ D.pairing mu (D.coroot i))⁻¹ •
      normalizedF D q i • w := by
    rw [normalizedF_def, mul_smul, simpleK_smul_of_mem_weightSpace hw, smul_comm (f D q i) (_ : K),
      inv_smul_smul₀ (zpow_ne_zero _ (pow_ne_zero _ hq))]
  refine ((congrArg g hF).trans (hc _ _)).trans ?_
  rw [hf, h, kashiwaraBarₛₗ_apply, kashiwaraBarₛₗ_apply, hF, kashiwaraBar_scalar_smul,
    kashiwaraBar_smul _ _ _ _ (normalizedF D q i), kashiwaraBar_normalizedF]

/-- Let `x` in the half algebra have degree `ν`, and let `w` in `V(λ)` have weight `μ`. Kashiwara's
bar map sends `x⁻ w` to `q^(2 (c(ν) + ⟨μ, κ_ν⟩)) (bar x)⁻ bar(w)`, where
`c(ν) = Σ νᵢ dᵢ - (ν, ν) / 2` and `κ_ν = Σ νᵢ dᵢ hᵢ`. -/
theorem kashiwaraBar_negativeHalf_smul {ν : ι →₀ ℕ}
    {x : Half (cartanBraiding D q) (cartanBraiding_symm D q)}
    (hx : x ∈ halfGradedPiece _ (cartanBraiding_symm D q) ν) {mu : X}
    {w : IrreducibleIntegrable D q lam}
    (hw : w ∈ weightSpace D q (IrreducibleIntegrable D q lam) mu) :
    kashiwaraBar D lam hq hσ hσ₂ (negativeHalf D q x • w) =
      q ^ (2 * (D.kashiwaraExponent ν + D.pairing mu (D.degreeTorus ν))) •
        negativeHalf D q (halfBar _ (cartanBraiding_symm D q) σ
          (map_cartanBraiding_mul_cartanBraiding D hq hσ) x) •
            kashiwaraBar D lam hq hσ hσ₂ w := by
  have h := kashiwaraEquiv_negativeHalf_smul D hq hw hx
  rw [← inv_smul_eq_iff₀ (zpow_ne_zero _ hq)] at h
  rw [← h, kashiwaraBar_scalar_smul, kashiwaraBar_smul,
    QuantizedEnvelopingAlgebra.kashiwaraBar_kashiwaraEquiv_negativeHalf,
    kashiwaraEquiv_negativeHalf_smul D hq (kashiwaraBar_mem_weightSpace D hq hσ hσ₂ hw)
      (halfBar_mem_halfGradedPiece _ (cartanBraiding_symm D q) σ _ hx),
    map_inv₀, map_zpow₀, hσ, inv_zpow, inv_inv, smul_smul, ← zpow_add₀ hq, two_mul]

/-- On `V(λ)_μ`, Kashiwara's bar map commutes with `Fᵢ` up to the factor `qᵢ^(2⟨μ, hᵢ⟩)`. -/
theorem kashiwaraBar_f_smul (i : ι) {mu : X} {w : IrreducibleIntegrable D q lam}
    (hw : w ∈ weightSpace D q (IrreducibleIntegrable D q lam) mu) :
    kashiwaraBar D lam hq hσ hσ₂ (f D q i • w) =
      (q ^ D.symmetrizer i) ^ (2 * D.pairing mu (D.coroot i)) •
        f D q i • kashiwaraBar D lam hq hσ hσ₂ w := by
  have h := kashiwaraBar_negativeHalf_smul D hq hσ hσ₂
    (halfGenerator_mem_halfGradedPiece _ (cartanBraiding_symm D q) i) hw
  have hexp : q ^ (2 * (D.kashiwaraExponent (Finsupp.single i 1) +
      D.pairing mu (D.degreeTorus (Finsupp.single i 1)))) =
        (q ^ D.symmetrizer i) ^ (2 * D.pairing mu (D.coroot i)) := by
    simp [mul_comm (2 : ℤ), zpow_mul, zpow_pairing_simpleTorus_eq]
  rwa [halfBar_generator, negativeHalf_generator, hexp] at h

/-- **Comparison of the two bar maps of `V(λ)`**: for `x` of degree `ν`, Kashiwara's bar map is
`q^(2 (c(ν) + ⟨λ, κ_ν⟩)) ψ_λ` on `x⁻ u_λ`, where `c(ν) = Σ νᵢ dᵢ - (ν, ν) / 2` and
`κ_ν = Σ νᵢ dᵢ hᵢ`. -/
theorem kashiwaraBar_negativeHalf_smul_highestVector {ν : ι →₀ ℕ}
    {x : Half (cartanBraiding D q) (cartanBraiding_symm D q)}
    (hx : x ∈ halfGradedPiece _ (cartanBraiding_symm D q) ν) :
    kashiwaraBar D lam hq hσ hσ₂ (negativeHalf D q x • highestVector D q lam) =
      q ^ (2 * (D.kashiwaraExponent ν + D.pairing lam (D.degreeTorus ν))) •
        lusztigBar D lam hq hσ hσ₂ (negativeHalf D q x • highestVector D q lam) := by
  rw [kashiwaraBar_negativeHalf_smul D hq hσ hσ₂ hx highestVector_mem_weightSpace,
    kashiwaraBar_highestVector, lusztigBar_negativeHalf_smul_highestVector]

end IrreducibleIntegrable

end Bar

end TauCeti.QuantizedEnvelopingAlgebra
