/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Shimura.ShimuraData.AdjointHodge
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.FunctorOfPoints
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Adjoint.Points

/-!
# The axiom SV1 for representations with weights `z₁` and `z₂`

Let `h : S → GLₙ` be a homomorphism over `ℝ` whose complex points have the form
`h(z₁, z₂) = z₁ P + z₂ Q` for two matrices `P` and `Q`, where `(z₁, z₂)` are the coordinates of
`S(ℂ) = ℂˣ × ℂˣ`. Then `P` and `Q` are complementary idempotents, so `S` acts on `ℂⁿ` through the
two characters `z₁` and `z₂` only, and it acts on `𝔤𝔩ₙ` by conjugation through `1`, `z₁ / z₂` and
`z₂ / z₁`. So `h` satisfies Shimura's axiom SV1. This applies to the Hodge structures of complex
tori, where `P` and `Q` are the projections to the two Hodge components of `ℂⁿ`.

## Main results

* `TauCeti.DeligneTorus.hasShimuraAdjointHodgeTypes_of_eq_smul_add_smul`: SV1 for such an `h`.

## References

* J. S. Milne, *Introduction to Shimura varieties*, revision of 16 September 2017, §6.
-/

public section

open CategoryTheory TauCeti.GeneralLinear WithConv
open scoped TensorProduct

namespace TauCeti.DeligneTorus

variable {n : ℕ} {h : GeneralLinear.coordinateHopfAlgebra ℝ n ⟶ _root_.CommHopfAlgCat.of ℝ S}

/-- On the component of type `(p, q)` a point `s` of `S` acts by conjugation by `h(s)` and by the
scalar `z₁ ^ (-p) z₂ ^ (-q)`. -/
private theorem pointsMulEquiv_mul_tangentMatrix {p q : ℤ} (s : WithConv (S →ₐ[ℝ] ℂ)) {v}
    (hv : v ∈ adjointHodgeComponent h p q) :
    (GeneralLinear.pointsMulEquiv n (BialgHom.mapDomain h.hom s) : Matrix (Fin n) (Fin n) ℂ) *
        tangentMatrix n (Derivation.tangentScalarExtensionEquiv (R := ℝ)
          (A := GeneralLinear.coordinateHopfAlgebra ℝ n) (B := ℂ) v) =
      (((complexSplitting ℂ s).1 : ℂ) ^ (-p) * ((complexSplitting ℂ s).2 : ℂ) ^ (-q)) •
        (tangentMatrix n (Derivation.tangentScalarExtensionEquiv v) *
          (GeneralLinear.pointsMulEquiv n (BialgHom.mapDomain h.hom s) :
            Matrix (Fin n) (Fin n) ℂ)) := by
  let e := Derivation.tangentScalarExtensionEquiv (R := ℝ)
    (A := GeneralLinear.coordinateHopfAlgebra ℝ n) (B := ℂ)
  have hs := adjointActionHom_of_mem_adjointHodgeComponent h s hv
  have hid : LinearMap.rTensor _ (IsScalarTower.toAlgHom ℝ ℂ ℂ).toLinearMap v = v := by
    have h : (IsScalarTower.toAlgHom ℝ ℂ ℂ).toLinearMap = LinearMap.id := by
      ext
      simp
    rw [h, LinearMap.rTensor_id, LinearMap.id_apply]
  rw [hid] at hs
  -- The point `h(s)` acts on the matrix of `v` by conjugation.
  have hg : counitPointsMulEquiv n (Derivation.pointInCounitAlgebra (CommAlgCat.of ℝ ℂ)
      (h.mapPointsFunctor.app (CommAlgCat.of ℝ ℂ) s)) =
        GeneralLinear.pointsMulEquiv n (BialgHom.mapDomain h.hom s) :=
    counitPointsMulEquiv_pointInCounitAlgebra n _
  have hAd := (congrArg (tangentMatrix n) (Derivation.tangentScalarExtensionEquiv_adjointActionHom
    (CommAlgCat.of ℝ ℂ) (h.mapPointsFunctor.app (CommAlgCat.of ℝ ℂ) s) v)).trans
      ((tangentMatrix_adDerivation ..).trans
        (congrArg (fun g : GL (Fin n) ℂ ↦
          (g : Matrix (Fin n) (Fin n) ℂ) * tangentMatrix n (e v) * (g⁻¹ : GL (Fin n) ℂ)) hg))
  have key := hAd.symm.trans (congrArg (fun w ↦ tangentMatrix n (e w)) hs)
  rw [← Matrix.smul_mul, ← Units.mul_inv_eq_iff_eq_mul]
  exact key.trans (by simp [e, characterGroup_apply])

private theorem two_zpow_injective {a b : ℤ} (h : (2 : ℂ) ^ a = 2 ^ b) : a = b :=
  zpow_right_injective₀ (a := (2 : ℝ)) two_pos (by norm_num)
    (Complex.ofReal_injective (by push_cast; exact h))

/-- If the complex points of `h` have the form `z₁ P + z₂ Q`, then `P` and `Q` are complementary
idempotents. -/
private theorem add_eq_one_and_mul_self_eq {P Q : Matrix (Fin n) (Fin n) ℂ}
    (hPQ : ∀ s : WithConv (S →ₐ[ℝ] ℂ),
      (GeneralLinear.pointsMulEquiv n (BialgHom.mapDomain h.hom s) : Matrix (Fin n) (Fin n) ℂ) =
        ((complexSplitting ℂ s).1 : ℂ) • P + ((complexSplitting ℂ s).2 : ℂ) • Q) :
    P + Q = 1 ∧ P * P = P := by
  have hadd : P + Q = 1 := by
    have h := hPQ 1
    rw [map_one, map_one, map_one] at h
    simpa using h.symm
  refine ⟨hadd, ?_⟩
  -- Compare the square of `h(2, 1) = 1 + P` with `h(4, 1) = 1 + 3 P`.
  let s := (complexSplitting ℂ).symm (Units.mk0 2 two_ne_zero, 1)
  have h := hPQ (s * s)
  rw [map_mul, map_mul, Units.val_mul, hPQ, map_mul, MulEquiv.apply_symm_apply,
    eq_sub_of_add_eq' hadd] at h
  simp only [Prod.fst_mul, Prod.snd_mul, Units.val_mul, Units.val_mk0, Units.val_one, mul_one,
    one_smul] at h
  have h₁ : (2 : ℂ) • P + (1 - P) = 1 + P := by module
  have h₂ : ((2 : ℂ) * 2) • P + (1 - P) = 1 + P + P + P := by module
  rw [h₁, h₂, add_mul, mul_add, mul_add, one_mul, mul_one, one_mul, ← add_assoc] at h
  exact add_left_cancel h

/-- A block `A X B` of an eigenvector `X` of type `(p, q)` vanishes if the characters
`z₁ ^ α z₂ ^ (1 - α)` and `z₁ ^ β z₂ ^ (1 - β)` through which `S` acts on the rows of `A` and the
columns of `B` do not differ by `z₁ ^ (-p) z₂ ^ (-q)`. -/
private theorem mul_mul_eq_zero_of_ne {p q α β : ℤ} {A B X : Matrix (Fin n) (Fin n) ℂ}
    {M : ℂˣ → ℂˣ → Matrix (Fin n) (Fin n) ℂ}
    (hX : ∀ a b, M a b * X = ((a : ℂ) ^ (-p) * (b : ℂ) ^ (-q)) • (X * M a b))
    (hA : ∀ a b, A * M a b = ((a : ℂ) ^ α * (b : ℂ) ^ (1 - α)) • A)
    (hB : ∀ a b, M a b * B = ((a : ℂ) ^ β * (b : ℂ) ^ (1 - β)) • B)
    (hαβ : p ≠ β - α ∨ q ≠ α - β) : A * X * B = 0 := by
  by_contra hne
  have hev (a b : ℂˣ) : (a : ℂ) ^ α * (b : ℂ) ^ (1 - α) =
      (a : ℂ) ^ (-p) * (b : ℂ) ^ (-q) * ((a : ℂ) ^ β * (b : ℂ) ^ (1 - β)) := by
    have h := congrArg (fun N ↦ A * N * B) (hX a b)
    simp only [← mul_assoc, hA, Matrix.mul_smul, Matrix.smul_mul] at h
    rw [mul_assoc (A * X), hB, Matrix.mul_smul, smul_smul] at h
    exact smul_left_injective _ hne h
  have h₁ := hev (Units.mk0 2 two_ne_zero) 1
  have h₂ := hev 1 (Units.mk0 2 two_ne_zero)
  simp only [Units.val_mk0, Units.val_one, one_zpow, mul_one, one_mul] at h₁ h₂
  rw [← zpow_add₀ two_ne_zero] at h₁ h₂
  have h₁ := two_zpow_injective h₁
  have h₂ := two_zpow_injective h₂
  omega

/-- **Axiom SV1 for representations with weights `z₁` and `z₂`**: if the complex points of
`h : S → GLₙ` have the form `h(z₁, z₂) = z₁ P + z₂ Q`, then only the Hodge types `(-1, 1)`, `(0, 0)`
and `(1, -1)` occur in `𝔤𝔩ₙ`. -/
theorem hasShimuraAdjointHodgeTypes_of_eq_smul_add_smul (P Q : Matrix (Fin n) (Fin n) ℂ)
    (hPQ : ∀ s : WithConv (S →ₐ[ℝ] ℂ),
      (GeneralLinear.pointsMulEquiv n (BialgHom.mapDomain h.hom s) : Matrix (Fin n) (Fin n) ℂ) =
        ((complexSplitting ℂ s).1 : ℂ) • P + ((complexSplitting ℂ s).2 : ℂ) • Q) :
    HasShimuraAdjointHodgeTypes h := by
  obtain ⟨hadd, hP⟩ := add_eq_one_and_mul_self_eq hPQ
  have hQ₁ : Q = 1 - P := eq_sub_of_add_eq' hadd
  have hPQ₀ : P * Q = 0 := hQ₁ ▸ IsIdempotentElem.mul_one_sub_self hP
  have hQP₀ : Q * P = 0 := hQ₁ ▸ IsIdempotentElem.one_sub_mul_self hP
  have hQ : Q * Q = Q := hQ₁ ▸ IsIdempotentElem.one_sub hP
  rw [hasShimuraAdjointHodgeTypes_iff]
  intro p q hpq
  refine (Submodule.eq_bot_iff _).2 fun v hv ↦ ?_
  let e := Derivation.tangentScalarExtensionEquiv (R := ℝ)
    (A := GeneralLinear.coordinateHopfAlgebra ℝ n) (B := ℂ)
  let M (a b : ℂˣ) : Matrix (Fin n) (Fin n) ℂ := (a : ℂ) • P + (b : ℂ) • Q
  have hM (a b : ℂˣ) : M a b * tangentMatrix n (e v) =
      ((a : ℂ) ^ (-p) * (b : ℂ) ^ (-q)) • (tangentMatrix n (e v) * M a b) := by
    have h := pointsMulEquiv_mul_tangentMatrix ((complexSplitting ℂ).symm (a, b)) hv
    rwa [hPQ, MulEquiv.apply_symm_apply] at h
  have hPl (a b) : P * M a b = ((a : ℂ) ^ (1 : ℤ) * (b : ℂ) ^ (1 - 1 : ℤ)) • P := by
    simp [M, mul_add, hP, hPQ₀]
  have hQl (a b) : Q * M a b = ((a : ℂ) ^ (0 : ℤ) * (b : ℂ) ^ (1 - 0 : ℤ)) • Q := by
    simp [M, mul_add, hQ, hQP₀]
  have hPr (a b) : M a b * P = ((a : ℂ) ^ (1 : ℤ) * (b : ℂ) ^ (1 - 1 : ℤ)) • P := by
    simp [M, add_mul, hP, hQP₀]
  have hQr (a b) : M a b * Q = ((a : ℂ) ^ (0 : ℤ) * (b : ℂ) ^ (1 - 0 : ℤ)) • Q := by
    simp [M, add_mul, hQ, hPQ₀]
  -- Each of the four blocks of the matrix of `v` for the decomposition `P + Q = 1` vanishes.
  refine e.injective ((tangentLinearEquivMatrix n).injective ?_)
  rw [tangentLinearEquivMatrix_apply, map_zero, map_zero, ← one_mul (tangentMatrix n (e v)),
    ← mul_one (1 * _), ← hadd, add_mul, add_mul, mul_add, mul_add,
    mul_mul_eq_zero_of_ne hM hPl hPr (by omega), mul_mul_eq_zero_of_ne hM hPl hQr (by omega),
    mul_mul_eq_zero_of_ne hM hQl hPr (by omega), mul_mul_eq_zero_of_ne hM hQl hQr (by omega),
    add_zero, add_zero]

end TauCeti.DeligneTorus
