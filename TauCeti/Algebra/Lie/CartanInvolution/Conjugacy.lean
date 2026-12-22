/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import TauCeti.Algebra.Lie.CartanInvolution.Basic
public import TauCeti.Algebra.Lie.Derivation.NormedExp
import Mathlib.Algebra.Lie.Derivation.Killing
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Algebra.Lie.EigenbasisScale
import TauCeti.Analysis.InnerProductSpace.Spectral.Relative
import TauCeti.LinearAlgebra.Eigenspace.Split

/-!
# Conjugacy of Cartan involutions

Let `θ` be a Cartan involution of a real Lie algebra `𝔤₀`, with `-1`-eigenspace `𝔭`. For every
involutive automorphism `σ` of `𝔤₀` there is `Z ∈ 𝔭` such that the Cartan involution
`e^{ad Z} θ e^{-ad Z}` commutes with `σ`. Two commuting Cartan involutions are equal, so any two
Cartan involutions `θ` and `θ'` are conjugate by an inner automorphism:
`θ' = e^{ad Z} θ e^{-ad Z}` for some `Z ∈ 𝔭`. Here `e^{ad Z}` is
`(LieDerivation.ad ℝ L Z).normedExp` and `φ θ φ⁻¹` is `φ.conj θ`.

The automorphism `ω = σ θ` is self-adjoint for the inner product `B_θ(x, y) = -B(x, θ y)`, so `𝔤₀`
has a basis of eigenvectors of `ω`, with nonzero real eigenvalues `ν`. The bracket of eigenvectors
of eigenvalues `s` and `t` is an eigenvector of eigenvalue `s t`, so scaling each eigenvector by
`½ log |ν|` is a derivation (`Module.Basis.scaleLieDerivation`), that is `ad Z` for some `Z`, as the
Killing form is nondegenerate. Its exponential is `(ω²)^{1/4}`. Since `θ ω θ = ω⁻¹`, the derivation
`ad Z` anticommutes with `θ`, so `Z ∈ 𝔭`; and on an eigenvector of `ω` of eigenvalue `ν` the
conjugate `e^{ad Z} θ e^{-ad Z}` is `|ν|⁻¹ θ`, while `σ` is `ν⁻¹ θ`, so the two commute.

## Main results

* `LieEquiv.IsCartanInvolution.eq_of_commute`: two commuting Cartan involutions are equal.
* `LieEquiv.IsCartanInvolution.exists_conj_normedExp_ad_commute`: a Cartan involution can be
  conjugated by some `e^{ad Z}`, `Z ∈ 𝔭`, to commute with a given involutive automorphism.
* `LieEquiv.IsCartanInvolution.exists_conj_normedExp_ad_eq`: **conjugacy of Cartan involutions**.
* `LieEquiv.IsCartanInvolution.eq_refl_of_killingForm_neg`: the only Cartan involution of a compact
  Lie algebra is the identity.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter VI, Theorem 6.16 and
  Corollary 6.19.
-/

public section

open LieAlgebra Module

namespace LieEquiv.IsCartanInvolution

/-! ### Commuting Cartan involutions -/

section Commute

variable {K L : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [LieRing L]
  [LieAlgebra K L] {θ θ' : L ≃ₗ⁅K⁆ L}

/-- **Two commuting Cartan involutions are equal.** -/
theorem eq_of_commute (hθ : θ.IsCartanInvolution) (hθ' : θ'.IsCartanInvolution)
    (h : ∀ x, θ' (θ x) = θ (θ' x)) : θ = θ' := by
  refine LieEquiv.ext fun x ↦ ?_
  -- `y = θ x - θ' x` satisfies `θ' y = -θ y`, so `B(y, θ y)` and `-B(y, θ y)` are both negative
  -- unless `y = 0`.
  by_contra hne
  have hy : θ x - θ' x ≠ 0 := sub_ne_zero.mpr hne
  have hθy : θ' (θ x - θ' x) = -θ (θ x - θ' x) := by
    rw [map_sub, map_sub, hθ.involutive, hθ'.involutive, h, neg_sub]
  have h₁ := hθ.killingForm_apply_apply_neg hy
  have h₂ := hθ'.killingForm_apply_apply_neg hy
  rw [hθy, map_neg] at h₂
  exact h₁.not_gt (neg_neg_iff_pos.mp h₂)

/-- **The only Cartan involution of a compact Lie algebra is the identity.** -/
theorem eq_refl_of_killingForm_neg (hθ : θ.IsCartanInvolution)
    (h : ∀ x : L, x ≠ 0 → killingForm K L x x < 0) : θ = LieEquiv.refl :=
  eq_refl_of_cartanP_eq_bot hθ.involutive (hθ.cartanP_eq_bot_iff.mpr h)

end Commute

/-! ### Conjugacy -/

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] {θ θ' σ : L ≃ₗ⁅ℝ⁆ L}

/-- For a Cartan involution `θ` and an involutive automorphism `σ`, the automorphism `σ θ` is
diagonalizable over `ℝ`: it has a basis of eigenvectors, with nonzero eigenvalues. -/
private theorem exists_basis_apply_apply_eq_smul (hθ : θ.IsCartanInvolution)
    (hσ : Function.Involutive σ) :
    ∃ (n : ℕ) (b : Basis (Fin n) ℝ L) (ν : Fin n → ℝ),
      (∀ i, ν i ≠ 0) ∧ ∀ i, σ (θ (b i)) = ν i • b i := by
  have := hθ.finiteDimensional
  let ω : Module.End ℝ L := (θ.trans σ : L ≃ₗ⁅ℝ⁆ L).toLinearEquiv.toLinearMap
  have hω (x : L) : ω x = σ (θ x) := rfl
  -- `σ θ` is self-adjoint for `B_θ`, as `σ` and `θ` are involutions preserving `B`.
  have hB {φ : L ≃ₗ⁅ℝ⁆ L} (hφ : Function.Involutive φ) (x y : L) :
      killingForm ℝ L (φ x) y = killingForm ℝ L x (φ y) := by
    rw [← killingForm_of_equiv_apply φ x, hφ y]
  have hadj : θ.twistedKillingForm.IsSelfAdjoint ω := fun x y ↦ by
    rw [twistedKillingForm_apply, twistedKillingForm_apply, hω, hω, hB hσ, hB hθ.involutive]
  obtain ⟨b, ν, hb⟩ := Module.End.exists_basis_apply_eq_smul
    (hadj.iSup_eigenspace_eq_top hθ.posDef_twistedKillingForm)
  refine ⟨_, b, ν, fun i hi ↦ b.ne_zero i ?_, hb⟩
  have h := hb i
  rw [hi, zero_smul] at h
  exact (θ.trans σ).injective (h.trans (map_zero _).symm)

/-- If `ad Z` anticommutes with an involution `θ` of a Lie algebra with nondegenerate Killing form,
then `θ Z = -Z`. -/
private theorem mem_cartanP_of_lie_apply_eq_neg [IsKilling ℝ L] (hθ : Function.Involutive θ) {Z : L}
    (h : ∀ x, ⁅Z, θ x⁆ = -θ ⁅Z, x⁆) : Z ∈ θ.cartanP := by
  rw [mem_cartanP, ← sub_eq_zero, sub_neg_eq_add]
  -- `ad (θ Z) = θ (ad Z) θ = -ad Z`, and `ad` is injective.
  have had : ad ℝ L (θ Z + Z) = 0 := LinearMap.ext fun x ↦ by
    have hx : ⁅θ Z, x⁆ = θ ⁅Z, θ x⁆ := by rw [map_lie, hθ]
    rw [ad_apply, add_lie, hx, h, map_neg, hθ, neg_add_cancel, LinearMap.zero_apply]
  exact (IsKilling.killingForm_nondegenerate ℝ L).1 _ fun y ↦ by
    rw [killingForm_apply_apply, had, LinearMap.zero_comp, map_zero]

/-- `σ` acts on the `μ`-eigenspace of `σ θ` as `μ⁻¹ θ`. -/
private theorem apply_eq_of_apply_apply_eq (hσ : Function.Involutive σ) {v : L} {μ : ℝ}
    (hμ : μ ≠ 0) (hv : σ (θ v) = μ • v) : σ v = μ⁻¹ • θ v := by
  have h := congrArg σ hv
  rw [hσ, map_smul] at h
  rw [h, smul_smul, inv_mul_cancel₀ hμ, one_smul]

/-- `θ` maps the `μ`-eigenspace of `σ θ` to the `μ⁻¹`-eigenspace. -/
private theorem apply_apply_apply_eq_of_apply_apply_eq (hθ : Function.Involutive θ)
    (hσ : Function.Involutive σ) {v : L} {μ : ℝ} (hμ : μ ≠ 0) (hv : σ (θ v) = μ • v) :
    σ (θ (θ v)) = μ⁻¹ • θ v := by
  rw [hθ, apply_eq_of_apply_apply_eq hσ hμ hv]

/-- **The logarithm of `σ θ`.** For a Cartan involution `θ` and an involutive automorphism `σ`,
there is `Z ∈ 𝔭` such that `ad Z` is `½ log |σ θ|`: it scales the eigenvectors of `σ θ` of
eigenvalue `μ` by `½ log |μ|` (`Real.log μ` is `log |μ|`). -/
private theorem exists_mem_cartanP_lie_eq_log_smul (hθ : θ.IsCartanInvolution)
    (hσ : Function.Involutive σ) :
    ∃ Z ∈ θ.cartanP, ∀ (v : L) (μ : ℝ), σ (θ v) = μ • v → ⁅Z, v⁆ = (Real.log μ / 2) • v := by
  have := hθ.finiteDimensional
  have := hθ.isKilling
  obtain ⟨n, b, ν, hν, hb⟩ := hθ.exists_basis_apply_apply_eq_smul hσ
  let ω : L →ₗ[ℝ] L := (θ.trans σ : L ≃ₗ⁅ℝ⁆ L).toLinearEquiv.toLinearMap
  have hω (x : L) : ω x = σ (θ x) := rfl
  have hbω (i : Fin n) : ω (b i) = algebraMap ℝ ℝ (ν i) • b i := hb i
  let F : ℝ → ℝ := fun t ↦ Real.log t / 2
  -- The logarithm is additive, so this scaling is a derivation; it is inner as the Killing form
  -- is nondegenerate.
  let D : LieDerivation ℝ L L := b.scaleLieDerivation ν hbω
    (fun x y ↦ by rw [hω, hω, hω, map_lie, map_lie]) hν F
    fun s t hs ht ↦ by simp only [F, Real.log_mul hs ht, add_div]
  obtain ⟨Z, hZ⟩ := LieDerivation.IsKilling.exists_eq_ad D
  have hZx (x : L) : ⁅Z, x⁆ = D x := by
    rw [← hZ]
    simp
  have hD (v : L) (μ : ℝ) (hv : σ (θ v) = μ • v) : ⁅Z, v⁆ = (Real.log μ / 2) • v := by
    rw [hZx]
    simpa [D] using b.scale_apply_of_eigenvector ν hbω F (v := v) (μ := μ) hv
  refine ⟨Z, mem_cartanP_of_lie_apply_eq_neg hθ.involutive fun x ↦ ?_, hD⟩
  have h : (ad ℝ L Z) ∘ₗ (θ : L →ₗ[ℝ] L) = -((θ : L →ₗ[ℝ] L) ∘ₗ ad ℝ L Z) := b.ext fun i ↦ by
    simp [hD _ _ (hb i), Real.log_inv, neg_div,
      hD _ _ (apply_apply_apply_eq_of_apply_apply_eq hθ.involutive hσ (hν i) (hb i))]
  simpa using LinearMap.congr_fun h x

/-- **Conjugating a Cartan involution to commute with an involution.** Let `θ` be a Cartan
involution and `σ` an involutive automorphism of a real Lie algebra. For some `Z` in the
`-1`-eigenspace `𝔭` of `θ`, the Cartan involution `e^{ad Z} θ e^{-ad Z}` commutes with `σ`. -/
theorem exists_conj_normedExp_ad_commute [FiniteDimensional ℝ L] (hθ : θ.IsCartanInvolution)
    (hσ : Function.Involutive σ) :
    ∃ Z ∈ θ.cartanP, ∀ x, σ ((LieDerivation.ad ℝ L Z).normedExp.conj θ x) =
      (LieDerivation.ad ℝ L Z).normedExp.conj θ (σ x) := by
  obtain ⟨n, b, ν, hν, hb⟩ := hθ.exists_basis_apply_apply_eq_smul hσ
  obtain ⟨Z, hZ, hZv⟩ := hθ.exists_mem_cartanP_lie_eq_log_smul hσ
  refine ⟨Z, hZ, fun x ↦ ?_⟩
  set D := LieDerivation.ad ℝ L Z
  have hD {v : L} {μ : ℝ} (hv : σ (θ v) = μ • v) : D v = (Real.log μ / 2) • v := by
    rw [← hZv v μ hv]
    simp [D]
  have hθv {v : L} {μ : ℝ} (hμ : μ ≠ 0) (hv : σ (θ v) = μ • v) : σ (θ (θ v)) = μ⁻¹ • θ v :=
    apply_apply_apply_eq_of_apply_apply_eq hθ.involutive hσ hμ hv
  -- On an eigenvector of eigenvalue `μ`, the conjugate `e^D θ e^{-D}` is `|μ|⁻¹ θ`.
  have hconj {v : L} {μ : ℝ} (hμ : μ ≠ 0) (hv : σ (θ v) = μ • v) :
      D.normedExp.conj θ v = |μ|⁻¹ • θ v := by
    have h₁ : (-D).normedExp v = Real.exp (-(Real.log μ / 2)) • v := by
      rw [Real.exp_eq_exp_ℝ]
      exact (-D).normedExp_apply_of_apply_eq_smul (by simp [hD hv])
    have h₂ : D.normedExp (θ v) = Real.exp (-(Real.log μ / 2)) • θ v := by
      rw [Real.exp_eq_exp_ℝ]
      exact D.normedExp_apply_of_apply_eq_smul (by rw [hD (hθv hμ hv), Real.log_inv, neg_div])
    rw [conj_apply, LieDerivation.symm_normedExp, h₁, map_smul, map_smul, h₂, smul_smul,
      ← Real.exp_add, ← neg_add, add_halves, Real.exp_neg, Real.exp_log_eq_abs hμ]
  have h : (σ : L →ₗ[ℝ] L) ∘ₗ (D.normedExp.conj θ : L →ₗ[ℝ] L) =
      (D.normedExp.conj θ : L →ₗ[ℝ] L) ∘ₗ (σ : L →ₗ[ℝ] L) := b.ext fun i ↦ by
    have hμ := hν i
    -- Both sides are the sign of `ν i` times `b i`.
    have hc : |ν i|⁻¹ * ν i = (ν i)⁻¹ * |(ν i)⁻¹|⁻¹ := by
      rw [abs_inv, inv_inv]
      field_simp
      exact (sq_abs _).symm
    simpa [hconj hμ (hb i), apply_eq_of_apply_apply_eq hσ hμ (hb i),
      hconj (inv_ne_zero hμ) (hθv hμ (hb i)), hb i, smul_smul, hθ.involutive (b i)] using
        congrArg (· • b i) hc
  exact LinearMap.congr_fun h x

/-- **Conjugacy of Cartan involutions.** Any two Cartan involutions `θ` and `θ'` of a real Lie
algebra are conjugate by an inner automorphism: `θ' = e^{ad Z} θ e^{-ad Z}` for some `Z` in the
`-1`-eigenspace `𝔭` of `θ`. -/
theorem exists_conj_normedExp_ad_eq [FiniteDimensional ℝ L] (hθ : θ.IsCartanInvolution)
    (hθ' : θ'.IsCartanInvolution) :
    ∃ Z ∈ θ.cartanP, (LieDerivation.ad ℝ L Z).normedExp.conj θ = θ' := by
  obtain ⟨Z, hZ, h⟩ := hθ.exists_conj_normedExp_ad_commute hθ'.involutive
  exact ⟨Z, hZ, (hθ.conj _).eq_of_commute hθ' h⟩

end LieEquiv.IsCartanInvolution
