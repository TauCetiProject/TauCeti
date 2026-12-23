/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.NormDet
public import TauCeti.Analysis.InnerProductSpace.Compression
public import TauCeti.NumberTheory.Height.FamilyOverPairs.Basic
import TauCeti.Analysis.InnerProductSpace.NormDet.Compression

/-!
# Gram determinants of lifts compared through gluing maps

Let `Θ_ϑ : Y → V_ϑ` be a family of linear maps of finite-dimensional inner product spaces (the
lifts at the twists `ϑ`), `G_ϑ : F → V_ϑ` gluing maps and `Θ° : Y → F` a map with
`c_ϑ G_ϑ* Θ_ϑ = Θ°` for nonzero scalars `c_ϑ`. The comparison operator `U_ϑ = N G_ϑ G_ϑ*` satisfies
`⟨Θ_ϑ y', U_ϑ Θ_ϑ y⟩ = N |c_ϑ|⁻² ⟨Θ° y', Θ° y⟩`, so the Gram determinant `normDet (Θ_ϑ) ^ 2` times
`Δ(ϑ) = det (pr U_ϑ)`, the determinant of the compression of `U_ϑ` to the range of `Θ_ϑ`, is
`(N |c_ϑ|⁻²)^d det (Θ°* Θ°)` with `d = dim Y`. For injective `Θ°` this gives
`normDet (Θ_1) ^ 2 / normDet (Θ_ϑ) ^ 2 = Δ(ϑ) / Δ(1) · (|c_ϑ|² / |c_1|²)^d`, and bounds on the
conjugates of `Δ(1)`, on `Δ(ξ_ι)` at the pairs `ι` and on the height of the scalar ratios bound
the height of the Gram determinant ratios.

## Main results

* `TauCeti.inner_smul_comp_adjoint_apply_of_smul_adjoint_comp_eq`: the pairing of the comparison
  operator on lifts.
* `TauCeti.normDet_sq_mul_det_orthogonalCompression_of_smul_adjoint_comp_eq`: the Gram determinant
  times the compressed comparison operator does not depend on the lift except through `|c_ϑ|`.
* `TauCeti.heightLe_normDet_sq_div_of_smul_adjoint_comp_eq`: the height of the ratios
  `normDet (Θ_1) ^ 2 / normDet (Θ_{ξ_ι}) ^ 2`.

## Attribution

Adapted from `New.Data.inner_goodLift_comparisonOp`,
`New.Data.IsComparisonOperator.exists_normDet_sq_mul_det_eq`, `New.Data.liftDeterminant_one_div_eq`,
`New.Data.heightLe_det_liftCompression_ratio` and `New.Data.heightLe_liftDeterminant_ratio` in
`src/New/OneLift/LiftVolumeHeight.lean` of leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean). There the maps are the theta lifts of good
forms, the gluing maps of Norms 7.1 and the period lift of Norms 7.3, and the comparison operator is
a structure with integrality and size conditions; here they are arbitrary maps, and the two
determinant bounds are hypotheses.
-/

public section

namespace TauCeti

open Module LinearMap PrimePadicIso

section General

variable {𝕜 Y F V : Type*} [RCLike 𝕜] [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y]
  [FiniteDimensional 𝕜 Y] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]

omit [FiniteDimensional 𝕜 Y] in
/-- **Comparison through a gluing map** (Norms 7.4). If `c G* Θ = Θ°` with `c ≠ 0`, then
`⟨Θ y', N G G* Θ y⟩ = N |c|⁻² ⟨Θ° y', Θ° y⟩`. -/
theorem inner_smul_comp_adjoint_apply_of_smul_adjoint_comp_eq (Θ : Y →ₗ[𝕜] V) (G : F →ₗ[𝕜] V)
    (Θ₀ : Y →ₗ[𝕜] F) {c : 𝕜} (hc : c ≠ 0) (h : c • G.adjoint ∘ₗ Θ = Θ₀) (N : 𝕜) (y' y : Y) :
    inner 𝕜 (Θ y') ((N • G ∘ₗ G.adjoint) (Θ y)) =
      N / (‖c‖ ^ 2 : ℝ) * inner 𝕜 (Θ₀ y') (Θ₀ y) := by
  have hG (z : Y) : G.adjoint (Θ z) = c⁻¹ • Θ₀ z := by
    rw [← h, LinearMap.smul_apply, LinearMap.comp_apply, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have hc' : ((‖c‖ ^ 2 : ℝ) : 𝕜) = (starRingEnd 𝕜) c * c := by
    simpa [RCLike.ofReal_pow] using (RCLike.conj_mul c).symm
  rw [LinearMap.smul_apply, LinearMap.comp_apply, inner_smul_right, ← adjoint_inner_left, hG, hG,
    inner_smul_left, inner_smul_right, hc', map_inv₀]
  field_simp

/-- **The Gram determinant times the compressed comparison operator** (Norms 7.4). If
`c G* Θ = Θ°` with `c ≠ 0`, then `normDet (Θ) ^ 2 · det (pr N G G*) = (N |c|⁻²)^d det (Θ°* Θ°)`,
with `pr` the orthogonal projection onto the range of `Θ` and `d = dim Y`. -/
theorem normDet_sq_mul_det_orthogonalCompression_of_smul_adjoint_comp_eq (Θ : Y →ₗ[𝕜] V)
    (G : F →ₗ[𝕜] V) (Θ₀ : Y →ₗ[𝕜] F) {c : 𝕜} (hc : c ≠ 0) (h : c • G.adjoint ∘ₗ Θ = Θ₀)
    (N : 𝕜) :
    ((Θ.normDet ^ 2 : ℝ) : 𝕜) * ((range Θ).orthogonalCompression (N • G ∘ₗ G.adjoint)).det =
      (N / (‖c‖ ^ 2 : ℝ)) ^ finrank 𝕜 Y * (Θ₀.adjoint ∘ₗ Θ₀).det := by
  have : CompleteSpace V := FiniteDimensional.completeSpace 𝕜 V
  have : CompleteSpace (range Θ) := FiniteDimensional.completeSpace 𝕜 _
  have key := ContinuousLinearMap.normDet_sq_mul_det_compression_range_of_inner_eq_smul
    (N • G ∘ₗ G.adjoint).toContinuousLinearMap Θ.toContinuousLinearMap
    (Θ₀.adjoint ∘ₗ Θ₀).toContinuousLinearMap (N / (‖c‖ ^ 2 : ℝ)) fun x y ↦ by
      simpa [adjoint_inner_right] using
        inner_smul_comp_adjoint_apply_of_smul_adjoint_comp_eq Θ G Θ₀ hc h N x y
  have e := (range Θ).orthogonalCompression_eq_compression
    (N • G ∘ₗ G.adjoint).toContinuousLinearMap
  rw [LinearMap.coe_toContinuousLinearMap] at e
  rw [e]
  exact key

end General

section Height

variable {Y F : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [FiniteDimensional ℂ Y]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- **The cost of one lift** (Norms 7.5, abstract form). Let `Θ_ϑ : Y → V_ϑ` be lifts,
`G_ϑ : F → V_ϑ` gluing maps and `Θ° : Y → F` injective with `c_ϑ G_ϑ* Θ_ϑ = Θ°`, and let
`Δ(ϑ) = det (pr N G_ϑ G_ϑ*)` on the range of `Θ_ϑ`, `N ≠ 0`. If every conjugate of `Δ(1)` is at
most `e^A`, `|ι(Δ(ξ_ι))| ≤ e^{e_ℓ}` for the twists `ξ_ι = θ ι`, `A + ∑_{ℓ ∈ S} e_ℓ ≤ B`, and the
ratios `|c_{ξ_ι}|² / |c_1|²` have height at most `B'`, then the Gram determinant ratios
`normDet (Θ_1) ^ 2 / normDet (Θ_{ξ_ι}) ^ 2` have height at most `B + d B'`, `d = dim Y`. -/
theorem heightLe_normDet_sq_div_of_smul_adjoint_comp_eq {Tw : Type*} [One Tw] {W : Tw → Type*}
    [∀ ϑ, NormedAddCommGroup (W ϑ)] [∀ ϑ, InnerProductSpace ℂ (W ϑ)]
    [∀ ϑ, FiniteDimensional ℂ (W ϑ)]
    (Θ : ∀ ϑ, Y →ₗ[ℂ] W ϑ) (G : ∀ ϑ, F →ₗ[ℂ] W ϑ)
    (Θ₀ : Y →ₗ[ℂ] F) (hΘ₀ : Function.Injective Θ₀) (c : Tw → ℂ)
    (h : ∀ ϑ, c ϑ • (G ϑ).adjoint ∘ₗ Θ ϑ = Θ₀) {N : ℂ} (hN : N ≠ 0)
    (θ : PrimePadicIso → Tw) {A B B' : ℝ} (e : ℕ → ℝ)
    (harch : ∀ σ : ℂ ≃+* ℂ,
      ‖σ ((range (Θ 1)).orthogonalCompression (N • G 1 ∘ₗ (G 1).adjoint)).det‖ ≤ Real.exp A)
    (hpadic : ∀ ι : PrimePadicIso, ‖ι.iso ((range (Θ (θ ι))).orthogonalCompression
      (N • G (θ ι) ∘ₗ (G (θ ι)).adjoint)).det‖ ≤ Real.exp (e ι.prime))
    (hS : ∀ S : Finset ℕ, (∀ ℓ ∈ S, ℓ.Prime) → A + ∑ ℓ ∈ S, e ℓ ≤ B)
    (hratio : HeightLe (fun ι ↦ ((‖c (θ ι)‖ ^ 2 / ‖c 1‖ ^ 2 : ℝ) : ℂ)) B') :
    HeightLe (fun ι ↦ (((Θ 1).normDet ^ 2 / (Θ (θ ι)).normDet ^ 2 : ℝ) : ℂ))
      (B + finrank ℂ Y * B') := by
  set Δ : Tw → ℂ := fun ϑ ↦
    ((range (Θ ϑ)).orthogonalCompression (N • G ϑ ∘ₗ (G ϑ).adjoint)).det
  set K : ℂ := (Θ₀.adjoint ∘ₗ Θ₀).det
  set d := finrank ℂ Y
  have hΔh (hΔ1 : Δ 1 ≠ 0) : HeightLe (fun ι ↦ Δ (θ ι) / Δ 1) B :=
    HeightLe.of_mul_le hΔ1 harch e (fun ι ↦ by
      simpa only [mul_div_cancel₀ _ hΔ1] using hpadic ι) hS
  rcases subsingleton_or_nontrivial Y with hY | hY
  · -- For `Y = 0` all the determinants are `1`.
    have hΔ (ϑ : Tw) : Δ ϑ = 1 := by
      have : Subsingleton (range (Θ ϑ)) :=
        ⟨fun ⟨_, y, hy⟩ ⟨_, z, hz⟩ ↦ by simp [← hy, ← hz, Subsingleton.elim y z]⟩
      exact LinearMap.det_eq_one_of_subsingleton _
    have hd : d = 0 := finrank_zero_of_subsingleton
    simpa [hΔ, hd, normDet_of_subsingleton] using hΔh (by simp [hΔ])
  have hc (ϑ : Tw) : c ϑ ≠ 0 := fun h0 ↦ by
    obtain ⟨y, hy⟩ := exists_ne (0 : Y)
    exact hy (hΘ₀ (by rw [← h ϑ, h0, zero_smul, LinearMap.zero_apply, map_zero]))
  have hK : K ≠ 0 := by
    rw [show K = ((Θ₀.normDet ^ 2 : ℝ) : ℂ) from (normDet_sq Θ₀).symm]
    exact_mod_cast pow_ne_zero 2 (fun h ↦ normDet_eq_zero_iff_ker_ne_bot.1 h (ker_eq_bot.2 hΘ₀))
  have hkey (ϑ : Tw) : ((Θ ϑ).normDet ^ 2 : ℝ) * Δ ϑ = (N / (‖c ϑ‖ ^ 2 : ℝ)) ^ d * K :=
    normDet_sq_mul_det_orthogonalCompression_of_smul_adjoint_comp_eq (Θ ϑ) (G ϑ) Θ₀ (hc ϑ) (h ϑ) N
  have hcn (ϑ : Tw) : ((‖c ϑ‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.2 (hc ϑ))
  have hΔ0 (ϑ : Tw) : Δ ϑ ≠ 0 := right_ne_zero_of_mul
    ((hkey ϑ).trans_ne (mul_ne_zero (pow_ne_zero _ (div_ne_zero hN (hcn ϑ))) hK))
  -- `Z(1) / Z(ϑ) = Δ(ϑ) / Δ(1) · (|c_ϑ|² / |c_1|²)^d`
  have hid (ϑ : Tw) : ((((Θ 1).normDet ^ 2 / (Θ ϑ).normDet ^ 2 : ℝ)) : ℂ) =
      Δ ϑ / Δ 1 * (((‖c ϑ‖ ^ 2 / ‖c 1‖ ^ 2 : ℝ) : ℂ)) ^ d := by
    have h1 := hkey 1
    have h2 := hkey ϑ
    rw [Complex.ofReal_div, eq_div_of_mul_eq (hΔ0 1) h1, eq_div_of_mul_eq (hΔ0 ϑ) h2,
      Complex.ofReal_div]
    field_simp [hΔ0 1, hΔ0 ϑ, hK]
    rw [← div_pow]
    congr 1
    field_simp [hN, hcn 1, hcn ϑ]
  refine ((hΔh (hΔ0 1)).mul (hratio.pow d)).mono le_rfl fun ι ↦ le_of_eq ?_
  rw [hid, Pi.mul_apply, Pi.pow_apply]

end Height

end TauCeti
