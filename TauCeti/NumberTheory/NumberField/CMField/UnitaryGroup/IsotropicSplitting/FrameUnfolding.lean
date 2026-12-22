/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.OrbitCutoff.OrbitSum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Haar
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.RationalParabolic
import TauCeti.Data.Matrix.Countable
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting.WittOrbit
import TauCeti.LinearAlgebra.Matrix.Range
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Compact

/-!
# Unfolding sums over the isotropic frames of a hermitian space

Let `V = (J, x)` be a framed hermitian space of signs `s` on `n` over a CM field `E`, with rational
points `Γ_V` in the adelic group `G(s)`, and let `D = (k, l, ι)` be an isotropic splitting of `J`
along `p`, with rational parabolic subgroup `P_D(E)`. By Witt's theorem the subspaces of `E^n`
spanned by isotropic frames of rank `|p|` form one orbit under `Γ_V`, and `P_D(E)` is the
stabiliser of the subspace spanned by `k`. The frames of that subspace are the matrices `k a` with
`a ∈ GL_p(E)`. A sum over the isotropic frames, integrated over `Γ_V \ G(s)`, is therefore an
integral over `P_D(E) \ G(s)` of a sum over `GL_p(E)`. For `p = Unit` this is the unfolding of a sum
over the nonzero isotropic vectors along the orbit of isotropic lines.

## Main results

* `TauCeti.IsotropicSplitting.tsum_k_mul_mul_of_mem_rationalParabolic`: for an equivariant family,
  the sum over the frames `k a` is invariant under `P_D(E)`.
* `TauCeti.IsotropicSplitting.integral_tsum_eq_integral_tsum_k_mul`: the unfolding.

## Attribution

Adapted from the unfolding step of `New.Exchange.exists_unfold_constant_term` and from
`New.Exchange.lineSum_smul` and `New.Exchange.splittingLine_mem_orbit` in
`src/Lib/SiegelWeil/Tower/ConstantTerm.lean` of leanprover-community/riemann-hypothesis at
`bc0e48a9c6` (https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, descended
from https://github.com/lsernau/grh-lean). There the splitting is along one line and the summands
are the terms of a constant term; here the frames have any rank and the summands are any
equivariant family.
-/

public section

open Matrix MeasureTheory MulAction NumberField Pointwise
open scoped MatrixGroups ENNReal

namespace TauCeti.IsotropicSplitting

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {n n₀ p : Type*} [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p]
  [DecidableEq p] {s : n → ℤˣ} {V : FramedHermitianSpace E s} {A₀ : Matrix n₀ n₀ E}
  (D : IsotropicSplitting V.gram A₀ p) {F : Type*}

/-- **The sum over the frames of one subspace is invariant under the rational parabolic subgroup.**
Let `f_ξ`, for the rational `n × p` matrices `ξ`, be functions on `G(s)` with
`f_{γξ}(γ h) = f_ξ(h)` for the rational points `γ`. Then `∑_{a ∈ GL_p(E)} f_{k a}`, the sum over the
frames spanning the subspace of `k`, is invariant under left multiplication by `P_D(E)`. -/
theorem tsum_k_mul_mul_of_mem_rationalParabolic [AddCommMonoid F] [TopologicalSpace F]
    {f : Matrix n p E → adelicUnitaryGroup E s → F}
    (heq : ∀ (γ : unitaryGroupOf V.gram) ξ h, f (γ • ξ) (V.rationalEmbedding γ * h) = f ξ h)
    {g : adelicUnitaryGroup E s} (hg : g ∈ D.rationalParabolic) (h : adelicUnitaryGroup E s) :
    ∑' a : GL p E, f (D.k * (a : Matrix p p E)) (g * h) =
      ∑' a : GL p E, f (D.k * (a : Matrix p p E)) h := by
  obtain ⟨γ, hγ, rfl⟩ := D.mem_rationalParabolic_iff.1 hg
  obtain ⟨a₀, ha₀⟩ := D.mem_parabolic_iff.1 hγ
  -- `γ (k a) = k (a₀ a)`, so `γ` permutes the frames `k a`.
  rw [← (Equiv.mulLeft a₀).tsum_eq]
  refine tsum_congr fun a ↦ ?_
  rw [← heq γ (D.k * (a : Matrix p p E)) h, Subgroup.smul_def, GeneralLinearGroup.smul_def,
    ← Matrix.mul_assoc, ha₀, Equiv.coe_mulLeft, Units.val_mul, Matrix.mul_assoc]

/-- If `f_{γξ}(γ h) = f_ξ(h)` for the rational points `γ`, and `f_ξ = 0` unless `ξ` is an isotropic
frame, then every `f_ξ` is measurable as soon as `f_k` is: it is zero or a left translate of
`f_k`. -/
private theorem measurable_of_measurable_k [Zero F] [MeasurableSpace F]
    {f : Matrix n p E → adelicUnitaryGroup E s → F} (hf : Measurable (f D.k))
    (heq : ∀ (γ : unitaryGroupOf V.gram) ξ h, f (γ • ξ) (V.rationalEmbedding γ * h) = f ξ h)
    (h_supp : ∀ ξ, f ξ ≠ 0 → Function.Injective ξ.mulVec ∧ ξᴴ * V.gram * ξ = 0)
    (ξ : Matrix n p E) : Measurable (f ξ) := by
  by_cases hξ : f ξ = 0
  · exact hξ ▸ measurable_const
  · obtain ⟨γ, rfl⟩ : ξ ∈ orbit (unitaryGroupOf V.gram) D.k := by
      rw [D.orbit_k (TauCeti.NumberField.IsCMField.exists_star_ne_self E)]
      exact h_supp ξ hξ
    have h_eq : f (γ • D.k) = fun h ↦ f D.k ((V.rationalEmbedding γ)⁻¹ * h) :=
      funext fun h ↦ by rw [← heq γ D.k, mul_inv_cancel_left]
    exact h_eq ▸ hf.comp (measurable_const_mul _)

/-- **Unfolding a sum over rational matrices along an isotropic splitting.** Let `f_ξ`, for the
rational `n × p` matrices `ξ`, be functions on `G(s)` with `f_{γξ}(γ h) = f_ξ(h)` for the rational
points `γ`, such that `f_ξ = 0` unless `ξ` has independent columns and is isotropic, `ξ* J ξ = 0`.
Suppose that `f_k` is measurable, that `∑_ξ f_ξ(h)` converges for every `h`, and that either
`∑_ξ ‖f_ξ‖` has finite integral over `Γ_V \ G(s)` or `∑_{a ∈ GL_p(E)} f_{k a}` is integrable over
`P_D(E) \ G(s)`. Then `∑_ξ f_ξ` is integrable over `Γ_V \ G(s)`, `∑_{a ∈ GL_p(E)} f_{k a}` is
integrable over `P_D(E) \ G(s)`, and
`∫_{Γ_V \ G(s)} ∑_ξ f_ξ = ∫_{P_D(E) \ G(s)} ∑_{a ∈ GL_p(E)} f_{k a}`. -/
theorem integral_tsum_eq_integral_tsum_k_mul [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    {μ : Measure (adelicUnitaryGroup E s)} [μ.IsHaarMeasure]
    {f : Matrix n p E → adelicUnitaryGroup E s → F} (hf : Measurable (f D.k))
    (heq : ∀ (γ : unitaryGroupOf V.gram) ξ h, f (γ • ξ) (V.rationalEmbedding γ * h) = f ξ h)
    (h_supp : ∀ ξ, f ξ ≠ 0 → Function.Injective ξ.mulVec ∧ ξᴴ * V.gram * ξ = 0)
    (h_sum : ∀ h, Summable fun ξ ↦ f ξ h)
    (h_fin : ∫⁻ h, ∑' ξ, ‖f ξ h‖ₑ ∂V.rationalPoints.cutoffMeasure μ < ∞ ∨
      Integrable (fun h ↦ ∑' a : GL p E, f (D.k * (a : Matrix p p E)) h)
        (D.rationalParabolic.cutoffMeasure μ)) :
    Integrable (fun h ↦ ∑' ξ, f ξ h) (V.rationalPoints.cutoffMeasure μ) ∧
      Integrable (fun h ↦ ∑' a : GL p E, f (D.k * (a : Matrix p p E)) h)
        (D.rationalParabolic.cutoffMeasure μ) ∧
      ∫ h, ∑' ξ, f ξ h ∂V.rationalPoints.cutoffMeasure μ =
        ∫ h, ∑' a : GL p E, f (D.k * (a : Matrix p p E)) h
          ∂D.rationalParabolic.cutoffMeasure μ := by
  have hσ := TauCeti.NumberField.IsCMField.exists_star_ne_self E
  have : DiscreteTopology V.rationalEmbedding.range := by
    rw [← FramedHermitianSpace.rationalPoints_def]
    infer_instance
  have h_meas := D.measurable_of_measurable_k hf heq h_supp
  -- The sum over the frames spanning `W`.
  let S (W : Submodule E (n → E)) (h : adelicUnitaryGroup E s) : F :=
    ∑' ξ : (fun ξ : Matrix n p E ↦ LinearMap.range ξ.mulVecLin) ⁻¹' {W}, f ξ h
  have hS_k : S (LinearMap.range D.k.mulVecLin) =
      fun h ↦ ∑' a : GL p E, f (D.k * (a : Matrix p p E)) h :=
    funext fun h ↦ by
      -- `a ↦ k a` is a bijection from `GL_p(E)` onto the frames spanning the range of `k`.
      have := (GeneralLinearGroup.equivRangeMulVecLinEq
        (mulVec_injective_of_mul_eq_one D.kCoord_mul_k)).tsum_eq fun ξ ↦ f ξ.val h
      simp only [GeneralLinearGroup.coe_equivRangeMulVecLinEq_apply] at this
      exact this.symm
  have hS_smul (γ : unitaryGroupOf V.gram) (W : Submodule E (n → E)) (h) :
      S (γ • W) (V.rationalEmbedding γ * h) = S W h := by
    have h_range (ξ : Matrix n p E) :
        LinearMap.range ξ.mulVecLin = W ↔ LinearMap.range (γ • ξ).mulVecLin = γ • W := by
      rw [Subgroup.smul_def γ ξ, GeneralLinearGroup.smul_def, Subgroup.smul_def γ W,
        ← GeneralLinearGroup.smul_range_mulVecLin, smul_left_cancel_iff]
    let σ : (fun ξ : Matrix n p E ↦ LinearMap.range ξ.mulVecLin) ⁻¹' {W} ≃
        (fun ξ : Matrix n p E ↦ LinearMap.range ξ.mulVecLin) ⁻¹' {γ • W} :=
      (MulAction.toPerm γ).subtypeEquiv h_range
    exact (σ.tsum_eq fun ξ ↦ f ξ (V.rationalEmbedding γ * h)).symm.trans
      (tsum_congr fun ξ ↦ heq γ ξ h)
  have h_orbit (h) : Function.support (fun W ↦ S W h) ⊆
      orbit (unitaryGroupOf V.gram) (LinearMap.range D.k.mulVecLin) := by
    intro W hW
    obtain ⟨⟨ξ, hξW⟩, hξ⟩ := not_forall.1 fun h_all ↦ hW ((tsum_congr h_all).trans tsum_zero)
    rw [D.orbit_range_mulVecLin_k hσ]
    obtain ⟨h_inj, h_iso⟩ := h_supp ξ fun h₀ ↦ hξ (congrFun h₀ h)
    exact ⟨ξ, h_inj, h_iso, hξW.symm⟩
  have h_total (h) : ∑' ξ, f ξ h =
      ∑' W : orbit (unitaryGroupOf V.gram) (LinearMap.range D.k.mulVecLin), S W h := by
    rw [tsum_subtype_eq_of_support_subset (h_orbit h)]
    exact ((h_sum h).hasSum.tsum_fiberwise _).tsum_eq.symm
  -- The sums over the orbit of the norms of the `S W` are bounded by the sum of the norms.
  have h_le (h) : ∑' W : orbit (unitaryGroupOf V.gram) (LinearMap.range D.k.mulVecLin),
      ‖S W h‖ₑ ≤ ∑' ξ, ‖f ξ h‖ₑ :=
    calc _ ≤ ∑' W : orbit (unitaryGroupOf V.gram) (LinearMap.range D.k.mulVecLin),
          ∑' ξ : (fun ξ : Matrix n p E ↦ LinearMap.range ξ.mulVecLin) ⁻¹' {W.val}, ‖f ξ h‖ₑ :=
          tsum_le_tsum fun _ ↦ eNorm_tsum_le_tsum_eNorm
      _ ≤ ∑' W, ∑' ξ : (fun ξ : Matrix n p E ↦ LinearMap.range ξ.mulVecLin) ⁻¹' {W}, ‖f ξ h‖ₑ :=
          tsum_comp_le_tsum_of_injective Subtype.val_injective fun W ↦
            ∑' ξ : (fun ξ : Matrix n p E ↦ LinearMap.range ξ.mulVecLin) ⁻¹' {W}, ‖f ξ h‖ₑ
      _ = ∑' ξ, ‖f ξ h‖ₑ :=
          tsum_fiberwise (fun ξ ↦ ‖f ξ h‖ₑ) fun ξ : Matrix n p E ↦ LinearMap.range ξ.mulVecLin
  rw [FramedHermitianSpace.rationalPoints_def] at h_fin
  obtain ⟨-, h₁, h₃, h₂⟩ := V.rationalEmbedding.integral_tsum_orbit_eq_integral_map_stabilizer
    V.rationalEmbedding_injective (μ := μ) (k := S) (y := LinearMap.range D.k.mulVecLin)
    (Measurable.tsum fun ξ ↦ h_meas ξ) (fun γ ↦ hS_smul γ _)
    (h_fin.imp (fun h_lt ↦ (lintegral_mono h_le).trans_lt h_lt)
      fun h_int ↦ by rwa [D.stabilizer_range_mulVecLin_k, ← rationalParabolic_def, hS_k])
  simp only [← h_total, D.stabilizer_range_mulVecLin_k, ← rationalParabolic_def, hS_k,
    ← FramedHermitianSpace.rationalPoints_def] at h₁ h₂ h₃
  exact ⟨h₁, h₃, h₂⟩

end TauCeti.IsotropicSplitting
