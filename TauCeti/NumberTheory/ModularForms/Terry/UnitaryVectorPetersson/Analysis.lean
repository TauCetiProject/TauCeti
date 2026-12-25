/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Terry.UnitaryVectorPetersson.Basic

/-!
# Analytic bounds for unitary vector-valued Petersson pairings

This file develops continuity and finite-dimensional norm estimates for the invariant Hermitian
forms used in the all-cusp Petersson construction.
-/

public section

noncomputable section

open Filter MeasureTheory UpperHalfPlane Complex
open Matrix.SpecialLinearGroup

open scoped ComplexConjugate MatrixGroups ModularForm Topology Manifold

namespace TauCeti
namespace UnitaryVectorPetersson

variable {Γ : Subgroup SL(2, ℤ)}

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- The supplied complex sesquilinear form, bundled as a continuous real bilinear map for the
original finite-dimensional ambient norm. -/
@[expose] noncomputable def InvariantHermitianData.formRCLM [FiniteDimensional ℂ V]
    (H : InvariantHermitianData Γ V) : V →L[ℝ] V →L[ℝ] ℂ := by
  let B : V →ₗ[ℝ] V →ₗ[ℝ] ℂ := LinearMap.mk₂ ℝ (fun x y ↦ H.form x y)
    (fun x y z ↦ by simp)
    (fun r x y ↦ by
      change H.form ((r : ℂ) • x) y = (r : ℂ) * H.form x y
      rw [H.form.map_smulₛₗ]
      simp)
    (fun x y z ↦ by simp)
    (fun r x y ↦ by simp [Complex.real_smul])
  let BcInner : V →ₗ[ℝ] V →L[ℝ] ℂ :=
    (LinearMap.toContinuousLinearMap : (V →ₗ[ℝ] ℂ) ≃ₗ[ℝ] V →L[ℝ] ℂ).toLinearMap.comp B
  exact LinearMap.toContinuousLinearMap BcInner

@[simp]
theorem InvariantHermitianData.formRCLM_apply [FiniteDimensional ℂ V]
    (H : InvariantHermitianData Γ V) (x y : V) : H.formRCLM x y = H.form x y := rfl

/-- Continuity of the supplied form after two continuous finite-dimensional inputs. -/
theorem InvariantHermitianData.continuous_form_comp [FiniteDimensional ℂ V]
    (H : InvariantHermitianData Γ V) {X : Type*} [TopologicalSpace X]
    {f g : X → V} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x ↦ H.form (f x) (g x) := by
  rw [show (fun x ↦ H.form (f x) (g x)) =
      fun x ↦ H.formRCLM (f x) (g x) by funext x; exact (H.formRCLM_apply _ _).symm]
  exact (H.formRCLM.continuous.comp hf).clm_apply hg

/-- In finite dimension the real quadratic form supplied by `H` is continuous for the original
norm.  The proof explicitly restricts the sesquilinear form to an `ℝ`-bilinear map and bundles
both arguments continuously; no compatibility between the original norm and `H` is assumed. -/
theorem InvariantHermitianData.normSq_continuous [FiniteDimensional ℂ V]
    (H : InvariantHermitianData Γ V) : Continuous H.normSq := by
  change Continuous fun x ↦ (H.form x x).re
  exact continuous_re.comp (H.continuous_form_comp continuous_id continuous_id)

/-- In finite dimension the supplied sesquilinear form is bounded for the original ambient norm.
This is the mixed analogue of `normSq_continuous`; it does not replace the ambient norm by the
norm induced by `H`. -/
theorem InvariantHermitianData.exists_form_norm_bound [FiniteDimensional ℂ V]
    (H : InvariantHermitianData Γ V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : V, ‖H.form x y‖ ≤ C * ‖x‖ * ‖y‖ := by
  let Bc := H.formRCLM
  refine ⟨‖Bc‖, norm_nonneg Bc, fun x y ↦ ?_⟩
  calc
    ‖H.form x y‖ = ‖Bc x y‖ := rfl
    _ ≤ ‖Bc x‖ * ‖y‖ := (Bc x).le_opNorm y
    _ ≤ (‖Bc‖ * ‖x‖) * ‖y‖ := by
      exact mul_le_mul_of_nonneg_right (Bc.le_opNorm x) (norm_nonneg y)
    _ = ‖Bc‖ * ‖x‖ * ‖y‖ := rfl

/-- The positive quadratic form has a strictly positive lower constant and a finite upper
constant on the unit sphere of the original norm.  In dimension zero the sphere is empty. -/
theorem InvariantHermitianData.exists_normSq_unit_bounds [FiniteDimensional ℂ V]
    (H : InvariantHermitianData Γ V) :
    ∃ m M : ℝ, 0 < m ∧ ∀ x : V, ‖x‖ = 1 → m ≤ H.normSq x ∧ H.normSq x ≤ M := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · let _ := hV
    refine ⟨1, 1, zero_lt_one, fun x hx ↦ ?_⟩
    have : x = 0 := Subsingleton.elim x 0
    subst x
    simp at hx
  · let _ := hV
    let _ := FiniteDimensional.proper_rclike ℂ V
    have hs : IsCompact (Metric.sphere (0 : V) 1) := isCompact_sphere _ _
    have hne : (Metric.sphere (0 : V) 1).Nonempty :=
      NormedSpace.sphere_nonempty.mpr zero_le_one
    obtain ⟨xmin, hxmin, hmin⟩ :=
      hs.exists_isMinOn hne H.normSq_continuous.continuousOn
    obtain ⟨xmax, _hxmax, hmax⟩ :=
      hs.exists_isMaxOn hne H.normSq_continuous.continuousOn
    refine ⟨H.normSq xmin, H.normSq xmax, ?_, fun x hx ↦ ⟨hmin ?_, hmax ?_⟩⟩
    · refine lt_of_le_of_ne (H.normSq_nonneg xmin) ?_
      intro hzero
      have : xmin = 0 := (H.normSq_eq_zero xmin).mp hzero.symm
      subst xmin
      simp at hxmin
    · simpa [Metric.mem_sphere, dist_zero_right] using hx
    · simpa [Metric.mem_sphere, dist_zero_right] using hx

/-- Comparison of the supplied positive Hermitian form with the original norm. -/
theorem InvariantHermitianData.exists_normSq_bounds [FiniteDimensional ℂ V]
    (H : InvariantHermitianData Γ V) :
    ∃ m M : ℝ, 0 < m ∧ ∀ x : V,
      m * ‖x‖ ^ 2 ≤ H.normSq x ∧ H.normSq x ≤ M * ‖x‖ ^ 2 := by
  obtain ⟨m, M, hm, hb⟩ := H.exists_normSq_unit_bounds
  refine ⟨m, M, hm, fun x ↦ ?_⟩
  by_cases hx : x = 0
  · subst x
    have hq0 : H.normSq 0 = 0 := (H.normSq_eq_zero 0).mpr rfl
    simp [hq0]
  · let u : V := (‖x‖⁻¹ : ℂ) • x
    have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    have hu : ‖u‖ = 1 := by
      simp [u, norm_smul, hnorm]
    have hxu : (‖x‖ : ℂ) • u = x := by
      simp [u, smul_smul, hnorm]
    have hq : H.normSq x = ‖x‖ ^ 2 * H.normSq u := calc
      H.normSq x = H.normSq ((‖x‖ : ℂ) • u) := congrArg H.normSq hxu.symm
      _ = ‖(‖x‖ : ℂ)‖ ^ 2 * H.normSq u := H.normSq_smul _ _
      _ = ‖x‖ ^ 2 * H.normSq u := by simp
    obtain ⟨hlo, hhi⟩ := hb u hu
    constructor <;> nlinarith [sq_nonneg ‖x‖]

/-- Invariance of `H` gives a single ambient-norm bound for every element of the representation;
the constant is independent of `γ`. -/
theorem InvariantHermitianData.exists_uniform_action_sq_bound [FiniteDimensional ℂ V]
    (H : InvariantHermitianData Γ V) :
    ∃ C : ℝ, 0 < C ∧ ∀ (γ : Γ) (x : V), ‖H.action γ x‖ ^ 2 ≤ C * ‖x‖ ^ 2 := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · let _ := hV
    refine ⟨1, zero_lt_one, fun γ x ↦ ?_⟩
    have : x = 0 := Subsingleton.elim x 0
    subst x
    simp
  · let _ := hV
    obtain ⟨m, M, hm, hb⟩ := H.exists_normSq_bounds
    obtain ⟨x₀, hx₀⟩ : ∃ x₀ : V, x₀ ≠ 0 := exists_ne 0
    let u : V := (‖x₀‖⁻¹ : ℂ) • x₀
    have hu : ‖u‖ = 1 := by
      simp [u, norm_smul, norm_ne_zero_iff.mpr hx₀]
    have hmM : m ≤ M := by
      obtain ⟨hmu, huM⟩ := hb u
      rw [hu, one_pow, mul_one] at hmu huM
      nlinarith
    have hM : 0 < M := hm.trans_le hmM
    refine ⟨M / m, div_pos hM hm, fun γ x ↦ ?_⟩
    obtain ⟨ha, -⟩ := hb (H.action γ x)
    obtain ⟨-, hx⟩ := hb x
    rw [H.normSq_action] at ha
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hm).mpr
    nlinarith

/-- Uniform boundedness of the representation in the original norm, including the
zero-dimensional case. -/
theorem InvariantHermitianData.exists_uniform_action_norm_bound [FiniteDimensional ℂ V]
    (H : InvariantHermitianData Γ V) :
    ∃ K : ℝ, 0 < K ∧ ∀ (γ : Γ) (x : V), ‖H.action γ x‖ ≤ K * ‖x‖ := by
  obtain ⟨C, hC, hbound⟩ := H.exists_uniform_action_sq_bound
  refine ⟨√C, Real.sqrt_pos.2 hC, fun γ x ↦ ?_⟩
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt hC.le]
  exact hbound γ x

/-- A single ambient-norm constant controls every positive and negative power of every
strict-width cusp translation. -/
theorem InvariantHermitianData.exists_strictTranslation_zpow_norm_bound
    [FiniteDimensional ℂ V] (H : InvariantHermitianData Γ V) :
    ∃ K : ℝ, 0 < K ∧ ∀ (σ : SL(2, ℤ)) (n : ℤ) (x : V),
      ‖H.action ((strictTranslation (Γ := Γ) σ) ^ n) x‖ ≤ K * ‖x‖ := by
  obtain ⟨K, hK, hbound⟩ := H.exists_uniform_action_norm_bound
  exact ⟨K, hK, fun σ n x ↦ hbound _ x⟩


namespace ActualCuspFunction

variable [Γ.FiniteIndex]

/-- All integral strict-width translates of every cusp-coordinate value obey one ambient-norm
bound.  The constant is independent of the cusp representative and the translate. -/
theorem exists_weightSlash_strictLevel_zsmul_norm_bound [FiniteDimensional ℂ V]
    (H : InvariantHermitianData Γ V) (k : ℤ) (F : ActualCuspFunction H k) :
    ∃ K : ℝ, 0 < K ∧ ∀ (σ : SL(2, ℤ)) (n : ℤ) (τ : ℍ),
      ‖weightSlash k σ F ((((Γ.strictLevel : ℤ) * n : ℤ) : ℝ) +ᵥ τ)‖ ≤
        K * ‖weightSlash k σ F τ‖ := by
  obtain ⟨K, hK, hbound⟩ := H.exists_strictTranslation_zpow_norm_bound
  refine ⟨K, hK, fun σ n τ ↦ ?_⟩
  rw [F.weightSlash_strictLevel_zsmul H k]
  exact hbound σ n (weightSlash k σ F τ)

/-- The strict-width cusp condition implies unrestricted vanishing at imaginary infinity.  The
proof uses the `H`-derived uniform bound for every positive and negative monodromy power; it does
not assert that the supplied representation is isometric for the ambient norm. -/
theorem tendsto_weightSlash_atImInfty [FiniteDimensional ℂ V]
    (H : InvariantHermitianData Γ V) (k : ℤ) (F : ActualCuspFunction H k)
    (σ : SL(2, ℤ)) : Tendsto (weightSlash k σ F) atImInfty (𝓝 0) := by
  obtain ⟨K, hK, hbound⟩ := F.exists_weightSlash_strictLevel_zsmul_norm_bound H k
  have hstrip := F.vanishes.2 σ
  rw [Metric.tendsto_nhds] at hstrip ⊢
  intro ε hε
  have hsmall := eventually_inf_principal.mp (hstrip (ε / K) (div_pos hε hK))
  obtain ⟨A, hA⟩ := (atImInfty_mem _).mp hsmall
  refine (atImInfty_mem _).mpr ⟨A, fun τ hτ ↦ ?_⟩
  obtain ⟨n, z, hz, rfl⟩ := exists_strictWidthStrip_vadd (Γ := Γ) τ
  rw [vadd_im] at hτ
  have hzsmall := hA z hτ hz
  change dist (weightSlash k σ F
    ((((Γ.strictLevel : ℤ) * n : ℤ) : ℝ) +ᵥ z)) 0 < ε
  rw [dist_zero_right] at hzsmall ⊢
  exact (hbound σ n z).trans_lt <| calc
    K * ‖weightSlash k σ F z‖ < K * (ε / K) := mul_lt_mul_of_pos_left hzsmall hK
    _ = ε := by field_simp

/-- Restriction to a finite-index subgroup preserves an actual cusp function.  The cusp
condition follows from the already-derived unrestricted limit, hence does not require comparing
the two groups' strict widths. -/
@[expose]
def restrict {Γ' : Subgroup SL(2, ℤ)} [Γ'.FiniteIndex]
    [FiniteDimensional ℂ V] (H : InvariantHermitianData Γ V) (k : ℤ) (hle : Γ' ≤ Γ)
    (F : ActualCuspFunction H k) : ActualCuspFunction (H.restrict hle) k where
  toFun := F
  holomorphic := F.holomorphic
  automorphic := by
    unfold IsVectorAutomorphic
    intro γ τ
    change F ((γ : SL(2, ℤ)) • τ) =
      (UpperHalfPlane.denom (mapGL ℝ (γ : SL(2, ℤ))) τ : ℂ) ^ k •
        H.action (⟨γ, hle γ.property⟩ : Γ) (F τ)
    exact F.automorphic (⟨γ, hle γ.property⟩ : Γ) τ
  vanishes := ⟨Γ'.strictLevel_pos, fun σ ↦
    (F.tendsto_weightSlash_atImInfty H k σ).mono_left inf_le_left⟩

@[simp]
theorem coe_restrict {Γ' : Subgroup SL(2, ℤ)} [Γ'.FiniteIndex]
    [FiniteDimensional ℂ V] (H : InvariantHermitianData Γ V) (k : ℤ) (hle : Γ' ≤ Γ)
    (F : ActualCuspFunction H k) : ⇑(F.restrict H k hle) = F := by
  funext τ
  change F.toFun τ = F.toFun τ
  rfl

/-- Transport an actual cusp function through an arbitrary invertible linear change of
coordinates.  The target Hermitian form is the pullback form, so no ambient-norm isometry of
`P` is assumed. -/
@[expose]
def transport [FiniteDimensional ℂ V]
    (H : InvariantHermitianData Γ V) (P : V ≃ₗ[ℂ] W) (k : ℤ)
    (F : ActualCuspFunction H k) : ActualCuspFunction (H.transport P) k where
  toFun := fun τ ↦ P (F τ)
  holomorphic := by
    let Pc : V →L[ℂ] W := ⟨P.toLinearMap, P.toLinearMap.continuous_of_finiteDimensional⟩
    exact Pc.mdifferentiable.comp F.holomorphic
  automorphic := by
    unfold IsVectorAutomorphic
    intro γ τ
    change P (F (γ • τ)) =
      (UpperHalfPlane.denom (mapGL ℝ (γ : SL(2, ℤ))) τ : ℂ) ^ k •
        (H.transport P).action γ (P (F τ))
    rw [F.transform H k γ τ, map_smul, H.transport_action_apply]
  vanishes := by
    refine ⟨Γ.strictLevel_pos, fun σ ↦ ?_⟩
    let Pc : V →L[ℂ] W := ⟨P.toLinearMap, P.toLinearMap.continuous_of_finiteDimensional⟩
    have heq : weightSlash k σ (fun τ ↦ P (F τ)) =
        fun τ ↦ Pc (weightSlash k σ F τ) := by
      funext τ
      change (UpperHalfPlane.denom (mapGL ℝ σ) τ : ℂ) ^ (-k) •
          P (F.toFun (σ • τ)) =
        P ((UpperHalfPlane.denom (mapGL ℝ σ) τ : ℂ) ^ (-k) • F.toFun (σ • τ))
      rw [map_smul]
    rw [heq]
    have hPc : Tendsto Pc (𝓝 (0 : V)) (𝓝 (0 : W)) := by
      simpa only [map_zero] using Pc.continuous.tendsto (0 : V)
    exact hPc.comp (F.vanishes.2 σ)

@[simp]
theorem coe_transport [FiniteDimensional ℂ V]
    (H : InvariantHermitianData Γ V) (P : V ≃ₗ[ℂ] W) (k : ℤ)
    (F : ActualCuspFunction H k) : ⇑(F.transport H P k) = fun τ ↦ P (F τ) := rfl

theorem weightSlash_transport [FiniteDimensional ℂ V]
    (H : InvariantHermitianData Γ V) (P : V ≃ₗ[ℂ] W) (k : ℤ)
    (F : ActualCuspFunction H k) (σ : SL(2, ℤ)) :
    weightSlash k σ (F.transport H P k) = fun τ ↦ P (weightSlash k σ F τ) := by
  funext τ
  change (UpperHalfPlane.denom (mapGL ℝ σ) τ : ℂ) ^ (-k) •
      P (F.toFun (σ • τ)) =
    P ((UpperHalfPlane.denom (mapGL ℝ σ) τ : ℂ) ^ (-k) • F.toFun (σ • τ))
  rw [map_smul]


end ActualCuspFunction

end UnitaryVectorPetersson
end TauCeti
