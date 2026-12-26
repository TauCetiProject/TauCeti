/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Terry.UnitaryVectorPetersson.Spectral
public import TauCeti.Analysis.Complex.UpperHalfPlane.Growth

/-!
# Exponential decay of unitary vector-valued cusp functions

This module proves positive exponential decay at each cusp from the spectral q-expansions,
including the norm bounds needed for the mixed Petersson density.
-/

public section

noncomputable section

open Filter MeasureTheory UpperHalfPlane Complex
open Matrix.SpecialLinearGroup

open scoped ComplexConjugate MatrixGroups ModularForm Topology Manifold

namespace TauCeti
namespace UnitaryVectorPetersson

variable {Γ : Subgroup SL(2, ℤ)}

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

namespace ActualCuspFunction

variable [Γ.FiniteIndex]

/-- Scalar component obtained by pairing an actual vector-valued cusp function with `x` after
transport to the cusp represented by `σ`. -/
def eigencomponent (H : InvariantHermitianData Γ V) (k : ℤ)
    (F : ActualCuspFunction H k) (σ : SL(2, ℤ)) (x : V) : ℍ → ℂ :=
  fun τ ↦ H.form x (weightSlash k σ F τ)

/-- Every scalar spectral component inherits unrestricted cusp vanishing from the actual
vector-valued cusp function. -/
theorem tendsto_eigencomponent_atImInfty [FiniteDimensional ℂ V]
    (H : InvariantHermitianData Γ V) (k : ℤ) (F : ActualCuspFunction H k)
    (σ : SL(2, ℤ)) (x : V) :
    Tendsto (fun τ ↦ H.form x (weightSlash k σ F τ)) atImInfty (nhds 0) := by
  have hcont : Continuous (H.form x) := (H.form x).continuous_of_finiteDimensional
  change Tendsto ((H.form x) ∘ weightSlash k σ F) atImInfty (nhds 0)
  simpa only [map_zero] using
    (hcont.tendsto 0).comp (F.tendsto_weightSlash_atImInfty H k σ)

/-- An actual strict-monodromy eigencomponent has a convergent shifted q-expansion with phase
in `[0,1)`, and every coefficient which occurs has strictly positive actual exponent. -/
theorem exists_positive_shiftedQExpansion_eigencomponent [FiniteDimensional ℂ V]
    (H : InvariantHermitianData Γ V) (k : ℤ)
    (F : ActualCuspFunction H k) (σ : SL(2, ℤ)) {x : V} {μ : ℂ}
    (hx0 : x ≠ 0)
    (hx : H.action (InvariantHermitianData.strictTranslation (Γ := Γ) σ) x = μ • x) :
    ∃ α : ℝ, 0 ≤ α ∧ α < 1 ∧
      Complex.exp (((2 * Real.pi * α : ℝ) : ℂ) * I) = μ ∧
      (∀ τ : ℍ, HasSum (fun n : ℕ ↦
        (qExpansion (Γ.strictLevel : ℝ)
          (removablePhasePart (Γ.strictLevel : ℝ) α
            (eigencomponent H k F σ x))).coeff (n + 1) *
          shiftedExponential (Γ.strictLevel : ℝ) α n τ)
        (eigencomponent H k F σ x τ)) ∧
      (∀ n : ℕ,
        (qExpansion (Γ.strictLevel : ℝ)
          (removablePhasePart (Γ.strictLevel : ℝ) α
            (eigencomponent H k F σ x))).coeff (n + 1) ≠ 0 →
          0 < (n : ℝ) + α) ∧
      ∃ c : ℝ, 0 < c ∧ eigencomponent H k F σ x =O[atImInfty]
        fun τ ↦ Real.exp (-c * τ.im) := by
  have hμ : ‖μ‖ = 1 :=
    H.norm_eigenvalue_action (InvariantHermitianData.strictTranslation (Γ := Γ) σ) hx0 hx
  obtain ⟨α, hα0, hα1, hαμ⟩ :=
    InvariantHermitianData.exists_unitIntervalPhase_of_norm_eq_one hμ
  have hw : 0 < (Γ.strictLevel : ℝ) := by exact_mod_cast Γ.strictLevel_pos
  have hquasi : ∀ τ : ℍ,
      eigencomponent H k F σ x ((Γ.strictLevel : ℝ) +ᵥ τ) =
        Complex.exp (((2 * Real.pi * α : ℝ) : ℂ) * I) *
          eigencomponent H k F σ x τ := by
    intro τ
    change H.form x (weightSlash k σ F ((Γ.strictLevel : ℝ) +ᵥ τ)) =
      Complex.exp (((2 * Real.pi * α : ℝ) : ℂ) * I) *
        H.form x (weightSlash k σ F τ)
    rw [hαμ]
    exact eigencomponent_strictLevel_vadd H k F σ hx τ
  have hhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (eigencomponent H k F σ x) := by
    change MDifferentiable 𝓘(ℂ) 𝓘(ℂ)
      (fun τ ↦ H.form x (weightSlash k σ F τ))
    exact eigencomponent_holomorphic H k F σ x
  have hzero : Tendsto (eigencomponent H k F σ x) atImInfty (nhds 0) := by
    change Tendsto (fun τ ↦ H.form x (weightSlash k σ F τ)) atImInfty (nhds 0)
    exact tendsto_eigencomponent_atImInfty H k F σ x
  refine ⟨α, hα0, hα1, hαμ, ?_, ?_, ?_⟩
  · exact fun τ ↦ hasSum_shiftedQExpansion hw hα1.le hquasi hhol hzero τ
  · intro n hn
    exact shiftedExponent_pos_of_coeff_ne_zero hw hquasi hhol hzero n hn
  · exact exists_pos_exp_decay_of_phase hw hquasi hhol hzero

/-- Every coordinate in the native strict-monodromy eigenbasis has a positive exponential decay
rate.  This is the finite-coordinate form needed to reconstruct vector decay; unlike a fixed
Hermitian probe, it applies directly to the native basis representation of the vector value. -/
theorem exists_pos_exp_decay_strictTranslationEigenBasis_coord [FiniteDimensional ℂ V]
    (H : InvariantHermitianData Γ V) (k : ℤ)
    (F : ActualCuspFunction H k) (σ : SL(2, ℤ))
    (i : (μ : ℂ) × Fin (Module.finrank ℂ (Module.End.eigenspace
      ((H.action (InvariantHermitianData.strictTranslation (Γ := Γ) σ)).toLinearMap :
        Module.End ℂ V) μ))) :
    ∃ c : ℝ, 0 < c ∧
      (fun τ ↦ (H.strictTranslationEigenBasis σ).repr (weightSlash k σ F τ) i) =O[atImInfty]
        fun τ ↦ Real.exp (-c * τ.im) := by
  let b := H.strictTranslationEigenBasis σ
  have hμ : ‖i.1‖ = 1 :=
    H.norm_eigenvalue_action (InvariantHermitianData.strictTranslation (Γ := Γ) σ)
      (b.ne_zero i) (H.action_strictTranslationEigenBasis σ i)
  obtain ⟨α, _, _, hαμ⟩ :=
    InvariantHermitianData.exists_unitIntervalPhase_of_norm_eq_one hμ
  have hw : 0 < (Γ.strictLevel : ℝ) := by exact_mod_cast Γ.strictLevel_pos
  have hquasi : ∀ τ : ℍ,
      b.coord i (weightSlash k σ F ((Γ.strictLevel : ℝ) +ᵥ τ)) =
        Complex.exp (((2 * Real.pi * α : ℝ) : ℂ) * I) *
          b.coord i (weightSlash k σ F τ) := by
    intro τ
    rw [show (Γ.strictLevel : ℝ) =
        ((((Γ.strictLevel : ℤ) * (1 : ℤ) : ℤ) : ℝ)) by simp,
      F.weightSlash_strictLevel_zsmul H k σ 1 τ]
    simp only [zpow_one]
    calc
      b.coord i (H.action (InvariantHermitianData.strictTranslation (Γ := Γ) σ)
          (weightSlash k σ F τ)) = i.1 * b.coord i (weightSlash k σ F τ) := by
        simpa [b] using H.strictTranslationEigenBasis_repr_action σ i
          (weightSlash k σ F τ)
      _ = Complex.exp (((2 * Real.pi * α : ℝ) : ℂ) * I) *
          b.coord i (weightSlash k σ F τ) := by rw [hαμ]
  let L : V →L[ℂ] ℂ := ⟨b.coord i, (b.coord i).continuous_of_finiteDimensional⟩
  have hhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ)
      (fun τ ↦ b.coord i (weightSlash k σ F τ)) := by
    have hproj : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun τ ↦ b.coord i (F τ)) := by
      change MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (L ∘ F)
      exact L.mdifferentiable.comp F.holomorphic
    intro τ
    simp only [weightSlash, map_smul, smul_eq_mul]
    exact (mdifferentiable_denom_zpow (mapGL ℝ σ) (-k) τ).mul
      ((hproj (σ • τ)).comp τ (mdifferentiable_smul (by simp) τ))
  have hzero : Tendsto (fun τ ↦ b.coord i (weightSlash k σ F τ)) atImInfty (nhds 0) := by
    change Tendsto (L ∘ weightSlash k σ F) atImInfty (nhds 0)
    simpa only [map_zero] using
      (L.continuous.tendsto 0).comp (F.tendsto_weightSlash_atImInfty H k σ)
  simpa [b] using exists_pos_exp_decay_of_phase hw hquasi hhol hzero

/-- The finitely many native eigenbasis coordinates admit one common positive exponential decay
rate.  The empty-index case is retained explicitly; it is exactly the zero-dimensional carrier
case and therefore does not manufacture a nonempty unit sphere or a spectral component. -/
theorem exists_pos_exp_decay_strictTranslationEigenBasis_coords [FiniteDimensional ℂ V]
    (H : InvariantHermitianData Γ V) (k : ℤ)
    (F : ActualCuspFunction H k) (σ : SL(2, ℤ)) :
    ∃ c : ℝ, 0 < c ∧
      ∀ i : (μ : ℂ) × Fin (Module.finrank ℂ (Module.End.eigenspace
        ((H.action (InvariantHermitianData.strictTranslation (Γ := Γ) σ)).toLinearMap :
          Module.End ℂ V) μ)),
        (fun τ ↦ (H.strictTranslationEigenBasis σ).repr (weightSlash k σ F τ) i) =O[atImInfty]
          fun τ ↦ Real.exp (-c * τ.im) := by
  let b := H.strictTranslationEigenBasis σ
  let _ := Module.Finite.finite_basis b
  cases isEmpty_or_nonempty ((μ : ℂ) × Fin (Module.finrank ℂ (Module.End.eigenspace
    ((H.action (InvariantHermitianData.strictTranslation (Γ := Γ) σ)).toLinearMap :
      Module.End ℂ V) μ)))
  · exact ⟨1, one_pos, fun i ↦ isEmptyElim i⟩
  cases nonempty_fintype ((μ : ℂ) × Fin (Module.finrank ℂ (Module.End.eigenspace
    ((H.action (InvariantHermitianData.strictTranslation (Γ := Γ) σ)).toLinearMap :
      Module.End ℂ V) μ)))
  choose c hc hdecay using fun i ↦
    exists_pos_exp_decay_strictTranslationEigenBasis_coord H k F σ i
  let c₀ := Finset.univ.inf' Finset.univ_nonempty c
  refine ⟨c₀, (Finset.lt_inf'_iff _).2 fun i _ ↦ hc i, fun i ↦ ?_⟩
  exact (hdecay i).trans
    (UpperHalfPlane.isBigO_exp_mul_im_of_le
      (neg_le_neg (Finset.inf'_le _ (Finset.mem_univ i)))
      (Asymptotics.isBigO_refl
        (fun τ : ℍ ↦ Real.exp (-c i * τ.im)) atImInfty))

/-- Reassembling the finitely many native eigenbasis coordinates gives genuine exponential decay
of the transported vector itself in the original ambient norm.  The finite sum also covers the
zero-dimensional carrier: its index type and hence its reconstruction sum are empty. -/
theorem exists_pos_exp_decay_weightSlash [FiniteDimensional ℂ V]
    (H : InvariantHermitianData Γ V) (k : ℤ) (F : ActualCuspFunction H k)
    (σ : SL(2, ℤ)) :
    ∃ c : ℝ, 0 < c ∧ weightSlash k σ F =O[atImInfty]
      fun τ ↦ Real.exp (-c * τ.im) := by
  let b := H.strictTranslationEigenBasis σ
  let _ := Module.Finite.finite_basis b
  let _ := Fintype.ofFinite ((μ : ℂ) × Fin (Module.finrank ℂ (Module.End.eigenspace
    ((H.action (InvariantHermitianData.strictTranslation (Γ := Γ) σ)).toLinearMap :
      Module.End ℂ V) μ)))
  obtain ⟨c, hc, hcoord⟩ :=
    exists_pos_exp_decay_strictTranslationEigenBasis_coords H k F σ
  refine ⟨c, hc, ?_⟩
  have hterm : ∀ i : (μ : ℂ) × Fin (Module.finrank ℂ (Module.End.eigenspace
      ((H.action (InvariantHermitianData.strictTranslation (Γ := Γ) σ)).toLinearMap :
        Module.End ℂ V) μ)),
      (fun τ ↦ b.repr (weightSlash k σ F τ) i • b i) =O[atImInfty]
        fun τ ↦ Real.exp (-c * τ.im) := by
    intro i
    have hcast : (fun τ : ℍ ↦ Real.exp (-c * τ.im)) =O[atImInfty]
        fun τ ↦ (Real.exp (-c * τ.im) : ℂ) := by
      refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun τ ↦ ?_)
      simp only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Complex.norm_real, one_mul]
      exact le_rfl
    have hscalar := (hcoord i).trans hcast
    have hscaled := hscalar.smul
      (Asymptotics.isBigO_refl (fun _ : ℍ ↦ b i) atImInfty)
    refine hscaled.trans (Asymptotics.IsBigO.of_bound ‖b i‖
      (Filter.Eventually.of_forall fun τ ↦ ?_))
    simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), mul_comm]
    exact le_rfl
  have hsum := Asymptotics.IsBigO.sum (s := Finset.univ) fun i _ ↦ hterm i
  refine hsum.congr_left fun τ ↦ ?_
  simpa only [b, Finset.sum_apply] using b.sum_repr (weightSlash k σ F τ)


end ActualCuspFunction

end UnitaryVectorPetersson
end TauCeti
