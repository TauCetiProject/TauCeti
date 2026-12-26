/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Variational.ScalarElectrodynamics.Fields
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import Mathlib.Logic.Function.Const

/-!
# Stabilizers of a charged scalar configuration

The kernel here is that of the infinitesimal generator at a fixed configuration.
When the directions span densely at each point, its parameters are locally constant
and satisfy `e ε φ = 0`. On a connected domain this leaves all constants
at the zero field or at zero coupling, and just zero otherwise. Compact support
on a connected noncompact domain rules out nonzero constants in every case.

This configuration kernel makes no assertion about differential operators whose
composition with a gauge generator vanishes for all fields.
-/

public section

noncomputable section

open scoped Manifold ContDiff

namespace TauCeti.ScalarGauge

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] {ι : Type*}

variable (e : ℝ) (φ : C^∞⟮J, M; 𝓘(ℝ, ℂ), ℂ⟯) (ε : C^∞⟮J, M; ℝ⟯)

/-- The two components of the stabilizer condition, including the zero-coupling case. -/
theorem generator_eq_zero_iff (d : ι → Derivation ℝ C^∞⟮J, M; ℝ⟯ C^∞⟮J, M; ℝ⟯) :
    generator e φ d ε = 0 ↔
      (∀ i, d i ε = 0) ∧ (e = 0 ∨ ∀ x, (ε x : ℂ) * φ x = 0) := by
  constructor
  · intro h
    refine ⟨fun i ↦ (generator_fst e φ d ε i).symm.trans
      (by rw [h, Prod.fst_zero, Pi.zero_apply]), ?_⟩
    refine or_iff_not_imp_left.mpr fun he x ↦ ?_
    have hx : (generator e φ d ε).2 x = 0 := by
      rw [h, Prod.snd_zero, ContMDiffMap.coe_zero, Pi.zero_apply]
    simpa [he] using hx
  · rintro ⟨h, hφ⟩
    apply Prod.ext
    · exact funext fun i ↦ (generator_fst e φ d ε i).trans (h i)
    · apply ContMDiffMap.ext
      intro x
      rcases hφ with rfl | hφ
      · simp
      · simp only [generator_snd, ContMDiffMap.complex_smul_apply, ContMDiffMap.coe_mul,
          Pi.mul_apply, ContMDiffMap.ofReal_apply, hφ x, mul_zero, Prod.snd_zero,
          ContMDiffMap.coe_zero, Pi.zero_apply]

variable [IsManifold J ∞ M]
  (X : ι → Cₛ^∞⟮J; E, (TangentSpace J : M → Type _)⟯)
  (hX : ∀ x, Dense (Submodule.span ℝ (Set.range fun i ↦ X i x) : Set (TangentSpace J x)))

include hX in
/-- On a possibly disconnected base, the stabilizer consists of locally constant
parameters satisfying `e ε φ = 0`. At zero coupling the condition on the field is vacuous. -/
theorem generator_eq_zero_iff_isLocallyConstant :
    generator e φ (fun i ↦ vectorFieldDerivation (X i)) ε = 0 ↔
      IsLocallyConstant ε ∧ (e = 0 ∨ ∀ x, (ε x : ℂ) * φ x = 0) := by
  rw [generator_eq_zero_iff]
  refine and_congr ?_ Iff.rfl
  constructor
  · intro h
    apply (ε.contMDiff.mdifferentiable (by simp)).isLocallyConstant_of_mfderiv_eq_zero
    intro x
    apply ContinuousLinearMap.ext_on (hX x)
    rintro _ ⟨i, rfl⟩
    rw [mfderiv_apply_eq_fromTangentSpace_symm_mvfderiv_apply,
      ← ContMDiffSection.vectorFieldDerivation_apply_apply, h]
    simp
  · intro h i
    ext x
    rw [ContMDiffSection.vectorFieldDerivation_apply_apply, h.mvfderiv_eq_zero]
    simp

include hX in
/-- The stabilizer on a preconnected domain consists of the constants `c` with
`e c φ = 0`. Commutation of the directions is unnecessary for this kernel. -/
theorem generator_eq_zero_iff_exists_const [PreconnectedSpace M] :
    generator e φ (fun i ↦ vectorFieldDerivation (X i)) ε = 0 ↔
      ∃ c : ℝ, (∀ x, ε x = c) ∧ (e = 0 ∨ c = 0 ∨ φ = 0) := by
  rw [generator_eq_zero_iff_isLocallyConstant e φ ε X hX]
  constructor
  · rintro ⟨h, hφ⟩
    obtain ⟨c, heq⟩ := h.exists_eq_const
    have hc (x : M) : ε x = c := by
      simpa only [Function.const_apply] using congrFun heq x
    refine ⟨c, hc, hφ.imp_right fun hp ↦ or_iff_not_imp_left.mpr fun hn ↦ ?_⟩
    apply ContMDiffMap.ext
    intro x
    simpa [hc, hn] using hp x
  · rintro ⟨c, hc, hφ⟩
    refine ⟨?_, hφ.imp_right fun hp x ↦ ?_⟩
    · exact IsLocallyConstant.iff_is_const.mpr fun x y ↦ (hc x).trans (hc y).symm
    · rcases hp with rfl | rfl <;> simp [hc]

include hX in
/-- With a nonempty connected base, the generator is injective precisely when the
coupling and the scalar configuration are both nonzero. -/
theorem injective_generator_iff [ConnectedSpace M] :
    Function.Injective (generator e φ fun i ↦ vectorFieldDerivation (X i)) ↔
      e ≠ 0 ∧ φ ≠ 0 := by
  rw [injective_iff_map_eq_zero]
  simp_rw [generator_eq_zero_iff_exists_const e φ _ X hX]
  constructor
  · intro h
    have hn : ¬(e = 0 ∨ φ = 0) := by
      intro hz
      have h1 := h 1 ⟨1, fun _ ↦ by simp, hz.imp_right Or.inr⟩
      obtain ⟨x⟩ := (inferInstance : Nonempty M)
      simpa using congrArg (fun f : C^∞⟮J, M; ℝ⟯ ↦ f x) h1
    exact not_or.mp hn
  · rintro ⟨he, hφ⟩ θ ⟨c, hc, hz⟩
    have : c = 0 := (hz.resolve_left he).resolve_right hφ
    apply ContMDiffMap.ext
    intro x
    rw [ContMDiffMap.coe_zero, Pi.zero_apply]
    exact (hc x).trans this

include hX in
/-- On a preconnected noncompact domain a compactly supported stabilizing parameter
vanishes, even at a configuration with zero charged field. -/
theorem eq_zero_of_generator_eq_zero_of_hasCompactSupport [PreconnectedSpace M]
    [NoncompactSpace M] (hε : HasCompactSupport ε)
    (hs : generator e φ (fun i ↦ vectorFieldDerivation (X i)) ε = 0) : ε = 0 := by
  obtain ⟨_, hc, _⟩ := (generator_eq_zero_iff_exists_const e φ ε X hX).mp hs
  obtain ⟨y, hy⟩ := Set.nonempty_compl.mpr (IsCompact.ne_univ hε)
  apply ContMDiffMap.ext
  intro x
  rw [ContMDiffMap.coe_zero, Pi.zero_apply]
  exact ((hc x).trans (hc y).symm).trans (image_eq_zero_of_notMem_tsupport hy)

end TauCeti.ScalarGauge
