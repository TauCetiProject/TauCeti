/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Terry.UnitaryVectorPetersson.Analysis
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Eigenspace.Semisimple

/-!
# Spectral expansions of unitary vector-valued cusp functions

This module derives unit-modulus eigenspaces and shifted q-expansions from the invariant
positive-definite Hermitian form, and records the phase and coefficient positivity estimates.
-/

public section

noncomputable section

open Filter MeasureTheory UpperHalfPlane Complex
open Matrix.SpecialLinearGroup
open Module

open scoped ComplexConjugate MatrixGroups ModularForm Topology Manifold

namespace TauCeti
namespace UnitaryVectorPetersson

variable {Γ : Subgroup SL(2, ℤ)}

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

namespace InvariantHermitianData

variable (H : InvariantHermitianData Γ V)

/-- Every eigenvalue with a nonzero eigenvector of an actual representation operator has
complex norm one. -/
theorem norm_eigenvalue_action (γ : Γ) {μ : ℂ} {x : V} (hx0 : x ≠ 0)
    (hx : H.action γ x = μ • x) : ‖μ‖ = 1 := by
  have hq : 0 < H.normSq x :=
    lt_of_le_of_ne (H.normSq_nonneg x) (fun h ↦ hx0 ((H.normSq_eq_zero x).mp h.symm))
  have hμ : ‖μ‖ ^ 2 * H.normSq x = H.normSq x := by
    rw [← H.normSq_smul, ← hx, H.normSq_action]
  have hsq : ‖μ‖ ^ 2 = 1 := mul_right_cancel₀ hq.ne' (by simpa using hμ)
  nlinarith [norm_nonneg μ]

/-- A unit complex eigenvalue has a real principal shift.  The half-open phase convention can
later be moved to `[0,1)` by an integral Laurent reindexing. -/
theorem exists_principalPhase_of_norm_eq_one {μ : ℂ} (hμ : ‖μ‖ = 1) :
    ∃ α : ℝ, -(1 / 2 : ℝ) < α ∧ α ≤ 1 / 2 ∧
      Complex.exp (((2 * Real.pi * α : ℝ) : ℂ) * I) = μ := by
  have htwoPi : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  refine ⟨μ.arg / (2 * Real.pi), ?_, ?_, ?_⟩
  · exact (lt_div_iff₀ htwoPi).2 (by nlinarith [Complex.neg_pi_lt_arg μ])
  · exact (div_le_iff₀ htwoPi).2 (by nlinarith [Complex.arg_le_pi μ])
  · have hexp := Complex.norm_mul_exp_arg_mul_I μ
    rw [hμ, Complex.ofReal_one, one_mul] at hexp
    convert hexp using 1
    congr 2
    push_cast
    field_simp [Real.pi_ne_zero]

/-- The principal phase can be reindexed into `[0,1)`, which is the convention in which the
actual exponents of the shifted Laurent expansion are `n + α`. -/
theorem exists_unitIntervalPhase_of_norm_eq_one {μ : ℂ} (hμ : ‖μ‖ = 1) :
    ∃ α : ℝ, 0 ≤ α ∧ α < 1 ∧
      Complex.exp (((2 * Real.pi * α : ℝ) : ℂ) * I) = μ := by
  obtain ⟨α, hαlo, hαhi, hαexp⟩ := exists_principalPhase_of_norm_eq_one hμ
  by_cases hα : 0 ≤ α
  · exact ⟨α, hα, hαhi.trans_lt (by norm_num), hαexp⟩
  · refine ⟨α + 1, by linarith, by linarith, ?_⟩
    rw [show (((2 * Real.pi * (α + 1) : ℝ) : ℂ) * I) =
        (((2 * Real.pi * α : ℝ) : ℂ) * I) + (2 * Real.pi : ℂ) * I by
      push_cast
      ring,
      Complex.exp_add, hαexp, Complex.exp_two_pi_mul_I, mul_one]

/-- A nonzero finite-dimensional representation has an eigenvector for each strict cusp
translation, and its eigenvalue lies on the unit circle. -/
theorem exists_strictTranslation_eigenvector [FiniteDimensional ℂ V] [Nontrivial V]
    (σ : SL(2, ℤ)) :
    ∃ (μ : ℂ) (x : V), x ≠ 0 ∧
      H.action (strictTranslation (Γ := Γ) σ) x = μ • x ∧ ‖μ‖ = 1 := by
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue
    (H.action (strictTranslation (Γ := Γ) σ)).toLinearMap
  obtain ⟨x, hx⟩ := hμ.exists_hasEigenvector
  refine ⟨μ, x, hx.2, hx.apply_eq_smul, ?_⟩
  exact H.norm_eigenvalue_action (strictTranslation (Γ := Γ) σ) hx.2 hx.apply_eq_smul

/-- Every actual representation element is semisimple.  The proof temporarily equips `V` with
the norm induced by the supplied positive Hermitian form.  An invariant subspace is invariant
under the inverse as well (by finite dimensionality), so its native orthogonal complement is
again invariant and supplies the complement required by `Module.End.isSemisimple_iff`. -/
theorem action_isSemisimple [FiniteDimensional ℂ V] (γ : Γ) :
    Module.End.IsSemisimple ((H.action γ).toLinearMap : Module.End ℂ V) := by
  let : InnerProductSpace.Core ℂ V := H.innerProductCore
  let : NormedAddCommGroup V :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℂ V _ _ _ inferInstance
  let : NormedSpace ℂ V := InnerProductSpace.Core.toNormedSpace
  let : InnerProductSpace ℂ V :=
    { (inferInstance : PreInnerProductSpace.Core ℂ V) with
      norm_sq_eq_re_inner := fun x ↦ by
        have hsq : ‖x‖ ^ 2 =
            √(re ((inferInstance : PreInnerProductSpace.Core ℂ V).inner x x)) ^ 2 := rfl
        have hnonneg : 0 ≤
            re ((inferInstance : PreInnerProductSpace.Core ℂ V).inner x x) :=
          (inferInstance : PreInnerProductSpace.Core ℂ V).re_inner_nonneg x
        simp [hsq, Real.sq_sqrt hnonneg] }
  let : Inner ℂ V := H.innerProductCore.toInner
  rw [Module.End.isSemisimple_iff]
  intro S hS
  have hmap : S.map (H.action γ).toLinearMap = S := by
    apply Submodule.eq_of_le_of_finrank_eq
    · exact (Module.End.mem_invtSubmodule_iff_map_le
        ((H.action γ).toLinearMap : Module.End ℂ V)).mp hS
    · exact LinearEquiv.finrank_map_eq (H.action γ) S
  have hSinv : S ∈ Module.End.invtSubmodule (H.action γ).symm.toLinearMap :=
    Module.End.mem_invtSubmodule_symm_iff_le_map.mpr hmap.ge
  refine ⟨Sᗮ, ?_, S.isCompl_orthogonal⟩
  rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
  intro y hy
  rw [Submodule.mem_orthogonal] at hy ⊢
  intro x hx
  have hxinv : (H.action γ).symm x ∈ S :=
    (Module.End.mem_invtSubmodule_iff_forall_mem_of_mem
      ((H.action γ).symm.toLinearMap : Module.End ℂ V)).mp hSinv x hx
  have hinner (u v : V) : inner ℂ u v = H.form u v := by rfl
  calc
    inner ℂ x (H.action γ y) =
        inner ℂ (H.action γ ((H.action γ).symm x)) (H.action γ y) := by
          rw [(H.action γ).apply_symm_apply]
    _ = inner ℂ ((H.action γ).symm x) y := by
      rw [hinner, hinner]
      exact H.invariant_action γ ((H.action γ).symm x) y
    _ = 0 := hy _ hxinv

/-- The native internal direct-sum decomposition of the carrier into strict-monodromy
eigenspaces. -/
theorem strictTranslationEigenspaces_isInternal [FiniteDimensional ℂ V]
    (σ : SL(2, ℤ)) :
    DirectSum.IsInternal fun μ : ℂ ↦ Module.End.eigenspace
      ((H.action (strictTranslation (Γ := Γ) σ)).toLinearMap : Module.End ℂ V) μ :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (Module.End.eigenspaces_iSupIndep
      ((H.action (strictTranslation (Γ := Γ) σ)).toLinearMap : Module.End ℂ V))
    (H.action_isSemisimple (strictTranslation (Γ := Γ) σ)).iSup_eigenspace_eq_top

/-- A finite basis subordinate to the actual strict-monodromy eigenspace decomposition. -/
noncomputable def strictTranslationEigenBasis [FiniteDimensional ℂ V]
    (σ : SL(2, ℤ)) :
    Basis ((μ : ℂ) × Fin (finrank ℂ (Module.End.eigenspace
      ((H.action (strictTranslation (Γ := Γ) σ)).toLinearMap : Module.End ℂ V) μ))) ℂ V :=
  (H.strictTranslationEigenspaces_isInternal σ).collectedBasis fun μ ↦
    finBasis ℂ (Module.End.eigenspace
      ((H.action (strictTranslation (Γ := Γ) σ)).toLinearMap : Module.End ℂ V) μ)

theorem strictTranslationEigenBasis_apply_mem [FiniteDimensional ℂ V]
    (σ : SL(2, ℤ))
    (i : (μ : ℂ) × Fin (finrank ℂ (Module.End.eigenspace
      ((H.action (strictTranslation (Γ := Γ) σ)).toLinearMap : Module.End ℂ V) μ))) :
    H.strictTranslationEigenBasis σ i ∈ Module.End.eigenspace
      ((H.action (strictTranslation (Γ := Γ) σ)).toLinearMap : Module.End ℂ V) i.1 :=
  (H.strictTranslationEigenspaces_isInternal σ).collectedBasis_mem _ i

/-- Every vector of the collected basis is an actual strict-monodromy eigenvector. -/
theorem action_strictTranslationEigenBasis [FiniteDimensional ℂ V]
    (σ : SL(2, ℤ))
    (i : (μ : ℂ) × Fin (finrank ℂ (Module.End.eigenspace
      ((H.action (strictTranslation (Γ := Γ) σ)).toLinearMap : Module.End ℂ V) μ))) :
    H.action (strictTranslation (Γ := Γ) σ) (H.strictTranslationEigenBasis σ i) =
      i.1 • H.strictTranslationEigenBasis σ i :=
  Module.End.mem_eigenspace_iff.mp (H.strictTranslationEigenBasis_apply_mem σ i)

/-- In the collected eigenbasis, strict cusp monodromy multiplies each coordinate by its
eigenvalue.  Keeping this statement in terms of the native basis representation lets the decay
argument assemble scalar components without choosing an additional dual carrier. -/
theorem strictTranslationEigenBasis_repr_action [FiniteDimensional ℂ V]
    (σ : SL(2, ℤ))
    (i : (μ : ℂ) × Fin (finrank ℂ (Module.End.eigenspace
      ((H.action (strictTranslation (Γ := Γ) σ)).toLinearMap : Module.End ℂ V) μ)))
    (y : V) :
    (H.strictTranslationEigenBasis σ).repr
        (H.action (strictTranslation (Γ := Γ) σ) y) i =
      i.1 * (H.strictTranslationEigenBasis σ).repr y i := by
  let b := H.strictTranslationEigenBasis σ
  change b.coord i (H.action (strictTranslation (Γ := Γ) σ) y) = i.1 * b.coord i y
  have hmap : (b.coord i).comp
      (H.action (strictTranslation (Γ := Γ) σ)).toLinearMap = i.1 • b.coord i := by
    apply b.ext
    intro j
    simp only [b, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
      H.action_strictTranslationEigenBasis σ, Basis.coord_apply, map_smul,
      LinearMap.smul_apply, Basis.repr_self, smul_eq_mul]
    by_cases hji : j = i
    · subst j
      rfl
    · rw [Finsupp.single_eq_of_ne (Ne.symm hji)]
      simp only [mul_zero]
  simpa using LinearMap.congr_fun hmap y

/-- Pairing against a unitary eigenvector turns the representation action in the second
argument into multiplication by its eigenvalue.  This is the scalar spectral projection used
below; it is stated without choosing an eigenbasis. -/
theorem form_action_of_eigenvector (H : InvariantHermitianData Γ V) (γ : Γ) {x : V} {μ : ℂ}
    (hx : H.action γ x = μ • x) (y : V) :
    H.form x (H.action γ y) = μ * H.form x y := by
  by_cases hx0 : x = 0
  · subst x
    simp
  have hμ : ‖μ‖ = 1 := H.norm_eigenvalue_action γ hx0 hx
  have hunit : μ * conj μ = 1 := by
    rw [mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hμ,
      one_pow]
    norm_num
  have hinv : conj μ * H.form x (H.action γ y) = H.form x y := by
    calc
      conj μ * H.form x (H.action γ y) = H.form (μ • x) (H.action γ y) := by simp
      _ = H.form (H.action γ x) (H.action γ y) := by rw [hx]
      _ = H.form x y := H.invariant_action γ x y
  calc
    H.form x (H.action γ y) = 1 * H.form x (H.action γ y) := by rw [one_mul]
    _ = (μ * conj μ) * H.form x (H.action γ y) := by rw [hunit]
    _ = μ * (conj μ * H.form x (H.action γ y)) := by rw [mul_assoc]
    _ = μ * H.form x y := by rw [hinv]


end InvariantHermitianData

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

namespace ActualCuspFunction

variable [Γ.FiniteIndex]

/-- Remove a real monodromy phase from a scalar cusp component.  No boundedness is asserted:
for a positive phase this exponential grows towards the cusp, and the removable function used
below is instead its product with one `q`-factor. -/
def phaseUntwist (w α : ℝ) (f : ℍ → ℂ) : ℍ → ℂ := fun τ ↦
  Complex.exp (-(((2 * Real.pi * α / w : ℝ) : ℂ) * I) * (τ : ℂ)) * f τ

/-- Removing the exponential phase turns a quasiperiodic scalar component into a genuinely
periodic function. -/
theorem phaseUntwist_periodic {w α : ℝ} {f : ℍ → ℂ}
    (hquasi : ∀ τ : ℍ,
      f (w +ᵥ τ) = Complex.exp (((2 * Real.pi * α : ℝ) : ℂ) * I) * f τ) :
    Function.Periodic ((phaseUntwist w α f) ∘ ofComplex) w := by
  by_cases hw0 : w = 0
  · subst w
    intro z
    simp
  refine UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ ?_
  · simp only [phaseUntwist]
    rw [hquasi, UpperHalfPlane.coe_vadd]
    have hw0' : (w : ℂ) ≠ 0 := ofReal_ne_zero.mpr hw0
    rw [show -(((2 * Real.pi * α / w : ℝ) : ℂ) * I) * ((w : ℂ) + τ) =
        -(((2 * Real.pi * α / w : ℝ) : ℂ) * I) * (τ : ℂ) -
          ((2 * Real.pi * α : ℝ) : ℂ) * I by
      push_cast
      field_simp [hw0']
      ring,
      Complex.exp_sub]
    field_simp [Complex.exp_ne_zero]

/-- The once-`q`-shifted phase removal.  For `0 ≤ α < 1` this is the removable cusp function:
its exponential factor has decay rate `1 - α`. -/
def removablePhasePart (w α : ℝ) (f : ℍ → ℂ) : ℍ → ℂ := fun τ ↦
  Function.Periodic.qParam w τ * phaseUntwist w α f τ

/-- The removable phase part has the positive exponential rate `1 - α`. -/
theorem removablePhasePart_eq_exp_mul {w α : ℝ} (f : ℍ → ℂ) (τ : ℍ) :
    removablePhasePart w α f τ =
      Complex.exp ((((2 * Real.pi * (1 - α) / w : ℝ) : ℂ) * I) * (τ : ℂ)) * f τ := by
  by_cases hw0 : w = 0
  · subst w
    simp [removablePhasePart, phaseUntwist, Function.Periodic.qParam]
  rw [removablePhasePart, phaseUntwist, Function.Periodic.qParam, ← mul_assoc,
    ← Complex.exp_add]
  congr 2
  push_cast
  field_simp [ofReal_ne_zero.mpr hw0]
  ring

/-- For a phase in `[0,1]`, the once-`q`-shifted phase removal tends to zero whenever the
original quasiperiodic component does. -/
theorem tendsto_removablePhasePart_zero {w α : ℝ} (hw : 0 < w) (hα : α ≤ 1)
    {f : ℍ → ℂ} (hf : Tendsto f atImInfty (𝓝 0)) :
    Tendsto (removablePhasePart w α f) atImInfty (𝓝 0) := by
  rcases hα.eq_or_lt with hα | hα
  · subst α
    refine hf.congr' (Filter.Eventually.of_forall fun τ ↦ ?_)
    simpa using (removablePhasePart_eq_exp_mul (w := w) (α := 1) f τ).symm
  let w' : ℝ := w / (1 - α)
  have hw' : 0 < w' := div_pos hw (sub_pos.mpr hα)
  have hq : Tendsto (fun τ : ℍ ↦ Function.Periodic.qParam w' τ)
      atImInfty (𝓝 0) :=
    (UpperHalfPlane.tendsto_qParam_atImInfty hw').mono_right inf_le_left
  have heq : (fun τ : ℍ ↦
      Complex.exp ((((2 * Real.pi * (1 - α) / w : ℝ) : ℂ) * I) * (τ : ℂ))) =
      fun τ : ℍ ↦ Function.Periodic.qParam w' τ := by
    funext τ
    rw [Function.Periodic.qParam]
    congr 1
    simp only [w']
    push_cast
    field_simp [ofReal_ne_zero.mpr hw.ne', ofReal_ne_zero.mpr (sub_ne_zero.mpr hα.ne')]
  have hq' : Tendsto (fun τ : ℍ ↦
      Complex.exp ((((2 * Real.pi * (1 - α) / w : ℝ) : ℂ) * I) * (τ : ℂ)))
      atImInfty (𝓝 0) := by
    refine Tendsto.congr' (Filter.Eventually.of_forall fun τ ↦ ?_) hq
    exact (congrFun heq τ).symm
  have hp : Tendsto (fun τ : ℍ ↦
      Complex.exp ((((2 * Real.pi * (1 - α) / w : ℝ) : ℂ) * I) * (τ : ℂ)) * f τ)
      atImInfty (𝓝 0) := by
    simpa only [zero_mul] using hq'.mul hf
  exact hp.congr' (Filter.Eventually.of_forall fun τ ↦
    (removablePhasePart_eq_exp_mul f τ).symm)

theorem removablePhasePart_periodic {w α : ℝ} {f : ℍ → ℂ}
    (hquasi : ∀ τ : ℍ,
      f (w +ᵥ τ) = Complex.exp (((2 * Real.pi * α : ℝ) : ℂ) * I) * f τ) :
    Function.Periodic ((removablePhasePart w α f) ∘ ofComplex) w :=
  UpperHalfPlane.periodic_qParam_comp_ofComplex.mul
    (phaseUntwist_periodic hquasi)

theorem phaseUntwist_holomorphic {w α : ℝ} {f : ℍ → ℂ}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (phaseUntwist w α f) := by
  change MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun τ : ℍ ↦
    Complex.exp (-(((2 * Real.pi * α / w : ℝ) : ℂ) * I) * (τ : ℂ)) * f τ)
  have hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun _ : ℍ ↦
      -(((2 * Real.pi * α / w : ℝ) : ℂ) * I)) := mdifferentiable_const
  have hinner : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun τ : ℍ ↦
      -(((2 * Real.pi * α / w : ℝ) : ℂ) * I) * (τ : ℂ)) :=
    hc.mul mdifferentiable_coe
  exact (Complex.differentiable_exp.mdifferentiable.comp hinner).mul hf

theorem removablePhasePart_holomorphic {w α : ℝ} {f : ℍ → ℂ}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (removablePhasePart w α f) :=
  (Function.Periodic.differentiable_qParam.mdifferentiable.comp mdifferentiable_coe).mul
    (phaseUntwist_holomorphic hf)

theorem removablePhasePart_isBoundedAtImInfty {w α : ℝ} (hw : 0 < w) (hα : α ≤ 1)
    {f : ℍ → ℂ} (hf : Tendsto f atImInfty (𝓝 0)) :
    IsBoundedAtImInfty (removablePhasePart w α f) :=
  (tendsto_removablePhasePart_zero hw hα hf).isBigO_one ℝ

/-- The once-`q`-shifted phase removal has a genuine analytic cusp germ. -/
theorem removablePhasePart_analyticAt_cuspFunction {w α : ℝ} (hw : 0 < w) (hα : α ≤ 1)
    {f : ℍ → ℂ}
    (hquasi : ∀ τ : ℍ,
      f (w +ᵥ τ) = Complex.exp (((2 * Real.pi * α : ℝ) : ℂ) * I) * f τ)
    (hhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (hzero : Tendsto f atImInfty (𝓝 0)) :
    AnalyticAt ℂ (cuspFunction w (removablePhasePart w α f)) 0 :=
  UpperHalfPlane.analyticAt_cuspFunction_zero hw
    (removablePhasePart_periodic hquasi)
    (removablePhasePart_holomorphic hhol)
    (removablePhasePart_isBoundedAtImInfty hw hα hzero)

/-- The analytic cusp germ of the once-`q`-shifted phase removal has zero constant term. -/
theorem removablePhasePart_cuspFunction_zero {w α : ℝ} (hw : 0 < w) (hα : α ≤ 1)
    {f : ℍ → ℂ} (hf : Tendsto f atImInfty (𝓝 0)) :
    cuspFunction w (removablePhasePart w α f) 0 = 0 :=
  UpperHalfPlane.IsZeroAtImInfty.cuspFunction_apply_zero
    (tendsto_removablePhasePart_zero hw hα hf) hw

/-- The zero cusp germ gives the once-`q`-shifted phase removal one full integral unit of
exponential decay. -/
theorem removablePhasePart_exp_decay {w α : ℝ} (hw : 0 < w) (hα : α ≤ 1)
    {f : ℍ → ℂ}
    (hquasi : ∀ τ : ℍ,
      f (w +ᵥ τ) = Complex.exp (((2 * Real.pi * α : ℝ) : ℂ) * I) * f τ)
    (hhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (hzero : Tendsto f atImInfty (𝓝 0)) :
    removablePhasePart w α f =O[atImInfty]
      fun τ ↦ Real.exp (-2 * Real.pi * τ.im / w) :=
  UpperHalfPlane.IsZeroAtImInfty.exp_decay_atImInfty
    (tendsto_removablePhasePart_zero hw hα hzero) hw
    (removablePhasePart_periodic hquasi)
    (removablePhasePart_holomorphic hhol)
    (removablePhasePart_isBoundedAtImInfty hw hα hzero)

/-- The zero analytic cusp germ factors by the q-coordinate.  The analytic factor is the
ordinary nonnegative-power series whose exponents become the shifted exponents `n + α` after
undoing the phase. -/
theorem exists_cuspFactor_removablePhasePart {w α : ℝ} (hw : 0 < w) (hα : α ≤ 1)
    {f : ℍ → ℂ}
    (hquasi : ∀ τ : ℍ,
      f (w +ᵥ τ) = Complex.exp (((2 * Real.pi * α : ℝ) : ℂ) * I) * f τ)
    (hhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (hzero : Tendsto f atImInfty (𝓝 0)) :
    ∃ B : ℂ → ℂ, AnalyticAt ℂ B 0 ∧ ∀ q : ℂ,
      cuspFunction w (removablePhasePart w α f) q = q * B q := by
  have han := removablePhasePart_analyticAt_cuspFunction hw hα hquasi hhol hzero
  obtain ⟨B, hB, hfactor⟩ := han.exists_eq_sum_add_pow_mul 1
  refine ⟨B, hB, fun q ↦ ?_⟩
  simpa [removablePhasePart_cuspFunction_zero hw hα hzero] using hfactor q

theorem qExpansion_coeff_zero_removablePhasePart {w α : ℝ} (hw : 0 < w) (hα : α ≤ 1)
    {f : ℍ → ℂ}
    (hquasi : ∀ τ : ℍ,
      f (w +ᵥ τ) = Complex.exp (((2 * Real.pi * α : ℝ) : ℂ) * I) * f τ)
    (hhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (hzero : Tendsto f atImInfty (𝓝 0)) :
    (qExpansion w (removablePhasePart w α f)).coeff 0 = 0 := by
  rw [UpperHalfPlane.qExpansion_coeff_zero hw
    (removablePhasePart_analyticAt_cuspFunction hw hα hquasi hhol hzero)
    (removablePhasePart_periodic hquasi)]
  exact UpperHalfPlane.IsZeroAtImInfty.valueAtInfty_eq_zero
    (tendsto_removablePhasePart_zero hw hα hzero)

/-- Dividing the removable part by its forced q-factor recovers the phase-untwisted component,
which tends to the first native q-expansion coefficient. -/
theorem tendsto_phaseUntwist_atImInfty {w α : ℝ} (hw : 0 < w) (hα : α ≤ 1)
    {f : ℍ → ℂ}
    (hquasi : ∀ τ : ℍ,
      f (w +ᵥ τ) = Complex.exp (((2 * Real.pi * α : ℝ) : ℂ) * I) * f τ)
    (hhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (hzero : Tendsto f atImInfty (𝓝 0)) :
    Tendsto (phaseUntwist w α f) atImInfty
      (𝓝 ((qExpansion w (removablePhasePart w α f)).coeff 1)) := by
  have ht := UpperHalfPlane.tendsto_div_qParam_atImInfty hw
    (removablePhasePart_periodic hquasi)
    (removablePhasePart_analyticAt_cuspFunction hw hα hquasi hhol hzero).differentiableAt
    (qExpansion_coeff_zero_removablePhasePart hw hα hquasi hhol hzero)
  refine ht.congr' (Filter.Eventually.of_forall fun τ ↦ ?_)
  rw [removablePhasePart]
  field_simp [Function.Periodic.qParam_ne_zero]

theorem phaseUntwist_isBoundedAtImInfty {w α : ℝ} (hw : 0 < w) (hα : α ≤ 1)
    {f : ℍ → ℂ}
    (hquasi : ∀ τ : ℍ,
      f (w +ᵥ τ) = Complex.exp (((2 * Real.pi * α : ℝ) : ℂ) * I) * f τ)
    (hhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (hzero : Tendsto f atImInfty (𝓝 0)) :
    IsBoundedAtImInfty (phaseUntwist w α f) :=
  (tendsto_phaseUntwist_atImInfty hw hα hquasi hhol hzero).isBigO_one ℝ

/-- A phase component has the exact exponential rate dictated by its bounded untwist.  When
`0 < α`, this rate is genuine decay. -/
theorem isBigO_exp_rate_of_phase {w α : ℝ} (hw : 0 < w) (hα : α ≤ 1) {f : ℍ → ℂ}
    (hquasi : ∀ τ : ℍ,
      f (w +ᵥ τ) = Complex.exp (((2 * Real.pi * α : ℝ) : ℂ) * I) * f τ)
    (hhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (hzero : Tendsto f atImInfty (𝓝 0)) :
    f =O[atImInfty] fun τ ↦ Real.exp (-(2 * Real.pi * α / w) * τ.im) := by
  have hphase : (fun τ : ℍ ↦
      Complex.exp ((((2 * Real.pi * α / w : ℝ) : ℂ) * I) * (τ : ℂ))) =O[atImInfty]
        fun τ ↦ Real.exp (-(2 * Real.pi * α / w) * τ.im) := by
    refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun τ ↦ ?_)
    rw [Complex.norm_exp, Real.norm_of_nonneg (Real.exp_pos _).le, one_mul]
    simp [Complex.mul_re, Complex.mul_im]
  have huntwist := phaseUntwist_isBoundedAtImInfty hw hα hquasi hhol hzero
  refine (hphase.mul huntwist).congr (fun τ ↦ ?_) (fun τ ↦ ?_)
  · rw [phaseUntwist, ← mul_assoc, ← Complex.exp_add]
    simp
  · simp

/-- Every vanishing holomorphic quasiperiodic component has a positive exponential decay
rate. Normalize its unit multiplier to a phase in `[0,1)`; phase zero uses the vanished
constant term of the ordinary periodic q-expansion, and positive phase its fractional rate. -/
theorem exists_pos_exp_decay_of_phase {w α : ℝ} (hw : 0 < w) {f : ℍ → ℂ}
    (hquasi : ∀ τ : ℍ,
      f (w +ᵥ τ) = Complex.exp (((2 * Real.pi * α : ℝ) : ℂ) * I) * f τ)
    (hhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (hzero : Tendsto f atImInfty (𝓝 0)) :
    ∃ c : ℝ, 0 < c ∧ f =O[atImInfty] fun τ ↦ Real.exp (-c * τ.im) := by
  have hunit : ‖Complex.exp (((2 * Real.pi * α : ℝ) : ℂ) * I)‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  obtain ⟨β, hβ0, hβ1, hβμ⟩ :=
    InvariantHermitianData.exists_unitIntervalPhase_of_norm_eq_one hunit
  have hquasi' : ∀ τ : ℍ,
      f (w +ᵥ τ) = Complex.exp (((2 * Real.pi * β : ℝ) : ℂ) * I) * f τ := by
    intro τ
    rw [hβμ]
    exact hquasi τ
  by_cases hβ : β = 0
  · subst β
    have hper : Function.Periodic (f ∘ ofComplex) w :=
      UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ by simpa using hquasi' τ
    have hbdd : IsBoundedAtImInfty f := hzero.isBigO_one ℝ
    have hdecay := UpperHalfPlane.IsZeroAtImInfty.exp_decay_atImInfty
      hzero hw hper hhol hbdd
    refine ⟨2 * Real.pi / w, by positivity, hdecay.congr_right fun τ ↦ ?_⟩
    congr 1
    ring
  · have _hβpos : 0 < β := lt_of_le_of_ne hβ0 (Ne.symm hβ)
    refine ⟨2 * Real.pi * β / w, by positivity, ?_⟩
    exact isBigO_exp_rate_of_phase hw hβ1.le hquasi' hhol hzero

/-- Removing the phase and the forced leading q-factor reindexes the native q-expansion by
one.  These are the coefficients used by the actual shifted exponents. -/
theorem hasSum_phaseUntwist_shiftedQExpansion {w α : ℝ} (hw : 0 < w) (hα : α ≤ 1)
    {f : ℍ → ℂ}
    (hquasi : ∀ τ : ℍ,
      f (w +ᵥ τ) = Complex.exp (((2 * Real.pi * α : ℝ) : ℂ) * I) * f τ)
    (hhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (hzero : Tendsto f atImInfty (𝓝 0)) (τ : ℍ) :
    HasSum (fun n : ℕ ↦
      (qExpansion w (removablePhasePart w α f)).coeff (n + 1) *
        Function.Periodic.qParam w τ ^ n) (phaseUntwist w α f τ) := by
  have hfull := UpperHalfPlane.hasSum_qExpansion hw
    (removablePhasePart_periodic hquasi)
    (removablePhasePart_holomorphic hhol)
    (removablePhasePart_isBoundedAtImInfty hw hα hzero) τ
  have hshift : HasSum (fun n : ℕ ↦
      (qExpansion w (removablePhasePart w α f)).coeff (n + 1) *
        Function.Periodic.qParam w τ ^ (n + 1))
      (removablePhasePart w α f τ) := by
    simpa [qExpansion_coeff_zero_removablePhasePart hw hα hquasi hhol hzero,
      smul_eq_mul] using (hasSum_nat_add_iff' 1).mpr hfull
  convert hshift.mul_left (Function.Periodic.qParam w τ)⁻¹ using 1 with n
  · funext n
    rw [pow_succ]
    field_simp [Function.Periodic.qParam_ne_zero]
  · rw [removablePhasePart]
    field_simp [Function.Periodic.qParam_ne_zero]

/-- The exponential corresponding to the actual shifted exponent `n + α`. -/
def shiftedExponential (w α : ℝ) (n : ℕ) (τ : ℍ) : ℂ :=
  Complex.exp ((((2 * Real.pi * ((n : ℝ) + α) / w : ℝ) : ℂ) * I) * (τ : ℂ))

theorem phaseExp_mul_qParam_pow (w α : ℝ) (n : ℕ) (τ : ℍ) :
    Complex.exp ((((2 * Real.pi * α / w : ℝ) : ℂ) * I) * (τ : ℂ)) *
        Function.Periodic.qParam w τ ^ n = shiftedExponential w α n τ := by
  rw [Function.Periodic.qParam, ← Complex.exp_natCast_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The original quasiperiodic scalar component is the convergent series with actual
exponents `n + α`; the coefficient sequence is obtained natively from the q-expansion of the
once-shifted periodic function. -/
theorem hasSum_shiftedQExpansion {w α : ℝ} (hw : 0 < w) (hα : α ≤ 1)
    {f : ℍ → ℂ}
    (hquasi : ∀ τ : ℍ,
      f (w +ᵥ τ) = Complex.exp (((2 * Real.pi * α : ℝ) : ℂ) * I) * f τ)
    (hhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (hzero : Tendsto f atImInfty (𝓝 0)) (τ : ℍ) :
    HasSum (fun n : ℕ ↦
      (qExpansion w (removablePhasePart w α f)).coeff (n + 1) *
        shiftedExponential w α n τ) (f τ) := by
  have hs := hasSum_phaseUntwist_shiftedQExpansion hw hα hquasi hhol hzero τ
  convert hs.mul_left
      (Complex.exp ((((2 * Real.pi * α / w : ℝ) : ℂ) * I) * (τ : ℂ))) using 1 with n
  · funext n
    rw [← phaseExp_mul_qParam_pow]
    ring
  · rw [phaseUntwist, ← mul_assoc, ← Complex.exp_add]
    simp

theorem qExpansion_coeff_one_removablePhasePart_zero {w : ℝ} (hw : 0 < w)
    {f : ℍ → ℂ} (hper : ∀ τ : ℍ, f (w +ᵥ τ) = f τ)
    (hhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (hzero : Tendsto f atImInfty (𝓝 0)) :
    (qExpansion w (removablePhasePart w 0 f)).coeff 1 = 0 := by
  have hquasi : ∀ τ : ℍ,
      f (w +ᵥ τ) = Complex.exp (((2 * Real.pi * (0 : ℝ) : ℝ) : ℂ) * I) * f τ := by
    simpa using hper
  have ht := UpperHalfPlane.tendsto_div_qParam_atImInfty hw
    (removablePhasePart_periodic hquasi)
    (removablePhasePart_analyticAt_cuspFunction hw (by norm_num) hquasi hhol hzero).differentiableAt
    (qExpansion_coeff_zero_removablePhasePart hw (by norm_num) hquasi hhol hzero)
  have heq : (fun τ : ℍ ↦ removablePhasePart w 0 f τ /
      Function.Periodic.qParam w τ) = f := by
    funext τ
    rw [removablePhasePart]
    field_simp [Function.Periodic.qParam_ne_zero]
    simp [phaseUntwist]
  rw [heq] at ht
  exact tendsto_nhds_unique ht hzero

private theorem shiftedExponent_pos_of_coeff_ne_zero_of_nonneg {w α : ℝ} (hw : 0 < w)
    (hα0 : 0 ≤ α) {f : ℍ → ℂ}
    (hquasi : ∀ τ : ℍ,
      f (w +ᵥ τ) = Complex.exp (((2 * Real.pi * α : ℝ) : ℂ) * I) * f τ)
    (hhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (hzero : Tendsto f atImInfty (𝓝 0)) (n : ℕ)
    (hn : (qExpansion w (removablePhasePart w α f)).coeff (n + 1) ≠ 0) :
    0 < (n : ℝ) + α := by
  by_cases hα : α = 0
  · subst α
    have hper : ∀ τ : ℍ, f (w +ᵥ τ) = f τ := by
      intro τ
      simpa using hquasi τ
    have hc := qExpansion_coeff_one_removablePhasePart_zero hw hper hhol hzero
    have hn0 : n ≠ 0 := by
      intro hnzero
      subst n
      exact hn (by simpa using hc)
    positivity
  · have _hαpos : 0 < α := lt_of_le_of_ne hα0 (Ne.symm hα)
    positivity

/-- A nonnegative integral phase shift preserves the multiplier and multiplies the native
q-expansion of the once-shifted phase removal by the corresponding power of `X`. -/
private theorem shiftedQExpansion_nat_shift {w α : ℝ} (hw : 0 < w) (N : ℕ)
    (hαN : α + (N : ℝ) ≤ 1) {f : ℍ → ℂ}
    (hquasi : ∀ τ : ℍ,
      f (w +ᵥ τ) = Complex.exp (((2 * Real.pi * α : ℝ) : ℂ) * I) * f τ)
    (hhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (hzero : Tendsto f atImInfty (𝓝 0)) :
    (∀ τ : ℍ, f (w +ᵥ τ) =
      Complex.exp (((2 * Real.pi * (α + N) : ℝ) : ℂ) * I) * f τ) ∧
      qExpansion w (removablePhasePart w α f) =
        PowerSeries.X ^ N * qExpansion w (removablePhasePart w (α + N) f) := by
  let β : ℝ := α + N
  have hphase :
      Complex.exp (((2 * Real.pi * β : ℝ) : ℂ) * I) =
        Complex.exp (((2 * Real.pi * α : ℝ) : ℂ) * I) := by
    rw [show (((2 * Real.pi * β : ℝ) : ℂ) * I) =
        (((2 * Real.pi * α : ℝ) : ℂ) * I) +
          (N : ℂ) * (2 * (Real.pi : ℂ) * I) by
      dsimp [β]
      push_cast
      ring,
      Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  have hquasiβ : ∀ τ : ℍ,
      f (w +ᵥ τ) = Complex.exp (((2 * Real.pi * β : ℝ) : ℂ) * I) * f τ := by
    intro τ
    rw [hphase]
    exact hquasi τ
  have hfun : removablePhasePart w α f =
      (fun τ : ℍ ↦ Function.Periodic.qParam w τ ^ N) *
        removablePhasePart w β f := by
    funext τ
    simp only [Pi.mul_apply]
    rw [removablePhasePart_eq_exp_mul, removablePhasePart_eq_exp_mul,
      Function.Periodic.qParam, ← Complex.exp_natCast_mul, ← mul_assoc,
      ← Complex.exp_add]
    congr 2
    dsimp [β]
    push_cast
    field_simp [ofReal_ne_zero.mpr hw.ne']
    ring
  have hβan := removablePhasePart_analyticAt_cuspFunction hw hαN hquasiβ hhol hzero
  refine ⟨hquasiβ, ?_⟩
  rw [hfun, qExpansion_mul (UpperHalfPlane.analyticAt_cuspFunction_qParam_pow w N) hβan,
    UpperHalfPlane.qExpansion_qParam_pow hw]

/-- Every nonzero coefficient in the original shifted expansion has strictly positive actual
exponent.  The statement is invariant under integral reindexing of the phase: for a negative
representative, multiplication by the corresponding power of `q` identifies its native
q-expansion with the representative in `[0, 1)`. -/
theorem shiftedExponent_pos_of_coeff_ne_zero {w α : ℝ} (hw : 0 < w) {f : ℍ → ℂ}
    (hquasi : ∀ τ : ℍ,
      f (w +ᵥ τ) = Complex.exp (((2 * Real.pi * α : ℝ) : ℂ) * I) * f τ)
    (hhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (hzero : Tendsto f atImInfty (𝓝 0)) (n : ℕ)
    (hn : (qExpansion w (removablePhasePart w α f)).coeff (n + 1) ≠ 0) :
    0 < (n : ℝ) + α := by
  rcases le_total 0 α with hα0 | hα0
  · exact shiftedExponent_pos_of_coeff_ne_zero_of_nonneg hw hα0 hquasi hhol hzero n hn
  · let N : ℕ := ⌈-α⌉₊
    let β : ℝ := α + N
    have hNlower : -α ≤ (N : ℝ) := Nat.le_ceil (-α)
    have hNupper : (N : ℝ) < -α + 1 := Nat.ceil_lt_add_one (neg_nonneg.mpr hα0)
    have hβ0 : 0 ≤ β := by dsimp [β]; linarith
    have hβ1 : β < 1 := by dsimp [β]; linarith
    obtain ⟨hquasiβ, hqexp⟩ :=
      shiftedQExpansion_nat_shift hw N hβ1.le hquasi hhol hzero
    have hcoeff : (qExpansion w (removablePhasePart w α f)).coeff (n + 1) =
        if N ≤ n + 1 then
          (qExpansion w (removablePhasePart w β f)).coeff (n + 1 - N) else 0 := by
      rw [hqexp, PowerSeries.coeff_X_pow_mul']
    have hNleSucc : N ≤ n + 1 := by
      by_contra hN
      rw [hcoeff] at hn
      rw [ite_eq_right hN] at hn
      exact hn rfl
    have hNneSucc : N ≠ n + 1 := by
      intro hN
      have hzeroCoeff := qExpansion_coeff_zero_removablePhasePart hw hβ1.le
        hquasiβ hhol hzero
      apply hn
      rw [hcoeff, ite_eq_left hNleSucc, hN, Nat.sub_self]
      exact hzeroCoeff
    have hNle : N ≤ n := by omega
    have hβcoeff :
        (qExpansion w (removablePhasePart w β f)).coeff ((n - N) + 1) ≠ 0 := by
      have hind : n + 1 - N = (n - N) + 1 := by omega
      intro hzeroCoeff
      apply hn
      rw [hcoeff, ite_eq_left hNleSucc, hind, hzeroCoeff]
    have hpos := shiftedExponent_pos_of_coeff_ne_zero_of_nonneg hw hβ0 hquasiβ hhol hzero
      (n - N) hβcoeff
    rw [Nat.cast_sub hNle] at hpos
    dsimp [β] at hpos
    linarith

/-- An actual strict-monodromy eigenvector extracts a scalar cusp component with the same
quasiperiod.  This is the direct bridge from vector automorphy to the shifted Laurent series:
after removing the corresponding unit-circle exponential, the component is strictly periodic. -/
theorem eigencomponent_strictLevel_vadd (H : InvariantHermitianData Γ V) (k : ℤ)
    (F : ActualCuspFunction H k) (σ : SL(2, ℤ)) {x : V} {μ : ℂ}
    (hx : H.action (InvariantHermitianData.strictTranslation (Γ := Γ) σ) x = μ • x)
    (τ : ℍ) :
    H.form x (weightSlash k σ F ((Γ.strictLevel : ℝ) +ᵥ τ)) =
      μ * H.form x (weightSlash k σ F τ) := by
  rw [show (Γ.strictLevel : ℝ) = ((((Γ.strictLevel : ℤ) * (1 : ℤ) : ℤ) : ℝ)) by simp,
    F.weightSlash_strictLevel_zsmul H k σ 1 τ]
  simp only [zpow_one]
  exact H.form_action_of_eigenvector _ hx _

/-- Hermitian projection of an actual cusp coordinate is genuinely holomorphic. -/
theorem eigencomponent_holomorphic [FiniteDimensional ℂ V]
    (H : InvariantHermitianData Γ V) (k : ℤ) (F : ActualCuspFunction H k)
    (σ : SL(2, ℤ)) (x : V) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun τ ↦ H.form x (weightSlash k σ F τ)) := by
  let L : V →L[ℂ] ℂ := ⟨H.form x, (H.form x).continuous_of_finiteDimensional⟩
  have hproj : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun τ ↦ H.form x (F τ)) := by
    change MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (L ∘ F)
    exact L.mdifferentiable.comp F.holomorphic
  intro τ
  simp only [weightSlash, map_smul, smul_eq_mul]
  exact (mdifferentiable_denom_zpow (mapGL ℝ σ) (-k) τ).mul
    ((hproj (σ • τ)).comp τ (mdifferentiable_smul (by simp) τ))


end ActualCuspFunction

end UnitaryVectorPetersson
end TauCeti
