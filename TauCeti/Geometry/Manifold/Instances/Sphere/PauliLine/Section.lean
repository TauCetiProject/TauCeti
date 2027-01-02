/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.Sphere.PauliLine.Basic
public import TauCeti.Topology.ComplexProjectiveSpace.Hopf.Basic
import TauCeti.Algebra.Ring.Int.Units
import TauCeti.Analysis.InnerProductSpace.Complex.Basic
import TauCeti.Analysis.InnerProductSpace.Normalize
import TauCeti.Analysis.Normed.Module.Normalize
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.HermitianLine.UnitFrame

/-!
# The north and south sections of the Pauli eigenlines

Let `e₀, e₁` be the standard basis of `ℂ²`. The projections `P_ε(x) e₀` and `P_ε(x) e₁` are global
smooth sections of the Pauli eigenline `L_ε` over `S²`, with
`‖P_ε(x) e₀‖² = (1 + ε x₂) / 2` and `‖P_ε(x) e₁‖² = (1 - ε x₂) / 2`. So the first vanishes only at
`x = (0, 0, -ε)` and the second only at `x = (0, 0, ε)`, and dividing by the norm gives unit
sections `s₀`, `s₁` of `L_ε` on the complements of these poles.

For the upper line, `ε = 1`, the section `s₀` is the north section, defined away from the south
pole, and `s₁` is the south section. For the lower line, `ε = -1`, the roles are exchanged. At an
excluded pole the section is `0` by convention.

On the overlap `s₁ = g s₀` for the phase `g` of `ε (x₀ - i x₁)`. With `θ_k = ⟪i s_k, ∇ s_k⟫`, so
that `∇ s_k = θ_k ⊗ i s_k`, one has, for a tangent vector `v` read in `ℝ³`,

`θ₀(v) = (x₀ v₁ - x₁ v₀) / (2 (1 + ε x₂))`, `θ₁(v) = -(x₀ v₁ - x₁ v₀) / (2 (1 - ε x₂))`,

and `θ₁ - θ₀ = Im (g⁻¹ dg)`. For `ε = 1` these sections are the two sections
`TauCeti.ComplexProjectiveSpace.hopfSection` of the Hopf bundle over `CP¹`, and `g` is its
transition `TauCeti.ComplexProjectiveSpace.hopfTransition 0 1`.

## Main definitions

* `TauCeti.pauliSection ε k`: the section `s_k` of `L_ε`.
* `TauCeti.pauliTransition ε`: the phase `g`.
* `TauCeti.pauliPhaseForm ε s`: the one-form `⟪i s, ∇ s⟫` of a section `s` of `L_ε`.

## Main results

* `TauCeti.coe_pauliSection_one_eq_smul`: `s₁ = g s₀`.
* `TauCeti.pauliConnection_pauliSection`: `∇ s_k = θ_k ⊗ i s_k`.
* `TauCeti.pauliPhaseForm_pauliSection`: the one-form `θ_k`, with
  `TauCeti.pauliPhaseForm_pauliSection_zero` and `TauCeti.pauliPhaseForm_pauliSection_one` for the
  two values of `k`.
* `TauCeti.pauliPhaseForm_pauliSection_one_sub_zero`: `θ₁ - θ₀ = Im (g⁻¹ dg)`.
* `TauCeti.coe_pauliSection_hopfMap_hopfSection`, `TauCeti.pauliTransition_hopfMap_hopfSection`: the
  comparison with the Hopf bundle.

## References

* T. T. Wu and C. N. Yang, *Concept of nonintegrable phase factors and global formulation of gauge
  fields*, Phys. Rev. D 12 (1975), 3845–3857 (the two sections and their phase).
-/

public section

noncomputable section

open Bundle Complex Matrix Metric Module WithLp
open TauCeti.ComplexProjectiveSpace
open scoped ComplexConjugate ContDiff EuclideanSpace InnerProductSpace Manifold Topology

local notation "ℂ²" => EuclideanSpace ℂ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "S³" => sphere (0 : ℂ²) 1
local notation "S²" => sphere (0 : ℝ³) 1

namespace TauCeti

/-- A tangent vector of `S²`, read in `ℝ³`. -/
local notation "dι" => mvfderiv (𝓡 2) ((↑) : S² → ℝ³)

/-! ### The projections of the standard basis -/

private theorem pauliProjection_single_apply (ε : ℤˣ) (x : S²) (k i : Fin 2) :
    pauliProjection ε x (EuclideanSpace.single k 1) i =
      2⁻¹ * ((EuclideanSpace.single k 1 : ℂ²) i +
        ((ε : ℤ) : ℂ) * pauli (ofLp (x : ℝ³)) i k) := by
  rw [pauliProjection_apply, PiLp.smul_apply, PiLp.add_apply, PiLp.smul_apply,
    pauliCLM_single_apply, Complex.real_smul, Complex.real_smul]
  push_cast
  ring

private theorem pauliProjection_zero_zero (ε : ℤˣ) (x : S²) :
    pauliProjection ε x (EuclideanSpace.single 0 1) 0 =
      2⁻¹ * (1 + ((ε : ℤ) : ℂ) * ((x : ℝ³) 2 : ℂ)) := by
  rw [pauliProjection_single_apply, pauli_apply]
  simp

private theorem pauliProjection_one_zero (ε : ℤˣ) (x : S²) :
    pauliProjection ε x (EuclideanSpace.single 1 1) 0 =
      2⁻¹ * (((ε : ℤ) : ℂ) * ((x : ℝ³) 0 - (x : ℝ³) 1 * I)) := by
  rw [pauliProjection_single_apply, pauli_apply]
  simp

/-- The `k`th entry of `P_ε(x) e_k`, with the sign `+1` for `k = 0` and `-1` for `k = 1`. -/
private theorem pauliProjection_single_self (ε : ℤˣ) (x : S²) (k : Fin 2) :
    pauliProjection ε x (EuclideanSpace.single k 1) k =
      (((1 + (![1, -1] : Fin 2 → ℝ) k * ((ε : ℤ) : ℝ) * (x : ℝ³) 2) / 2 : ℝ) : ℂ) := by
  rw [pauliProjection_single_apply, pauli_apply]
  fin_cases k <;> simp <;> ring

/-- `‖P_ε(x) e_k‖² = (1 + δ ε x₂) / 2`, where `δ = 1` for `k = 0` and `δ = -1` for `k = 1`. -/
theorem norm_sq_pauliProjection_single (ε : ℤˣ) (x : S²) (k : Fin 2) :
    ‖pauliProjection ε x (EuclideanSpace.single k 1)‖ ^ 2 =
      (1 + (![1, -1] : Fin 2 → ℝ) k * ((ε : ℤ) : ℝ) * (x : ℝ³) 2) / 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_real_eq_re_inner ℂ, inner_pauliProjection,
    pauliProjection_apply_apply, EuclideanSpace.inner_single_left, map_one, one_mul,
    pauliProjection_single_self]
  exact Complex.ofReal_re _

/-- `‖P_ε(x) e₀‖² = (1 + ε x₂) / 2`. -/
theorem norm_sq_pauliProjection_single_zero (ε : ℤˣ) (x : S²) :
    ‖pauliProjection ε x (EuclideanSpace.single 0 1)‖ ^ 2 =
      (1 + ((ε : ℤ) : ℝ) * (x : ℝ³) 2) / 2 := by
  simpa using norm_sq_pauliProjection_single ε x 0

/-- `‖P_ε(x) e₁‖² = (1 - ε x₂) / 2`. -/
theorem norm_sq_pauliProjection_single_one (ε : ℤˣ) (x : S²) :
    ‖pauliProjection ε x (EuclideanSpace.single 1 1)‖ ^ 2 =
      (1 - ((ε : ℤ) : ℝ) * (x : ℝ³) 2) / 2 := by
  simpa [← sub_eq_add_neg] using norm_sq_pauliProjection_single ε x 1

/-- `P_ε(x) e_k` does not vanish away from the pole `x₂ = -δ ε`, where `δ = 1` for `k = 0` and
`δ = -1` for `k = 1`. -/
theorem pauliProjection_single_ne_zero_iff {ε : ℤˣ} {x : S²} {k : Fin 2} :
    pauliProjection ε x (EuclideanSpace.single k 1) ≠ 0 ↔
      1 + (![1, -1] : Fin 2 → ℝ) k * ((ε : ℤ) : ℝ) * (x : ℝ³) 2 ≠ 0 := by
  rw [← norm_ne_zero_iff, ← pow_ne_zero_iff two_ne_zero, norm_sq_pauliProjection_single]
  exact ⟨fun h h₀ ↦ h (by rw [h₀, zero_div]), fun h ↦ div_ne_zero h two_ne_zero⟩

/-- `P_ε(x) e₀` does not vanish away from the pole `x₂ = -ε`. -/
theorem pauliProjection_single_zero_ne_zero_iff {ε : ℤˣ} {x : S²} :
    pauliProjection ε x (EuclideanSpace.single 0 1) ≠ 0 ↔
      1 + ((ε : ℤ) : ℝ) * (x : ℝ³) 2 ≠ 0 := by
  simpa using pauliProjection_single_ne_zero_iff (ε := ε) (x := x) (k := 0)

/-- `P_ε(x) e₁` does not vanish away from the pole `x₂ = ε`. -/
theorem pauliProjection_single_one_ne_zero_iff {ε : ℤˣ} {x : S²} :
    pauliProjection ε x (EuclideanSpace.single 1 1) ≠ 0 ↔
      1 - ((ε : ℤ) : ℝ) * (x : ℝ³) 2 ≠ 0 := by
  simpa [← sub_eq_add_neg] using pauliProjection_single_ne_zero_iff (ε := ε) (x := x) (k := 1)

private theorem contMDiff_pauliProjection_const (ε : ℤˣ) (w : ℂ²) :
    ContMDiff (𝓡 2) 𝓘(ℝ, ℂ²) ∞ fun x ↦ pauliProjection ε x w :=
  ((ContinuousLinearMap.apply ℂ ℂ² w).restrictScalars ℝ).contDiff.comp_contMDiff
    (contMDiff_pauliProjection ε)

private theorem eventually_pauliProjection_ne_zero {ε : ℤˣ} {x : S²} {w : ℂ²}
    (h : pauliProjection ε x w ≠ 0) : ∀ᶠ y in 𝓝 x, pauliProjection ε y w ≠ 0 :=
  (contMDiff_pauliProjection_const ε w).continuous.continuousAt.eventually_ne h

/-! ### The unit sections -/

/-- The **unit section** `s_k = P_ε e_k / ‖P_ε e_k‖` of the Pauli eigenline `L_ε`. For `ε = 1` it is
the north section for `k = 0` and the south section for `k = 1`; for `ε = -1` the roles are
exchanged. It is `0` at the pole where `P_ε e_k` vanishes. -/
def pauliSection (ε : ℤˣ) (k : Fin 2) (x : S²) : PauliLine ε x :=
  ‖pauliProjection ε x (EuclideanSpace.single k 1)‖⁻¹ •
    rangeRetraction ℝ (pauliProjection ε) x (EuclideanSpace.single k 1)

/-- The section `s_k`, read in `ℂ²`. -/
theorem coe_pauliSection (ε : ℤˣ) (k : Fin 2) (x : S²) :
    (pauliSection ε k x : ℂ²) =
      NormedSpace.normalize (pauliProjection ε x (EuclideanSpace.single k 1)) := by
  rw [pauliSection, Submodule.coe_smul_of_tower, coe_rangeRetraction_apply, NormedSpace.normalize]

/-- The section `s_k` has length one where `P_ε e_k` does not vanish. -/
theorem norm_pauliSection {ε : ℤˣ} {k : Fin 2} {x : S²}
    (h : pauliProjection ε x (EuclideanSpace.single k 1) ≠ 0) : ‖pauliSection ε k x‖ = 1 := by
  rw [← Submodule.norm_coe, coe_pauliSection]
  exact NormedSpace.norm_normalize h

private theorem contMDiffAt_coe_pauliSection {ε : ℤˣ} {k : Fin 2} {x : S²}
    (h : pauliProjection ε x (EuclideanSpace.single k 1) ≠ 0) :
    ContMDiffAt (𝓡 2) 𝓘(ℝ, ℂ²) ∞ (fun y ↦ (pauliSection ε k y : ℂ²)) x := by
  simp only [coe_pauliSection]
  exact ContMDiffAt.comp (g := (NormedSpace.normalize : ℂ² → ℂ²))
    (f := fun y ↦ pauliProjection ε y (EuclideanSpace.single k 1)) x
    (NormedSpace.contDiffAt_normalize h).contMDiffAt (contMDiff_pauliProjection_const ε _ x)

/-- The section `s_k` is smooth where `P_ε e_k` does not vanish. -/
theorem contMDiffAt_pauliSection {ε : ℤˣ} {k : Fin 2} {x : S²}
    (h : pauliProjection ε x (EuclideanSpace.single k 1) ≠ 0) :
    ContMDiffAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, ℂ)) ∞
      (fun y ↦ TotalSpace.mk' ℂ (E := PauliLine ε) y (pauliSection ε k y)) x :=
  contMDiffAt_pauliLine_section_iff.2 (contMDiffAt_coe_pauliSection h)

/-! ### The transition phase -/

/-- The **transition phase** of the two unit sections of `L_ε`: the unit complex number in the
direction of `ε (x₀ - i x₁)`. It is `0` at the two poles. -/
def pauliTransition (ε : ℤˣ) (x : S²) : ℂ :=
  NormedSpace.normalize (((ε : ℤ) : ℂ) * ((x : ℝ³) 0 - (x : ℝ³) 1 * I))

/-- The transition is the normalized complex phase of `ε (x₀ - i x₁)`. -/
theorem pauliTransition_apply (ε : ℤˣ) (x : S²) :
    pauliTransition ε x =
      NormedSpace.normalize (((ε : ℤ) : ℂ) * ((x : ℝ³) 0 - (x : ℝ³) 1 * I)) := (rfl)

/-- `(1 + ε x₂) P_ε(x) e₁ = ε (x₀ - i x₁) P_ε(x) e₀`. -/
private theorem smul_pauliProjection_single_one (ε : ℤˣ) (x : S²) :
    (1 + ((ε : ℤ) : ℝ) * (x : ℝ³) 2) • pauliProjection ε x (EuclideanSpace.single 1 1) =
      (((ε : ℤ) : ℂ) * ((x : ℝ³) 0 - (x : ℝ³) 1 * I)) •
        pauliProjection ε x (EuclideanSpace.single 0 1) := by
  obtain ⟨z, hz⟩ := hopfMap_surjective (ε • x)
  refine PiLp.ext fun i ↦ ?_
  -- The columns of the rank-one projection are proportional.
  have h : pauliProjection ε x (EuclideanSpace.single 0 1) 0 *
      pauliProjection ε x (EuclideanSpace.single 1 1) i =
        pauliProjection ε x (EuclideanSpace.single 1 1) 0 *
          pauliProjection ε x (EuclideanSpace.single 0 1) i := by
    simp only [pauliProjection_eq_inner_smul hz, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [pauliProjection_zero_zero, pauliProjection_one_zero] at h
  rw [PiLp.smul_apply, PiLp.smul_apply, Complex.real_smul, smul_eq_mul]
  push_cast
  linear_combination 2 * h

/-- **The transition between the two unit sections**: `s₁ = g s₀` for the phase `g` of
`ε (x₀ - i x₁)`, wherever `s₀` is a unit vector. -/
theorem coe_pauliSection_one_eq_smul {ε : ℤˣ} {x : S²}
    (h₀ : pauliProjection ε x (EuclideanSpace.single 0 1) ≠ 0) :
    (pauliSection ε 1 x : ℂ²) = pauliTransition ε x • (pauliSection ε 0 x : ℂ²) := by
  have hc : 0 < 1 + ((ε : ℤ) : ℝ) * (x : ℝ³) 2 := by
    have h := norm_sq_pauliProjection_single_zero ε x
    have h' : 0 < ‖pauliProjection ε x (EuclideanSpace.single 0 1)‖ ^ 2 :=
      pow_pos (norm_pos_iff.2 h₀) 2
    linarith
  rw [coe_pauliSection, coe_pauliSection, pauliTransition_apply]
  have h := congrArg NormedSpace.normalize (smul_pauliProjection_single_one ε x)
  rw [NormedSpace.normalize_smul_of_pos hc, NormedSpace.normalize_smul_of_tower] at h
  exact h

/-- The transition phase has modulus one where both sections are unit vectors. -/
theorem norm_pauliTransition {ε : ℤˣ} {x : S²}
    (h₀ : pauliProjection ε x (EuclideanSpace.single 0 1) ≠ 0)
    (h₁ : pauliProjection ε x (EuclideanSpace.single 1 1) ≠ 0) : ‖pauliTransition ε x‖ = 1 := by
  have h := congrArg norm (coe_pauliSection_one_eq_smul h₀)
  rwa [norm_smul, Submodule.norm_coe, Submodule.norm_coe, norm_pauliSection h₀,
    norm_pauliSection h₁, mul_one, eq_comm] at h

/-! ### The connection forms -/

/-- The one-form `θ(v) = ⟪i s, ∇_v s⟫` of a section `s` of `L_ε` for the Pauli connection. For the
unit sections `s_k` it is the connection form: `∇ s_k = θ_k ⊗ i s_k`
(`TauCeti.pauliConnection_pauliSection`). -/
abbrev pauliPhaseForm (ε : ℤˣ) (s : Π x, PauliLine ε x) (x : S²) : TangentSpace (𝓡 2) x →L[ℝ] ℝ :=
  CovariantDerivative.phaseForm (I := 𝓡 2) (F := ℂ) (V := PauliLine ε)
    (pauliConnection ε) (fun x ↦ (Complex.smulIEquiv (PauliLine ε x)).toContinuousLinearMap) s x

/-- The one-form of a section `s` of `L_ε`, read in `ℂ²`, is `Im ⟪s, ds⟫`. -/
theorem pauliPhaseForm_apply (ε : ℤˣ) (s : Π x, PauliLine ε x) (x : S²)
    (v : TangentSpace (𝓡 2) x) :
    pauliPhaseForm ε s x v =
      (⟪(s x : ℂ²), mvfderiv (𝓡 2) (fun y ↦ (s y : ℂ²)) x v⟫_ℂ).im := by
  rw [pauliPhaseForm,
    CovariantDerivative.phaseForm_apply_eq_im_inner _ _ _ fun x a ↦ by
      rw [ContinuousLinearEquiv.coe_coe, Complex.smulIEquiv_apply],
    Submodule.coe_inner, coe_pauliConnection_apply, ← inner_pauliProjection,
    ContinuousLinearMap.IsIdempotentElem.apply_coe_range (isIdempotentElem_pauliProjection ε x)]

/-- **The connection in a unit section**: `∇ s_k = θ_k ⊗ i s_k`. -/
theorem pauliConnection_pauliSection {ε : ℤˣ} {k : Fin 2} {x : S²}
    (h : pauliProjection ε x (EuclideanSpace.single k 1) ≠ 0) (v : TangentSpace (𝓡 2) x) :
    pauliConnection ε (pauliSection ε k) x v =
      pauliPhaseForm ε (pauliSection ε k) x v •
        (Complex.smulIEquiv (PauliLine ε x)).toContinuousLinearMap (pauliSection ε k x) := by
  exact (isHermitianLine_pauliConnection ε).apply_eq_phaseForm_smul
    ((contMDiffAt_pauliSection h).mdifferentiableAt (by simp))
    ((eventually_pauliProjection_ne_zero h).mono fun y hy ↦ norm_pauliSection hy) v

/-- The one-form of `s_k` in terms of `P_ε e_k`. -/
private theorem pauliPhaseForm_pauliSection_eq_inner {ε : ℤˣ} {k : Fin 2} {x : S²}
    (h : pauliProjection ε x (EuclideanSpace.single k 1) ≠ 0) (v : TangentSpace (𝓡 2) x) :
    pauliPhaseForm ε (pauliSection ε k) x v =
      (‖pauliProjection ε x (EuclideanSpace.single k 1)‖ ^ 2)⁻¹ *
        (⟪pauliProjection ε x (EuclideanSpace.single k 1),
          (((ε : ℤ) : ℝ) / 2) • pauliCLM (dι x v) (EuclideanSpace.single k 1)⟫_ℂ).im := by
  have hP := contMDiff_pauliProjection_const ε (EuclideanSpace.single k 1)
  have hg : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ)
      (fun y ↦ ‖pauliProjection ε y (EuclideanSpace.single k 1)‖⁻¹) x :=
    MDifferentiableAt.comp (g := fun w : ℂ² ↦ ‖w‖⁻¹)
      (f := fun y ↦ pauliProjection ε y (EuclideanSpace.single k 1)) x
      (((contDiffAt_norm ℝ (n := 1) h).inv (norm_ne_zero_iff.2 h)).differentiableAt
        one_ne_zero).mdifferentiableAt (hP.mdifferentiable (by simp) x)
  let g : S² → ℝ := fun y ↦ ‖pauliProjection ε y (EuclideanSpace.single k 1)‖⁻¹
  let u : Π y, PauliLine ε y := fun y ↦
    rangeRetraction ℝ (pauliProjection ε) y (EuclideanSpace.single k 1)
  have hs : pauliSection ε k = g • u := by
    funext y
    rw [pauliSection, Pi.smul_apply']
  have hu : MDifferentiableAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, ℂ))
      (fun y ↦ TotalSpace.mk' ℂ (E := PauliLine ε) y (u y)) x :=
    (contMDiffAt_pauliLine_section_iff.2 (by
      simpa only [u, coe_rangeRetraction_apply] using hP x)).mdifferentiableAt (by simp)
  have hphase : pauliPhaseForm ε (g • u) x = g x ^ 2 • pauliPhaseForm ε u x :=
    CovariantDerivative.phaseForm_smul (pauliConnection ε)
      (fun x ↦ (Complex.smulIEquiv (PauliLine ε x)).toContinuousLinearMap) u
      ((isHermitianLine_pauliConnection ε).inner_apply_left x) hg hu
  rw [hs, hphase, _root_.smul_apply, smul_eq_mul, pauliPhaseForm_apply]
  simp only [g, u, coe_rangeRetraction_apply, mvfderiv_pauliProjection_apply, inv_pow]

/-- The pairing of `P_ε(x) e_k` with its derivative in the direction `y`, from the product formula
for the Pauli operators. -/
private theorem im_inner_pauliProjection_single (ε : ℤˣ) (x : S²) (k : Fin 2) (y : ℝ³) :
    (⟪pauliProjection ε x (EuclideanSpace.single k 1),
      (((ε : ℤ) : ℝ) / 2) • pauliCLM y (EuclideanSpace.single k 1)⟫_ℂ).im =
        (pauli (ofLp (x : ℝ³) ⨯₃ ofLp y) k k).re / 4 := by
  rw [inner_pauliProjection, ContinuousLinearMap.map_smul_of_tower, pauliProjection_apply,
    pauliCLM_apply_apply, EuclideanSpace.inner_single_left]
  simp only [PiLp.smul_apply, PiLp.add_apply, pauliCLM_single_apply]
  rcases Int.units_eq_one_or ε with rfl | rfl <;> fin_cases k <;> simp [pauli_apply] <;> ring

/-- **The connection form of `s_k`** is `δ (x₀ dx₁ - x₁ dx₀) / (2 (1 + δ ε x₂))`, where `δ = 1`
for `k = 0` and `δ = -1` for `k = 1`. -/
theorem pauliPhaseForm_pauliSection {ε : ℤˣ} {k : Fin 2} {x : S²}
    (h : 1 + (![1, -1] : Fin 2 → ℝ) k * ((ε : ℤ) : ℝ) * (x : ℝ³) 2 ≠ 0)
    (v : TangentSpace (𝓡 2) x) :
    pauliPhaseForm ε (pauliSection ε k) x v =
      (![1, -1] : Fin 2 → ℝ) k * ((x : ℝ³) 0 * (dι x v) 1 - (x : ℝ³) 1 * (dι x v) 0) /
        (2 * (1 + (![1, -1] : Fin 2 → ℝ) k * ((ε : ℤ) : ℝ) * (x : ℝ³) 2)) := by
  have h' : (pauli (ofLp (x : ℝ³) ⨯₃ ofLp (dι x v)) k k).re =
      (![1, -1] : Fin 2 → ℝ) k * ((x : ℝ³) 0 * (dι x v) 1 - (x : ℝ³) 1 * (dι x v) 0) := by
    fin_cases k <;> simp [pauli_apply, cross_apply]
  rw [pauliPhaseForm_pauliSection_eq_inner (pauliProjection_single_ne_zero_iff.2 h),
    norm_sq_pauliProjection_single, im_inner_pauliProjection_single, h', inv_div,
    div_mul_div_comm, div_eq_div_iff (mul_ne_zero h four_ne_zero) (mul_ne_zero two_ne_zero h)]
  ring

/-- **The connection form of `s₀`** is `(x₀ dx₁ - x₁ dx₀) / (2 (1 + ε x₂))`. -/
theorem pauliPhaseForm_pauliSection_zero {ε : ℤˣ} {x : S²}
    (h : 1 + ((ε : ℤ) : ℝ) * (x : ℝ³) 2 ≠ 0) (v : TangentSpace (𝓡 2) x) :
    pauliPhaseForm ε (pauliSection ε 0) x v =
      ((x : ℝ³) 0 * (dι x v) 1 - (x : ℝ³) 1 * (dι x v) 0) /
        (2 * (1 + ((ε : ℤ) : ℝ) * (x : ℝ³) 2)) := by
  simpa using pauliPhaseForm_pauliSection (k := 0) (by simpa using h) v

/-- **The connection form of `s₁`** is `-(x₀ dx₁ - x₁ dx₀) / (2 (1 - ε x₂))`. -/
theorem pauliPhaseForm_pauliSection_one {ε : ℤˣ} {x : S²}
    (h : 1 - ((ε : ℤ) : ℝ) * (x : ℝ³) 2 ≠ 0) (v : TangentSpace (𝓡 2) x) :
    pauliPhaseForm ε (pauliSection ε 1) x v =
      -((x : ℝ³) 0 * (dι x v) 1 - (x : ℝ³) 1 * (dι x v) 0) /
        (2 * (1 - ((ε : ℤ) : ℝ) * (x : ℝ³) 2)) := by
  simpa [← sub_eq_add_neg] using
    pauliPhaseForm_pauliSection (k := 1) (by simpa [← sub_eq_add_neg] using h) v

/-- The transition phase is smooth where both sections are unit vectors. -/
theorem contMDiffAt_pauliTransition {ε : ℤˣ} {x : S²}
    (h₀ : pauliProjection ε x (EuclideanSpace.single 0 1) ≠ 0)
    (h₁ : pauliProjection ε x (EuclideanSpace.single 1 1) ≠ 0) :
    ContMDiffAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ (pauliTransition ε) x := by
  have hne : ((ε : ℤ) : ℂ) * ((x : ℝ³) 0 - (x : ℝ³) 1 * I) ≠ 0 := by
    rw [← NormedSpace.norm_normalize_eq_one_iff, ← pauliTransition_apply]
    exact norm_pauliTransition h₀ h₁
  have hc (i : Fin 3) : ContDiff ℝ ∞ fun y : ℝ³ ↦ ((y i : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞
      fun y : S² ↦ ((ε : ℤ) : ℂ) * ((y : ℝ³) 0 - (y : ℝ³) 1 * I) :=
    (contDiff_const.mul ((hc 0).sub ((hc 1).mul contDiff_const))).contMDiff.comp
      contMDiff_coe_sphere
  exact ContMDiffAt.comp (g := (NormedSpace.normalize : ℂ → ℂ)) x
    (NormedSpace.contDiffAt_normalize hne).contMDiffAt (hf x)

/-- **The gauge law.** The connection forms of the two unit sections differ by the logarithmic
derivative of their transition phase: `θ₁ - θ₀ = Im (g⁻¹ dg)` where `s₁ = g s₀`. Since `|g| = 1`
near `x`, the real part of `g⁻¹ dg` vanishes, but that is not part of the statement. -/
theorem pauliPhaseForm_pauliSection_one_sub_zero {ε : ℤˣ} {x : S²}
    (h₀ : pauliProjection ε x (EuclideanSpace.single 0 1) ≠ 0)
    (h₁ : pauliProjection ε x (EuclideanSpace.single 1 1) ≠ 0) (v : TangentSpace (𝓡 2) x) :
    pauliPhaseForm ε (pauliSection ε 1) x v - pauliPhaseForm ε (pauliSection ε 0) x v =
      ((pauliTransition ε x)⁻¹ * mvfderiv (𝓡 2) (pauliTransition ε) x v).im := by
  exact (isHermitianLine_pauliConnection ε).phaseForm_sub_eq_logDeriv
    (fun x a ↦ by rw [ContinuousLinearEquiv.coe_coe, Complex.smulIEquiv_apply])
    ((contMDiffAt_pauliSection h₀).mdifferentiableAt (by simp))
    ((contMDiffAt_pauliTransition h₀ h₁).mdifferentiableAt (by simp))
    ((eventually_pauliProjection_ne_zero h₀).mono fun y hy ↦
      Subtype.ext (coe_pauliSection_one_eq_smul hy))
    (norm_pauliTransition h₀ h₁) (norm_pauliSection h₀) v

/-! ### Comparison with the Hopf bundle -/

/-- Over a point `x` with `h(z) = ε • x`, the unit section `s_k` of the signed eigenline is
`z`, if the `k`th coordinate of `z` is a positive real number. -/
theorem coe_pauliSection_hopfMap {ε : ℤˣ} {x : S²} {z : S³} {k : Fin 2} {r : ℝ}
    (hx : hopfMap z = ε • x) (hr : 0 < r)
    (hz : (z : ℂ²) k = (r : ℂ)) : (pauliSection ε k x : ℂ²) = z := by
  have hP : pauliProjection ε x (EuclideanSpace.single k 1) = r • (z : ℂ²) := by
    rw [pauliProjection_eq_inner_smul hx, EuclideanSpace.inner_single_right, one_mul, hz,
      Complex.conj_ofReal, Complex.coe_smul]
  rw [coe_pauliSection, hP, NormedSpace.normalize_smul_of_pos hr,
    NormedSpace.normalize_eq_self_of_norm_eq_one (by rw [norm_eq_of_mem_sphere])]

/-- **The unit sections of each signed eigenline are the corresponding Hopf sections**:
if `h(hopfSection k b) = ε • x`, then `s_k(x) = hopfSection k b`. -/
theorem coe_pauliSection_hopfMap_hopfSection (k : Fin 2) (b : ComplexProjectiveSpace 1)
    {ε : ℤˣ} {x : S²} (hx : hopfMap (hopfSection k b) = ε • x) :
    (pauliSection ε k x : ℂ²) = (hopfSection k b).val :=
  coe_pauliSection_hopfMap hx
    (inv_pos.2 (norm_pos_iff.2 (affineVector_ne_zero k (affineChart k b))))
    ((congrArg (fun u : sphere (0 : EuclideanSpace ℂ (Fin (1 + 1))) 1 ↦ u.val k)
      (hopfSection_apply k b)).trans (affineUnitVector_apply_self k _))

/-- **The transition phase of either signed eigenline is the corresponding Hopf transition**
`g₀₁`. -/
theorem pauliTransition_hopfMap_hopfSection {b : ComplexProjectiveSpace 1} {ε : ℤˣ} {x : S²}
    (hb₀ : b ∈ affineOpen 0) (hb₁ : b ∈ affineOpen 1)
    (hx : hopfMap (hopfSection 0 b) = ε • x) :
    pauliTransition ε x = (hopfTransition 0 1 b : ℂ) := by
  let z₀ : S³ := hopfSection 0 b
  let z₁ : S³ := hopfSection 1 b
  have hz : (z₀ : ℂ²) ≠ 0 := ne_zero_of_mem_unit_sphere z₀
  have h₀₁ : (z₁ : ℂ²) = (hopfTransition 0 1 b : ℂ) • (z₀ : ℂ²) :=
    (congrArg Subtype.val (hopfTransition_smul_hopfSection hb₀ hb₁)).symm.trans
      (Circle.coe_smul_sphere _ _)
  have hh : hopfMap z₀ = hopfMap z₁ := hopfMap_eq_hopfMap_iff.2 ⟨_, h₀₁⟩
  have hs₀ : (pauliSection ε 0 x : ℂ²) = z₀ :=
    coe_pauliSection_hopfMap_hopfSection 0 b hx
  have hs₁ : (pauliSection ε 1 x : ℂ²) = z₁ :=
    coe_pauliSection_hopfMap_hopfSection 1 b (hh.symm.trans hx)
  have hP : pauliProjection ε x (EuclideanSpace.single 0 1) ≠ 0 := fun h ↦
    hz (hs₀.symm.trans (by rw [coe_pauliSection, h, NormedSpace.normalize_zero_eq_zero]))
  have ht := coe_pauliSection_one_eq_smul hP
  rw [hs₀, hs₁, h₀₁] at ht
  exact (smul_left_injective ℂ hz ht).symm

end TauCeti
