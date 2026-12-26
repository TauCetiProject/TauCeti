/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.Sphere.PauliLine.Basic
public import TauCeti.Topology.ComplexProjectiveSpace.Hopf.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.InnerProductSpace.Complex.Basic
import TauCeti.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.InnerProductSpace.SkewSymmetric.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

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
* `TauCeti.pauliPhaseForm_pauliSection_zero`, `TauCeti.pauliPhaseForm_pauliSection_one`: the
  one-forms `θ₀` and `θ₁`.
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

private theorem pauliProjection_zero_one (ε : ℤˣ) (x : S²) :
    pauliProjection ε x (EuclideanSpace.single 0 1) 1 =
      2⁻¹ * (((ε : ℤ) : ℂ) * ((x : ℝ³) 0 + (x : ℝ³) 1 * I)) := by
  rw [pauliProjection_single_apply, pauli_apply]
  simp

private theorem pauliProjection_one_zero (ε : ℤˣ) (x : S²) :
    pauliProjection ε x (EuclideanSpace.single 1 1) 0 =
      2⁻¹ * (((ε : ℤ) : ℂ) * ((x : ℝ³) 0 - (x : ℝ³) 1 * I)) := by
  rw [pauliProjection_single_apply, pauli_apply]
  simp

private theorem pauliProjection_one_one (ε : ℤˣ) (x : S²) :
    pauliProjection ε x (EuclideanSpace.single 1 1) 1 =
      2⁻¹ * (1 - ((ε : ℤ) : ℂ) * ((x : ℝ³) 2 : ℂ)) := by
  rw [pauliProjection_single_apply, pauli_apply]
  simp [sub_eq_add_neg]

/-- The squared norm of `P_ε(x) e_k` is its `k`th entry. -/
private theorem norm_sq_pauliProjection_single {ε : ℤˣ} {x : S²} {k : Fin 2} {r : ℝ}
    (h : pauliProjection ε x (EuclideanSpace.single k 1) k = (r : ℂ)) :
    ‖pauliProjection ε x (EuclideanSpace.single k 1)‖ ^ 2 = r := by
  have h' : ⟪pauliProjection ε x (EuclideanSpace.single k 1),
      pauliProjection ε x (EuclideanSpace.single k 1)⟫_ℂ = (r : ℂ) := by
    rw [inner_pauliProjection, pauliProjection_apply_apply, EuclideanSpace.inner_single_left,
      map_one, one_mul, h]
  rw [← real_inner_self_eq_norm_sq, inner_real_eq_re_inner ℂ, h']
  exact Complex.ofReal_re r

/-- `‖P_ε(x) e₀‖² = (1 + ε x₂) / 2`. -/
theorem norm_sq_pauliProjection_single_zero (ε : ℤˣ) (x : S²) :
    ‖pauliProjection ε x (EuclideanSpace.single 0 1)‖ ^ 2 =
      (1 + ((ε : ℤ) : ℝ) * (x : ℝ³) 2) / 2 :=
  norm_sq_pauliProjection_single <| by
    rw [pauliProjection_zero_zero, div_eq_inv_mul]
    push_cast
    ring

/-- `‖P_ε(x) e₁‖² = (1 - ε x₂) / 2`. -/
theorem norm_sq_pauliProjection_single_one (ε : ℤˣ) (x : S²) :
    ‖pauliProjection ε x (EuclideanSpace.single 1 1)‖ ^ 2 =
      (1 - ((ε : ℤ) : ℝ) * (x : ℝ³) 2) / 2 :=
  norm_sq_pauliProjection_single <| by
    rw [pauliProjection_one_one, div_eq_inv_mul]
    push_cast
    ring

/-- `P_ε(x) e₀` does not vanish away from the pole `x₂ = -ε`. -/
theorem pauliProjection_single_zero_ne_zero_iff {ε : ℤˣ} {x : S²} :
    pauliProjection ε x (EuclideanSpace.single 0 1) ≠ 0 ↔
      1 + ((ε : ℤ) : ℝ) * (x : ℝ³) 2 ≠ 0 := by
  rw [← norm_ne_zero_iff, ← pow_ne_zero_iff two_ne_zero, norm_sq_pauliProjection_single_zero]
  exact ⟨fun h h₀ ↦ h (by rw [h₀, zero_div]), fun h ↦ div_ne_zero h two_ne_zero⟩

/-- `P_ε(x) e₁` does not vanish away from the pole `x₂ = ε`. -/
theorem pauliProjection_single_one_ne_zero_iff {ε : ℤˣ} {x : S²} :
    pauliProjection ε x (EuclideanSpace.single 1 1) ≠ 0 ↔
      1 - ((ε : ℤ) : ℝ) * (x : ℝ³) 2 ≠ 0 := by
  rw [← norm_ne_zero_iff, ← pow_ne_zero_iff two_ne_zero, norm_sq_pauliProjection_single_one]
  exact ⟨fun h h₀ ↦ h (by rw [h₀, zero_div]), fun h ↦ div_ne_zero h two_ne_zero⟩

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
    rangeRetraction (pauliProjection ε) x (EuclideanSpace.single k 1)

/-- The section `s_k`, read in `ℂ²`. -/
theorem coe_pauliSection (ε : ℤˣ) (k : Fin 2) (x : S²) :
    (pauliSection ε k x : ℂ²) = ‖pauliProjection ε x (EuclideanSpace.single k 1)‖⁻¹ •
      pauliProjection ε x (EuclideanSpace.single k 1) := by
  rw [pauliSection, Submodule.coe_smul_of_tower, coe_rangeRetraction_apply]

/-- The section `s_k` has length one where `P_ε e_k` does not vanish. -/
theorem norm_pauliSection {ε : ℤˣ} {k : Fin 2} {x : S²}
    (h : pauliProjection ε x (EuclideanSpace.single k 1) ≠ 0) : ‖pauliSection ε k x‖ = 1 := by
  rw [← Submodule.norm_coe, coe_pauliSection, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]

private theorem contMDiffAt_coe_pauliSection {ε : ℤˣ} {k : Fin 2} {x : S²}
    (h : pauliProjection ε x (EuclideanSpace.single k 1) ≠ 0) :
    ContMDiffAt (𝓡 2) 𝓘(ℝ, ℂ²) ∞ (fun y ↦ (pauliSection ε k y : ℂ²)) x := by
  have hq : ContDiffAt ℝ ∞ (fun w : ℂ² ↦ ‖w‖⁻¹ • w)
      (pauliProjection ε x (EuclideanSpace.single k 1)) :=
    ((contDiffAt_norm ℝ h).inv (norm_ne_zero_iff.2 h)).smul contDiffAt_id
  simp only [coe_pauliSection]
  exact ContMDiffAt.comp (g := fun w : ℂ² ↦ ‖w‖⁻¹ • w)
    (f := fun y ↦ pauliProjection ε y (EuclideanSpace.single k 1)) x hq.contMDiffAt
    (contMDiff_pauliProjection_const ε _ x)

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

/-- `(1 + ε x₂) P_ε(x) e₁ = ε (x₀ - i x₁) P_ε(x) e₀`. -/
private theorem smul_pauliProjection_single_one (ε : ℤˣ) (x : S²) :
    (1 + ((ε : ℤ) : ℝ) * (x : ℝ³) 2) • pauliProjection ε x (EuclideanSpace.single 1 1) =
      (((ε : ℤ) : ℂ) * ((x : ℝ³) 0 - (x : ℝ³) 1 * I)) •
        pauliProjection ε x (EuclideanSpace.single 0 1) := by
  have hε : ((ε : ℤ) : ℂ) * ((ε : ℤ) : ℂ) = 1 := by exact_mod_cast Int.units_coe_mul_self ε
  have hx : ((x : ℝ³) 0 : ℂ) * (x : ℝ³) 0 + ((x : ℝ³) 1 : ℂ) * (x : ℝ³) 1 +
      ((x : ℝ³) 2 : ℂ) * (x : ℝ³) 2 = 1 := by
    have h := EuclideanSpace.dotProduct_ofLp_self_eq_one_of_mem_sphere x.property
    rw [dotProduct, Fin.sum_univ_three] at h
    exact_mod_cast h
  refine PiLp.ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · rw [PiLp.smul_apply, PiLp.smul_apply, pauliProjection_one_zero, pauliProjection_zero_zero,
      Complex.real_smul, smul_eq_mul]
    push_cast
    ring
  · rw [PiLp.smul_apply, PiLp.smul_apply, pauliProjection_one_one, pauliProjection_zero_one,
      Complex.real_smul, smul_eq_mul]
    push_cast
    linear_combination (-(2⁻¹ : ℂ)) * hx +
      (-(2⁻¹ : ℂ)) * (((x : ℝ³) 0 : ℂ) * (x : ℝ³) 0 + ((x : ℝ³) 1 : ℂ) * (x : ℝ³) 1 +
        ((x : ℝ³) 2 : ℂ) * (x : ℝ³) 2) * hε +
      (2⁻¹ : ℂ) * (((ε : ℤ) : ℂ) * ((ε : ℤ) : ℂ)) * (((x : ℝ³) 1 : ℂ) * (x : ℝ³) 1) * I_mul_I

/-- If `c q = w p` with `c > 0`, the unit vectors of `q` and `p` differ by the phase of `w`. -/
private theorem inv_norm_smul_eq_normalize_smul {p q : ℂ²} {c : ℝ} {w : ℂ} (hc : 0 < c)
    (h : c • q = w • p) : ‖q‖⁻¹ • q = NormedSpace.normalize w • ‖p‖⁻¹ • p := by
  have hn : c * ‖q‖ = ‖w‖ * ‖p‖ := by
    have h' := congrArg norm h
    rwa [norm_smul, norm_smul, Real.norm_of_nonneg hc.le] at h'
  have hq : q = c⁻¹ • w • p := by rw [← h, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
  have hq' : ‖q‖⁻¹ * c⁻¹ = ‖w‖⁻¹ * ‖p‖⁻¹ := by rw [← mul_inv, ← mul_inv, mul_comm ‖q‖, hn]
  calc ‖q‖⁻¹ • q = ‖q‖⁻¹ • c⁻¹ • w • p := congrArg (‖q‖⁻¹ • ·) hq
    _ = (‖w‖⁻¹ * ‖p‖⁻¹) • w • p := by rw [smul_smul, hq']
    _ = NormedSpace.normalize w • ‖p‖⁻¹ • p := by
      rw [NormedSpace.normalize, smul_assoc, smul_comm w ‖p‖⁻¹, smul_smul]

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
  rw [coe_pauliSection, coe_pauliSection]
  exact inv_norm_smul_eq_normalize_smul hc (smul_pauliProjection_single_one ε x)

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
    (pauliConnection ε) (pauliComplexStructure ε) s x

/-- The one-form of a section `s` of `L_ε`, read in `ℂ²`, is `Im ⟪s, ds⟫`. -/
theorem pauliPhaseForm_apply (ε : ℤˣ) (s : Π x, PauliLine ε x) (x : S²)
    (v : TangentSpace (𝓡 2) x) :
    pauliPhaseForm ε s x v =
      (⟪(s x : ℂ²), mvfderiv (𝓡 2) (fun y ↦ (s y : ℂ²)) x v⟫_ℂ).im := by
  rw [pauliPhaseForm, CovariantDerivative.phaseForm_apply, real_inner_pauliLine,
    coe_pauliComplexStructure_apply, coe_pauliConnection_apply, inner_real_eq_re_inner ℂ,
    ← inner_pauliProjection, map_smul, pauliProjection_coe,
    im_inner_eq_real_inner_I_smul, inner_real_eq_re_inner ℂ]

/-- A vector `w` orthogonal to `s` is `⟪j, w⟫ j`, if `s` and `j` are an orthonormal frame. -/
private theorem eq_smul_of_inner_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {s j w : E} {θ : ℝ} (h : ∀ u, ⟪s, u⟫_ℝ ^ 2 + ⟪j, u⟫_ℝ ^ 2 = ‖u‖ ^ 2) (hs : ⟪w, s⟫_ℝ = 0)
    (hj : ⟪j, s⟫_ℝ = 0) (hj₁ : ‖j‖ = 1) (hθ : ⟪j, w⟫_ℝ = θ) : w = θ • j := by
  have h' := h (w - θ • j)
  rw [inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    (real_inner_comm _ _).trans hs, (real_inner_comm _ _).trans hj, real_inner_self_eq_norm_sq,
    hj₁, hθ] at h'
  exact sub_eq_zero.1 (norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1
    (h'.symm.trans (by ring))))

/-- **The connection in a unit section**: `∇ s_k = θ_k ⊗ i s_k`. -/
theorem pauliConnection_pauliSection {ε : ℤˣ} {k : Fin 2} {x : S²}
    (h : pauliProjection ε x (EuclideanSpace.single k 1) ≠ 0) (v : TangentSpace (𝓡 2) x) :
    pauliConnection ε (pauliSection ε k) x v =
      pauliPhaseForm ε (pauliSection ε k) x v •
        pauliComplexStructure ε x (pauliSection ε k x) := by
  have hL := isHermitianLine_pauliConnection ε
  have h₁ := norm_pauliSection h
  have hs := hL.isMetricCompatible.inner_apply_self_eq_zero_of_eventually_norm_eq_one
    ((contMDiffAt_pauliSection h).mdifferentiableAt (by simp))
    ((eventually_pauliProjection_ne_zero h).mono fun y hy ↦ norm_pauliSection hy) v
  have hJ : ⟪pauliComplexStructure ε x (pauliSection ε k x), pauliSection ε k x⟫_ℝ = 0 :=
    inner_apply_self_eq_zero_of_skew (hL.inner_apply_left x) _
  exact eq_smul_of_inner_eq (fun u ↦ hL.inner_sq_add_inner_apply_sq_eq_norm_sq h₁ u) hs hJ
    ((hL.norm_apply x _).trans h₁) (by rw [pauliPhaseForm, CovariantDerivative.phaseForm_apply])

/-- Rescaling a curve `p` by a real function `g` multiplies `Im ⟪p, p'⟫` by `g ^ 2`. -/
private theorem im_inner_smul_smul_add_smul (g d : ℝ) (p q : ℂ²) :
    (⟪g • p, g • q + d • p⟫_ℂ).im = g ^ 2 * (⟪p, q⟫_ℂ).im := by
  rw [← Complex.coe_smul g p, ← Complex.coe_smul g q, ← Complex.coe_smul d p, inner_add_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    Complex.add_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul, Complex.im_ofReal_mul,
    Complex.im_ofReal_mul, show (⟪p, p⟫_ℂ).im = 0 from inner_self_im (𝕜 := ℂ) p]
  ring

/-- The one-form of `s_k` in terms of `P_ε e_k`. -/
private theorem pauliPhaseForm_pauliSection {ε : ℤˣ} {k : Fin 2} {x : S²}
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
  have hs : (fun y ↦ (pauliSection ε k y : ℂ²)) =
      (fun y ↦ ‖pauliProjection ε y (EuclideanSpace.single k 1)‖⁻¹) •
        fun y ↦ pauliProjection ε y (EuclideanSpace.single k 1) :=
    funext fun y ↦ coe_pauliSection ε k y
  have hd : mvfderiv (𝓡 2) (fun y ↦ (pauliSection ε k y : ℂ²)) x v =
      ‖pauliProjection ε x (EuclideanSpace.single k 1)‖⁻¹ •
          mvfderiv (𝓡 2) (fun y ↦ pauliProjection ε y (EuclideanSpace.single k 1)) x v +
        mvfderiv (𝓡 2) (fun y ↦ ‖pauliProjection ε y (EuclideanSpace.single k 1)‖⁻¹) x v •
          pauliProjection ε x (EuclideanSpace.single k 1) := by
    rw [hs, mvfderiv_smul_algebra hg (hP.mdifferentiable (by simp) x)]
    -- Evaluate the sum of the two linear maps, including `smulRight`, on `v`.
    rfl
  rw [pauliPhaseForm_apply, hd, coe_pauliSection, im_inner_smul_smul_add_smul,
    mvfderiv_pauliProjection_apply, inv_pow]

private theorem im_inner_pauliProjection_single_zero (ε : ℤˣ) (x : S²) (y : ℝ³) :
    (⟪pauliProjection ε x (EuclideanSpace.single 0 1),
      (((ε : ℤ) : ℝ) / 2) • pauliCLM y (EuclideanSpace.single 0 1)⟫_ℂ).im =
        ((x : ℝ³) 0 * y 1 - (x : ℝ³) 1 * y 0) / 4 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two, PiLp.smul_apply, PiLp.smul_apply,
    pauliProjection_zero_zero, pauliProjection_zero_one, pauliCLM_single_apply,
    pauliCLM_single_apply, pauli_apply]
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp <;> ring

private theorem im_inner_pauliProjection_single_one (ε : ℤˣ) (x : S²) (y : ℝ³) :
    (⟪pauliProjection ε x (EuclideanSpace.single 1 1),
      (((ε : ℤ) : ℝ) / 2) • pauliCLM y (EuclideanSpace.single 1 1)⟫_ℂ).im =
        -((x : ℝ³) 0 * y 1 - (x : ℝ³) 1 * y 0) / 4 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two, PiLp.smul_apply, PiLp.smul_apply,
    pauliProjection_one_zero, pauliProjection_one_one, pauliCLM_single_apply,
    pauliCLM_single_apply, pauli_apply]
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp <;> ring

/-- **The connection form of `s₀`** is `(x₀ dx₁ - x₁ dx₀) / (2 (1 + ε x₂))`. -/
theorem pauliPhaseForm_pauliSection_zero {ε : ℤˣ} {x : S²}
    (h : 1 + ((ε : ℤ) : ℝ) * (x : ℝ³) 2 ≠ 0) (v : TangentSpace (𝓡 2) x) :
    pauliPhaseForm ε (pauliSection ε 0) x v =
      ((x : ℝ³) 0 * (dι x v) 1 - (x : ℝ³) 1 * (dι x v) 0) /
        (2 * (1 + ((ε : ℤ) : ℝ) * (x : ℝ³) 2)) := by
  rw [pauliPhaseForm_pauliSection (pauliProjection_single_zero_ne_zero_iff.2 h),
    norm_sq_pauliProjection_single_zero, im_inner_pauliProjection_single_zero, inv_div,
    div_mul_div_comm, div_eq_div_iff (mul_ne_zero h four_ne_zero) (mul_ne_zero two_ne_zero h)]
  ring

/-- **The connection form of `s₁`** is `-(x₀ dx₁ - x₁ dx₀) / (2 (1 - ε x₂))`. -/
theorem pauliPhaseForm_pauliSection_one {ε : ℤˣ} {x : S²}
    (h : 1 - ((ε : ℤ) : ℝ) * (x : ℝ³) 2 ≠ 0) (v : TangentSpace (𝓡 2) x) :
    pauliPhaseForm ε (pauliSection ε 1) x v =
      -((x : ℝ³) 0 * (dι x v) 1 - (x : ℝ³) 1 * (dι x v) 0) /
        (2 * (1 - ((ε : ℤ) : ℝ) * (x : ℝ³) 2)) := by
  rw [pauliPhaseForm_pauliSection (pauliProjection_single_one_ne_zero_iff.2 h),
    norm_sq_pauliProjection_single_one, im_inner_pauliProjection_single_one, inv_div,
    div_mul_div_comm, div_eq_div_iff (mul_ne_zero h four_ne_zero) (mul_ne_zero two_ne_zero h)]
  ring

/-- The transition phase is differentiable where both sections are unit vectors. -/
theorem mdifferentiableAt_pauliTransition {ε : ℤˣ} {x : S²}
    (h₀ : pauliProjection ε x (EuclideanSpace.single 0 1) ≠ 0)
    (h₁ : pauliProjection ε x (EuclideanSpace.single 1 1) ≠ 0) :
    MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) (pauliTransition ε) x := by
  have hs₀ := (contMDiffAt_coe_pauliSection h₀).mdifferentiableAt (by simp)
  have hs₁ := (contMDiffAt_coe_pauliSection h₁).mdifferentiableAt (by simp)
  have hin : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ)
      (fun y ↦ ⟪(pauliSection ε 0 y : ℂ²), (pauliSection ε 1 y : ℂ²)⟫_ℂ) x :=
    MDifferentiableAt.comp (g := fun p : ℂ² × ℂ² ↦ ⟪p.1, p.2⟫_ℂ)
      (f := fun y ↦ ((pauliSection ε 0 y : ℂ²), (pauliSection ε 1 y : ℂ²))) x
      ((contDiff_inner (𝕜 := ℂ) (n := 1)).differentiable one_ne_zero _).mdifferentiableAt
      (hs₀.prodMk_space hs₁)
  -- Near `x`, `g = ⟪s₀, s₁⟫`.
  refine hin.congr_of_eventuallyEq ((eventually_pauliProjection_ne_zero h₀).mono fun y hy ↦ ?_)
  -- Evaluate the two functions in the eventual equality at `y`.
  change pauliTransition ε y = ⟪(pauliSection ε 0 y : ℂ²), (pauliSection ε 1 y : ℂ²)⟫_ℂ
  rw [coe_pauliSection_one_eq_smul hy, inner_smul_right, inner_self_eq_norm_sq_to_K,
    Submodule.norm_coe, norm_pauliSection hy]
  simp

/-- **The gauge law.** The connection forms of the two unit sections differ by the logarithmic
derivative of their transition phase: `θ₁ - θ₀ = Im (g⁻¹ dg)` where `s₁ = g s₀`. Since `|g| = 1`
near `x`, the real part of `g⁻¹ dg` vanishes, but that is not part of the statement. -/
theorem pauliPhaseForm_pauliSection_one_sub_zero {ε : ℤˣ} {x : S²}
    (h₀ : pauliProjection ε x (EuclideanSpace.single 0 1) ≠ 0)
    (h₁ : pauliProjection ε x (EuclideanSpace.single 1 1) ≠ 0) (v : TangentSpace (𝓡 2) x) :
    pauliPhaseForm ε (pauliSection ε 1) x v - pauliPhaseForm ε (pauliSection ε 0) x v =
      ((pauliTransition ε x)⁻¹ * mvfderiv (𝓡 2) (pauliTransition ε) x v).im := by
  have hs₀ := (contMDiffAt_coe_pauliSection h₀).mdifferentiableAt (by simp)
  have hg₁ := norm_pauliTransition h₀ h₁
  have hev : (fun y ↦ (pauliSection ε 1 y : ℂ²)) =ᶠ[𝓝 x]
      pauliTransition ε • fun y ↦ (pauliSection ε 0 y : ℂ²) :=
    (eventually_pauliProjection_ne_zero h₀).mono fun y hy ↦ coe_pauliSection_one_eq_smul hy
  have hd : mvfderiv (𝓡 2) (fun y ↦ (pauliSection ε 1 y : ℂ²)) x v =
      pauliTransition ε x • mvfderiv (𝓡 2) (fun y ↦ (pauliSection ε 0 y : ℂ²)) x v +
        mvfderiv (𝓡 2) (pauliTransition ε) x v • (pauliSection ε 0 x : ℂ²) := by
    rw [hev.mvfderiv_eq, mvfderiv_smul_algebra (mdifferentiableAt_pauliTransition h₀ h₁) hs₀]
    -- Evaluate the sum of the two linear maps, including `smulRight`, on `v`.
    rfl
  have hss : ⟪(pauliSection ε 0 x : ℂ²), (pauliSection ε 0 x : ℂ²)⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, Submodule.norm_coe, norm_pauliSection h₀]
    simp
  rw [pauliPhaseForm_apply, pauliPhaseForm_apply, hd, coe_pauliSection_one_eq_smul h₀,
    inner_add_right, inner_smul_smul_of_norm_eq_one hg₁, inner_smul_left, inner_smul_right, hss,
    mul_one, Complex.inv_eq_conj hg₁, Complex.add_im, add_sub_cancel_left]

/-! ### Comparison with the Hopf bundle -/

/-- Over `h(z)`, the unit section `s_k` of the upper eigenline is `z`, if the `k`th coordinate of
`z` is a positive real number. -/
theorem coe_pauliSection_hopfMap {z : S³} {k : Fin 2} {r : ℝ} (hr : 0 < r)
    (hz : (z : ℂ²) k = (r : ℂ)) : (pauliSection 1 k (hopfMap z) : ℂ²) = z := by
  have hP : pauliProjection 1 (hopfMap z) (EuclideanSpace.single k 1) = r • (z : ℂ²) := by
    rw [pauliProjection_eq_inner_smul (z := z) (one_smul ℤˣ (hopfMap z)).symm,
      EuclideanSpace.inner_single_right, one_mul, hz, Complex.conj_ofReal, Complex.coe_smul]
  rw [coe_pauliSection, hP, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hr.le,
    smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

/-- **The unit sections of the upper eigenline are the Hopf sections**: over the image in `S²` of a
point `b` of `CP¹`, the section `s_k` is `hopfSection k b`. -/
theorem coe_pauliSection_hopfMap_hopfSection (k : Fin 2) (b : ComplexProjectiveSpace 1) :
    (pauliSection 1 k (hopfMap (hopfSection k b)) : ℂ²) = (hopfSection k b).val :=
  coe_pauliSection_hopfMap
    (inv_pos.2 (norm_pos_iff.2 (affineVector_ne_zero k (affineChart k b))))
    ((congrArg (fun u : sphere (0 : EuclideanSpace ℂ (Fin (1 + 1))) 1 ↦ u.val k)
      (hopfSection_apply k b)).trans (affineUnitVector_apply_self k _))

/-- **The transition phase of the upper eigenline is the Hopf transition** `g₀₁`. -/
theorem pauliTransition_hopfMap_hopfSection {b : ComplexProjectiveSpace 1}
    (hb₀ : b ∈ affineOpen 0) (hb₁ : b ∈ affineOpen 1) :
    pauliTransition 1 (hopfMap (hopfSection 0 b)) = (hopfTransition 0 1 b : ℂ) := by
  let z₀ : S³ := hopfSection 0 b
  let z₁ : S³ := hopfSection 1 b
  have hz : (z₀ : ℂ²) ≠ 0 := ne_zero_of_mem_unit_sphere z₀
  have h₀₁ : (z₁ : ℂ²) = (hopfTransition 0 1 b : ℂ) • (z₀ : ℂ²) :=
    (congrArg Subtype.val (hopfTransition_smul_hopfSection hb₀ hb₁)).symm.trans
      (Circle.coe_smul_sphere _ _)
  have hh : hopfMap z₀ = hopfMap z₁ := hopfMap_eq_hopfMap_iff.2 ⟨_, h₀₁⟩
  have hs₀ : (pauliSection 1 0 (hopfMap z₀) : ℂ²) = z₀ := coe_pauliSection_hopfMap_hopfSection 0 b
  have hs₁ : (pauliSection 1 1 (hopfMap z₀) : ℂ²) = z₁ :=
    (congrArg (fun x ↦ (pauliSection 1 1 x : ℂ²)) hh).trans
      (coe_pauliSection_hopfMap_hopfSection 1 b)
  have hP : pauliProjection 1 (hopfMap z₀) (EuclideanSpace.single 0 1) ≠ 0 := fun h ↦
    hz (hs₀.symm.trans (by rw [coe_pauliSection, h, smul_zero]))
  have ht := coe_pauliSection_one_eq_smul hP
  rw [hs₀, hs₁, h₀₁] at ht
  exact (smul_left_injective ℂ hz ht).symm

end TauCeti
