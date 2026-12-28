/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Strip.CornerWeight
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Strip.MovingBoundary
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Strip.ScalarCauchyRiemann
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.Sobolev.Strip.Frame
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Strip.Diagonal
import TauCeti.LinearAlgebra.Pi
import TauCeti.LinearAlgebra.TotallyReal.Complex
import TauCeti.MeasureTheory.Function.Lp.Operator.LpMultiplication

/-!
# The Cauchy–Riemann operator in a frame with corner asymptotics

Let `u` be a holomorphic map from the strip `ℝ × [0, 1]` to a complex manifold whose boundary runs
along totally real submanifolds, and whose ends converge to transverse intersection points of them.
The linearization of the Cauchy–Riemann equation at `u` is, in a holomorphic trivialization, the
operator `ξ ↦ ∂s ξ + i ∂t ξ` on sections `ξ` with values in a complex vector space `E`, whose
boundary values at `(s, j)` lie in a real subspace of `E` which moves with `s`.

This file treats the case in which these real subspaces are spanned by the values at the boundary
of a family of `dim E` solutions `a j` of `∂s a + i ∂t a = 0`, which decay or grow at the ends of
the strip like `exp (α_j s)` for `s → -∞` and `exp (β_j s)` for `s → ∞`, and which stay
independent after rescaling. We call such a family a *corner frame*. It splits the operator into a
direct sum of operators `∂s + i ∂t - λ_j(s)` on complex functions with real boundary values, where
`λ_j` runs from `α_j` to `β_j`. If all `α_j` lie in `(0, π)` and all `β_j` in `(-π, 0) ∪ (0, π)`,
the operator is therefore onto from `W^{1,2}` to `L²`, and its kernel has one dimension for each
`j` with `β_j < 0`.

A holomorphic bigon in `ℂ` gives a corner frame with one member, its derivative, and a holomorphic
rectangle in the symmetric square of `ℂ` one with two members.

**The proof.** Let `w_j` be a smooth function of `s` with derivative `λ_j` and at bounded distance
from `log |a_j|`. The functions `exp(-w_j) a_j` form a frame of `E` which is bounded together with
its inverse and its derivative, and
`(∂s + i ∂t) (η exp(-w_j) a_j) = (∂s η + i ∂t η - λ_j η) exp(-w_j) a_j`. Reading sections in this
frame is thus an isomorphism of Sobolev spaces, by `TauCeti.StripSobolev.frameEquiv`, which carries
the direct sum of the scalar operators to `∂s + i ∂t`.

## Main definitions

In the namespace `TauCeti.StripSobolev`:

* `IsCornerFrame a α β`: the family `a` is a corner frame with rates `α` at `-∞` and `β` at `∞`.

## Main results

In the namespace `TauCeti.StripSobolev.IsCornerFrame`:

* `exists_equiv_movingCauchyRiemann`: the splitting of the operator.
* `surjective_movingCauchyRiemann`: the operator is onto.
* `finrank_ker_movingCauchyRiemann`: the dimension of its kernel.
* `exists_ker_movingCauchyRiemann_eq_span`: if exactly one member of the frame decays at both ends,
  it spans the kernel.

## References

* V. de Silva, J. Robbin and D. Salamon, *Combinatorial Floer homology*, Mem. Amer. Math. Soc.
  **230** (2014), no. 1080 (the Fredholm operator of a strip in a surface).
* J. Robbin and D. Salamon, *The spectral flow and the Maslov index*, Bull. London Math. Soc.
  **27** (1995), 1–33, §7.
-/

public section

noncomputable section

open Filter Function MeasureTheory Module Set Real
open scoped ENNReal Topology

namespace TauCeti.StripSobolev

local notation "ℓ" => Submodule.span ℝ {(1 : ℂ)}

variable {ι : Type*} [Fintype ι]

local notation "ℓι" => Submodule.pi (R := ℝ) (univ : Set ι) fun _ ↦ ℓ

/-! ### Frames with corner asymptotics -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A family `a` of functions on the plane with values in a complex vector space is a **corner
frame** with rates `α` at `-∞` and `β` at `∞` when the `a j` are `C²`, solve `∂s a + i ∂t a = 0`
almost everywhere on the strip `0 ≤ t ≤ 1`, have as many members as the dimension of `E`, and are
comparable, uniformly on the plane, to a basis whose `j`-th member has size `exp (α_j s)` for
`s ≤ 0` and `exp (β_j s)` for `s ≥ 0`, with first derivatives bounded in the same way. -/
structure IsCornerFrame (a : ι → ℝ × ℝ → E) (α β : ι → ℝ) : Prop where
  /-- The members of the frame are `C²`. -/
  contDiff (j : ι) : ContDiff ℝ 2 (a j)
  /-- The members of the frame solve the Cauchy–Riemann equation on the strip. -/
  cauchyRiemann (j : ι) : ∀ᵐ z ∂stripMeasure,
    fderiv ℝ (a j) z (1, 0) + Complex.I • fderiv ℝ (a j) z (0, 1) = 0
  /-- The frame has as many members as the complex dimension of the fibre. -/
  card_eq : Fintype.card ι = finrank ℂ E
  /-- The frame is comparable to a basis with the given exponential sizes. -/
  exists_bounds : ∃ c > 0, ∃ C : ℝ, ∀ z,
    (∀ (x : ι → ℂ) (i : ι), c * rexp (cornerExponent (α i) (β i) z.1) * ‖x i‖ ≤
      ‖∑ j, x j • a j z‖) ∧
    ∀ j, ‖a j z‖ ≤ C * rexp (cornerExponent (α j) (β j) z.1) ∧
      ‖fderiv ℝ (a j) z‖ ≤ C * rexp (cornerExponent (α j) (β j) z.1)

/-! ### The frame scaled to unit size -/

variable {a : ι → ℝ × ℝ → E} {α β : ι → ℝ}

/-- The `j`-th member of the frame, divided by its weight. -/
private def unitFrame (a : ι → ℝ × ℝ → E) (α β : ι → ℝ) (j : ι) (z : ℝ × ℝ) : E :=
  rexp (-cornerWeight (α j) (β j) z.1) • a j z

omit [Fintype ι] in
/-- The scaled frame is `C²`. -/
private theorem contDiff_unitFrame {j : ι} (ha : ContDiff ℝ 2 (a j)) :
    ContDiff ℝ 2 (unitFrame a α β j) :=
  ((contDiff_cornerWeight.comp contDiff_fst).neg.exp).smul ha

omit [Fintype ι] in
/-- The derivative of `a exp(-w)` is `exp(-w) (da - w' a ds)`. -/
private theorem hasFDerivAt_unitFrame {j : ι} (ha : ContDiff ℝ 2 (a j)) (z : ℝ × ℝ) :
    HasFDerivAt (unitFrame a α β j) (rexp (-cornerWeight (α j) (β j) z.1) • (fderiv ℝ (a j) z -
      (cornerRate (α j) (β j) z.1 • ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (a j z))) z := by
  have h₁ : HasFDerivAt (fun z : ℝ × ℝ ↦ rexp (-cornerWeight (α j) (β j) z.1))
      (rexp (-cornerWeight (α j) (β j) z.1) •
        -(cornerRate (α j) (β j) z.1 • ContinuousLinearMap.fst ℝ ℝ ℝ)) z :=
    ((hasDerivAt_cornerWeight z.1).comp_hasFDerivAt z hasFDerivAt_fst).neg.exp
  refine (h₁.smul ((ha.differentiable two_ne_zero) z).hasFDerivAt).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [add_apply, sub_apply, smul_apply, neg_apply, ContinuousLinearMap.smulRight_apply,
    smul_eq_mul]
  module

omit [Fintype ι] in
/-- A bound by the exponential of the corner exponent bounds the quotient by the weight. -/
private theorem exp_neg_cornerWeight_mul_le {B C : ℝ} (hC : 0 ≤ C) {α β : ℝ}
    (hB : |β - α| / 2 * log 2 ≤ B) (s : ℝ) :
    rexp (-cornerWeight α β s) * (C * rexp (cornerExponent α β s)) ≤ C * rexp B := by
  have h := (abs_le.1 (abs_cornerWeight_sub_cornerExponent_le α β s)).1
  rw [mul_left_comm, ← exp_add]
  gcongr
  linarith

/-- The map `v ↦ (x ↦ x j • v)`. -/
private def coordSMulL (j : ι) : E →L[ℝ] (ι → ℂ) →L[ℝ] E :=
  (ContinuousLinearMap.compL ℝ (ι → ℂ) ℂ E |>.flip (.proj j)).comp
    (ContinuousLinearMap.lsmul ℝ ℂ).flip

private theorem coordSMulL_apply (j : ι) (v : E) (x : ι → ℂ) : coordSMulL j v x = x j • v := by
  simp [coordSMulL]

/-- The frame `x ↦ ∑ x_j exp(-w_j) a_j` of `E`. -/
private def frameCLM (a : ι → ℝ × ℝ → E) (α β : ι → ℝ) (z : ℝ × ℝ) : (ι → ℂ) →L[ℝ] E :=
  ∑ j, coordSMulL j (unitFrame a α β j z)

private theorem frameCLM_apply (z : ℝ × ℝ) (x : ι → ℂ) :
    frameCLM a α β z x = ∑ j, x j • unitFrame a α β j z := by
  simp [frameCLM, coordSMulL_apply]

private theorem frameCLM_apply_eq_sum_smul (z : ℝ × ℝ) (x : ι → ℂ) :
    frameCLM a α β z x = ∑ j, (rexp (-cornerWeight (α j) (β j) z.1) • x j) • a j z := by
  rw [frameCLM_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [unitFrame, smul_assoc, smul_comm]

namespace IsCornerFrame

variable (h : IsCornerFrame a α β)
include h

/-- The frame is `C²`. -/
private theorem contDiff_frameCLM : ContDiff ℝ 2 (frameCLM a α β) :=
  ContDiff.sum fun j _ ↦
    (contDiff_unitFrame (h.contDiff j)).continuousLinearMap_comp (coordSMulL (ι := ι) (E := E) j)

/-- The derivative of the frame is the frame of the derivatives. -/
private theorem hasFDerivAt_frameCLM (z : ℝ × ℝ) : HasFDerivAt (frameCLM a α β)
    (∑ j, (coordSMulL (ι := ι) (E := E) j).comp (fderiv ℝ (unitFrame a α β j) z)) z :=
  HasFDerivAt.fun_sum fun j _ ↦ (coordSMulL (ι := ι) (E := E) j).hasFDerivAt.comp z
    (f := unitFrame a α β j)
    ((contDiff_unitFrame (h.contDiff j)).differentiable two_ne_zero z).hasFDerivAt

/-- The scaled frame and its derivative are bounded, and it is bounded below. -/
private theorem exists_bounds_unitFrame : ∃ c > 0, ∃ B : ℝ, ∀ z,
    (∀ x : ι → ℂ, c * ‖x‖ ≤ ‖frameCLM a α β z x‖) ∧
      ∀ j, ‖unitFrame a α β j z‖ ≤ B ∧ ‖fderiv ℝ (unitFrame a α β j) z‖ ≤ B := by
  obtain ⟨c, hc, C, hbd⟩ := h.exists_bounds
  obtain ⟨B, hB⟩ := Finite.exists_le fun j ↦ |β j - α j| / 2 * log 2
  choose K hK using fun j ↦ exists_forall_norm_cornerRate_le (α j) (β j)
  obtain ⟨K, hKj⟩ := Finite.exists_le K
  have hle (j : ι) (s : ℝ) : ‖cornerRate (α j) (β j) s‖ ≤ max K 0 :=
    ((hK j s).trans (hKj j)).trans (le_max_left _ _)
  set C' := max C 0
  have hC' (j : ι) (s : ℝ) : C * rexp (cornerExponent (α j) (β j) s) ≤
      C' * rexp (cornerExponent (α j) (β j) s) := by
    gcongr
    exact le_max_left _ _
  have hC₀ : 0 ≤ C' := le_max_right _ _
  have hK₀ : 0 ≤ max K 0 := le_max_right _ _
  refine ⟨c * rexp (-B), by positivity, (1 + max K 0) * (C' * rexp B),
    fun z ↦ ⟨fun x ↦ ?_, fun j ↦ ⟨?_, ?_⟩⟩⟩
  · rw [← le_div_iff₀' (by positivity)]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ (le_div_iff₀' (by positivity)).2 ?_
    have h₁ := (hbd z).1 (fun j ↦ rexp (-cornerWeight (α j) (β j) z.1) • x j) i
    rw [← frameCLM_apply_eq_sum_smul, norm_smul, norm_of_nonneg (exp_pos _).le, ← mul_assoc,
      mul_assoc c, ← exp_add] at h₁
    refine le_trans ?_ h₁
    gcongr
    linarith [(abs_le.1 (abs_cornerWeight_sub_cornerExponent_le (α i) (β i) z.1)).2, hB i]
  · rw [unitFrame, norm_smul, norm_of_nonneg (exp_pos _).le]
    calc _ ≤ rexp (-cornerWeight (α j) (β j) z.1) *
          (C' * rexp (cornerExponent (α j) (β j) z.1)) := by
          gcongr
          exact ((hbd z).2 j).1.trans (hC' j _)
      _ ≤ C' * rexp B := exp_neg_cornerWeight_mul_le hC₀ (hB j) _
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (by linarith)
  · rw [(hasFDerivAt_unitFrame (h.contDiff j) z).fderiv, norm_smul, norm_of_nonneg (exp_pos _).le]
    calc _ ≤ rexp (-cornerWeight (α j) (β j) z.1) * ((1 + max K 0) *
          (C' * rexp (cornerExponent (α j) (β j) z.1))) := by
          gcongr
          rw [add_mul, one_mul]
          refine (norm_sub_le _ _).trans (add_le_add (((hbd z).2 j).2.trans (hC' j _)) ?_)
          rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul]
          exact mul_le_mul ((mul_le_of_le_one_right (norm_nonneg _)
            (ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ)).trans (hle j _))
            (((hbd z).2 j).1.trans (hC' j _)) (norm_nonneg _) hK₀
      _ ≤ _ := by
          rw [mul_left_comm]
          exact mul_le_mul_of_nonneg_left (exp_neg_cornerWeight_mul_le hC₀ (hB j) _)
            (add_nonneg zero_le_one hK₀)

/-- The frame and its derivative are bounded, and the frame is bounded below. -/
private theorem exists_bounds_frameCLM : ∃ c > 0, ∃ B : ℝ, ∀ z,
    (∀ x : ι → ℂ, c * ‖x‖ ≤ ‖frameCLM a α β z x‖) ∧ ‖frameCLM a α β z‖ ≤ B ∧
      ‖fderiv ℝ (frameCLM a α β) z‖ ≤ B := by
  obtain ⟨c, hc, B, hbd⟩ := h.exists_bounds_unitFrame
  refine ⟨c, hc, ∑ j, ‖coordSMulL (ι := ι) (E := E) j‖ * B, fun z ↦ ⟨(hbd z).1, ?_, ?_⟩⟩
  · refine norm_sum_le_of_le _ fun j _ ↦ ?_
    exact ((coordSMulL (ι := ι) (E := E) j).le_opNorm _).trans (by gcongr; exact ((hbd z).2 j).1)
  · rw [(h.hasFDerivAt_frameCLM z).fderiv]
    refine norm_sum_le_of_le (E := ℝ × ℝ →L[ℝ] (ι → ℂ) →L[ℝ] E) _ fun j _ ↦ ?_
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by gcongr; exact ((hbd z).2 j).2)

/-- The frame is invertible at every point. -/
private theorem isInvertible_frameCLM [FiniteDimensional ℂ E] (z : ℝ × ℝ) :
    (frameCLM a α β z).IsInvertible := by
  obtain ⟨c, hc, _, hbd⟩ := h.exists_bounds_frameCLM
  have hinj : Injective (frameCLM a α β z) := by
    refine (injective_iff_map_eq_zero _).2 fun x hx ↦ norm_le_zero_iff.1 ?_
    have h₁ := (hbd z).1 x
    rw [hx, norm_zero] at h₁
    exact nonpos_of_mul_nonpos_right h₁ hc
  have hdim : finrank ℝ (ι → ℂ) = finrank ℝ E := by
    rw [finrank_real_of_complex, finrank_real_of_complex, finrank_fintype_fun_eq_card, h.card_eq]
  exact ContinuousLinearMap.isInvertible_iff_bijective.2
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f :=
      (frameCLM a α β z : (ι → ℂ) →ₗ[ℝ] E)) hdim).1 hinj⟩

/-- In the frame, the operator `∂s + i ∂t` reads as `∂s + i ∂t - diag (w')`. -/
private theorem cauchyRiemannJetCoeff_comp_frameJetCoeff_ae_eq
    [FiniteDimensional ℂ E] :
    (fun z ↦ (cauchyRiemannJetCoeff (AlmostComplexStructure.ofComplexModule E)).comp
      (frameJetCoeff (frameCLM a α β) z)) =ᵐ[stripMeasure] fun z ↦ (frameCLM a α β z).comp
        (diagonalCauchyRiemannJetCoeff (fun j ↦ cornerRate (α j) (β j)) z) := by
  filter_upwards [ae_all_iff.2 h.cauchyRiemann] with z hCR
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, frameJetCoeff_apply, cauchyRiemannJetCoeff_apply,
    (h.hasFDerivAt_frameCLM z).fderiv, AlmostComplexStructure.ofComplexModule_apply, sum_apply,
    frameCLM_apply, coordSMulL_apply, diagonalCauchyRiemannJetCoeff_apply, ← Finset.sum_add_distrib,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [(hasFDerivAt_unitFrame (h.contDiff j) z).fderiv]
  have hj := eq_neg_of_add_eq_zero_left (hCR j)
  simp only [smul_apply, sub_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.coe_fst', smul_eq_mul, mul_one, mul_zero, zero_smul, sub_zero, hj,
    unitFrame, ← Complex.coe_smul]
  module

omit h in
/-- The frame carries real tuples to the real span of the `a j`. -/
private theorem mapsTo_frameCLM (z : ℝ × ℝ) :
    MapsTo (frameCLM a α β z) ℓι (Submodule.span ℝ (range fun j ↦ a j z)) := fun x hx ↦ by
  rw [frameCLM_apply_eq_sum_smul]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (hx j (mem_univ j))
  rw [← hr, smul_assoc, smul_assoc, one_smul]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self j)))

/-- The inverse frame carries the real span of the `a j` to real tuples. -/
private theorem mapsTo_inverse_frameCLM [FiniteDimensional ℂ E] (z : ℝ × ℝ) :
    MapsTo (frameCLM a α β z).inverse (Submodule.span ℝ (range fun j ↦ a j z)) ℓι := by
  classical
  suffices Submodule.span ℝ (range fun j ↦ a j z) ≤
      (ℓι).comap ((frameCLM a α β z).inverse : E →ₗ[ℝ] (ι → ℂ)) from this
  refine Submodule.span_le.2 ?_
  rintro _ ⟨j, rfl⟩
  have hj : a j z = frameCLM a α β z
      (Pi.single j ((rexp (cornerWeight (α j) (β j) z.1) : ℝ) : ℂ)) := by
    rw [frameCLM_apply, Finset.sum_eq_single j (fun i _ hi ↦ by simp [hi]) (by simp),
      Pi.single_eq_same, unitFrame, Complex.coe_smul, smul_smul, ← exp_add, add_neg_cancel,
      exp_zero, one_smul]
  have hinv : (frameCLM a α β z).inverse (a j z) =
      Pi.single j ((rexp (cornerWeight (α j) (β j) z.1) : ℝ) : ℂ) := by
    conv_lhs => rw [hj]
    exact (h.isInvertible_frameCLM z).inverse_apply_self _
  refine (Submodule.mem_comap.2 ?_)
  rw [ContinuousLinearMap.coe_coe, hinv]
  refine fun i _ ↦ Complex.mem_span_one_iff.2 ?_
  rcases eq_or_ne i j with rfl | hi <;> simp [*]

/-- The inverse of the frame: a `C²` family of maps, bounded together with its derivative, which
carries sections with values in the real span of the `a j` to sections with real values. -/
private theorem exists_inverse_frameCLM [FiniteDimensional ℂ E] :
    ∃ (Ψ : ℝ × ℝ → E →L[ℝ] (ι → ℂ)) (B B' : ℝ), ContDiff ℝ 2 Ψ ∧
      (∀ z, (Ψ z).comp (frameCLM a α β z) = ContinuousLinearMap.id ℝ (ι → ℂ)) ∧
      (∀ z, (frameCLM a α β z).comp (Ψ z) = ContinuousLinearMap.id ℝ E) ∧
      (∀ z, ‖Ψ z‖ ≤ B) ∧ (∀ z, ‖fderiv ℝ Ψ z‖ ≤ B') ∧
      ∀ z, MapsTo (Ψ z) (Submodule.span ℝ (range fun j ↦ a j z)) ℓι := by
  have hinv := h.isInvertible_frameCLM
  have hΦ := h.contDiff_frameCLM
  have hΨ := hΦ.clm_inverse hinv
  have hΦΨ (z : ℝ × ℝ) : (frameCLM a α β z).comp (frameCLM a α β z).inverse =
      ContinuousLinearMap.id ℝ E := (hinv z).self_comp_inverse
  obtain ⟨c, hc, B, hbd⟩ := h.exists_bounds_frameCLM
  have hΨB (z : ℝ × ℝ) : ‖(frameCLM a α β z).inverse‖ ≤ c⁻¹ :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ by
      rw [inv_mul_eq_div, le_div_iff₀' hc]
      refine ((hbd z).1 _).trans_eq (congrArg norm ?_)
      exact congrArg (fun T : E →L[ℝ] E ↦ T v) (hΦΨ z)
  exact ⟨fun z ↦ (frameCLM a α β z).inverse, c⁻¹, c⁻¹ * B * c⁻¹, hΨ,
    fun z ↦ (hinv z).inverse_comp_self, hΦΨ, hΨB,
    fun z ↦ norm_fderiv_le_of_comp_eq_id (hΦ.differentiable two_ne_zero z)
      (hΨ.differentiable two_ne_zero z) (hΨB z) (hbd z).2.2
      (fun z ↦ (hinv z).inverse_comp_self) hΦΨ, h.mapsTo_inverse_frameCLM⟩

/-- **Splitting in a corner frame.** Let `a` be a corner frame with rates `α` and `β`. The frame
identifies the `W^{1,2}` sections of the strip whose boundary values lie in the real span of the
`a j` with families of complex `W^{1,2}` functions with real boundary values, and the operator
`∂s + i ∂t` on them with the direct sum of the scalar operators `∂s + i ∂t - λ_j(s)`, where
`λ_j` is the derivative of `cornerWeight (α j) (β j)`. The family `x` corresponds to the section
`∑ x_j exp(-w_j) a_j`. -/
theorem exists_equiv_movingCauchyRiemann [FiniteDimensional ℂ E] :
    ∃ (e : (ι → H1 ℓ ℓ) ≃L[ℝ] jetClosure 2 (movingTestSection
        (fun s ↦ Submodule.span ℝ (range fun j ↦ a j (s, 0)))
        fun s ↦ Submodule.span ℝ (range fun j ↦ a j (s, 1))))
      (G : (ι → Lp ℂ 2 stripMeasure) ≃L[ℝ] Lp E 2 stripMeasure),
      (∀ x, movingCauchyRiemann (AlmostComplexStructure.ofComplexModule E) _ _ (e x) =
        G fun j ↦ scalarCauchyRiemann (cornerRate (α j) (β j)) (x j)) ∧
      ∀ x, (fun z ↦ ((e x : Lp (E × E × E) 2 stripMeasure) z).1) =ᵐ[stripMeasure] fun z ↦
        ∑ j, (rexp (-cornerWeight (α j) (β j) z.1) • valueL ℓ ℓ 2 (x j) z) • a j z := by
  classical
  set Φ := frameCLM a α β
  have hΦ : ContDiff ℝ 2 Φ := h.contDiff_frameCLM
  obtain ⟨_, _, B, hbd⟩ := h.exists_bounds_frameCLM
  obtain ⟨Ψ, B', B'', hΨ, hΨΦ, hΦΨ, hΨB, hΨ'B, hΨm⟩ := h.exists_inverse_frameCLM
  choose K hK using fun j ↦ exists_forall_norm_cornerRate_le (α j) (β j)
  obtain ⟨M, hM⟩ := Finite.exists_le K
  have hlam (j : ι) : Measurable (cornerRate (α j) (β j)) := continuous_cornerRate.measurable
  have hKM (j : ι) (s : ℝ) := (hK j s).trans (hM j)
  obtain ⟨e₁, G₁, h₁, hv₁⟩ := exists_equiv_pi_jetOperator_diagonalCauchyRiemannJetCoeff hlam hKM
  have hN := memLp_diagonalCauchyRiemannJetCoeff hlam hKM
  have hST : ∀ ξ ∈ testSection ℓι ℓι, (fun z ↦ Φ z (ξ z)) ∈ movingTestSection
      (fun s ↦ Submodule.span ℝ (range fun j ↦ a j (s, 0)))
      fun s ↦ Submodule.span ℝ (range fun j ↦ a j (s, 1)) := fun ξ hξ ↦ by
    rw [← movingTestSection_const] at hξ
    exact clm_apply_mem_movingTestSection hΦ (fun s ↦ mapsTo_frameCLM _)
      (fun s ↦ mapsTo_frameCLM _) hξ
  have hTS : ∀ η ∈ movingTestSection (fun s ↦ Submodule.span ℝ (range fun j ↦ a j (s, 0)))
      (fun s ↦ Submodule.span ℝ (range fun j ↦ a j (s, 1))),
      (fun z ↦ Ψ z (η z)) ∈ testSection ℓι ℓι := fun η hη ↦ by
    rw [← movingTestSection_const]
    exact clm_apply_mem_movingTestSection hΨ (fun s ↦ hΨm _) (fun s ↦ hΨm _) hη
  have hΦB (z : ℝ × ℝ) := (hbd z).2.1
  have hΦ'B (z : ℝ × ℝ) := (hbd z).2.2
  have hΦm : MemLp Φ ∞ stripMeasure :=
    memLp_top_of_bound hΦ.continuous.aestronglyMeasurable _ (ae_of_all _ hΦB)
  have hΨL : MemLp Ψ ∞ stripMeasure :=
    memLp_top_of_bound hΨ.continuous.aestronglyMeasurable _ (ae_of_all _ hΨB)
  let e₂ := frameEquiv (p := 2) hΦ hST hΦB hΦ'B hΨ hTS hΨB hΨ'B hΨΦ hΦΨ
  obtain ⟨G₂, hG₂⟩ := Lp.isInvertible_operatorMultiplication_of_comp_eq_id (p := 2) hΦm hΨL
    (ae_of_all _ hΨΦ) (ae_of_all _ hΦΨ)
  have hop := jetOperator_comp_subtypeL_comp_frameL hΦ hST hΦB hΦ'B (p := 2)
    (memLp_top_const (μ := stripMeasure)
      (cauchyRiemannJetCoeff (AlmostComplexStructure.ofComplexModule E)))
  rw [jetOperator_congr_ae h.cauchyRiemannJetCoeff_comp_frameJetCoeff_ae_eq,
    jetOperator_comp_eq_operatorMultiplication_comp hΦm hN] at hop
  refine ⟨e₁.trans e₂, G₁.trans G₂, fun x ↦ ?_, fun x ↦ ?_⟩
  · have hx := congrArg (fun T ↦ T (e₁ x)) hop
    simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply] at hx
    rw [h₁ x, ← hG₂, coe_frameL] at hx
    rwa [movingCauchyRiemann_def, cauchyRiemannOn_apply, ContinuousLinearEquiv.trans_apply,
      ContinuousLinearEquiv.trans_apply, coe_frameEquiv_apply]
  · filter_upwards [hv₁ x, coeFn_jetOperator (memLp_frameJetCoeff (hΦ.of_le one_le_two) hΦB hΦ'B)
      (e₁ x : Lp _ 2 stripMeasure)] with z k₁ k₂
    rw [ContinuousLinearEquiv.trans_apply, coe_frameEquiv_apply, k₂, frameJetCoeff_apply]
    exact (congrArg (Φ z) k₁).trans (frameCLM_apply_eq_sum_smul z _)

variable [FiniteDimensional ℂ E]

/-- **Regularity in a corner frame.** If every member of the frame has a rate `α_j ∈ (0, π)` at
`-∞` and a rate `β_j ∈ (-π, 0) ∪ (0, π)` at `∞`, the operator `∂s + i ∂t` on `W^{1,2}` sections
with boundary values in the real span of the frame is onto `L²`. -/
theorem surjective_movingCauchyRiemann (hα : ∀ j, α j ∈ Ioo 0 π)
    (hβ : ∀ j, β j ∈ Ioo (-π) 0 ∨ β j ∈ Ioo 0 π) :
    Surjective (movingCauchyRiemann (AlmostComplexStructure.ofComplexModule E)
      (fun s ↦ Submodule.span ℝ (range fun j ↦ a j (s, 0)))
      fun s ↦ Submodule.span ℝ (range fun j ↦ a j (s, 1))) := by
  obtain ⟨e, G, he, -⟩ := h.exists_equiv_movingCauchyRiemann
  have hD (j : ι) : Surjective (scalarCauchyRiemann (cornerRate (α j) (β j))) := by
    rcases hβ j with hj | hj
    · exact surjective_scalarCauchyRiemann continuous_cornerRate tendsto_cornerRate_atBot
        tendsto_cornerRate_atTop (sin_pos_of_mem_Ioo (hα j)).ne'
        (sin_neg_of_neg_of_neg_pi_lt hj.2 hj.1).ne (hj.2.trans (hα j).1).le
    · exact (bijective_scalarCauchyRiemann continuous_cornerRate tendsto_cornerRate_atBot
        tendsto_cornerRate_atTop fun _ hc ↦
          (sin_pos_of_mem_Ioo (ordConnected_Ioo.uIcc_subset (hα j) hj hc)).ne').2
  intro y
  choose x hx using fun j ↦ hD j (G.symm y j)
  exact ⟨e x, by rw [he, funext hx, G.apply_symm_apply]⟩

/-- **The kernel in a corner frame.** Under the hypotheses of
`TauCeti.StripSobolev.IsCornerFrame.surjective_movingCauchyRiemann`, the dimension of the kernel is
the number of members of the frame which decay at `∞`. -/
theorem finrank_ker_movingCauchyRiemann (hα : ∀ j, α j ∈ Ioo 0 π)
    (hβ : ∀ j, β j ∈ Ioo (-π) 0 ∨ β j ∈ Ioo 0 π) :
    finrank ℝ (movingCauchyRiemann (AlmostComplexStructure.ofComplexModule E)
      (fun s ↦ Submodule.span ℝ (range fun j ↦ a j (s, 0)))
      fun s ↦ Submodule.span ℝ (range fun j ↦ a j (s, 1))).ker =
      (Finset.univ.filter fun j ↦ β j < 0).card := by
  obtain ⟨e, G, he, -⟩ := h.exists_equiv_movingCauchyRiemann
  let T (j : ι) := scalarCauchyRiemann (cornerRate (α j) (β j))
  have (j : ι) : Module.Free ℝ (T j).ker := Module.Free.of_divisionRing ℝ (T j).ker
  have hT (j : ι) : finrank ℝ (T j).ker = (if β j < 0 then 1 else 0) ∧
      Module.Finite ℝ (T j).ker := by
    rcases hβ j with hj | hj
    · have hfin : finrank ℝ (T j).ker = 1 := finrank_ker_scalarCauchyRiemann continuous_cornerRate
        tendsto_cornerRate_atBot tendsto_cornerRate_atTop (hα j) hj
      exact ⟨by rw [hfin, ite_eq_left hj.2], Module.finite_of_finrank_pos (by omega)⟩
    · have hker : (T j).ker = ⊥ := LinearMap.ker_eq_bot.2
        (bijective_scalarCauchyRiemann continuous_cornerRate tendsto_cornerRate_atBot
          tendsto_cornerRate_atTop fun _ hc ↦
            (sin_pos_of_mem_Ioo (ordConnected_Ioo.uIcc_subset (hα j) hj hc)).ne').1
      rw [hker, finrank_bot, ite_eq_right hj.1.not_gt]
      exact ⟨rfl, inferInstance⟩
  have hker : (Submodule.pi univ fun j ↦ (T j).ker).map e.toLinearEquiv.toLinearMap =
      (movingCauchyRiemann (AlmostComplexStructure.ofComplexModule E) _ _).ker := by
    ext y
    obtain ⟨x, rfl⟩ := e.surjective y
    refine (Submodule.mem_map_equiv (e := e.toLinearEquiv) _).trans ?_
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, he, map_eq_zero_iff G G.injective,
      Submodule.mem_pi, funext_iff]
    simp [T]
  have (j : ι) := (hT j).2
  rw [← hker, LinearEquiv.finrank_map_eq, (Submodule.piEquiv _).finrank_eq,
    finrank_pi_fintype, Finset.sum_congr rfl fun j _ ↦ (hT j).1, Finset.card_filter]

/-- **The kernel contains the decaying members of the frame**: a member of a corner frame which
decays at both ends is the value of an element of the kernel. -/
theorem exists_movingCauchyRiemann_eq_zero {j : ι} (hα : 0 < α j) (hβ : β j < 0) :
    ∃ x, movingCauchyRiemann (AlmostComplexStructure.ofComplexModule E)
        (fun s ↦ Submodule.span ℝ (range fun j ↦ a j (s, 0)))
        (fun s ↦ Submodule.span ℝ (range fun j ↦ a j (s, 1))) x = 0 ∧
      (fun z ↦ ((x : Lp (E × E × E) 2 stripMeasure) z).1) =ᵐ[stripMeasure] a j := by
  classical
  obtain ⟨e, G, he, hv⟩ := h.exists_equiv_movingCauchyRiemann
  obtain ⟨K, hK⟩ := exists_forall_norm_cornerRate_le (α j) (β j)
  obtain ⟨x, hx, hxv⟩ := exists_scalarCauchyRiemann_eq_zero continuous_cornerRate hK
    hasDerivAt_cornerWeight (memLp_exp_cornerWeight hα hβ)
  refine ⟨e (Pi.single j x), ?_, ?_⟩
  · rw [he, map_eq_zero_iff G G.injective]
    funext i
    rcases eq_or_ne i j with rfl | hi
    · rw [Pi.single_eq_same, hx, Pi.zero_apply]
    · rw [Pi.single_eq_of_ne hi, map_zero, Pi.zero_apply]
  · filter_upwards [hv (Pi.single j x), hxv, Lp.coeFn_zero ℂ 2 stripMeasure] with z h₁ h₂ h₃
    rw [h₁, Finset.sum_eq_single j (fun i _ hi ↦ ?_) (by simp), Pi.single_eq_same, h₂,
      Complex.real_smul, ← Complex.ofReal_mul, ← exp_add, neg_add_cancel, exp_zero,
      Complex.ofReal_one, one_smul]
    rw [Pi.single_eq_of_ne hi, map_zero, h₃, Pi.zero_apply, smul_zero, zero_smul]

/-- **A one-dimensional kernel.** If the `j`-th member of a corner frame decays at both ends and the
others have rates in `(0, π)` at both ends, the kernel is the line spanned by the `j`-th member. -/
theorem exists_ker_movingCauchyRiemann_eq_span {j : ι} (hα : ∀ i, α i ∈ Ioo 0 π)
    (hβ : β j ∈ Ioo (-π) 0) (hβ' : ∀ i ≠ j, β i ∈ Ioo 0 π) :
    ∃ x, (movingCauchyRiemann (AlmostComplexStructure.ofComplexModule E)
        (fun s ↦ Submodule.span ℝ (range fun j ↦ a j (s, 0)))
        fun s ↦ Submodule.span ℝ (range fun j ↦ a j (s, 1))).ker = ℝ ∙ x ∧
      (fun z ↦ ((x : Lp (E × E × E) 2 stripMeasure) z).1) =ᵐ[stripMeasure] a j := by
  classical
  obtain ⟨x, hx, hxv⟩ := h.exists_movingCauchyRiemann_eq_zero (hα j).1 hβ.2
  have hfin := h.finrank_ker_movingCauchyRiemann hα fun i ↦ by
    rcases eq_or_ne i j with rfl | hi
    exacts [.inl hβ, .inr (hβ' i hi)]
  have hcard : (Finset.univ.filter fun i ↦ β i < 0) = {j} := by
    ext i
    rw [Finset.mem_filter_univ, Finset.mem_singleton]
    exact ⟨fun hi ↦ by_contra fun hij ↦ hi.not_gt (hβ' i hij).1, fun hi ↦ hi ▸ hβ.2⟩
  rw [hcard, Finset.card_singleton] at hfin
  refine ⟨x, eq_span_singleton_of_mem_of_finrank_eq_one hfin hx fun hx0 ↦ ?_, hxv⟩
  -- The value `a j` vanishes nowhere, and the strip has positive measure.
  obtain ⟨c, hc, C, hbd⟩ := h.exists_bounds
  rw [hx0] at hxv
  have hne : ∀ᵐ _ ∂stripMeasure, False := by
    filter_upwards [hxv, Lp.coeFn_zero (E × E × E) 2 stripMeasure] with z h₁ h₂
    have hz := (hbd z).1 (Pi.single j 1) j
    rw [Finset.sum_eq_single j (fun i _ hi ↦ by simp [hi]) (by simp), Pi.single_eq_same, one_smul,
      ← h₁, Submodule.coe_zero, h₂, Pi.zero_apply, Prod.fst_zero, norm_zero, norm_one,
      mul_one] at hz
    exact (mul_pos hc (exp_pos _)).not_ge hz
  have h1 := measure_mono_null (subset_univ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (by simpa using ae_iff.1 hne : stripMeasure univ = 0)
  rw [stripMeasure_Icc_prod_Icc] at h1
  simp at h1

end IsCornerFrame

end TauCeti.StripSobolev
