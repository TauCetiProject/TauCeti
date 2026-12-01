/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.NormalModel.PhysicalSection
public import TauCeti.Analysis.PDE.SeibergWitten.NormalModel.QuadraticEstimate
import Mathlib.Analysis.Normed.Operator.Basic
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.Lp

/-!
# The linear estimate and the mapping property of the physical section

Taubes's construction of Seiberg–Witten solutions near a pseudoholomorphic curve solves the
large-parameter equations by a contraction for the gauge-fixed physical section
`S(b', ζ)` at the length scale `h = (2r)^(-1/2)` (`TauCeti.SeibergWitten.flatPhysicalSection`),
in the rescaled Hilbert norms `E_(r,s)` of the increments and `F_(r,s-1)` of the values
(`TauCeti.SeibergWitten.rescaledFieldNormSq`, `TauCeti.SeibergWitten.rescaledTargetNormSq`). The
section is its value at the approximate solution `(b, χ)`, plus a linear part, plus quadratic
remainders (`TauCeti.SeibergWitten.flatPhysicalSection_eq_add`). The quadratic remainders are
controlled in `TauCeti.Analysis.PDE.SeibergWitten.NormalModel.QuadraticEstimate`. This file
controls the linear part and deduces that the section maps the increments of finite `E_(r,k+1)`
norm to fields of finite `F_(r,k)` norm, in a flat chart.

**The linear part.** It consists of the three rows of the normal model: the gauge row
`d₀*(h² b', ζ) = h² div b' + Re⟪i χ, ζ⟫ / 4`, the curvature row `F'_χ(h² b', ζ)` with
`F' = -d(h² b')` read as a self-dual two-vector, and `h` times the Dirac row
`D'_{(b, χ)}(b', ζ) = D_b ζ + i c(b') χ`. Each row is a constant-coefficient first-order operator
applied to the derivative of an increment, weighted by `h²` or `h`, plus a multiplication by the
approximate solution. If `(b, χ)` varies on the scale `h` to order `k`,

`h^(i+1) ‖Dⁱ b‖ ≤ M`, `hⁱ ‖Dⁱ χ‖ ≤ M` for `i ≤ k`,

then each part is bounded in the semiclassical norms
`‖·‖_{k,h}` (`TauCeti.semiclassicalSobolevNorm`) with constants independent of `h`: a derivative
costs a factor `h⁻¹` (`TauCeti.semiclassicalSobolevNorm_clm_comp_fderiv_le`), which the weights
`h²` and `h` absorb, and multiplication by a field with these bounds is bounded
(`TauCeti.semiclassicalSobolevNorm_clm_apply_apply_le_of_le_left`). In the rescaled norms this is
the linear estimate

`‖(d₀*(h² b', ζ), F'_χ(h² b', ζ), h D'_{(b, χ)}(b', ζ))‖_(F_(r,k)) ≤ C ‖(b', ζ)‖_(E_(r,k+1))`

(`TauCeti.SeibergWitten.exists_sqrt_rescaledTargetNormSq_flatDeformation_le`), with `C`
depending only on `k` and `M`.

**The mapping property.** The quadratic remainders `q(ζ) / 2` and `h i c(b') ζ = i c(h b') ζ` are
bilinear, so for `k ≥ 3` the algebra estimate of the semiclassical norms bounds them by the square
of the increment. Together,

`‖S(b', ζ) - S(0, 0)‖_(F_(r,k)) ≤ C ‖(b', ζ)‖_(E_(r,k+1)) + (C / h²) ‖(b', ζ)‖_(E_(r,k+1))²`

(`TauCeti.SeibergWitten.exists_sqrt_rescaledTargetNormSq_flatPhysicalSection_sub_le`), and the
derivatives of `S(b', ζ) - S(0, 0)` through order `k` are square integrable. The factor `h⁻²` is
the volume factor of the four-space: the norms carry no volume normalization. So the section maps
the increments of finite norm `E_(r,k+1)` into `F_(r,k)` once its value `S(0, 0)` at the approximate
solution has finite norm.

The statements are for fields on a flat chart. The curvature of the normal tube, the background
connection and the cutoffs, which enter the section on a four-manifold, are not treated here.

## Main results

* `TauCeti.SeibergWitten.exists_sqrt_rescaledTargetNormSq_flatDeformation_le`: the linear
  estimate of the normal model in the rescaled norms.
* `TauCeti.SeibergWitten.exists_sqrt_rescaledTargetNormSq_flatPhysicalSection_sub_le`: the
  physical section maps `E_(r,k+1)` into `F_(r,k)`, with its linear and quadratic bounds.

## References

* C. H. Taubes, *Gr ⇒ SW: From pseudo-holomorphic curves to Seiberg–Witten solutions*,
  J. Differential Geom. 51 (1999), 203–334.
-/

public section

noncomputable section

open exteriorPower MeasureTheory Module CliffordAlgebra Complex
open scoped InnerProductSpace

namespace TauCeti.SeibergWitten

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W} (e : OrthonormalBasis (Fin 4) ℝ V)

/-! ### The constant-coefficient parts of the three rows -/

section Operators

/-- The divergence `φ ↦ ∑ₖ φ (eₖ) (eₖ)` of the derivative `φ` of a connection form. -/
private def divergenceL : (V →L[ℝ] V [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] ℝ :=
  ∑ k, (ContinuousAlternatingMap.apply ℝ V ℝ (fun _ ↦ e k)).comp
    (ContinuousLinearMap.apply ℝ _ (e k))

private theorem divergenceL_apply (φ : V →L[ℝ] V [⋀^Fin 1]→L[ℝ] ℝ) :
    divergenceL e φ = ∑ k, φ (e k) (fun _ ↦ e k) := by
  simp [divergenceL]

-- The dimension `Fact` makes the oriented four-space finite-dimensional.
attribute [local instance] finiteDimensional_of_finrank_four

variable [Fact (finrank ℝ V = 4)]

variable (ρ) in
/-- The Dirac operator with constant symbol, `φ ↦ ∑ₖ c(eₖ) φ (eₖ)`, applied to the derivative `φ`
of a spinor field. -/
private def diracSymbolL : (V →L[ℝ] W) →L[ℝ] W :=
  LinearMap.toContinuousLinearMap
    { toFun := fun φ ↦ ∑ k, ρ (ι Q (e k)) (φ (e k))
      map_add' := fun φ ψ ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun c φ ↦ by simp [Finset.smul_sum] }

private theorem diracSymbolL_apply (φ : V →L[ℝ] W) :
    diracSymbolL ρ e φ = ∑ k, ρ (ι Q (e k)) (φ (e k)) :=
  (rfl)

variable (o ρ) in
/-- The pairing `(ψ, ζ) ↦ Re⟪i ψ, ζ⟫ / 4` of the gauge-fixing row, as a continuous real-bilinear
map. -/
private def gaugePairingL :
    positiveHalfSpinors o ρ →L[ℝ] positiveHalfSpinors o ρ →L[ℝ] ℝ :=
  LinearMap.toContinuousBilinearMap <| LinearMap.mk₂ ℝ
    (fun (ψ ζ : positiveHalfSpinors o ρ) ↦ (⟪I • (ψ : W), (ζ : W)⟫_ℂ).re / 4)
    (fun ψ₁ ψ₂ ζ ↦ by simp [smul_add, inner_add_left, add_div])
    (fun c ψ ζ ↦ by
      simp [← Complex.coe_smul, smul_comm I, inner_smul_left, mul_div_assoc])
    (fun ψ ζ₁ ζ₂ ↦ by simp [inner_add_right, add_div])
    (fun c ψ ζ ↦ by simp [← Complex.coe_smul, inner_smul_right, mul_div_assoc])

private theorem gaugePairingL_apply (ψ ζ : positiveHalfSpinors o ρ) :
    gaugePairingL o ρ ψ ζ = (⟪I • (ψ : W), (ζ : W)⟫_ℂ).re / 4 := by
  rw [gaugePairingL, LinearMap.toContinuousBilinearMap_apply, LinearMap.mk₂_apply]

variable (hkl : 2 + 2 = finrank ℝ V)

variable (o) in
/-- The constant-coefficient part `φ ↦ F' + ⋆F'`, `F' = -alt(φ)`, of the curvature row, applied to
the derivative `φ` of a connection form, with the curvature read as a two-vector. -/
private def curvatureSymbolL : (V →L[ℝ] V [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] ⋀[ℝ]^2 V :=
  haveI : FiniteDimensional ℝ (V [⋀^Fin 2]→L[ℝ] ℝ) := (alternatingFormEquiv V 2).finiteDimensional
  (LinearMap.toContinuousLinearMap ((LinearMap.id + (o.hodgeStar hkl).toLinearMap) ∘ₗ
    (alternatingFormEquiv V 2).symm.toLinearMap)).comp
    (-ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ V ℝ)

private theorem curvatureSymbolL_apply (φ : V →L[ℝ] V [⋀^Fin 1]→L[ℝ] ℝ) :
    curvatureSymbolL o hkl φ =
      (alternatingFormEquiv V 2).symm (-ContinuousAlternatingMap.alternatizeUncurryFin φ) +
        o.hodgeStar hkl
          ((alternatingFormEquiv V 2).symm (-ContinuousAlternatingMap.alternatizeUncurryFin φ)) :=
  (rfl)

end Operators

/-! ### The three rows through their constant-coefficient parts -/

section Rows

attribute [local instance] finiteDimensional_of_finrank_four

variable [Fact (finrank ℝ V = 4)] {e} {h : ℝ} {b b' : V → V [⋀^Fin 1]→L[ℝ] ℝ}
  {ψ ζ : V → positiveHalfSpinors o ρ} {y : V}

/-- The gauge row at `(h² b', ζ)` is `h² div b' + Re⟪i ψ, ζ⟫ / 4`. -/
private theorem flatDeformationGauge_sq_smul_eq (hb' : DifferentiableAt ℝ b' y) :
    flatDeformationGauge e (h ^ 2 • b') ψ ζ y =
      h ^ 2 * divergenceL e (fderiv ℝ b' y) + gaugePairingL o ρ (ψ y) (ζ y) := by
  have hd : DifferentiableAt ℝ (h ^ 2 • b') y := hb'.const_smul (h ^ 2)
  rw [flatDeformationGauge_def, divergenceL_apply, gaugePairingL_apply, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [fderiv_continuousAlternatingMap_apply_const_apply hd, fderiv_const_smul hb' (h ^ 2)]
  simp

variable (hkl : 2 + 2 = finrank ℝ V)

/-- The curvature row at `(h² b', ζ)` is `h² (F' + ⋆F') + q'(ψ, ζ) / 2`, `F' = -db'`. -/
private theorem flatDeformationCurvature_sq_smul_eq :
    flatDeformationCurvature o ρ hkl (h ^ 2 • b') ψ ζ y =
      h ^ 2 • curvatureSymbolL o hkl (fderiv ℝ b' y) +
        (2⁻¹ : ℝ) • quadraticTwoFormPolarL o ρ hkl (ψ y) (ζ y) := by
  rw [flatDeformationCurvature_def, extDeriv_smul, curvatureSymbolL_apply,
    quadraticTwoFormPolarL_apply, ← smul_neg, map_smul, map_smul, smul_add]
  -- `extDeriv b' y` is `alternatizeUncurryFin (fderiv ℝ b' y)` by definition.
  rfl

variable (e) in
/-- The flat Dirac operator of a spinor field `ζ` for the connection `b` is the constant-symbol
Dirac operator of `ζ` plus the Clifford multiplication `i c(b) ζ`. -/
private theorem flatDirac_eq_diracSymbolL_add (b : V → V [⋀^Fin 1]→L[ℝ] ℝ)
    (ζ : V → positiveHalfSpinors o ρ) (y : V) :
    flatDirac ρ b (fun y' ↦ (ζ y' : W)) y =
      diracSymbolL ρ e (fderiv ℝ (fun y' ↦ (ζ y' : W)) y) + cliffordMulL o ρ (b y) (ζ y) := by
  have h0 : flatDirac ρ b (fun y' ↦ (ζ y' : W)) y =
      flatDirac ρ (0 + b) (fun y' ↦ (ζ y' : W)) y := by rw [zero_add]
  rw [h0, flatDirac_add_connection, flatDirac_const_eq_cliffordMulL]
  congr 1
  rw [flatDirac_eq_sum ρ e, diracSymbolL_apply]
  simp

/-- The Dirac row at `(b', ζ)`, weighted by `h`, is `h D₀ ζ + i c(h b) ζ + i c(b') (h ψ)`, with
`D₀` the constant-symbol Dirac operator. -/
private theorem smul_flatDeformationDirac_eq :
    (h : ℂ) • flatDeformationDirac e b b' ψ ζ y =
      h • diracSymbolL ρ e (fderiv ℝ (fun y' ↦ (ζ y' : W)) y) +
        cliffordMulL o ρ ((h • b) y) (ζ y) + (cliffordMulL o ρ).flip ((h • ψ) y) (b' y) := by
  rw [flatDeformationDirac_eq_flatDirac_add_flatDirac ρ, flatDirac_eq_diracSymbolL_add e,
    flatDirac_const_eq_cliffordMulL, Complex.coe_smul]
  simp [smul_add]

end Rows

/-! ### The rows in the semiclassical norms -/

section Semiclassical

attribute [local instance] finiteDimensional_of_finrank_four

variable [Fact (finrank ℝ V = 4)] [MeasurableSpace V] [BorelSpace V] {k : ℕ} {h M : ℝ}
  {b b' : V → V [⋀^Fin 1]→L[ℝ] ℝ} {ψ ζ : V → positiveHalfSpinors o ρ}

omit [FiniteDimensional ℂ W] in
/-- A spinor field read in `W` has the regularity and at most the semiclassical norm of the
field. -/
private theorem semiclassicalSobolevNorm_coe_le (hζ : ContDiff ℝ k ζ)
    (hζm : ∀ i ≤ k, MemLp (iteratedFDeriv ℝ i ζ) 2) (hh : 0 ≤ h) :
    ContDiff ℝ k (fun y ↦ (ζ y : W)) ∧ (∀ i ≤ k, MemLp (iteratedFDeriv ℝ i fun y ↦ (ζ y : W)) 2) ∧
      semiclassicalSobolevNorm k h (fun y ↦ (ζ y : W)) ≤ semiclassicalSobolevNorm k h ζ := by
  set S := (positiveHalfSpinors o ρ).subtypeL.restrictScalars ℝ
  obtain ⟨hm, hle⟩ := semiclassicalSobolevNorm_clm_comp_le S hζ hζm hh
  have hS : ‖S‖ ≤ 1 :=
    (ContinuousLinearMap.norm_restrictScalars _).trans_le (Submodule.norm_subtypeL_le _)
  exact ⟨S.contDiff.comp hζ, hm, hle.trans (mul_le_of_le_one_left
    (semiclassicalSobolevNorm_nonneg k hh ζ) hS)⟩

omit [Fact (finrank ℝ V = 4)] [MeasurableSpace V] [BorelSpace V] in
/-- The `h`-weighted derivatives of `h • g` are bounded by `h` times those of `g`. -/
private theorem pow_mul_norm_iteratedFDeriv_smul_le {T : Type*} [NormedAddCommGroup T]
    [NormedSpace ℝ T] {g : V → T} (hh : 0 ≤ h) {M' : ℝ}
    (hM : ∀ i ≤ k, ∀ x, h ^ i * (h * ‖iteratedFDeriv ℝ i g x‖) ≤ M') :
    ∀ i ≤ k, ∀ x, h ^ i * ‖iteratedFDeriv ℝ i (fun y ↦ h • g y) x‖ ≤ M' := fun i hi x ↦ by
  rw [iteratedFDeriv_fun_const_smul_apply, norm_smul, Real.norm_of_nonneg hh]
  exact hM i hi x

omit [Fact (finrank ℝ V = 4)] in
/-- `TauCeti.semiclassicalSobolevNorm_clm_comp_fderiv_le` with its constant `‖T‖` hidden, for
operators `T` whose norm instance is not found by instance search. -/
private theorem exists_mul_semiclassicalSobolevNorm_clm_comp_fderiv_le {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ V] (T : (V →L[ℝ] F) →L[ℝ] G) (k : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ h : ℝ, 0 ≤ h → ∀ f : V → F, ContDiff ℝ (k + 1) f →
      (∀ i ≤ k + 1, MemLp (iteratedFDeriv ℝ i f) 2) →
      ContDiff ℝ k (fun y ↦ T (fderiv ℝ f y)) ∧
      (∀ i ≤ k, MemLp (iteratedFDeriv ℝ i fun y ↦ T (fderiv ℝ f y)) 2) ∧
        h * semiclassicalSobolevNorm k h (fun y ↦ T (fderiv ℝ f y)) ≤
          C * semiclassicalSobolevNorm (k + 1) h f :=
  ⟨max ‖T‖ 0, le_max_right _ _, fun _ hh f hf hfm ↦
    have hT := semiclassicalSobolevNorm_clm_comp_fderiv_le T hf hfm hh
    ⟨T.contDiff.comp (hf.fderiv_right le_rfl), hT.1, hT.2.trans (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (semiclassicalSobolevNorm_nonneg _ hh f))⟩⟩

omit [Fact (finrank ℝ V = 4)] in
/-- `TauCeti.semiclassicalSobolevNorm_clm_apply_apply_le_of_le_left` with its constant hidden, for
bilinear maps `L` whose norm instance is not found by instance search. -/
private theorem exists_semiclassicalSobolevNorm_clm_apply_apply_le {F' F G : Type*}
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ V]
    (L : F' →L[ℝ] F →L[ℝ] G) (k : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ h M : ℝ, 0 < h → ∀ (g : V → F') (f : V → F), ContDiff ℝ k g →
      ContDiff ℝ k f → (∀ i ≤ k, MemLp (iteratedFDeriv ℝ i f) 2) →
      (∀ i ≤ k, ∀ x, h ^ i * ‖iteratedFDeriv ℝ i g x‖ ≤ M) →
      ContDiff ℝ k (fun y ↦ L (g y) (f y)) ∧
      (∀ i ≤ k, MemLp (iteratedFDeriv ℝ i fun y ↦ L (g y) (f y)) 2) ∧
        semiclassicalSobolevNorm k h (fun y ↦ L (g y) (f y)) ≤
          C * M * semiclassicalSobolevNorm k h f := by
  refine ⟨(k + 1) * 2 ^ k * max ‖L‖ 0, by positivity, fun h M hh g f hg hf hfm hM ↦ ?_⟩
  have hM0 := nonneg_of_forall_pow_mul_norm_iteratedFDeriv_le hM 0
  obtain ⟨hm, hle⟩ := semiclassicalSobolevNorm_clm_apply_apply_le_of_le_left L hg hf hfm hh hM
  refine ⟨(L.contDiff.comp hg).clm_apply hf, hm, hle.trans ?_⟩
  have := semiclassicalSobolevNorm_nonneg k hh.le f
  have : ‖L‖ * M ≤ max ‖L‖ 0 * M := mul_le_mul_of_nonneg_right (le_max_left _ _) hM0
  calc (k + 1) * 2 ^ k * (‖L‖ * M) * semiclassicalSobolevNorm k h f
      ≤ (k + 1) * 2 ^ k * (max ‖L‖ 0 * M) * semiclassicalSobolevNorm k h f := by gcongr
    _ = _ := by ring

omit [Fact (finrank ℝ V = 4)] in
/-- Adding `h²` times a term `D` with `h ‖D‖_{k,h} ≤ A` to a term `P` with `‖P‖_{k,h} ≤ B`. -/
private theorem semiclassicalSobolevNorm_sq_smul_add_le {T : Type*} [NormedAddCommGroup T]
    [NormedSpace ℝ T] [FiniteDimensional ℝ V] {D P : V → T} {A B : ℝ} (hh : 0 ≤ h)
    (hDc : ContDiff ℝ k D) (hDm : ∀ i ≤ k, MemLp (iteratedFDeriv ℝ i D) 2)
    (hD : h * semiclassicalSobolevNorm k h D ≤ A) (hPc : ContDiff ℝ k P)
    (hPm : ∀ i ≤ k, MemLp (iteratedFDeriv ℝ i P) 2) (hP : semiclassicalSobolevNorm k h P ≤ B) :
    ContDiff ℝ k (h ^ 2 • D + P) ∧ (∀ i ≤ k, MemLp (iteratedFDeriv ℝ i (h ^ 2 • D + P)) 2) ∧
      semiclassicalSobolevNorm k h (h ^ 2 • D + P) ≤ h * A + B := by
  have hDc' : ContDiff ℝ k (h ^ 2 • D) := hDc.const_smul _
  have hDm' : ∀ i ≤ k, MemLp (iteratedFDeriv ℝ i (h ^ 2 • D)) 2 :=
    fun i hi ↦ (hDm i hi).iteratedFDeriv_const_smul _
  refine ⟨hDc'.add hPc, fun i hi ↦ ContDiff.memLp_iteratedFDeriv_add (by exact_mod_cast hi) hDc'
    hPc (hDm' i hi) (hPm i hi), (semiclassicalSobolevNorm_add_le hDc' hPc hDm' hh).trans
    (add_le_add ?_ hP)⟩
  rw [semiclassicalSobolevNorm_const_smul, abs_of_nonneg (sq_nonneg h), sq, mul_assoc]
  exact mul_le_mul_of_nonneg_left hD hh

omit [Fact (finrank ℝ V = 4)] in
/-- Adding two terms with semiclassical bounds `A` and `B`. -/
private theorem semiclassicalSobolevNorm_add_le_of_le {T : Type*} [NormedAddCommGroup T]
    [NormedSpace ℝ T] [FiniteDimensional ℝ V] {f g : V → T} {A B : ℝ} (hh : 0 ≤ h)
    (hf : ContDiff ℝ k f) (hfm : ∀ i ≤ k, MemLp (iteratedFDeriv ℝ i f) 2)
    (hfle : semiclassicalSobolevNorm k h f ≤ A) (hg : ContDiff ℝ k g)
    (hgm : ∀ i ≤ k, MemLp (iteratedFDeriv ℝ i g) 2) (hgle : semiclassicalSobolevNorm k h g ≤ B) :
    ContDiff ℝ k (f + g) ∧ (∀ i ≤ k, MemLp (iteratedFDeriv ℝ i (f + g)) 2) ∧
      semiclassicalSobolevNorm k h (f + g) ≤ A + B :=
  ⟨hf.add hg, fun i hi ↦ ContDiff.memLp_iteratedFDeriv_add (by exact_mod_cast hi) hf hg (hfm i hi)
    (hgm i hi), (semiclassicalSobolevNorm_add_le hf hg hfm hh).trans (add_le_add hfle hgle)⟩

variable (o ρ) in
/-- **The gauge row in the semiclassical norms**: `‖d₀*(h² b', ζ)‖_{k,h} ≤
C (h ‖b'‖_{k+1,h} + ‖ζ‖_{k+1,h})` when `ψ` has semiclassical `Cᵏ` bounds. -/
private theorem exists_semiclassicalSobolevNorm_flatDeformationGauge_le (k : ℕ) (M : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → ∀ (b' : V → V [⋀^Fin 1]→L[ℝ] ℝ)
      (ψ ζ : V → positiveHalfSpinors o ρ), ContDiff ℝ k ψ →
      (∀ i ≤ k, ∀ x, h ^ i * ‖iteratedFDeriv ℝ i ψ x‖ ≤ M) →
      ContDiff ℝ (k + 1) b' → ContDiff ℝ (k + 1) ζ →
      (∀ i ≤ k + 1, MemLp (iteratedFDeriv ℝ i b') 2) →
      (∀ i ≤ k + 1, MemLp (iteratedFDeriv ℝ i ζ) 2) →
      ContDiff ℝ k (fun y ↦ flatDeformationGauge e (h ^ 2 • b') ψ ζ y) ∧
      (∀ i ≤ k, MemLp (iteratedFDeriv ℝ i fun y ↦ flatDeformationGauge e (h ^ 2 • b') ψ ζ y) 2) ∧
        semiclassicalSobolevNorm k h (fun y ↦ flatDeformationGauge e (h ^ 2 • b') ψ ζ y) ≤
          C * (h * semiclassicalSobolevNorm (k + 1) h b' +
            semiclassicalSobolevNorm (k + 1) h ζ) := by
  obtain ⟨C₁, hC₁, hD⟩ :=
    exists_mul_semiclassicalSobolevNorm_clm_comp_fderiv_le (V := V) (divergenceL e) k
  obtain ⟨C₂, hC₂, hP⟩ :=
    exists_semiclassicalSobolevNorm_clm_apply_apply_le (V := V) (gaugePairingL o ρ) k
  refine ⟨C₁ + C₂ * |M|, by positivity, fun h hh b' ψ ζ hψ hψM hb' hζ hb'm hζm ↦ ?_⟩
  have hM := nonneg_of_forall_pow_mul_norm_iteratedFDeriv_le hψM 0
  obtain ⟨hDc, hDm, hDle⟩ := hD h hh.le b' hb' hb'm
  obtain ⟨hPc, hPm, hPle⟩ := hP h M hh ψ ζ hψ (hζ.of_le le_self_add)
    (fun i hi ↦ hζm i (by omega)) hψM
  have hfun : (fun y ↦ flatDeformationGauge e (h ^ 2 • b') ψ ζ y) =
      (h ^ 2 • fun y ↦ divergenceL e (fderiv ℝ b' y)) + fun y ↦ gaugePairingL o ρ (ψ y) (ζ y) :=
    funext fun y ↦ flatDeformationGauge_sq_smul_eq ((hb'.differentiable (by simp)) y)
  rw [hfun]
  obtain ⟨h₁, h₂, h₃⟩ := semiclassicalSobolevNorm_sq_smul_add_le hh.le hDc hDm hDle hPc hPm hPle
  refine ⟨h₁, h₂, h₃.trans ?_⟩
  have hζle := semiclassicalSobolevNorm_le_semiclassicalSobolevNorm_of_le k.le_succ hh.le ζ
  have hb'0 := semiclassicalSobolevNorm_nonneg (k + 1) hh.le b'
  have hζ0 := semiclassicalSobolevNorm_nonneg (k + 1) hh.le ζ
  rw [abs_of_nonneg hM]
  nlinarith [mul_le_mul_of_nonneg_left hζle (mul_nonneg hC₂ hM), mul_nonneg hC₁ hζ0,
    mul_nonneg (mul_nonneg hC₂ hM) (mul_nonneg hh.le hb'0)]

variable (hkl : 2 + 2 = finrank ℝ V)

variable (o ρ) in
/-- **The curvature row in the semiclassical norms**: `‖F'_ψ(h² b', ζ)‖_{k,h} ≤
C (h ‖b'‖_{k+1,h} + ‖ζ‖_{k+1,h})` when `ψ` has semiclassical `Cᵏ` bounds. -/
private theorem exists_semiclassicalSobolevNorm_flatDeformationCurvature_le (k : ℕ) (M : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → ∀ (b' : V → V [⋀^Fin 1]→L[ℝ] ℝ)
      (ψ ζ : V → positiveHalfSpinors o ρ), ContDiff ℝ k ψ →
      (∀ i ≤ k, ∀ x, h ^ i * ‖iteratedFDeriv ℝ i ψ x‖ ≤ M) →
      ContDiff ℝ (k + 1) b' → ContDiff ℝ (k + 1) ζ →
      (∀ i ≤ k + 1, MemLp (iteratedFDeriv ℝ i b') 2) →
      (∀ i ≤ k + 1, MemLp (iteratedFDeriv ℝ i ζ) 2) →
      ContDiff ℝ k (fun y ↦ flatDeformationCurvature o ρ hkl (h ^ 2 • b') ψ ζ y) ∧
      (∀ i ≤ k, MemLp
        (iteratedFDeriv ℝ i fun y ↦ flatDeformationCurvature o ρ hkl (h ^ 2 • b') ψ ζ y) 2) ∧
        semiclassicalSobolevNorm k h
            (fun y ↦ flatDeformationCurvature o ρ hkl (h ^ 2 • b') ψ ζ y) ≤
          C * (h * semiclassicalSobolevNorm (k + 1) h b' +
            semiclassicalSobolevNorm (k + 1) h ζ) := by
  obtain ⟨C₁, hC₁, hD⟩ :=
    exists_mul_semiclassicalSobolevNorm_clm_comp_fderiv_le (V := V) (curvatureSymbolL o hkl) k
  obtain ⟨C₂, hC₂, hP⟩ := exists_semiclassicalSobolevNorm_clm_apply_apply_le (V := V)
    ((2⁻¹ : ℝ) • quadraticTwoFormPolarL o ρ hkl) k
  refine ⟨C₁ + C₂ * |M|, by positivity, fun h hh b' ψ ζ hψ hψM hb' hζ hb'm hζm ↦ ?_⟩
  have hM := nonneg_of_forall_pow_mul_norm_iteratedFDeriv_le hψM 0
  obtain ⟨hDc, hDm, hDle⟩ := hD h hh.le b' hb' hb'm
  obtain ⟨hPc, hPm, hPle⟩ := hP h M hh ψ ζ hψ (hζ.of_le le_self_add)
    (fun i hi ↦ hζm i (by omega)) hψM
  have hfun : (fun y ↦ flatDeformationCurvature o ρ hkl (h ^ 2 • b') ψ ζ y) =
      (h ^ 2 • fun y ↦ curvatureSymbolL o hkl (fderiv ℝ b' y)) +
        fun y ↦ ((2⁻¹ : ℝ) • quadraticTwoFormPolarL o ρ hkl) (ψ y) (ζ y) :=
    funext fun y ↦ by simp [flatDeformationCurvature_sq_smul_eq]
  rw [hfun]
  obtain ⟨h₁, h₂, h₃⟩ := semiclassicalSobolevNorm_sq_smul_add_le hh.le hDc hDm hDle hPc hPm hPle
  refine ⟨h₁, h₂, h₃.trans ?_⟩
  have hζle := semiclassicalSobolevNorm_le_semiclassicalSobolevNorm_of_le k.le_succ hh.le ζ
  have hb'0 := semiclassicalSobolevNorm_nonneg (k + 1) hh.le b'
  have hζ0 := semiclassicalSobolevNorm_nonneg (k + 1) hh.le ζ
  rw [abs_of_nonneg hM]
  nlinarith [mul_le_mul_of_nonneg_left hζle (mul_nonneg hC₂ hM), mul_nonneg hC₁ hζ0,
    mul_nonneg (mul_nonneg hC₂ hM) (mul_nonneg hh.le hb'0)]

variable (o ρ) in
/-- **The Dirac row in the semiclassical norms**: `‖h D'_{(b, ψ)}(b', ζ)‖_{k,h} ≤
C (h ‖b'‖_{k+1,h} + ‖ζ‖_{k+1,h})` when `h b` and `ψ` have semiclassical `Cᵏ` bounds. -/
private theorem exists_semiclassicalSobolevNorm_smul_flatDeformationDirac_le (k : ℕ) (M : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → ∀ (b b' : V → V [⋀^Fin 1]→L[ℝ] ℝ)
      (ψ ζ : V → positiveHalfSpinors o ρ), ContDiff ℝ k b → ContDiff ℝ k ψ →
      (∀ i ≤ k, ∀ x, h ^ (i + 1) * ‖iteratedFDeriv ℝ i b x‖ ≤ M) →
      (∀ i ≤ k, ∀ x, h ^ i * ‖iteratedFDeriv ℝ i ψ x‖ ≤ M) →
      ContDiff ℝ (k + 1) b' → ContDiff ℝ (k + 1) ζ →
      (∀ i ≤ k + 1, MemLp (iteratedFDeriv ℝ i b') 2) →
      (∀ i ≤ k + 1, MemLp (iteratedFDeriv ℝ i ζ) 2) →
      ContDiff ℝ k (fun y ↦ (h : ℂ) • flatDeformationDirac e b b' ψ ζ y) ∧
      (∀ i ≤ k, MemLp (iteratedFDeriv ℝ i fun y ↦ (h : ℂ) • flatDeformationDirac e b b' ψ ζ y)
        2) ∧
        semiclassicalSobolevNorm k h (fun y ↦ (h : ℂ) • flatDeformationDirac e b b' ψ ζ y) ≤
          C * (h * semiclassicalSobolevNorm (k + 1) h b' +
            semiclassicalSobolevNorm (k + 1) h ζ) := by
  obtain ⟨C₁, hC₁, hD⟩ :=
    exists_mul_semiclassicalSobolevNorm_clm_comp_fderiv_le (V := V) (diracSymbolL ρ e) k
  obtain ⟨C₂, hC₂, hB⟩ :=
    exists_semiclassicalSobolevNorm_clm_apply_apply_le (V := V) (cliffordMulL o ρ) k
  obtain ⟨C₃, hC₃, hC⟩ :=
    exists_semiclassicalSobolevNorm_clm_apply_apply_le (V := V) (cliffordMulL o ρ).flip k
  refine ⟨C₁ + C₂ * |M| + C₃ * |M|, by positivity,
    fun h hh b b' ψ ζ hb hψ hbM hψM hb' hζ hb'm hζm ↦ ?_⟩
  have hM := nonneg_of_forall_pow_mul_norm_iteratedFDeriv_le hψM 0
  have hk : (k : WithTop ℕ∞) ≤ k + 1 := le_self_add
  have hζle : semiclassicalSobolevNorm k h ζ ≤ semiclassicalSobolevNorm (k + 1) h ζ :=
    semiclassicalSobolevNorm_le_semiclassicalSobolevNorm_of_le k.le_succ hh.le ζ
  have hb'le : semiclassicalSobolevNorm k h b' ≤ semiclassicalSobolevNorm (k + 1) h b' :=
    semiclassicalSobolevNorm_le_semiclassicalSobolevNorm_of_le k.le_succ hh.le b'
  -- The term `h D₀ ζ`.
  obtain ⟨hζc, hζcm, hζcle⟩ := semiclassicalSobolevNorm_coe_le hζ hζm hh.le
  obtain ⟨hDc, hDm, hDle⟩ := hD h hh.le _ hζc hζcm
  have hD' : semiclassicalSobolevNorm k h
      (h • fun y ↦ diracSymbolL ρ e (fderiv ℝ (fun y' ↦ (ζ y' : W)) y)) ≤
        C₁ * semiclassicalSobolevNorm (k + 1) h ζ := by
    rw [semiclassicalSobolevNorm_const_smul, abs_of_pos hh]
    exact hDle.trans (mul_le_mul_of_nonneg_left hζcle hC₁)
  -- The term `i c(h b) ζ`.
  obtain ⟨hBc, hBm, hBle⟩ := hB h M hh (h • b) ζ (hb.const_smul h) (hζ.of_le hk)
    (fun i hi ↦ hζm i (by omega)) (pow_mul_norm_iteratedFDeriv_smul_le hh.le fun i hi x ↦ by
      rw [← mul_assoc, ← pow_succ]
      exact hbM i hi x)
  -- The term `i c(b') (h ψ)`.
  obtain ⟨hCc, hCm, hCle⟩ := hC h (h * M) hh (h • ψ) b' (hψ.const_smul h) (hb'.of_le hk)
    (fun i hi ↦ hb'm i (by omega)) (pow_mul_norm_iteratedFDeriv_smul_le hh.le fun i hi x ↦ by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hψM i hi x) hh.le)
  have hC' : C₃ * (h * M) * semiclassicalSobolevNorm k h b' ≤
      C₃ * M * (h * semiclassicalSobolevNorm (k + 1) h b') := by
    nlinarith [mul_le_mul_of_nonneg_left hb'le (mul_nonneg (mul_nonneg hC₃ hM) hh.le)]
  obtain ⟨s₁, s₂, s₃⟩ := semiclassicalSobolevNorm_add_le_of_le hh.le (hDc.const_smul h)
    (fun i hi ↦ (hDm i hi).iteratedFDeriv_const_smul h) hD' hBc hBm
    (hBle.trans (mul_le_mul_of_nonneg_left hζle (mul_nonneg hC₂ hM)))
  obtain ⟨t₁, t₂, t₃⟩ := semiclassicalSobolevNorm_add_le_of_le hh.le s₁ s₂ s₃ hCc hCm
    (hCle.trans hC')
  rw [funext fun y ↦ smul_flatDeformationDirac_eq (e := e) (h := h) (b := b) (b' := b') (ψ := ψ)
    (ζ := ζ) (y := y)]
  refine ⟨t₁, t₂, t₃.trans ?_⟩
  have hb'0 := semiclassicalSobolevNorm_nonneg (k + 1) hh.le b'
  have hζ0 := semiclassicalSobolevNorm_nonneg (k + 1) hh.le ζ
  rw [abs_of_nonneg hM]
  nlinarith [mul_nonneg hC₁ (mul_nonneg hh.le hb'0),
    mul_nonneg (mul_nonneg hC₂ hM) (mul_nonneg hh.le hb'0), mul_nonneg (mul_nonneg hC₃ hM) hζ0]

omit [Fact (finrank ℝ V = 4)] in
/-- Assembling three components into a field with values in `A × B × C`. -/
private theorem exists_semiclassicalSobolevNorm_prodMk_le {A B C : Type*} [NormedAddCommGroup A]
    [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C]
    [NormedSpace ℝ C] [FiniteDimensional ℝ V] (k : ℕ) :
    ∃ K, 0 ≤ K ∧ ∀ h : ℝ, 0 ≤ h → ∀ (f : V → A) (g : V → B) (u : V → C), ContDiff ℝ k f →
      ContDiff ℝ k g → ContDiff ℝ k u → (∀ i ≤ k, MemLp (iteratedFDeriv ℝ i f) 2) →
      (∀ i ≤ k, MemLp (iteratedFDeriv ℝ i g) 2) → (∀ i ≤ k, MemLp (iteratedFDeriv ℝ i u) 2) →
      ContDiff ℝ k (fun y ↦ (f y, g y, u y)) ∧
      (∀ i ≤ k, MemLp (iteratedFDeriv ℝ i fun y ↦ (f y, g y, u y)) 2) ∧
        semiclassicalSobolevNorm k h (fun y ↦ (f y, g y, u y)) ≤
          K * (semiclassicalSobolevNorm k h f + semiclassicalSobolevNorm k h g +
            semiclassicalSobolevNorm k h u) := by
  set J₁ := ContinuousLinearMap.inl ℝ A (B × C)
  set J₂ := (ContinuousLinearMap.inr ℝ A (B × C)).comp (ContinuousLinearMap.inl ℝ B C)
  set J₃ := (ContinuousLinearMap.inr ℝ A (B × C)).comp (ContinuousLinearMap.inr ℝ B C)
  refine ⟨‖J₁‖ + ‖J₂‖ + ‖J₃‖, by positivity, fun h hh f g u hf hg hu hfm hgm hum ↦ ?_⟩
  have hfun : (fun y ↦ (f y, g y, u y)) = (J₁ ∘ f + J₂ ∘ g) + J₃ ∘ u := by
    funext y
    simp [J₁, J₂, J₃]
  obtain ⟨h₁m, h₁⟩ := semiclassicalSobolevNorm_clm_comp_le J₁ hf hfm hh
  obtain ⟨h₂m, h₂⟩ := semiclassicalSobolevNorm_clm_comp_le J₂ hg hgm hh
  obtain ⟨h₃m, h₃⟩ := semiclassicalSobolevNorm_clm_comp_le J₃ hu hum hh
  have h₁c := J₁.contDiff.comp hf
  have h₂c := J₂.contDiff.comp hg
  have h₃c := J₃.contDiff.comp hu
  have h₁₂m : ∀ i ≤ k, MemLp (iteratedFDeriv ℝ i (J₁ ∘ f + J₂ ∘ g)) 2 := fun i hi ↦
    ContDiff.memLp_iteratedFDeriv_add (by exact_mod_cast hi) h₁c h₂c (h₁m i hi) (h₂m i hi)
  rw [hfun]
  refine ⟨(h₁c.add h₂c).add h₃c, fun i hi ↦ ContDiff.memLp_iteratedFDeriv_add
    (by exact_mod_cast hi) (h₁c.add h₂c) h₃c (h₁₂m i hi) (h₃m i hi), ?_⟩
  refine ((semiclassicalSobolevNorm_add_le (h₁c.add h₂c) h₃c h₁₂m hh).trans
    (add_le_add_left (semiclassicalSobolevNorm_add_le h₁c h₂c h₁m hh) _)).trans ?_
  have := semiclassicalSobolevNorm_nonneg k hh f
  have := semiclassicalSobolevNorm_nonneg k hh g
  have := semiclassicalSobolevNorm_nonneg k hh u
  have := norm_nonneg J₁
  have := norm_nonneg J₂
  have := norm_nonneg J₃
  nlinarith

variable (o ρ) in
/-- **The linear part of the physical section in the semiclassical norms**: the three rows of the
normal model, at `(h² b', ζ)` for the gauge and curvature rows and weighted by `h` for the Dirac
row, have semiclassical norm at most `C (h ‖b'‖_{k+1,h} + ‖ζ‖_{k+1,h})`. -/
private theorem exists_semiclassicalSobolevNorm_flatDeformation_le (k : ℕ) (M : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → ∀ (b b' : V → V [⋀^Fin 1]→L[ℝ] ℝ)
      (ψ ζ : V → positiveHalfSpinors o ρ), ContDiff ℝ k b → ContDiff ℝ k ψ →
      (∀ i ≤ k, ∀ x, h ^ (i + 1) * ‖iteratedFDeriv ℝ i b x‖ ≤ M) →
      (∀ i ≤ k, ∀ x, h ^ i * ‖iteratedFDeriv ℝ i ψ x‖ ≤ M) →
      ContDiff ℝ (k + 1) b' → ContDiff ℝ (k + 1) ζ →
      (∀ i ≤ k + 1, MemLp (iteratedFDeriv ℝ i b') 2) →
      (∀ i ≤ k + 1, MemLp (iteratedFDeriv ℝ i ζ) 2) →
      ContDiff ℝ k (fun y ↦ (flatDeformationGauge e (h ^ 2 • b') ψ ζ y,
        flatDeformationCurvature o ρ hkl (h ^ 2 • b') ψ ζ y,
        (h : ℂ) • flatDeformationDirac e b b' ψ ζ y)) ∧
      (∀ i ≤ k, MemLp (iteratedFDeriv ℝ i fun y ↦ (flatDeformationGauge e (h ^ 2 • b') ψ ζ y,
        flatDeformationCurvature o ρ hkl (h ^ 2 • b') ψ ζ y,
        (h : ℂ) • flatDeformationDirac e b b' ψ ζ y)) 2) ∧
        semiclassicalSobolevNorm k h (fun y ↦ (flatDeformationGauge e (h ^ 2 • b') ψ ζ y,
            flatDeformationCurvature o ρ hkl (h ^ 2 • b') ψ ζ y,
            (h : ℂ) • flatDeformationDirac e b b' ψ ζ y)) ≤
          C * (h * semiclassicalSobolevNorm (k + 1) h b' +
            semiclassicalSobolevNorm (k + 1) h ζ) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_semiclassicalSobolevNorm_flatDeformationGauge_le o ρ e k M
  obtain ⟨C₂, hC₂, h₂⟩ := exists_semiclassicalSobolevNorm_flatDeformationCurvature_le o ρ hkl k M
  obtain ⟨C₃, hC₃, h₃⟩ := exists_semiclassicalSobolevNorm_smul_flatDeformationDirac_le o ρ e k M
  obtain ⟨K, hK, hJ⟩ :=
    exists_semiclassicalSobolevNorm_prodMk_le (V := V) (A := ℝ) (B := ⋀[ℝ]^2 V) (C := W) k
  refine ⟨K * (C₁ + C₂ + C₃), by positivity,
    fun h hh b b' ψ ζ hb hψ hbM hψM hb' hζ hb'm hζm ↦ ?_⟩
  obtain ⟨g₁, g₂, g₃⟩ := h₁ h hh b' ψ ζ hψ hψM hb' hζ hb'm hζm
  obtain ⟨c₁, c₂, c₃⟩ := h₂ h hh b' ψ ζ hψ hψM hb' hζ hb'm hζm
  obtain ⟨d₁, d₂, d₃⟩ := h₃ h hh b b' ψ ζ hb hψ hbM hψM hb' hζ hb'm hζm
  obtain ⟨t₁, t₂, t₃⟩ := hJ h hh.le _ _ _ g₁ c₁ d₁ g₂ c₂ d₂
  refine ⟨t₁, t₂, t₃.trans ?_⟩
  have := semiclassicalSobolevNorm_nonneg (k + 1) hh.le b'
  have := semiclassicalSobolevNorm_nonneg (k + 1) hh.le ζ
  have : 0 ≤ h * semiclassicalSobolevNorm (k + 1) h b' + semiclassicalSobolevNorm (k + 1) h ζ := by
    positivity
  calc K * (semiclassicalSobolevNorm k h (fun y ↦ flatDeformationGauge e (h ^ 2 • b') ψ ζ y) +
        semiclassicalSobolevNorm k h
          (fun y ↦ flatDeformationCurvature o ρ hkl (h ^ 2 • b') ψ ζ y) +
        semiclassicalSobolevNorm k h (fun y ↦ (h : ℂ) • flatDeformationDirac e b b' ψ ζ y))
      ≤ K * (C₁ * (h * semiclassicalSobolevNorm (k + 1) h b' +
            semiclassicalSobolevNorm (k + 1) h ζ) +
          C₂ * (h * semiclassicalSobolevNorm (k + 1) h b' +
            semiclassicalSobolevNorm (k + 1) h ζ) +
          C₃ * (h * semiclassicalSobolevNorm (k + 1) h b' +
            semiclassicalSobolevNorm (k + 1) h ζ)) := by gcongr
    _ = _ := by ring

end Semiclassical

/-! ### The rescaled norms -/

section Rescaled

attribute [local instance] finiteDimensional_of_finrank_four

variable [Fact (finrank ℝ V = 4)] [MeasurableSpace V] [BorelSpace V]
  (hkl : 2 + 2 = finrank ℝ V)

omit [FiniteDimensional ℂ W] in
/-- `h² (h ‖b'‖_{k+1,h} + ‖ζ‖_{k+1,h}) ≤ 3 √(k + 2) ‖(b', ζ)‖_(E_(r,k+1))`. -/
private theorem sq_mul_add_le_sqrt_rescaledFieldNormSq (k : ℕ) {h : ℝ} (hh : 0 < h)
    (b' : V → V [⋀^Fin 1]→L[ℝ] ℝ) (ζ : V → positiveHalfSpinors o ρ) :
    h ^ 2 * (h * semiclassicalSobolevNorm (k + 1) h b' + semiclassicalSobolevNorm (k + 1) h ζ) ≤
      3 * √((k + 1 : ℕ) + 1) * √(rescaledFieldNormSq (k + 1) h b' ζ) := by
  obtain ⟨h₁, h₂⟩ := sq_mul_semiclassicalSobolevNorm_le_sqrt_rescaledFieldNormSq (k + 1) hh b' ζ
  linarith

variable (o ρ) in
/-- **The linear estimate of the flat normal model in the rescaled norms.** Let `h > 0` be the
length scale, and let the reference pair `(b, ψ)` vary on the scale `h` to order `k`:
`h^(i+1) ‖Dⁱ b‖ ≤ M` and `hⁱ ‖Dⁱ ψ‖ ≤ M` for `i ≤ k`. For increments `(b', ζ)` of class
`Cᵏ⁺¹` with square-integrable derivatives through order `k + 1`, the linear part of Taubes's
physical section at scale `h` (`TauCeti.SeibergWitten.flatPhysicalSection_eq_add`), formed by the
gauge and curvature rows of the normal model at `(h² b', ζ)` and `h` times its Dirac row at
`(b', ζ)`, has square-integrable derivatives through order `k`, and

`‖(d₀*(h² b', ζ), F'_ψ(h² b', ζ), h D'_{(b, ψ)}(b', ζ))‖_(F_(r,k)) ≤ C ‖(b', ζ)‖_(E_(r,k+1))`,

with `C` depending on `k` and `M` but not on `h`, the reference pair or the increments. -/
theorem exists_sqrt_rescaledTargetNormSq_flatDeformation_le (k : ℕ) (M : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → ∀ (b b' : V → V [⋀^Fin 1]→L[ℝ] ℝ)
      (ψ ζ : V → positiveHalfSpinors o ρ), ContDiff ℝ k b → ContDiff ℝ k ψ →
      (∀ i ≤ k, ∀ x, h ^ (i + 1) * ‖iteratedFDeriv ℝ i b x‖ ≤ M) →
      (∀ i ≤ k, ∀ x, h ^ i * ‖iteratedFDeriv ℝ i ψ x‖ ≤ M) →
      ContDiff ℝ (k + 1) b' → ContDiff ℝ (k + 1) ζ →
      (∀ i ≤ k + 1, MemLp (iteratedFDeriv ℝ i b') 2) →
      (∀ i ≤ k + 1, MemLp (iteratedFDeriv ℝ i ζ) 2) →
      (∀ i ≤ k, MemLp (iteratedFDeriv ℝ i fun y ↦ (flatDeformationGauge e (h ^ 2 • b') ψ ζ y,
        flatDeformationCurvature o ρ hkl (h ^ 2 • b') ψ ζ y,
        (h : ℂ) • flatDeformationDirac e b b' ψ ζ y)) 2) ∧
        √(rescaledTargetNormSq (k + 1) h fun y ↦ (flatDeformationGauge e (h ^ 2 • b') ψ ζ y,
            flatDeformationCurvature o ρ hkl (h ^ 2 • b') ψ ζ y,
            (h : ℂ) • flatDeformationDirac e b b' ψ ζ y)) ≤
          C * √(rescaledFieldNormSq (k + 1) h b' ζ) := by
  obtain ⟨C₀, hC₀, hL⟩ := exists_semiclassicalSobolevNorm_flatDeformation_le o ρ e hkl k M
  refine ⟨C₀ * (3 * √((k + 1 : ℕ) + 1)), by positivity,
    fun h hh b b' ψ ζ hb hψ hbM hψM hb' hζ hb'm hζm ↦ ?_⟩
  obtain ⟨-, hm, hle⟩ := hL h hh b b' ψ ζ hb hψ hbM hψM hb' hζ hb'm hζm
  refine ⟨hm, (sqrt_rescaledTargetNormSq_succ_le_sq_mul k hh _).trans ?_⟩
  calc h ^ 2 * semiclassicalSobolevNorm k h _
      ≤ h ^ 2 * (C₀ * (h * semiclassicalSobolevNorm (k + 1) h b' +
          semiclassicalSobolevNorm (k + 1) h ζ)) := by gcongr
    _ = C₀ * (h ^ 2 * (h * semiclassicalSobolevNorm (k + 1) h b' +
          semiclassicalSobolevNorm (k + 1) h ζ)) := by ring
    _ ≤ C₀ * (3 * √((k + 1 : ℕ) + 1) * √(rescaledFieldNormSq (k + 1) h b' ζ)) :=
        mul_le_mul_of_nonneg_left (sq_mul_add_le_sqrt_rescaledFieldNormSq k hh b' ζ) hC₀
    _ = _ := by ring

omit [MeasurableSpace V] [BorelSpace V] in
/-- The change `S(b', ζ) - S(0, 0)` of the physical section, row by row: the linear part plus the
quadratic remainders `q(ζ) / 2 = q'(ζ, ζ) / 4` and `h i c(b') ζ = i c(h b') ζ`. -/
private theorem flatPhysicalSection_sub_flatPhysicalSection_zero_zero {h : ℝ} {ω η : ⋀[ℝ]^2 V}
    {b b' : V → V [⋀^Fin 1]→L[ℝ] ℝ} {χ ζ : V → positiveHalfSpinors o ρ} {y : V} (hh : h ≠ 0)
    (hb : DifferentiableAt ℝ b y) (hb' : DifferentiableAt ℝ b' y)
    (hχ : DifferentiableAt ℝ (fun y' ↦ (χ y' : W)) y)
    (hζ : DifferentiableAt ℝ (fun y' ↦ (ζ y' : W)) y) :
    flatPhysicalSection o ρ e hkl h ω η b χ b' ζ y -
        flatPhysicalSection o ρ e hkl h ω η b χ 0 0 y =
      (flatDeformationGauge e (h ^ 2 • b') χ ζ y,
        flatDeformationCurvature o ρ hkl (h ^ 2 • b') χ ζ y +
          ((4⁻¹ : ℝ) • quadraticTwoFormPolarL o ρ hkl) (ζ y) (ζ y),
        (h : ℂ) • flatDeformationDirac e b b' χ ζ y + cliffordMulL o ρ ((h • b') y) (ζ y)) := by
  rw [flatPhysicalSection_eq_add hkl hh hb hb' hχ hζ, add_assoc, add_sub_cancel_left]
  refine Prod.ext (add_zero _) (Prod.ext ?_ ?_)
  · simp only [Prod.snd_add, Prod.fst_add, FunLike.coe_smul, Pi.smul_apply,
      quadraticTwoFormPolarL_apply, quadraticTwoFormPolar_self, Submodule.coe_smul, smul_smul]
    norm_num
  · simp only [Prod.snd_add]
    rw [flatDirac_const_eq_cliffordMulL, Pi.smul_apply, map_smul, smul_apply]
    simp only [Complex.coe_smul]

variable (o ρ) in
/-- **The quadratic remainders in the semiclassical norms**: with
`P = h ‖b'‖_{k+1,h} + ‖ζ‖_{k+1,h}`, the remainders `q'(ζ, ζ) / 4` and `i c(h b') ζ` of the physical
section have semiclassical norm at most `C P²`. -/
private theorem exists_semiclassicalSobolevNorm_quadraticRemainder_le {k : ℕ} (hk : 2 < k) :
    ∃ C, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → ∀ (b' : V → V [⋀^Fin 1]→L[ℝ] ℝ)
      (ζ : V → positiveHalfSpinors o ρ), ContDiff ℝ (k + 1) b' → ContDiff ℝ (k + 1) ζ →
      (∀ i ≤ k + 1, MemLp (iteratedFDeriv ℝ i b') 2) →
      (∀ i ≤ k + 1, MemLp (iteratedFDeriv ℝ i ζ) 2) →
      (ContDiff ℝ k (fun y ↦ ((4⁻¹ : ℝ) • quadraticTwoFormPolarL o ρ hkl) (ζ y) (ζ y)) ∧
        (∀ i ≤ k, MemLp (iteratedFDeriv ℝ i fun y ↦
          ((4⁻¹ : ℝ) • quadraticTwoFormPolarL o ρ hkl) (ζ y) (ζ y)) 2) ∧
        semiclassicalSobolevNorm k h
            (fun y ↦ ((4⁻¹ : ℝ) • quadraticTwoFormPolarL o ρ hkl) (ζ y) (ζ y)) ≤
          C * (h * semiclassicalSobolevNorm (k + 1) h b' +
            semiclassicalSobolevNorm (k + 1) h ζ) ^ 2) ∧
      (ContDiff ℝ k (fun y ↦ cliffordMulL o ρ ((h • b') y) (ζ y)) ∧
        (∀ i ≤ k, MemLp (iteratedFDeriv ℝ i fun y ↦ cliffordMulL o ρ ((h • b') y) (ζ y)) 2) ∧
        semiclassicalSobolevNorm k h (fun y ↦ cliffordMulL o ρ ((h • b') y) (ζ y)) ≤
          C * (h * semiclassicalSobolevNorm (k + 1) h b' +
            semiclassicalSobolevNorm (k + 1) h ζ) ^ 2) := by
  have hk' : finrank ℝ V < 2 * k := by rw [Fact.out (p := finrank ℝ V = 4)]; omega
  obtain ⟨Cq, hCq, hq⟩ :=
    exists_semiclassicalSobolevNorm_apply_apply_le hk' ((4⁻¹ : ℝ) • quadraticTwoFormPolarL o ρ hkl)
  obtain ⟨Cc, hCc, hc⟩ := exists_semiclassicalSobolevNorm_apply_apply_le hk' (cliffordMulL o ρ)
  refine ⟨Cq + Cc, by positivity, fun h hh b' ζ hb' hζ hb'm hζm ↦ ?_⟩
  have hk1 : (k : WithTop ℕ∞) ≤ k + 1 := le_self_add
  have hζ' := hζ.of_le hk1
  have hζm' : ∀ i ≤ k, MemLp (iteratedFDeriv ℝ i ζ) 2 := fun i hi ↦ hζm i (by omega)
  have hhb' := (hb'.of_le hk1).const_smul h
  obtain ⟨q₂, q₃⟩ := hq h hh ζ ζ hζ' hζ' hζm' hζm'
  obtain ⟨n₂, n₃⟩ := hc h hh (h • b') ζ hhb' hζ'
    (fun i hi ↦ (hb'm i (by omega)).iteratedFDeriv_const_smul h) hζm'
  -- With `X = h ‖b'‖_{k+1,h}` and `Z = ‖ζ‖_{k+1,h}`, both products are at most `(X + Z)²`.
  set X := h * semiclassicalSobolevNorm (k + 1) h b'
  set Z := semiclassicalSobolevNorm (k + 1) h ζ
  have hX : 0 ≤ X := mul_nonneg hh.le (semiclassicalSobolevNorm_nonneg _ hh.le _)
  have hZ : 0 ≤ Z := semiclassicalSobolevNorm_nonneg _ hh.le _
  have hζk : semiclassicalSobolevNorm k h ζ ≤ Z :=
    semiclassicalSobolevNorm_le_semiclassicalSobolevNorm_of_le k.le_succ hh.le ζ
  have hb'k : semiclassicalSobolevNorm k h (h • b') ≤ X := by
    rw [semiclassicalSobolevNorm_const_smul, abs_of_pos hh]
    exact mul_le_mul_of_nonneg_left
      (semiclassicalSobolevNorm_le_semiclassicalSobolevNorm_of_le k.le_succ hh.le b') hh.le
  have hζ0 := semiclassicalSobolevNorm_nonneg k hh.le ζ
  have hζζ := (mul_le_mul hζk hζk hζ0 hZ).trans (by nlinarith : Z * Z ≤ (X + Z) ^ 2)
  have hbζ := (mul_le_mul hb'k hζk hζ0 hX).trans (by nlinarith : X * Z ≤ (X + Z) ^ 2)
  have hP := sq_nonneg (X + Z)
  refine ⟨⟨((4⁻¹ : ℝ) • quadraticTwoFormPolarL o ρ hkl).isBoundedBilinearMap.contDiff.comp
    (hζ'.prodMk hζ'), q₂, q₃.trans ?_⟩, ⟨(cliffordMulL o ρ).isBoundedBilinearMap.contDiff.comp
    (hhb'.prodMk hζ'), n₂, n₃.trans ?_⟩⟩
  · nlinarith [mul_le_mul_of_nonneg_left hζζ hCq, mul_nonneg hCc hP]
  · nlinarith [mul_le_mul_of_nonneg_left hbζ hCc, mul_nonneg hCq hP]

variable (o ρ) in
/-- **The physical section in the semiclassical norms**: with `P = h ‖b'‖_{k+1,h} + ‖ζ‖_{k+1,h}`,
`‖S(b', ζ) - S(0, 0)‖_{k,h} ≤ C P + C P²`. -/
private theorem exists_semiclassicalSobolevNorm_flatPhysicalSection_sub_le {k : ℕ} (hk : 2 < k)
    (M : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → ∀ (ω η : ⋀[ℝ]^2 V) (b b' : V → V [⋀^Fin 1]→L[ℝ] ℝ)
      (χ ζ : V → positiveHalfSpinors o ρ), ContDiff ℝ k b → ContDiff ℝ k χ →
      (∀ i ≤ k, ∀ x, h ^ (i + 1) * ‖iteratedFDeriv ℝ i b x‖ ≤ M) →
      (∀ i ≤ k, ∀ x, h ^ i * ‖iteratedFDeriv ℝ i χ x‖ ≤ M) →
      ContDiff ℝ (k + 1) b' → ContDiff ℝ (k + 1) ζ →
      (∀ i ≤ k + 1, MemLp (iteratedFDeriv ℝ i b') 2) →
      (∀ i ≤ k + 1, MemLp (iteratedFDeriv ℝ i ζ) 2) →
      (∀ i ≤ k, MemLp (iteratedFDeriv ℝ i fun y ↦
        flatPhysicalSection o ρ e hkl h ω η b χ b' ζ y -
          flatPhysicalSection o ρ e hkl h ω η b χ 0 0 y) 2) ∧
        semiclassicalSobolevNorm k h (fun y ↦ flatPhysicalSection o ρ e hkl h ω η b χ b' ζ y -
            flatPhysicalSection o ρ e hkl h ω η b χ 0 0 y) ≤
          C * (h * semiclassicalSobolevNorm (k + 1) h b' + semiclassicalSobolevNorm (k + 1) h ζ) +
            C * (h * semiclassicalSobolevNorm (k + 1) h b' +
              semiclassicalSobolevNorm (k + 1) h ζ) ^ 2 := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_semiclassicalSobolevNorm_flatDeformationGauge_le o ρ e k M
  obtain ⟨C₂, hC₂, h₂⟩ := exists_semiclassicalSobolevNorm_flatDeformationCurvature_le o ρ hkl k M
  obtain ⟨C₃, hC₃, h₃⟩ := exists_semiclassicalSobolevNorm_smul_flatDeformationDirac_le o ρ e k M
  obtain ⟨Cr, hCr, hr⟩ := exists_semiclassicalSobolevNorm_quadraticRemainder_le o ρ hkl hk
  obtain ⟨K, hK, hJ⟩ :=
    exists_semiclassicalSobolevNorm_prodMk_le (V := V) (A := ℝ) (B := ⋀[ℝ]^2 V) (C := W) k
  refine ⟨K * (C₁ + C₂ + C₃ + 2 * Cr), by positivity,
    fun h hh ω η b b' χ ζ hb hχ hbM hχM hb' hζ hb'm hζm ↦ ?_⟩
  -- The rows of the linear part, each with its quadratic remainder.
  obtain ⟨g₁, g₂, g₃⟩ := h₁ h hh b' χ ζ hχ hχM hb' hζ hb'm hζm
  obtain ⟨c₁, c₂, c₃⟩ := h₂ h hh b' χ ζ hχ hχM hb' hζ hb'm hζm
  obtain ⟨d₁, d₂, d₃⟩ := h₃ h hh b b' χ ζ hb hχ hbM hχM hb' hζ hb'm hζm
  obtain ⟨⟨q₁, q₂, q₃⟩, ⟨n₁, n₂, n₃⟩⟩ := hr h hh b' ζ hb' hζ hb'm hζm
  obtain ⟨u₁, u₂, u₃⟩ := semiclassicalSobolevNorm_add_le_of_le hh.le c₁ c₂ c₃ q₁ q₂ q₃
  obtain ⟨v₁, v₂, v₃⟩ := semiclassicalSobolevNorm_add_le_of_le hh.le d₁ d₂ d₃ n₁ n₂ n₃
  obtain ⟨-, t₂, t₃⟩ := hJ h hh.le _ _ _ g₁ u₁ v₁ g₂ u₂ v₂
  have hcoe {ξ : V → positiveHalfSpinors o ρ} {n : WithTop ℕ∞} (hξ : ContDiff ℝ n ξ)
      (hn : n ≠ 0) : Differentiable ℝ (fun y ↦ (ξ y : W)) :=
    (((positiveHalfSpinors o ρ).subtypeL.restrictScalars ℝ).contDiff.comp hξ).differentiable hn
  rw [funext fun y ↦ flatPhysicalSection_sub_flatPhysicalSection_zero_zero e hkl hh.ne'
    ((hb.differentiable (by positivity)) y) ((hb'.differentiable (by simp)) y)
    (hcoe hχ (by positivity) y) (hcoe hζ (by simp) y)]
  refine ⟨t₂, t₃.trans ?_⟩
  have hP : 0 ≤ h * semiclassicalSobolevNorm (k + 1) h b' + semiclassicalSobolevNorm (k + 1) h ζ :=
    add_nonneg (mul_nonneg hh.le (semiclassicalSobolevNorm_nonneg _ hh.le _))
      (semiclassicalSobolevNorm_nonneg _ hh.le _)
  nlinarith [mul_nonneg hK (mul_nonneg hC₁ hP), mul_nonneg hK (mul_nonneg hC₂ hP),
    mul_nonneg hK (mul_nonneg hC₃ hP), mul_nonneg hK (mul_nonneg hCr (sq_nonneg (h *
      semiclassicalSobolevNorm (k + 1) h b' + semiclassicalSobolevNorm (k + 1) h ζ))),
    mul_nonneg hK (mul_nonneg (add_nonneg (add_nonneg hC₁ hC₂) hC₃) (sq_nonneg (h *
      semiclassicalSobolevNorm (k + 1) h b' + semiclassicalSobolevNorm (k + 1) h ζ))),
    mul_nonneg hK (mul_nonneg hCr hP)]

variable (o ρ) in
/-- **The physical section maps the rescaled domain to the rescaled target.** Let `k ≥ 3`, let
`h > 0` be the length scale `(2r)^(-1/2)`, and let the approximate solution `(b, χ)` vary on the
scale `h` to order `k`: `h^(i+1) ‖Dⁱ b‖ ≤ M` and `hⁱ ‖Dⁱ χ‖ ≤ M` for `i ≤ k`. For increments
`(b', ζ)` of class `Cᵏ⁺¹` with square-integrable derivatives through order `k + 1`, the change
`S(b', ζ) - S(0, 0)` of Taubes's physical section (`TauCeti.SeibergWitten.flatPhysicalSection`)
has square-integrable derivatives through order `k`, and

`‖S(b', ζ) - S(0, 0)‖_(F_(r,k)) ≤ C ‖(b', ζ)‖_(E_(r,k+1)) + (C / h²) ‖(b', ζ)‖_(E_(r,k+1))²`,

with `C` depending on `k` and `M` but not on `h`, the approximate solution, the Kähler form, the
forcing or the increments. The first term bounds the linear part
(`TauCeti.SeibergWitten.exists_sqrt_rescaledTargetNormSq_flatDeformation_le`), the second the
quadratic remainders `q(ζ) / 2` and `i c(h b') ζ`, through the algebra estimate of the
semiclassical norms; the factor `h⁻²` is the volume factor of the four-space. So the section
sends the increments of finite norm `E_(r,k+1)` to fields of finite norm `F_(r,k)` as soon as its
value `S(0, 0)` at the approximate solution has finite norm. -/
theorem exists_sqrt_rescaledTargetNormSq_flatPhysicalSection_sub_le {k : ℕ} (hk : 2 < k)
    (M : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → ∀ (ω η : ⋀[ℝ]^2 V) (b b' : V → V [⋀^Fin 1]→L[ℝ] ℝ)
      (χ ζ : V → positiveHalfSpinors o ρ), ContDiff ℝ k b → ContDiff ℝ k χ →
      (∀ i ≤ k, ∀ x, h ^ (i + 1) * ‖iteratedFDeriv ℝ i b x‖ ≤ M) →
      (∀ i ≤ k, ∀ x, h ^ i * ‖iteratedFDeriv ℝ i χ x‖ ≤ M) →
      ContDiff ℝ (k + 1) b' → ContDiff ℝ (k + 1) ζ →
      (∀ i ≤ k + 1, MemLp (iteratedFDeriv ℝ i b') 2) →
      (∀ i ≤ k + 1, MemLp (iteratedFDeriv ℝ i ζ) 2) →
      (∀ i ≤ k, MemLp (iteratedFDeriv ℝ i fun y ↦
        flatPhysicalSection o ρ e hkl h ω η b χ b' ζ y -
          flatPhysicalSection o ρ e hkl h ω η b χ 0 0 y) 2) ∧
        √(rescaledTargetNormSq (k + 1) h fun y ↦
            flatPhysicalSection o ρ e hkl h ω η b χ b' ζ y -
              flatPhysicalSection o ρ e hkl h ω η b χ 0 0 y) ≤
          C * √(rescaledFieldNormSq (k + 1) h b' ζ) +
            C / h ^ 2 * rescaledFieldNormSq (k + 1) h b' ζ := by
  obtain ⟨C₀, hC₀, hS⟩ := exists_semiclassicalSobolevNorm_flatPhysicalSection_sub_le o ρ e hkl hk M
  set c := 3 * √((k + 1 : ℕ) + 1)
  have : 0 ≤ c := by positivity
  refine ⟨C₀ * c + C₀ * c ^ 2, by positivity,
    fun h hh ω η b b' χ ζ hb hχ hbM hχM hb' hζ hb'm hζm ↦ ?_⟩
  obtain ⟨hm, hle⟩ := hS h hh ω η b b' χ ζ hb hχ hbM hχM hb' hζ hb'm hζm
  refine ⟨hm, (sqrt_rescaledTargetNormSq_succ_le_sq_mul k hh _).trans ?_⟩
  -- With `P = h ‖b'‖_{k+1,h} + ‖ζ‖_{k+1,h}` and `E = ‖(b', ζ)‖_(E_(r,k+1))`: `h² P ≤ c √E`.
  set P := h * semiclassicalSobolevNorm (k + 1) h b' + semiclassicalSobolevNorm (k + 1) h ζ
  set E := rescaledFieldNormSq (k + 1) h b' ζ
  have hP : 0 ≤ P := add_nonneg (mul_nonneg hh.le (semiclassicalSobolevNorm_nonneg _ hh.le _))
    (semiclassicalSobolevNorm_nonneg _ hh.le _)
  have hPE : h ^ 2 * P ≤ c * √E := sq_mul_add_le_sqrt_rescaledFieldNormSq k hh b' ζ
  have hE : √E ^ 2 = E := Real.sq_sqrt (rescaledFieldNormSq_nonneg _ _ _ _)
  have hh2 : 0 < h ^ 2 := by positivity
  have hsq : h ^ 2 * P ^ 2 ≤ c ^ 2 * E / h ^ 2 := by
    rw [le_div_iff₀ hh2, ← hE]
    nlinarith [mul_le_mul hPE hPE (by positivity) (by positivity)]
  calc h ^ 2 * semiclassicalSobolevNorm k h _
      ≤ h ^ 2 * (C₀ * P + C₀ * P ^ 2) := mul_le_mul_of_nonneg_left hle hh2.le
    _ = C₀ * (h ^ 2 * P) + C₀ * (h ^ 2 * P ^ 2) := by ring
    _ ≤ C₀ * (c * √E) + C₀ * (c ^ 2 * E / h ^ 2) := by gcongr
    _ ≤ (C₀ * c + C₀ * c ^ 2) * √E + (C₀ * c + C₀ * c ^ 2) / h ^ 2 * E := by
        have := Real.sqrt_nonneg E
        have := rescaledFieldNormSq_nonneg (k + 1) h b' ζ
        have h₁ : C₀ * c ^ 2 * √E ≥ 0 := by positivity
        have h₂ : C₀ * c / h ^ 2 * E ≥ 0 := by positivity
        have h₃ : C₀ * (c ^ 2 * E / h ^ 2) = C₀ * c ^ 2 / h ^ 2 * E := by ring
        nlinarith [h₁, h₂, h₃, show (C₀ * c + C₀ * c ^ 2) / h ^ 2 * E =
          C₀ * c / h ^ 2 * E + C₀ * c ^ 2 / h ^ 2 * E by ring]

end Rescaled

end TauCeti.SeibergWitten
