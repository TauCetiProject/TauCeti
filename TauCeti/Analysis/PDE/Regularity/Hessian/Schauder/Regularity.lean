/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Hessian.Schauder.LowerOrder
import TauCeti.Analysis.Calculus.IteratedGradient.Multilinear
import TauCeti.Analysis.Holder.MeanValue
import TauCeti.Analysis.PDE.Ellipticity.PosDef
import TauCeti.Analysis.PDE.Ellipticity.Regularity
import TauCeti.Analysis.PDE.Regularity.Hessian.Schauder.StrongSolution
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Topology.MetricSpace.Holder

/-!
# Hölder regularity of the Hessian of `C²` solutions

Let `0 < α < 1` and let `L u = ∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu + b · ∇u + c u` be a non-divergence-form operator on
an open set `U ⊆ ℝ^{n+1}` whose principal part is elliptic at every point of `U`,
`ξᵀ a(y) ξ > 0` for `ξ ≠ 0`, with neither symmetry nor a uniform ellipticity constant assumed.
This file proves that every `u` of class `C²` on `U` has a locally `α`-Hölder Hessian wherever the
coefficients `a`, `b`, `c` and `L u` are locally `α`-Hölder: if they are `α`-Hölder near a point
`x ∈ U`, then so is `D²u`. In the `TauCeti.PDE` namespace, this is
`exists_mem_nhds_holderOnWith_iteratedFDeriv_two_of_sum_smul_fderiv_fderiv` for the principal part
`∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu` and
`exists_mem_nhds_holderOnWith_iteratedFDeriv_two_of_sum_smul_fderiv_fderiv_add_fderiv_add_mul`
for the full operator. On a compact set the local bounds combine into one
(`IsCompact.exists_holderOnWith_of_forall_mem_nhds_inter`).

The scaled interior Schauder estimate (in the `TauCeti.PDE` namespace,
`exists_holderOnWith_iteratedFDeriv_two_closedBall_of_sum_smul_fderiv_fderiv_add_fderiv_add_mul`)
bounds the Hölder constant of `D²u` on `closedBall x₀ r`, and uses this file to obtain the
qualitative Hölder continuity of `D²u` on the smaller closed balls from its own hypotheses. So it
holds for every `C²` solution: the classical Schauder theory of Gilbarg–Trudinger, Theorem 6.2, as
opposed to an a priori estimate. The unscaled estimate
`exists_holderOnWith_iteratedFDeriv_two_of_sum_smul_fderiv_fderiv_add_fderiv_add_mul` still
assumes that `D²u` is Hölder on every compact subset of its domain.

## The argument

For the principal part, take a ball `B = B(x, R)` whose closure lies in `U` and on which `a` and
`∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu` are `α`-Hölder. The coefficient field `a` is continuous and elliptic on the compact
closure of `B`, hence uniformly elliptic there
(`TauCeti.PDE.exists_uniformlyEllipticOn_of_isCompact`). Since `u` is `C²` up to the boundary of
`B`, it lies in `W^{2,2}(B)`, with weak Hessian equal to its classical Hessian almost everywhere
(`TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact`,
`TauCeti.Wkp.iteratedGradient_ae_eq_of_contDiffOn`), so it is a strong solution of
`∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu = g` with `α`-Hölder datum `g`. The interior Schauder estimate for strong solutions
(`TauCeti.PDE.exists_holderOnWith_preciseRepresentative_iteratedGradient_of_sum_mul_inner_eq`), at
the exponent `β = α`, makes the precise representative of the weak Hessian `α`-Hölder on
`B(x, R / 2)`. The classical Hessian is continuous, so it is this precise representative at every
point of `B` (`TauCeti.MeasureTheory.preciseRepresentative_eq_of_continuousAt`).

For the full operator, `u` and `Du` have bounded derivatives on `B`, so they are `α`-Hölder on
`B(x, R / 2)` (`TauCeti.holderOnWith_thickening_of_norm_fderiv_le`), and with them the lower-order
part `b · ∇u + c u` (`TauCeti.PDE.holderOnWith_fderiv_apply_add_mul`). So
`∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu = L u - b · ∇u - c u` is `α`-Hölder near `x`, and the principal case applies.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorem 6.2 (the interior Schauder estimate) and Theorem 9.19 (regularity of strong solutions).
-/

public section

noncomputable section

open Metric Set Filter Topology MeasureTheory TopologicalSpace TauCeti.MeasureTheory
open scoped NNReal InnerProductSpace

namespace TauCeti.PDE

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-- **Local `C^{2,α}` regularity of `C²` solutions, principal part.** Let `0 < α < 1`, let
`U ⊆ ℝ^{n+1}` be open, and let `a` be a matrix-valued coefficient, elliptic at every point of `U`
in the sense that `ξᵀ a(y) ξ > 0` for `y ∈ U` and `ξ ≠ 0`; `a` need be neither symmetric nor
uniformly elliptic. Let `u` be `C²` on `U`. If the entries of `a` and `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu` are
`α`-Hölder on a neighbourhood of `x ∈ U`, then so is `D²u`. -/
theorem exists_mem_nhds_holderOnWith_iteratedFDeriv_two_of_sum_smul_fderiv_fderiv
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {U : Set E}
    {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {u : E → ℝ} (hU : IsOpen U)
    (hu : ContDiffOn ℝ 2 u U) (hpos : ∀ y ∈ U, ∀ ξ : E, ξ ≠ 0 → 0 < (a y).toQuadraticForm' ξ)
    {x : E} (hx : x ∈ U)
    (ha : ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0, ∀ i j, HolderOnWith K α (fun y => a y i j) T)
    (hf : ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0, HolderOnWith K α (fun y => ∑ i, ∑ j, a y i j •
      fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) T) :
    ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0, HolderOnWith K α (iteratedFDeriv ℝ 2 u) T := by
  obtain ⟨Ta, hTa, Ka, hKa⟩ := ha
  obtain ⟨Tf, hTf, Kf, hKf⟩ := hf
  -- A closed ball `B = closedBall x R` inside `U ∩ Ta ∩ Tf`; `a` is uniformly elliptic on it.
  obtain ⟨R, hR, hRT⟩ := nhds_basis_closedBall.mem_iff.1
    (inter_mem (hU.mem_nhds hx) (inter_mem hTa hTf))
  have hBU : closedBall x R ⊆ U := fun y hy => (hRT hy).1
  have hbil := holderOnWith_matrixBilinearForm_of_forall (L := fun _ _ => Ka)
    fun i j => (hKa i j).mono fun y hy => (hRT hy).2.1
  obtain ⟨lam, Lam, hell⟩ := exists_uniformlyEllipticOn_of_isCompact (isCompact_closedBall x R)
    (continuousOn_of_continuousOn_matrixBilinearForm (hbil.continuousOn hα))
    fun y hy => hpos y (hBU hy)
  -- `u` is a `W^{2,2}` function on `Ω = B(x, R)` whose weak Hessian is its classical Hessian.
  obtain ⟨Ω, hΩ⟩ : ∃ Ω : Opens E, (Ω : Set E) = ball x R := ⟨⟨_, isOpen_ball⟩, rfl⟩
  have hΩB : (Ω : Set E) ⊆ closedBall x R := hΩ ▸ ball_subset_closedBall
  obtain ⟨w, hw⟩ := Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact (mu := volume)
    (Omega := Ω) (p := 2) 2 hU hu (isCompact_closedBall x R) hΩB hBU
  have hG := Wkp.iteratedGradient_ae_eq_of_contDiffOn 1 w (hu.mono (hΩB.trans hBU)) hw
  -- The Schauder estimate for strong solutions on `S = B(x, R / 2)`, where `S_{R / 2} ⊆ Ω`.
  have hSΩ : thickening (R / 2) (ball x (R / 2)) ⊆ Ω :=
    (thickening_ball x _ _).trans (hΩ ▸ ball_subset_ball (by linarith))
  obtain ⟨C, -, hC⟩ :=
    exists_holderOnWith_preciseRepresentative_iteratedGradient_of_sum_mul_inner_eq (n := n) hα hα1
      le_rfl (lam := lam) (Lam := Lam)
      (M := (∑ _i : Fin (n + 1), ∑ _j : Fin (n + 1), Ka : ℝ≥0) * (R / 2) ^ (α : ℝ))
  have heq : ∀ᵐ y ∂(volume.restrict (thickening (R / 2) (ball x (R / 2)))),
      ∑ i, ∑ j, a y i j * ⟪Wkp.iteratedGradient 1 w y (EuclideanSpace.single i 1),
        EuclideanSpace.single j 1⟫_ℝ = ∑ i, ∑ j, a y i j •
          fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hSΩ hG] with y hy
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hy, smul_eq_mul, inner_iteratedGradientChain_one_apply]
  have hP := hC (u := w) (Ka := ∑ _i : Fin (n + 1), ∑ _j : Fin (n + 1), Ka)
    (hell.mono_set (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))))
    (by exact_mod_cast hbil.mono (hSΩ.trans hΩB)) (hKf.mono fun y hy => (hRT (hΩB (hSΩ hy))).2.2)
    le_rfl heq (by positivity) hSΩ
  -- The classical Hessian is the precise representative of the weak one at every point of `Ω`.
  have : IsFiniteMeasure (volume.restrict (Ω : Set E)) :=
    isFiniteMeasure_restrict.2 (hΩ ▸ measure_ball_lt_top.ne)
  have hchain : EqOn (preciseRepresentative volume (Wkp.iteratedGradient 1 w : E → E →L[ℝ] E))
      (iteratedGradientChain u 1) (ball x (R / 2)) := fun y hy => by
    have hyΩ : y ∈ (Ω : Set E) := hΩ ▸ ball_subset_ball (by linarith) hy
    exact preciseRepresentative_eq_of_continuousAt (Ω.isOpen.mem_nhds hyΩ)
      ⟨Ω, Ω.isOpen.mem_nhds hyΩ, (Lp.memLp _).integrable one_le_two⟩ hG
      (contDiffAt_iteratedGradientChain (m := 0)
        (hu.contDiffAt (hU.mem_nhds (hBU (hΩB hyΩ)))) 1 (by norm_num)).continuousAt
  refine ⟨ball x (R / 2), ball_mem_nhds x (by positivity), _,
    ((IteratedGradient.toContinuousMultilinearMapₗᵢ E 1).isometry.comp_holderOnWith
      (hP.congr hchain)).congr fun y _ => ?_⟩
  exact IteratedGradient.toContinuousMultilinearMapₗᵢ_iteratedGradientChain u 1 y

/-- **Local `C^{2,α}` regularity of `C²` solutions.** Let `0 < α < 1`, let `U ⊆ ℝ^{n+1}` be open,
and let `a` be a matrix-valued coefficient, elliptic at every point of `U` in the sense that
`ξᵀ a(y) ξ > 0` for `y ∈ U` and `ξ ≠ 0`; `a` need be neither symmetric nor uniformly elliptic. Put
`L u = ∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu + b · ∇u + c u`, and let `u` be `C²` on `U`. If the entries of `a`, the
drift `b`, the potential `c` and `L u` are `α`-Hölder on a neighbourhood of `x ∈ U`, then so is
`D²u`. -/
theorem
    exists_mem_nhds_holderOnWith_iteratedFDeriv_two_of_sum_smul_fderiv_fderiv_add_fderiv_add_mul
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {U : Set E}
    {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {b : E → E} {c u : E → ℝ} (hU : IsOpen U)
    (hu : ContDiffOn ℝ 2 u U) (hpos : ∀ y ∈ U, ∀ ξ : E, ξ ≠ 0 → 0 < (a y).toQuadraticForm' ξ)
    {x : E} (hx : x ∈ U)
    (ha : ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0, ∀ i j, HolderOnWith K α (fun y => a y i j) T)
    (hb : ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0, HolderOnWith K α b T)
    (hc : ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0, HolderOnWith K α c T)
    (hf : ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0, HolderOnWith K α (fun y => ∑ i, ∑ j, a y i j •
      fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        fderiv ℝ u y (b y) + c y * u y) T) :
    ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0, HolderOnWith K α (iteratedFDeriv ℝ 2 u) T := by
  obtain ⟨Tb, hTb, Lb, hLb⟩ := hb
  obtain ⟨Tc, hTc, Lc, hLc⟩ := hc
  obtain ⟨Tf, hTf, K, hK⟩ := hf
  -- A closed ball `B = closedBall x R` inside `U ∩ Tb ∩ Tc ∩ Tf`.
  obtain ⟨R, hR, hRT⟩ := nhds_basis_closedBall.mem_iff.1
    (inter_mem (hU.mem_nhds hx) (inter_mem hTb (inter_mem hTc hTf)))
  have hBU : closedBall x R ⊆ U := fun y hy => (hRT hy).1
  -- Bounds for `b`, `c`, `u`, `Du` and `D²u` on `B`, from continuity on the compact set `B`.
  have hbound {F : Type} [NormedAddCommGroup F] {g : E → F} {T : Set E} (hg : ContinuousOn g T)
      (hBT : closedBall x R ⊆ T) : ∃ M : ℝ≥0, ∀ y ∈ closedBall x R, ‖g y‖ ≤ M := by
    obtain ⟨M, hM⟩ := (isCompact_closedBall x R).exists_bound_of_continuousOn (hg.mono hBT)
    exact ⟨M.toNNReal, fun y hy => (hM y hy).trans (Real.le_coe_toNNReal M)⟩
  obtain ⟨Mb, hMb⟩ := hbound (hLb.continuousOn hα) fun y hy => (hRT hy).2.1
  obtain ⟨Mc, hMc⟩ := hbound (hLc.continuousOn hα) fun y hy => (hRT hy).2.2.1
  obtain ⟨N₀, hN₀⟩ := hbound hu.continuousOn hBU
  obtain ⟨N₁, hN₁⟩ := hbound (hu.continuousOn_fderiv_of_isOpen hU one_le_two) hBU
  obtain ⟨N₂, hN₂⟩ := hbound (ContinuousOn.continuousOn_iteratedFDeriv (k := 2) hu hU le_rfl) hBU
  -- `u` and `Du` are `α`-Hölder on `B(x, R / 2)`, and so is the lower-order part of `L u`.
  set δ : ℝ≥0 := ⟨R / 2, by positivity⟩
  have hδ : 0 < δ := by rw [← NNReal.coe_pos]; exact half_pos hR
  have h2δ : thickening (2 * (δ : ℝ)) {x} ⊆ ball x R := by
    rw [thickening_singleton]
    exact ball_subset_ball (le_of_eq (mul_div_cancel₀ R two_ne_zero))
  have hδB : thickening (δ : ℝ) {x} = ball x (R / 2) := thickening_singleton _ _
  have hHu := holderOnWith_thickening_of_norm_fderiv_le hδ hα1.le isOpen_ball h2δ
    ((hu.differentiableOn (by norm_num)).mono (ball_subset_closedBall.trans hBU))
    (fun y hy => hN₀ y (ball_subset_closedBall hy)) fun y hy => hN₁ y (ball_subset_closedBall hy)
  have hHDu := holderOnWith_thickening_of_norm_fderiv_le hδ hα1.le isOpen_ball h2δ
    (((hu.fderiv_of_isOpen hU (m := 1) (by norm_num)).differentiableOn (by norm_num)).mono
      (ball_subset_closedBall.trans hBU)) (fun y hy => hN₁ y (ball_subset_closedBall hy))
    fun y hy => by
      rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
      exact hN₂ y (ball_subset_closedBall hy)
  rw [hδB] at hHu hHDu
  have hB2 : ball x (R / 2) ⊆ closedBall x R :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  have hlow := holderOnWith_fderiv_apply_add_mul hHu hHDu
    (fun y hy => by simpa only [Real.norm_eq_abs] using hN₀ y (hB2 hy))
    (fun y hy => hN₁ y (hB2 hy)) (hLb.mono fun y hy => (hRT (hB2 hy)).2.1)
    (fun y hy => hMb y (hB2 hy)) (hLc.mono fun y hy => (hRT (hB2 hy)).2.2.1)
    fun y hy => by simpa only [Real.norm_eq_abs] using hMc y (hB2 hy)
  -- The principal part `L u - (b · ∇u + c u)` is `α`-Hölder on `B(x, R / 2)`.
  have hprin := (hK.mono fun y hy => (hRT (hB2 hy)).2.2.2).sub hlow
  simp only [Pi.sub_def, add_sub_add_right_eq_sub, add_sub_cancel_right] at hprin
  exact exists_mem_nhds_holderOnWith_iteratedFDeriv_two_of_sum_smul_fderiv_fderiv hα hα1 hU hu
    hpos hx ha ⟨_, ball_mem_nhds x (half_pos hR), _, hprin⟩

end TauCeti.PDE
