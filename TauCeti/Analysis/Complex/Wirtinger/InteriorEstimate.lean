/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Wirtinger.CalderonZygmund
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import TauCeti.Data.ENNReal.Inv
import TauCeti.Topology.Algebra.Module.Equiv.RestrictScalars

/-!
# Interior `Lᵖ` estimates for the Cauchy–Riemann operator

Let `1 < p < ∞`, let `U ⊆ ℂ` be open and let `K ⊆ U` be compact. There is a constant `C` such that

`‖Du‖_{Lᵖ(K)} ≤ C (‖\bar∂u‖_{Lᵖ(U)} + ‖u‖_{Lᵖ(U)})`

for every map `u : ℂ → F`, into a complex Hilbert space, that is smooth on `U`
(`TauCeti.exists_eLpNorm_fderiv_le_eLpNorm_conjWirtingerDeriv_add_eLpNorm`). Here `Du` is the real
derivative of `u` and `\bar∂u = (∂ₛu + I ∂ₜu) / 2` is its conjugate Wirtinger derivative
`TauCeti.conjWirtingerDeriv u z 1`. Since `‖u‖_{Lᵖ(K)} ≤ ‖u‖_{Lᵖ(U)}`, this bounds the whole
`W^{1,p}(K)` norm of `u`. It is the interior form of the Calderón–Zygmund inequality
`TauCeti.exists_eLpNorm_fderiv_le_eLpNorm_conjWirtingerDeriv_of_hasCompactSupport`, which needs
`u` to be compactly supported, and it is the basic interior estimate of elliptic regularity for
`J`-holomorphic curves: the derivative of a solution is controlled on compact subsets by the
equation and the solution itself.

The estimate is stable under perturbations of `\bar∂` by a small multiple of the derivative and an
arbitrary bounded multiple of the map
(`TauCeti.exists_eLpNorm_fderiv_le_of_norm_sub_conjWirtingerDeriv_le`): there is `δ > 0`,
depending only on `p` and `F`, such that if `‖g - \bar∂u‖ ≤ δ ‖Du‖ + M ‖u‖` pointwise on `U`, then
`‖Du‖_{Lᵖ(K)} ≤ C (‖g‖_{Lᵖ(U)} + ‖u‖_{Lᵖ(U)})`. Its main instance is the variable-coefficient
operator `(∂ₛu + J(z) ∂ₜu) / 2 + B(z) u` for a real-linear field `J` uniformly close to
multiplication by `I` and a bounded zeroth-order term `B`
(`TauCeti.exists_eLpNorm_fderiv_le_of_norm_sub_I_smul_le`). This is the form taken by the
Cauchy–Riemann operator `∂ₛ + J ∂ₜ` and by its linearization in local coordinates in which the
almost complex structure is close to the standard one. The `L²` estimate for perturbations of a
constant compatible complex structure on a real inner product space, which needs no
Calderón–Zygmund inequality, is in `TauCeti.Geometry.Symplectic.JHolomorphic.InteriorEstimate`.

For maps into a finite-dimensional complex normed space whose real structure is only compatible
with the complex one, the conjugate Wirtinger derivative is replaced by the complex-antilinear part
`ContinuousLinearMap.complexAntilinearPartL` of the real derivative, and the estimate with a bounded
zeroth-order term follows by transport along a complex-linear isomorphism with a Euclidean space
(`TauCeti.exists_eLpNorm_fderiv_le_of_norm_sub_complexAntilinearPartL_le`).

## The argument

Choose a smooth cutoff `χ` with values in `[0, 1]`, equal to one near `K` and compactly supported
in `U` (`IsCompact.exists_contDiff_cutoff`), and put `v = χ u`. Then `v` is smooth and compactly
supported, and `Dv = Du` on `K`. The Calderón–Zygmund inequality bounds `‖Dv‖_{Lᵖ}` by
`C₀ ‖\bar∂v‖_{Lᵖ}`, and the product rule gives `\bar∂v = χ \bar∂u + (\bar∂χ) u` with
`|\bar∂χ| ≤ ‖Dχ‖`. Under the perturbation hypothesis, `χ ‖Du‖ ≤ ‖Dv‖ + ‖Dχ‖ ‖u‖` turns the term
`δ χ ‖Du‖` into `δ ‖Dv‖` plus a multiple of `‖u‖`, and a choice with `C₀ δ ≤ 1 / 2` absorbs it
into the left-hand side, which is finite because `v` is smooth with compact support.

## Main results

* `TauCeti.exists_eLpNorm_fderiv_le_of_norm_sub_conjWirtingerDeriv_le`: the interior estimate for
  perturbations of `\bar∂`.
* `TauCeti.exists_eLpNorm_fderiv_le_eLpNorm_conjWirtingerDeriv_add_eLpNorm`: the interior estimate
  for `\bar∂` itself.
* `TauCeti.exists_eLpNorm_fderiv_le_of_norm_sub_I_smul_le`: the interior estimate for the
  variable-coefficient operator `(∂ₛu + J(z) ∂ₜu) / 2 + B(z) u`.
* `TauCeti.exists_eLpNorm_fderiv_le_of_norm_sub_complexAntilinearPartL_le`: the interior estimate
  for `\bar∂` plus a bounded zeroth-order term, for maps into a finite-dimensional complex normed
  space with any compatible real structure, such as the model fibre of a complex vector bundle.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Appendix B (the Calderón–Zygmund inequality and the
  interior elliptic estimates for the Cauchy–Riemann operator).
-/

public section

open scoped ENNReal NNReal ContDiff Topology
open MeasureTheory Complex Set Function Filter

namespace TauCeti

section Cutoff

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The pointwise form of the interior estimate: if `g` is within `δ ‖Du‖ + M ‖u‖` of `\bar∂u`,
then `\bar∂(χ u)` is bounded by `‖g‖ + δ ‖D(χ u)‖` plus a multiple of `‖u‖`, for a cutoff `χ`
with values in `[0, 1]` and `‖Dχ‖ ≤ L`. -/
private theorem norm_conjWirtingerDeriv_smul_le {χ : ℂ → ℝ} {u g : ℂ → F} {z : ℂ} {δ M L : ℝ}
    (hχ : DifferentiableAt ℝ χ z) (hu : DifferentiableAt ℝ u z) (hχ0 : 0 ≤ χ z) (hχ1 : χ z ≤ 1)
    (hL : ‖fderiv ℝ χ z‖ ≤ L) (hδ : 0 ≤ δ) (hM : 0 ≤ M)
    (hg : ‖g z - conjWirtingerDeriv u z 1‖ ≤ δ * ‖fderiv ℝ u z‖ + M * ‖u z‖) :
    ‖conjWirtingerDeriv (fun y ↦ χ y • u y) z 1‖ ≤
      ‖g z‖ + δ * ‖fderiv ℝ (fun y ↦ χ y • u y) z‖ + (δ * L + M + L) * ‖u z‖ := by
  have hcut := norm_conjWirtingerDeriv_smul_sub_smul_le hχ hu 1
  rw [norm_one, mul_one] at hcut
  -- `χ ‖Du‖ ≤ ‖D(χ u)‖ + ‖Dχ‖ ‖u‖`, read off the product rule for `D(χ u)`.
  have hDu : χ z * ‖fderiv ℝ u z‖ ≤
      ‖fderiv ℝ (fun y ↦ χ y • u y) z‖ + ‖fderiv ℝ χ z‖ * ‖u z‖ := by
    have hD := fderiv_fun_smul hχ hu
    have : χ z • fderiv ℝ u z =
        fderiv ℝ (fun y ↦ χ y • u y) z - (fderiv ℝ χ z).smulRight (u z) := by
      rw [hD, add_sub_cancel_right]
    calc χ z * ‖fderiv ℝ u z‖ = ‖χ z • fderiv ℝ u z‖ := by
          rw [norm_smul, Real.norm_of_nonneg hχ0]
      _ ≤ _ := by
          rw [this, ← ContinuousLinearMap.norm_smulRight_apply]
          exact norm_sub_le _ _
  have hdbar : ‖conjWirtingerDeriv u z 1‖ ≤ ‖g z‖ + (δ * ‖fderiv ℝ u z‖ + M * ‖u z‖) :=
    (norm_le_norm_add_norm_sub' _ (g z)).trans (by rw [norm_sub_rev]; gcongr)
  have hu0 := norm_nonneg (u z)
  calc ‖conjWirtingerDeriv (fun y ↦ χ y • u y) z 1‖
      ≤ ‖χ z • conjWirtingerDeriv u z 1‖ + ‖fderiv ℝ χ z‖ * ‖u z‖ :=
        (norm_le_norm_add_norm_sub' _ _).trans (by gcongr)
    _ = χ z * ‖conjWirtingerDeriv u z 1‖ + ‖fderiv ℝ χ z‖ * ‖u z‖ := by
        rw [norm_smul, Real.norm_of_nonneg hχ0]
    _ ≤ χ z * ‖g z‖ + δ * (χ z * ‖fderiv ℝ u z‖) + χ z * (M * ‖u z‖) + L * ‖u z‖ := by
        have := mul_le_mul_of_nonneg_left hdbar hχ0
        nlinarith [mul_le_mul_of_nonneg_right hL hu0]
    _ ≤ ‖g z‖ + δ * (‖fderiv ℝ (fun y ↦ χ y • u y) z‖ + L * ‖u z‖) + M * ‖u z‖ + L * ‖u z‖ := by
        have hgχ : χ z * ‖g z‖ ≤ ‖g z‖ := mul_le_of_le_one_left (norm_nonneg _) hχ1
        have hMχ : χ z * (M * ‖u z‖) ≤ M * ‖u z‖ :=
          mul_le_of_le_one_left (mul_nonneg hM hu0) hχ1
        have hDuL : χ z * ‖fderiv ℝ u z‖ ≤ ‖fderiv ℝ (fun y ↦ χ y • u y) z‖ + L * ‖u z‖ :=
          hDu.trans (by gcongr)
        gcongr
    _ = ‖g z‖ + δ * ‖fderiv ℝ (fun y ↦ χ y • u y) z‖ + (δ * L + M + L) * ‖u z‖ := by ring

/-- **The `Lᵖ` form of the cutoff estimate.** For a smooth cutoff `χ` with values in `[0, 1]`,
supported in `U` and with `‖Dχ‖ ≤ L`, and `g` within `δ ‖Du‖ + M ‖u‖` of `\bar∂u` on `U`,
`‖\bar∂(χ u)‖_{Lᵖ} ≤ ‖g‖_{Lᵖ(U)} + δ ‖D(χ u)‖_{Lᵖ} + (δ L + M + L) ‖u‖_{Lᵖ(U)}`. -/
private theorem eLpNorm_conjWirtingerDeriv_smul_le {χ : ℂ → ℝ} {u g : ℂ → F} {U : Set ℂ}
    {δ M L : ℝ≥0} {p : ℝ≥0∞} (hp : 1 ≤ p) (hU : IsOpen U) (hχ : ContDiff ℝ ∞ χ)
    (hχr : range χ ⊆ Icc 0 1) (hχU : tsupport χ ⊆ U) (hL : ∀ z, ‖fderiv ℝ χ z‖ ≤ L)
    (hu : ContDiffOn ℝ ∞ u U) (hgm : AEStronglyMeasurable g (volume.restrict U))
    (hg : ∀ z ∈ U, ‖g z - conjWirtingerDeriv u z 1‖ ≤ δ * ‖fderiv ℝ u z‖ + M * ‖u z‖) :
    eLpNorm (fun z ↦ conjWirtingerDeriv (fun y ↦ χ y • u y) z 1) p volume ≤
      eLpNorm g p (volume.restrict U) +
        δ * eLpNorm (fderiv ℝ fun y ↦ χ y • u y) p volume +
          (δ * L + M + L : ℝ≥0) * eLpNorm u p (volume.restrict U) := by
  set v : ℂ → F := fun y ↦ χ y • u y
  have hv : ContDiff ℝ ∞ v := hu.contDiff_smul_of_tsupport_subset hU hχ.contDiffOn hχU
  have hDv : Continuous (fderiv ℝ v) := hv.continuous_fderiv (by simp)
  have hdbar : Continuous fun z ↦ conjWirtingerDeriv v z 1 :=
    (hv.of_le (by simp)).continuous_conjWirtingerDeriv_apply 1
  -- Off `U`, the map `v` vanishes near the point, and so does `\bar∂ v`.
  have hsupp : (fun z ↦ conjWirtingerDeriv v z 1).support ⊆ U := by
    intro z hz
    by_contra hzU
    have hzv : z ∉ tsupport v := fun h ↦ hzU (hχU (tsupport_smul_subset_left χ u h))
    exact hz (by simp [conjWirtingerDeriv_of_notMem_tsupport hzv])
  rw [← eLpNorm_restrict_eq_of_support_subset hdbar.aestronglyMeasurable hsupp]
  have hpt : ∀ᵐ z ∂(volume.restrict U), ‖conjWirtingerDeriv v z 1‖ ≤
      ‖g z‖ + δ * ‖fderiv ℝ v z‖ + (δ * L + M + L : ℝ≥0) * ‖u z‖ := by
    refine ae_restrict_of_forall_mem hU.measurableSet fun z hz ↦ ?_
    have h := norm_conjWirtingerDeriv_smul_le (hχ.differentiable (by simp) z)
      ((hu.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hz)) (hχr ⟨z, rfl⟩).1
      (hχr ⟨z, rfl⟩).2 (hL z) δ.coe_nonneg M.coe_nonneg (hg z hz)
    simpa using h
  have hsplit : (fun z ↦ ‖g z‖ + δ * ‖fderiv ℝ v z‖ + (δ * L + M + L : ℝ≥0) * ‖u z‖) =
      (fun z ↦ ‖g z‖) + ((δ : ℝ) • fun z ↦ ‖fderiv ℝ v z‖) +
        (((δ * L + M + L : ℝ≥0) : ℝ) • fun z ↦ ‖u z‖) :=
    funext fun z ↦ by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine (eLpNorm_mono_ae_real hdbar.aestronglyMeasurable hpt).trans ?_
  rw [hsplit]
  refine (eLpNorm_add_le hp).trans (add_le_add ((eLpNorm_add_le hp).trans
    (add_le_add (eLpNorm_norm _ hgm).le ?_)) ?_)
  · rw [eLpNorm_const_smul, NNReal.eNorm_eq, eLpNorm_norm _ hDv.aestronglyMeasurable]
    exact mul_le_mul_right (eLpNorm_mono_measure (fderiv ℝ v) Measure.restrict_le_self) _
  · rw [eLpNorm_const_smul, NNReal.eNorm_eq,
      eLpNorm_norm _ (hu.continuousOn.aestronglyMeasurable hU.measurableSet)]

/-- **The Calderón–Zygmund inequality for the cut-off map.** If `C` is a Calderón–Zygmund
constant and `C δ = 1 / 2`, then the term `δ ‖D(χ u)‖_{Lᵖ}` coming from the cutoff estimate is
absorbed into the left-hand side, which is finite since `χ u` is smooth with compact support. -/
private theorem eLpNorm_fderiv_smul_le {χ : ℂ → ℝ} {u g : ℂ → F} {U : Set ℂ}
    {C δ M L : ℝ≥0} {p : ℝ≥0∞} (hp : 1 ≤ p) (hU : IsOpen U) (hχ : ContDiff ℝ ∞ χ)
    (hχr : range χ ⊆ Icc 0 1) (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ U)
    (hL : ∀ z, ‖fderiv ℝ χ z‖ ≤ L) (hu : ContDiffOn ℝ ∞ u U)
    (hgm : AEStronglyMeasurable g (volume.restrict U))
    (hg : ∀ z ∈ U, ‖g z - conjWirtingerDeriv u z 1‖ ≤ δ * ‖fderiv ℝ u z‖ + M * ‖u z‖)
    (hC : ∀ v : ℂ → F, ContDiff ℝ ∞ v → HasCompactSupport v →
      eLpNorm (fderiv ℝ v) p volume ≤ C * eLpNorm (fun z ↦ conjWirtingerDeriv v z 1) p volume)
    (hCδ : C * δ = 2⁻¹) :
    eLpNorm (fderiv ℝ fun y ↦ χ y • u y) p volume ≤
      C * (eLpNorm g p (volume.restrict U) +
        (δ * L + M + L : ℝ≥0) * eLpNorm u p (volume.restrict U)) * 2 := by
  set v : ℂ → F := fun y ↦ χ y • u y
  have hv : ContDiff ℝ ∞ v := hu.contDiff_smul_of_tsupport_subset hU hχ.contDiffOn hχU
  have hvc : HasCompactSupport v := hχc.smul_right
  set X := eLpNorm (fderiv ℝ v) p volume
  have hX : X ≠ ⊤ :=
    ((hv.continuous_fderiv (by simp)).memLp_of_hasCompactSupport (hvc.fderiv ℝ)).eLpNorm_ne_top
  set G := eLpNorm g p (volume.restrict U)
  set NY := ((δ * L + M + L : ℝ≥0) : ℝ≥0∞) * eLpNorm u p (volume.restrict U)
  refine ENNReal.le_mul_two_of_le_add_div_two hX ?_
  calc X ≤ C * eLpNorm (fun z ↦ conjWirtingerDeriv v z 1) p volume := hC v hv hvc
    _ ≤ C * (G + δ * X + NY) := by
        gcongr
        exact eLpNorm_conjWirtingerDeriv_smul_le hp hU hχ hχr hχU hL hu hgm hg
    _ = C * (G + NY) + ((C * δ : ℝ≥0) : ℝ≥0∞) * X := by
        push_cast
        ring
    _ = C * (G + NY) + X / 2 := by simp [hCδ, ENNReal.div_eq_inv_mul]

end Cutoff

section Hilbert

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- **The interior `Lᵖ` estimate for perturbations of `\bar∂`.** For `1 < p < ∞` there is
`δ > 0` with the following property. For `U ⊆ ℂ` open, `K ⊆ U` compact and `M ≥ 0` there is a
constant `C` such that every map `u` smooth on `U` and every `g` with
`‖g - \bar∂u‖ ≤ δ ‖Du‖ + M ‖u‖` on `U` satisfy
`‖Du‖_{Lᵖ(K)} ≤ C (‖g‖_{Lᵖ(U)} + ‖u‖_{Lᵖ(U)})`. -/
theorem exists_eLpNorm_fderiv_le_of_norm_sub_conjWirtingerDeriv_le {p : ℝ≥0∞} (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ ⦃U K : Set ℂ⦄, IsOpen U → IsCompact K → K ⊆ U → ∀ M : ℝ≥0,
      ∃ C : ℝ≥0, ∀ u g : ℂ → F, ContDiffOn ℝ ∞ u U →
        (∀ z ∈ U, ‖g z - conjWirtingerDeriv u z 1‖ ≤ δ * ‖fderiv ℝ u z‖ + M * ‖u z‖) →
        eLpNorm (fderiv ℝ u) p (volume.restrict K) ≤
          C * (eLpNorm g p (volume.restrict U) + eLpNorm u p (volume.restrict U)) := by
  obtain ⟨C₀, hC₀⟩ :=
    exists_eLpNorm_fderiv_le_eLpNorm_conjWirtingerDeriv_of_hasCompactSupport (F := F) hp hp_top
  -- Enlarge the Calderón–Zygmund constant to make it positive, and take `δ` with `C₁ δ = 1 / 2`.
  set C₁ : ℝ≥0 := C₀ + 1
  have hC₁0 : C₁ ≠ 0 := by positivity
  set δ : ℝ≥0 := (2 * C₁)⁻¹ with hδ
  have hC₁δ : C₁ * δ = 2⁻¹ := by
    rw [hδ]
    field_simp
  refine ⟨δ, by positivity, fun U K hU hK hKU M ↦ ?_⟩
  obtain ⟨χ, hχ, hχr, hKχ, hχc, hχU⟩ := hK.exists_contDiff_cutoff hU hKU
  obtain ⟨L, hL⟩ : ∃ L : ℝ≥0, ∀ z, ‖fderiv ℝ χ z‖ ≤ L := by
    obtain ⟨L, hL⟩ := (hχ.continuous_fderiv (by simp)).norm.bddAbove_range_of_hasCompactSupport
      (hχc.fderiv ℝ).norm
    exact ⟨L.toNNReal, fun z ↦ (hL ⟨z, rfl⟩).trans (Real.le_coe_toNNReal L)⟩
  set N : ℝ≥0 := δ * L + M + L
  refine ⟨2 * C₁ * (1 + N), fun u g hu hg ↦ ?_⟩
  -- A nonmeasurable `g` has infinite `Lᵖ` norm, and there is nothing to prove.
  by_cases hgm : AEStronglyMeasurable g (volume.restrict U)
  swap
  · rw [eLpNorm_of_not_aestronglyMeasurable hgm, top_add, ENNReal.mul_top (by positivity)]
    exact le_top
  set G := eLpNorm g p (volume.restrict U)
  set Y := eLpNorm u p (volume.restrict U)
  have hGY : G + N * Y ≤ (1 + N) * (G + Y) := by
    rw [add_mul, one_mul, mul_add]
    exact add_le_add le_self_add le_add_self
  have hCZ : ∀ v : ℂ → F, ContDiff ℝ ∞ v → HasCompactSupport v →
      eLpNorm (fderiv ℝ v) p volume ≤ C₁ * eLpNorm (fun z ↦ conjWirtingerDeriv v z 1) p volume :=
    fun v hv hvc ↦ (hC₀ v hv hvc).trans (by gcongr; exact_mod_cast le_self_add)
  calc eLpNorm (fderiv ℝ u) p (volume.restrict K)
      ≤ eLpNorm (fderiv ℝ fun y ↦ χ y • u y) p volume :=
        eLpNorm_fderiv_restrict_le_of_subset_interior hK.measurableSet hKχ p
    _ ≤ C₁ * (G + N * Y) * 2 :=
        eLpNorm_fderiv_smul_le hp.le hU hχ hχr hχc hχU hL hu hgm hg hCZ hC₁δ
    _ ≤ C₁ * ((1 + N) * (G + Y)) * 2 := by gcongr
    _ = ((2 * C₁ * (1 + N) : ℝ≥0) : ℝ≥0∞) * (G + Y) := by
        push_cast
        ring

/-- **The interior `Lᵖ` estimate for the Cauchy–Riemann operator.** For `1 < p < ∞`, `U ⊆ ℂ`
open and `K ⊆ U` compact, there is a constant `C` such that every map `u` smooth on `U` satisfies
`‖Du‖_{Lᵖ(K)} ≤ C (‖\bar∂u‖_{Lᵖ(U)} + ‖u‖_{Lᵖ(U)})`. -/
theorem exists_eLpNorm_fderiv_le_eLpNorm_conjWirtingerDeriv_add_eLpNorm {p : ℝ≥0∞} (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) {U K : Set ℂ} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ C : ℝ≥0, ∀ u : ℂ → F, ContDiffOn ℝ ∞ u U →
      eLpNorm (fderiv ℝ u) p (volume.restrict K) ≤
        C * (eLpNorm (fun z ↦ conjWirtingerDeriv u z 1) p (volume.restrict U) +
          eLpNorm u p (volume.restrict U)) := by
  obtain ⟨δ, -, hδ⟩ :=
    exists_eLpNorm_fderiv_le_of_norm_sub_conjWirtingerDeriv_le (F := F) hp hp_top
  obtain ⟨C, hC⟩ := hδ hU hK hKU 0
  exact ⟨C, fun u hu ↦ hC u _ hu fun z _ ↦ by simp [mul_nonneg]⟩

/-- **The interior `Lᵖ` estimate for a variable-coefficient Cauchy–Riemann operator.** For
`1 < p < ∞` there is `δ > 0` with the following property. For `U ⊆ ℂ` open, `K ⊆ U` compact and
`M ≥ 0` there is a constant `C` such that, whenever the real-linear maps `J z` satisfy
`‖J z w - I • w‖ ≤ δ ‖w‖` and the maps `B z` satisfy `‖B z‖ ≤ M` for `z ∈ U`, every map `u` smooth
on `U` satisfies `‖Du‖_{Lᵖ(K)} ≤ C (‖(∂ₛu + J ∂ₜu) / 2 + B u‖_{Lᵖ(U)} + ‖u‖_{Lᵖ(U)})`. For
`J z = I • ·` and `B = 0` the operator is `\bar∂`. -/
theorem exists_eLpNorm_fderiv_le_of_norm_sub_I_smul_le {p : ℝ≥0∞} (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ ⦃U K : Set ℂ⦄, IsOpen U → IsCompact K → K ⊆ U → ∀ M : ℝ≥0,
      ∃ C : ℝ≥0, ∀ (u : ℂ → F) (J B : ℂ → F →L[ℝ] F), ContDiffOn ℝ ∞ u U →
        (∀ z ∈ U, ∀ w, ‖J z w - I • w‖ ≤ δ * ‖w‖) → (∀ z ∈ U, ‖B z‖ ≤ M) →
        eLpNorm (fderiv ℝ u) p (volume.restrict K) ≤
          C * (eLpNorm (fun z ↦ (2 : ℂ)⁻¹ • (fderiv ℝ u z 1 + J z (fderiv ℝ u z I)) + B z (u z))
            p (volume.restrict U) + eLpNorm u p (volume.restrict U)) := by
  obtain ⟨δ, hδ0, hδ⟩ :=
    exists_eLpNorm_fderiv_le_of_norm_sub_conjWirtingerDeriv_le (F := F) hp hp_top
  refine ⟨2 * δ, by positivity, fun U K hU hK hKU M ↦ ?_⟩
  obtain ⟨C, hC⟩ := hδ hU hK hKU M
  refine ⟨C, fun u J B hu hJ hB ↦ hC u _ hu fun z hz ↦ ?_⟩
  have hsub : (2 : ℂ)⁻¹ • (fderiv ℝ u z 1 + J z (fderiv ℝ u z I)) + B z (u z) -
      conjWirtingerDeriv u z 1 =
        (2 : ℂ)⁻¹ • (J z (fderiv ℝ u z I) - I • fderiv ℝ u z I) + B z (u z) := by
    rw [conjWirtingerDeriv_apply, smul_eq_mul, mul_one]
    module
  have hDI : ‖fderiv ℝ u z I‖ ≤ ‖fderiv ℝ u z‖ := by
    simpa using (fderiv ℝ u z).le_opNorm I
  rw [hsub]
  refine (norm_add_le _ _).trans (add_le_add ?_ ((B z).le_opNorm _ |>.trans ?_))
  · rw [norm_smul, norm_inv, Complex.norm_two]
    calc 2⁻¹ * ‖J z (fderiv ℝ u z I) - I • fderiv ℝ u z I‖
        ≤ 2⁻¹ * ((2 * δ : ℝ≥0) * ‖fderiv ℝ u z I‖) := by gcongr; exact hJ z hz _
      _ ≤ 2⁻¹ * ((2 * δ : ℝ≥0) * ‖fderiv ℝ u z‖) := by gcongr
      _ = δ * ‖fderiv ℝ u z‖ := by push_cast; ring
  · gcongr
    exact hB z hz

end Hilbert

section CompatibleReal

/-! ### Finite-dimensional values with a compatible real structure -/

open ContinuousLinearMap (complexAntilinearPartL)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [IsScalarTower ℝ ℂ F] {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]

/-- A pointwise bound `‖g - \bar∂u‖ ≤ M ‖u‖` transported along a complex-linear isomorphism `e`,
with `\bar∂(e ∘ u)` written as a conjugate Wirtinger derivative. -/
private theorem norm_sub_conjWirtingerDeriv_comp_le (e : F ≃L[ℂ] G) {u : ℂ → F}
    {g : ℂ →L[ℝ] F} {M : ℝ≥0} {z : ℂ}
    (hg : ‖g - complexAntilinearPartL (fderiv ℝ u z)‖ ≤ M * ‖u z‖) :
    ‖e (g 1) - conjWirtingerDeriv (fun y ↦ e (u y)) z 1‖ ≤
      ‖(e : F →L[ℂ] G)‖ * M * ‖(e.symm : G →L[ℂ] F)‖ * ‖e (u z)‖ := by
  rw [e.conjWirtingerDeriv_comp_left_apply, ← map_sub]
  calc ‖e (g 1 - complexAntilinearPartL (fderiv ℝ u z) 1)‖
      ≤ ‖(e : F →L[ℂ] G)‖ * ‖(g - complexAntilinearPartL (fderiv ℝ u z)) 1‖ :=
        (e : F →L[ℂ] G).le_opNorm _
    _ ≤ ‖(e : F →L[ℂ] G)‖ * (M * ‖e.symm (e (u z))‖) := by
        gcongr
        simpa using ((g - complexAntilinearPartL (fderiv ℝ u z)).le_opNorm 1).trans
          (by simpa using hg)
    _ ≤ ‖(e : F →L[ℂ] G)‖ * (M * (‖(e.symm : G →L[ℂ] F)‖ * ‖e (u z)‖)) := by
        gcongr
        exact (e.symm : G →L[ℂ] F).le_opNorm _
    _ = ‖(e : F →L[ℂ] G)‖ * M * ‖(e.symm : G →L[ℂ] F)‖ * ‖e (u z)‖ := by ring

variable [FiniteDimensional ℝ F]

/-- **The interior `Lᵖ` estimate for `\bar∂` plus a zeroth-order term, with finite-dimensional
values.** For `1 < p < ∞`, `U ⊆ ℂ` open, `K ⊆ U` compact and `M ≥ 0` there is a constant `C` such
that every map `u` smooth on `U`, with values in a finite-dimensional complex normed space, and
every field `g` of real-linear maps with `‖g - \bar∂u‖ ≤ M ‖u‖` on `U` satisfy
`‖Du‖_{Lᵖ(K)} ≤ C (‖g‖_{Lᵖ(U)} + ‖u‖_{Lᵖ(U)})`. Here `\bar∂u` is the complex-antilinear part
`complexAntilinearPartL (fderiv ℝ u z)` of the derivative, a `(0,1)`-form, and the real structure of
the values is any one compatible with the complex structure. -/
theorem exists_eLpNorm_fderiv_le_of_norm_sub_complexAntilinearPartL_le {p : ℝ≥0∞} (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) {U K : Set ℂ} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (M : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ (u : ℂ → F) (g : ℂ → ℂ →L[ℝ] F), ContDiffOn ℝ ∞ u U →
      (∀ z ∈ U, ‖g z - complexAntilinearPartL (fderiv ℝ u z)‖ ≤ M * ‖u z‖) →
      eLpNorm (fderiv ℝ u) p (volume.restrict K) ≤
        C * (eLpNorm g p (volume.restrict U) + eLpNorm u p (volume.restrict U)) := by
  have : FiniteDimensional ℂ F := Module.Finite.of_restrictScalars_finite ℝ ℂ F
  let Eu := EuclideanSpace ℂ (Fin (Module.finrank ℂ F))
  let e : F ≃L[ℂ] Eu := .ofFinrankEq (by simp [Eu])
  set a : ℝ≥0 := ‖(e : F →L[ℂ] Eu)‖₊ + 1
  set b : ℝ≥0 := ‖(e.symm : Eu →L[ℂ] F).restrictScalars ℝ‖₊ + 1
  have ha (x : F) : ‖e x‖ₑ ≤ a * ‖x‖ₑ := by
    simp only [eNorm_eq_nnNorm, ← ENNReal.coe_mul, ENNReal.coe_le_coe]
    exact ((e : F →L[ℂ] Eu).le_opNNNorm x).trans (by gcongr; simp [a])
  obtain ⟨δ, -, hδ⟩ := exists_eLpNorm_fderiv_le_of_norm_sub_conjWirtingerDeriv_le (F := Eu) hp
    hp_top
  obtain ⟨C, hC⟩ := hδ hU hK hKU (a * M * b)
  refine ⟨b * (C + 1) * a, fun u g hu hg ↦ ?_⟩
  -- A nonmeasurable `g` has infinite `Lᵖ` norm, and there is nothing to prove.
  by_cases! hgm : ¬AEStronglyMeasurable g (volume.restrict U)
  · rw [eLpNorm_of_not_aestronglyMeasurable hgm, top_add, ENNReal.mul_top (by positivity)]
    exact le_top
  have hCe := hC (fun y ↦ e (u y)) (fun z ↦ e (g z 1))
    (((e : F →L[ℂ] Eu).restrictScalars ℝ).contDiff.comp_contDiffOn hu) fun z hz ↦
      (norm_sub_conjWirtingerDeriv_comp_le e (hg z hz)).trans
        (le_add_of_nonneg_of_le (by positivity) (by push_cast; gcongr <;> simp [a, b]))
  have h₁ : eLpNorm (fderiv ℝ u) p (volume.restrict K) ≤
      b * eLpNorm (fderiv ℝ fun y ↦ e (u y)) p (volume.restrict K) := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul' (measurable_fderiv ℝ u).aestronglyMeasurable
      (.of_forall fun z ↦ ?_) p
    -- The derivative of `u` is that of `e ∘ u` followed by the real-linear map underlying `e⁻¹`.
    have hfe : fderiv ℝ u z = ((e.symm : Eu →L[ℂ] F).restrictScalars ℝ).comp
        (fderiv ℝ (fun y ↦ e (u y)) z) := by
      ext v
      simpa [Function.comp_def] using
        congr($((e.symm.restrictScalars' ℝ).comp_fderiv (f := fun y ↦ e (u y)) (x := z)) v)
    simp only [eNorm_eq_nnNorm, ← ENNReal.coe_mul, ENNReal.coe_le_coe, hfe]
    exact (ContinuousLinearMap.opNNNorm_comp_le _ _).trans (by gcongr; simp [b])
  have h₂ : eLpNorm (fun z ↦ e (g z 1)) p (volume.restrict U) ≤
      a * eLpNorm g p (volume.restrict U) :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul' ((e.continuous.comp
      (ContinuousLinearMap.apply ℝ F (1 : ℂ)).continuous).comp_aestronglyMeasurable hgm)
      (.of_forall fun z ↦ (ha _).trans (by gcongr; simpa using (g z).le_opENorm 1)) p
  have h₃ : eLpNorm (fun z ↦ e (u z)) p (volume.restrict U) ≤
      a * eLpNorm u p (volume.restrict U) :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul' (e.continuous.comp_aestronglyMeasurable
      (hu.continuousOn.aestronglyMeasurable hU.measurableSet)) (.of_forall fun z ↦ ha _) p
  calc eLpNorm (fderiv ℝ u) p (volume.restrict K)
      ≤ b * ((C + 1) * (a * eLpNorm g p (volume.restrict U) +
          a * eLpNorm u p (volume.restrict U))) :=
        h₁.trans (by gcongr; exact hCe.trans (by gcongr; exact_mod_cast le_self_add))
    _ = ((b * (C + 1) * a : ℝ≥0) : ℝ≥0∞) *
          (eLpNorm g p (volume.restrict U) + eLpNorm u p (volume.restrict U)) := by
        push_cast
        ring

end CompatibleReal

end TauCeti
