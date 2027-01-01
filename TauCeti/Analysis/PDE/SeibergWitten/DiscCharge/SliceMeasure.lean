/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.DiscCharge.Basic
public import TauCeti.MeasureTheory.Measure.NewtonMoments
public import TauCeti.Analysis.Calculus.DifferentialForm.SliceMoment
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Calculus.DifferentialForm.Regularity
import TauCeti.Basic.ENNReal.Real
import TauCeti.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# The slice measures of the cutoff current on a disc

Let `Θ = i F_a + d(χ(|α|²) τ)` be the cutoff current of an abelian Higgs pair `(a, α)`
(`TauCeti.SeibergWitten.cutoffCurrent`) and let `σ : ℂ → E` be a `C²` disc. The pullback `σ^* Θ`
is the two-form `f(w) dx ∧ dy` on the plane with *slice density*

`f(w) = (σ^* Θ)_w(1, i)`

(`TauCeti.SeibergWitten.sliceDensity`). In Taubes's analysis of Seiberg–Witten solutions near a
pseudoholomorphic curve `C`, `σ` runs over the dilated normal discs of `C`, and the normalized
slice `f dλ / 2π` on the closed disc of radius `R` is the signed measure `μ_z` whose moments
locate the local branches of the limiting curve.

For any density `f : ℂ → ℝ` this file splits the normalized slice into its positive and negative
parts,

`μ⁺ = (f⁺ / 2π) λ|_{B_R}`,  `μ⁻ = (f⁻ / 2π) λ|_{B_R}`

(`TauCeti.SeibergWitten.posSliceMeasure`, `TauCeti.SeibergWitten.negSliceMeasure`), two measures
carried by the closed disc `B_R = closedBall 0 R`, finite when `f` is integrable on it. Each
integrates a weight `g` to `(2π)⁻¹ ∫_{B_R} f^± g` (`TauCeti.SeibergWitten.integral_posSliceMeasure`,
`TauCeti.SeibergWitten.integral_negSliceMeasure`), so their difference integrates every weight `g`
continuous on the disc to `(2π)⁻¹ ∫_{B_R} f g`
(`TauCeti.SeibergWitten.integral_posSliceMeasure_sub_integral_negSliceMeasure`). They are the two
measures in Mathlib's decomposition of the signed measure `(f / 2π) λ|_{B_R}`
(`MeasureTheory.withDensityᵥ_eq_withDensity_pos_part_sub_withDensity_neg_part`), kept as a pair
of finite measures because the compact moment lemma takes them in that form: given `m`, `R` and an
accuracy `ε > 0`, there is `δ > 0` such that for every density integrable on `B_R` whose slice has
mass `m`, with negative mass and Newton variance at most `δ`, the slice is within `ε` in the
bounded-Lipschitz distance of the counting measure of the roots of the Newton polynomial of its
moments (`TauCeti.SeibergWitten.exists_forall_abs_setIntegral_mul_sub_sum_roots_le`).

For the slice density of the cutoff current the file proves the two facts that make the slice an
input of that lemma:

* **Mass.** If the boundary circle of the disc lies in the vacuum region `χ(|α|²) = 1`, the
  total mass `μ⁺(ℂ) - μ⁻(ℂ)` is the winding number `n ∈ ℤ` of `α ∘ σ` around that circle
  (`TauCeti.SeibergWitten.exists_int_measureReal_posSliceMeasure_sub`). This is the integrality of
  the disc charge, `TauCeti.SeibergWitten.exists_int_integral_cutoffCurrent_comp_closedBall`.
* **Negative mass.** If `σ` is `J`-holomorphic, the Hermitian part of the curvature is bounded
  below, `i F_a(v, J v) ≥ -K |v|²`, and `|∂bar_a α| ≤ D`, then
  `μ⁻(ℂ) ≤ (K + 2 M D²) / 2π · ∫_{B_R} |dσ(1)|²`, where `M` bounds `χ'`
  (`TauCeti.SeibergWitten.measureReal_negSliceMeasure_le`). If moreover `|dσ(1)| ≤ L` on the disc,
  the energy is at most `π R² L²`, so `μ⁻(ℂ) ≤ (K + 2 M D²) L² R² / 2`
  (`TauCeti.SeibergWitten.measureReal_negSliceMeasure_le_of_norm_le`). For a dilated normal
  disc `w ↦ F(a • w)` the chain rule gives `dσ_w(1) = a dF_{a w}(1)`, so `|dF(1)| ≤ K'` allows
  `L = |a| K'`, and the negative mass is `O(a²)`.

For an arbitrary density `f`, a lower bound `f ≥ -g` almost everywhere on the disc by an integrable
`g ≥ 0` gives `μ⁻(ℂ) ≤ (2π)⁻¹ ∫_{B_R} g`
(`TauCeti.SeibergWitten.measureReal_negSliceMeasure_le_of_neg_le`), which is `c R² / 2` for a
constant `g = c`
(`TauCeti.SeibergWitten.measureReal_negSliceMeasure_le_of_neg_const_le`).

The Newton-variance bound, which in Taubes's argument comes from the coupled Seiberg–Witten
equations, is not proved here; its transfer to slices close in `L¹` to a model slice is in
`TauCeti.Analysis.PDE.SeibergWitten.DiscCharge.NewtonVariance`, which uses the following
comparisons of slices of two densities `f` and `g`:

* the total variation of the normalized slice is `(2π)⁻¹ ∫_{B_R} |f|`
  (`TauCeti.SeibergWitten.measureReal_posSliceMeasure_add_measureReal_negSliceMeasure`), and a
  weight bounded by `C` on the disc integrates against the slice to at most `C` times it
  (`TauCeti.SeibergWitten.norm_integral_posSliceMeasure_sub_integral_negSliceMeasure_le`);
* integrals against slices are linear in the density
  (`TauCeti.SeibergWitten.integral_posSliceMeasure_sub_integral_negSliceMeasure_sub`);
* `μ_f⁺ ≤ μ_g⁺ + μ_{|f - g|}⁺`
  (`TauCeti.SeibergWitten.posSliceMeasure_le_add_posSliceMeasure_abs_sub`), so a weight
  `0 ≤ F ≤ C` on the disc integrates against `μ_f⁺` to at most its integral against `μ_g⁺` plus
  `C (2π)⁻¹ ∫_{B_R} |f - g|`
  (`TauCeti.SeibergWitten.integral_posSliceMeasure_le_integral_posSliceMeasure_add`); functions
  continuous on the disc are integrable against the positive and negative slice measures
  (`TauCeti.SeibergWitten.integrable_posSliceMeasure`,
  `TauCeti.SeibergWitten.integrable_negSliceMeasure`).

**Normal discs of a tube.** On a tube `X × ℂ` the slice density of the normal disc
`w ↦ (z, w)` is the coefficient of the cutoff current on the fibre frame
(`TauCeti.SeibergWitten.sliceDensity_prodMk`). When the current vanishes outside
`X × closedBall 0 R`, the positive and negative slice measures of the normal discs are the
measures with densities the positive and negative parts of the slices of `Θ / 2π`, as for every
density vanishing outside the disc (`TauCeti.SeibergWitten.posSliceMeasure_eq_withDensity`,
`TauCeti.SeibergWitten.negSliceMeasure_eq_withDensity`,
`TauCeti.SeibergWitten.posSliceMeasure_sliceDensity_prodMk`,
`TauCeti.SeibergWitten.negSliceMeasure_sliceDensity_prodMk`), so their moments differ by the
slice moments of `Θ / 2π` (`TauCeti.sliceMoment`,
`TauCeti.SeibergWitten.integral_posSliceMeasure_sub_integral_negSliceMeasure_sliceDensity_prodMk`).
The moments of a slice of mass `m` and negative mass at most `δ` are at most
`(m + 2 δ) (max R 0)ᵏ`
(`TauCeti.SeibergWitten.norm_integral_pow_posSliceMeasure_sub_integral_pow_negSliceMeasure_le`).

## Main definitions

* `TauCeti.SeibergWitten.sliceDensity χ b α σ`: the density `(σ^* Θ)(1, i)` of the pullback of
  the cutoff current by a disc. On an affine disc `w ↦ c + L w` it is `Θ_{c + L w}(L 1, L i)`
  (`TauCeti.SeibergWitten.sliceDensity_const_add_apply`), so it converges locally uniformly
  when the pairs converge with their first derivatives
  (`TauCeti.SeibergWitten.tendstoLocallyUniformly_sliceDensity_const_add`), and along the dilated
  disc `W ↦ σ(ε⁻¹ W)` it is the density along `σ` at `ε⁻¹ W`, divided by `ε²`
  (`TauCeti.SeibergWitten.sliceDensity_comp_inv_smul`). It is gauge invariant
  (`TauCeti.SeibergWitten.sliceDensity_sub_phaseForm_mul`) and natural under pullback
  (`TauCeti.SeibergWitten.sliceDensity_comp`), so a pair blown up about a point has along a disc
  the slice density of the pair along the blown-up disc
  (`TauCeti.SeibergWitten.sliceDensity_rescale`).
* `TauCeti.SeibergWitten.posSliceMeasure f R`, `TauCeti.SeibergWitten.negSliceMeasure f R`: the
  positive and negative parts of the normalized slice `f dλ / 2π` on the closed disc of radius
  `R`.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918.
-/

public section

noncomputable section

open ContinuousAlternatingMap Complex Filter Metric MeasureTheory Set
open scoped Topology Real ENNReal

namespace TauCeti.SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {χ : ℝ → ℝ} {b : E → E [⋀^Fin 1]→L[ℝ] ℝ} {α : E → ℂ} {σ : ℂ → E} {f g : ℂ → ℝ} {R : ℝ}

/-! ### The slice density -/

/-- The **slice density** of the cutoff current on a disc `σ : ℂ → E`: the coefficient
`(σ^* Θ)_w(1, i)` of the pullback of the cutoff current `Θ` by `σ`, so that
`σ^* Θ = sliceDensity χ b α σ w dx ∧ dy`. -/
def sliceDensity (χ : ℝ → ℝ) (b : E → E [⋀^Fin 1]→L[ℝ] ℝ) (α : E → ℂ) (σ : ℂ → E) (w : ℂ) :
    ℝ :=
  (cutoffCurrent χ b α (σ w)).compContinuousLinearMap (fderiv ℝ σ w) ![1, I]

theorem sliceDensity_def (χ : ℝ → ℝ) (b : E → E [⋀^Fin 1]→L[ℝ] ℝ) (α : E → ℂ) (σ : ℂ → E)
    (w : ℂ) :
    sliceDensity χ b α σ w =
      (cutoffCurrent χ b α (σ w)).compContinuousLinearMap (fderiv ℝ σ w) ![1, I] := (rfl)

/-- The slice density vanishes wherever the disc meets a zero of the cutoff current: it is
supported in the preimage of the support of `Θ`. -/
theorem support_sliceDensity_subset (χ : ℝ → ℝ) (b : E → E [⋀^Fin 1]→L[ℝ] ℝ) (α : E → ℂ)
    (σ : ℂ → E) :
    Function.support (sliceDensity χ b α σ) ⊆ σ ⁻¹' Function.support (cutoffCurrent χ b α) := by
  intro w hw hΘ
  simp [Function.mem_support, sliceDensity_def, hΘ] at hw

/-- **Gauge invariance of the slice density** under `(b, α) ↦ (b - Im (u⁻¹ du), u α)` for a `C²`
function `u` of unit modulus: the cutoff current is gauge invariant
(`TauCeti.SeibergWitten.cutoffCurrent_sub_phaseForm_mul`). -/
theorem sliceDensity_sub_phaseForm_mul {u : E → ℂ} (hu : ∀ y, ‖u y‖ = 1) (hu₂ : ContDiff ℝ 2 u)
    (hα : Differentiable ℝ α) (hb : Differentiable ℝ b) (hχ : χ 0 = 0) (σ : ℂ → E) :
    sliceDensity χ (b - phaseForm u) (u * α) σ = sliceDensity χ b α σ := by
  funext w
  rw [sliceDensity_def, sliceDensity_def, cutoffCurrent_sub_phaseForm_mul hu hu₂ hα hb hχ]

/-- **Naturality of the slice density.** The slice density of the pulled-back pair
`(f^* b, α ∘ f)` along a disc `σ` is the slice density of `(b, α)` along `f ∘ σ`
(`TauCeti.SeibergWitten.cutoffCurrent_comp`). -/
theorem sliceDensity_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : F → E}
    {σ : ℂ → F} {w : ℂ} (hα : ContDiffAt ℝ 2 α (f (σ w))) (hb : ContDiffAt ℝ 1 b (f (σ w)))
    (hχ : ContDiff ℝ 1 χ) (hχ₀ : χ =ᶠ[𝓝 0] 0) (hf : ContDiffAt ℝ 2 f (σ w))
    (hσ : DifferentiableAt ℝ σ w) :
    sliceDensity χ (fun z ↦ (b (f z)).compContinuousLinearMap (fderiv ℝ f z)) (α ∘ f) σ w =
      sliceDensity χ b α (f ∘ σ) w := by
  rw [sliceDensity_def, sliceDensity_def, cutoffCurrent_comp hα hb hχ hχ₀ hf,
    fderiv_comp w (hf.differentiableAt two_ne_zero) hσ,
    compContinuousLinearMap_compContinuousLinearMap, Function.comp_apply]

/-- On an affine disc `w ↦ c + L w`, the slice density at `w` is the cutoff current at `c + L w`
on the pair `(L 1, L i)`. -/
theorem sliceDensity_const_add_apply (χ : ℝ → ℝ) (b : E → E [⋀^Fin 1]→L[ℝ] ℝ) (α : E → ℂ)
    (c : E) (L : ℂ →L[ℝ] E) (w : ℂ) :
    sliceDensity χ b α (fun w ↦ c + L w) w = cutoffCurrent χ b α (c + L w) ![L 1, L I] := by
  have hfd : fderiv ℝ (fun w ↦ c + L w) w = L := by
    rw [fderiv_const_add]
    exact L.fderiv
  rw [sliceDensity_def, hfd, compContinuousLinearMap_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- **Convergence of slices along an affine disc.** Under the hypotheses of
`TauCeti.SeibergWitten.tendstoLocallyUniformly_cutoffCurrent_apply`, the slice densities of the
cutoff currents along an affine disc `w ↦ c + L w` converge locally uniformly. -/
theorem tendstoLocallyUniformly_sliceDensity_const_add {ι : Type*} {l : Filter ι}
    {b : ι → E → E [⋀^Fin 1]→L[ℝ] ℝ} {α : ι → E → ℂ} {b₀ : E → E [⋀^Fin 1]→L[ℝ] ℝ}
    {α₀ : E → ℂ} (hα : ∀ i, ContDiff ℝ 2 (α i))
    (hb : ∀ i, Differentiable ℝ (b i)) (hα₀ : ContDiff ℝ 2 α₀) (hb₀ : ContDiff ℝ 1 b₀)
    (hχ : ContDiff ℝ 1 χ) (hχ₀ : χ =ᶠ[𝓝 0] 0) (hαl : TendstoLocallyUniformly α α₀ l)
    (hdαl : TendstoLocallyUniformly (fun i ↦ fderiv ℝ (α i)) (fderiv ℝ α₀) l)
    (hbl : TendstoLocallyUniformly b b₀ l)
    (hdbl : TendstoLocallyUniformly (fun i ↦ extDeriv (b i)) (extDeriv b₀) l) (c : E)
    (L : ℂ →L[ℝ] E) :
    TendstoLocallyUniformly (fun i ↦ sliceDensity χ (b i) (α i) fun w ↦ c + L w)
      (sliceDensity χ b₀ α₀ fun w ↦ c + L w) l := by
  have h := (tendstoLocallyUniformly_cutoffCurrent_apply hα hb hα₀ hb₀ hχ hχ₀ hαl hdαl hbl hdbl
    (L 1) (L I)).comp (fun w ↦ c + L w) (continuous_const.add L.continuous)
  simp only [Function.comp_def, ← sliceDensity_const_add_apply] at h
  exact h

/-- **The slice density along a dilated disc.** Along the disc `W ↦ σ(ε⁻¹ W)`, the slice density
at `W` is that along `σ` at `ε⁻¹ W`, divided by `ε²`. -/
theorem sliceDensity_comp_inv_smul (χ : ℝ → ℝ) (b : E → E [⋀^Fin 1]→L[ℝ] ℝ) (α : E → ℂ)
    (ε : ℝ) {W : ℂ} (hσ : DifferentiableAt ℝ σ (ε⁻¹ • W)) :
    sliceDensity χ b α (fun W ↦ σ (ε⁻¹ • W)) W = sliceDensity χ b α σ (ε⁻¹ • W) / ε ^ 2 := by
  have hfd : fderiv ℝ (fun W ↦ σ (ε⁻¹ • W)) W =
      (fderiv ℝ σ (ε⁻¹ • W)).comp (ε⁻¹ • ContinuousLinearMap.id ℝ ℂ) :=
    (hσ.hasFDerivAt.comp W ((hasFDerivAt_id W).const_smul ε⁻¹)).fderiv
  rw [sliceDensity_def, sliceDensity_def, hfd, compContinuousLinearMap_apply,
    compContinuousLinearMap_apply]
  have h : ⇑((fderiv ℝ σ (ε⁻¹ • W)).comp (ε⁻¹ • ContinuousLinearMap.id ℝ ℂ)) ∘ ![1, I] =
      fun i ↦ ε⁻¹ • (⇑(fderiv ℝ σ (ε⁻¹ • W)) ∘ ![1, I]) i :=
    funext fun i ↦ by simp
  rw [h, ContinuousAlternatingMap.map_smul_univ]
  simp [Finset.prod_const, div_eq_inv_mul]

/-- **The slice density of a blown-up pair.** The pair blown up by `h` about `x₀`,
`(z ↦ h • b (x₀ + h • z), z ↦ α (x₀ + h • z))`, has along a disc `σ` the slice density of `(b, α)`
along the disc `w ↦ x₀ + h • σ w`: the blown-up pair is the pullback of `(b, α)` by
`z ↦ x₀ + h • z`. -/
theorem sliceDensity_rescale (hα : ContDiff ℝ 2 α) (hb : ContDiff ℝ 1 b) (hχ : ContDiff ℝ 1 χ)
    (hχ₀ : χ =ᶠ[𝓝 0] 0) (x₀ : E) (h : ℝ) (hσ : Differentiable ℝ σ) :
    sliceDensity χ (fun z ↦ h • b (x₀ + h • z)) (fun z ↦ α (x₀ + h • z)) σ =
      sliceDensity χ b α fun w ↦ x₀ + h • σ w := by
  have hf : ContDiff ℝ 2 fun z : E ↦ x₀ + h • z := contDiff_const.add (contDiff_const_smul h)
  have hfd (z : E) : fderiv ℝ (fun z : E ↦ x₀ + h • z) z = h • ContinuousLinearMap.id ℝ E :=
    (((hasFDerivAt_id z).const_smul h).const_add x₀).fderiv
  have hpull : (fun z ↦ h • b (x₀ + h • z)) =
      fun z ↦ (b (x₀ + h • z)).compContinuousLinearMap (fderiv ℝ (fun z : E ↦ x₀ + h • z) z) := by
    funext z
    ext v
    rw [hfd, compContinuousLinearMap_apply]
    have hv : ⇑(h • ContinuousLinearMap.id ℝ E) ∘ v = fun i ↦ h • v i :=
      funext fun i ↦ by simp
    rw [hv, ContinuousAlternatingMap.map_smul_univ]
    simp
  funext w
  rw [hpull]
  exact sliceDensity_comp (f := fun z : E ↦ x₀ + h • z) hα.contDiffAt hb.contDiffAt hχ hχ₀
    hf.contDiffAt (hσ w)

/-- The slice density of a `C²` pair on a `C²` disc is continuous, for a `C¹` cutoff vanishing
near `0`. -/
theorem continuous_sliceDensity (hα : ContDiff ℝ 2 α) (hb : ContDiff ℝ 1 b)
    (hχ : ContDiff ℝ 1 χ) (hχ₀ : χ =ᶠ[𝓝 0] 0) (hσ : ContDiff ℝ 2 σ) :
    Continuous (sliceDensity χ b α σ) := by
  have hpull : ContDiff ℝ 1 fun z ↦ (b (σ z)).compContinuousLinearMap (fderiv ℝ σ z) :=
    contDiff_iff_contDiffAt.2 fun z ↦ hσ.contDiffAt.differentialForm_pullback hb.contDiffAt
  have hΘ := (contDiff_cutoffCurrent (m := 0) (n := 1) (hα.comp hσ) hpull hχ hχ₀
    le_rfl).continuous
  have heq : sliceDensity χ b α σ = fun w ↦
      cutoffCurrent χ (fun z ↦ (b (σ z)).compContinuousLinearMap (fderiv ℝ σ z)) (α ∘ σ) w
        ![1, I] := by
    funext w
    rw [sliceDensity_def, cutoffCurrent_comp hα.contDiffAt hb.contDiffAt hχ hχ₀ hσ.contDiffAt]
  rw [heq]
  exact continuous_eval_const _ |>.comp hΘ

/-! ### The positive and negative slice measures of a density -/

/-- The **positive slice measure** of a density `f` on the plane: the positive part `(f⁺ / 2π) λ`
of the normalized slice `f dλ / 2π` on the closed disc of radius `R`. -/
def posSliceMeasure (f : ℂ → ℝ) (R : ℝ) : Measure ℂ :=
  (volume.restrict (closedBall 0 R)).withDensity fun w ↦ ENNReal.ofReal ((f w)⁺ / (2 * π))

/-- The **negative slice measure** of a density `f` on the plane: the negative part `(f⁻ / 2π) λ`
of the normalized slice `f dλ / 2π` on the closed disc of radius `R`. -/
def negSliceMeasure (f : ℂ → ℝ) (R : ℝ) : Measure ℂ :=
  (volume.restrict (closedBall 0 R)).withDensity fun w ↦ ENNReal.ofReal ((f w)⁻ / (2 * π))

theorem posSliceMeasure_def (f : ℂ → ℝ) (R : ℝ) :
    posSliceMeasure f R = (volume.restrict (closedBall 0 R)).withDensity fun w ↦
      ENNReal.ofReal ((f w)⁺ / (2 * π)) := (rfl)

theorem negSliceMeasure_def (f : ℂ → ℝ) (R : ℝ) :
    negSliceMeasure f R = (volume.restrict (closedBall 0 R)).withDensity fun w ↦
      ENNReal.ofReal ((f w)⁻ / (2 * π)) := (rfl)

/-- The negative slice measure of `f` is the positive slice measure of `-f`. -/
theorem negSliceMeasure_eq_posSliceMeasure_neg (f : ℂ → ℝ) (R : ℝ) :
    negSliceMeasure f R = posSliceMeasure (-f) R := by
  simp only [negSliceMeasure_def, posSliceMeasure_def, Pi.neg_apply, posPart_neg]

/-- The positive slice measure is carried by the closed disc of radius `R`. -/
@[simp]
theorem posSliceMeasure_compl_closedBall : posSliceMeasure f R (closedBall 0 R)ᶜ = 0 :=
  withDensity_restrict_apply_compl measurableSet_closedBall _

/-- The negative slice measure is carried by the closed disc of radius `R`. -/
@[simp]
theorem negSliceMeasure_compl_closedBall : negSliceMeasure f R (closedBall 0 R)ᶜ = 0 := by
  rw [negSliceMeasure_eq_posSliceMeasure_neg]
  exact posSliceMeasure_compl_closedBall

/-- **The positive slice measure of a density supported on the disc.** If `f` vanishes outside the
closed disc of radius `R`, the positive slice measure of `f` is the measure on the whole plane with
density the positive part of `f / 2π`. -/
theorem posSliceMeasure_eq_withDensity (hf : ∀ w ∉ closedBall (0 : ℂ) R, f w = 0) :
    posSliceMeasure f R = volume.withDensity fun w ↦ ENNReal.ofReal (f w / (2 * π)) := by
  rw [posSliceMeasure_def, ← withDensity_indicator measurableSet_closedBall]
  congr 1
  funext w
  by_cases hw : w ∈ closedBall (0 : ℂ) R
  · rw [indicator_of_mem hw, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_posPart,
      ← ENNReal.ofReal_div_of_pos (by positivity)]
  · rw [indicator_of_notMem hw, hf w hw, zero_div, ENNReal.ofReal_zero]

/-- **The negative slice measure of a density supported on the disc.** If `f` vanishes outside the
closed disc of radius `R`, the negative slice measure of `f` is the measure on the whole plane with
density the positive part of `-f / 2π`. -/
theorem negSliceMeasure_eq_withDensity (hf : ∀ w ∉ closedBall (0 : ℂ) R, f w = 0) :
    negSliceMeasure f R = volume.withDensity fun w ↦ ENNReal.ofReal (-f w / (2 * π)) := by
  rw [negSliceMeasure_eq_posSliceMeasure_neg]
  exact posSliceMeasure_eq_withDensity fun w hw ↦ by simp [hf w hw]

/-- The positive slice measure of a density integrable on the closed disc of radius `R` is
finite. -/
theorem isFiniteMeasure_posSliceMeasure (hf : IntegrableOn f (closedBall 0 R)) :
    IsFiniteMeasure (posSliceMeasure f R) :=
  isFiniteMeasure_withDensity_ofReal (hf.pos_part.div_const _).2

/-- The negative slice measure of a density integrable on the closed disc of radius `R` is
finite. -/
theorem isFiniteMeasure_negSliceMeasure (hf : IntegrableOn f (closedBall 0 R)) :
    IsFiniteMeasure (negSliceMeasure f R) := by
  rw [negSliceMeasure_eq_posSliceMeasure_neg]
  exact isFiniteMeasure_posSliceMeasure hf.neg

/-- A function continuous on the closed disc of radius `R` is integrable against the positive slice
measure of a density integrable on that disc. -/
theorem integrable_posSliceMeasure {F : Type*} [NormedAddCommGroup F]
    (hf : IntegrableOn f (closedBall 0 R)) {h : ℂ → F} (hh : ContinuousOn h (closedBall 0 R)) :
    Integrable h (posSliceMeasure f R) :=
  have := isFiniteMeasure_posSliceMeasure hf
  integrable_of_continuousOn_of_measure_compl_eq_zero (isCompact_closedBall 0 R)
    posSliceMeasure_compl_closedBall hh

/-- A function continuous on the closed disc of radius `R` is integrable against the negative slice
measure of a density integrable on that disc. -/
theorem integrable_negSliceMeasure {F : Type*} [NormedAddCommGroup F]
    (hf : IntegrableOn f (closedBall 0 R)) {h : ℂ → F} (hh : ContinuousOn h (closedBall 0 R)) :
    Integrable h (negSliceMeasure f R) := by
  rw [negSliceMeasure_eq_posSliceMeasure_neg]
  exact integrable_posSliceMeasure hf.neg hh

/-- **Integrals against the positive slice measure.** Integrating `h` against `μ⁺` is integrating
`(f⁺ / 2π) h` over the closed disc of radius `R`. -/
theorem integral_posSliceMeasure {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hf : AEMeasurable f (volume.restrict (closedBall 0 R))) (h : ℂ → F) :
    ∫ w, h w ∂posSliceMeasure f R = ∫ w in closedBall 0 R, ((f w)⁺ / (2 * π)) • h w :=
  TauCeti.MeasureTheory.integral_withDensity_ofReal
    ((continuous_posPart.measurable.comp_aemeasurable hf).div_const _)
    (ae_of_all _ fun _ ↦ div_nonneg (posPart_nonneg _) (by positivity)) h

/-- **Integrals against the negative slice measure.** Integrating `h` against `μ⁻` is integrating
`(f⁻ / 2π) h` over the closed disc of radius `R`. -/
theorem integral_negSliceMeasure {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hf : AEMeasurable f (volume.restrict (closedBall 0 R))) (h : ℂ → F) :
    ∫ w, h w ∂negSliceMeasure f R = ∫ w in closedBall 0 R, ((f w)⁻ / (2 * π)) • h w := by
  simpa only [negSliceMeasure_eq_posSliceMeasure_neg, Pi.neg_apply, posPart_neg] using
    integral_posSliceMeasure hf.neg h

/-- The mass of the positive slice measure is `(2π)⁻¹ ∫_{B_R} f⁺`. -/
theorem measureReal_posSliceMeasure (hf : AEMeasurable f (volume.restrict (closedBall 0 R))) :
    (posSliceMeasure f R).real univ = (2 * π)⁻¹ * ∫ w in closedBall 0 R, (f w)⁺ := by
  have h := integral_posSliceMeasure hf fun _ ↦ (1 : ℝ)
  rw [integral_const, smul_eq_mul, mul_one] at h
  rw [h, ← integral_const_mul]
  congr 1 with w
  rw [smul_eq_mul, mul_one, div_eq_inv_mul]

/-- The mass of the negative slice measure is `(2π)⁻¹ ∫_{B_R} f⁻`. -/
theorem measureReal_negSliceMeasure (hf : AEMeasurable f (volume.restrict (closedBall 0 R))) :
    (negSliceMeasure f R).real univ = (2 * π)⁻¹ * ∫ w in closedBall 0 R, (f w)⁻ := by
  simpa only [negSliceMeasure_eq_posSliceMeasure_neg, Pi.neg_apply, posPart_neg] using
    measureReal_posSliceMeasure hf.neg

/-- **The negative mass of a density bounded below.** If `f ≥ -g` almost everywhere on the closed
disc of radius `R`, for a function `g ≥ 0` integrable on it, the negative slice measure of `f` has
mass at most `(2π)⁻¹ ∫_{B_R} g`. The density `f` need not be measurable. -/
theorem measureReal_negSliceMeasure_le_of_neg_le (hg : IntegrableOn g (closedBall 0 R))
    (hg₀ : ∀ᵐ w ∂volume.restrict (closedBall 0 R), 0 ≤ g w)
    (h : ∀ᵐ w ∂volume.restrict (closedBall 0 R), -g w ≤ f w) :
    (negSliceMeasure f R).real univ ≤ (2 * π)⁻¹ * ∫ w in closedBall 0 R, g w := by
  have := isFiniteMeasure_posSliceMeasure hg
  have hle : negSliceMeasure f R ≤ posSliceMeasure g R := by
    rw [negSliceMeasure_def, posSliceMeasure_def]
    refine withDensity_mono ?_
    filter_upwards [h] with w hw
    refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (by positivity))
    exact sup_le ((neg_le.1 hw).trans (le_posPart _)) (posPart_nonneg _)
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (hle univ)).trans_eq ?_
  rw [← measureReal_def, measureReal_posSliceMeasure hg.aemeasurable]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hg₀] with w hw using posPart_eq_self.2 hw

/-- The negative mass of a density bounded below by a constant: if `f ≥ -c` almost everywhere on
the closed disc of radius `R ≥ 0`, with `c ≥ 0`, the negative slice measure of `f` has mass at most
`c R² / 2`. -/
theorem measureReal_negSliceMeasure_le_of_neg_const_le (hR : 0 ≤ R) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ᵐ w ∂volume.restrict (closedBall 0 R), -c ≤ f w) :
    (negSliceMeasure f R).real univ ≤ c * R ^ 2 / 2 := by
  refine (measureReal_negSliceMeasure_le_of_neg_le (g := fun _ ↦ c)
    (integrableOn_const measure_closedBall_lt_top.ne) (ae_of_all _ fun _ ↦ hc) h).trans_eq ?_
  have hvol : volume.real (closedBall (0 : ℂ) R) = π * R ^ 2 := by
    simp [measureReal_def, ENNReal.toReal_ofReal hR, mul_comm]
  rw [setIntegral_const, hvol, smul_eq_mul]
  field_simp

/-- **The integral against the normalized slice.** For a density `f` integrable on the closed disc
of radius `R` and a weight `h` continuous on it, the difference of the integrals of `h` against
the positive and negative slice measures is the integral of `h` against the normalized slice
`f dλ / 2π` on the disc. -/
theorem integral_posSliceMeasure_sub_integral_negSliceMeasure {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (hf : IntegrableOn f (closedBall 0 R)) {h : ℂ → F}
    (hh : ContinuousOn h (closedBall 0 R)) :
    ∫ w, h w ∂posSliceMeasure f R - ∫ w, h w ∂negSliceMeasure f R =
      (2 * π)⁻¹ • ∫ w in closedBall 0 R, f w • h w := by
  have hint {g : ℂ → ℝ} (hg : IntegrableOn g (closedBall 0 R)) :
      IntegrableOn (fun w ↦ (g w / (2 * π)) • h w) (closedBall 0 R) :=
    IntegrableOn.smul_continuousOn (hg.div_const _) hh (isCompact_closedBall 0 R)
  have hpos : IntegrableOn (fun w ↦ (f w)⁺) (closedBall 0 R) := hf.pos_part
  have hneg : IntegrableOn (fun w ↦ (f w)⁻) (closedBall 0 R) := hf.neg_part
  rw [integral_posSliceMeasure hf.aemeasurable, integral_negSliceMeasure hf.aemeasurable,
    ← integral_sub (hint hpos) (hint hneg), ← integral_smul]
  congr 1 with w
  rw [← sub_smul, ← sub_div, posPart_sub_negPart, smul_smul, div_eq_inv_mul]

/-- The total mass of the normalized slice: the difference of the masses of the positive and
negative slice measures is `(2π)⁻¹ ∫_{B_R} f`. -/
theorem measureReal_posSliceMeasure_sub_measureReal_negSliceMeasure
    (hf : IntegrableOn f (closedBall 0 R)) :
    (posSliceMeasure f R).real univ - (negSliceMeasure f R).real univ =
      (2 * π)⁻¹ * ∫ w in closedBall 0 R, f w := by
  have h := integral_posSliceMeasure_sub_integral_negSliceMeasure hf
    (h := fun _ ↦ (1 : ℝ)) continuousOn_const
  simpa using h

/-- The total variation of the normalized slice: the sum of the masses of the positive and
negative slice measures is `(2π)⁻¹ ∫_{B_R} |f|`. -/
theorem measureReal_posSliceMeasure_add_measureReal_negSliceMeasure
    (hf : IntegrableOn f (closedBall 0 R)) :
    (posSliceMeasure f R).real univ + (negSliceMeasure f R).real univ =
      (2 * π)⁻¹ * ∫ w in closedBall 0 R, |f w| := by
  have hpos : IntegrableOn (fun w ↦ (f w)⁺) (closedBall 0 R) := hf.pos_part
  have hneg : IntegrableOn (fun w ↦ (f w)⁻) (closedBall 0 R) := hf.neg_part
  rw [measureReal_posSliceMeasure hf.aemeasurable, measureReal_negSliceMeasure hf.aemeasurable,
    ← mul_add, ← integral_add hpos hneg]
  simp_rw [posPart_add_negPart]

/-! ### Integrals against slices -/

/-- **Integrals against slices are linear in the density.** For densities `f` and `g` integrable
on the closed disc of radius `R` and a weight `h` continuous on it, the integral of `h` against the
normalized slice of `f - g` is the difference of its integrals against the slices of `f` and
`g`. -/
theorem integral_posSliceMeasure_sub_integral_negSliceMeasure_sub {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (hf : IntegrableOn f (closedBall 0 R))
    (hg : IntegrableOn g (closedBall 0 R)) {h : ℂ → F} (hh : ContinuousOn h (closedBall 0 R)) :
    ∫ w, h w ∂posSliceMeasure (f - g) R - ∫ w, h w ∂negSliceMeasure (f - g) R =
      (∫ w, h w ∂posSliceMeasure f R - ∫ w, h w ∂negSliceMeasure f R) -
        (∫ w, h w ∂posSliceMeasure g R - ∫ w, h w ∂negSliceMeasure g R) := by
  have hint {u : ℂ → ℝ} (hu : IntegrableOn u (closedBall 0 R)) :
      IntegrableOn (fun w ↦ u w • h w) (closedBall 0 R) :=
    hu.smul_continuousOn hh (isCompact_closedBall 0 R)
  rw [integral_posSliceMeasure_sub_integral_negSliceMeasure hf hh,
    integral_posSliceMeasure_sub_integral_negSliceMeasure hg hh,
    integral_posSliceMeasure_sub_integral_negSliceMeasure (hf.sub hg) hh, ← smul_sub,
    ← integral_sub (hint hf) (hint hg)]
  simp only [Pi.sub_apply, sub_smul]

/-- **Integrals against a slice are bounded by its total variation.** For a density `f`
integrable on the closed disc of radius `R` and a weight `h` bounded by `C` on it, the integral
of `h` against the normalized slice of `f` is at most `C (2π)⁻¹ ∫_{B_R} |f|`. -/
theorem norm_integral_posSliceMeasure_sub_integral_negSliceMeasure_le {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (hf : IntegrableOn f (closedBall 0 R))
    {h : ℂ → F} {C : ℝ} (hC : ∀ w ∈ closedBall 0 R, ‖h w‖ ≤ C) :
    ‖∫ w, h w ∂posSliceMeasure f R - ∫ w, h w ∂negSliceMeasure f R‖ ≤
      C * ((2 * π)⁻¹ * ∫ w in closedBall 0 R, |f w|) := by
  have := isFiniteMeasure_posSliceMeasure hf
  have := isFiniteMeasure_negSliceMeasure hf
  rw [← measureReal_posSliceMeasure_add_measureReal_negSliceMeasure hf, mul_add]
  exact (norm_sub_le _ _).trans (add_le_add
    (norm_integral_le_of_measure_compl_eq_zero posSliceMeasure_compl_closedBall hC)
    (norm_integral_le_of_measure_compl_eq_zero negSliceMeasure_compl_closedBall hC))

/-- **A bound for the moments of a slice.** For a density `f` integrable on the closed disc of
radius `R`, if the positive and negative slice measures have masses differing by `m` and the
negative one has mass at most `δ`, then the moments `∫ wᵏ dμ⁺ - ∫ wᵏ dμ⁻` are at most
`(m + 2 δ) (max R 0)ᵏ`. -/
theorem norm_integral_pow_posSliceMeasure_sub_integral_pow_negSliceMeasure_le
    (hf : IntegrableOn f (closedBall 0 R)) {m δ : ℝ}
    (hm : (posSliceMeasure f R).real univ - (negSliceMeasure f R).real univ = m)
    (hδ : (negSliceMeasure f R).real univ ≤ δ) (k : ℕ) :
    ‖∫ w, w ^ k ∂posSliceMeasure f R - ∫ w, w ^ k ∂negSliceMeasure f R‖ ≤
      (m + 2 * δ) * max R 0 ^ k := by
  have := isFiniteMeasure_posSliceMeasure hf
  have := isFiniteMeasure_negSliceMeasure hf
  have hball : (closedBall (0 : ℂ) (max R 0))ᶜ ⊆ (closedBall 0 R)ᶜ :=
    compl_subset_compl.2 (closedBall_subset_closedBall (le_max_left R 0))
  refine (norm_integral_pow_sub_le (measure_mono_null hball posSliceMeasure_compl_closedBall)
    (measure_mono_null hball negSliceMeasure_compl_closedBall) k).trans
    (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (le_max_right R 0) k))
  linarith

/-! ### Domination of the positive slice measure -/

/-- **The positive slice measure is dominated under perturbation.** The positive slice measure of
`f` is at most that of `g` plus that of `|f - g|`, since `f⁺ ≤ g⁺ + |f - g|`. -/
theorem posSliceMeasure_le_add_posSliceMeasure_abs_sub
    (hg : AEMeasurable g (volume.restrict (closedBall 0 R))) :
    posSliceMeasure f R ≤ posSliceMeasure g R + posSliceMeasure (fun w ↦ |f w - g w|) R := by
  refine Measure.le_iff.2 fun s hs ↦ ?_
  simp only [posSliceMeasure_def, FunLike.coe_add, Pi.add_apply, withDensity_apply _ hs]
  have hgm : AEMeasurable (fun w ↦ ENNReal.ofReal ((g w)⁺ / (2 * π)))
      ((volume.restrict (closedBall 0 R)).restrict s) :=
    (((continuous_posPart.measurable.comp_aemeasurable hg).div_const _).ennreal_ofReal).restrict
  rw [← lintegral_add_left' hgm]
  refine lintegral_mono fun w ↦ ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_div]
  refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (by positivity))
  rw [posPart_eq_self.2 (abs_nonneg _)]
  exact sup_le (by linarith [le_posPart (g w), le_abs_self (f w - g w)]) (by positivity)

/-- **Integrals against the positive slice measure under perturbation.** For densities `f` and `g`
integrable on the closed disc of radius `R`, and a continuous weight `0 ≤ F ≤ C` on that disc, the
integral of `F` against the positive slice measure of `f` exceeds that against the positive slice
measure of `g` by at most `C (2π)⁻¹ ∫_{B_R} |f - g|`. -/
theorem integral_posSliceMeasure_le_integral_posSliceMeasure_add
    (hf : IntegrableOn f (closedBall 0 R)) (hg : IntegrableOn g (closedBall 0 R)) {F : ℂ → ℝ}
    (hF : ContinuousOn F (closedBall 0 R)) (hF₀ : ∀ w ∈ closedBall 0 R, 0 ≤ F w) {C : ℝ}
    (hC : ∀ w ∈ closedBall 0 R, F w ≤ C) :
    ∫ w, F w ∂posSliceMeasure f R ≤
      ∫ w, F w ∂posSliceMeasure g R + C * ((2 * π)⁻¹ * ∫ w in closedBall 0 R, |f w - g w|) := by
  set d := fun w ↦ |f w - g w|
  have hd : IntegrableOn d (closedBall 0 R) := (hf.sub hg).abs
  have := isFiniteMeasure_posSliceMeasure hd
  have hgF := integrable_posSliceMeasure hg hF
  have hdF := integrable_posSliceMeasure hd hF
  refine (integral_mono_measure (posSliceMeasure_le_add_posSliceMeasure_abs_sub hg.aemeasurable)
    ((show ∀ᵐ w ∂posSliceMeasure g R + posSliceMeasure d R, w ∈ closedBall (0 : ℂ) R from
      mem_ae_iff.2 (show (posSliceMeasure g R + posSliceMeasure d R) (closedBall 0 R)ᶜ = 0 by
        simp)).mono hF₀)
    (hgF.add_measure hdF)).trans ?_
  rw [integral_add_measure hgF hdF]
  gcongr
  -- Against `μ_d⁺`, of mass `(2π)⁻¹ ∫_{B_R} |f - g|`, the weight is at most `C`.
  have hbd (w : ℂ) (hw : w ∈ closedBall 0 R) : ‖F w‖ ≤ C := by
    rw [Real.norm_of_nonneg (hF₀ w hw)]
    exact hC w hw
  have hmass : (posSliceMeasure d R).real univ = (2 * π)⁻¹ * ∫ w in closedBall 0 R, d w := by
    rw [measureReal_posSliceMeasure hd.aemeasurable]
    simp [d]
  rw [← hmass]
  exact (Real.le_norm_self _).trans
    (norm_integral_le_of_measure_compl_eq_zero posSliceMeasure_compl_closedBall hbd)

/-! ### The compact moment lemma for slices -/

/-- **The compact moment lemma for slices.** For every accuracy `ε > 0` there is a tolerance
`δ > 0`, depending only on `m`, `R` and `ε`, with the following property. Let `f` be a density
integrable on the closed disc of radius `R`, and suppose that the normalized slice `f dλ / 2π` on
that disc has total mass `m`, negative mass at most `δ`, and Newton variance `∫ |P(w)|² dμ⁺(w)` at
most `δ`, where `P` is the Newton polynomial of degree `m` of its moments. Then for every
`1`-Lipschitz `g : ℂ → ℝ` bounded by `1`, the integral of `g` against the normalized slice is
within `ε` of the sum of `g` over the roots of `P`. -/
theorem exists_forall_abs_setIntegral_mul_sub_sum_roots_le (m : ℕ) (R : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ f : ℂ → ℝ, IntegrableOn f (closedBall 0 R) →
      (posSliceMeasure f R).real univ - (negSliceMeasure f R).real univ = m →
      (negSliceMeasure f R).real univ ≤ δ →
      ∫ w, ‖(newtonPolynomial (fun k ↦ ∫ w, w ^ k ∂posSliceMeasure f R -
        ∫ w, w ^ k ∂negSliceMeasure f R) m).eval w‖ ^ 2 ∂posSliceMeasure f R ≤ δ →
      ∀ g : ℂ → ℝ, LipschitzWith 1 g → (∀ w, |g w| ≤ 1) →
        |(2 * π)⁻¹ * (∫ w in closedBall 0 R, f w * g w) -
          ((newtonPolynomial (fun k ↦ ∫ w, w ^ k ∂posSliceMeasure f R -
            ∫ w, w ^ k ∂negSliceMeasure f R) m).roots.map g).sum| ≤ ε := by
  obtain ⟨δ, hδ, h⟩ := exists_forall_abs_integral_sub_sum_roots_le m R hε
  refine ⟨δ, hδ, fun f hf hmass hneg hvar g hg hg₁ ↦ ?_⟩
  have := isFiniteMeasure_posSliceMeasure hf
  have := isFiniteMeasure_negSliceMeasure hf
  have hint := integral_posSliceMeasure_sub_integral_negSliceMeasure hf hg.continuous.continuousOn
  simp only [smul_eq_mul] at hint
  rw [← hint]
  exact h _ _ posSliceMeasure_compl_closedBall negSliceMeasure_compl_closedBall hmass hneg hvar
    g hg hg₁

/-! ### Mass and negative mass of the slices of the cutoff current -/

/-- **The slice has integer mass.** If the cutoff is `1` along `σ` of the boundary circle of the
closed disc of radius `R`, the total mass `μ⁺(ℂ) - μ⁻(ℂ)` of the normalized slice of the cutoff
current is the winding number of `α ∘ σ` around that circle, an integer. -/
theorem exists_int_measureReal_posSliceMeasure_sub (hR : 0 ≤ R) (hα : ContDiff ℝ 2 α)
    (hb : ContDiff ℝ 1 b) (hχ : ContDiff ℝ 1 χ) (hχ₀ : χ =ᶠ[𝓝 0] 0) (hσ : ContDiff ℝ 2 σ)
    (hbd : ∀ θ, χ (normSq (α (σ (circleMap 0 R θ)))) = 1) :
    ∃ n : ℤ, Contour.windingNumber (α ∘ σ ∘ circleMap 0 R) (-π) π 0 = n ∧
      (posSliceMeasure (sliceDensity χ b α σ) R).real univ -
        (negSliceMeasure (sliceDensity χ b α σ) R).real univ = n := by
  obtain ⟨n, hn, hint⟩ :=
    exists_int_integral_cutoffCurrent_comp_closedBall (b := b) hR hα hb hχ hχ₀ hσ hbd
  refine ⟨n, hn, ?_⟩
  rw [measureReal_posSliceMeasure_sub_measureReal_negSliceMeasure
    ((continuous_sliceDensity hα hb hχ hχ₀ hσ).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 R))]
  simp only [sliceDensity_def, hint]
  field_simp

section AlmostComplex

variable [FiniteDimensional ℝ E] (J : AlmostComplexStructure E)

/-- **Negative mass of the slice.** Let `σ` be a `C²` disc, `J`-holomorphic on the closed disc of
radius `R`, `dσ(i) = J dσ(1)`, and suppose that along it the cutoff satisfies `0 ≤ χ ≤ 1` and
`0 ≤ χ' ≤ M`, the curvature `i F_a = -db` satisfies `i F_a(v, J v) ≥ -K |v|²` for `v = dσ(1)`,
with `K ≥ 0`, and `|∂bar_a α| ≤ D`. Then the negative slice measure has mass at most
`(K + 2 M D²) / 2π` times the directional energy `∫_{B_R} |dσ(1)|²`. -/
theorem measureReal_negSliceMeasure_le (hα : ContDiff ℝ 2 α) (hb : ContDiff ℝ 1 b)
    (hχ : ContDiff ℝ 1 χ) (hχ₀ : χ =ᶠ[𝓝 0] 0) (hσ : ContDiff ℝ 2 σ) {K M D : ℝ}
    (hχ₁ : ∀ w ∈ closedBall (0 : ℂ) R, χ (normSq (α (σ w))) ∈ Icc 0 1)
    (hχ' : ∀ w ∈ closedBall (0 : ℂ) R, deriv χ (normSq (α (σ w))) ∈ Icc 0 M) (hK : 0 ≤ K)
    (hJ : ∀ w ∈ closedBall (0 : ℂ) R, fderiv ℝ σ w I = J (fderiv ℝ σ w 1))
    (hF : ∀ w ∈ closedBall (0 : ℂ) R, -K * ‖fderiv ℝ σ w 1‖ ^ 2 ≤
      -extDeriv b (σ w) ![fderiv ℝ σ w 1, J (fderiv ℝ σ w 1)])
    (hD : ∀ w ∈ closedBall (0 : ℂ) R, ‖covariantDBar J b α (σ w)‖ ≤ D) :
    (negSliceMeasure (sliceDensity χ b α σ) R).real univ ≤
      (K + 2 * M * D ^ 2) / (2 * π) * ∫ w in closedBall 0 R, ‖fderiv ℝ σ w 1‖ ^ 2 := by
  have hσ' : Continuous fun w ↦ ‖fderiv ℝ σ w 1‖ ^ 2 :=
    ((hσ.continuous_fderiv two_ne_zero).clm_apply continuous_const).norm.pow 2
  have hneg := integral_negPart_cutoffCurrent_compContinuousLinearMap_le J
    (s := closedBall 0 R) measurableSet_closedBall (fun _ _ ↦ hα.contDiffAt)
    (fun _ _ ↦ hb.differentiable one_ne_zero _)
    (fun _ _ ↦ hχ.differentiable one_ne_zero _) hχ₀ hχ₁ hχ' hK hJ hF hD
    (hσ'.continuousOn.integrableOn_compact (isCompact_closedBall 0 R))
  rw [measureReal_negSliceMeasure (continuous_sliceDensity hα hb hχ hχ₀ hσ).aemeasurable,
    div_eq_inv_mul, mul_assoc]
  simp only [sliceDensity_def]
  exact mul_le_mul_of_nonneg_left hneg (by positivity)

/-- **The negative mass of a slice of bounded derivative.** Under the bounds of
`TauCeti.SeibergWitten.measureReal_negSliceMeasure_le` along a map `σ` with `dσ(i) = J dσ(1)`, if
moreover `|dσ(1)| ≤ L` on the closed disc of radius `R ≥ 0`, the negative slice measure has mass at
most `(K + 2 M D²) L² R² / 2`. For a dilated disc `w ↦ F(a • w)` with `|dF(1)| ≤ K'` on the disc of
radius `|a| R` one may take `L = |a| K'`, so the negative mass is `O(a²)`. -/
theorem measureReal_negSliceMeasure_le_of_norm_le (hR : 0 ≤ R) (hα : ContDiff ℝ 2 α)
    (hb : Differentiable ℝ b) (hχ : Differentiable ℝ χ) (hχ₀ : χ =ᶠ[𝓝 0] 0) {K M D L : ℝ}
    (hχ₁ : ∀ w ∈ closedBall (0 : ℂ) R, χ (normSq (α (σ w))) ∈ Icc 0 1)
    (hχ' : ∀ w ∈ closedBall (0 : ℂ) R, deriv χ (normSq (α (σ w))) ∈ Icc 0 M) (hK : 0 ≤ K)
    (hJ : ∀ w ∈ closedBall (0 : ℂ) R, fderiv ℝ σ w I = J (fderiv ℝ σ w 1))
    (hF : ∀ w ∈ closedBall (0 : ℂ) R, -K * ‖fderiv ℝ σ w 1‖ ^ 2 ≤
      -extDeriv b (σ w) ![fderiv ℝ σ w 1, J (fderiv ℝ σ w 1)])
    (hD : ∀ w ∈ closedBall (0 : ℂ) R, ‖covariantDBar J b α (σ w)‖ ≤ D)
    (hL : ∀ w ∈ closedBall (0 : ℂ) R, ‖fderiv ℝ σ w 1‖ ≤ L) :
    (negSliceMeasure (sliceDensity χ b α σ) R).real univ ≤
      (K + 2 * M * D ^ 2) * L ^ 2 * R ^ 2 / 2 := by
  have hM : 0 ≤ M := (hχ' 0 (mem_closedBall_self hR)).1.trans (hχ' 0 (mem_closedBall_self hR)).2
  refine measureReal_negSliceMeasure_le_of_neg_const_le hR (by positivity) ?_
  filter_upwards [ae_restrict_mem measurableSet_closedBall] with w hw
  rw [sliceDensity_def]
  refine le_trans ?_ (neg_mul_le_cutoffCurrent_compContinuousLinearMap J (hJ w hw) hα.contDiffAt
    (hb _) (hχ _) hχ₀ (hχ₁ w hw) (hχ' w hw) hK (hF w hw) (hD w hw))
  rw [neg_mul, neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hL w hw) 2) (by positivity)

end AlmostComplex

/-! ### The slices of the normal discs of a tube -/

section Tube

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {b : X × ℂ → (X × ℂ) [⋀^Fin 1]→L[ℝ] ℝ} {α : X × ℂ → ℂ}

/-- The slice density of the normal disc `w ↦ (z, w)` is the coefficient of the cutoff current on
the fibre frame `((0, 1), (0, i))`. -/
@[simp]
theorem sliceDensity_prodMk (z : X) (w : ℂ) :
    sliceDensity χ b α (Prod.mk z) w = cutoffCurrent χ b α (z, w) ![(0, 1), (0, I)] := by
  simpa using sliceDensity_const_add_apply χ b α (z, 0) (ContinuousLinearMap.inr ℝ X ℂ) w

/-- **The positive slice measure is the positive part of the normalized slice.** If the cutoff
current vanishes on the normal fibre over `z` outside the closed disc of radius `R`, the positive
slice measure of the normal disc over `z` is the measure with density the positive part of the
slice of the normalized current `Θ / 2π`. -/
theorem posSliceMeasure_sliceDensity_prodMk {z : X}
    (hΘ : ∀ w ∉ closedBall (0 : ℂ) R, cutoffCurrent χ b α (z, w) = 0) :
    posSliceMeasure (sliceDensity χ b α (Prod.mk z)) R = volume.withDensity fun w ↦
      ENNReal.ofReal (((2 * π)⁻¹ • cutoffCurrent χ b α) (z, w) ![(0, 1), (0, I)]) := by
  rw [posSliceMeasure_eq_withDensity fun w hw ↦ by simp [hΘ w hw]]
  simp [div_eq_inv_mul]

/-- **The negative slice measure is the negative part of the normalized slice.** If the cutoff
current vanishes on the normal fibre over `z` outside the closed disc of radius `R`, the negative
slice measure of the normal disc over `z` is the measure with density the negative part of the
slice of the normalized current `Θ / 2π`. -/
theorem negSliceMeasure_sliceDensity_prodMk {z : X}
    (hΘ : ∀ w ∉ closedBall (0 : ℂ) R, cutoffCurrent χ b α (z, w) = 0) :
    negSliceMeasure (sliceDensity χ b α (Prod.mk z)) R = volume.withDensity fun w ↦
      ENNReal.ofReal (-((2 * π)⁻¹ • cutoffCurrent χ b α) (z, w) ![(0, 1), (0, I)]) := by
  rw [negSliceMeasure_eq_withDensity fun w hw ↦ by simp [hΘ w hw]]
  simp [div_eq_inv_mul]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **The moments of the normalized slices are the slice moments of `Θ / 2π`.** If `α` is `C²`,
`b` is `C¹`, the cutoff `χ` is `C¹` and vanishes near `0`, and the cutoff current vanishes outside
the tube `X × closedBall 0 R`, then over every base point `z` the moments of the positive and
negative slice measures of the normal disc differ by the slice moment of the normalized current
`Θ / 2π`, for every continuous weight `g`. -/
theorem integral_posSliceMeasure_sub_integral_negSliceMeasure_sliceDensity_prodMk
    (hα : ContDiff ℝ 2 α) (hb : ContDiff ℝ 1 b) (hχ : ContDiff ℝ 1 χ) (hχ₀ : χ =ᶠ[𝓝 0] 0)
    (hΘ : ∀ z, ∀ w ∉ closedBall (0 : ℂ) R, cutoffCurrent χ b α (z, w) = 0) (z : X) {g : ℂ → F}
    (hg : Continuous g) :
    ∫ w, g w ∂posSliceMeasure (sliceDensity χ b α (Prod.mk z)) R -
        ∫ w, g w ∂negSliceMeasure (sliceDensity χ b α (Prod.mk z)) R =
      sliceMoment ((2 * π)⁻¹ • cutoffCurrent χ b α) g z := by
  rw [posSliceMeasure_sliceDensity_prodMk (hΘ z), negSliceMeasure_sliceDensity_prodMk (hΘ z)]
  exact integral_withDensity_sub_integral_withDensity_eq_sliceMoment (isCompact_closedBall 0 R)
    (continuous_const.smul (continuous_cutoffCurrent hα hb hχ hχ₀))
    (fun z w hw ↦ by simp [hΘ z w hw]) z hg

/-- **The flux of the normalized slice is its mass.** Under the hypotheses of
`TauCeti.SeibergWitten.integral_posSliceMeasure_sub_integral_negSliceMeasure_sliceDensity_prodMk`,
the flux of the slice of `Θ / 2π` over `z` is the mass of the positive slice measure minus that of
the negative one. -/
theorem integral_slice_eq_measureReal_posSliceMeasure_sub_measureReal_negSliceMeasure
    (hα : ContDiff ℝ 2 α) (hb : ContDiff ℝ 1 b) (hχ : ContDiff ℝ 1 χ) (hχ₀ : χ =ᶠ[𝓝 0] 0)
    (hΘ : ∀ z, ∀ w ∉ closedBall (0 : ℂ) R, cutoffCurrent χ b α (z, w) = 0) (z : X) :
    ∫ w, ((2 * π)⁻¹ • cutoffCurrent χ b α) (z, w) ![(0, 1), (0, I)] =
      (posSliceMeasure (sliceDensity χ b α (Prod.mk z)) R).real univ -
        (negSliceMeasure (sliceDensity χ b α (Prod.mk z)) R).real univ := by
  rw [posSliceMeasure_sliceDensity_prodMk (hΘ z), negSliceMeasure_sliceDensity_prodMk (hΘ z)]
  exact (measureReal_withDensity_sub_measureReal_withDensity_eq_integral (isCompact_closedBall 0 R)
    (continuous_const.smul (continuous_cutoffCurrent hα hb hχ hχ₀))
    (fun z w hw ↦ by simp [hΘ z w hw]) z).symm

/-- **The negative mass of the normalized slice.** The mass of the negative part of the slice of
`Θ / 2π` over `z` is the mass of the negative slice measure, when the cutoff current vanishes on
the fibre over `z` outside the closed disc of radius `R`. -/
theorem integral_max_neg_slice_eq_measureReal_negSliceMeasure (hα : ContDiff ℝ 2 α)
    (hb : ContDiff ℝ 1 b) (hχ : ContDiff ℝ 1 χ) (hχ₀ : χ =ᶠ[𝓝 0] 0) {z : X}
    (hΘ : ∀ w ∉ closedBall (0 : ℂ) R, cutoffCurrent χ b α (z, w) = 0) :
    ∫ w, max (-((2 * π)⁻¹ • cutoffCurrent χ b α) (z, w) ![(0, 1), (0, I)]) 0 =
      (negSliceMeasure (sliceDensity χ b α (Prod.mk z)) R).real univ := by
  rw [negSliceMeasure_sliceDensity_prodMk hΘ]
  exact (measureReal_withDensity_slice (continuous_const.smul
    (continuous_cutoffCurrent hα hb hχ hχ₀)) z continuous_neg).symm

/-- **Integrals against the positive slice measure.** Integrating a weight `g` against the
positive slice measure over `z` is integrating it against the positive part of the slice of
`Θ / 2π`, when the cutoff current vanishes on the fibre over `z` outside the closed disc of
radius `R`. -/
theorem integral_posSliceMeasure_sliceDensity_prodMk (hα : ContDiff ℝ 2 α) (hb : ContDiff ℝ 1 b)
    (hχ : ContDiff ℝ 1 χ) (hχ₀ : χ =ᶠ[𝓝 0] 0) {z : X}
    (hΘ : ∀ w ∉ closedBall (0 : ℂ) R, cutoffCurrent χ b α (z, w) = 0) (g : ℂ → F) :
    ∫ w, g w ∂posSliceMeasure (sliceDensity χ b α (Prod.mk z)) R =
      ∫ w, max (((2 * π)⁻¹ • cutoffCurrent χ b α) (z, w) ![(0, 1), (0, I)]) 0 • g w := by
  rw [posSliceMeasure_sliceDensity_prodMk hΘ]
  exact integral_withDensity_slice (continuous_const.smul
    (continuous_cutoffCurrent hα hb hχ hχ₀)) z continuous_id g

end Tube

end TauCeti.SeibergWitten
