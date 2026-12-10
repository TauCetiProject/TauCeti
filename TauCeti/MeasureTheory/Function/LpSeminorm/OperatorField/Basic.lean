/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import TauCeti.MeasureTheory.Function.StronglyMeasurable.OperatorField
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Multilinear

/-!
# The `eLpNorm` of an operator field through measurable unit vector fields

Over a densely normed field, the extended seminorm `eLpNorm G r μ` of an almost everywhere
strongly measurable operator field `G : S → E →L[𝕜] F` is the supremum of the extended
seminorms `eLpNorm (fun s ↦ G s (x s)) r μ` over strongly measurable, countably valued fields
`x` of vectors of norm at most one
(`MeasureTheory.AEStronglyMeasurable.eLpNorm_le_of_forall_eLpNorm_apply_le`).

Taking `F` to be the scalar field, this tests a strongly measurable family of functionals
against measurable unit vector fields. When the canonical embedding of a normed space into its
bidual is isometric, in particular over `ℝ` or `ℂ`, it also tests a vector-valued function
against measurable fields of functionals. Dually, over `ℝ` or `ℂ` the norm of a vector-valued
function `k` is read, up to any factor `c < 1`, by a strongly measurable field of functionals of
norm at most one, and pairing with this field is a linear map to scalar functions that does not
increase any extended seminorm `eLpNorm · r μ`
(`MeasureTheory.AEEqFun.exists_linearMap_eLpNorm_le`).
These are the pointwise test functions used to compute the norm of the integral pairing between
Bochner spaces `Lᵖ(μ; X)` and `L^q(μ; X⋆)`.

On an inner product space it is enough to test against the vectors of an orthonormal basis, up to
a sum: for `1 ≤ p`, `eLpNorm G p μ ≤ ∑ i, eLpNorm (fun s ↦ G s (b i)) p μ`
(`MeasureTheory.AEStronglyMeasurable.eLpNorm_le_sum_eLpNorm_apply`).

An operator field whose orbits obey essential bounds `‖A s x‖ ≤ C ‖x‖`, with a null set depending
on `x`, sends `Lᵖ` functions to `Lᵖ` functions as soon as its orbits are almost everywhere
strongly measurable (`MeasureTheory.MemLp.clm_apply_of_forall`); the field need not be measurable
for the operator norm.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Proposition 1.3.1.
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory

variable {S 𝕜 E F : Type*} [MeasurableSpace S] {μ : Measure S}
  [DenselyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **Norming an operator field by measurable unit vector fields.** If the extended seminorm
`eLpNorm (fun s ↦ G s (x s)) r μ` is at most `C` for every strongly measurable, countably valued
`x : S → E` with `‖x s‖ ≤ 1`, then `eLpNorm G r μ ≤ C` for the almost everywhere strongly
measurable operator field `G`. -/
theorem AEStronglyMeasurable.eLpNorm_le_of_forall_eLpNorm_apply_le {G : S → E →L[𝕜] F}
    (hG : AEStronglyMeasurable G μ) {r C : ℝ≥0∞}
    (hC : ∀ x : S → E, StronglyMeasurable x → (range x).Countable → (∀ s, ‖x s‖ ≤ 1) →
      eLpNorm (fun s ↦ G s (x s)) r μ ≤ C) :
    eLpNorm G r μ ≤ C := by
  refine ENNReal.le_of_forall_lt_one_mul_le fun a ha ↦ ?_
  obtain ⟨x, hx, hxc, hx1, hGx⟩ := hG.exists_stronglyMeasurable_almost_norming
    (ENNReal.toReal_lt_of_lt_ofReal (by simpa using ha))
  calc a * eLpNorm G r μ = eLpNorm (fun s ↦ a * ‖G s‖ₑ) r μ := by
        rw [eLpNorm_const_mul_ennreal hG.eNorm.aestronglyMeasurable, eLpNorm_eNorm G hG]
    _ ≤ eLpNorm (fun s ↦ G s (x s)) r μ := eLpNorm_mono_eNorm_ae
        (hG.eNorm.const_mul a).aestronglyMeasurable <| hGx.mono fun s hs ↦ by
        simpa only [eNorm_eq_self, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ofReal_norm,
          ENNReal.ofReal_toReal ha.ne_top] using ENNReal.ofReal_le_ofReal hs
    _ ≤ C := hC x hx hxc hx1

section OrthonormalBasis

variable {𝕜 E F ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [Fintype ι]

/-- For `1 ≤ p`, the `Lᵖ` seminorm of an almost everywhere strongly measurable field `G` of linear
maps on an inner product space is at most the sum of the `Lᵖ` seminorms of its values on the
vectors of an orthonormal basis `b`. -/
theorem AEStronglyMeasurable.eLpNorm_le_sum_eLpNorm_apply {G : S → E →L[𝕜] F}
    (hG : AEStronglyMeasurable G μ) (b : OrthonormalBasis ι 𝕜 E) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm G p μ ≤ ∑ i, eLpNorm (fun s ↦ G s (b i)) p μ :=
  calc eLpNorm G p μ ≤ eLpNorm (∑ i, fun s ↦ ‖G s (b i)‖) p μ := by
        refine eLpNorm_mono hG fun s ↦ ?_
        rw [Finset.sum_apply, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
        exact (G s).opNorm_le_sum_norm_apply_orthonormalBasis b
    _ ≤ ∑ i, eLpNorm (fun s ↦ ‖G s (b i)‖) p μ := eLpNorm_sum_le hp
    _ = ∑ i, eLpNorm (fun s ↦ G s (b i)) p μ := Finset.sum_congr rfl fun i _ ↦
        eLpNorm_norm _ (hG.apply_continuousLinearMap (b i))

end OrthonormalBasis

/-- Up to a factor `c < 1`, the norm of a vector-valued function `k` is read by a strongly
measurable field of functionals of norm at most one, and pairing with this field is a linear map to
scalar functions that does not increase any `Lʳ` norm. -/
theorem AEEqFun.exists_linearMap_eLpNorm_le (𝕜 : Type*) {Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (k : S →ₘ[μ] Y) {c : ℝ} (hc : c < 1) :
    ∃ Γ : (S →ₘ[μ] Y) →ₗ[𝕜] (S →ₘ[μ] 𝕜), (∀ g r, eLpNorm (Γ g) r μ ≤ eLpNorm g r μ) ∧
      ∀ᵐ t ∂μ, c * ‖k t‖ ≤ ‖Γ k t‖ := by
  obtain ⟨y, hy, -, hy1, hyk⟩ := AEStronglyMeasurable.exists_stronglyMeasurable_almost_norming
    ((NormedSpace.inclusionInDoubleDualLi 𝕜).continuous.comp_aestronglyMeasurable
      k.aestronglyMeasurable) hc
  have hm (g : S →ₘ[μ] Y) : AEStronglyMeasurable (fun t ↦ y t (g t)) μ :=
    (ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 Y)).aestronglyMeasurable_comp₂ hy.aestronglyMeasurable
      g.aestronglyMeasurable
  refine ⟨{ toFun g := AEEqFun.mk _ (hm g)
            map_add' g₁ g₂ := AEEqFun.ext ?_
            map_smul' a g := AEEqFun.ext ?_ }, fun g r ↦ ?_, ?_⟩
  · filter_upwards [AEEqFun.coeFn_mk _ (hm (g₁ + g₂)), AEEqFun.coeFn_add g₁ g₂,
      AEEqFun.coeFn_add (AEEqFun.mk _ (hm g₁)) (AEEqFun.mk _ (hm g₂)),
      AEEqFun.coeFn_mk _ (hm g₁), AEEqFun.coeFn_mk _ (hm g₂)] with t h h₁₂ h' h₁ h₂
    rw [h, h', Pi.add_apply, h₁, h₂, h₁₂, Pi.add_apply, map_add]
  · filter_upwards [AEEqFun.coeFn_mk _ (hm (a • g)), AEEqFun.coeFn_smul a g,
      AEEqFun.coeFn_smul a (AEEqFun.mk _ (hm g)), AEEqFun.coeFn_mk _ (hm g)] with t h ha h' hg
    rw [RingHom.id_apply, h, h', Pi.smul_apply, hg, ha, Pi.smul_apply, map_smul]
  · rw [LinearMap.coe_mk, AddHom.coe_mk, eLpNorm_congr_ae (AEEqFun.coeFn_mk _ (hm g))]
    exact eLpNorm_mono (hm g) fun t ↦ ((y t).le_of_opNorm_le (hy1 t) (g t)).trans_eq (one_mul _)
  · filter_upwards [hyk, AEEqFun.coeFn_mk _ (hm k)] with t ht hk
    rw [LinearMap.coe_mk, AddHom.coe_mk, hk, ← NormedSpace.dual_def 𝕜 Y,
      ← (NormedSpace.inclusionInDoubleDualLi 𝕜).norm_map (k t)]
    exact ht

section Orbitwise

variable {S 𝕜 E F : Type*} [MeasurableSpace S] {μ : Measure S} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- An operator field whose orbits `s ↦ A s x` are almost everywhere strongly measurable and
bounded by `C * ‖x‖` almost everywhere sends `Lᵖ` functions to `Lᵖ` functions. The exceptional
null set of the bound may depend on the vector `x`, and the field need not be measurable for the
operator norm. -/
theorem MemLp.clm_apply_of_forall {p : ℝ≥0∞} {u : S → E} (hu : MemLp u p μ)
    {A : S → E →L[𝕜] F} (hA : ∀ x, AEStronglyMeasurable (fun s ↦ A s x) μ) {C : ℝ}
    (hC : ∀ x, ∀ᵐ s ∂μ, ‖A s x‖ ≤ C * ‖x‖) :
    MemLp (fun s ↦ A s (u s)) p μ :=
  hu.of_le_mul (hu.aestronglyMeasurable.clm_apply_of_forall hA)
    (hu.aestronglyMeasurable.ae_norm_clm_apply_le_of_forall (c := fun _ ↦ C) hC)

end Orbitwise

end MeasureTheory
