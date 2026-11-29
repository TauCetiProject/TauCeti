/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.Normed.Operator.Norming
public import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.Duality
public import TauCeti.MeasureTheory.Function.Lp.Linfty.Sigma
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Operator.LpMultiplication
import TauCeti.MeasureTheory.Function.LpSeminorm.OperatorField
import TauCeti.MeasureTheory.Function.StronglyMeasurable.FiniteSupport

/-!
# The integral pairing between Bochner spaces

For Hölder conjugate exponents `1 ≤ p, q ≤ ∞` and a normed space `X`, the integral pairing
`⟨f, g⟩ = ∫ g s (f s) dμ` of `f ∈ Lᵖ(μ; X)` with `g ∈ L^q(μ; X⋆)` gives the canonical contraction

`TauCeti.bochnerDualMap 𝕜 X μ p q : L^q(μ; X⋆) →L[𝕜] (Lᵖ(μ; X))⋆`,

defined with its evaluation and naturality lemmas in `TauCeti.MeasureTheory.Function.Holder`.
This file computes norms through this pairing, for `𝕜 = ℝ` or `ℂ`.

* `TauCeti.norm_bochnerDualMap_of_ne_top` and `TauCeti.norm_bochnerDualMap`: the map is an
  isometry when `q < ∞`, on an arbitrary measure space, and for all conjugate exponents on a
  σ-finite measure space. In particular its range is closed.
* `TauCeti.norm_bochnerDualMap_linftySigma`,
  `TauCeti.isometry_bochnerDualMap_comp_subtypeL_linftySigma` and
  `TauCeti.isClosed_range_bochnerDualMap_comp_subtypeL_linftySigma`: at `p = 1`, `q = ∞`, the map
  is isometric, with closed range, on an arbitrary measure space when restricted to the
  support-restricted space `TauCeti.linftySigma`.
* `TauCeti.norm_le_of_dual_pairing_bound_of_ne_top` and `TauCeti.norm_le_of_dual_pairing_bound`:
  conversely, the functions in `L^q(μ; X⋆)` norm `Lᵖ(μ; X)`, when `p < ∞` on an arbitrary measure
  space and for all conjugate exponents on a σ-finite measure space.
* `TauCeti.norm_le_of_dual_pairing_bound_linftySigma` and
  `TauCeti.norm_le_of_linftySigma_pairing_bound`: on an arbitrary measure space, `L¹(μ; X⋆)`
  norms `TauCeti.linftySigma 𝕜 X μ`, and `TauCeti.linftySigma 𝕜 X⋆ μ` norms `L¹(μ; X)`.
* `TauCeti.bochnerDualMap_inclusionInDoubleDual_compLp_apply`: pairing `g` with `f` is pairing
  the bidual image of `f` with `g`.
* `ContinuousLinearMap.norm_le_norm_lpPairing_apply_of_ne_top` and
  `ContinuousLinearMap.norm_le_norm_lpPairing_apply`: more generally, for a continuous bilinear
  form `B : E →L[𝕜] F →L[𝕜] 𝕜` that norms `E`, in the sense that `‖e‖ ≤ ‖B e‖` for every `e`,
  the pairings `B.lpPairing μ p q g` norm `g ∈ Lᵖ(μ; E)`, when `p < ∞` on an arbitrary measure
  space and for all conjugate exponents on a σ-finite measure space. Taking for `B` the evaluation
  pairing of a norming subspace `Y ⊆ X⋆` with `X` shows that `L^q(μ; Y)` norms `Lᵖ(μ; X)`.

## Implementation notes

The isometry theorems reduce to the scalar norming theorems for `Lᵖ(μ)` against simple test
functions, such as `MeasureTheory.MemLp.eLpNorm_le_of_forall_enorm_integral_mul_le`. The strongly
measurable almost norming vectors of
`MeasureTheory.AEStronglyMeasurable.exists_stronglyMeasurable_almost_norming` turn `g` into the
scalar function `s ↦ g s (x s)`, whose `L^q` norm is almost that of `g` and is normed by the scalar
test functions `φ` through the vector test functions `φ • x`. The norming statements are the
isometry theorems for `X⋆` with the exponents exchanged, applied to the image of `f` in
`Lᵖ(μ; X⋆⋆)` under the isometric embedding into the bidual
(`TauCeti.bochnerDualMap_inclusionInDoubleDual_compLp_apply`). To test `f ∈ L¹(μ; X)` against
`TauCeti.linftySigma`, a test function in `L∞(μ; X⋆)` is cut down, by
`MeasureTheory.Lp.indicatorMultiplication`, to a measurable set on which `μ` is σ-finite and off
which `f` vanishes.

For a general norming bilinear form `B` and `p < ∞`, simple functions are dense in `Lᵖ(μ; E)`, and
a simple `g` is tested against `σ • u`, where `u` is a simple function with `‖u‖ ≤ 1` and
`‖B (g x) (u x)‖ ≥ θ ‖g x‖` for a fixed `θ < 1`, and `σ` runs through the scalar simple
functions; the scalar norming theorem for `Lᵖ` then bounds `‖g‖_p`. For `p = ∞` the function `g`
has separable range, so on a set of finite positive measure where `‖g‖` is close to its essential
supremum it stays close to a single vector `d`, and an indicator function in `L¹(μ; F)` with a
value norming `d` tests the essential supremum.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Proposition 1.3.1.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

section Pairing

variable {𝕜 S X : Type*} [NontriviallyNormedField 𝕜] [NormedSpace ℝ 𝕜]
  [SMulCommClass ℝ 𝕜 𝕜] [CompleteSpace 𝕜] [MeasurableSpace S] {μ : Measure S}
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
  [q.HolderConjugate p]

/-- Pairing `g ∈ L^q(μ; X⋆)` with `f ∈ Lᵖ(μ; X)` is pairing the image of `f` in `Lᵖ(μ; X⋆⋆)`
under the embedding into the bidual with `g`. (The named arguments of `compLp` only help the
elaborator to unify the instances on the bidual.) -/
theorem bochnerDualMap_inclusionInDoubleDual_compLp_apply (f : Lp X p μ)
    (g : Lp (StrongDual 𝕜 X) q μ) :
    bochnerDualMap 𝕜 (StrongDual 𝕜 X) μ q p (ContinuousLinearMap.compLp (𝕜' := 𝕜)
        (F := StrongDual 𝕜 (StrongDual 𝕜 X)) (NormedSpace.inclusionInDoubleDual 𝕜 X) f) g =
      bochnerDualMap 𝕜 X μ p q g f := by
  simp only [bochnerDualMap_apply]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousLinearMap.coeFn_compLp (𝕜' := 𝕜) (F := StrongDual 𝕜 (StrongDual 𝕜 X))
    (NormedSpace.inclusionInDoubleDual 𝕜 X) f] with s hs
  rw [hs, NormedSpace.dual_def]

end Pairing

section Norm

variable {𝕜 S X : Type*} [RCLike 𝕜] [MeasurableSpace S] {μ : Measure S}
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
  [q.HolderConjugate p]

/-- The scalar norming principle for `h ∈ L^r(μ)` against simple test functions in the conjugate
`L^{r'}(μ)`, in the form supplied by
`MeasureTheory.MemLp.eLpNorm_le_of_forall_enorm_integral_mul_le` and its variants. -/
private def ScalarNorming (μ : Measure S) (r r' : ℝ≥0∞) (h : S → 𝕜) : Prop :=
  ∀ C : ℝ≥0∞, (∀ φ : SimpleFunc S 𝕜, MemLp φ r' μ → ‖∫ s, h s * φ s ∂μ‖ₑ ≤ C * eLpNorm φ r' μ) →
    eLpNorm h r μ ≤ C

/-- The core of the isometry theorems for `bochnerDualMap`: if the scalar norming principle for
`L^q(μ)` holds for scalar functions dominated by `‖g‖`, then the functional
`f ↦ ∫ g s (f s) dμ` has norm `‖g‖_q`. -/
private theorem norm_bochnerDualMap_of_scalarNorming (g : Lp (StrongDual 𝕜 X) q μ)
    (hnorm : ∀ h : S → 𝕜, MemLp h q μ → (∀ᵐ s ∂μ, ‖h s‖ ≤ ‖g s‖) → ScalarNorming μ q p h) :
    ‖bochnerDualMap 𝕜 X μ p q g‖ = ‖g‖ := by
  set Λ := bochnerDualMap 𝕜 X μ p q g
  refine le_antisymm (norm_bochnerDualMap_apply_le g) ?_
  rw [Lp.norm_def, ← toReal_eNorm Λ]
  refine ENNReal.toReal_mono eNorm_ne_top ?_
  -- Test `g` against strongly measurable fields `x` of vectors of norm at most one.
  refine (Lp.aestronglyMeasurable g).eLpNorm_le_of_forall_eLpNorm_apply_le fun x hx _ hx1 ↦ ?_
  have hle : ∀ s, ‖g s (x s)‖ ≤ ‖g s‖ := fun s ↦ (g s).unit_le_opNorm _ (hx1 s)
  have hh : MemLp (fun s ↦ g s (x s)) q μ :=
    (Lp.memLp g).of_le ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable₂
      (Lp.aestronglyMeasurable g) hx.aestronglyMeasurable) (ae_of_all _ hle)
  refine hnorm _ hh (ae_of_all _ hle) _ fun φ hφ ↦ ?_
  -- The scalar test function `φ` pairs with `s ↦ g s (x s)` as `φ • x` pairs with `g`.
  have hφx : ∀ s, ‖φ s • x s‖ ≤ ‖φ s‖ := fun s ↦ by
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hx1 s)
  have hm : AEStronglyMeasurable (fun s ↦ φ s • x s) μ :=
    hφ.aestronglyMeasurable.smul hx.aestronglyMeasurable
  have hf : MemLp (fun s ↦ φ s • x s) p μ := hφ.of_le hm (ae_of_all _ hφx)
  calc ‖∫ s, g s (x s) * φ s ∂μ‖ₑ = ‖Λ (hf.toLp fun s ↦ φ s • x s)‖ₑ := by
        rw [bochnerDualMap_apply]
        congr 1
        refine integral_congr_ae (hf.coeFn_toLp.mono fun s hs ↦ ?_)
        simp [hs, mul_comm]
    _ ≤ ‖Λ‖ₑ * ‖hf.toLp fun s ↦ φ s • x s‖ₑ := Λ.le_opENorm _
    _ ≤ ‖Λ‖ₑ * eLpNorm φ p μ := by rw [Lp.eNorm_toLp hf]; gcongr; exact eLpNorm_mono hm hφx

/-- **The Bochner integral pairing is an isometry for `q < ∞`.** On an arbitrary measure space, for
Hölder conjugate exponents `p` and `q` with `q < ∞`, the functional `f ↦ ∫ g s (f s) dμ` on
`Lᵖ(μ; X)` has norm `‖g‖_q` for every `g ∈ L^q(μ; X⋆)`. -/
@[simp]
theorem norm_bochnerDualMap_of_ne_top (hq : q ≠ ∞) (g : Lp (StrongDual 𝕜 X) q μ) :
    ‖bochnerDualMap 𝕜 X μ p q g‖ = ‖g‖ :=
  norm_bochnerDualMap_of_scalarNorming g fun _ hh _ _ htest ↦
    hh.eLpNorm_le_of_forall_enorm_integral_mul_le_of_ne_top hq htest

/-- **The Bochner integral pairing is an isometry.** On a σ-finite measure space, for all Hölder
conjugate exponents `p` and `q`, the functional `f ↦ ∫ g s (f s) dμ` on `Lᵖ(μ; X)` has norm
`‖g‖_q` for every `g ∈ L^q(μ; X⋆)`. -/
@[simp]
theorem norm_bochnerDualMap [SigmaFinite μ] (g : Lp (StrongDual 𝕜 X) q μ) :
    ‖bochnerDualMap 𝕜 X μ p q g‖ = ‖g‖ :=
  norm_bochnerDualMap_of_scalarNorming g fun _ hh _ _ htest ↦
    hh.eLpNorm_le_of_forall_enorm_integral_mul_le htest

/-- **The integral pairing on the support-restricted infinity space.** On an arbitrary measure
space, the functional `f ↦ ∫ g s (f s) dμ` on `L¹(μ; X)` has norm `‖g‖_∞` for every `g` in the
support-restricted space `L∞_σ(μ; X⋆) = TauCeti.linftySigma 𝕜 X⋆ μ`. For the whole native space
`L∞(μ; X⋆)` this fails when `X⋆` is nontrivial and `μ` has a measurable set `t` of infinite
measure with no measurable subset of finite positive measure: every integrable function vanishes
almost everywhere on `t`, so the class of `1_t x'` for a nonzero constant `x' ∈ X⋆` is a nonzero
element of the kernel. -/
@[simp]
theorem norm_bochnerDualMap_linftySigma (g : linftySigma 𝕜 (StrongDual 𝕜 X) μ) :
    ‖bochnerDualMap 𝕜 X μ 1 ∞ (g : Lp (StrongDual 𝕜 X) ∞ μ)‖ = ‖g‖ := by
  -- `g` vanishes almost everywhere off a measurable set on which `μ` is σ-finite.
  obtain ⟨t, ht, hvan, hσ⟩ := (mem_linftySigma_iff.1 g.property).exists_set_sigmaFinite
  rw [← Submodule.norm_coe]
  refine norm_bochnerDualMap_of_scalarNorming _ fun h hh hle _ htest ↦ ?_
  have hm := hh.aestronglyMeasurable
  refine hm.eLpNorm_top_le_of_forall_enorm_integral_mul_le_of_restrict_compl_ae_eq_zero ht ?_ htest
  filter_upwards [ae_restrict_of_ae hle, hvan] with s h1 h2
  simpa [h2] using h1

/-- On an arbitrary measure space, the integral pairing is an isometry for `q < ∞`. -/
theorem isometry_bochnerDualMap_of_ne_top (hq : q ≠ ∞) :
    Isometry (bochnerDualMap 𝕜 X μ p q) :=
  AddMonoidHomClass.isometry_of_norm _ (norm_bochnerDualMap_of_ne_top hq)

/-- On a σ-finite measure space, the integral pairing is an isometry. -/
theorem isometry_bochnerDualMap [SigmaFinite μ] : Isometry (bochnerDualMap 𝕜 X μ p q) :=
  AddMonoidHomClass.isometry_of_norm _ norm_bochnerDualMap

/-- On an arbitrary measure space, the integral pairing `L∞(μ; X⋆) → (L¹(μ; X))⋆` restricted to
the support-restricted space `TauCeti.linftySigma 𝕜 X⋆ μ` is an isometry. -/
theorem isometry_bochnerDualMap_comp_subtypeL_linftySigma :
    Isometry ((bochnerDualMap 𝕜 X μ 1 ∞).comp (linftySigma 𝕜 (StrongDual 𝕜 X) μ).subtypeL) :=
  AddMonoidHomClass.isometry_of_norm _ fun g ↦ by
    rw [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
    exact norm_bochnerDualMap_linftySigma g

/-- On an arbitrary measure space, the integral pairing has closed range for `q < ∞`. -/
theorem isClosed_range_bochnerDualMap_of_ne_top (hq : q ≠ ∞) :
    IsClosed (Set.range (bochnerDualMap 𝕜 X μ p q)) :=
  (isometry_bochnerDualMap_of_ne_top hq).isClosedEmbedding.isClosed_range

/-- On a σ-finite measure space, the integral pairing has closed range. -/
theorem isClosed_range_bochnerDualMap [SigmaFinite μ] :
    IsClosed (Set.range (bochnerDualMap 𝕜 X μ p q)) :=
  isometry_bochnerDualMap.isClosedEmbedding.isClosed_range

/-- On an arbitrary measure space, the integral pairing `L∞(μ; X⋆) → (L¹(μ; X))⋆` restricted to
the support-restricted space `TauCeti.linftySigma 𝕜 X⋆ μ` has closed range. -/
theorem isClosed_range_bochnerDualMap_comp_subtypeL_linftySigma :
    IsClosed (Set.range
      ((bochnerDualMap 𝕜 X μ 1 ∞).comp (linftySigma 𝕜 (StrongDual 𝕜 X) μ).subtypeL)) :=
  isometry_bochnerDualMap_comp_subtypeL_linftySigma.isClosedEmbedding.isClosed_range

/-- The core of the norming theorems: if the integral pairing for `X⋆` with the exponents
exchanged is isometric at the image of `f ∈ Lᵖ(μ; X)` in `Lᵖ(μ; X⋆⋆)`, then a bound on the
pairings of `f` with the `g ∈ L^q(μ; X⋆)` bounds `‖f‖_p`. -/
private theorem norm_le_of_dual_pairing_bound_of_norm_eq (f : Lp X p μ) {C : ℝ} (hC : 0 ≤ C)
    (hnorm : ‖bochnerDualMap 𝕜 (StrongDual 𝕜 X) μ q p (ContinuousLinearMap.compLp (𝕜' := 𝕜)
        (F := StrongDual 𝕜 (StrongDual 𝕜 X)) (NormedSpace.inclusionInDoubleDual 𝕜 X) f)‖ =
      ‖ContinuousLinearMap.compLp (𝕜' := 𝕜) (F := StrongDual 𝕜 (StrongDual 𝕜 X))
        (NormedSpace.inclusionInDoubleDual 𝕜 X) f‖)
    (hbound : ∀ g : Lp (StrongDual 𝕜 X) q μ, ‖bochnerDualMap 𝕜 X μ p q g f‖ ≤ C * ‖g‖) :
    ‖f‖ ≤ C := by
  -- `inclusionInDoubleDualLi` is `inclusionInDoubleDual` bundled as a linear isometry.
  have hLi : ⇑(NormedSpace.inclusionInDoubleDualLi 𝕜 (E := X)) =
      NormedSpace.inclusionInDoubleDual 𝕜 X := rfl
  have hJ : Isometry (NormedSpace.inclusionInDoubleDual 𝕜 X) :=
    hLi ▸ (NormedSpace.inclusionInDoubleDualLi 𝕜).isometry
  rw [← ContinuousLinearMap.norm_compLp_of_isometry (𝕜' := 𝕜) (F := StrongDual 𝕜 (StrongDual 𝕜 X))
    (L := NormedSpace.inclusionInDoubleDual 𝕜 X) hJ, ← hnorm]
  exact ContinuousLinearMap.opNorm_le_bound _ hC fun g ↦ by
    simpa only [bochnerDualMap_inclusionInDoubleDual_compLp_apply] using hbound g

/-- **`L^q(μ; X⋆)` norms `Lᵖ(μ; X)` for `p < ∞`.** On an arbitrary measure space, for Hölder
conjugate exponents `p` and `q` with `p < ∞` and a constant `C ≥ 0`, if
`‖∫ g s (f s) dμ‖ ≤ C ‖g‖_q` for every `g ∈ L^q(μ; X⋆)`, then `‖f‖_p ≤ C`. -/
theorem norm_le_of_dual_pairing_bound_of_ne_top (hp : p ≠ ∞) (f : Lp X p μ) {C : ℝ}
    (hC : 0 ≤ C)
    (hbound : ∀ g : Lp (StrongDual 𝕜 X) q μ, ‖bochnerDualMap 𝕜 X μ p q g f‖ ≤ C * ‖g‖) :
    ‖f‖ ≤ C :=
  norm_le_of_dual_pairing_bound_of_norm_eq f hC (norm_bochnerDualMap_of_ne_top hp _) hbound

/-- **`L^q(μ; X⋆)` norms `Lᵖ(μ; X)`.** On a σ-finite measure space, for all Hölder conjugate
exponents `p` and `q` and a constant `C ≥ 0`, if `‖∫ g s (f s) dμ‖ ≤ C ‖g‖_q` for every
`g ∈ L^q(μ; X⋆)`, then `‖f‖_p ≤ C`. -/
theorem norm_le_of_dual_pairing_bound [SigmaFinite μ] (f : Lp X p μ) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ g : Lp (StrongDual 𝕜 X) q μ, ‖bochnerDualMap 𝕜 X μ p q g f‖ ≤ C * ‖g‖) :
    ‖f‖ ≤ C :=
  norm_le_of_dual_pairing_bound_of_norm_eq f hC (norm_bochnerDualMap _) hbound

/-- **`L¹(μ; X⋆)` norms the support-restricted infinity space.** On an arbitrary measure space,
for `f` in `L∞_σ(μ; X) = TauCeti.linftySigma 𝕜 X μ` and a constant `C ≥ 0`, if
`‖∫ g s (f s) dμ‖ ≤ C ‖g‖₁` for every `g ∈ L¹(μ; X⋆)`, then `‖f‖_∞ ≤ C`. -/
theorem norm_le_of_dual_pairing_bound_linftySigma (f : linftySigma 𝕜 X μ) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ g : Lp (StrongDual 𝕜 X) 1 μ,
      ‖bochnerDualMap 𝕜 X μ ∞ 1 g (f : Lp X ∞ μ)‖ ≤ C * ‖g‖) :
    ‖f‖ ≤ C := by
  rw [← Submodule.norm_coe]
  exact norm_le_of_dual_pairing_bound_of_norm_eq _ hC
    ((norm_bochnerDualMap_linftySigma
      ⟨_, ContinuousLinearMap.compLp_mem_linftySigma _ f.property⟩).trans
        (Submodule.norm_coe _).symm) hbound

/-- **The support-restricted infinity space norms `L¹(μ; X)`.** On an arbitrary measure space,
for `f ∈ L¹(μ; X)` and a constant `C ≥ 0`, if `‖∫ g s (f s) dμ‖ ≤ C ‖g‖_∞` for every `g` in
`L∞_σ(μ; X⋆) = TauCeti.linftySigma 𝕜 X⋆ μ`, then `‖f‖₁ ≤ C`. -/
theorem norm_le_of_linftySigma_pairing_bound (f : Lp X 1 μ) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ g : linftySigma 𝕜 (StrongDual 𝕜 X) μ,
      ‖bochnerDualMap 𝕜 X μ 1 ∞ (g : Lp (StrongDual 𝕜 X) ∞ μ) f‖ ≤ C * ‖g‖) :
    ‖f‖ ≤ C := by
  -- `f` vanishes almost everywhere off a measurable set `t` on which `μ` is σ-finite, so a test
  -- function `g ∈ L∞(μ; X⋆)` pairs with `f` as its restriction `1_t g ∈ L∞_σ(μ; X⋆)` does.
  obtain ⟨t, ht, hvan, hσ⟩ :=
    ((Lp.memLp f).aefinStronglyMeasurable one_ne_zero ENNReal.one_ne_top).exists_set_sigmaFinite
  refine norm_le_of_dual_pairing_bound_of_ne_top (𝕜 := 𝕜) (q := ∞) ENNReal.one_ne_top f hC
    fun g ↦ ?_
  -- The cut-down `1_t g` lies in `L∞_σ(μ; X⋆)` and pairs with `f` as `g` does.
  have hmem : Lp.indicatorMultiplication 𝕜 ∞ ht g ∈ linftySigma 𝕜 (StrongDual 𝕜 X) μ := by
    rw [mem_linftySigma_iff_of_ae_eq (Lp.indicatorMultiplication_ae ht g),
      aefinStronglyMeasurable_iff_aestronglyMeasurable_and_exists_set_sigmaFinite]
    exact ⟨(Lp.aestronglyMeasurable g).indicator ht, t, ht,
      ae_restrict_of_forall_mem ht.compl fun s hs ↦ Set.indicator_of_notMem hs _, hσ⟩
  set gₜ : linftySigma 𝕜 (StrongDual 𝕜 X) μ := ⟨_, hmem⟩
  have hpair : bochnerDualMap 𝕜 X μ 1 ∞ g f =
      bochnerDualMap 𝕜 X μ 1 ∞ (gₜ : Lp (StrongDual 𝕜 X) ∞ μ) f := by
    rw [Submodule.coe_mk, bochnerDualMap_apply,
      bochnerDualMap_apply_of_ae_eq (Lp.indicatorMultiplication_ae ht g) .rfl]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_iff' ht.compl |>.1 hvan] with s hfs
    by_cases hst : s ∈ t
    · simp [hst]
    · simp [hst, hfs hst]
  calc ‖bochnerDualMap 𝕜 X μ 1 ∞ g f‖ = ‖bochnerDualMap 𝕜 X μ 1 ∞ (gₜ : Lp _ ∞ μ) f‖ := by
        rw [hpair]
    _ ≤ C * ‖gₜ‖ := hbound gₜ
    _ ≤ C * ‖g‖ := by
        rw [← Submodule.norm_coe, Submodule.coe_mk]
        exact mul_le_mul_of_nonneg_left (Lp.norm_indicatorMultiplication_apply_le ht g) hC

end Norm

end TauCeti

namespace ContinuousLinearMap

variable {α 𝕜 E F : Type*} [RCLike 𝕜] {mα : MeasurableSpace α} {μ : Measure α}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]

/-- **Norming of `Lᵖ` by a norming pairing, simple functions.** For a simple function `g` and
`θ < 1`, the extended norm of `B.lpPairing μ p q g` is at least `θ ‖g‖_p`. -/
private theorem mul_eLpNorm_le_enorm_lpPairing (B : E →L[𝕜] F →L[𝕜] 𝕜)
    (hB : ∀ e, ‖e‖ ≤ ‖B e‖) (hp : p ≠ ∞) (g : Lp E p μ) (ψ : SimpleFunc α E)
    (hψ : ⇑ψ =ᵐ[μ] g) {a : ℝ≥0∞} (ha : a < 1) :
    a * eLpNorm g p μ ≤ ‖B.lpPairing μ p q g‖ₑ := by
  set θ := a.toReal
  have hθ : θ < 1 := by
    simpa [θ] using ENNReal.toReal_strict_mono ENNReal.one_ne_top ha
  choose c hc1 hc2 using fun e : E ↦ (B e).exists_norm_le_one_mul_opNorm_le hθ
  -- The scalar simple function `x ↦ B (ψ x) (c (ψ x))` dominates `θ ‖ψ‖`.
  set h : SimpleFunc α 𝕜 := ψ.map fun e ↦ B e (c e)
  have hψp : MemLp ψ p μ := (Lp.memLp g).ae_eq hψ.symm
  have hhp : MemLp h p μ := hψp.of_le_mul (c := ‖B‖) h.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by
      rw [SimpleFunc.map_apply]
      exact (B.le_opNorm₂ (ψ x) (c (ψ x))).trans
        (mul_le_of_le_one_right (by positivity) (hc1 _)))
  -- The scalar norming theorem bounds `‖h‖_p` by the norm of the pairing.
  have hh : eLpNorm h p μ ≤ ‖B.lpPairing μ p q g‖ₑ := by
    refine hhp.eLpNorm_le_of_forall_enorm_integral_mul_le_of_ne_top (q' := q) hp fun σ hσ ↦ ?_
    set w : α → F := fun x ↦ σ x • c (ψ x)
    have hwm : AEStronglyMeasurable w μ :=
      σ.aestronglyMeasurable.smul (ψ.map c).aestronglyMeasurable
    have hwσ (x : α) : ‖w x‖ ≤ ‖σ x‖ := by
      simpa [w, norm_smul] using mul_le_of_le_one_right (norm_nonneg _) (hc1 (ψ x))
    have hw : MemLp w q μ := hσ.of_le hwm (ae_of_all _ hwσ)
    have hint : ∫ x, h x * σ x ∂μ = B.lpPairing μ p q g (hw.toLp w) := by
      rw [lpPairing_eq_integral]
      refine integral_congr_ae ?_
      filter_upwards [hψ, hw.coeFn_toLp] with x hx hx'
      simp [h, w, hx', ← hx, mul_comm]
    calc ‖∫ x, h x * σ x ∂μ‖ₑ ≤ ‖B.lpPairing μ p q g‖ₑ * ‖hw.toLp w‖ₑ := by
          rw [hint]; exact (B.lpPairing μ p q g).le_opENorm _
      _ ≤ ‖B.lpPairing μ p q g‖ₑ * eLpNorm σ q μ := by
          rw [Lp.eNorm_toLp]
          gcongr
          exact eLpNorm_mono hwm hwσ
  have ha' : a = ‖(θ : 𝕜)‖ₑ := by
    rw [← ofReal_norm, RCLike.norm_ofReal, abs_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (ha.trans ENNReal.one_lt_top).ne]
  calc a * eLpNorm g p μ = eLpNorm ((θ : 𝕜) • ⇑ψ) p μ := by
        rw [eLpNorm_const_smul, eLpNorm_congr_ae hψ, ha']
    _ ≤ eLpNorm h p μ := eLpNorm_mono (ψ.aestronglyMeasurable.const_smul _) fun x ↦ by
        rw [Pi.smul_apply, norm_smul, RCLike.norm_ofReal, abs_of_nonneg ENNReal.toReal_nonneg,
          SimpleFunc.map_apply]
        exact (mul_le_mul_of_nonneg_left (hB _) ENNReal.toReal_nonneg).trans (hc2 (ψ x))
    _ ≤ ‖B.lpPairing μ p q g‖ₑ := hh

/-- **Norming of `Lᵖ` by a norming pairing, `p < ∞`.** Let `B : E →L[𝕜] F →L[𝕜] 𝕜` norm `E`,
in the sense that `‖e‖ ≤ ‖B e‖` for every `e`. Then for `p < ∞` on an arbitrary measure space,
`g ∈ Lᵖ(μ; E)` is normed by its pairings with the unit ball of `L^q(μ; F)`. -/
theorem norm_le_norm_lpPairing_apply_of_ne_top (B : E →L[𝕜] F →L[𝕜] 𝕜)
    (hB : ∀ e, ‖e‖ ≤ ‖B e‖) (hp : p ≠ ∞) (g : Lp E p μ) :
    ‖g‖ ≤ ‖B.lpPairing μ p q g‖ := by
  -- Both sides are continuous in `g`, and simple functions are dense in `Lᵖ`.
  refine (Lp.simpleFunc.denseRange hp).induction_on g
    (isClosed_le continuous_norm (continuous_norm.comp (B.lpPairing μ p q).continuous))
    fun φ ↦ ?_
  rw [← toReal_eNorm, ← toReal_eNorm]
  refine ENNReal.toReal_mono eNorm_ne_top (ENNReal.le_of_forall_lt_one_mul_le fun a ha ↦ ?_)
  rw [Lp.eNorm_def]
  exact mul_eLpNorm_le_enorm_lpPairing B hB hp _ _ (Lp.simpleFunc.toSimpleFunc_eq_toFun φ) ha

/-- If `g ∈ L^∞(μ; E)` stays `ε`-close to `d` on a set `s` of finite positive measure, then
pairing `g` with the indicator function `1_s y ∈ L¹(μ; F)`, for `‖y‖ ≤ 1`, shows that
`‖B d y‖ ≤ ‖B.lpPairing μ ∞ 1 g‖ + ‖B‖ ε`. -/
private theorem norm_apply_le_norm_lpPairing_apply_top_add (B : E →L[𝕜] F →L[𝕜] 𝕜)
    (g : Lp E ∞ μ) {s : Set α} (hs : MeasurableSet s) (hspos : 0 < μ s) (hstop : μ s < ∞)
    {d : E} {ε : ℝ} (hsd : ∀ x ∈ s, ‖g x - d‖ < ε) {y : F} (hy : ‖y‖ ≤ 1) :
    ‖B d y‖ ≤ ‖B.lpPairing μ ∞ 1 g‖ + ‖B‖ * ε := by
  have hμs : 0 < μ.real s := ENNReal.toReal_pos hspos.ne' hstop.ne
  set f := indicatorConstLp 1 hs hstop.ne y
  have hf : ‖f‖ ≤ μ.real s := by
    rw [norm_indicatorConstLp one_ne_zero ENNReal.one_ne_top]
    simpa using mul_le_of_le_one_left hμs.le hy
  have hint : B.lpPairing μ ∞ 1 g f = ∫ x in s, B (g x) y ∂μ :=
    B.lpPairing_indicatorConstLp g hs hstop.ne y
  have hbound : ∀ x ∈ s, ‖B (g x) y - B d y‖ ≤ ‖B‖ * ε := fun x hx ↦ by
    rw [← sub_apply, ← map_sub]
    refine (B.le_opNorm₂ _ _).trans ?_
    have := hsd x hx
    have : ‖B‖ * ‖g x - d‖ * ‖y‖ ≤ ‖B‖ * ‖g x - d‖ * 1 := by gcongr
    nlinarith [norm_nonneg B]
  have hgs : IntegrableOn (fun x ↦ B (g x) y) s μ := by
    refine Measure.integrableOn_of_bounded (M := ‖B d y‖ + ‖B‖ * ε) hstop.ne
      ((B.flip y).continuous.comp_stronglyMeasurable
        (Lp.stronglyMeasurable g)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hs] with x hx
    have := norm_sub_norm_le (B (g x) y) (B d y)
    linarith [hbound x hx]
  -- The pairing is close to `μ(s) B d y`, and bounded by `‖B.lpPairing g‖ μ(s)`.
  have hclose : ‖∫ x in s, B (g x) y ∂μ - μ.real s • B d y‖ ≤ ‖B‖ * ε * μ.real s := by
    rw [← setIntegral_const, ← integral_sub hgs (integrableOn_const hstop.ne)]
    exact norm_setIntegral_le_of_norm_le_const hstop hbound
  have hupper : ‖∫ x in s, B (g x) y ∂μ‖ ≤ ‖B.lpPairing μ ∞ 1 g‖ * μ.real s := by
    rw [← hint]
    exact ((B.lpPairing μ ∞ 1 g).le_opNorm f).trans (by gcongr)
  have := norm_le_insert' (μ.real s • B d y) (∫ x in s, B (g x) y ∂μ)
  rw [norm_sub_rev, norm_smul, Real.norm_of_nonneg hμs.le] at this
  refine le_of_mul_le_mul_left ?_ hμs
  linarith

/-- **Norming of `L^∞` by a norming pairing.** Let `B : E →L[𝕜] F →L[𝕜] 𝕜` norm `E`, in the
sense that `‖e‖ ≤ ‖B e‖` for every `e`. On a σ-finite measure space, `g ∈ L^∞(μ; E)` is normed
by its pairings with the unit ball of `L¹(μ; F)`. -/
theorem norm_le_norm_lpPairing_apply_top [SigmaFinite μ] (B : E →L[𝕜] F →L[𝕜] 𝕜)
    (hB : ∀ e, ‖e‖ ≤ ‖B e‖) (g : Lp E ∞ μ) :
    ‖g‖ ≤ ‖B.lpPairing μ ∞ 1 g‖ := by
  by_contra! hlt
  set N := ‖B.lpPairing μ ∞ 1 g‖
  obtain ⟨t, hNt, htg⟩ := exists_between hlt
  -- With `ε = (t - N) / (2 (2 + ‖B‖))`, a vector norming `d` contradicts `N < t`.
  set ε := (t - N) / (2 * (2 + ‖B‖))
  have hε : 0 < ε := div_pos (by linarith) (by positivity)
  obtain ⟨s, hs, hspos, hstop, d, hdt, hsd⟩ :=
    Lp.exists_measurableSet_forall_norm_sub_lt_of_lt_norm g ((norm_nonneg _).trans hNt.le) htg hε
  obtain ⟨y, hy, hdy⟩ := (B d).exists_lt_apply_of_lt_opNorm
    ((show t - 2 * ε < t - ε by linarith).trans (hdt.trans_le (hB d)))
  have := norm_apply_le_norm_lpPairing_apply_top_add B g hs hspos hstop hsd hy.le
  have hεB : (2 + ‖B‖) * ε = (t - N) / 2 := by
    simp only [ε]; field_simp
  nlinarith

/-- **Norming of `Lᵖ` by a norming pairing.** Let `B : E →L[𝕜] F →L[𝕜] 𝕜` norm `E`, in the
sense that `‖e‖ ≤ ‖B e‖` for every `e`. On a σ-finite measure space, `g ∈ Lᵖ(μ; E)` is normed
by its pairings with the unit ball of `L^q(μ; F)`, for all conjugate exponents. -/
theorem norm_le_norm_lpPairing_apply [SigmaFinite μ] (B : E →L[𝕜] F →L[𝕜] 𝕜)
    (hB : ∀ e, ‖e‖ ≤ ‖B e‖) (g : Lp E p μ) :
    ‖g‖ ≤ ‖B.lpPairing μ p q g‖ := by
  rcases eq_or_ne p ∞ with rfl | hp
  · obtain rfl : q = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one ∞ q).1 rfl
    exact norm_le_norm_lpPairing_apply_top B hB g
  · exact norm_le_norm_lpPairing_apply_of_ne_top B hB hp g

end ContinuousLinearMap
