/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.DifferentialForm.DiscMollification.Submersion
public import TauCeti.Geometry.Manifold.DifferentialForm.Continuity
public import TauCeti.Geometry.Manifold.Flow.SpanningFamily
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import TauCeti.Geometry.Manifold.Submersion.Basic
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Topology.Discrete

/-!
# Pairings of two-forms with a submersive family of discs in a manifold

Let `F : X × ℂ → Y` be a family of discs `z ↦ F (p, z)` in a smooth boundaryless manifold `Y`,
indexed by parameters `p` in a finite-dimensional real normed space `X`, smooth and a submersion
on an open set `Ω ⊆ X × ℂ`. A disc of the family pairs with a continuous two-form `Θ` on `Y`
through its tangent vectors `∂ₛF (p, z) = DF(p, z)(0, 1)` and `∂ₜF (p, z) = DF(p, z)(0, i)`.
This file shows that averaging these pairings against a smooth density `φ` on `Ω` is a pairing of
`Θ` with finitely many fixed test functions, read in preferred charts of `Y`, and deduces that
quantized pairings common to the discs of the family stabilize along forms converging as
currents. It is the manifold form of
`TauCeti.Analysis.Calculus.DifferentialForm.DiscMollification.Submersion`, which treats a family
of discs in a vector space.

* **Reading a pulled-back form in a chart.** If `f : V → Y` is continuous at `x` and `f x`
  lies in the source of the preferred chart `e` at `α`, then the form `Θ` read in that chart
  (`TauCeti.RoughForm.inChartAt`), evaluated at `e (f x)` on the derivatives of `e ∘ f`, is `Θ`
  evaluated at `f x` on the derivatives of `f`
  (`TauCeti.RoughForm.inChartAt_apply_fderiv_extChartAt_comp`).
* **The averaging identity.** Cut the density `φ` by a finite partition of unity on `X × ℂ`
  subordinate to the open sets `Ω ∩ F⁻¹(source of the chart at y)`. On each piece the family is the
  submersive family `e_y ∘ F` of discs in the model space, and the mollified disc of that family
  (`TauCeti.discFamilyMollification`) turns the averaged pairing into a pairing with test functions
  supported in the chart target. So there are finitely many chart centres `y` and smooth
  compactly supported functions `ξ_(y, s)` on their chart targets, depending only on `F` and `φ`,
  with

  `∫ φ(x) Θ(F x)(∂ₛF x, ∂ₜF x) dμ(x) = ∑ y, ∑ s, ∫ ξ_(y, s)(v) Θ_y(v)(b (s 0), b (s 1)) dν(v)`

  for every continuous two-form `Θ`, where `Θ_y` is `Θ` read in the chart at `y` and `b` is a
  basis of the model space
  (`TauCeti.exists_forall_integral_mul_apply_mfderiv_eq_sum_integral_mul_inChartAt`).
* **Stabilization.** Let `Θₖ` be continuous two-forms whose chart readings converge as
  distributions on every preferred chart target. If, eventually, the smoothed pairings
  `∫ ψ(z) Θₖ(F (p, z))(∂ₛF, ∂ₜF) dz` take one value `cₖ` for all `p` in the support of a weight `ρ`
  of integral one, and `cₖ` is an integer multiple of a fixed `a`, then `cₖ` is eventually one fixed
  multiple of `a`
  (`TauCeti.exists_int_eventually_eq_mul_of_contMDiffOn_of_surjective_mfderiv`).
* **Discs moved by flows.** Every smooth disc `σ` in a finite-dimensional boundaryless Hausdorff
  manifold is part of such a family: for a cutoff `ψ`, the flows of finitely many compactly
  supported vector fields spanning the tangent spaces along `σ (supp ψ)` move `σ` through a
  family `(t, z) ↦ φ^V_t (σ z)` that is a submersion near `{0} × supp ψ`
  (`TauCeti.exists_forall_eventually_isSubmersionAt_orderedFlowOf_comp`). So there are such fields
  and a neighbourhood `S` of the times `0` for which, whenever the smoothed pairings of the moved
  discs `φ^V_t ∘ σ`, `t ∈ S`, eventually take one quantized value `cₖ`, these values stabilize
  (`TauCeti.exists_forall_exists_int_eventually_eq_mul_of_orderedFlowOf`).

This is the fibre-integration step in the stabilization of the integer charges
`(2π)⁻¹ ∫_D σ^*Θₖ` of a disc `σ` in a four-manifold, for the cutoff currents `Θₖ` of a sequence of
Seiberg–Witten solutions converging weakly: the moved discs carry the charge of `σ` as long as
their boundary circles stay in the vacuum region, so the charges take one value on the moved
discs, and that value is a pairing of `Θₖ` with fixed test functions.

## Main results

* `TauCeti.RoughForm.inChartAt_apply_fderiv_extChartAt_comp`: a form read in a chart along a map.
* `TauCeti.exists_forall_integral_mul_apply_mfderiv_eq_sum_integral_mul_inChartAt`: the averaging
  identity for a submersive family of discs in a manifold.
* `TauCeti.exists_int_eventually_eq_mul_of_contMDiffOn_of_surjective_mfderiv`: stabilization of
  quantized pairings common to the discs of a submersive family in a manifold.
* `TauCeti.exists_forall_exists_int_eventually_eq_mul_of_orderedFlowOf`: stabilization of quantized
  pairings common to the discs obtained by flowing a smooth disc.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, §6.1 (pullback of
  distributions by submersions and integration over fibres).
* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, §5 (Proposition 5.6) and §6 (Lemma 6.2).
-/

public section

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace TestFunction
open scoped ContDiff Distributions Manifold Topology

namespace TauCeti

variable {E H Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace Y] [ChartedSpace H Y]

namespace RoughForm

variable {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup V]
  [NormedSpace ℝ V] {k : ℕ}

/-- **A form read in a chart, along a map.** Let `f : V → Y` be continuous at `x`, with `f x` in
the source of the preferred chart `e` at `α`. Then the form `φ` read in that chart, evaluated at
`e (f x)` on the derivatives of `e ∘ f`, is `φ` evaluated at `f x` on the derivatives of `f`. -/
theorem inChartAt_apply_fderiv_extChartAt_comp [IsManifold I 1 Y] (φ : RoughForm I Y F k) (α : Y)
    {f : V → Y} {x : V} (hf : ContinuousAt f x)
    (hx : f x ∈ (extChartAt I α).source) (v : Fin k → V) :
    φ.inChartAt α (extChartAt I α (f x)) (fun i ↦ fderiv ℝ (extChartAt I α ∘ f) x (v i)) =
      φ (f x) (fun i ↦ mfderiv 𝓘(ℝ, V) I f x (v i)) := by
  -- The derivative of the inverse chart undoes the derivative of the chart.
  have hinv (w : TangentSpace I (f x)) :
      mfderivWithin 𝓘(ℝ, E) I (extChartAt I α).symm (range I) (extChartAt I α (f x))
        (mfderiv I 𝓘(ℝ, E) (extChartAt I α) (f x) w) = w :=
    DFunLike.congr_fun (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' hx) w
  rw [inChartAt_apply, (extChartAt I α).left_inv hx]
  congr 1
  funext i
  rw [hf.fderiv_extChartAt_comp_apply hx]
  exact hinv _

end RoughForm

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {F : X × ℂ → Y}
  {Ω : Opens (X × ℂ)}

/-- The pairing of a form with the tangent discs of `F`, read in the chart at `y`, on the part of
`Ω` that `F` maps into the source of that chart. -/
private theorem apply_mfderiv_eq_inChartAt [IsManifold I 1 Y] (Θ : RoughForm I Y ℝ 2) (y : Y)
    {x : X × ℂ} (hF : ContinuousAt F x) (hx : F x ∈ (extChartAt I y).source) :
    Θ (F x) ![mfderiv 𝓘(ℝ, X × ℂ) I F x (0, 1), mfderiv 𝓘(ℝ, X × ℂ) I F x (0, Complex.I)] =
      Θ.inChartAt y (extChartAt I y (F x))
        ![fderiv ℝ (extChartAt I y ∘ F) x (0, 1),
          fderiv ℝ (extChartAt I y ∘ F) x (0, Complex.I)] := by
  have h := RoughForm.inChartAt_apply_fderiv_extChartAt_comp Θ y hF hx
    ![((0 : X), (1 : ℂ)), (0, Complex.I)]
  convert h.symm using 2 <;> funext i <;> fin_cases i <;> rfl

variable [IsManifold I ∞ Y]

/-- Read in the chart at `y`, a smooth family of discs in `Y` is a smooth family of discs in the
model space on the part of `Ω` that it maps into the chart source. -/
private theorem contDiffOn_extChartAt_comp (hF : ContMDiffOn 𝓘(ℝ, X × ℂ) I ∞ F Ω) (y : Y) :
    ContDiffOn ℝ ∞ (extChartAt I y ∘ F) ((Ω : Set (X × ℂ)) ∩ F ⁻¹' (extChartAt I y).source) := by
  refine contMDiffOn_iff_contDiffOn.1 (contMDiffOn_extChartAt.comp (hF.mono inter_subset_left)
    fun x hx ↦ ?_)
  rw [mem_preimage, ← extChartAt_source (I := I)]
  exact hx.2

/-- Read in a chart, a submersive family of discs is a submersive family of discs in the model
space. -/
private theorem surjective_fderiv_extChartAt_comp (hF : ContMDiffOn 𝓘(ℝ, X × ℂ) I ∞ F Ω)
    (hsurj : ∀ x ∈ Ω, Surjective (mfderiv 𝓘(ℝ, X × ℂ) I F x)) (y : Y) :
    ∀ x ∈ (Ω : Set (X × ℂ)) ∩ F ⁻¹' (extChartAt I y).source,
      Surjective (fderiv ℝ (extChartAt I y ∘ F) x) := by
  intro x hx u
  have hFx : F x ∈ (extChartAt I y).source := hx.2
  obtain ⟨w', hw'⟩ := (isInvertible_mfderiv_extChartAt hFx).surjective u
  obtain ⟨w, rfl⟩ := hsurj x hx.1 w'
  exact ⟨w, ((hF.continuousOn.continuousAt (Ω.isOpen.mem_nhds hx.1)).fderiv_extChartAt_comp_apply
    hFx w).trans hw'⟩

/-- The pairing of a continuous form with the tangent discs of a smooth family is continuous on
`Ω`. -/
private theorem continuousOn_apply_mfderiv (hF : ContMDiffOn 𝓘(ℝ, X × ℂ) I ∞ F Ω)
    {Θ : RoughForm I Y ℝ 2} (hΘ : IsSmoothForm I 0 Θ) :
    ContinuousOn (fun x ↦ Θ (F x)
      ![mfderiv 𝓘(ℝ, X × ℂ) I F x (0, 1), mfderiv 𝓘(ℝ, X × ℂ) I F x (0, Complex.I)]) Ω := by
  refine continuousOn_of_locally_continuousOn fun x hx ↦ ⟨_,
    hF.continuousOn.isOpen_inter_preimage Ω.isOpen (isOpen_extChartAt_source (I := I) (F x)),
    ⟨hx, mem_extChartAt_source (I := I) (F x)⟩, ?_⟩
  set Ωy := (Ω : Set (X × ℂ)) ∩ F ⁻¹' (extChartAt I (F x)).source
  have hG := contDiffOn_extChartAt_comp hF (F x)
  -- In the chart at `F x` the pairing is that of the flat family `e ∘ F`.
  have hD := (hG.fderiv_of_isOpen
    (hF.continuousOn.isOpen_inter_preimage Ω.isOpen (isOpen_extChartAt_source (F x)))
    (m := 0) (by simp)).continuousOn
  have hc : ContinuousOn (fun x' ↦ Θ.inChartAt (F x) ((extChartAt I (F x) ∘ F) x')
      ![fderiv ℝ (extChartAt I (F x) ∘ F) x' (0, 1),
        fderiv ℝ (extChartAt I (F x) ∘ F) x' (0, Complex.I)]) Ωy :=
    continuous_eval.comp_continuousOn (((hΘ.continuousOn_inChartAt (F x)).comp hG.continuousOn
      fun x' hx' ↦ (extChartAt I (F x)).map_source hx'.2).prodMk
      ((hD.clm_apply continuousOn_const).matrixVecCons
        ((hD.clm_apply continuousOn_const).matrixVecCons continuousOn_const)))
  refine (hc.mono inter_subset_right).congr fun x' hx' ↦ ?_
  exact apply_mfderiv_eq_inChartAt Θ (F x) (hF.continuousOn.continuousAt (Ω.isOpen.mem_nhds hx'.1))
    hx'.2.2

variable [I.Boundaryless] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **The averaging identity for a submersive family of discs in a manifold.** Let `F` be a family
of discs in a boundaryless manifold `Y`, smooth and submersive on `Ω ⊆ X × ℂ`, and `φ` a density on
`Ω`. There are finitely many points `y` of `Y` and smooth compactly supported functions `ξ_(y, s)`
on the targets of the preferred charts at `y`, depending only on `F` and `φ`, such that for every
continuous two-form `Θ` on `Y`, with `Θ_y` its reading in the chart at `y` and `b` the standard
basis of the model space,

`∫ φ(x) Θ(F x)(∂ₛF x, ∂ₜF x) dμ(x) = ∑ y, ∑ s, ∫ ξ_(y, s)(v) Θ_y(v)(b (s 0), b (s 1)) dν(v)`. -/
theorem exists_forall_integral_mul_apply_mfderiv_eq_sum_integral_mul_inChartAt
    (μ : Measure (X × ℂ)) [μ.IsAddHaarMeasure] (ν : Measure E) [ν.IsAddHaarMeasure]
    (hF : ContMDiffOn 𝓘(ℝ, X × ℂ) I ∞ F Ω)
    (hsurj : ∀ x ∈ Ω, Surjective (mfderiv 𝓘(ℝ, X × ℂ) I F x)) (φ : 𝓓(Ω, ℝ)) :
    ∃ (t : Finset Y) (ξ : t → (Fin 2 → Fin (Module.finrank ℝ E)) → E → ℝ),
      (∀ y s, ContDiff ℝ ∞ (ξ y s) ∧ HasCompactSupport (ξ y s) ∧
        tsupport (ξ y s) ⊆ (extChartAt I (y : Y)).target) ∧
      ∀ Θ : RoughForm I Y ℝ 2, IsSmoothForm I 0 Θ →
        ∫ x, φ x * Θ (F x)
          ![mfderiv 𝓘(ℝ, X × ℂ) I F x (0, 1), mfderiv 𝓘(ℝ, X × ℂ) I F x (0, Complex.I)] ∂μ =
          ∑ y, ∑ s, ∫ v, ξ y s v *
            Θ.inChartAt y v (fun i ↦ Module.finBasis ℝ E (s i)) ∂ν := by
  classical
  -- The parts `Ω_y` of `Ω` mapped into chart sources, and the chart targets `Ω'_y`.
  let Ωc (y : Y) : Opens (X × ℂ) :=
    ⟨_, hF.continuousOn.isOpen_inter_preimage Ω.isOpen (isOpen_extChartAt_source (I := I) y)⟩
  let Ω' (y : Y) : Opens E := ⟨(extChartAt I y).target, isOpen_extChartAt_target (I := I) y⟩
  have hG (y : Y) : ContDiffOn ℝ ∞ (extChartAt I y ∘ F) (Ωc y) := contDiffOn_extChartAt_comp hF y
  have hGΩ (y : Y) : MapsTo (extChartAt I y ∘ F) (Ωc y) (Ω' y) :=
    fun x hx ↦ (extChartAt I y).map_source hx.2
  have hGs (y : Y) : ∀ x ∈ Ωc y, Surjective (fderiv ℝ (extChartAt I y ∘ F) x) :=
    surjective_fderiv_extChartAt_comp hF hsurj y
  -- Split `φ` subordinately to the cover of its support by the `Ω_y`.
  obtain ⟨t, φs, hφs, hsum, -⟩ := φ.exists_sum_subordinate (fun y ↦ (Ωc y : Set (X × ℂ)))
    (fun y ↦ (Ωc y).isOpen)
    fun x hx ↦ mem_iUnion.2 ⟨F x, φ.tsupport_subset hx, mem_extChartAt_source (F x)⟩
  let φc (y : t) : 𝓓(Ωc y, ℝ) :=
    ⟨φs y, (φs y).contDiff, (φs y).hasCompactSupport, hφs y⟩
  let ξ (y : t) (s : Fin 2 → Fin (Module.finrank ℝ E)) : 𝓓(Ω' y, ℝ) :=
    discFamilyMollification μ ν (extChartAt I (y : Y) ∘ F) (Module.finBasis ℝ E) (hG y) (hGΩ y)
      (hGs y) (φc y) s
  refine ⟨t, fun y s ↦ ξ y s, fun y s ↦ ⟨(ξ y s).contDiff, (ξ y s).hasCompactSupport,
    (ξ y s).tsupport_subset⟩, fun Θ hΘ ↦ ?_⟩
  have hc := continuousOn_apply_mfderiv hF hΘ
  -- Each piece is the averaged pairing of the flat family `e_y ∘ F` with `Θ` read in the chart.
  have hpiece (y : t) : ∫ x, φs y x * Θ (F x)
      ![mfderiv 𝓘(ℝ, X × ℂ) I F x (0, 1), mfderiv 𝓘(ℝ, X × ℂ) I F x (0, Complex.I)] ∂μ =
      ∑ s, ∫ v, ξ y s v * Θ.inChartAt y v (fun i ↦ Module.finBasis ℝ E (s i)) ∂ν := by
    rw [← integral_mul_comp_eq_sum_integral_discFamilyMollification_mul (hF := hG y)
      (hFΩ := hGΩ y) (hsurj := hGs y) (Module.finBasis ℝ E)
      (hΘ.continuousOn_inChartAt (y : Y)) (φc y)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Ωc y
    · simp only [φc, coe_mk]
      rw [apply_mfderiv_eq_inChartAt Θ y (hF.continuousOn.continuousAt (Ω.isOpen.mem_nhds hx.1))
        hx.2]
      rfl
    · have hx' : x ∉ tsupport (φs y) := fun h ↦ hx (hφs y h)
      simp [φc, image_eq_zero_of_notMem_tsupport hx']
  have hint (y : t) : Integrable (fun x ↦ φs y x * Θ (F x)
      ![mfderiv 𝓘(ℝ, X × ℂ) I F x (0, 1), mfderiv 𝓘(ℝ, X × ℂ) I F x (0, Complex.I)]) μ := by
    simpa only [smul_eq_mul] using
      (φs y).integrable_smul_of_continuousOn (μ := μ) hc (φs y).tsupport_subset
  rw [← Finset.sum_congr rfl fun y _ ↦ hpiece y, ← integral_finsetSum _ fun y _ ↦ hint y]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [← Finset.sum_mul, ← sum_apply, hsum]

/-- **Stabilization of quantized pairings of a submersive family of discs in a manifold.** Let `F`
be a family of discs in a boundaryless manifold `Y`, smooth and submersive on `Ω ⊆ X × ℂ`, with a
weight `ρ` of integral one on an open set `U` of parameters and a cutoff `ψ` on an open set
`O ⊆ ℂ`, `U × O ⊆ Ω`. Let `Θₖ` be continuous two-forms on `Y` whose readings in every preferred
chart converge as distributions on the chart target. Suppose that eventually along `l` the smoothed
pairings `∫ ψ(z) Θₖ(F (p, z))(∂ₛF, ∂ₜF) dz` take one value `cₖ` for all `p` in the support of `ρ`,
and that `cₖ` is an integer multiple of a fixed `a`. Then `cₖ` is eventually one fixed multiple of
`a`. -/
theorem exists_int_eventually_eq_mul_of_contMDiffOn_of_surjective_mfderiv {ι : Type*} {l : Filter ι}
    {μX : Measure X} [μX.IsAddHaarMeasure] {ν : Measure E} [ν.IsAddHaarMeasure]
    (hF : ContMDiffOn 𝓘(ℝ, X × ℂ) I ∞ F Ω)
    (hsurj : ∀ x ∈ Ω, Surjective (mfderiv 𝓘(ℝ, X × ℂ) I F x))
    {Θ : ι → RoughForm I Y ℝ 2} (hΘ : ∀ k, IsSmoothForm I 0 (Θ k))
    (hlim : ∀ (y : Y) (φ : E → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ (extChartAt I y).target → ∀ m : Fin 2 → E,
        ∃ L, Tendsto (fun k ↦ ∫ v, φ v * (Θ k).inChartAt y v m ∂ν) l (𝓝 L))
    {U : Opens X} {O : Opens ℂ} (hUO : (U : Set X) ×ˢ (O : Set ℂ) ⊆ Ω) (ρ : 𝓓(U, ℝ))
    (ψ : 𝓓(O, ℝ)) (hρ₁ : ∫ p, ρ p ∂μX = 1) {c : ι → ℝ}
    (hc : ∀ᶠ k in l, ∀ p ∈ tsupport ρ, ∫ z : ℂ, ψ z * Θ k (F (p, z))
      ![mfderiv 𝓘(ℝ, X × ℂ) I F (p, z) (0, 1), mfderiv 𝓘(ℝ, X × ℂ) I F (p, z) (0, Complex.I)] =
        c k)
    {a : ℝ} (hint : ∀ᶠ k in l, ∃ n : ℤ, c k = a * n) :
    ∃ n : ℤ, ∀ᶠ k in l, c k = a * n := by
  rcases l.eq_or_neBot with rfl | _
  · exact ⟨0, eventually_bot⟩
  obtain ⟨t, ξ, hξ, hav⟩ := exists_forall_integral_mul_apply_mfderiv_eq_sum_integral_mul_inChartAt
    (μX.prod volume) ν hF hsurj (prodSMulCLM ψ hUO ρ)
  -- Eventually `cₖ` is the averaged pairing, hence a pairing of `Θₖ` with the fixed `ξ`.
  have hck : ∀ᶠ k in l, ∑ y, ∑ s, ∫ v, ξ y s v *
      (Θ k).inChartAt y v (fun i ↦ Module.finBasis ℝ E (s i)) ∂ν = c k := by
    filter_upwards [hc] with k hk
    rw [← hav (Θ k) (hΘ k)]
    have hint := (prodSMulCLM ψ hUO ρ).integrable_smul_of_continuousOn
      (μ := μX.prod volume) (continuousOn_apply_mfderiv hF (hΘ k))
      (prodSMulCLM ψ hUO ρ).tsupport_subset
    simp only [prodSMulCLM_apply, smul_eq_mul] at hint ⊢
    rw [integral_prod _ hint]
    have hp (p : X) : ∫ z, ψ z * ρ p * Θ k (F (p, z))
        ![mfderiv 𝓘(ℝ, X × ℂ) I F (p, z) (0, 1),
          mfderiv 𝓘(ℝ, X × ℂ) I F (p, z) (0, Complex.I)] = ρ p * c k := by
      by_cases hpρ : p ∈ tsupport ρ
      · rw [← hk p hpρ, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
        simp only
        ring
      · simp [image_eq_zero_of_notMem_tsupport hpρ]
    simp only [hp, integral_mul_const, hρ₁, one_mul]
  have hconv : Tendsto c l (𝓝 (∑ y : t, ∑ s, limUnder l fun k ↦ ∫ v, ξ y s v *
      (Θ k).inChartAt y v (fun i ↦ Module.finBasis ℝ E (s i)) ∂ν)) :=
    (tendsto_finsetSum _ fun y _ ↦ tendsto_finsetSum _ fun s _ ↦ tendsto_nhds_limUnder
      (hlim y.val (ξ y s) (hξ y s).1 (hξ y s).2.1 (hξ y s).2.2 _)).congr' hck
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · -- For `a < 0` the multiples of `a` are those of `-a`.
    obtain ⟨n, hn⟩ := hconv.exists_eventually_eq_mul_intCast (neg_pos.2 ha)
      (hint.mono fun k ⟨n, hn⟩ ↦ ⟨-n, by rw [hn]; push_cast; ring⟩)
    exact ⟨-n, hn.mono fun k hk ↦ by rw [hk]; push_cast; ring⟩
  · exact ⟨0, hint.mono fun k ⟨n, hn⟩ ↦ by rw [hn, zero_mul, zero_mul]⟩
  · exact hconv.exists_eventually_eq_mul_intCast ha hint

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
/-- **Stabilization of quantized pairings of a disc moved by flows.** Let `σ` be a smooth disc in a
finite-dimensional boundaryless Hausdorff manifold `Y` and `ψ` a smooth compactly supported cutoff
on `ℂ`. There are finitely many smooth vector fields `V`, all vanishing outside one compact set,
and a neighbourhood `S` of `0` in their times, such that the discs `σ_t = φ^V_t ∘ σ` obtained by
flowing `σ` along them (`TauCeti.orderedFlowOf`), `t ∈ S`, have the following property. Let `Θₖ`
be continuous two-forms on `Y` whose readings in every preferred chart converge as distributions on
the chart target. If, eventually along `l`, the smoothed pairings
`∫ ψ(z) Θₖ(σ_t z)(∂ₛσ_t, ∂ₜσ_t) dz` take one value `cₖ` for all `t ∈ S`, and `cₖ` is an integer
multiple of a fixed `a`, then `cₖ` is eventually one fixed multiple of `a`. Here `∂ₛσ_t z` and
`∂ₜσ_t z` are the derivatives of the family `(t, z) ↦ σ_t z` at `(t, z)` along `(0, 1)` and
`(0, i)`. -/
theorem exists_forall_exists_int_eventually_eq_mul_of_orderedFlowOf [T2Space Y] {σ : ℂ → Y}
    (hσ : ContMDiff 𝓘(ℝ, ℂ) I ∞ σ) {ψ : ℂ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) :
    ∃ (d : ℕ) (V : Fin d → (y : Y) → TangentSpace I y) (C : Set Y) (S : Set (Fin d → ℝ)),
      IsCompact C ∧ (∀ i, ContMDiff I I.tangent ∞ fun y ↦ (⟨y, V i y⟩ : TangentBundle I Y)) ∧
      (∀ i, ∀ y ∉ C, V i y = 0) ∧ S ∈ 𝓝 0 ∧
      ∀ {ι : Type*} {l : Filter ι} {ν : Measure E} [ν.IsAddHaarMeasure]
        {Θ : ι → RoughForm I Y ℝ 2}, (∀ k, IsSmoothForm I 0 (Θ k)) →
        (∀ (y : Y) (φ : E → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
          tsupport φ ⊆ (extChartAt I y).target → ∀ m : Fin 2 → E,
            ∃ L, Tendsto (fun k ↦ ∫ v, φ v * (Θ k).inChartAt y v m ∂ν) l (𝓝 L)) →
        ∀ {c : ι → ℝ} {a : ℝ}, (∀ᶠ k in l, ∀ t ∈ S, ∫ z : ℂ, ψ z * Θ k (orderedFlowOf V t (σ z))
          ![mfderiv 𝓘(ℝ, (Fin d → ℝ) × ℂ) I (fun p ↦ orderedFlowOf V p.1 (σ p.2)) (t, z) (0, 1),
            mfderiv 𝓘(ℝ, (Fin d → ℝ) × ℂ) I (fun p ↦ orderedFlowOf V p.1 (σ p.2)) (t, z)
              (0, Complex.I)] = c k) →
        (∀ᶠ k in l, ∃ n : ℤ, c k = a * n) → ∃ n : ℤ, ∀ᶠ k in l, c k = a * n := by
  -- Fields spanning the tangent spaces along `σ (supp ψ)` give a family submersive there.
  obtain ⟨d, V, C, hC, -, hV, hVC, hsub⟩ :=
    exists_forall_eventually_isSubmersionAt_orderedFlowOf_comp (I := I)
      (hψc.isCompact.image hσ.continuous) isOpen_univ (subset_univ _) hσ
  have hc : ∀ i, IsCompleteVectorField (V i) := fun i ↦
    isCompleteVectorField_of_isCompact_of_eq_zero_off ((hV i).of_le (by simp)) hC (hVC i)
  set F : (Fin d → ℝ) × ℂ → Y := fun p ↦ orderedFlowOf V p.1 (σ p.2)
  have hF : ContMDiff 𝓘(ℝ, (Fin d → ℝ) × ℂ) I ∞ F := by
    have h : ContMDiff (𝓘(ℝ, Fin d → ℝ).prod 𝓘(ℝ, ℂ)) I ∞ F :=
      (contMDiff_orderedFlowOf_uncurry le_top hV hc).comp
        (contMDiff_fst.prodMk (hσ.comp contMDiff_snd))
    rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  -- The open set where the family is a submersion contains `{0} × supp ψ`.
  let Ω : Opens ((Fin d → ℝ) × ℂ) :=
    ⟨interior {p | Manifold.IsSubmersionAt (𝓘(ℝ, Fin d → ℝ).prod 𝓘(ℝ, ℂ)) I ∞ F p}, isOpen_interior⟩
  have hΩ : ({0} : Set (Fin d → ℝ)) ×ˢ tsupport ψ ⊆ Ω := by
    rintro ⟨t, z⟩ ⟨ht, hz⟩
    obtain rfl : t = 0 := ht
    exact mem_interior_iff_mem_nhds.2 (hsub z (mem_image_of_mem σ hz))
  have hsurj : ∀ x ∈ Ω, Surjective (mfderiv 𝓘(ℝ, (Fin d → ℝ) × ℂ) I F x) := by
    intro x hx
    have h := (interior_subset hx : Manifold.IsSubmersionAt (𝓘(ℝ, Fin d → ℝ).prod 𝓘(ℝ, ℂ)) I ∞ F x)
      |>.surjective_mfderiv (by simp)
    rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  obtain ⟨U, O, hU, hO, h0U, hψO, hUO⟩ :=
    generalized_tube_lemma isCompact_singleton hψc.isCompact Ω.isOpen hΩ
  -- A weight of integral one supported in `U`.
  obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (hU.mem_nhds (h0U (mem_singleton 0)))
  let β : ContDiffBump (0 : Fin d → ℝ) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let ρ : 𝓓(⟨U, hU⟩, ℝ) := ⟨β.normed volume, β.contDiff_normed, β.hasCompactSupport_normed,
    by rw [β.tsupport_normed_eq]; exact hrU⟩
  let ψ' : 𝓓(⟨O, hO⟩, ℝ) := ⟨ψ, hψ, hψc, hψO⟩
  refine ⟨d, V, C, U, hC, hV, hVC, hU.mem_nhds (h0U (mem_singleton 0)), ?_⟩
  intro ι l ν _ Θ hΘ hlim c a hcS hint
  exact exists_int_eventually_eq_mul_of_contMDiffOn_of_surjective_mfderiv (μX := volume) (ν := ν)
    (hF.contMDiffOn (s := Ω)) hsurj hΘ hlim hUO ρ ψ' β.integral_normed
    (hcS.mono fun k hk p hp ↦ hk p (ρ.tsupport_subset hp)) hint

end TauCeti
