/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.H1
import TauCeti.Analysis.PDE.EnergyForm.Restriction
import TauCeti.Analysis.PDE.MaximumPrinciple.Strong
import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Regularity.Chart
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# The strong maximum principle for weak solutions on a closed manifold

Let `M` be a closed manifold with a continuous Riemannian metric, Riemannian volume `dV` and
Sobolev space `H¹(M)` (`TauCeti.Manifold.SobolevH1`), let `V : M → ℝ` be continuous and let
`f ∈ L²(M)` be nonnegative almost everywhere. Suppose that `w ∈ H¹(M)` weakly solves the
Schrödinger equation `Δ⁺w + V w = f`, that is

`D(w, φ) + ∫ V w φ dV = ∫ f φ dV` for every smooth `φ`,

where `D` is the Dirichlet form, and that `w` agrees almost everywhere with a continuous
nonnegative function `u`. If `M` is connected, then either `u` vanishes identically or `u` is
positive everywhere (`TauCeti.Manifold.SobolevH1.eq_zero_or_forall_pos_of_dirichletForm_add_eq`).
Thus `w` may be any weak supersolution whose defect `Δ⁺w + V w` is a nonnegative `L²` function.

No sign condition on `V` is needed, and `u` is only assumed continuous, not `C²`: this is the
weak counterpart of the classical strong maximum principle
`TauCeti.Manifold.pos_of_laplaceBeltrami_le_mul`, for solutions whose second derivatives are not
yet known to exist. It is the positivity step for the nonnegative continuous minimizers of
variational problems such as the Yamabe problem, where it is applied with the potential
`V = aₙ⁻¹ (Scal_g - μ u^(pₙ - 2))` before any further regularity is available.

The proof is local. In the coordinates of a chart (`TauCeti.Manifold.SobolevH1.IsChartPDEData`),
`w` weakly solves the divergence-form equation `-div(a ∇w) + ρ V w = ρ f ≥ 0` with a uniformly
elliptic `a` and a bounded mass coefficient `ρ V` on a coordinate ball, and its chart reading has
the continuous representative `u ∘ ψ`. If `u` vanishes at a point, its essential infimum on every
ball about that point is `0`, so Moser's strong minimum principle for weak supersolutions
(`TauCeti.PDE.UniformlyEllipticOn.ae_value_eq_of_frequently_lt_add_lowerOrder`) gives `u = 0`
almost everywhere, hence everywhere, on a neighbourhood of the point. The zero set of `u` is
therefore open and closed.

## Main results

* `TauCeti.Manifold.SobolevH1.eq_zero_or_forall_pos_of_dirichletForm_add_eq`: on a connected
  closed manifold, a continuous nonnegative weak solution of `Δ⁺w + V w = f` with `f ≥ 0` is either
  identically zero or everywhere positive.

## References

* J. Moser, *On Harnack's theorem for elliptic differential equations*, Comm. Pure Appl. Math.
  **14** (1961), 577–591.
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer (2001), Theorem 8.19.
* J. M. Lee and T. H. Parker, *The Yamabe problem*, Bull. Amer. Math. Soc. 17 (1987), §4,
  Theorem 4.1.
-/

public section

open Bundle Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold

namespace SobolevH1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [IsManifold I ∞ M]
  [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

omit [I.Boundaryless] [T2Space M] in
/-- The strong minimum principle in the coordinates of a chart. Let `w` weakly solve
`Δ⁺w + V w = f` with `f ≥ 0` and let `g ≥ 0` represent its chart reading on a connected open
`B ⊆ Ω`. If `g` is continuous at a point `y₀ ∈ B` where it vanishes, then `g = 0` almost everywhere
on `B`. -/
private theorem IsChartPDEData.ae_eq_zero_of_dirichletForm_add_eq
    [Nonempty (Fin (finrank ℝ E))] {q : M} {Ω : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E)))}
    {T : SobolevH1 I M →L[ℝ] W1p volume Ω 2} (d : IsChartPDEData (I := I) q Ω T)
    {V f : M → ℝ} (hV : Continuous V) (hf : MemLp f 2 (riemannianVolume I M))
    (hf0 : 0 ≤ᵐ[riemannianVolume I M] f) {w : SobolevH1 I M}
    (hw : ∀ φ : C^∞⟮I, M; ℝ⟯, dirichletForm w (ofSmooth φ) +
        ∫ x, V x * toLp w x * φ x ∂riemannianVolume I M =
      ∫ x, f x * φ x ∂riemannianVolume I M)
    {B : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E)))} (hB : B ≤ Ω)
    (hBc : IsPreconnected (B : Set (EuclideanSpace ℝ (Fin (finrank ℝ E)))))
    {g : EuclideanSpace ℝ (Fin (finrank ℝ E)) → ℝ}
    (hval : W1p.value (W1p.restrictL hB (T w)) =ᵐ[volume.restrict (B : Set _)] g)
    (hg0 : ∀ y, 0 ≤ g y) {y₀ : EuclideanSpace ℝ (Fin (finrank ℝ E))} (hy₀ : y₀ ∈ B)
    (hgc : ContinuousAt g y₀) (hgy₀ : g y₀ = 0) :
    g =ᵐ[volume.restrict (B : Set _)] 0 := by
  have hBΩ : (B : Set (EuclideanSpace ℝ (Fin (finrank ℝ E)))) ⊆ Ω := hB
  have hBm : volume.restrict (B : Set (EuclideanSpace ℝ (Fin (finrank ℝ E)))) ≤
      volume.restrict (Ω : Set _) := Measure.restrict_mono hBΩ le_rfl
  -- In coordinates `w` is a supersolution of `-div(a ∇w) + ρ V w ≥ 0` on `Ω`, since `ρ f ≥ 0`.
  have hsuper (v : W1p0 volume Ω 2)
      (hv : ∀ᵐ y ∂volume.restrict (Ω : Set _), 0 ≤ W1p.value (v : W1p volume Ω 2) y) :
      0 ≤ PDE.energyFormH1 (chartMatrix (I := I) q) 0 (chartWeighted (I := I) q V) (T w)
        (v : W1p volume Ω 2) := by
    rw [d.energyFormH1_eq_setIntegral_of_dirichletForm_add_eq hV hf hw]
    have hfabs := (ae_eq_restrict_chartSet_iff q d.mapsTo_target).1
      (ae_restrict_of_ae (hf0.mono fun x hx ↦ (abs_of_nonneg hx).symm))
    refine integral_nonneg_of_ae ?_
    filter_upwards [hv, hfabs] with y hy hfy
    rw [chartWeighted_apply, hfy]
    exact mul_nonneg (mul_nonneg (chartVolumeDensity_nonneg _ _) (abs_nonneg _)) hy
  obtain ⟨lam, Lam, hell⟩ := d.exists_uniformlyEllipticOn
  obtain ⟨C, hC⟩ := d.exists_norm_chartWeighted_le hV
  -- Since `g` vanishes at `y₀`, the essential infimum of the reading of `w` on balls about `y₀`
  -- is `0`.
  have hfreq : ∀ ρ > 0, ball y₀ ρ ⊆ (B : Set _) → ∀ ε > 0, ∃ᵐ y ∂volume.restrict (ball y₀ ρ),
      W1p.value (W1p.restrictL hB (T w)) y < 0 + ε := by
    intro ρ hρ hρB ε hε
    have hnear : ∀ᶠ y in 𝓝 y₀, g y < ε := hgc.eventually (gt_mem_nhds (by rwa [hgy₀]))
    refine ((isOpen_ball.frequently_ae_restrict_of_eventually_nhds
      (subset_closure (mem_ball_self hρ)) hnear).and_eventually
      (ae_restrict_of_ae_restrict_of_subset hρB hval)).mono fun y ⟨hy, hyv⟩ ↦ ?_
    rwa [hyv, zero_add]
  -- By the strong minimum principle the reading of `w` vanishes almost everywhere on `B`.
  have hzero := (hell.mono_set hBΩ).ae_value_eq_of_frequently_lt_add_lowerOrder
    (u := W1p.restrictL hB (T w)) (b := 0) (beta := 0) (m := 0)
    (d.aestronglyMeasurable_chartMatrix.mono_measure hBm) aestronglyMeasurable_const
    (((continuousOn_chartWeighted q d.mapsTo_target hV.continuousOn).aestronglyMeasurable
      Ω.isOpen.measurableSet).mono_measure hBm)
    (fun _ _ ↦ by simp) (fun y hy ↦ hC y (hBΩ hy)) hBc
    (fun v hv ↦ by
      rw [PDE.energyFormH1_restrictL]
      exact hsuper _ (W1p0.ae_nonneg_value_extendByZeroL hB hv))
    (hval.mono fun y hy ↦ hy ▸ hg0 _) (.of_forall fun _ ↦ by simp) hy₀ hfreq
  exact hval.symm.trans hzero

/-- The local step of the strong maximum principle: a continuous nonnegative representative of a
weak solution of `Δ⁺w + V w = f` with `f ≥ 0` which vanishes at a point vanishes on a
neighbourhood of it. -/
private theorem eventually_eq_zero_of_dirichletForm_add_eq [Nonempty (Fin (finrank ℝ E))]
    {V f : M → ℝ} (hV : Continuous V) (hf : MemLp f 2 (riemannianVolume I M))
    (hf0 : 0 ≤ᵐ[riemannianVolume I M] f) {w : SobolevH1 I M} {u : M → ℝ} (hu : Continuous u)
    (hwu : toLp w =ᵐ[riemannianVolume I M] u) (hu0 : ∀ x, 0 ≤ u x)
    (hw : ∀ φ : C^∞⟮I, M; ℝ⟯, dirichletForm w (ofSmooth φ) +
        ∫ x, V x * toLp w x * φ x ∂riemannianVolume I M =
      ∫ x, f x * φ x ∂riemannianVolume I M)
    {q : M} (hq : u q = 0) : ∀ᶠ x in 𝓝 q, u x = 0 := by
  obtain ⟨Ω, T, d⟩ := exists_isChartPDEData (I := I) q
  set y₀ := (finBasis ℝ E).euclideanEquivL (extChartAt I q q)
  obtain ⟨R, hR, hRΩ⟩ := Metric.isOpen_iff.1 Ω.isOpen y₀ d.mem_domain
  let B : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E))) := ⟨ball y₀ R, isOpen_ball⟩
  have hB : B ≤ Ω := hRΩ
  -- On the coordinate ball `B`, `u ∘ ψ` is a continuous representative of the reading of `w`.
  have hcont : ContinuousOn (fun y ↦ u (chartInvMap (I := I) q y)) Ω :=
    hu.comp_continuousOn (continuousOn_chartInvMap q d.mapsTo_target)
  have hval : W1p.value (W1p.restrictL hB (T w)) =ᵐ[volume.restrict (B : Set _)]
      fun y ↦ u (chartInvMap (I := I) q y) :=
    (d.value_restrictL_ae hB w).trans (ae_restrict_of_ae_restrict_of_subset hRΩ
      ((ae_eq_restrict_chartSet_iff q d.mapsTo_target).1 (ae_restrict_of_ae hwu)))
  have hzero := d.ae_eq_zero_of_dirichletForm_add_eq hV hf hf0 hw hB
    (convex_ball y₀ R).isPreconnected hval (fun _ ↦ hu0 _) (mem_ball_self hR)
    (hcont.continuousAt (Ω.isOpen.mem_nhds d.mem_domain))
    (by rw [chartInvMap_euclideanEquivL_extChartAt (mem_extChartAt_source q), hq])
  -- Hence `u ∘ ψ` vanishes on `B`, and `u` on the neighbourhood `chartSet q B` of `q`.
  have hEq : EqOn (fun y ↦ u (chartInvMap (I := I) q y)) 0 (B : Set _) :=
    Measure.eqOn_open_of_ae_eq hzero B.isOpen (hcont.mono hRΩ) continuousOn_const
  filter_upwards [(isOpen_chartSet q B).mem_nhds (mem_chartSet_self q (mem_ball_self hR))]
    with x hx
  have h := hEq (mapsTo_euclideanEquivL_extChartAt_chartSet q B hx)
  dsimp only [Pi.zero_apply] at h
  rwa [chartInvMap_euclideanEquivL_extChartAt (chartSet_subset_source q B hx)] at h

/-- **The strong maximum principle for weak solutions on a closed manifold.** Let `M` be a
connected closed manifold with a continuous Riemannian metric, let `V : M → ℝ` be continuous, let
`f ∈ L²(M)` be nonnegative almost everywhere, and let `w ∈ H¹(M)` weakly solve `Δ⁺w + V w = f`,
that is `D(w, φ) + ∫ V w φ dV = ∫ f φ dV` for every smooth `φ`. If `w` agrees almost everywhere
with a continuous nonnegative function `u`, then either `u = 0` or `u` is positive everywhere. No
sign condition on `V` is needed. -/
theorem eq_zero_or_forall_pos_of_dirichletForm_add_eq [PreconnectedSpace M] {V f : M → ℝ}
    (hV : Continuous V) (hf : MemLp f 2 (riemannianVolume I M))
    (hf0 : 0 ≤ᵐ[riemannianVolume I M] f) {w : SobolevH1 I M} {u : M → ℝ} (hu : Continuous u)
    (hwu : toLp w =ᵐ[riemannianVolume I M] u) (hu0 : ∀ x, 0 ≤ u x)
    (hw : ∀ φ : C^∞⟮I, M; ℝ⟯, dirichletForm w (ofSmooth φ) +
        ∫ x, V x * toLp w x * φ x ∂riemannianVolume I M =
      ∫ x, f x * φ x ∂riemannianVolume I M) :
    u = 0 ∨ ∀ x, 0 < u x := by
  -- The zero set of `u` is closed, and open by the local step.
  have hopen : IsOpen {x | u x = 0} := by
    rcases Nat.eq_zero_or_pos (finrank ℝ E) with hdim | hdim
    · -- In dimension zero every chart source is a singleton, so `M` is discrete.
      have : Subsingleton E := finrank_zero_iff.1 hdim
      have : Subsingleton H := I.injective.subsingleton
      have : DiscreteTopology M := ChartedSpace.discreteTopology H M
      exact isOpen_discrete _
    · have : Nonempty (Fin (finrank ℝ E)) := Fin.pos_iff_nonempty.1 hdim
      exact isOpen_iff_mem_nhds.2 fun q hq ↦
        eventually_eq_zero_of_dirichletForm_add_eq hV hf hf0 hu hwu hu0 hw hq
  rcases isClopen_iff.1 ⟨isClosed_eq hu continuous_const, hopen⟩ with h | h
  · exact .inr fun x ↦ (hu0 x).lt_of_ne' fun hx ↦ (eq_empty_iff_forall_notMem.1 h) x hx
  · exact .inl (funext fun x ↦ (eq_univ_iff_forall.1 h) x)

end SobolevH1

end TauCeti.Manifold
