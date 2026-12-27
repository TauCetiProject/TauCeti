/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Chart
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Pregluing
public import TauCeti.Geometry.Symplectic.Floer.Pregluing.EndChart.ThinNeck
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Domain

/-!
# Thin necks of solutions on plumbed spheres converging to two broken pairs of pants

Let `w_k` be maps on the plumbed spheres `ℂ ∖ {c_q, ψ_k(1), c_r}` of neck lengths `2R_k`,
`R_k → ∞`, with `ψ_k` the plumbing maps (`TauCeti.ThricePuncturedSphere.Puncture.plumbingMap`),
which converge to two pairs of pants broken at an orbit: `w_k → u` and `w_k ∘ ψ_k → u'` in `C¹`,
locally uniformly on `S = ℂ ∖ {0, 1}`, where the end `q ≠ ∞` of `u` and the output end of `u'`
converge to the same orbit `x`. Suppose that on the neck and on the four ends the `w_k` solve the
Floer equation of the end data, with values in a compact set `K` on which every one-periodic orbit
of the end Hamiltonians is nondegenerate, and that no energy is lost: the loops of `w_k` along the
four ends have actions tending to those of the end orbits of `u` and `u'`.

This file proves that the necks and ends of such a sequence are exponentially thin (in the namespace
`TauCeti.SymplecticForm`,
`exists_pos_eventually_norm_comp_sub_add_norm_fderiv_sub_smulRight_le_of_plumbed`): with constants
`C`, `κ > 0` and `ρ ≥ 0` independent of `k`, for all large `k` the map `w_k` is within
`C e^{-κ (R_k - |s - R_k|)}` of the stationary cylinder over `x` on the neck `|s - R_k| ≤ R_k - ρ`
of the end `q`, and within `C e^{-κ s}` of those over the end orbits for `s ≥ ρ` on the four ends.
These are the bounds assumed in
`TauCeti.Floer.eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueComposition`.

When a cylinder breaks off one end of a pair of pants, the neck is a part of a half-cylinder on
which the maps are defined
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.ThinNeck`). Here it is the strip
`0 < s < 2R_k` between two pairs of pants, so the proof uses the statements for necks on strips.

* **The neck.** The loops of `w_k` at a fixed height `s` of the end `q` converge to those of `u`,
  and at the height `2R_k + s`, `s < 0`, they are the loops of `w_k ∘ ψ_k` in the end chart `φ_∞`
  and converge to those of `u'`. Both limits have actions tending to that of `x`, so the neck has
  small energy and is close to `x`
  (`eventually_eventually_norm_sub_le_and_integral_floerEnergyDensity_le_neck_of_Ioo`), and Floer
  strips of small energy near a nondegenerate orbit decay exponentially from both ends
  (`exists_pos_forall_norm_sub_add_norm_fderiv_sub_smulRight_le_mul_exp_min`); together these are
  the neck bounds on strips
  (`exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_neck_of_tendsto`).
* **The ends.** These are the bounds read in end charts for maps which are regular and solve the
  equation for all large `k` only
  (`exists_pos_eventually_norm_comp_sub_add_norm_fderiv_sub_smulRight_le_of_end_of_tendsto`), for
  the maps `w_k` and `w_k ∘ ψ_k`. On a fixed part of a pair of pants, away from the neck, these are
  regular for all large `k`.

The target is a symplectic vector space.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lectures 1 and 3, on the behaviour of necks under breaking and on the
  surjectivity of the gluing map.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the gluing of pairs of pants along a common orbit.
-/

public section

open Filter Set Function Topology MeasureTheory TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open TauCeti.Complex (realChart)
open scoped NNReal Manifold

namespace TauCeti.SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {W : Set (ℝ × V)} {K : Set V}

/-! ### The neck and the ends of the plumbed spheres -/

section Pieces

variable {q r : Puncture} (hq : q ≠ inf) (hrq : r ≠ q) (hr : r ≠ inf) {ι : Type*} {l : Filter ι}
  {w : ι → ℝ × ℝ → V} {R : ι → ℝ} (hR : Tendsto R l atTop) [l.IsCountablyGenerated]
  (hw : ∀ k, ContDiffOn ℝ 1 (w k)
    (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter]))
  {H : ℝ → V → ℝ} (hH : Continuous (uncurry H)) {u : ℝ × ℝ → V}
  (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
include hq hrq hr hR hw hH hu

/-- The loops of `w_k` at a fixed height of the end `q` converge to those of `u`. -/
private theorem tendsto_comp_positiveEndChart_and_tendsto_hamiltonianAction
    (hwu : TendstoLocallyUniformlyOn w u l thricePuncturedSphereReal)
    (hdwu : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ u) l
      thricePuncturedSphereReal) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun k ↦ (w k ∘ positiveEndChart q) (s, 0)) l
        (𝓝 ((u ∘ positiveEndChart q) (s, 0))) ∧
      Tendsto (fun k ↦ ω.hamiltonianAction H (fun t ↦ (w k ∘ positiveEndChart q) (s, t))) l
        (𝓝 (ω.hamiltonianAction H (fun t ↦ (u ∘ positiveEndChart q) (s, t)))) :=
  ω.tendsto_comp_and_tendsto_hamiltonianAction_of_tendstoLocallyUniformlyOn hH
    (isOpen_fst_positiveEndCoord_lt q (s + 1)) (hu.mono inter_subset_left)
    (eventually_contDiffOn_fst_positiveEndCoord_lt_of_movingEndsDomain_plumbingMap hq hrq hr hR
      (.of_forall hw) _) (hwu.mono inter_subset_left)
    (hdwu.mono inter_subset_left) ((isOpen_Ioo (a := 0) (b := s + 1)).prod isOpen_univ)
    (contDiff_positiveEndChart q 1).contDiffOn
    (fun ζ hζ ↦ ⟨positiveEndChart_mem_thricePuncturedSphereReal hζ.1.1, by
      simpa only [mem_preimage, fst_positiveEndCoord_positiveEndChart, mem_Iio] using hζ.1.2⟩)
    fun t _ ↦ ⟨⟨hs, lt_add_one s⟩, mem_univ t⟩

/-- The loops of `w_k` at the height `2R_k + s` of the end `q`, for a fixed `s < 0`, are the loops
of `w_k ∘ ψ_k` along the end at `∞`, and converge to those of the inserted map in action. -/
private theorem tendsto_hamiltonianAction_comp_positiveEndChart_add
    (hwu : TendstoLocallyUniformlyOn (fun k ↦ w k ∘ realChart (q.plumbingMap (2 * R k))) u l
      thricePuncturedSphereReal)
    (hdwu : TendstoLocallyUniformlyOn
      (fun k ↦ fderiv ℝ (w k ∘ realChart (q.plumbingMap (2 * R k)))) (fderiv ℝ u) l
      thricePuncturedSphereReal) {s : ℝ} (hs : s < 0) :
    Tendsto (fun k ↦
        ω.hamiltonianAction H (fun t ↦ (w k ∘ positiveEndChart q) (s + 2 * R k, t))) l
      (𝓝 (ω.hamiltonianAction H (fun t ↦ (u ∘ endChart inf) (s, t)))) := by
  refine (ω.tendsto_comp_and_tendsto_hamiltonianAction_of_tendstoLocallyUniformlyOn hH
    (isOpen_fst_positiveEndCoord_lt inf (1 - s)) (hu.mono inter_subset_left)
    (eventually_contDiffOn_comp_realChart_plumbingMap hq hrq hr hR (.of_forall hw) _)
    (hwu.mono inter_subset_left)
    (hdwu.mono inter_subset_left) ((isOpen_Ioo (a := s - 1) (b := 0)).prod isOpen_univ)
    (contDiff_endChart inf 1).contDiffOn
    (fun ζ hζ ↦ ⟨endChart_inf_mem_thricePuncturedSphereReal_of_nonpos hζ.1.2.le ζ.2, ?_⟩)
    fun t _ ↦ ⟨⟨sub_one_lt s, hs⟩, mem_univ t⟩).2.congr fun k ↦ ?_
  · rw [mem_preimage, show endChart inf ζ = positiveEndChart inf (-ζ.1, -ζ.2) by
      rw [positiveEndChart_inf, neg_neg, neg_neg], fst_positiveEndCoord_positiveEndChart, mem_Iio]
    linarith [hζ.1.1]
  · congr 1
    funext t
    have h := endChart_add_eq_realChart_plumbingMap q (2 * R k) (s, t)
    rw [Prod.mk_add_mk, add_zero, ← positiveEndChart_of_endSign_eq_one (endSign_eq_one hq)] at h
    simp only [comp_apply, h]

end Pieces

/-- **Uniform neck and end bounds for maps converging to two pairs of pants broken at an orbit.**
Let `(J_e, H_e)`, for every end `e`, and `(J'_e, H'_e)`, for `e ≠ ∞`, be end data of a receiving and
of an inserted pair of pants: `C³` Hamiltonians of period one in time with globally Lipschitz
suspensions, and almost complex structures of period one, `C²` near `ℝ × K` and tamed by `ω` on the
compact set `K`, with every one-periodic orbit in `K` nondegenerate. Let `x` be a one-periodic orbit
of `H_q` in `K`, `q ≠ ∞`, and let `y_e`, for `e ≠ q`, and `y'_e`, for `e ≠ ∞`, be ones of `H_e` and
`H'_e`. Let `u`, `u'` be `C¹` maps on `S` whose loops along the ends converge to these orbits in
action and, except along the end at `∞` of `u'`, at `t = 0`, the end `q` of `u` and the end at `∞`
of `u'`, read in `φ_∞` as `s → -∞`, both belonging to `x`.

Let `R_k → ∞` and let `w_k` be `C³` maps on the plumbed spheres of neck lengths `2R_k`, with
plumbing maps `ψ_k`, such that `w_k → u` and `w_k ∘ ψ_k → u'` in `C¹`, locally uniformly on `S`, and
which, for large `k`, take values in `K` and solve the Floer equations of the end data on the neck
`R₁ ≤ s ≤ 2R_k - R₁` of the end `q` and beyond the height `R₁` of the ends `e ≠ q` of the receiving
and `e ≠ ∞` of the inserted pair of pants, with actions there tending to those of `y_e` and `y'_e`.

Then one choice of `C`, `κ > 0` and `ρ ≥ 0` gives, for all large `k` and `t ∈ [0, 1]`, the bound
`C e^{-κ (R_k - |s - R_k|)}` on the distance of `w_k`, in values and derivatives, to the stationary
cylinder over `x` on the neck `|s - R_k| ≤ R_k - ρ`, and `C e^{-κ s}` on those to the stationary
cylinders over `y_e` and `y'_e` for `s ≥ ρ` on the other ends. -/
theorem exists_pos_eventually_norm_comp_sub_add_norm_fderiv_sub_smulRight_le_of_plumbed
    {q r : Puncture} (hq : q ≠ inf) (hrq : r ≠ q) (hr : r ≠ inf) {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {H H' : Puncture → ℝ → V → ℝ}
    {J J' : Puncture → ℝ → V → AlmostComplexStructure V}
    (hH : ∀ e, ContDiff ℝ 3 (uncurry (H e))) (hH' : ∀ e ≠ inf, ContDiff ℝ 3 (uncurry (H' e)))
    (hHper : ∀ e, Periodic (H e) 1) (hH'per : ∀ e ≠ inf, Periodic (H' e) 1) (hW : IsOpen W)
    (hJ : ∀ e, ContDiffOn ℝ 2
      (fun p : ℝ × V ↦ (J e p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJ' : ∀ e ≠ inf, ContDiffOn ℝ 2
      (fun p : ℝ × V ↦ (J' e p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJper : ∀ e, Periodic (J e) 1) (hJ'per : ∀ e ≠ inf, Periodic (J' e) 1) (hK : IsCompact K)
    (hKW : univ ×ˢ K ⊆ W) (hJt : ∀ e t, ∀ y ∈ K, ω.Tames (J e t y))
    (hJ't : ∀ e ≠ inf, ∀ t, ∀ y ∈ K, ω.Tames (J' e t y)) {L L' : Puncture → ℝ≥0}
    (hL : ∀ e, LipschitzWith (L e) (ω.timeDependentHamiltonianSuspension (H e)))
    (hL' : ∀ e ≠ inf, LipschitzWith (L' e) (ω.timeDependentHamiltonianSuspension (H' e)))
    (hnd : ∀ e, ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H e t) (y t)) t) → (∀ t, y t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow (H e) (hL e) 0 1) (y 0))
    (hnd' : ∀ e (he : e ≠ inf), ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H' e t) (y t)) t) → (∀ t, y t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow (H' e) (hL' e he) 0 1)
        (y 0))
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H q t) (x t)) t)
    (hxper : Periodic x 1) (hxK : ∀ t, x t ∈ K) {y y' : Puncture → ℝ → V}
    (hy : ∀ e ≠ q, ∀ t, HasDerivAt (y e) (ω.hamiltonianVectorField (H e t) (y e t)) t)
    (hyper : ∀ e ≠ q, Periodic (y e) 1) (hyK : ∀ e ≠ q, ∀ t, y e t ∈ K)
    (hy' : ∀ e ≠ inf, ∀ t, HasDerivAt (y' e) (ω.hamiltonianVectorField (H' e t) (y' e t)) t)
    (hy'per : ∀ e ≠ inf, Periodic (y' e) 1) (hy'K : ∀ e ≠ inf, ∀ t, y' e t ∈ K)
    {u u' : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hu' : ContDiffOn ℝ 1 u' thricePuncturedSphereReal)
    (hux : Tendsto (fun s ↦ (u ∘ positiveEndChart q) (s, 0)) atTop (𝓝 (x 0)))
    (hAux : Tendsto
      (fun s ↦ ω.hamiltonianAction (H q) (fun t ↦ (u ∘ positiveEndChart q) (s, t))) atTop
      (𝓝 (ω.hamiltonianAction (H q) x)))
    (huy : ∀ e ≠ q, Tendsto (fun s ↦ (u ∘ positiveEndChart e) (s, 0)) atTop (𝓝 (y e 0)))
    (hAuy : ∀ e ≠ q, Tendsto
      (fun s ↦ ω.hamiltonianAction (H e) (fun t ↦ (u ∘ positiveEndChart e) (s, t))) atTop
      (𝓝 (ω.hamiltonianAction (H e) (y e))))
    (hAu'x : Tendsto (fun s ↦ ω.hamiltonianAction (H q) (fun t ↦ (u' ∘ endChart inf) (s, t))) atBot
      (𝓝 (ω.hamiltonianAction (H q) x)))
    (hu'y : ∀ e ≠ inf, Tendsto (fun s ↦ (u' ∘ positiveEndChart e) (s, 0)) atTop (𝓝 (y' e 0)))
    (hAu'y : ∀ e ≠ inf, Tendsto
      (fun s ↦ ω.hamiltonianAction (H' e) (fun t ↦ (u' ∘ positiveEndChart e) (s, t))) atTop
      (𝓝 (ω.hamiltonianAction (H' e) (y' e))))
    {w : ι → ℝ × ℝ → V} {R : ι → ℝ} (hR : Tendsto R l atTop)
    (hw : ∀ k, ContDiffOn ℝ 3 (w k)
      (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter]))
    {R₁ : ℝ} (hwK : ∀ᶠ k in l, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → ζ.1 ≤ 2 * R k - R₁ →
      (w k ∘ positiveEndChart q) ζ ∈ K)
    (hwF : ∀ᶠ k in l, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → ζ.1 ≤ 2 * R k - R₁ →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J q ζ.2 ((w k ∘ positiveEndChart q) ζ))
        (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ H q z.2) (w k ∘ positiveEndChart q) ζ :
          ℝ × ℝ →ₗ[ℝ] V))
    (hwKy : ∀ e ≠ q, ∀ᶠ k in l, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → (w k ∘ positiveEndChart e) ζ ∈ K)
    (hwFy : ∀ e ≠ q, ∀ᶠ k in l, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J e ζ.2 ((w k ∘ positiveEndChart e) ζ))
        (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ H e z.2) (w k ∘ positiveEndChart e) ζ :
          ℝ × ℝ →ₗ[ℝ] V))
    (hAwy : ∀ e ≠ q, ∀ᶠ k in l, Tendsto
      (fun s ↦ ω.hamiltonianAction (H e) (fun t ↦ (w k ∘ positiveEndChart e) (s, t))) atTop
      (𝓝 (ω.hamiltonianAction (H e) (y e))))
    (hwKy' : ∀ e ≠ inf, ∀ᶠ k in l, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 →
      ((w k ∘ realChart (q.plumbingMap (2 * R k))) ∘ positiveEndChart e) ζ ∈ K)
    (hwFy' : ∀ e ≠ inf, ∀ᶠ k in l, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J' e ζ.2 (((w k ∘ realChart (q.plumbingMap (2 * R k))) ∘ positiveEndChart e) ζ))
        (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ H' e z.2)
          ((w k ∘ realChart (q.plumbingMap (2 * R k))) ∘ positiveEndChart e) ζ : ℝ × ℝ →ₗ[ℝ] V))
    (hAwy' : ∀ e ≠ inf, ∀ᶠ k in l, Tendsto
      (fun s ↦ ω.hamiltonianAction (H' e)
        (fun t ↦ ((w k ∘ realChart (q.plumbingMap (2 * R k))) ∘ positiveEndChart e) (s, t))) atTop
      (𝓝 (ω.hamiltonianAction (H' e) (y' e))))
    (hwu : TendstoLocallyUniformlyOn w u l thricePuncturedSphereReal)
    (hdwu : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ u) l
      thricePuncturedSphereReal)
    (hwu' : TendstoLocallyUniformlyOn (fun k ↦ w k ∘ realChart (q.plumbingMap (2 * R k))) u' l
      thricePuncturedSphereReal)
    (hdwu' : TendstoLocallyUniformlyOn
      (fun k ↦ fderiv ℝ (w k ∘ realChart (q.plumbingMap (2 * R k)))) (fderiv ℝ u') l
      thricePuncturedSphereReal) :
    ∃ C, ∃ κ > 0, ∃ ρ ≥ 0,
      (∀ᶠ k in l, ∀ s, |s - R k| ≤ R k - ρ → ∀ t ∈ Icc (0 : ℝ) 1,
        ‖(w k ∘ positiveEndChart q) (s, t) - x t‖ +
          ‖fderiv ℝ (w k ∘ positiveEndChart q) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H q t) (x t))‖ ≤
              C * Real.exp (-(κ * (R k - |s - R k|)))) ∧
      (∀ e ≠ q, ∀ᶠ k in l, ∀ s, ρ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
        ‖(w k ∘ positiveEndChart e) (s, t) - y e t‖ +
          ‖fderiv ℝ (w k ∘ positiveEndChart e) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
              (ω.hamiltonianVectorField (H e t) (y e t))‖ ≤ C * Real.exp (-(κ * s))) ∧
      (∀ e ≠ inf, ∀ᶠ k in l, ∀ s, ρ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
        ‖((w k ∘ realChart (q.plumbingMap (2 * R k))) ∘ positiveEndChart e) (s, t) - y' e t‖ +
          ‖fderiv ℝ ((w k ∘ realChart (q.plumbingMap (2 * R k))) ∘ positiveEndChart e) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
              (ω.hamiltonianVectorField (H' e t) (y' e t))‖ ≤ C * Real.exp (-(κ * s))) := by
  -- The neck, between the end `q` of `u` and the end at `∞` of `u'`.
  have hneck := exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_neck_of_tendsto
    (hH q) (hHper q) hW (hJ q) (hJper q) hK hKW (hJt q) (hL q) (hnd q) hxper hx hxK hux hAux hAu'x
    (w := fun k ↦ w k ∘ positiveEndChart q) (a₀ := max R₁ 0) hR
    (.of_forall fun k ↦
      (contDiffOn_fst_positiveEndCoord_lt_of_movingEndsDomain_plumbingMap hq hrq hr (hw k)
        (sub_le_self _ (le_max_right R₁ 0))).comp (contDiff_positiveEndChart q 3).contDiffOn
        fun ζ hζ ↦ ⟨positiveEndChart_mem_thricePuncturedSphereReal
          ((le_max_right R₁ 0).trans_lt hζ.1.1), by
            simpa only [mem_preimage, fst_positiveEndCoord_positiveEndChart, mem_Iio] using hζ.1.2⟩)
    (.of_forall fun k s _ t ↦ by simp only [comp_apply, positiveEndChart_add_one])
    (hwK.mono fun k hk ζ hζ ↦ hk ζ ((le_max_left _ _).trans hζ.1.le) (by
      linarith [hζ.2, le_max_left R₁ 0]))
    (hwF.mono fun k hk ζ hζ ↦ hk ζ ((le_max_left _ _).trans hζ.1.1.le) (by
      linarith [hζ.1.2, le_max_left R₁ 0]))
  have hslice {s : ℝ} (hs : 0 < s) := tendsto_comp_positiveEndChart_and_tendsto_hamiltonianAction
    (ω := ω) hq hrq hr hR (fun k ↦ (hw k).of_le (by norm_num)) (hH q).continuous hu hwu hdwu hs
  obtain ⟨C₁, κ₁, hκ₁, ρ₁, hρ₁, hb₁⟩ := hneck
    ((eventually_gt_atTop 0).mono fun s hs ↦ (hslice hs).1)
    ((eventually_gt_atTop 0).mono fun s hs ↦ (hslice hs).2)
    ((eventually_lt_atBot 0).mono fun s hs ↦
      tendsto_hamiltonianAction_comp_positiveEndChart_add hq hrq hr hR
        (fun k ↦ (hw k).of_le (by norm_num)) (hH q).continuous hu' hwu' hdwu' hs)
  -- The ends of the two pairs of pants which are not glued; each lies below the height `1` of any
  -- other end.
  have hmem {e e' : Puncture} (h : e' ≠ e) (z : ℝ × ℝ) (hz : 0 < z.1) : positiveEndChart e' z ∈
      thricePuncturedSphereReal ∩ (fun z ↦ (positiveEndCoord e z).1) ⁻¹' Iio 1 :=
    (positiveEndChart_mem_and_fst_positiveEndCoord_nonpos h hz).imp_right (·.trans_lt one_pos)
  have hends := exists_pos_forall_mem_eventually_le_mul_exp (l := l)
    (E := {e : Puncture ⊕ Puncture | Sum.elim (· ≠ q) (· ≠ inf) e}) (Set.toFinite _)
    (h := Sum.elim
      (fun e k s t ↦ ‖(w k ∘ positiveEndChart e) (s, t) - y e t‖ +
        ‖fderiv ℝ (w k ∘ positiveEndChart e) (s, t) -
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H e t) (y e t))‖)
      (fun e k s t ↦
        ‖((w k ∘ realChart (q.plumbingMap (2 * R k))) ∘ positiveEndChart e) (s, t) - y' e t‖ +
          ‖fderiv ℝ ((w k ∘ realChart (q.plumbingMap (2 * R k))) ∘ positiveEndChart e) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
              (ω.hamiltonianVectorField (H' e t) (y' e t))‖)) (by
    rintro (e | e) he
    · exact exists_pos_eventually_norm_comp_sub_add_norm_fderiv_sub_smulRight_le_of_end_of_tendsto
        (hH e) (hHper e) hW (hJ e) (hJper e) hK hKW (hJt e) (hL e) (hnd e) (hyper e he) (hy e he)
        (hyK e he)
        (isOpen_fst_positiveEndCoord_lt q 1) (contDiff_positiveEndChart e 3)
        (hmem he) (positiveEndChart_add_one e)
        (hu.mono inter_subset_left) (huy e he) (hAuy e he)
        (eventually_contDiffOn_fst_positiveEndCoord_lt_of_movingEndsDomain_plumbingMap hq hrq hr hR
          (.of_forall hw) 1) (hwKy e he) (hwFy e he) (hAwy e he)
        (hwu.mono inter_subset_left) (hdwu.mono inter_subset_left)
    · exact exists_pos_eventually_norm_comp_sub_add_norm_fderiv_sub_smulRight_le_of_end_of_tendsto
        (hH' e he) (hH'per e he) hW (hJ' e he) (hJ'per e he) hK hKW (hJ't e he) (hL' e he)
        (hnd' e he) (hy'per e he) (hy' e he) (hy'K e he) (isOpen_fst_positiveEndCoord_lt inf 1)
        (contDiff_positiveEndChart e 3) (hmem he)
        (positiveEndChart_add_one e) (hu'.mono inter_subset_left) (hu'y e he) (hAu'y e he)
        (eventually_contDiffOn_comp_realChart_plumbingMap hq hrq hr hR (.of_forall hw) 1)
        (hwKy' e he) (hwFy' e he) (hAwy' e he)
        (hwu'.mono inter_subset_left) (hdwu'.mono inter_subset_left))
  -- One choice of constants. Nothing is claimed beyond the neck.
  obtain ⟨C, κ, hκ, ρ, hρ, hb, -, he⟩ := exists_pos_eventually_le_mul_exp_of_neck_of_ends
    (g := fun _ _ _ ↦ 0) ⟨max C₁ 0, κ₁, hκ₁, ρ₁, hρ₁, hb₁.mono fun k hk s hs t ht ↦
      (hk s hs t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le),
      .of_forall fun k s _ t _ ↦ mul_nonneg (le_max_right _ _) (Real.exp_pos _).le⟩ hends
  exact ⟨C, κ, hκ, ρ, hρ, hb, fun e h ↦ he (.inl e) h, fun e h ↦ he (.inr e) h⟩

end TauCeti.SymplecticForm
