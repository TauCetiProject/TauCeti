/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Terry.WeightedAdjointPairing.LocalAlgebra
public import TauCeti.Analysis.ODE.Complex.LinearSystem
public import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
public import Mathlib.Topology.Germ
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Native companion systems for weighted adjoints

This file constructs the native analytic companion systems and proves that every companion
solution reconstructs a genuine scalar solution of the original changing-Serre equation.
-/

public section

open Complex Filter UpperHalfPlane Derivative Module
open scoped ENNReal Manifold Topology
open scoped ModularForm

namespace TauCeti

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- In one complex variable every analytic Banach-space-valued map has a coefficient-sequence
presentation of its local formal multilinear series. -/
private theorem analyticAt_exists_mkPiRingSeries
    {f : ℂ → E} {z₀ : ℂ} (hf : AnalyticAt ℂ f z₀) :
    ∃ As : ℕ → E, ∃ r : ENNReal,
      HasFPowerSeriesOnBall f (mkPiRingSeries ℂ As) z₀ r := by
  obtain ⟨p, r, hp⟩ := hf
  let As : ℕ → E := fun n ↦ p n (fun _ ↦ 1)
  have hseries : mkPiRingSeries ℂ As = p := by
    ext n
    rw [mkPiRingSeries_def, ← (p n).mkPiRing_apply_one_eq_self]
  exact ⟨As, r, hseries ▸ hp⟩

/-- The vector space of entire solutions of the homogeneous system `v' = A v`. -/
def homogeneousLinearSystemSolutions (A : ℂ → E →L[ℂ] E) : Submodule ℂ (ℂ → E) where
  carrier := {v | ∀ z, HasDerivAt v (A z (v z)) z}
  zero_mem' := by
    intro z
    simp
  add_mem' := by
    intro v w hv hw z
    simpa only [Pi.add_apply, map_add] using (hv z).add (hw z)
  smul_mem' := by
    intro c v hv z
    simpa only [Pi.smul_apply, map_smul] using (hv z).const_smul c

/-- Evaluation at an ordinary point, as a linear map on the homogeneous solution space. -/
@[expose]
def homogeneousLinearSystemEvaluation (A : ℂ → E →L[ℂ] E) (z₀ : ℂ) :
    homogeneousLinearSystemSolutions A →ₗ[ℂ] E where
  toFun v := v.val z₀
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Native analytic ODE existence and uniqueness identifies the complete solution space with its
initial values. -/
theorem homogeneousLinearSystemEvaluation_bijective {A : ℂ → E →L[ℂ] E}
    [CompleteSpace E] (hA : Differentiable ℂ A) (z₀ : ℂ) :
    Function.Bijective (homogeneousLinearSystemEvaluation A z₀) := by
  have hzero : Differentiable ℂ (fun _ : ℂ ↦ (0 : E)) := differentiable_const 0
  constructor
  · intro v w hvw
    have huniq := existsUnique_hasDerivAt_clm_apply_add hA hzero z₀ (v.val z₀)
    change v.val z₀ = w.val z₀ at hvw
    have hvode : ∀ z, HasDerivAt v.val (A z (v.val z) + (fun _ : ℂ ↦ (0 : E)) z) z :=
      fun z ↦ by simpa using v.property z
    have hwode : ∀ z, HasDerivAt w.val (A z (w.val z) + (fun _ : ℂ ↦ (0 : E)) z) z :=
      fun z ↦ by simpa using w.property z
    apply Subtype.ext
    exact huniq.unique ⟨hvode, rfl⟩ ⟨hwode, hvw.symm⟩
  · intro v₀
    obtain ⟨v, hv, -⟩ := existsUnique_hasDerivAt_clm_apply_add hA hzero z₀ v₀
    have hvode : ∀ z, HasDerivAt v (A z (v z)) z := fun z ↦ by simpa using hv.1 z
    exact ⟨⟨v, hvode⟩, hv.2⟩

/-- The initial-value equivalence for the native homogeneous complex ODE. -/
def homogeneousLinearSystemSolutionEquiv (A : ℂ → E →L[ℂ] E)
    [CompleteSpace E] (hA : Differentiable ℂ A) (z₀ : ℂ) :
    homogeneousLinearSystemSolutions A ≃ₗ[ℂ] E :=
  LinearEquiv.ofBijective (homogeneousLinearSystemEvaluation A z₀)
    (homogeneousLinearSystemEvaluation_bijective hA z₀)

/-- Germs of all actual local solutions of `v' = A v` at `z₀`.  Membership is stated using an
actual representative satisfying the differential equation on a neighbourhood; in particular,
this is not a formal coefficient range. -/
def localHomogeneousLinearSystemSolutions (A : ℂ → E →L[ℂ] E) (z₀ : ℂ) :
    Submodule ℂ (Filter.Germ (𝓝 z₀) E) where
  carrier := {g | ∃ v : ℂ → E, (v : Filter.Germ (𝓝 z₀) E) = g ∧
    ∀ᶠ z in 𝓝 z₀, HasDerivAt v (A z (v z)) z}
  zero_mem' := ⟨0, by simp, by filter_upwards; simp⟩
  add_mem' := by
    rintro g h ⟨v, rfl, hv⟩ ⟨w, rfl, hw⟩
    refine ⟨v + w, by simp, ?_⟩
    filter_upwards [hv, hw] with z hvz hwz
    simpa only [Pi.add_apply, map_add] using hvz.add hwz
  smul_mem' := by
    rintro c g ⟨v, rfl, hv⟩
    refine ⟨c • v, by simp, ?_⟩
    filter_upwards [hv] with z hvz
    simpa only [Pi.smul_apply, map_smul] using hvz.const_smul c

/-- Evaluation of an actual local solution germ at its base point. -/
@[expose]
def localHomogeneousLinearSystemEvaluation (A : ℂ → E →L[ℂ] E) (z₀ : ℂ) :
    localHomogeneousLinearSystemSolutions A z₀ →ₗ[ℂ] E :=
  (Filter.Germ.valueₗ (x := z₀)).domRestrict (localHomogeneousLinearSystemSolutions A z₀)

private theorem localHomogeneousLinearSystemEvaluation_injective {A : ℂ → E →L[ℂ] E}
    [CompleteSpace E] (hA : AnalyticAt ℂ A z₀) :
    Function.Injective (localHomogeneousLinearSystemEvaluation A z₀) := by
  rintro ⟨g, v, hvg, hv⟩ ⟨h, w, hwh, hw⟩ heval
  obtain ⟨rv, hrv_pos, hrv⟩ := EMetric.mem_nhds_iff.mp
    (show {z | HasDerivAt v (A z (v z)) z} ∈ 𝓝 z₀ from hv)
  obtain ⟨rw₀, hrw_pos, hrw⟩ := EMetric.mem_nhds_iff.mp
    (show {z | HasDerivAt w (A z (w z)) z} ∈ 𝓝 z₀ from hw)
  let r : ℝ≥0∞ := min rv rw₀
  have hr_pos : 0 < r := lt_min hrv_pos hrw_pos
  have hrv' : Metric.eball z₀ r ⊆ {z | HasDerivAt v (A z (v z)) z} :=
    (Metric.eball_subset_eball (min_le_left _ _)).trans hrv
  have hrw' : Metric.eball z₀ r ⊆ {z | HasDerivAt w (A z (w z)) z} :=
    (Metric.eball_subset_eball (min_le_right _ _)).trans hrw
  have heval' : v z₀ = w z₀ := by
    change Filter.Germ.value g = Filter.Germ.value h at heval
    calc
      v z₀ = Filter.Germ.value (v : Filter.Germ (𝓝 z₀) E) := rfl
      _ = Filter.Germ.value g := congrArg Filter.Germ.value hvg
      _ = Filter.Germ.value h := heval
      _ = Filter.Germ.value (w : Filter.Germ (𝓝 z₀) E) :=
        congrArg Filter.Germ.value hwh.symm
      _ = w z₀ := rfl
  have heq := eqOn_of_hasDerivAt_clm_apply_add
    (A := A) (b := fun _ : ℂ ↦ (0 : E)) (v₁ := v) (v₂ := w)
    Metric.isOpen_eball Metric.isPreconnected_eball (Metric.mem_eball_self hr_pos) hA
    (fun z hz ↦ (hrv' hz).differentiableAt.differentiableWithinAt)
    (fun z hz ↦ (hrw' hz).differentiableAt.differentiableWithinAt)
    (Filter.eventually_of_mem (Metric.isOpen_eball.mem_nhds (Metric.mem_eball_self hr_pos))
      fun z hz ↦ by simpa using hrv' hz)
    (Filter.eventually_of_mem (Metric.isOpen_eball.mem_nhds (Metric.mem_eball_self hr_pos))
      fun z hz ↦ by simpa using hrw' hz)
    heval'
  have hvw : (v : Filter.Germ (𝓝 z₀) E) = (w : Filter.Germ (𝓝 z₀) E) :=
    Filter.Germ.coe_eq.mpr <| Filter.eventually_of_mem
      (Metric.isOpen_eball.mem_nhds (Metric.mem_eball_self hr_pos)) heq
  exact Subtype.ext (hvg.symm.trans (hvw.trans hwh))

private theorem localHomogeneousLinearSystemEvaluation_surjective {A : ℂ → E →L[ℂ] E}
    [CompleteSpace E] (hA : AnalyticAt ℂ A z₀) :
    Function.Surjective (localHomogeneousLinearSystemEvaluation A z₀) := by
  intro v₀
  obtain ⟨As, r, hAr⟩ := analyticAt_exists_mkPiRingSeries hA
  have hzero : HasFPowerSeriesOnBall (fun _ : ℂ ↦ (0 : E))
      (mkPiRingSeries ℂ 0) z₀ r := by
    simpa [mkPiRingSeries_zero] using
      (hasFPowerSeriesOnBall_const (𝕜 := ℂ) (E := ℂ) (c := (0 : E)) (e := z₀)).mono
        hAr.r_pos le_top
  obtain ⟨v, -, hv₀, hvode, -⟩ :=
    exists_hasFPowerSeriesOnBall_hasDerivAt_clm_apply_add_of_hasFPowerSeriesOnBall hAr hzero v₀
  have hz₀mem : z₀ ∈ Metric.eball z₀ r := Metric.mem_eball_self hAr.r_pos
  have hnhds := Metric.isOpen_eball.mem_nhds hz₀mem
  refine ⟨⟨(v : Filter.Germ (𝓝 z₀) E), v, rfl,
    Filter.eventually_of_mem hnhds fun z hz ↦ by simpa using hvode z hz⟩, ?_⟩
  change Filter.Germ.value (v : Filter.Germ (𝓝 z₀) E) = v₀
  exact hv₀

/-- Local analytic ODE existence and uniqueness identify the full actual solution-germ space with
the arbitrary initial-value space. -/
theorem localHomogeneousLinearSystemEvaluation_bijective {A : ℂ → E →L[ℂ] E}
    [CompleteSpace E] (hA : AnalyticAt ℂ A z₀) :
    Function.Bijective (localHomogeneousLinearSystemEvaluation A z₀) :=
  ⟨localHomogeneousLinearSystemEvaluation_injective hA,
    localHomogeneousLinearSystemEvaluation_surjective hA⟩

/-- The initial-value equivalence for the complete space of actual local solution germs. -/
@[expose]
def localHomogeneousLinearSystemSolutionEquiv (A : ℂ → E →L[ℂ] E) (z₀ : ℂ)
    [CompleteSpace E] (hA : AnalyticAt ℂ A z₀) :
    localHomogeneousLinearSystemSolutions A z₀ ≃ₗ[ℂ] E :=
  LinearEquiv.ofBijective (localHomogeneousLinearSystemEvaluation A z₀)
    (localHomogeneousLinearSystemEvaluation_bijective hA)

/-- Initial values mapped to the Taylor-coefficient sequence of the homogeneous system. -/
def homogeneousLinearSystemCoeff (As : ℕ → E →L[ℂ] E) : E →ₗ[ℂ] (ℕ → E) where
  toFun v₀ := linearSystemCoeff As 0 v₀
  map_add' v w := by simpa using linearSystemCoeff_add As 0 0 v w
  map_smul' c v := by simpa using linearSystemCoeff_smul As c 0 v

/-- Formal coefficient sequences generated by the homogeneous-system recurrence.  No convergence
is asserted for arbitrary `As`; analytic solutions arise only from a supplied convergent power
series in `homogeneousLinearSystemTaylorSolution_realized` or from the actual germ space below. -/
def homogeneousLinearSystemTaylorSolutions (As : ℕ → E →L[ℂ] E) :
    Submodule ℂ (ℕ → E) :=
  LinearMap.range (homogeneousLinearSystemCoeff As)

/-- The initial coefficient of a formal homogeneous-system coefficient sequence. -/
@[expose]
def homogeneousLinearSystemTaylorEvaluation (As : ℕ → E →L[ℂ] E) :
    homogeneousLinearSystemTaylorSolutions As →ₗ[ℂ] E where
  toFun c := c.val 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Formal homogeneous-system coefficient sequences are parametrized by arbitrary initial values. -/
theorem homogeneousLinearSystemTaylorEvaluation_bijective (As : ℕ → E →L[ℂ] E) :
    Function.Bijective (homogeneousLinearSystemTaylorEvaluation As) := by
  constructor
  · rintro ⟨c, ⟨v, rfl⟩⟩ ⟨d, ⟨w, rfl⟩⟩ h
    change linearSystemCoeff As 0 v 0 = linearSystemCoeff As 0 w 0 at h
    simp only [linearSystemCoeff_zero] at h
    subst w
    rfl
  · intro v
    exact ⟨⟨linearSystemCoeff As 0 v, ⟨v, rfl⟩⟩, linearSystemCoeff_zero As 0 v⟩

/-- The canonical initial-value equivalence for formal homogeneous-system coefficient sequences. -/
@[expose]
def homogeneousLinearSystemTaylorSolutionEquiv (As : ℕ → E →L[ℂ] E) :
    homogeneousLinearSystemTaylorSolutions As ≃ₗ[ℂ] E :=
  LinearEquiv.ofBijective (homogeneousLinearSystemTaylorEvaluation As)
    (homogeneousLinearSystemTaylorEvaluation_bijective As)

/-- The canonical basis of formal coefficient sequences obtained by prescribing one standard
initial coordinate at a time. -/
@[expose]
def homogeneousLinearSystemTaylorSolutionBasis (s : ℕ)
    (As : ℕ → (Fin s → ℂ) →L[ℂ] (Fin s → ℂ)) :
    Basis (Fin s) ℂ (homogeneousLinearSystemTaylorSolutions As) :=
  Basis.ofEquivFun (homogeneousLinearSystemTaylorSolutionEquiv As)

/-- The formal coefficient-sequence space has dimension `s`, including dimension zero at order
zero. -/
theorem homogeneousLinearSystemTaylorSolutions_finrank (s : ℕ)
    (As : ℕ → (Fin s → ℂ) →L[ℂ] (Fin s → ℂ)) :
    Module.finrank ℂ (homogeneousLinearSystemTaylorSolutions As) = s := by
  rw [Module.finrank_eq_card_basis (homogeneousLinearSystemTaylorSolutionBasis s As)]
  exact Fintype.card_fin s

/-- Native ODE existence realizes every Taylor solution germ as an analytic solution on the
whole disc on which the coefficient series converges. -/
theorem homogeneousLinearSystemTaylorSolution_realized
    {A : ℂ → E →L[ℂ] E} {As : ℕ → E →L[ℂ] E} {z₀ : ℂ} {r : ENNReal}
    [CompleteSpace E] (hA : HasFPowerSeriesOnBall A (mkPiRingSeries ℂ As) z₀ r)
    (c : homogeneousLinearSystemTaylorSolutions As) :
    ∃ v : ℂ → E, HasFPowerSeriesOnBall v (mkPiRingSeries ℂ c.val) z₀ r ∧
      (∀ z ∈ Metric.eball z₀ r, HasDerivAt v (A z (v z)) z) := by
  rcases c.property with ⟨v₀, hv₀⟩
  have hzero : HasFPowerSeriesOnBall (fun _ : ℂ ↦ (0 : E))
      (mkPiRingSeries ℂ (0 : ℕ → E)) z₀ r := by
    simpa [mkPiRingSeries_zero] using
      (hasFPowerSeriesOnBall_const (𝕜 := ℂ) (E := ℂ) (c := (0 : E)) (e := z₀)).mono
        hA.r_pos le_top
  obtain ⟨v, hv, -, hode, -⟩ :=
    exists_hasFPowerSeriesOnBall_hasDerivAt_clm_apply_add_of_hasFPowerSeriesOnBall
      hA hzero v₀
  refine ⟨v, ?_, fun z hz ↦ by simpa using hode z hz⟩
  change linearSystemCoeff As 0 v₀ = c.val at hv₀
  rw [← hv₀]
  exact hv

/-! ### The actual changing-weight companion system -/

end

end TauCeti

namespace ModularForm

noncomputable section

local notation:max "𝒟" => (fun (k : ℂ) (r : ℕ) (f : ℍ → ℂ) =>
  Nat.rec (motive := fun _ => ℍ → ℂ) f
    (fun n g => serreDerivative (k + 2 * (n : ℂ)) g) r)

/-- The order-`s` Serre jet of a scalar function, in the ambient complex coordinate. -/
@[expose]
def changingSerreJetState (s : ℕ) (k : ℂ) (u : ℍ → ℂ) (z : ℂ) : Fin s → ℂ :=
  fun r ↦ 𝒟 k r u (ofComplex z)

/-- The linear part of the companion system of a monic changing-weight Serre operator. -/
def changingSerreCompanionLinearMapLinear (s : ℕ) (k : ℂ)
    (L : (Fin (s + 1) → ℍ → ℂ)) (z : ℂ) :
    (Fin s → ℂ) →ₗ[ℂ] (Fin s → ℂ) where
  toFun v r := 2 * (Real.pi : ℂ) * I *
    ((if hr : (r : ℕ) + 1 < s then v ⟨r + 1, hr⟩
      else -∑ l : Fin s, L l.castSucc (ofComplex z) * v l) +
      ((k + 2 * (r : ℕ)) * 12⁻¹) * EisensteinSeries.E2 (ofComplex z) * v r)
  map_add' v w := by
    funext r
    by_cases hr : (r : ℕ) + 1 < s
    · simp [hr]
      ring
    · simp only [hr, ↓reduceDIte, Pi.add_apply]
      rw [show (∑ x, L x.castSucc (ofComplex z) * (v x + w x)) =
          (∑ x, L x.castSucc (ofComplex z) * v x) +
            ∑ x, L x.castSucc (ofComplex z) * w x by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro x _
        ring]
      ring
  map_smul' c v := by
    funext r
    by_cases hr : (r : ℕ) + 1 < s
    · simp [hr]
      ring
    · simp only [hr, ↓reduceDIte, Pi.smul_apply, smul_eq_mul]
      rw [show (∑ x, L x.castSucc (ofComplex z) * (c * v x)) =
          c * ∑ x, L x.castSucc (ofComplex z) * v x by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        ring]
      simp only [RingHom.id_apply]
      ring

/-- The continuous companion endomorphism of a monic changing-weight Serre operator. -/
def changingSerreCompanionLinearMap (s : ℕ) (k : ℂ)
    (L : (Fin (s + 1) → ℍ → ℂ)) (z : ℂ) :
    (Fin s → ℂ) →L[ℂ] (Fin s → ℂ) :=
  LinearMap.toContinuousLinearMap (changingSerreCompanionLinearMapLinear s k L z)

@[simp]
theorem changingSerreCompanionLinearMap_apply (s : ℕ) (k : ℂ)
    (L : (Fin (s + 1) → ℍ → ℂ)) (z : ℂ) (v : Fin s → ℂ) (r : Fin s) :
    changingSerreCompanionLinearMap s k L z v r = 2 * (Real.pi : ℂ) * I *
      ((if hr : (r : ℕ) + 1 < s then v ⟨r + 1, hr⟩
        else -∑ l : Fin s, L l.castSucc (ofComplex z) * v l) +
        ((k + 2 * (r : ℕ)) * 12⁻¹) * EisensteinSeries.E2 (ofComplex z) * v r) := by
  change changingSerreCompanionLinearMapLinear s k L z v r = _
  rfl

/-- Holomorphic coefficients make the actual monic companion system analytic. -/
theorem changingSerreCompanionLinearMap_analyticAt {s : ℕ} {k : ℂ}
    {L : (Fin (s + 1) → ℍ → ℂ)} (hL : ∀ l, MDiff (L l))
    {z : ℂ} (hz : 0 < z.im) :
    AnalyticAt ℂ (changingSerreCompanionLinearMap s k L) z := by
  have hdiff : DifferentiableOn ℂ (changingSerreCompanionLinearMap s k L)
      {w : ℂ | 0 < w.im} := by
    intro w hw
    apply DifferentiableAt.differentiableWithinAt
    rw [TauCeti.differentiableAt_clm_apply]
    intro v
    apply differentiableAt_pi.mpr
    intro r
    have hcoeff (l : Fin s) :
        DifferentiableAt ℂ (fun q : ℂ ↦ L l.castSucc (ofComplex q)) w := by
      change DifferentiableAt ℂ (L l.castSucc ∘ ofComplex) w
      have h := UpperHalfPlane.mdifferentiableAt_iff.mp ((hL l.castSucc) (ofComplex w))
      simpa only [ofComplex_apply_of_im_pos hw] using h
    have hsum : DifferentiableAt ℂ
        (fun q : ℂ ↦ ∑ l : Fin s, L l.castSucc (ofComplex q) * v l) w := by
      convert (DifferentiableAt.sum (u := (Finset.univ : Finset (Fin s)))
        fun l _ ↦ (hcoeff l).mul (differentiableAt_const (c := v l))) using 1
      ext q
      simp
    have hE₂ : DifferentiableAt ℂ
        (fun q : ℂ ↦ EisensteinSeries.E2 (ofComplex q)) w := by
      change DifferentiableAt ℂ (EisensteinSeries.E2 ∘ ofComplex) w
      have h := UpperHalfPlane.mdifferentiableAt_iff.mp (E2_mdifferentiable (ofComplex w))
      simpa only [ofComplex_apply_of_im_pos hw] using h
    rw [show (fun q : ℂ ↦ changingSerreCompanionLinearMap s k L q v r) = fun q ↦
        2 * (Real.pi : ℂ) * I *
          ((if hr : (r : ℕ) + 1 < s then v ⟨r + 1, hr⟩
            else -∑ l : Fin s, L l.castSucc (ofComplex q) * v l) +
            ((k + 2 * (r : ℕ)) * 12⁻¹) *
              EisensteinSeries.E2 (ofComplex q) * v r) by
      funext q
      exact changingSerreCompanionLinearMap_apply s k L q v r]
    apply DifferentiableAt.const_mul
    apply DifferentiableAt.add
    · split
      · exact differentiableAt_const (c := v ⟨r + 1, by assumption⟩)
      · exact hsum.neg
    · exact (hE₂.const_mul _).mul_const _
  exact hdiff.analyticAt (isOpen_upperHalfPlaneSet.mem_nhds hz)

/-- At every ordinary point, the actual changing-Serre companion matrix has a convergent Taylor
coefficient family suitable for the native local ODE construction. -/
theorem changingSerreCompanionLinearMap_existsTaylorSeries {s : ℕ} {k : ℂ}
    {L : (Fin (s + 1) → ℍ → ℂ)} (hL : ∀ l, MDiff (L l))
    {z₀ : ℂ} (hz₀ : 0 < z₀.im) :
    ∃ As : ℕ → (Fin s → ℂ) →L[ℂ] (Fin s → ℂ), ∃ r : ENNReal,
      HasFPowerSeriesOnBall (changingSerreCompanionLinearMap s k L)
        (TauCeti.mkPiRingSeries ℂ As) z₀ r :=
  TauCeti.analyticAt_exists_mkPiRingSeries
    (changingSerreCompanionLinearMap_analyticAt hL hz₀)

/-- The actual normalized weighted-adjoint companion matrix likewise has a convergent Taylor
coefficient family at every ordinary point. -/
theorem ChangingSerreOperator.weightedAdjointCompanion_existsTaylorSeries {s : ℕ}
    {L : (Fin (s + 1) → ℍ → ℂ)} (hL : ∀ l, MDiff (L l)) (k : ℂ)
    {z₀ : ℂ} (hz₀ : 0 < z₀.im) :
    ∃ Bs : ℕ → (Fin s → ℂ) →L[ℂ] (Fin s → ℂ), ∃ r : ENNReal,
      HasFPowerSeriesOnBall
        (changingSerreCompanionLinearMap s (weightedAdjointWeight s k)
          (ChangingSerreOperator.normalizedWeightedAdjointCoefficient L))
        (TauCeti.mkPiRingSeries ℂ Bs) z₀ r :=
  changingSerreCompanionLinearMap_existsTaylorSeries
    (fun l ↦ ChangingSerreOperator.normalizedWeightedAdjointCoefficient_mdifferentiable
      L hL l) hz₀

/-- The full actual local scalar solution space, represented without loss by germs of its native
Serre-jet companion system.  The reconstruction and completeness theorems below identify these
germs with genuine scalar solutions; unlike the Taylor model above, membership requires the
actual variable-coefficient differential equation on a neighbourhood. -/
@[expose]
def ChangingSerreOperator.localScalarSolutions {s : ℕ}
    (L : Fin (s + 1) → ℍ → ℂ) (_hLmonic : L ⟨s, Nat.lt_add_one s⟩ = 1) (k : ℂ) (x : ℍ) :
    Submodule ℂ (Filter.Germ (𝓝 (x : ℂ)) (Fin s → ℂ)) :=
  TauCeti.localHomogeneousLinearSystemSolutions
    (changingSerreCompanionLinearMap s k L) (x : ℂ)

/-- Evaluation of an actual local scalar solution at its complete order-`s` Serre jet. -/
@[expose]
def ChangingSerreOperator.localScalarInitialJet {s : ℕ}
    (L : Fin (s + 1) → ℍ → ℂ) (hLmonic : L ⟨s, Nat.lt_add_one s⟩ = 1) (k : ℂ) (x : ℍ) :
    ChangingSerreOperator.localScalarSolutions L hLmonic k x →ₗ[ℂ] (Fin s → ℂ) :=
  TauCeti.localHomogeneousLinearSystemEvaluation
    (changingSerreCompanionLinearMap s k L) (x : ℂ)

/-- Native local ODE existence and uniqueness make the complete actual scalar solution space
linearly equivalent to arbitrary initial Serre jets. -/
@[expose]
def ChangingSerreOperator.localScalarInitialJetEquiv {s : ℕ}
    (L : Fin (s + 1) → ℍ → ℂ) (hLmonic : L ⟨s, Nat.lt_add_one s⟩ = 1) (hL : ∀ l, MDiff (L l))
    (k : ℂ) (x : ℍ) :
    ChangingSerreOperator.localScalarSolutions L hLmonic k x ≃ₗ[ℂ] (Fin s → ℂ) :=
  TauCeti.localHomogeneousLinearSystemSolutionEquiv
    (changingSerreCompanionLinearMap s k L) (x : ℂ)
    (changingSerreCompanionLinearMap_analyticAt hL x.im_pos)

/-- The full actual local scalar solution space has dimension exactly the operator order, including
the zero-dimensional order-zero case. -/
theorem ChangingSerreOperator.localScalarSolutions_finrank {s : ℕ}
    (L : Fin (s + 1) → ℍ → ℂ) (hLmonic : L ⟨s, Nat.lt_add_one s⟩ = 1) (hL : ∀ l, MDiff (L l))
    (k : ℂ) (x : ℍ) :
    Module.finrank ℂ (ChangingSerreOperator.localScalarSolutions L hLmonic k x) = s := by
  rw [Module.finrank_eq_card_basis
    (Basis.ofEquivFun (ChangingSerreOperator.localScalarInitialJetEquiv L hLmonic hL k x))]
  exact Fintype.card_fin s

/-- A holomorphic solution of a monic changing-weight equation solves its actual companion
system. -/
theorem changingSerreJetState_hasDerivAt {s : ℕ} {k : ℂ}
    {L : (Fin (s + 1) → ℍ → ℂ)} {u : ℍ → ℂ}
    (hLmonic : L ⟨s, Nat.lt_add_one s⟩ = 1) (hu : MDiff u)
    (huSol : (∑ l : Fin (s + 1), L l * 𝒟 k l u) = 0)
    {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (changingSerreJetState s k u)
      (changingSerreCompanionLinearMap s k L z (changingSerreJetState s k u z)) z := by
  apply hasDerivAt_pi.mpr
  intro r
  let F : ℍ → ℂ := 𝒟 k r u
  have hF : MDiff F := by
    have hIter : ∀ n : ℕ, MDiff (𝒟 k n u) := by
      intro n
      induction n with
      | zero => exact hu
      | succ n hn => exact serreDerivative_mdifferentiable _ hn
    exact hIter r
  have hdiff : DifferentiableAt ℂ (F ∘ ofComplex) z := by
    simpa [ofComplex_apply_of_im_pos hz] using mdifferentiableAt_iff.mp (hF (ofComplex z))
  apply hdiff.hasDerivAt.congr_deriv
  have hpi : (2 * (Real.pi : ℂ) * I : ℂ) ≠ 0 := by
    norm_num [Real.pi_ne_zero, Complex.I_ne_zero]
  have hserre : deriv (F ∘ ofComplex) z = 2 * (Real.pi : ℂ) * I *
      (serreDerivative (k + 2 * (r : ℕ)) F (ofComplex z) +
        ((k + 2 * (r : ℕ)) * 12⁻¹) *
          EisensteinSeries.E2 (ofComplex z) * F (ofComplex z)) := by
    rw [serreDerivative_apply, normalizedDerivOfComplex]
    simp only [ofComplex_apply_of_im_pos hz]
    field_simp [hpi]
    ring
  rw [hserre]
  change _ = changingSerreCompanionLinearMap s k L z (changingSerreJetState s k u z) r
  rw [changingSerreCompanionLinearMap_apply]
  by_cases hr : (r : ℕ) + 1 < s
  · simp only [hr, ↓reduceDIte, changingSerreJetState, F]
  · have hrs : (r : ℕ) + 1 = s := by omega
    simp only [hr, ↓reduceDIte, changingSerreJetState, F]
    have hUz := congrFun huSol (ofComplex z)
    rw [Fin.sum_univ_castSucc] at hUz
    have htop : L (Fin.last s) = 1 := by
      rw [show Fin.last s = ⟨s, Nat.lt_add_one s⟩ by apply Fin.ext; rfl]
      exact hLmonic
    rw [htop] at hUz
    simp only [Pi.add_apply, Pi.zero_apply, one_mul, Finset.sum_apply, Pi.mul_apply] at hUz
    have hUz' :
        (∑ x : Fin s, L x.castSucc (ofComplex z) *
          𝒟 k (x : ℕ) u (ofComplex z)) +
          𝒟 k s u (ofComplex z) = 0 := by
      simpa only [Fin.val_castSucc, Fin.val_last] using hUz
    congr 2
    have htopIter : 𝒟 k ((r : ℕ) + 1) u (ofComplex z) =
        𝒟 k s u (ofComplex z) := by rw [hrs]
    change 𝒟 k ((r : ℕ) + 1) u (ofComplex z) = _
    rw [htopIter]
    linear_combination hUz'

theorem changingSerreJetState_hasDerivAt_local {s : ℕ} {k : ℂ}
    {L : (Fin (s + 1) → ℍ → ℂ)} {u : ℍ → ℂ}
    (hLmonic : L ⟨s, Nat.lt_add_one s⟩ = 1) {z : ℂ}
    (hu : AnalyticAt ℂ (u ∘ ofComplex) z)
    (huSol : (∑ l : Fin (s + 1), L l * 𝒟 k l u) (ofComplex z) = 0)
    (hz : 0 < z.im) :
    HasDerivAt (changingSerreJetState s k u)
      (changingSerreCompanionLinearMap s k L z (changingSerreJetState s k u z)) z := by
  apply hasDerivAt_pi.mpr
  intro r
  let F : ℍ → ℂ := 𝒟 k r u
  have hc : (ofComplex z : ℂ) = z := by simp [ofComplex_apply_of_im_pos hz]
  have hu' : AnalyticAt ℂ (u ∘ ofComplex) (ofComplex z : ℂ) := by rw [hc]; exact hu
  have hF : AnalyticAt ℂ (F ∘ ofComplex) z := by
    simpa only [hc] using serreJet_analyticAt_local k r hu'
  have hdiff : DifferentiableAt ℂ (F ∘ ofComplex) z := hF.differentiableAt
  apply hdiff.hasDerivAt.congr_deriv
  have hpi : (2 * (Real.pi : ℂ) * I : ℂ) ≠ 0 := by
    norm_num [Real.pi_ne_zero, Complex.I_ne_zero]
  have hserre : deriv (F ∘ ofComplex) z = 2 * (Real.pi : ℂ) * I *
      (serreDerivative (k + 2 * (r : ℕ)) F (ofComplex z) +
        ((k + 2 * (r : ℕ)) * 12⁻¹) *
          EisensteinSeries.E2 (ofComplex z) * F (ofComplex z)) := by
    rw [serreDerivative_apply, normalizedDerivOfComplex]
    simp only [ofComplex_apply_of_im_pos hz]
    field_simp [hpi]
    ring
  rw [hserre]
  change _ = changingSerreCompanionLinearMap s k L z (changingSerreJetState s k u z) r
  rw [changingSerreCompanionLinearMap_apply]
  by_cases hr : (r : ℕ) + 1 < s
  · simp only [hr, ↓reduceDIte, changingSerreJetState, F]
  · have hrs : (r : ℕ) + 1 = s := by omega
    simp only [hr, ↓reduceDIte, changingSerreJetState, F]
    have hUz := huSol
    rw [Fin.sum_univ_castSucc] at hUz
    have htop : L (Fin.last s) = 1 := by
      rw [show Fin.last s = ⟨s, Nat.lt_add_one s⟩ by apply Fin.ext; rfl]
      exact hLmonic
    rw [htop] at hUz
    simp only [Pi.add_apply, one_mul, Finset.sum_apply, Pi.mul_apply] at hUz
    have hUz' :
        (∑ x : Fin s, L x.castSucc (ofComplex z) *
          𝒟 k (x : ℕ) u (ofComplex z)) +
          𝒟 k s u (ofComplex z) = 0 := by
      simpa only [Fin.val_castSucc, Fin.val_last] using hUz
    congr 2
    have htopIter : 𝒟 k ((r : ℕ) + 1) u (ofComplex z) =
        𝒟 k s u (ofComplex z) := by rw [hrs]
    change 𝒟 k ((r : ℕ) + 1) u (ofComplex z) = _
    rw [htopIter]
    linear_combination hUz'

/-- Every genuine local scalar solution determines an element of the complete native local scalar
solution space.  This is the scalar-to-companion half of the completeness bridge. -/
theorem ChangingSerreOperator.changingSerreJetState_mem_localScalarSolutions {s : ℕ} {k : ℂ}
    {L : Fin (s + 1) → ℍ → ℂ} (hLmonic : L ⟨s, Nat.lt_add_one s⟩ = 1)
    {u : ℍ → ℂ} (x : ℍ) (hu : AnalyticAt ℂ (u ∘ ofComplex) (x : ℂ))
    (huSol : ((∑ l : Fin (s + 1), L l * 𝒟 k l u) ∘ ofComplex) =ᶠ[𝓝 (x : ℂ)] 0) :
    (changingSerreJetState s k u : Filter.Germ (𝓝 (x : ℂ)) (Fin s → ℂ)) ∈
      ChangingSerreOperator.localScalarSolutions L hLmonic k x := by
  refine ⟨changingSerreJetState s k u, rfl, ?_⟩
  filter_upwards [hu.eventually_analyticAt, huSol,
    isOpen_upperHalfPlaneSet.mem_nhds x.im_pos] with z hzAnalytic hzSol hz
  exact changingSerreJetState_hasDerivAt_local hLmonic hzAnalytic hzSol hz

/-- Recover the scalar function underlying a nonzero-order native companion solution by taking
its zeroth coordinate.  The companion reconstruction theorem below proves that all the other
coordinates are forced to be its changing-weight Serre derivatives. -/
def changingSerreCompanionReconstruction {s : ℕ} (hs : 0 < s)
    (v : ℂ → Fin s → ℂ) : ℍ → ℂ :=
  fun τ ↦ v τ ⟨0, hs⟩

/-- On an open regular domain, every solution of the actual companion system is the complete
Serre jet of its reconstructed scalar function.  Thus the native first-order system has no
extraneous solutions. -/
theorem changingSerreCompanionReconstruction_jet {s : ℕ} {k : ℂ}
    {L : (Fin (s + 1) → ℍ → ℂ)} {v : ℂ → Fin s → ℂ} {U : Set ℂ}
    (hs : 0 < s) (hUopen : IsOpen U) (hUupper : U ⊆ upperHalfPlaneSet)
    (hv : ∀ z ∈ U, HasDerivAt v
      (changingSerreCompanionLinearMap s k L z (v z)) z)
    {z : ℂ} (hz : z ∈ U) {r : ℕ} (hr : r < s) :
    𝒟 k r (changingSerreCompanionReconstruction hs v) (ofComplex z) =
      v z ⟨r, hr⟩ := by
  induction r generalizing z with
  | zero =>
      simp [changingSerreCompanionReconstruction, ofComplex_apply_of_im_pos (hUupper hz)]
  | succ r ih =>
      have hrs : r < s := by omega
      have hzpos : 0 < z.im := hUupper hz
      let F : ℍ → ℂ := 𝒟 k r
        (changingSerreCompanionReconstruction hs v)
      let ri : Fin s := ⟨r, hrs⟩
      have hlocal : F ∘ ofComplex =ᶠ[nhds z] fun w ↦ v w ri := by
        filter_upwards [hUopen.mem_nhds hz] with w hw
        exact ih hw hrs
      have hderiv := (hasDerivAt_pi.mp (hv z hz) ri).deriv
      change serreDerivative (k + 2 * r) (𝒟 k r
        (changingSerreCompanionReconstruction hs v)) (ofComplex z) = _
      rw [serreDerivative_apply, normalizedDerivOfComplex]
      simp only [ofComplex_apply_of_im_pos hzpos]
      rw [hlocal.deriv_eq, hderiv, changingSerreCompanionLinearMap_apply]
      simp only [show (ri : ℕ) + 1 < s by simp [ri]; omega, ↓reduceDIte]
      have hpi : (2 * (Real.pi : ℂ) * I : ℂ) ≠ 0 := by
        norm_num [Real.pi_ne_zero, Complex.I_ne_zero]
      have hF : 𝒟 k r (changingSerreCompanionReconstruction hs v)
          (ofComplex z) = v z ri := ih hz hrs
      have hof : ofComplex z = (⟨z, hzpos⟩ : ℍ) :=
        ofComplex_apply_of_im_pos hzpos
      have hF' : 𝒟 k r (changingSerreCompanionReconstruction hs v)
          (⟨z, hzpos⟩ : ℍ) = v z ri := by
        rw [← hof]
        exact hF
      change (Nat.rec (motive := fun _ ↦ ℍ → ℂ)
        (changingSerreCompanionReconstruction hs v)
        (fun n g ↦ serreDerivative (k + 2 * (n : ℂ)) g) r)
          (⟨z, hzpos⟩ : ℍ) = v z ri at hF'
      rw [hF']
      rw [hof]
      simp only [ri]
      field_simp [hpi]
      ring

/-- The last row of the actual companion system forces the reconstructed scalar function to
satisfy the original monic changing-Serre equation pointwise on the regular domain. -/
theorem ChangingSerreOperator.apply_companionReconstruction_eq_zero {s : ℕ} {k : ℂ}
    {L : (Fin (s + 1) → ℍ → ℂ)} (hLmonic : L ⟨s, Nat.lt_add_one s⟩ = 1)
    {v : ℂ → Fin s → ℂ} {U : Set ℂ} (hs : 0 < s)
    (hUopen : IsOpen U) (hUupper : U ⊆ upperHalfPlaneSet)
    (hv : ∀ z ∈ U, HasDerivAt v
      (changingSerreCompanionLinearMap s k L z (v z)) z)
    {z : ℂ} (hz : z ∈ U) :
    (∑ l : Fin (s + 1), L l * 𝒟 k l
      (changingSerreCompanionReconstruction hs v)) (ofComplex z) = 0 := by
  let n := s - 1
  have hn : n < s := by omega
  have hns : n + 1 = s := by omega
  let ri : Fin s := ⟨n, hn⟩
  let F : ℍ → ℂ := 𝒟 k n
    (changingSerreCompanionReconstruction hs v)
  have hzpos : 0 < z.im := hUupper hz
  have hlocal : F ∘ ofComplex =ᶠ[nhds z] fun w ↦ v w ri := by
    filter_upwards [hUopen.mem_nhds hz] with w hw
    exact changingSerreCompanionReconstruction_jet hs hUopen hUupper hv hw hn
  have hderiv := (hasDerivAt_pi.mp (hv z hz) ri).deriv
  have htopIter : 𝒟 k s (changingSerreCompanionReconstruction hs v)
      (ofComplex z) = -∑ l : Fin s, L l.castSucc (ofComplex z) * v z l := by
    rw [congrArg (fun m ↦ 𝒟 k m
      (changingSerreCompanionReconstruction hs v) (ofComplex z)) hns.symm]
    change serreDerivative (k + 2 * n) (𝒟 k n
      (changingSerreCompanionReconstruction hs v)) (ofComplex z) = _
    rw [serreDerivative_apply, normalizedDerivOfComplex]
    simp only [ofComplex_apply_of_im_pos hzpos]
    rw [hlocal.deriv_eq, hderiv, changingSerreCompanionLinearMap_apply]
    simp only [show ¬((ri : ℕ) + 1 < s) by simp [ri, n, hns], ↓reduceDIte]
    have hpi : (2 * (Real.pi : ℂ) * I : ℂ) ≠ 0 := by
      norm_num [Real.pi_ne_zero, Complex.I_ne_zero]
    have hF : 𝒟 k n (changingSerreCompanionReconstruction hs v)
        (ofComplex z) = v z ri :=
      changingSerreCompanionReconstruction_jet hs hUopen hUupper hv hz hn
    have hof : ofComplex z = (⟨z, hzpos⟩ : ℍ) :=
      ofComplex_apply_of_im_pos hzpos
    have hF' : 𝒟 k n (changingSerreCompanionReconstruction hs v)
        (⟨z, hzpos⟩ : ℍ) = v z ri := by
      rw [← hof]
      exact hF
    change (Nat.rec (motive := fun _ ↦ ℍ → ℂ)
      (changingSerreCompanionReconstruction hs v)
      (fun m g ↦ serreDerivative (k + 2 * (m : ℂ)) g) n)
        (⟨z, hzpos⟩ : ℍ) = v z ri at hF'
    rw [hF']
    rw [hof]
    simp only [ri, n]
    field_simp [hpi]
    ring
  rw [Fin.sum_univ_castSucc]
  have htop : L (Fin.last s) = 1 := by
    rw [show Fin.last s = ⟨s, Nat.lt_add_one s⟩ by apply Fin.ext; rfl]
    exact hLmonic
  rw [htop]
  simp only [Pi.add_apply, Finset.sum_apply, Pi.mul_apply, one_mul]
  simp only [Fin.val_castSucc, Fin.val_last]
  change (Nat.rec (motive := fun _ ↦ ℍ → ℂ)
    (changingSerreCompanionReconstruction hs v)
    (fun n g ↦ serreDerivative (k + 2 * (n : ℂ)) g) s) (ofComplex z) = _ at htopIter
  rw [htopIter]
  have hjets : (∑ l : Fin s, L l.castSucc (ofComplex z) *
      𝒟 k (l : ℕ) (changingSerreCompanionReconstruction hs v)
        (ofComplex z)) = ∑ l : Fin s, L l.castSucc (ofComplex z) * v z l := by
    apply Finset.sum_congr rfl
    intro l _
    rw [changingSerreCompanionReconstruction_jet hs hUopen hUupper hv hz l.isLt]
  rw [hjets]
  simp

/-- Every native local companion germ reconstructs to a genuine scalar solution, and all of its
companion coordinates are the corresponding Serre jet.  Together with
`changingSerreJetState_mem_localScalarSolutions`, this is the inverse/completeness bridge between
the actual scalar equation and its native companion representation. -/
theorem ChangingSerreOperator.localScalarSolution_reconstructed {s : ℕ} {k : ℂ}
    {L : Fin (s + 1) → ℍ → ℂ} (hLmonic : L ⟨s, Nat.lt_add_one s⟩ = 1)
    (hs : 0 < s) (x : ℍ) (q : ChangingSerreOperator.localScalarSolutions L hLmonic k x) :
    ∃ v : ℂ → Fin s → ℂ,
      (v : Filter.Germ (𝓝 (x : ℂ)) (Fin s → ℂ)) = q.val ∧
      AnalyticAt ℂ (changingSerreCompanionReconstruction hs v ∘ ofComplex) (x : ℂ) ∧
      ∀ᶠ z in 𝓝 (x : ℂ),
        (∑ l : Fin (s + 1), L l * 𝒟 k l
          (changingSerreCompanionReconstruction hs v)) (ofComplex z) = 0 ∧
        ∀ r : Fin s, 𝒟 k (r : ℕ) (changingSerreCompanionReconstruction hs v)
          (ofComplex z) = v z r := by
  obtain ⟨v, hvq, hv⟩ := q.property
  have hdomain : {z : ℂ | HasDerivAt v
      (changingSerreCompanionLinearMap s k L z (v z)) z} ∩ upperHalfPlaneSet ∈ 𝓝 (x : ℂ) :=
    hv.and (isOpen_upperHalfPlaneSet.mem_nhds x.im_pos)
  obtain ⟨r, hr_pos, hr⟩ := EMetric.mem_nhds_iff.mp hdomain
  have hUupper : Metric.eball (x : ℂ) r ⊆ upperHalfPlaneSet := fun z hz ↦ (hr hz).2
  have hvU : ∀ z ∈ Metric.eball (x : ℂ) r, HasDerivAt v
      (changingSerreCompanionLinearMap s k L z (v z)) z := fun z hz ↦ (hr hz).1
  have hV : AnalyticAt ℂ (fun z ↦ v z ⟨0, hs⟩) (x : ℂ) := by
    apply DifferentiableOn.analyticAt (s := Metric.eball (x : ℂ) r)
    · intro z hz
      exact (hasDerivAt_pi.mp (hvU z hz) ⟨0, hs⟩).differentiableAt.differentiableWithinAt
    · exact Metric.isOpen_eball.mem_nhds (Metric.mem_eball_self hr_pos)
  have hrep : (changingSerreCompanionReconstruction hs v ∘ ofComplex) =ᶠ[𝓝 (x : ℂ)]
      fun z ↦ v z ⟨0, hs⟩ := by
    filter_upwards [Metric.isOpen_eball.mem_nhds (Metric.mem_eball_self hr_pos)] with z hz
    simp only [Function.comp_apply, changingSerreCompanionReconstruction,
      ofComplex_apply_of_im_pos (hUupper hz)]
  refine ⟨v, hvq, hV.congr hrep.symm, Filter.eventually_of_mem
    (Metric.isOpen_eball.mem_nhds (Metric.mem_eball_self hr_pos)) fun z hz ↦ ⟨?_, ?_⟩⟩
  · exact ChangingSerreOperator.apply_companionReconstruction_eq_zero
      hLmonic hs Metric.isOpen_eball hUupper hvU hz
  · intro j
    exact changingSerreCompanionReconstruction_jet
      hs Metric.isOpen_eball hUupper hvU hz j.isLt

/-- The monic coefficient operator underlying the sign-normalized weighted adjoint. -/
@[expose]
def ChangingSerreOperator.normalizedWeightedAdjointOperator {s : ℕ}
    (L : (Fin (s + 1) → ℍ → ℂ)) : (Fin (s + 1) → ℍ → ℂ) :=
  ChangingSerreOperator.normalizedWeightedAdjointCoefficient L

/-- The normalized weighted-adjoint coefficient operator is monic whenever the original
operator is monic. -/
theorem ChangingSerreOperator.normalizedWeightedAdjointOperator_isMonic {s : ℕ}
    (L : (Fin (s + 1) → ℍ → ℂ)) (hLmonic : L ⟨s, Nat.lt_add_one s⟩ = 1) :
    ChangingSerreOperator.normalizedWeightedAdjointOperator L
      ⟨s, Nat.lt_add_one s⟩ = 1 := by
  exact ChangingSerreOperator.normalizedWeightedAdjointCoefficient_top L hLmonic

/-- A solution of the actual weighted-adjoint equation solves the analytic companion system of
the explicit normalized adjoint coefficients. -/
theorem ChangingSerreOperator.weightedAdjointJetState_hasDerivAt {s : ℕ} {k : ℂ}
    {L : (Fin (s + 1) → ℍ → ℂ)} {zfun : ℍ → ℂ}
    (hLmonic : L ⟨s, Nat.lt_add_one s⟩ = 1) (hL : ∀ l, MDiff (L l)) (hzfun : MDiff zfun)
    (hzSol : ChangingSerreOperator.weightedAdjoint L k zfun = 0) {z : ℂ}
    (hz : 0 < z.im) :
    HasDerivAt (changingSerreJetState s (weightedAdjointWeight s k) zfun)
      (changingSerreCompanionLinearMap s (weightedAdjointWeight s k)
        (ChangingSerreOperator.normalizedWeightedAdjointOperator L) z
        (changingSerreJetState s (weightedAdjointWeight s k) zfun z)) z := by
  apply changingSerreJetState_hasDerivAt
      (ChangingSerreOperator.normalizedWeightedAdjointOperator_isMonic L hLmonic)
      hzfun ?_ hz
  change (∑ j : Fin (s + 1),
    ChangingSerreOperator.normalizedWeightedAdjointCoefficient L j *
    𝒟 (weightedAdjointWeight s k) j zfun) = 0
  rw [← ChangingSerreOperator.normalizedWeightedAdjoint_eq_apply_coefficients L k hL hzfun]
  rw [ChangingSerreOperator.normalizedWeightedAdjoint_eq_sign_smul]
  rw [hzSol]
  simp

/-! ### Complete scalar representatives and local weighted-adjoint conversion -/

/-- Every companion germ is the jet of an actual scalar representative holomorphic near the
base point. The order-zero case has the unique zero scalar solution. -/
theorem ChangingSerreOperator.localScalarSolution_complete {s : ℕ} {k : ℂ}
    {L : Fin (s + 1) → ℍ → ℂ} (hLmonic : L ⟨s, Nat.lt_add_one s⟩ = 1)
    (x : ℍ) (q : ChangingSerreOperator.localScalarSolutions L hLmonic k x) :
    ∃ u : ℍ → ℂ, AnalyticAt ℂ (u ∘ ofComplex) (x : ℂ) ∧
      ((∑ l : Fin (s + 1), L l * 𝒟 k l u) ∘ ofComplex) =ᶠ[𝓝 (x : ℂ)] 0 ∧
      (changingSerreJetState s k u : Filter.Germ (𝓝 (x : ℂ)) (Fin s → ℂ)) = q.val := by
  by_cases hs : s = 0
  · subst s
    refine ⟨0, analyticAt_const, ?_, ?_⟩
    · exact Filter.Eventually.of_forall fun z ↦ by simp
    · refine Filter.Germ.inductionOn q.val ?_
      intro v
      apply Filter.Germ.coe_eq.mpr
      exact Filter.Eventually.of_forall fun z ↦ by
        funext i
        exact Fin.elim0 i
  · have hspos : 0 < s := Nat.pos_of_ne_zero hs
    obtain ⟨v, hvq, hAnalytic, hv⟩ :=
      ChangingSerreOperator.localScalarSolution_reconstructed hLmonic hspos x q
    refine ⟨changingSerreCompanionReconstruction hspos v, hAnalytic, hv.mono (fun _ h ↦ h.1), ?_⟩
    rw [← hvq]
    apply Filter.Germ.coe_eq.mpr
    filter_upwards [hv] with z hz
    funext j
    exact hz.2 j

/-- For positive order, membership of the actual Serre jet is equivalent to the scalar equation
on a neighborhood. Only local holomorphy of the given representative is required. -/
theorem ChangingSerreOperator.changingSerreJetState_mem_localScalarSolutions_iff {s : ℕ} {k : ℂ}
    {L : Fin (s + 1) → ℍ → ℂ} (hLmonic : L ⟨s, Nat.lt_add_one s⟩ = 1)
    (hs : 0 < s) {u : ℍ → ℂ} (x : ℍ)
    (hu : AnalyticAt ℂ (u ∘ ofComplex) (x : ℂ)) :
    (changingSerreJetState s k u : Filter.Germ (𝓝 (x : ℂ)) (Fin s → ℂ)) ∈
      ChangingSerreOperator.localScalarSolutions L hLmonic k x ↔
        ((∑ l : Fin (s + 1), L l * 𝒟 k l u) ∘ ofComplex) =ᶠ[𝓝 (x : ℂ)] 0 := by
  constructor
  · intro hq
    obtain ⟨v, _, hv, hjet⟩ :=
      ChangingSerreOperator.localScalarSolution_complete hLmonic x ⟨_, hq⟩
    have hjet' := Filter.Germ.coe_eq.mp hjet
    have hvu : (v ∘ ofComplex) =ᶠ[𝓝 (x : ℂ)] (u ∘ ofComplex) := by
      filter_upwards [hjet'] with z hz
      exact congrFun hz ⟨0, hs⟩
    have hjets : ∀ᶠ z in 𝓝 (x : ℂ), ∀ l : Fin (s + 1),
        (𝒟 k l v ∘ ofComplex) z = (𝒟 k l u ∘ ofComplex) z :=
      Filter.eventually_all.mpr fun l ↦ serreJet_congr_germ k l hvu
    filter_upwards [hv, hjets] with z hz hjetz
    simp only [Function.comp_apply, Finset.sum_apply, Pi.mul_apply, Pi.zero_apply] at hz ⊢
    calc
      _ = ∑ l : Fin (s + 1), L l (ofComplex z) * 𝒟 k l v (ofComplex z) := by
        apply Finset.sum_congr rfl
        intro l _
        exact congrArg (fun t : ℂ ↦ L l (ofComplex z) * t) ((hjetz l).symm)
      _ = 0 := hz
  · exact ChangingSerreOperator.changingSerreJetState_mem_localScalarSolutions hLmonic x hu

/-- At order zero, the monic scalar equation says precisely that the scalar germ is zero;
the empty jet alone carries no information about an arbitrary nonsolution. -/
theorem ChangingSerreOperator.scalarEquation_orderZero_iff
    (L : Fin 1 → ℍ → ℂ) (hLmonic : L 0 = 1) (k : ℂ) (u : ℍ → ℂ) (x : ℍ) :
    ((∑ l : Fin 1, L l * 𝒟 k l u) ∘ ofComplex) =ᶠ[𝓝 (x : ℂ)] 0 ↔
      (u ∘ ofComplex) =ᶠ[𝓝 (x : ℂ)] 0 := by
  have h : (∑ l : Fin 1, L l * 𝒟 k l u) = u := by
    simp [hLmonic]
  rw [h]

/-- The raw weighted-adjoint equation and the explicit normalized coefficient equation are
equivalent as local equations on a neighborhood of the base point. -/
theorem ChangingSerreOperator.weightedAdjoint_eq_zero_iff_coefficients_germ {s : ℕ}
    (L : Fin (s + 1) → ℍ → ℂ) (k : ℂ) (hL : ∀ l, MDiff (L l))
    {u : ℍ → ℂ} (x : ℍ) (hu : AnalyticAt ℂ (u ∘ ofComplex) (x : ℂ)) :
    (ChangingSerreOperator.weightedAdjoint L k u ∘ ofComplex) =ᶠ[𝓝 (x : ℂ)] 0 ↔
      ((∑ j : Fin (s + 1), ChangingSerreOperator.normalizedWeightedAdjointCoefficient L j *
        𝒟 (weightedAdjointWeight s k) j u) ∘ ofComplex) =ᶠ[𝓝 (x : ℂ)] 0 := by
  constructor <;> intro hEq
  · filter_upwards [hEq, hu.eventually_analyticAt,
      isOpen_upperHalfPlaneSet.mem_nhds x.im_pos] with z hz hAnalytic hpos
    have hAnalytic' : AnalyticAt ℂ (u ∘ ofComplex) (ofComplex z : ℂ) := by
      simpa only [ofComplex_apply_of_im_pos hpos] using hAnalytic
    exact (ChangingSerreOperator.weightedAdjoint_eq_zero_iff_coefficients_local
      L k hL hAnalytic').mp hz
  · filter_upwards [hEq, hu.eventually_analyticAt,
      isOpen_upperHalfPlaneSet.mem_nhds x.im_pos] with z hz hAnalytic hpos
    have hAnalytic' : AnalyticAt ℂ (u ∘ ofComplex) (ofComplex z : ℂ) := by
      simpa only [ofComplex_apply_of_im_pos hpos] using hAnalytic
    exact (ChangingSerreOperator.weightedAdjoint_eq_zero_iff_coefficients_local
      L k hL hAnalytic').mpr hz

/-- An arbitrary local holomorphic representative solving the raw adjoint equation determines
an element of the complete normalized-adjoint scalar solution space. -/
theorem ChangingSerreOperator.weightedAdjointJetState_mem_localScalarSolutions {s : ℕ} {k : ℂ}
    {L : Fin (s + 1) → ℍ → ℂ} (hLmonic : L ⟨s, Nat.lt_add_one s⟩ = 1)
    (hL : ∀ l, MDiff (L l)) {u : ℍ → ℂ} (x : ℍ)
    (hu : AnalyticAt ℂ (u ∘ ofComplex) (x : ℂ))
    (huSol : (ChangingSerreOperator.weightedAdjoint L k u ∘ ofComplex) =ᶠ[𝓝 (x : ℂ)] 0) :
    (changingSerreJetState s (weightedAdjointWeight s k) u :
      Filter.Germ (𝓝 (x : ℂ)) (Fin s → ℂ)) ∈
        ChangingSerreOperator.localScalarSolutions
          (ChangingSerreOperator.normalizedWeightedAdjointOperator L)
          (ChangingSerreOperator.normalizedWeightedAdjointOperator_isMonic L hLmonic)
          (weightedAdjointWeight s k) x := by
  apply ChangingSerreOperator.changingSerreJetState_mem_localScalarSolutions
    (ChangingSerreOperator.normalizedWeightedAdjointOperator_isMonic L hLmonic) x hu
  exact (ChangingSerreOperator.weightedAdjoint_eq_zero_iff_coefficients_germ L k hL x hu).mp huSol

/-- For positive order, the weighted-adjoint jet belongs to the complete normalized-adjoint
space exactly when its arbitrary local holomorphic representative solves the raw equation. -/
theorem ChangingSerreOperator.weightedAdjointJetState_mem_localScalarSolutions_iff {s : ℕ} {k : ℂ}
    {L : Fin (s + 1) → ℍ → ℂ} (hLmonic : L ⟨s, Nat.lt_add_one s⟩ = 1)
    (hL : ∀ l, MDiff (L l)) (hs : 0 < s) {u : ℍ → ℂ} (x : ℍ)
    (hu : AnalyticAt ℂ (u ∘ ofComplex) (x : ℂ)) :
    (changingSerreJetState s (weightedAdjointWeight s k) u :
      Filter.Germ (𝓝 (x : ℂ)) (Fin s → ℂ)) ∈
        ChangingSerreOperator.localScalarSolutions
          (ChangingSerreOperator.normalizedWeightedAdjointOperator L)
          (ChangingSerreOperator.normalizedWeightedAdjointOperator_isMonic L hLmonic)
          (weightedAdjointWeight s k) x ↔
      (ChangingSerreOperator.weightedAdjoint L k u ∘ ofComplex) =ᶠ[𝓝 (x : ℂ)] 0 := by
  rw [ChangingSerreOperator.changingSerreJetState_mem_localScalarSolutions_iff
    (ChangingSerreOperator.normalizedWeightedAdjointOperator_isMonic L hLmonic) hs x hu]
  exact (ChangingSerreOperator.weightedAdjoint_eq_zero_iff_coefficients_germ L k hL x hu).symm

/-- Every normalized-adjoint companion germ has an actual local holomorphic scalar representative
solving the raw weighted-adjoint equation, including the unique zero solution at order zero. -/
theorem ChangingSerreOperator.weightedAdjointLocalScalarSolution_reconstructed {s : ℕ} {k : ℂ}
    {L : Fin (s + 1) → ℍ → ℂ} (hLmonic : L ⟨s, Nat.lt_add_one s⟩ = 1)
    (hL : ∀ l, MDiff (L l)) (x : ℍ)
    (q : ChangingSerreOperator.localScalarSolutions
      (ChangingSerreOperator.normalizedWeightedAdjointOperator L)
      (ChangingSerreOperator.normalizedWeightedAdjointOperator_isMonic L hLmonic)
      (weightedAdjointWeight s k) x) :
    ∃ u : ℍ → ℂ, AnalyticAt ℂ (u ∘ ofComplex) (x : ℂ) ∧
      (ChangingSerreOperator.weightedAdjoint L k u ∘ ofComplex) =ᶠ[𝓝 (x : ℂ)] 0 ∧
      (changingSerreJetState s (weightedAdjointWeight s k) u :
        Filter.Germ (𝓝 (x : ℂ)) (Fin s → ℂ)) = q.val := by
  obtain ⟨u, hu, hEq, hjet⟩ := ChangingSerreOperator.localScalarSolution_complete
    (ChangingSerreOperator.normalizedWeightedAdjointOperator_isMonic L hLmonic) x q
  exact ⟨u, hu,
    (ChangingSerreOperator.weightedAdjoint_eq_zero_iff_coefficients_germ L k hL x hu).mpr hEq,
    hjet⟩

end

end ModularForm

end
