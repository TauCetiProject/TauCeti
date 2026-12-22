/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.ArcLength
public import TauCeti.Geometry.Manifold.Riemannian.Energy
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential.Variation
public import TauCeti.Geometry.Manifold.Riemannian.IndexForm.Piecewise
public import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Conjugate.Basic
import TauCeti.Geometry.Manifold.Riemannian.EDistComparison
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Length
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Reparametrization
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Smoothness
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Smoothness
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Uniqueness
import TauCeti.Geometry.Manifold.Riemannian.SecondVariation.Piecewise
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongCurve.PrescribedValue

/-!
# Shortening at an interior conjugate point

A geodesic minimizing energy or length on `[a, b]` has no parameter conjugate to `a` in
`(a, b)`. The interior condition is strict: a shortest geodesic on a round sphere can end
at the antipode, which is conjugate to its starting point.

## Main results

* `IsConjugateOn.exists_energy_shortening_variation`
* `IsConjugateOn.eventually_exists_contMDiff_pathELength_lt`
* `IsGeodesicCurveOn.not_isConjugateOn_of_energy_minimizing`
* `IsGeodesicCurveOn.not_isConjugateOn_of_length_minimizing`

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018),
  Theorem 10.26.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [PoincareConjecture](https://github.com/frenzymath/PoincareConjecture)
-/

public section

open Bundle CovariantDerivative Filter MeasureTheory Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {γ : ℝ → M} {a b c : ℝ}

/-- An interior conjugate parameter gives a continuous piecewise smooth endpoint-zero field
with strictly negative index. The construction requires smoothness of the base curve and the
Jacobi equation up to the conjugate parameter. -/
theorem IsConjugateOn.exists_isPiecewiseContMDiffOn_indexForm_neg
    (h : IsConjugateOn I γ (Icc a c) a c) (hac : a < c) (hcb : c < b)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Icc a b)) :
    ∃ V : ∀ t, TangentSpace I (γ t),
      IsPiecewiseContMDiffOn I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γ t) (V t)) a b ∧
      V a = 0 ∧ V b = 0 ∧ indexForm I γ V V a b < 0 := by
  obtain ⟨_, hc, _, J, hJ, hJa, hJc, t, ht, hJt⟩ := isConjugateOn_iff.mp h
  let D := alongCurveWithin (leviCivitaConnection I M) γ J (Icc a c) c
  have hD : D ≠ 0 := fun hD ↦ hJt
    (hJ.eq_zero_of_eq_zero_of_alongCurveWithin_eq_zero isPreconnected_Icc hc hJc hD ht)
  let U (t : ℝ) : TangentSpace I (γ t) := if t ≤ c then J t else 0
  have hleft (t : ℝ) (ht : t ∈ Icc a c) : U t = J t := ite_eq_left ht.2
  have hright (t : ℝ) (ht : t ∈ Icc c b) : U t = 0 := by
    rcases ht.1.eq_or_lt with heq | hlt
    · subst t
      simp [U, hJc]
    · exact ite_eq_right hlt.not_ge
  have hU : IsPiecewiseContMDiffOn I.tangent ∞
      (fun t ↦ TotalSpace.mk' E (γ t) (U t)) a b :=
    (IsPiecewiseContMDiffOn.of_contMDiffOn hac
      (hJ.contMDiffOn_infty.congr (fun t ht ↦ by rw [hleft t ht]))).trans_contMDiffOn hcb
        (((Bundle.contMDiff_zeroSection ℝ (TangentSpace I)).comp_contMDiffOn
          (hγ.mono (Icc_subset_Icc_left hac.le))).congr (fun t ht ↦ by
            rw [hright t ht]
            rfl))
  have hUa := (hleft a (left_mem_Icc.2 hac.le)).trans hJa
  have hUb := hright b (right_mem_Icc.2 hcb.le)
  obtain ⟨W, hW, hWa, hWb, hWc⟩ :=
    exists_contMDiffOn_sectionAlong_eq_zero_endpoints (F := E) hγ hac hcb D
  have hWp := IsPiecewiseContMDiffOn.of_contMDiffOn (hac.trans hcb) hW
  have h₁ : (1 : ℕ∞ω) ≤ ∞ := by simp
  have hU₁ := hU.of_le h₁
  have hW₁ := hWp.of_le h₁
  have hUU : indexForm I γ U U a b = 0 := by
    rw [hJ.indexForm_eq_inner_of_eqOn_of_eqOn_zero hac hcb hU₁ hU₁ hleft hright hUa,
      hright c (left_mem_Icc.2 hcb.le), inner_zero_right]
  have hUW : 0 < indexForm I γ U W a b := by
    rw [hJ.indexForm_eq_inner_of_eqOn_of_eqOn_zero hac hcb hU₁ hW₁ hleft hright hWa,
      hWc]
    exact real_inner_self_pos.mpr hD
  obtain ⟨r, hr⟩ := hU₁.exists_indexForm_neg_of_indexForm_eq_zero_of_pos hW₁ hUU hUW
  have hrU := hU.smul_sectionAlong (.of_contMDiffOn hU.lt (contMDiffOn_const (c := r)))
  exact ⟨W - r • U, hWp.sub_sectionAlong hrU, by simp [hWa, hUa], by simp [hWb, hUb], hr⟩

variable [I.Boundaryless]

/-- An interior conjugate point produces a fixed-endpoint variation of `γ`, jointly smooth
on each strip of a common finite partition near parameter zero. Its energy is strictly
smaller than that of `γ` at every sufficiently small nonzero parameter. -/
theorem IsConjugateOn.exists_energy_shortening_variation
    (h : IsConjugateOn I γ (Icc a c) a c) (hac : a < c) (hcb : c < b)
    (hγ : IsGeodesicCurveOn I γ (Icc a b)) :
    ∃ F : ℝ → ℝ → M, F 0 = γ ∧ (∀ s, F s a = γ a ∧ F s b = γ b) ∧
      ∃ (ε : ℝ) (k : ℕ) (τ : Fin (k + 2) → ℝ),
        0 < ε ∧ τ 0 = a ∧ τ (Fin.last (k + 1)) = b ∧
        (∀ i : Fin (k + 1), τ i.castSucc < τ i.succ) ∧
        (∀ i : Fin (k + 1), ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞
          (fun z : ℝ × ℝ ↦ F z.1 z.2) (Metric.ball 0 ε ×ˢ Icc (τ i.castSucc) (τ i.succ))) ∧
        ∀ᶠ s in 𝓝[≠] (0 : ℝ), IsPiecewiseContMDiffOn I ∞ (F s) a b ∧
          energy I (F s) a b < energy I γ a b := by
  obtain ⟨V, hV, hVa, hVb, hneg⟩ :=
    h.exists_isPiecewiseContMDiffOn_indexForm_neg hac hcb hγ.contMDiffOn_infty
  let hγp := IsPiecewiseContMDiffOn.of_contMDiffOn (hac.trans hcb) hγ.contMDiffOn_infty
  let W : PiecewiseContMDiffSectionAlong (F := E) (V := TangentSpace I) hγp := .ofPiecewise V hV
  have hW (t : Icc a b) : W.val t = V t := PiecewiseContMDiffSectionAlong.ofPiecewise_apply V hV t
  obtain ⟨F, ε, k, τ, hε, hF₀, hτa, hτb, hτ, hF, _, hjoint, hreg⟩ :=
    W.exists_contMDiffOn_variationField_eq (m := ∞) (k := ∞) (by simp) (by simp)
  have hends (s : ℝ) : F s a = γ a ∧ F s b = γ b := by
    constructor
    · simpa only [hW, hVa, smul_zero, riemannianExp_zero] using
        hF s ⟨a, left_mem_Icc.2 hγp.lt.le⟩
    · simpa only [hW, hVb, smul_zero, riemannianExp_zero] using
        hF s ⟨b, right_mem_Icc.2 hγp.lt.le⟩
  have h₃ : (3 : ℕ∞ω) ≤ ∞ := by simp
  have hlt := eventually_energy_exponentialVariation_lt_of_indexForm_neg_of_isPiecewiseContMDiffOn
    (hγ.mono (uniqueDiffOn_Ioo a b) Ioo_subset_Icc_self) (hV.of_le h₃)
    (by rw [hVa, hVb, inner_zero_left, inner_zero_left]) hneg
  refine ⟨F, hF₀, hends, ε, k, τ, hε, hτa, hτb, hτ, hjoint, ?_⟩
  filter_upwards [hlt, nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hε)] with s hs hball
  refine ⟨hreg s hball, ?_⟩
  rw [energy_congr (δ := exponentialVariation I γ V s) (fun t ht ↦ by
    rw [uIoo_of_lt hγp.lt] at ht
    simpa only [exponentialVariation_apply, hW] using hF s ⟨t, Ioo_subset_Icc_self ht⟩)]
  exact hs

/-- A geodesic segment of least energy among piecewise `C¹` curves with its endpoints has
no conjugate parameter strictly between its endpoints. -/
theorem IsGeodesicCurveOn.not_isConjugateOn_of_energy_minimizing
    (hγ : IsGeodesicCurveOn I γ (Icc a b)) (hac : a < c) (hcb : c < b)
    (hmin : ∀ η : ℝ → M, IsPiecewiseContMDiffOn I 1 η a b →
      η a = γ a → η b = γ b → energy I γ a b ≤ energy I η a b) :
    ¬ IsConjugateOn I γ (Icc a c) a c := by
  intro h
  obtain ⟨F, _, hends, _, _, _, _, _, _, _, _, hshort⟩ :=
    h.exists_energy_shortening_variation hac hcb hγ
  obtain ⟨s, hreg, hlt⟩ := hshort.exists
  exact hlt.not_ge (hmin (F s) (hreg.of_le (by simp)) (hends s).1 (hends s).2)

/-- An interior conjugate point gives a jointly piecewise smooth variation `F` with `F 0 = γ`.
For every sufficiently small nonzero parameter `s`, there is a smooth competitor on `[0, 1]`
with the endpoints of `γ`, strictly shorter length, and image inside `F s '' Icc a b`. -/
theorem IsConjugateOn.eventually_exists_contMDiff_pathELength_lt
    (h : IsConjugateOn I γ (Icc a c) a c) (hac : a < c) (hcb : c < b)
    (hγ : IsGeodesicCurveOn I γ (Icc a b)) :
    ∃ F : ℝ → ℝ → M, F 0 = γ ∧ (∀ s, F s a = γ a ∧ F s b = γ b) ∧
      ∃ (ε : ℝ) (k : ℕ) (τ : Fin (k + 2) → ℝ),
        0 < ε ∧ τ 0 = a ∧ τ (Fin.last (k + 1)) = b ∧
        (∀ i : Fin (k + 1), τ i.castSucc < τ i.succ) ∧
        (∀ i : Fin (k + 1), ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞
          (fun z : ℝ × ℝ ↦ F z.1 z.2) (Metric.ball 0 ε ×ˢ Icc (τ i.castSucc) (τ i.succ))) ∧
        ∀ᶠ s in 𝓝[≠] (0 : ℝ), ∃ η : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I ∞ η ∧
          η 0 = γ a ∧ η 1 = γ b ∧
          Manifold.pathELength I η 0 1 < Manifold.pathELength I γ a b ∧
          MapsTo η (Icc 0 1) (F s '' Icc a b) := by
  obtain ⟨F, hF, hends, ε, k, τ, hε, hτa, hτb, hτ, hjoint, hshort⟩ :=
    h.exists_energy_shortening_variation hac hcb hγ
  refine ⟨F, hF, hends, ε, k, τ, hε, hτa, hτb, hτ, hjoint, ?_⟩
  filter_upwards [hshort] with s hs
  obtain ⟨η, hη, ha, hb, hlen, hmaps⟩ := hs.1.exists_contMDiff_pathELength_eq (by simp)
  exact ⟨η, hη, ha.trans (hends s).1, hb.trans (hends s).2,
    hlen.trans_lt (hγ.pathELength_lt_of_energy_lt (hs.1.of_le (by simp)) hs.2), hmaps⟩

/-- A length-minimizing geodesic has no interior parameter conjugate to its initial parameter.
It suffices to compare with smooth competitors on `[0, 1]`. -/
theorem IsGeodesicCurveOn.not_isConjugateOn_of_length_minimizing
    (hγ : IsGeodesicCurveOn I γ (Icc a b)) (hac : a < c) (hcb : c < b)
    (hmin : ∀ η : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I ∞ η →
      η 0 = γ a → η 1 = γ b → Manifold.pathELength I γ a b ≤ Manifold.pathELength I η 0 1) :
    ¬ IsConjugateOn I γ (Icc a c) a c := by
  intro h
  obtain ⟨F, _, _, _, _, _, _, _, _, _, _, hF⟩ :=
    h.eventually_exists_contMDiff_pathELength_lt hac hcb hγ
  obtain ⟨s, η, hη, ha, hb, hlt, _⟩ := hF.exists
  exact hlt.not_ge (hmin η hη ha hb)

end TauCeti.Manifold
