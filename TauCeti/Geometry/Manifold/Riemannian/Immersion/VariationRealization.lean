/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.MFDeriv.FamilyVariation
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import TauCeti.Geometry.Manifold.Immersion.Family
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential
import TauCeti.Geometry.Manifold.VectorBundle.Scalar

/-!
# Realizing compactly supported fields by variations of immersions

A compactly supported `C^n` field along an immersion into a smooth Riemannian manifold
without boundary is the initial velocity of a jointly `C^n` family of immersions.
The exponential map supplies the family on a small parameter interval. Compactness of
the support gives uniform domain and injectivity bounds. A smooth cutoff of the
parameter gives a family defined for all real parameters and fixed off the same support.
-/

public section

open Bundle Filter Function Set
open scoped ContDiff Manifold Topology

namespace TauCeti

open TauCeti.Manifold

private theorem exists_contDiff_mapsTo_ball_eventuallyEq_id {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ t, ρ t ∈ Metric.ball (0 : ℝ) ε) ∧
      ρ =ᶠ[𝓝 0] id := by
  let b : ContDiffBump (0 : ℝ) := ⟨ε / 2, ε, by positivity, by linarith⟩
  refine ⟨fun t ↦ b t * t, b.contDiff.mul contDiff_id, ?_, ?_⟩
  · intro t
    by_cases hb : b t = 0
    · simpa only [hb, zero_mul] using Metric.mem_ball_self hε
    · have ht : t ∈ Metric.ball (0 : ℝ) ε := by
        simpa only [b.support_eq] using (mem_support.mpr hb : t ∈ support b)
      simp only [Metric.mem_ball, Real.dist_eq, sub_zero] at ht ⊢
      rw [abs_mul, abs_of_nonneg b.nonneg]
      exact (mul_le_of_le_one_left (abs_nonneg t) b.le_one).trans_lt ht
  · filter_upwards [b.eventuallyEq_one] with t ht
    have hb : b t = (1 : ℝ) := ht
    simp only [hb, one_mul, id_eq]

variable {E H M F G N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [T2Space M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} [J.Boundaryless] [TopologicalSpace N] [ChartedSpace G N]
  [T2Space N] [IsManifold J ∞ N] [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]
  {n : ℕ∞ω} [ENat.LEInfty n] {f : M → N} {X : ∀ x, TangentSpace J (f x)}

/-- Every compactly supported `C^n` field along an immersion is the initial velocity of a jointly
`C^n` family of immersions, with (1 ≤ n). The family agrees with the initial immersion outside
the same compact set for all real parameters. -/
theorem exists_contMDiff_immersionFamily_of_isCompact
    (hn : 1 ≤ n)
    (hX : ContMDiff I J.tangent n (fun x ↦ TotalSpace.mk' F (f x) (X x)))
    (hinj : ∀ x, Injective (mfderiv I J f x))
    {K : Set M} (hK : IsCompact K) (hXK : ∀ x ∉ K, X x = 0) :
    ∃ Φ : ℝ → M → N, Φ 0 = f ∧
      ContMDiff (𝓘(ℝ).prod I) J n (uncurry Φ) ∧
      (∀ t x, Injective (mfderiv I J (Φ t) x)) ∧
      (∀ t x, x ∉ K → Φ t x = f x) ∧
      ∀ x, familyVariationField J Φ 0 x = X x := by
  let G (t : ℝ) (x : M) := riemannianExp J N (f x) (t • X x)
  have hG₀ : G 0 = f := funext fun x ↦ by simp [G]
  have hGK (t : ℝ) (x : M) (hx : x ∉ K) : G t x = f x := by simp [G, hXK x hx]
  let A (p : ℝ × M) := TotalSpace.mk' F (f p.2) (p.1 • X p.2)
  have hA : ContMDiff (𝓘(ℝ).prod I) J.tangent n A :=
    contMDiff_fst.smul_totalSpace (hX.comp contMDiff_snd)
  have hopen : IsOpen {p : ℝ × M | p.1 • X p.2 ∈ expDomain J N (f p.2)} :=
    isOpen_setOfPred_mem_expDomain.preimage hA.continuous
  have hG (t : ℝ) (x : M) (hx : t • X x ∈ expDomain J N (f x)) :
      ContMDiffAt (𝓘(ℝ).prod I) J n (uncurry G) (t, x) :=
    ((contMDiffOn_riemannianExp_tangentBundle.contMDiffAt
      (isOpen_setOfPred_mem_expDomain.mem_nhds hx)).of_le ENat.LEInfty.out).comp
      (t, x) hA.contMDiffAt
  have hdom : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ K, t • X x ∈ expDomain J N (f x) :=
    hK.eventually_forall_of_forall_eventually fun x _ ↦ hopen.mem_nhds (by simp)
  have hnear := eventually_forall_injective_mfderiv_of_isCompact_of_eventually_eq
    (F := G) (IP := 𝓘(ℝ)) (fun x _ ↦ hG 0 x (by simp)) hn (hG₀.symm ▸ hinj)
    hK hK.isClosed (.of_forall fun t x hx ↦ (hGK t x hx).trans (congr_fun hG₀ x).symm)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hdom.and hnear)
  obtain ⟨ρ, hρ, hρball, hρid⟩ := exists_contDiff_mapsTo_ball_eventuallyEq_id hε
  let Φ (t : ℝ) := G (ρ t)
  have hΦ₀ : Φ 0 = f := by simpa only [Φ, hρid.eq_of_nhds, id_eq] using hG₀
  refine ⟨Φ, hΦ₀, ?_, fun t ↦ (hball (hρball t)).2, fun t ↦ hGK (ρ t), ?_⟩
  · intro p
    have hp : ρ p.1 • X p.2 ∈ expDomain J N (f p.2) := by
      by_cases hx : p.2 ∈ K
      · exact (hball (hρball p.1)).1 p.2 hx
      · simp [hXK p.2 hx]
    exact (hG (ρ p.1) p.2 hp).comp p
      (((hρ.of_le ENat.LEInfty.out).contMDiff.comp contMDiff_fst).prodMk
        contMDiff_snd).contMDiffAt
  · intro x
    rw [familyVariationField_apply]
    have hEq : (fun t ↦ Φ t x) =ᶠ[𝓝 (0 : ℝ)] fun t ↦ G t x :=
      hρid.mono fun t ht ↦ by simp only [Φ, ht, id_eq]
    exact (hEq.curveVelocity_eq (I := J)).trans (curveVelocity_riemannianExp_smul_zero (f x) (X x))

end TauCeti
