/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.Curve.TangentComponent.Evolution
import TauCeti.Analysis.PDE.MaximumPrinciple.Parabolic.Periodic
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic

/-!
# Preservation of a positive tangent component

For periodic curve shortening with a parallel field, assume the moving metric satisfies
the Ricci equation on the velocity pair, its pairing with the field is constant in time,
and the speed reaction is bounded below. A positive initial lower bound gives an exponential
lower bound for the signed component, without assuming positivity at later times.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Corollary 19.13.
* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions),
  [`SlopePreservation.lean`](https://github.com/frenzymath/lean-eval-submissions/blob/4e26ba44d2a12aea8ab6b676307e8ef99c51298e/submissions/poincare_3d_smooth/Submission/PoincareLib/Geometry/CurveShortening/Ramp/Slope/C2/SlopePreservation.lean).
* [Poincaré Conjecture](https://github.com/frenzymath/PoincareConjecture).
-/

public noncomputable section

open Bundle CovariantDerivative Filter Manifold Set
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}
  {c : ℝ → ℝ → M} {B : ∀ p : M, TangentSpace I p} {p a b : ℝ}

/-- Along periodic curve shortening with reaction bounded below by `k`, a positive initial bound `m`
for the signed component gives the lower bound `m * exp (k * (t - a))` at time `t`. The metric
obeys the Ricci equation on the velocity pair and its pairing with the parallel field is fixed. -/
theorem mul_exp_le_curveTangentComponent_of_curveShortening {k m : ℝ}
    (hp : 0 < p) (hm : 0 < m)
    (hperiodic : ∀ t ∈ Icc a b, Function.Periodic (c t) p)
    (hc : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 2 (Function.uncurry c) (Icc a b ×ˢ univ))
    (hg : ∀ t ∈ Icc a b, ∀ x,
      ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 1
        (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun q : M ↦ TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ)
          p.2 ((g p.1).inner p.2)) (Icc a b ×ˢ univ) (t, c t x))
    (hvel : ∀ t ∈ Icc a b, ∀ x, curveVelocity I (c t) x ≠ 0)
    (hB : ContMDiff I I.tangent 1 (T% B))
    (hfreeze : ∀ s ∈ Ioo a b, ∀ t ∈ Ioo a b, ∀ q v, (g s).inner q v (B q) = (g t).inner q v (B q))
    (hpar : ∀ t ∈ Ioo a b,
      letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g t).toRiemannianMetric⟩
      ∀ q v, leviCivitaConnection I M B q v = 0)
    (hshort : ∀ t ∈ Ioo a b,
      letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g t).toRiemannianMetric⟩
      ∀ x, curveVelocity I (fun s ↦ c s x) t = curveCurvatureVector I (c t) x)
    (hflow : ∀ t ∈ Ioo a b, ∀ x,
      letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g t).toRiemannianMetric⟩
      HasDerivAt (fun s ↦ (g s).inner (c t x) (curveVelocity I (c t) x) (curveVelocity I (c t) x))
        (-2 * (leviCivitaConnection I M).ricciTensor (c t x)
          (curveVelocity I (c t) x) (curveVelocity I (c t) x)) t)
    (hC : ∀ t ∈ Ioo a b, ∀ x,
      k ≤ curveShorteningSpeedReaction g c t x)
    (hinit : ∀ x, m ≤ curveTangentComponent g B c a x) :
    ∀ t ∈ Icc a b, ∀ x, m * Real.exp (k * (t - a)) ≤ curveTangentComponent g B c t x := by
  intro t ht x
  rcases (ht.1.trans ht.2).lt_or_eq with hab | hab
  swap
  · have hta : t = a := le_antisymm (ht.2.trans hab.ge) ht.1
    simpa [hta] using hinit x
  have hu : UniqueMDiffOn 𝓘(ℝ, ℝ × ℝ) (Icc a b ×ˢ (univ : Set ℝ)) :=
    ((uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ).uniqueMDiffOn
  have hBd (q : M) : MDifferentiableAt I I.tangent (T% B) q := hB.mdifferentiable one_ne_zero q
  have hcont : ContinuousOn (Function.uncurry (curveTangentComponent g B c)) (Icc a b ×ˢ univ) :=
    fun ⟨s, y⟩ hs ↦ (hc.of_le (by norm_num)).continuousWithinAt_curveTangentComponent hs.1 hu
      (hg s hs.1 y).continuousWithinAt hB.continuous.continuousAt (hvel s hs.1 y)
  have hnhds {s : ℝ} (hs : s ∈ Ioo a b) : Icc a b ∈ 𝓝 s :=
    Filter.mem_of_superset (Ioo_mem_nhds hs.1 hs.2) Ioo_subset_Icc_self
  have hca (s : ℝ) (hs : s ∈ Ioo a b) (y : ℝ) :=
    hc.contMDiffAt (x := (s, y)) (prod_mem_nhds (hnhds hs) univ_mem)
  have hs (t : ℝ) (ht : t ∈ Ioo a b) (x : ℝ) :=
    differentiableAt_inv_movingCurveSpeed_and_deriv_curveTangentComponent (g := g) (x := x)
      (hca t ht x) (hvel t (Ioo_subset_Icc_self ht) x)
      (Eventually.of_forall hBd) (Eventually.of_forall (hpar t ht))
      (Eventually.of_forall (hshort t ht))
  refine mul_exp_le_of_periodic_of_hasDerivAt_of_le_initial
    (w := fun t x ↦ (movingCurveSpeed g c t x)⁻¹)
    hp hm hcont (fun t ht ↦ (hperiodic t ht).curveTangentComponent)
    (fun t ht x ↦ (hs t ht x).1) (fun t ht x ↦ (hs t ht x).2) hC ?_ hinit t ht x
  intro s hs y
  exact hasDerivAt_curveTangentComponent_of_curveShortening (hca s hs y)
    ((hg s (Ioo_subset_Icc_self hs) y).contMDiffAt (prod_mem_nhds (hnhds hs) univ_mem))
    (hvel s (Ioo_subset_Icc_self hs) y)
    (Eventually.of_forall hBd)
    (Filter.mem_of_superset (Ioo_mem_nhds hs.1 hs.2) fun t ht ↦ hfreeze t ht s hs)
    (Eventually.of_forall (hpar s hs)) (Eventually.of_forall (hshort s hs)) (hflow s hs y)

end TauCeti.Manifold
