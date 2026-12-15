/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.MeasureTheory.Integral.DivergenceTheorem.Cylinder
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap

/-!
# First variation on a periodic cylinder

When the derivative of a moving density is a divergence minus a source term,
the periodic coordinate cancels the flux across the two sides of the parameter
rectangle. The resulting derivative has just the physical boundary traces and
the integrated source. The annular energy formula uses the supplied time derivative of
the bilinear form at each parameter point, and its flux pairs the velocity with the
spatial derivatives.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Lemma 19.15.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace TauCeti

section Bilinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Weighted Dirichlet density for two parameter directions in a chart. -/
def weightedDirichletDensity (α β : ℝ) (g : E →L[ℝ] E →L[ℝ] ℝ) (v w : E) : ℝ :=
  α * (g v v / 2) + β * (g w w / 2)

/-- Evaluation of the density in terms of the two metric pairings. -/
theorem weightedDirichletDensity_eq (α β : ℝ) (g : E →L[ℝ] E →L[ℝ] ℝ) (v w : E) :
    weightedDirichletDensity α β g v w = α * (g v v / 2) + β * (g w w / 2) :=
  (rfl)

/-- The metric and motion contributions to the time derivative of the weighted density. -/
def weightedDirichletDensityVariation (α β : ℝ) (g g' : E →L[ℝ] E →L[ℝ] ℝ)
    (v w v' w' : E) : ℝ :=
  α * g v v' + β * g w w' + weightedDirichletDensity α β g' v w

/-- Evaluation of the variation in terms of the motion and the derivative of the metric. -/
theorem weightedDirichletDensityVariation_eq (α β : ℝ) (g g' : E →L[ℝ] E →L[ℝ] ℝ)
    (v w v' w' : E) :
    weightedDirichletDensityVariation α β g g' v w v' w' =
      α * g v v' + β * g w w' + weightedDirichletDensity α β g' v w :=
  (rfl)

/-- The derivative of weighted Dirichlet energy density splits into a contribution
from the changing bilinear form and a contribution from the two moving spatial
derivatives. The weights are constant, and only symmetry of the form at the
evaluation time is needed. -/
theorem _root_.HasDerivAt.weightedDirichletDensity {g : ℝ → E →L[ℝ] E →L[ℝ] ℝ}
    {g' : E →L[ℝ] E →L[ℝ] ℝ} {v w : ℝ → E} {v' w' : E} {t α β : ℝ}
    (hg : HasDerivAt g g' t) (hv : HasDerivAt v v' t) (hw : HasDerivAt w w' t)
    (hsym : ∀ x y, g t x y = g t y x) :
    HasDerivAt (fun u ↦ TauCeti.weightedDirichletDensity α β (g u) (v u) (w u))
      (weightedDirichletDensityVariation α β (g t) g' (v t) (w t) v' w') t := by
  have h₁ := ((hg.clm_apply_self hv (hsym _ _)).div_const 2).const_mul α
  have h₂ := ((hg.clm_apply_self hw (hsym _ _)).div_const 2).const_mul β
  have heq : weightedDirichletDensityVariation α β (g t) g' (v t) (w t) v' w' =
      α * ((g' (v t) (v t) + 2 • g t (v t) v') / 2) +
        β * ((g' (w t) (w t) + 2 • g t (w t) w') / 2) := by
    rw [weightedDirichletDensityVariation_eq, weightedDirichletDensity_eq]
    simp only [two_nsmul]
    ring
  rw [heq]
  exact h₁.add h₂

variable {g g' : ℝ → ℝ × ℝ → E →L[ℝ] E →L[ℝ] ℝ}
  {v w v' w' : ℝ → ℝ × ℝ → E} {α β : ℝ} {t : ℝ}

private theorem weightedDirichletDensityVariation_sub_metric_eq_divergence
    {P Q : (ℝ × ℝ) → E →L[ℝ] ℝ} {P' Q' : (ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] E →L[ℝ] ℝ}
    {V : (ℝ × ℝ) → E} {V' : (ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] E} {p : ℝ × ℝ}
    (hP : P p = α • g t p (v t p)) (hQ : Q p = β • g t p (w t p))
    (hdiv : P' p (1, 0) + Q' p (0, 1) = 0)
    (hv : v' t p = V' p (1, 0)) (hw : w' t p = V' p (0, 1)) :
    weightedDirichletDensityVariation α β (g t p) (g' t p)
        (v t p) (w t p) (v' t p) (w' t p) -
      weightedDirichletDensity α β (g' t p) (v t p) (w t p) =
        ((P p).comp (V' p) + (P' p).flip (V p)) (1, 0) +
          ((Q p).comp (V' p) + (Q' p).flip (V p)) (0, 1) := by
  have hzero : P' p (1, 0) (V p) + Q' p (0, 1) (V p) = 0 :=
    congrArg (fun L : E →L[ℝ] ℝ ↦ L (V p)) hdiv
  -- Evaluating the product rule separates the covector and velocity derivatives.
  change _ = (P p (V' p (1, 0)) + P' p (1, 0) (V p)) +
    (Q p (V' p (0, 1)) + Q' p (0, 1) (V p))
  rw [hP, hQ, ← hv, ← hw]
  -- Real scalar multiplication of a covector becomes scalar multiplication of its value.
  change _ = (α * g t p (v t p) (v' t p) + P' p (1, 0) (V p)) +
    (β * g t p (w t p) (w' t p) + Q' p (0, 1) (V p))
  unfold weightedDirichletDensityVariation
  linarith only [hzero]

/-- First variation of the weighted energy of a periodic chart annulus. At the initial time
the spatial covectors `P` and `Q` satisfy the divergence-free equation, and the time
derivatives of the two spatial directions come from the parameter derivatives of the
velocity `V`. Periodicity cancels the first-coordinate boundary. The formula retains the
second-coordinate flux and the integral of the weighted pairing with the supplied `g'`.
If `g' t p` is supplied as `-2 Ric`, this pairing is the negative weighted Ricci trace.
In chart coordinates, if `g u p = r (u, f u p)`, the chain rule gives `g' t p` as the sum
of the partial time derivative of `r` at `(t, f t p)` and the spatial derivative there
applied to `V p`. The fixed-point Ricci flow equation gives `-2 Ric` for the first term. -/
theorem hasDerivAt_setIntegral_weightedDirichletDensity_cylinder
    {a b : ℝ × ℝ} (hab : a ≤ b) {s : Set ℝ} (hs : s ∈ 𝓝 t)
    {P Q : (ℝ × ℝ) → E →L[ℝ] ℝ} {P' Q' : (ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] E →L[ℝ] ℝ}
    {V : (ℝ × ℝ) → E} {V' : (ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] E}
    {S : Set (ℝ × ℝ)} (hS : S.Countable)
    (hcP : ContinuousOn P (Icc a b)) (hcQ : ContinuousOn Q (Icc a b))
    (hcV : ContinuousOn V (Icc a b))
    (hdP : ∀ p ∈ Ioo a.1 b.1 ×ˢ Ioo a.2 b.2 \ S, HasFDerivAt P (P' p) p)
    (hdQ : ∀ p ∈ Ioo a.1 b.1 ×ˢ Ioo a.2 b.2 \ S, HasFDerivAt Q (Q' p) p)
    (hdV : ∀ p ∈ Ioo a.1 b.1 ×ˢ Ioo a.2 b.2 \ S, HasFDerivAt V (V' p) p)
    (hperiodic : ∀ y ∈ Icc a.2 b.2, P (b.1, y) (V (b.1, y)) = P (a.1, y) (V (a.1, y)))
    (hstat : ∀ᵐ p ∂volume.restrict (Icc a b),
      P p = α • g t p (v t p) ∧ Q p = β • g t p (w t p) ∧
      P' p (1, 0) + Q' p (0, 1) = 0 ∧ v' t p = V' p (1, 0) ∧ w' t p = V' p (0, 1))
    (hderiv : ∀ᵐ p ∂volume.restrict (Icc a b), ∀ u ∈ s,
      HasDerivAt (g · p) (g' u p) u ∧ HasDerivAt (v · p) (v' u p) u ∧
      HasDerivAt (w · p) (w' u p) u ∧ ∀ x y, g u p x y = g u p y x)
    (hmeas : ∀ᶠ u in 𝓝 t, AEStronglyMeasurable
      (fun p ↦ weightedDirichletDensity α β (g u p) (v u p) (w u p))
        (volume.restrict (Icc a b)))
    (hval : IntegrableOn (fun p ↦ weightedDirichletDensity α β (g t p) (v t p) (w t p))
      (Icc a b))
    {bound : ℝ × ℝ → ℝ} (hbound : IntegrableOn bound (Icc a b))
    (hnorm : ∀ᵐ p ∂volume.restrict (Icc a b), ∀ u ∈ s,
      ‖weightedDirichletDensityVariation α β (g u p) (g' u p)
        (v u p) (w u p) (v' u p) (w' u p)‖ ≤ bound p)
    (hmetric : IntegrableOn (fun p ↦ weightedDirichletDensity α β (g' t p) (v t p) (w t p))
      (Icc a b)) :
    HasDerivAt (fun u ↦ ∫ p in Icc a b, weightedDirichletDensity α β (g u p) (v u p) (w u p))
      (((∫ x in a.1..b.1, Q (x, b.2) (V (x, b.2))) - ∫ x in a.1..b.1, Q (x, a.2) (V (x, a.2))) +
        ∫ p in Icc a b, weightedDirichletDensity α β (g' t p) (v t p) (w t p)) t := by
  have hdiff : ∀ᵐ p ∂volume.restrict (Icc a b), ∀ u ∈ s,
      HasDerivAt (fun z ↦ weightedDirichletDensity α β (g z p) (v z p) (w z p))
        (weightedDirichletDensityVariation α β (g u p) (g' u p)
          (v u p) (w u p) (v' u p) (w' u p)) u := by
    filter_upwards [hderiv] with p hp u hu
    obtain ⟨hg, hv, hw, hy⟩ := hp u hu
    exact hg.weightedDirichletDensity hv hw hy
  have heq := hstat.mono fun p ⟨hp, hq, hz, hv, hw⟩ ↦
    weightedDirichletDensityVariation_sub_metric_eq_divergence (g' := g') (V := V) hp hq hz hv hw
  have hd := hasDerivAt_setIntegral_cylinder_of_divergence_sub hab hs hmeas hval
    hbound hnorm hdiff hS (hcP.clm_apply hcV) (hcQ.clm_apply hcV)
    (fun p hp ↦ (hdP p hp).clm_apply (hdV p hp))
    (fun p hp ↦ (hdQ p hp).clm_apply (hdV p hp)) hperiodic hmetric.neg
    (by simpa only [Pi.neg_apply, sub_eq_add_neg] using heq)
  simpa only [Pi.neg_apply, integral_neg, sub_neg_eq_add] using hd

end Bilinear

end TauCeti
