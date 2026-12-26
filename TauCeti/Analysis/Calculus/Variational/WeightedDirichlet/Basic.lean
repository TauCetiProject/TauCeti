/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Weighted Dirichlet density and its first variation

The weighted sum of two diagonal bilinear pairings on a real normed space
has a derivative consisting of the motion and the changing bilinear form.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Lemma 19.15.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

namespace TauCeti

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
derivatives. The weights are constant, and symmetry is needed only on each
spatial direction and its velocity at the evaluation time. -/
theorem _root_.HasDerivAt.weightedDirichletDensity {g : ℝ → E →L[ℝ] E →L[ℝ] ℝ}
    {g' : E →L[ℝ] E →L[ℝ] ℝ} {v w : ℝ → E} {v' w' : E} {t α β : ℝ}
    (hg : HasDerivAt g g' t) (hv : HasDerivAt v v' t) (hw : HasDerivAt w w' t)
    (hvsym : g t v' (v t) = g t (v t) v') (hwsym : g t w' (w t) = g t (w t) w') :
    HasDerivAt (fun u ↦ TauCeti.weightedDirichletDensity α β (g u) (v u) (w u))
      (weightedDirichletDensityVariation α β (g t) g' (v t) (w t) v' w') t := by
  have h₁ := ((hg.clm_apply_self hv hvsym).div_const 2).const_mul α
  have h₂ := ((hg.clm_apply_self hw hwsym).div_const 2).const_mul β
  have heq : weightedDirichletDensityVariation α β (g t) g' (v t) (w t) v' w' =
      α * ((g' (v t) (v t) + 2 • g t (v t) v') / 2) +
        β * ((g' (w t) (w t) + 2 • g t (w t) w') / 2) := by
    rw [weightedDirichletDensityVariation_eq, weightedDirichletDensity_eq]
    simp only [two_nsmul]
    ring
  rw [heq]
  exact h₁.add h₂

end TauCeti
