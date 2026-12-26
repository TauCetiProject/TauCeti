/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Variational.PolynomialJet.Stationary.Shift
public import TauCeti.Geometry.Variational.PolynomialJet.Stationary.Substitution
public import TauCeti.Geometry.Manifold.VectorField.LineDerivation

/-!
# Stationarity for smooth fields with decay along lines

The transpose of the substitution `u ↦ u + c Dᵥu` is `q ↦ q - c Dᵥq`. Along a line
parametrized by `x + t • (c • v)` a source in its kernel scales by `exp t`. For a
nonzero coefficient, this grows towards one end of each line. Decay of the substituted
Euler source at both ends therefore recovers the original equation. The field itself
need not decay. A zero coefficient gives the identity without any decay hypothesis.
-/

public section

open Filter Manifold
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace PolynomialJet

variable {ι α : Type*} [Fintype ι] [DecidableEq ι]
  {δ : ι → Derivation ℝ C^∞⟮𝓘(ℝ, E), E; ℝ⟯ C^∞⟮𝓘(ℝ, E), E; ℝ⟯}
  {hδ : ∀ i j, Commute (δ i : Module.End ℝ C^∞⟮𝓘(ℝ, E), E; ℝ⟯) (δ j)}
  {x : ι → C^∞⟮𝓘(ℝ, E), E; ℝ⟯} {f : α → C^∞⟮𝓘(ℝ, E), E; ℝ⟯}

/-- Stationarity is equivalent at corresponding fields when the *original* Euler
source, evaluated on the shifted field, tends to zero at both ends of every line
in the chosen direction. Components unchanged by the shift need no decay. -/
theorem isStationary_substitution_derivativeShift_iff_of_tendsto
    (i : ι) (hx : ∀ j, δ i (x j) = if i = j then 1 else 0)
    (v : E) (hi : δ i = lineDerivation ℝ v) (c : α → ℝ)
    (L : PolynomialJet ℝ ι α)
    (h : ∀ a, c a ≠ 0 → ∀ p, Tendsto (fun t : ℝ ↦
      fieldEval δ hδ x (fun b ↦ f b + c b • δ i (f b)) (euler a L) (p + t • v))
        (cocompact ℝ) (𝓝 0)) :
    IsStationary δ hδ x f (substitution (derivativeShift i c) L) ↔
      IsStationary δ hδ x (fun b ↦ f b + c b • δ i (f b)) L := by
  rw [isStationary_substitution_derivativeShift_iff i hx, isStationary_iff]
  refine forall_congr' fun a ↦ ?_
  dsimp only
  generalize hq : fieldEval δ hδ x (fun b ↦ f b + c b • δ i (f b)) (euler a L) = q
  have hd := h a
  rw [hq] at hd
  rw [hi]
  exact sub_smul_lineDerivation_eq_zero_iff_of_tendsto v (c a) q hd

end PolynomialJet

end TauCeti
