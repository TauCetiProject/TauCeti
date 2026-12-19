/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Euclidean.IntegralGeometry.Flat
public import TauCeti.Probability.PointProcess.Poisson.Mecke
import Mathlib.Analysis.Matrix.MeasurableSpace
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.SecondCountable

/-!
# Poisson flat processes

An affine `k`-flat of `ℝ^d` has parameters `(ϑ, y)`, a rotation `ϑ` and a point `y` of the
coordinates `i ≥ k`, and is the flat `TauCeti.affineFlat k ϑ y = ϑ (L_k + y)`. A stationary
Poisson `k`-flat process with intensity `γ ≥ 0` is a Poisson random measure on the parameters with
intensity measure `TauCeti.flatIntensity d k γ ρ = γ (ρ ⊗ λ)`, where `ρ` is a measure on the
rotations; its directional distribution, the law of the direction `ϑ L_k` of a typical flat, is
the image of `ρ` under `ϑ ↦ ϑ L_k`. For the rotation probability `ρ = rotationMeasure d` the
process is isotropic and its intensity measure is `γ` times the invariant flat measure. A
negative `γ` counts as `0`.

The flats of the process are those of the atoms of the random measure. Two distinct atoms are in
general position almost surely, in two senses proved here:

* for `2k < d`, two distinct flats are disjoint;
* if the directional distribution gives measure zero to every direction, no two distinct flats are
  translates of each other.

In both cases the exceptional pairs of parameters form a null set for the square of the intensity
measure, and a Poisson random measure has almost surely no two distinct atoms in such a set
(`TauCeti.Probability.IsPoissonRandomMeasure.ae_notMem_of_prod_eq_zero`). For `2k < d` the flats
meeting a fixed flat have offsets of Lebesgue measure zero, whatever their rotation; for the second
statement, translates have the same direction, and pairs of rotations with the same direction are
null for `ρ ⊗ ρ` when the directional distribution gives measure zero to every direction.

## Main definitions

* `TauCeti.flatIntensity`: the intensity measure `γ (ρ ⊗ λ)` of a stationary `k`-flat process.

## Main results

* `TauCeti.flatIntensity_rotationMeasure`: for the rotation probability, the intensity measure is
  `γ` times the flat measure.
* `TauCeti.poissonFlat_disjoint`: for `2k < d`, almost surely two distinct flats of a stationary
  Poisson `k`-flat process are disjoint.
* `TauCeti.poissonFlat_not_translate`: if the directional distribution gives measure zero to every
  direction, almost surely no two distinct flats are translates of each other.

## References

* R. Schneider and W. Weil, *Stochastic and Integral Geometry*, Springer, 2008, Theorem 4.4.2 and
  (4.25)–(4.28), p. 126, and Theorem 4.4.5, p. 128.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

open Probability

variable {d k : ℕ}

/-- The intensity measure `γ (ρ ⊗ λ)` of a stationary `k`-flat process in `ℝ^d` with intensity
`γ ≥ 0`, on the parameters `(ϑ, y)` of the flats `ϑ (L_k + y)`; its directional distribution is the
image of `ρ` under `ϑ ↦ ϑ L_k`. For `γ < 0` it is the zero measure. -/
def flatIntensity (d k : ℕ) (γ : ℝ) (ρ : Measure (Matrix.orthogonalGroup (Fin d) ℝ)) :
    Measure (Matrix.orthogonalGroup (Fin d) ℝ × ({i : Fin d // k ≤ i.val} → ℝ)) :=
  ENNReal.ofReal γ • ρ.prod volume

/-- The defining formula for the intensity measure of a flat process: `ρ ⊗ λ` scaled by
`ENNReal.ofReal γ`. -/
theorem flatIntensity_def (d k : ℕ) (γ : ℝ) (ρ : Measure (Matrix.orthogonalGroup (Fin d) ℝ)) :
    flatIntensity d k γ ρ = ENNReal.ofReal γ • ρ.prod volume :=
  (rfl)

/-- The intensity measure of an isotropic flat process, with the rotation probability as `ρ`, is
`γ` times the invariant measure on affine flats. -/
theorem flatIntensity_rotationMeasure (d k : ℕ) (γ : ℝ) :
    flatIntensity d k γ (rotationMeasure d) = ENNReal.ofReal γ • flatMeasure d k := by
  rw [flatIntensity_def, flatMeasure_def]

instance instSigmaFiniteFlatIntensity (γ : ℝ) (ρ : Measure (Matrix.orthogonalGroup (Fin d) ℝ))
    [SigmaFinite ρ] : SigmaFinite (flatIntensity d k γ ρ) := by
  rw [flatIntensity_def]
  exact SMul.sigmaFinite γ.toNNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {γ : ℝ}
  {ρ : Measure (Matrix.orthogonalGroup (Fin d) ℝ)} [SigmaFinite ρ]
  {N : Ω → Measure (Matrix.orthogonalGroup (Fin d) ℝ × ({i : Fin d // k ≤ i.val} → ℝ))}

/-- **Distinct flats are disjoint** (Schneider–Weil, Theorem 4.4.5): for `2k < d`, almost surely
any two distinct atoms of a stationary Poisson `k`-flat process give disjoint flats. -/
theorem poissonFlat_disjoint (hk : 2 * k < d)
    (hN : IsPoissonRandomMeasure P N (flatIntensity d k γ ρ)) :
    ∀ᵐ ω ∂P, ∀ p ∈ (N ω).positiveSingletons, ∀ q ∈ (N ω).positiveSingletons, p ≠ q →
      Disjoint (affineFlat k p.1 p.2) (affineFlat k q.1 q.2) := by
  have hB := measurableSet_setOf_affineFlat_inter_nonempty (d := d) (k := k)
  -- The pairs of meeting flats are null: for each first flat, the second offsets are null.
  have hnull : (flatIntensity d k γ ρ).prod (flatIntensity d k γ ρ)
      {p | (affineFlat k p.1.1 p.1.2 ∩ affineFlat k p.2.1 p.2.2).Nonempty} = 0 := by
    rw [Measure.prod_apply hB]
    refine (lintegral_congr fun p ↦ ?_).trans lintegral_zero
    rw [flatIntensity_def, smul_apply, Measure.prod_apply (measurable_prodMk_left hB)]
    simp [volume_setOf_affineFlat_inter_nonempty hk]
  filter_upwards [hN.ae_notMem_of_prod_eq_zero hnull] with ω hω p hp q hq hpq
  exact disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 (hω p hp q hq hpq))

/-- **No distinct flats are translates** (Schneider–Weil, Theorem 4.4.5): if the directional
distribution, the image of `ρ` under `ϑ ↦ ϑ L_k`, gives every direction measure zero, then almost
surely no two distinct atoms of a stationary Poisson `k`-flat process give flats that are
translates of each other. -/
theorem poissonFlat_not_translate
    (hρ : NullSingletonClass (ρ.map fun g ↦ rotateSubspace g (coordSubspace d k)))
    (hN : IsPoissonRandomMeasure P N (flatIntensity d k γ ρ)) :
    ∀ᵐ ω ∂P, ∀ p ∈ (N ω).positiveSingletons, ∀ q ∈ (N ω).positiveSingletons, p ≠ q →
      ∀ x : EuclideanSpace ℝ (Fin d), (· + x) '' affineFlat k p.1 p.2 ≠ affineFlat k q.1 q.2 := by
  have hD := measurable_rotateSubspace_const (d := d) (coordSubspace d k)
  have hM : MeasurableSet {p : (Matrix.orthogonalGroup (Fin d) ℝ × ({i : Fin d // k ≤ i.val} → ℝ))
      × (Matrix.orthogonalGroup (Fin d) ℝ × ({i : Fin d // k ≤ i.val} → ℝ)) |
        rotateSubspace p.1.1 (coordSubspace d k) = rotateSubspace p.2.1 (coordSubspace d k)} :=
    measurableSet_eq_fun (hD.comp measurable_fst.fst) (hD.comp measurable_snd.fst)
  -- The pairs with the same direction are null: for each first flat, the rotations of the second
  -- flat with that direction form a null set, an atom of the directional distribution.
  have hnull : (flatIntensity d k γ ρ).prod (flatIntensity d k γ ρ)
      {p | rotateSubspace p.1.1 (coordSubspace d k) = rotateSubspace p.2.1 (coordSubspace d k)} =
        0 := by
    rw [Measure.prod_apply hM]
    refine (lintegral_congr fun p ↦ ?_).trans lintegral_zero
    have hsec : Prod.mk p ⁻¹' {p : (Matrix.orthogonalGroup (Fin d) ℝ ×
        ({i : Fin d // k ≤ i.val} → ℝ)) × (Matrix.orthogonalGroup (Fin d) ℝ ×
          ({i : Fin d // k ≤ i.val} → ℝ)) |
            rotateSubspace p.1.1 (coordSubspace d k) = rotateSubspace p.2.1 (coordSubspace d k)} =
        ((fun g ↦ rotateSubspace g (coordSubspace d k)) ⁻¹'
          {rotateSubspace p.1 (coordSubspace d k)}) ×ˢ univ := by
      ext q
      simp [eq_comm]
    have hρ0 : ρ ((fun g ↦ rotateSubspace g (coordSubspace d k)) ⁻¹'
        {rotateSubspace p.1 (coordSubspace d k)}) = 0 := by
      rw [← Measure.map_apply hD (measurableSet_singleton _)]
      exact measure_singleton _
    simp [hsec, flatIntensity_def, hρ0]
  filter_upwards [hN.ae_notMem_of_prod_eq_zero hnull] with ω hω p hp q hq hpq x hx
  exact hω p hp q hq hpq (rotateSubspace_coordSubspace_eq_of_image_add_affineFlat hx)

end TauCeti
