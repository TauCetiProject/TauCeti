/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Lipschitz.Volume

/-!
# Mass of Lipschitz singular chains

Mass is the sum of the volumes with multiplicity of the simplices, weighted by the
absolute values of their integer coefficients. Cancellation under addition or
pushforward can decrease the mass.
-/

public section

noncomputable section

open CategoryTheory MeasureTheory
open scoped Simplicial ENNReal NNReal

universe u

namespace TopCat

open TauCeti.TopCat

variable {Y Z : Type u} [EMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [EMetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] {n : ℕ}

/-- The mass of a Lipschitz singular chain is the sum of the volumes of its simplices
weighted by the absolute values of their integral coefficients. -/
def lipschitzSingularChainMass (c : (lipschitzSingularChainComplex Y).X n) : ℝ≥0∞ :=
  (lipschitzSingularChainCoefficients c).sum fun σ a ↦ (a.natAbs : ℝ≥0∞) * lipschitzSimplexVolume σ

/-- The mass formula reads the nonzero coefficients of the native chain. -/
theorem lipschitzSingularChainMass_def (c : (lipschitzSingularChainComplex Y).X n) :
    lipschitzSingularChainMass c =
      (lipschitzSingularChainCoefficients c).sum
        (fun σ a ↦ (a.natAbs : ℝ≥0∞) * lipschitzSimplexVolume σ) := by
  unfold lipschitzSingularChainMass
  rfl

@[simp]
theorem lipschitzSingularChainMass_zero :
    lipschitzSingularChainMass (0 : (lipschitzSingularChainComplex Y).X n) = 0 := by
  simp [lipschitzSingularChainMass]

/-- Mass is finite because a chain has finitely many nonzero coefficients. -/
theorem lipschitzSingularChainMass_lt_top (c : (lipschitzSingularChainComplex Y).X n) :
    lipschitzSingularChainMass c < ⊤ := by
  unfold lipschitzSingularChainMass Finsupp.sum
  exact ENNReal.sum_lt_top.2 fun σ _ ↦
    ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (lipschitzSimplexVolume_lt_top σ)

/-- Multiplying a chain by an integer multiplies its mass by the absolute value. -/
theorem lipschitzSingularChainMass_smul (a : ℤ) (c : (lipschitzSingularChainComplex Y).X n) :
    lipschitzSingularChainMass (a • c) = (a.natAbs : ℝ≥0∞) * lipschitzSingularChainMass c := by
  unfold lipschitzSingularChainMass
  rw [map_zsmul, Finsupp.sum_smul_index (fun _ ↦ by simp)]
  simp only [Int.natAbs_mul, Nat.cast_mul, mul_assoc]
  exact (Finset.mul_sum ..).symm

/-- The mass satisfies the triangle inequality. -/
theorem lipschitzSingularChainMass_add_le (c₁ c₂ : (lipschitzSingularChainComplex Y).X n) :
    lipschitzSingularChainMass (c₁ + c₂) ≤
      lipschitzSingularChainMass c₁ + lipschitzSingularChainMass c₂ := by
  classical
  let f₁ := lipschitzSingularChainCoefficients c₁
  let f₂ := lipschitzSingularChainCoefficients c₂
  let w := fun (σ : LipschitzSingularSimplex Y n) (a : ℤ) ↦
    (a.natAbs : ℝ≥0∞) * lipschitzSimplexVolume σ
  have hw (σ : LipschitzSingularSimplex Y n) : w σ 0 = 0 := by simp [w]
  unfold lipschitzSingularChainMass
  rw [map_add]
  change (f₁ + f₂).sum w ≤ f₁.sum w + f₂.sum w
  rw [Finsupp.sum_of_support_subset _ Finsupp.support_add w (fun σ _ ↦ hw σ),
    Finsupp.sum_of_support_subset f₁ Finset.subset_union_left w (fun σ _ ↦ hw σ),
    Finsupp.sum_of_support_subset f₂ Finset.subset_union_right w (fun σ _ ↦ hw σ),
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun σ _ ↦ ?_
  simp only [w, Finsupp.add_apply, ← add_mul]
  gcongr
  exact_mod_cast Int.natAbs_add_le (f₁ σ) (f₂ σ)

private theorem sum_natAbs_mul_mapDomain_le {A B : Type*}
    (p : A → B) (c : A →₀ ℤ) (w : B → ℝ≥0∞) :
    (c.mapDomain p).sum (fun b i ↦ (i.natAbs : ℝ≥0∞) * w b) ≤
      c.sum (fun a i ↦ (i.natAbs : ℝ≥0∞) * w (p a)) := by
  classical
  let s := c.support
  rw [Finsupp.sum_of_support_subset _ Finsupp.mapDomain_support _ (fun _ _ ↦ by simp)]
  calc
    _ ≤ ∑ b ∈ s.image p, ∑ a ∈ s.filter (fun a ↦ p a = b),
          ((c a).natAbs : ℝ≥0∞) * w (p a) := by
      refine Finset.sum_le_sum fun b _ ↦ ?_
      have hs : c.mapDomain p b = ∑ a ∈ s.filter (fun a ↦ p a = b), c a := by
        rw [Finsupp.mapDomain_apply, Finsupp.sum, Finset.sum_filter]
        simp only [Finsupp.single_apply, s]
      rw [hs]
      have hw : ∀ a ∈ s.filter (fun a ↦ p a = b), w (p a) = w b :=
        fun a ha ↦ congrArg w (Finset.mem_filter.1 ha).2
      have hwSum : (∑ a ∈ s.filter (fun a ↦ p a = b), ((c a).natAbs : ℝ≥0∞) * w (p a)) =
          (∑ a ∈ s.filter (fun a ↦ p a = b), ((c a).natAbs : ℝ≥0∞)) * w b := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl (fun a ha ↦ by rw [hw a ha])
      rw [hwSum]
      gcongr
      exact_mod_cast Int.natAbs_sum_le (s.filter (fun a ↦ p a = b)) c
    _ = _ := by
      unfold Finsupp.sum
      exact Finset.sum_fiberwise_of_maps_to (fun a ha ↦ Finset.mem_image_of_mem p ha) _

/-- Lipschitz pushforward increases the mass of an integral `n`-chain
by at most the Lipschitz constant to the power `n`. -/
theorem lipschitzSingularChainMass_map_le {K : ℝ≥0} {g : Y → Z} (hg : LipschitzWith K g)
    (c : (lipschitzSingularChainComplex Y).X n) :
    lipschitzSingularChainMass ((hg.lipschitzSingularChainMap).f n c) ≤
      (K : ℝ≥0∞) ^ n * lipschitzSingularChainMass c := by
  unfold lipschitzSingularChainMass
  rw [hg.lipschitzSingularChainCoefficients_map]
  refine (sum_natAbs_mul_mapDomain_le _ _ lipschitzSimplexVolume).trans ?_
  unfold Finsupp.sum
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun σ _ ↦ ?_
  calc
    _ ≤ ((lipschitzSingularChainCoefficients c σ).natAbs : ℝ≥0∞) *
        ((K : ℝ≥0∞) ^ n * lipschitzSimplexVolume σ) := by
      change ((lipschitzSingularChainCoefficients c σ).natAbs : ℝ≥0∞) *
          lipschitzSimplexVolume ((hg.lipschitzSingularSubcomplexMap).app _ σ) ≤ _
      gcongr
      exact lipschitzSimplexVolume_map_le hg σ
    _ = _ := mul_left_comm _ _ _

end TopCat
