/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Lipschitz.Current.Basic
public import TauCeti.AlgebraicTopology.Singular.Lipschitz.Mass
public import TauCeti.Geometry.Manifold.Current.Mass
import TauCeti.AlgebraicTopology.Singular.Lipschitz.ManifoldChartCurrent.Area
import TauCeti.AlgebraicTopology.Singular.Lipschitz.Volume.Subdivision
import TauCeti.Data.Finsupp.Order

/-!
# Mass of the current of a Lipschitz chain

The current `[α]` of an integral Lipschitz chain in a smooth Riemannian manifold without boundary
has mass at most the mass of the chain, `M([α]) ≤ mass(α)`, where the mass of a chain is the sum
of the volumes with multiplicity of its simplices, weighted by the absolute values of the
coefficients. The inequality can be strict, because sheets with opposite orientations cancel in
the current.

In a chart the bound is the area formula. A general simplex is subdivided until its pieces lie in
charts; the volumes of the pieces of a barycentric subdivision add up to the volume of the
simplex, and collecting equal pieces does not increase the weighted sum.

## Main results

* `TauCeti.TopCat.mass_lipschitzSimplexCurrent_le`: `M([σ]) ≤ vol(σ)`.
* `TauCeti.TopCat.mass_lipschitzSingularChainCurrent_le`: `M([α]) ≤ mass(α)`.
* `TauCeti.TopCat.mass_lipschitzSingularChainCurrent_lt_top`: `[α]` has finite mass.
* `TauCeti.TopCat.mass_lipschitzSingularChainCurrent_add_perm_lt`: for the sum of a simplex of
  nonzero volume and an odd permutation of it, the current vanishes and the inequality is strict.
-/

public section

noncomputable section

open Bundle CategoryTheory Convexity Finsupp Manifold MeasureTheory Set
open scoped Bundle ContDiff ENNReal Manifold Simplicial

namespace TauCeti.TopCat

section Volume

variable {M : Type*} [EMetricSpace M] [MeasurableSpace M] [BorelSpace M] {m n : ℕ}

local notation "V[" k ", " m "]" => (Fin (k + 1) → StdSimplex ℝ (Fin (m + 1)))

/-- The volumes of the pieces of an affine chain, weighted by the absolute coefficients. -/
private def affineChainVolume (σ : (lipschitzSingularSubcomplex M).obj (.op ⦋m⦌))
    (c : V[n, m] →₀ ℤ) : ℝ≥0∞ :=
  c.sum fun v a ↦ (a.natAbs : ℝ≥0∞) * lipschitzSimplexVolume (lipschitzSimplexCompAffine σ v)

private theorem affineChainVolume_single (σ : (lipschitzSingularSubcomplex M).obj (.op ⦋m⦌))
    (v : V[n, m]) (a : ℤ) :
    affineChainVolume σ (single v a) =
      (a.natAbs : ℝ≥0∞) * lipschitzSimplexVolume (lipschitzSimplexCompAffine σ v) :=
  Finsupp.sum_single_index (by simp)

private theorem affineChainVolume_sum_le {ι : Type*}
    (σ : (lipschitzSingularSubcomplex M).obj (.op ⦋m⦌)) (s : Finset ι) (c : ι → V[n, m] →₀ ℤ) :
    affineChainVolume σ (∑ i ∈ s, c i) ≤ ∑ i ∈ s, affineChainVolume σ (c i) :=
  Finsupp.sum_finset_sum_index_le (fun _ ↦ by simp) fun _ a b ↦ by
    rw [← add_mul]
    gcongr
    exact_mod_cast Int.natAbs_add_le a b

private theorem affineChainVolume_subdivision_le
    (σ : (lipschitzSingularSubcomplex M).obj (.op ⦋m⦌)) (c : V[n, m] →₀ ℤ) :
    affineChainVolume σ (AffineChain.subdivision _ n c) ≤ affineChainVolume σ c := by
  conv_lhs => rw [← Finsupp.sum_single c, Finsupp.sum, map_sum]
  refine (affineChainVolume_sum_le σ _ _).trans (Finset.sum_le_sum fun v _ ↦ ?_)
  rw [AffineChain.subdivision_single]
  refine (affineChainVolume_sum_le σ _ _).trans_eq ?_
  simp only [affineChainVolume_single, ← lipschitzSimplexCompAffine_lipschitzSimplexCompAffine,
    Int.natAbs_mul, Int.units_natAbs, mul_one, ← Finset.mul_sum,
    sum_lipschitzSimplexVolume_lipschitzSimplexCompAffine_vertex]

private theorem affineChainVolume_subdivision_iterate_simplex_le
    (σ : (lipschitzSingularSubcomplex M).obj (.op ⦋n⦌)) (q : ℕ) :
    affineChainVolume σ ((AffineChain.subdivision _ n)^[q] (AffineChain.simplex n)) ≤
      lipschitzSimplexVolume σ := by
  induction q with
  | zero =>
    rw [Function.iterate_zero_apply, AffineChain.simplex_def, affineChainVolume_single,
      lipschitzSimplexCompAffine_single]
    simp
  | succ q ih =>
    rw [Function.iterate_succ_apply']
    exact (affineChainVolume_subdivision_le σ _).trans ih

end Volume

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [EMetricSpace M] [MeasurableSpace M] [BorelSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun q : M ↦ TangentSpace I q)] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q)] {n : ℕ}

/-- The current of a Lipschitz simplex in a smooth Riemannian manifold without boundary has mass at
most the volume of the simplex counted with multiplicity. -/
theorem mass_lipschitzSimplexCurrent_le (σ : (lipschitzSingularSubcomplex M).obj (.op ⦋n⦌)) :
    (lipschitzSimplexCurrent (I := I) σ).mass ≤ lipschitzSimplexVolume σ := by
  obtain ⟨q, hq⟩ :=
    (eventually_forall_mem_support_subdivision_iterate_range_subset I σ n).exists
  refine le_trans ?_ (affineChainVolume_subdivision_iterate_simplex_le σ q)
  rw [← lipschitzAffineChainCurrent_simplex, ← lipschitzAffineChainCurrent_subdivision_iterate σ q,
    lipschitzAffineChainCurrent_apply]
  refine (Current.mass_sum_le _ _).trans (Finset.sum_le_sum fun v hv ↦ ?_)
  obtain ⟨x, hx⟩ := hq _ v hv
  rw [Current.mass_zsmul, lipschitzSimplexCurrent_eq_simplexChartCurrent hx]
  dsimp only
  gcongr
  exact mass_simplexChartCurrent_le_lipschitzSimplexVolume hx

/-- **The mass of the current of a Lipschitz chain is at most the mass of the chain**:
`M([α]) ≤ mass(α)`. -/
theorem mass_lipschitzSingularChainCurrent_le (c : (lipschitzSingularChainComplex M).X n) :
    (lipschitzSingularChainCurrent (I := I) n c).mass ≤ lipschitzSingularChainMass c := by
  rw [lipschitzSingularChainCurrent_apply, lipschitzSingularChainMass_def]
  refine (Current.mass_sum_le _ _).trans (Finset.sum_le_sum fun σ _ ↦ ?_)
  rw [Current.mass_zsmul]
  dsimp only
  gcongr
  exact mass_lipschitzSimplexCurrent_le σ

/-- The current of a Lipschitz chain in a smooth Riemannian manifold without boundary has finite
mass. -/
theorem mass_lipschitzSingularChainCurrent_lt_top (c : (lipschitzSingularChainComplex M).X n) :
    (lipschitzSingularChainCurrent (I := I) n c).mass < ⊤ :=
  (mass_lipschitzSingularChainCurrent_le c).trans_lt (lipschitzSingularChainMass_lt_top c)

/-- The mass bound can be strict. For a Lipschitz simplex of nonzero volume and an odd permutation
of it, the current of the sum has mass zero, and the chain has positive mass. -/
theorem mass_lipschitzSingularChainCurrent_add_perm_lt
    (σ : (lipschitzSingularSubcomplex M).obj (.op ⦋n⦌)) {τ : Equiv.Perm (Fin (n + 1))}
    (hτ : Equiv.Perm.sign τ = -1) (hσ : lipschitzSimplexVolume σ ≠ 0) :
    (lipschitzSingularChainCurrent (I := I) n (lipschitzSingularChainCoefficients.symm
      (single σ 1 + single (lipschitzSimplexCompAffine σ (StdSimplex.single ∘ τ)) 1))).mass <
    lipschitzSingularChainMass (lipschitzSingularChainCoefficients.symm
      (single σ 1 + single (lipschitzSimplexCompAffine σ (StdSimplex.single ∘ τ)) 1)) := by
  classical
  rw [lipschitzSingularChainCurrent_add_perm_eq_zero σ hτ, Current.mass_zero,
    lipschitzSingularChainMass_def, LinearEquiv.apply_symm_apply, pos_iff_ne_zero]
  intro h
  have hcoeff : (single σ 1 + single (lipschitzSimplexCompAffine σ (StdSimplex.single ∘ τ)) 1 :
      _ →₀ ℤ) σ ≠ 0 := by
    rw [_root_.add_apply, Finsupp.single_eq_same, Finsupp.single_apply]
    split_ifs <;> decide
  have hterm := Finset.sum_eq_zero_iff.1 h σ (Finsupp.mem_support_iff.2 hcoeff)
  exact (mul_ne_zero (Nat.cast_ne_zero.2 (Int.natAbs_ne_zero.2 hcoeff)) hσ) hterm

end TauCeti.TopCat
