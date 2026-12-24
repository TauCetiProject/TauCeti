/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Lipschitz.Current.Basic
public import TauCeti.Geometry.Manifold.Current.Boundary
import TauCeti.AlgebraicTopology.Singular.Lipschitz.ManifoldChartCurrent.Boundary

/-!
# Boundary of the current of a Lipschitz chain

The current `[α]` of an integral Lipschitz chain in a Riemannian manifold satisfies
`∂[α] = [∂α]`: evaluation in currents is a chain map from the Lipschitz singular chain complex to
the complex of currents.

For a simplex contained in a preferred chart this is the Euclidean face formula read in the
chart. The general case follows because both sides are unchanged by barycentric subdivision,
which commutes with the boundary of affine chains, and a fine subdivision has all pieces in
preferred charts.

## Main results

* `TauCeti.TopCat.boundaryCLM_lipschitzAffineChainCurrent`: the boundary formula for affine
  chains of the parameter simplex pushed forward along a Lipschitz simplex.
* `TauCeti.TopCat.boundaryCLM_lipschitzSimplexCurrent`: `∂[σ] = ∑ᵢ (-1)ⁱ [σ ∘ δᵢ]`.
* `TauCeti.TopCat.boundaryCLM_lipschitzSingularChainCurrent`: `∂[α] = [∂α]`.
* `TauCeti.TopCat.lipschitzSingularChainCurrentChainMap`: evaluation in currents as a morphism of
  chain complexes of abelian groups.

## References

* C. Riedweg and D. Schäppi, *Singular (Lipschitz) homology and homology of integral currents*,
  arXiv:0902.3831 (the chain map from Lipschitz chains to integral currents).
-/

public section

noncomputable section

open Bundle CategoryTheory Convexity Filter Finsupp Manifold Set
open scoped Bundle ContDiff Manifold Simplicial Topology

universe u

namespace TauCeti.TopCat

section Boundary

variable {E H : Type*} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [PseudoEMetricSpace M] [T2Space M] [LindelofSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun q : M ↦ TangentSpace I q)] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q)]
  {m n : ℕ}

local notation "V[" k ", " m "]" => (Fin (k + 1) → StdSimplex ℝ (Fin (m + 1)))

private theorem boundaryCLM_lipschitzSimplexCurrent_of_range_subset
    {σ : (lipschitzSingularSubcomplex M).obj (.op ⦋n + 1⦌)} {x : M}
    (hx : range (simplexOnFull σ) ⊆ (extChartAt I x).source) :
    Current.boundaryCLM (lipschitzSimplexCurrent (I := I) σ) =
      ∑ i : Fin (n + 2), (-1 : ℝ) ^ (i : ℕ) •
        lipschitzSimplexCurrent (I := I) ((lipschitzSingularSubcomplex M).toSSet.δ i σ) := by
  rw [lipschitzSimplexCurrent_eq_simplexChartCurrent hx,
    boundaryCLM_simplexChartCurrent_of_riemannian hx]
  exact Finset.sum_congr rfl fun i _ ↦ congrArg _
    (lipschitzSimplexCurrent_eq_simplexChartCurrent
      ((range_simplexOnFull_δ_subset σ i).trans hx)).symm

private theorem boundaryCLM_lipschitzAffineChainCurrent_of_range_subset
    (σ : (lipschitzSingularSubcomplex M).obj (.op ⦋m⦌)) (c : V[n + 1, m] →₀ ℤ)
    (hc : ∀ v ∈ c.support, ∃ x : M,
      range (simplexOnFull (lipschitzSimplexCompAffine σ v)) ⊆ (extChartAt I x).source) :
    Current.boundaryCLM (lipschitzAffineChainCurrent (I := I) σ (n + 1) c) =
      lipschitzAffineChainCurrent (I := I) σ n (AffineChain.boundary _ n c) := by
  have hsingle : ∀ v ∈ c.support,
      Current.boundaryCLM (lipschitzAffineChainCurrent (I := I) σ (n + 1) (single v (c v))) =
        lipschitzAffineChainCurrent (I := I) σ n (AffineChain.boundary _ n (single v (c v))) := by
    intro v hv
    obtain ⟨x, hx⟩ := hc v hv
    rw [AffineChain.boundary_single, map_sum]
    simp only [lipschitzAffineChainCurrent_single, map_zsmul]
    rw [boundaryCLM_lipschitzSimplexCurrent_of_range_subset hx, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [δ_lipschitzSimplexCompAffine]
    simp only [← Int.cast_smul_eq_zsmul ℝ, Int.cast_mul, Int.cast_pow, Int.cast_neg,
      Int.cast_one, mul_smul]
  conv_lhs => rw [← Finsupp.sum_single c, Finsupp.sum, map_sum, map_sum]
  conv_rhs => rw [← Finsupp.sum_single c, Finsupp.sum, map_sum, map_sum]
  exact Finset.sum_congr rfl hsingle

/-- The boundary of the current of an affine chain of the parameter simplex, pushed forward along
a Lipschitz simplex, is the current of the boundary of the affine chain. -/
theorem boundaryCLM_lipschitzAffineChainCurrent
    (σ : (lipschitzSingularSubcomplex M).obj (.op ⦋m⦌)) (c : V[n + 1, m] →₀ ℤ) :
    Current.boundaryCLM (lipschitzAffineChainCurrent (I := I) σ (n + 1) c) =
      lipschitzAffineChainCurrent (I := I) σ n (AffineChain.boundary _ n c) := by
  obtain ⟨q, hq⟩ :=
    (eventually_forall_mem_support_subdivision_iterate_range_subset I σ (n + 1)).exists
  have h : Function.Semiconj (AffineChain.boundary (StdSimplex ℝ (Fin (m + 1))) n)
      (AffineChain.subdivision _ (n + 1)) (AffineChain.subdivision _ n) :=
    fun d ↦ DFunLike.congr_fun (AffineChain.boundary_subdivision n) d
  rw [← lipschitzAffineChainCurrent_subdivision_iterate σ q c,
    boundaryCLM_lipschitzAffineChainCurrent_of_range_subset σ _ (hq c), h.iterate_right q c,
    lipschitzAffineChainCurrent_subdivision_iterate]

/-- The boundary of the current of a Lipschitz simplex in a Riemannian manifold is the
alternating sum of the currents of its faces. -/
theorem boundaryCLM_lipschitzSimplexCurrent
    (σ : (lipschitzSingularSubcomplex M).obj (.op ⦋n + 1⦌)) :
    Current.boundaryCLM (lipschitzSimplexCurrent (I := I) σ) =
      ∑ i : Fin (n + 2), (-1 : ℝ) ^ (i : ℕ) •
        lipschitzSimplexCurrent (I := I) ((lipschitzSingularSubcomplex M).toSSet.δ i σ) := by
  rw [← lipschitzAffineChainCurrent_simplex, boundaryCLM_lipschitzAffineChainCurrent,
    AffineChain.simplex_def, AffineChain.boundary_single, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lipschitzAffineChainCurrent_single, ← δ_lipschitzSimplexCompAffine,
    lipschitzSimplexCompAffine_single, one_mul, ← Int.cast_smul_eq_zsmul ℝ]
  norm_cast

/-- **The current of a Lipschitz chain is compatible with boundaries**: `∂[α] = [∂α]`. -/
theorem boundaryCLM_lipschitzSingularChainCurrent
    (c : (lipschitzSingularChainComplex M).X (n + 1)) :
    Current.boundaryCLM (lipschitzSingularChainCurrent (I := I) (n + 1) c) =
      lipschitzSingularChainCurrent (I := I) n
        ((lipschitzSingularChainComplex M).d (n + 1) n c) := by
  rw [← lipschitzSingularChainCoefficients.symm_apply_apply c]
  induction (lipschitzSingularChainCoefficients c) using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single σ a =>
    let X := (lipschitzSingularSubcomplex M).toSSet
    let R := ModuleCat.of ℤ (ULift.{u} ℤ)
    have hd : (lipschitzSingularChainComplex M).d (n + 1) n
        (X.ιChainComplex (R := R) σ (ULift.up a)) =
        ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
          X.ιChainComplex (R := R) (X.δ i σ) (ULift.up a) := by
      have h := ConcreteCategory.congr_hom (X.ιChainComplex_d (R := R) σ) (ULift.up a)
      rw [ConcreteCategory.comp_apply] at h
      refine h.trans ?_
      -- Evaluate the sum of module homomorphisms at the coefficient.
      change (∑ i : Fin (n + 2),
        (-1 : ℤ) ^ (i : ℕ) • X.ιChainComplex (R := R) (X.δ i σ)).hom (ULift.up a) = _
      rw [ModuleCat.hom_sum, LinearMap.sum_apply]
      -- The scalar action on module homomorphisms is pointwise.
      simp only [ModuleCat.hom_zsmul]
      rfl
    rw [lipschitzSingularChainCoefficients_symm_single, hd, map_sum,
      lipschitzSingularChainCurrent_ι, map_zsmul, boundaryCLM_lipschitzSimplexCurrent,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_zsmul, lipschitzSingularChainCurrent_ι, smul_comm,
      ← Int.cast_smul_eq_zsmul ℝ ((-1 : ℤ) ^ (i : ℕ))]
    norm_cast

end Boundary

section ChainMap

variable {E : Type u} {H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u}
  [PseudoEMetricSpace M] [T2Space M] [LindelofSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun q : M ↦ TangentSpace I q)] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q)]
  {n : ℕ}

variable (I M) in
/-- Evaluation of integral Lipschitz chains in currents, as a morphism of chain complexes of
abelian groups from the Lipschitz singular chain complex to the complex of currents. -/
def lipschitzSingularChainCurrentChainMap :
    ((forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat.{u}).mapHomologicalComplex
      (ComplexShape.down ℕ)).obj (lipschitzSingularChainComplex M) ⟶
    ((forget₂ (ModuleCat.{u} ℝ) AddCommGrpCat.{u}).mapHomologicalComplex
      (ComplexShape.down ℕ)).obj (Current.chainComplex I M) where
  f k := AddCommGrpCat.ofHom (lipschitzSingularChainCurrent (I := I) k).toAddMonoidHom
  comm' i j hij := by
    obtain rfl : j + 1 = i := hij
    apply ConcreteCategory.hom_ext
    intro c
    -- The forgetful functors keep the underlying functions of the differentials.
    change ((Current.chainComplex I M).d (j + 1) j).hom
      (lipschitzSingularChainCurrent (I := I) (j + 1) c) =
      lipschitzSingularChainCurrent (I := I) j ((lipschitzSingularChainComplex M).d (j + 1) j c)
    rw [Current.chainComplex_d_apply]
    exact boundaryCLM_lipschitzSingularChainCurrent c

/-- In each degree the chain map to currents is the evaluation of Lipschitz chains. -/
theorem lipschitzSingularChainCurrentChainMap_f_apply
    (c : (lipschitzSingularChainComplex M).X n) :
    (lipschitzSingularChainCurrentChainMap I M).f n c =
      lipschitzSingularChainCurrent (I := I) n c :=
  (rfl)

end ChainMap

end TauCeti.TopCat
