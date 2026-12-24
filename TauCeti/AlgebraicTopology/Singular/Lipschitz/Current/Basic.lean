/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Lipschitz.Affine
public import TauCeti.AlgebraicTopology.Singular.Lipschitz.ManifoldChartCurrent.Riemannian
import TauCeti.AlgebraicTopology.Singular.Lipschitz.ManifoldChartCurrent.Subdivision
import TauCeti.AlgebraicTopology.Singular.Subdivision.Small.Basic

/-!
# Currents of Lipschitz simplices and chains in a Riemannian manifold

A Lipschitz simplex `σ` contained in a preferred chart has a current, computed in that chart
(`TauCeti.TopCat.simplexChartCurrent`). For an arbitrary Lipschitz simplex of a smooth Riemannian
manifold without boundary, a sufficiently fine iterated barycentric subdivision has every piece in
a preferred chart, and the signed sum of the currents of the pieces does not change under further
subdivision. Its eventual value is the current `[σ]` of the simplex. Extending linearly gives
the current `[α] = ∑ₖ cₖ [σₖ]` of an integral Lipschitz chain `α = ∑ₖ cₖ σₖ`.

The value does not depend on the choices: whenever all pieces of some iterated subdivision of `σ`
lie in preferred charts, `[σ]` is the signed sum of the currents of the pieces in any such charts
(`TauCeti.TopCat.lipschitzSimplexCurrent_eq_sum_simplexChartCurrent`).

## Main definitions

* `TauCeti.TopCat.lipschitzSimplexCurrent`: the current of a Lipschitz simplex.
* `TauCeti.TopCat.lipschitzAffineChainCurrent`: for a Lipschitz simplex `σ` with parameter
  simplex `Δᵐ`, the current of the affine chains of `Δᵐ` pushed forward along `σ`.
* `TauCeti.TopCat.lipschitzSingularChainCurrent`: the current of an integral Lipschitz chain.

## Main results

* `TauCeti.TopCat.lipschitzSimplexCurrent_eq_simplexChartCurrent`: in a preferred chart
  containing the simplex, the current is the chart current.
* `TauCeti.TopCat.lipschitzAffineChainCurrent_subdivision` and
  `TauCeti.TopCat.lipschitzSimplexCurrent_eq_sum_vertex`: currents are unchanged by barycentric
  subdivision.
* `TauCeti.TopCat.lipschitzSimplexCurrent_lipschitzSimplexCompAffine_perm`: permuting the vertices
  of a simplex multiplies its current by the sign of the permutation.
* `TauCeti.TopCat.lipschitzSingularChainCurrent_add_perm_eq_zero`: the current of the sum of a
  simplex and an odd permutation of it vanishes.
* `TauCeti.TopCat.eventually_forall_mem_support_subdivision_iterate_range_subset`: all pieces of
  all sufficiently fine subdivisions lie in preferred charts.
* `TauCeti.TopCat.lipschitzSimplexCurrent_eq_sum_simplexChartCurrent`: independence of the
  subdivision level and of the charts containing the pieces.

## References

* C. Riedweg and D. Schäppi, *Singular (Lipschitz) homology and homology of integral currents*,
  arXiv:0902.3831 (the map from Lipschitz chains to integral currents).
-/

public section

noncomputable section

open Bundle CategoryTheory Convexity Filter Finsupp Manifold Set
open scoped Bundle ContDiff Manifold Simplicial Topology

namespace TauCeti.TopCat

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [PseudoEMetricSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun q : M ↦ TangentSpace I q)] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q)]
  {m n k : ℕ}

local notation "V[" k ", " m "]" => (Fin (k + 1) → StdSimplex ℝ (Fin (m + 1)))

/-! ### Signed sums of chart currents -/

/-- The chart current of a simplex contained in some preferred chart, and zero otherwise. -/
private def chartCurrent (σ : (lipschitzSingularSubcomplex M).obj (.op ⦋n⦌)) : Current I M n := by
  classical
  exact if h : ∃ x : M, range (simplexOnFull σ) ⊆ (extChartAt I x).source then
    simplexChartCurrent (I := I) σ h.choose h.choose_spec else 0

private theorem chartCurrent_eq {σ : (lipschitzSingularSubcomplex M).obj (.op ⦋n⦌)} {x : M}
    (hx : range (simplexOnFull σ) ⊆ (extChartAt I x).source) :
    chartCurrent (I := I) σ = simplexChartCurrent (I := I) σ x hx := by
  have h : ∃ x : M, range (simplexOnFull σ) ⊆ (extChartAt I x).source := ⟨x, hx⟩
  rw [chartCurrent, dite_eq_left h]
  exact simplexChartCurrent_eq_of_riemannian_overlap h.choose_spec hx

/-- The signed sum of the chart currents of the pieces of an affine chain. -/
private def affineChartCurrent (σ : (lipschitzSingularSubcomplex M).obj (.op ⦋m⦌)) (n : ℕ) :
    (V[n, m] →₀ ℤ) →ₗ[ℤ] Current I M n :=
  linearCombination ℤ fun v ↦ chartCurrent (I := I) (lipschitzSimplexCompAffine σ v)

private theorem affineChartCurrent_subdivision
    (σ : (lipschitzSingularSubcomplex M).obj (.op ⦋m⦌)) (c : V[n, m] →₀ ℤ)
    (hc : ∀ v ∈ c.support, ∃ x : M,
      range (simplexOnFull (lipschitzSimplexCompAffine σ v)) ⊆ (extChartAt I x).source) :
    affineChartCurrent (I := I) σ n (AffineChain.subdivision _ n c) =
      affineChartCurrent (I := I) σ n c := by
  have hsingle : ∀ v ∈ c.support,
      affineChartCurrent (I := I) σ n (AffineChain.subdivision _ n (single v (c v))) =
        affineChartCurrent (I := I) σ n (single v (c v)) := by
    intro v hv
    obtain ⟨x, hx⟩ := hc v hv
    obtain ⟨K, hK⟩ := exists_lipschitzOnWith_simplexInChart_of_riemannian hx
    rw [AffineChain.subdivision_single, map_sum]
    simp only [affineChartCurrent, linearCombination_single]
    rw [chartCurrent_eq hx, simplexChartCurrent_subdivision hx hK, Finset.smul_sum]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    rw [← lipschitzSimplexCompAffine_lipschitzSimplexCompAffine, chartCurrent_eq
      ((range_simplexOnFull_lipschitzSimplexCompAffine_subset _ _).trans hx)]
    simp only [← Int.cast_smul_eq_zsmul ℝ, Int.cast_mul, mul_smul]
  conv_lhs => rw [← Finsupp.sum_single c, Finsupp.sum, map_sum, map_sum]
  conv_rhs => rw [← Finsupp.sum_single c, Finsupp.sum, map_sum]
  exact Finset.sum_congr rfl hsingle

omit [RiemannianBundle (fun q : M ↦ TangentSpace I q)] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q)] in
private theorem affineChartCurrent_map
    (σ : (lipschitzSingularSubcomplex M).obj (.op ⦋m⦌)) (v : V[k, m]) (c : V[n, k] →₀ ℤ) :
    affineChartCurrent (I := I) σ n (AffineChain.map (StdSimplex.affineMapMk v) n c) =
      affineChartCurrent (I := I) (lipschitzSimplexCompAffine σ v) n c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add, hc, hd]
  | single w a =>
    simp only [AffineChain.map_single, affineChartCurrent, linearCombination_single,
      lipschitzSimplexCompAffine_lipschitzSimplexCompAffine]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun q : M ↦ TangentSpace I q)] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q)] in
variable (I) in
/-- **Every sufficiently fine subdivision is subordinate to the charts.** For a Lipschitz simplex
`σ` with parameter simplex `Δᵐ`, all pieces of the sufficiently fine iterated barycentric
subdivisions of an affine chain of `Δᵐ` are carried by `σ` into preferred charts. The level does
not depend on the chain. -/
theorem eventually_forall_mem_support_subdivision_iterate_range_subset
    (σ : (lipschitzSingularSubcomplex M).obj (.op ⦋m⦌)) (n : ℕ) :
    ∀ᶠ q in atTop, ∀ c : V[n, m] →₀ ℤ, ∀ v ∈ ((AffineChain.subdivision _ n)^[q] c).support,
      ∃ x : M,
        range (simplexOnFull (lipschitzSimplexCompAffine σ v)) ⊆ (extChartAt I x).source := by
  obtain ⟨N, hN⟩ := ContinuousMap.exists_forall_mem_support_subdivision_iterate_range_subset
    ((_root_.TopCat.of M).toSSetObjEquiv (.op ⦋m⦌) σ.val)
    (fun x : M ↦ isOpen_extChartAt_source (I := I) x)
    (iUnion_eq_univ_iff.2 fun x ↦ ⟨x, mem_extChartAt_source x⟩) n
  filter_upwards [eventually_ge_atTop N] with q hq c v hv
  obtain ⟨x, hx⟩ := hN q hq c v hv
  refine ⟨x, ?_⟩
  rintro _ ⟨t, rfl⟩
  rw [simplexOnFull_apply, toSSetObjEquiv_lipschitzSimplexCompAffine]
  exact hx (mem_range_self _)

private theorem exists_eventually_affineChartCurrent_eq
    (σ : (lipschitzSingularSubcomplex M).obj (.op ⦋n⦌)) :
    ∃ T : Current I M n, ∀ᶠ q in atTop, affineChartCurrent (I := I) σ n
      ((AffineChain.subdivision _ n)^[q] (AffineChain.simplex n)) = T := by
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (eventually_forall_mem_support_subdivision_iterate_range_subset I σ n)
  refine ⟨affineChartCurrent (I := I) σ n
    ((AffineChain.subdivision _ n)^[N] (AffineChain.simplex n)),
    eventually_atTop.2 ⟨N, fun q hq ↦ ?_⟩⟩
  induction q, hq using Nat.le_induction with
  | base => rfl
  | succ q hq ih =>
    rw [Function.iterate_succ_apply', affineChartCurrent_subdivision σ _ (hN q hq _), ih]

/-! ### The current of a simplex -/

/-- The current `[σ]` of a Lipschitz simplex in a smooth Riemannian manifold without boundary: the
eventual value of the signed sums of the chart currents of the pieces of the iterated barycentric
subdivisions of `σ`.
By `TauCeti.TopCat.lipschitzSimplexCurrent_eq_sum_simplexChartCurrent` it is computed by any
subdivision with all pieces in preferred charts, and any choice of these charts. -/
def lipschitzSimplexCurrent (σ : (lipschitzSingularSubcomplex M).obj (.op ⦋n⦌)) : Current I M n :=
  (exists_eventually_affineChartCurrent_eq (I := I) σ).choose

private theorem eventually_affineChartCurrent_eq_lipschitzSimplexCurrent
    (σ : (lipschitzSingularSubcomplex M).obj (.op ⦋n⦌)) :
    ∀ᶠ q in atTop, affineChartCurrent (I := I) σ n
      ((AffineChain.subdivision _ n)^[q] (AffineChain.simplex n)) =
        lipschitzSimplexCurrent (I := I) σ :=
  (exists_eventually_affineChartCurrent_eq (I := I) σ).choose_spec

/-- The current of an affine chain of the parameter simplex `Δᵐ` pushed forward along a Lipschitz
simplex `σ`: the affine simplex with vertices `v` is sent to the current of `σ` restricted to
it. -/
def lipschitzAffineChainCurrent (σ : (lipschitzSingularSubcomplex M).obj (.op ⦋m⦌)) (n : ℕ) :
    (V[n, m] →₀ ℤ) →ₗ[ℤ] Current I M n :=
  linearCombination ℤ fun v ↦ lipschitzSimplexCurrent (I := I) (lipschitzSimplexCompAffine σ v)

/-- The current of an affine chain is the sum of the currents of its pieces with their
coefficients. -/
theorem lipschitzAffineChainCurrent_apply
    (σ : (lipschitzSingularSubcomplex M).obj (.op ⦋m⦌)) (c : V[n, m] →₀ ℤ) :
    lipschitzAffineChainCurrent (I := I) σ n c =
      c.sum fun v a ↦ a • lipschitzSimplexCurrent (I := I) (lipschitzSimplexCompAffine σ v) :=
  linearCombination_apply _ _

@[simp]
theorem lipschitzAffineChainCurrent_single
    (σ : (lipschitzSingularSubcomplex M).obj (.op ⦋m⦌)) (v : V[n, m]) (a : ℤ) :
    lipschitzAffineChainCurrent (I := I) σ n (single v a) =
      a • lipschitzSimplexCurrent (I := I) (lipschitzSimplexCompAffine σ v) :=
  linearCombination_single _ _ _

/-- The current of the standard simplex, pushed forward along `σ`, is the current of `σ`. -/
@[simp]
theorem lipschitzAffineChainCurrent_simplex
    (σ : (lipschitzSingularSubcomplex M).obj (.op ⦋n⦌)) :
    lipschitzAffineChainCurrent (I := I) σ n (AffineChain.simplex n) =
      lipschitzSimplexCurrent (I := I) σ := by
  rw [AffineChain.simplex_def, lipschitzAffineChainCurrent_single, one_smul,
    lipschitzSimplexCompAffine_single]

private theorem eventually_affineChartCurrent_eq
    (σ : (lipschitzSingularSubcomplex M).obj (.op ⦋m⦌)) (c : V[n, m] →₀ ℤ) :
    ∀ᶠ q in atTop, affineChartCurrent (I := I) σ n ((AffineChain.subdivision _ n)^[q] c) =
      lipschitzAffineChainCurrent (I := I) σ n c := by
  -- As a power of a linear map, the iterate is itself linear, so `map_add` and `map_smul` apply.
  simp only [← pow_apply_eq_iterate]
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd =>
    filter_upwards [hc, hd] with q hc hd
    simp only [map_add, hc, hd]
  | single v a =>
    filter_upwards [eventually_affineChartCurrent_eq_lipschitzSimplexCurrent (I := I)
      (lipschitzSimplexCompAffine σ v)] with q hq
    have hmap : Function.Semiconj (AffineChain.map (StdSimplex.affineMapMk (R := ℝ) v) n)
        (AffineChain.subdivision _ n) (AffineChain.subdivision _ n) :=
      fun c ↦ AffineChain.map_subdivision _ c
    -- The subdivisions of the affine simplex `v` are the images of those of the standard simplex.
    have hiter : (AffineChain.subdivision _ n)^[q] (single v 1) =
        AffineChain.map (StdSimplex.affineMapMk (R := ℝ) v) n
          ((AffineChain.subdivision _ n)^[q] (AffineChain.simplex n)) := by
      rw [hmap.iterate_right q, AffineChain.map_affineMapMk_simplex]
    have heval : affineChartCurrent (I := I) σ n ((AffineChain.subdivision _ n)^[q] (single v 1)) =
        lipschitzSimplexCurrent (I := I) (lipschitzSimplexCompAffine σ v) := by
      rw [hiter, affineChartCurrent_map, hq]
    rw [← smul_single_one, map_smul, map_smul, map_smul, pow_apply_eq_iterate, heval,
      lipschitzAffineChainCurrent_single, one_smul]

/-- **Subdivision invariance.** Barycentric subdivision of an affine chain does not change its
current. -/
@[simp]
theorem lipschitzAffineChainCurrent_subdivision
    (σ : (lipschitzSingularSubcomplex M).obj (.op ⦋m⦌)) (c : V[n, m] →₀ ℤ) :
    lipschitzAffineChainCurrent (I := I) σ n (AffineChain.subdivision _ n c) =
      lipschitzAffineChainCurrent (I := I) σ n c := by
  obtain ⟨q, hq, hq'⟩ := ((eventually_affineChartCurrent_eq (I := I) σ
    (AffineChain.subdivision _ n c)).and
      ((tendsto_add_atTop_nat 1).eventually (eventually_affineChartCurrent_eq (I := I) σ c))).exists
  rw [← hq, ← hq', Function.iterate_succ_apply]

/-- Iterated barycentric subdivision of an affine chain does not change its current. -/
@[simp]
theorem lipschitzAffineChainCurrent_subdivision_iterate
    (σ : (lipschitzSingularSubcomplex M).obj (.op ⦋m⦌)) (q : ℕ) (c : V[n, m] →₀ ℤ) :
    lipschitzAffineChainCurrent (I := I) σ n ((AffineChain.subdivision _ n)^[q] c) =
      lipschitzAffineChainCurrent (I := I) σ n c := by
  induction q with
  | zero => rfl
  | succ q ih => rw [Function.iterate_succ_apply', lipschitzAffineChainCurrent_subdivision, ih]

/-- The current of a Lipschitz simplex is the signed sum of the currents of the pieces of its
barycentric subdivision. -/
theorem lipschitzSimplexCurrent_eq_sum_vertex
    (σ : (lipschitzSingularSubcomplex M).obj (.op ⦋n⦌)) :
    lipschitzSimplexCurrent (I := I) σ =
      ∑ ρ : Equiv.Perm (Fin (n + 1)), (Equiv.Perm.sign ρ : ℤ) • lipschitzSimplexCurrent (I := I)
        (lipschitzSimplexCompAffine σ (BarycentricSubdivision.vertex ρ)) := by
  have hid : ⇑(StdSimplex.affineMapMk (R := ℝ)
      (StdSimplex.single : Fin (n + 1) → StdSimplex ℝ (Fin (n + 1)))) = id := by
    funext t
    simp [StdSimplex.affineMapMk_apply]
  rw [← lipschitzAffineChainCurrent_simplex, ← lipschitzAffineChainCurrent_subdivision,
    AffineChain.simplex_def, AffineChain.subdivision_single, map_sum]
  simp only [lipschitzAffineChainCurrent_single, one_mul, hid, Function.id_comp]

/-- Permuting the vertices of the parameter simplex multiplies the current of a Lipschitz simplex
by the sign of the permutation. -/
theorem lipschitzSimplexCurrent_lipschitzSimplexCompAffine_perm
    (σ : (lipschitzSingularSubcomplex M).obj (.op ⦋n⦌)) (τ : Equiv.Perm (Fin (n + 1))) :
    lipschitzSimplexCurrent (I := I) (lipschitzSimplexCompAffine σ (StdSimplex.single ∘ τ)) =
      (Equiv.Perm.sign τ : ℤ) • lipschitzSimplexCurrent (I := I) σ := by
  have hvertex (ρ : Equiv.Perm (Fin (n + 1))) :
      ⇑(StdSimplex.affineMapMk (R := ℝ) (StdSimplex.single ∘ τ :
        Fin (n + 1) → StdSimplex ℝ (Fin (n + 1)))) ∘ BarycentricSubdivision.vertex ρ =
          BarycentricSubdivision.vertex (τ * ρ) := by
    have hmap : StdSimplex.affineMapMk (R := ℝ) (StdSimplex.single ∘ τ :
        Fin (n + 1) → StdSimplex ℝ (Fin (n + 1))) = StdSimplex.affineMap τ :=
      StdSimplex.affineMap_ext fun j ↦ by simp
    funext k
    rw [hmap, Function.comp_apply, StdSimplex.coe_affineMap, BarycentricSubdivision.vertex_mul]
  rw [lipschitzSimplexCurrent_eq_sum_vertex (lipschitzSimplexCompAffine σ _),
    lipschitzSimplexCurrent_eq_sum_vertex σ, Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun ρ ↦ ?_
  rw [lipschitzSimplexCompAffine_lipschitzSimplexCompAffine, hvertex, smul_smul,
    Equiv.coe_mulLeft, Equiv.Perm.sign_mul, Units.val_mul, ← mul_assoc, Int.units_coe_mul_self,
    one_mul]

/-- If a Lipschitz simplex lies in a preferred chart, its current is the one computed in that
chart. -/
theorem lipschitzSimplexCurrent_eq_simplexChartCurrent
    {σ : (lipschitzSingularSubcomplex M).obj (.op ⦋n⦌)} {x : M}
    (hx : range (simplexOnFull σ) ⊆ (extChartAt I x).source) :
    lipschitzSimplexCurrent (I := I) σ = simplexChartCurrent (I := I) σ x hx := by
  have hall (q : ℕ) : affineChartCurrent (I := I) σ n
      ((AffineChain.subdivision _ n)^[q] (AffineChain.simplex n)) =
        simplexChartCurrent (I := I) σ x hx := by
    induction q with
    | zero =>
      rw [Function.iterate_zero_apply, AffineChain.simplex_def, affineChartCurrent,
        linearCombination_single, one_smul, lipschitzSimplexCompAffine_single, chartCurrent_eq hx]
    | succ q ih =>
      rw [Function.iterate_succ_apply', affineChartCurrent_subdivision σ _ fun v _ ↦
        ⟨x, (range_simplexOnFull_lipschitzSimplexCompAffine_subset σ v).trans hx⟩, ih]
  obtain ⟨q, hq⟩ := (eventually_affineChartCurrent_eq (I := I) σ (AffineChain.simplex n)).exists
  rw [← lipschitzAffineChainCurrent_simplex, ← hq, hall]

/-- **Independence of the subdivision and of the charts.** At any level `q` of iterated
barycentric subdivision at which every piece of `σ` lies in a preferred chart, the current of `σ`
is the signed sum of the currents of the pieces computed in these charts. By
`TauCeti.TopCat.eventually_forall_mem_support_subdivision_iterate_range_subset` all large `q` are
of this kind. -/
theorem lipschitzSimplexCurrent_eq_sum_simplexChartCurrent
    (σ : (lipschitzSingularSubcomplex M).obj (.op ⦋n⦌)) (q : ℕ)
    (x : ((AffineChain.subdivision _ n)^[q] (AffineChain.simplex n)).support → M)
    (hx : ∀ v, range (simplexOnFull (lipschitzSimplexCompAffine σ v.val)) ⊆
      (extChartAt I (x v)).source) :
    lipschitzSimplexCurrent (I := I) σ =
      ∑ v, (AffineChain.subdivision _ n)^[q] (AffineChain.simplex n) v.val •
        simplexChartCurrent (I := I) (lipschitzSimplexCompAffine σ v.val) (x v) (hx v) := by
  rw [← lipschitzAffineChainCurrent_simplex, ← lipschitzAffineChainCurrent_subdivision_iterate σ q,
    lipschitzAffineChainCurrent_apply, Finsupp.sum, ← Finset.sum_coe_sort]
  exact Finset.sum_congr rfl fun v _ ↦
    congrArg _ (lipschitzSimplexCurrent_eq_simplexChartCurrent (hx v))

/-! ### The current of a chain -/

/-- The current `[α] = ∑ₖ cₖ [σₖ]` of an integral Lipschitz chain `α = ∑ₖ cₖ σₖ` in a smooth
Riemannian manifold without boundary. -/
def lipschitzSingularChainCurrent (n : ℕ) :
    (lipschitzSingularChainComplex M).X n →ₗ[ℤ] Current I M n :=
  (linearCombination ℤ (lipschitzSimplexCurrent (I := I))).comp
    lipschitzSingularChainCoefficients.toLinearMap

/-- The current of a Lipschitz chain is the sum of the currents of its simplices with their
coefficients. -/
theorem lipschitzSingularChainCurrent_apply (c : (lipschitzSingularChainComplex M).X n) :
    lipschitzSingularChainCurrent (I := I) n c =
      (lipschitzSingularChainCoefficients c).sum fun σ a ↦
        a • lipschitzSimplexCurrent (I := I) σ := by
  rw [lipschitzSingularChainCurrent, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    linearCombination_apply]

/-- The current of a generator with an integer coefficient is that multiple of the current of the
simplex. -/
@[simp]
theorem lipschitzSingularChainCurrent_ι
    (σ : (lipschitzSingularSubcomplex M).obj (.op ⦋n⦌)) (a : ℤ) :
    lipschitzSingularChainCurrent (I := I) n
      ((lipschitzSingularSubcomplex M).toSSet.ιChainComplex
        (R := ModuleCat.of ℤ (ULift ℤ)) σ (ULift.up a)) =
      a • lipschitzSimplexCurrent (I := I) σ := by
  rw [lipschitzSingularChainCurrent, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    lipschitzSingularChainCoefficients_ι, linearCombination_single]

/-- A Lipschitz simplex and an odd permutation of it are two sheets with opposite orientations:
the current of their sum vanishes. -/
theorem lipschitzSingularChainCurrent_add_perm_eq_zero
    (σ : (lipschitzSingularSubcomplex M).obj (.op ⦋n⦌)) {τ : Equiv.Perm (Fin (n + 1))}
    (hτ : Equiv.Perm.sign τ = -1) :
    lipschitzSingularChainCurrent (I := I) n
      (lipschitzSingularChainCoefficients.symm
        (single σ 1 + single (lipschitzSimplexCompAffine σ (StdSimplex.single ∘ τ)) 1)) = 0 := by
  rw [lipschitzSingularChainCurrent_apply, LinearEquiv.apply_symm_apply,
    Finsupp.sum_add_index' (by simp) (by simp [add_smul]), Finsupp.sum_single_index (by simp),
    Finsupp.sum_single_index (by simp), lipschitzSimplexCurrent_lipschitzSimplexCompAffine_perm,
    hτ]
  simp

end TauCeti.TopCat
