/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Count
public import TauCeti.MeasureTheory.Function.Lp.Norm
public import TauCeti.MeasureTheory.Function.Lp.Operator.TensorExtension.Basic
import Mathlib.Topology.Instances.RealVectorSpace
import TauCeti.Algebra.Order.Group.DimensionGroup.Basic
import TauCeti.MeasureTheory.Function.L1Space.TensorExtension
import TauCeti.MeasureTheory.Function.Lp.Indicator
import TauCeti.MeasureTheory.Function.Lp.Linfty.Approximation
import TauCeti.MeasureTheory.Function.Lp.Order

/-!
# Positive majorants and the lattice modulus of an operator between Lebesgue spaces

Let `T : Lᵖ(μ) → L^q(ν)` be a bounded operator between scalar Lebesgue spaces over `𝕜 = ℝ` or `ℂ`.
A **positive majorant** of `T` is a positive real operator `D : Lᵖ(μ; ℝ) → L^q(ν; ℝ)` with
`|T φ| ≤ D |φ|` almost everywhere for every `φ`. This file shows that, for `1 ≤ p, q < ∞`, the
operators with a positive majorant are exactly those with a tensor extension to every Banach
space, and that it is enough to extend to `ℓ¹ = L¹(ℕ, count)`.

## The lattice modulus

For `q < ∞`, an operator with a positive majorant has a least one, its **lattice modulus** `|T|`
(`ContinuousLinearMap.latticeModulus`). It is given by the Riesz–Kantorovich formula: for `v ≥ 0`,
`|T| v` is the least upper bound in `L^q` of the sums `∑ⱼ |T uⱼ|` over the finite decompositions
`v = ∑ⱼ uⱼ` into nonnegative parts. This least upper bound exists because nonempty directed
families of nonnegative classes with bounded norms in `L^q`, `q < ∞`, have one
(`MeasureTheory.Lp.exists_isLUB_mem_closure_of_directedOn`).

For `p = q = 2` this is in general different from the modulus `(T† T)^(1/2)` of an operator between
Hilbert spaces, which is `ContinuousLinearMap.modulus`.

## Main definitions

* `ContinuousLinearMap.HasPositiveMajorant`: the operator has a positive majorant.
* `ContinuousLinearMap.latticeModulus`: the least positive majorant if there is one, and zero
  otherwise.

## Main statements

* `ContinuousLinearMap.ae_norm_apply_le_of_forall_nonneg`: a real operator is a majorant of `T` as
  soon as `|T v| ≤ D v` for the nonnegative real functions `v`.
* `ContinuousLinearMap.latticeModulus_apply_le`: the lattice modulus is below every majorant on the
  nonnegative functions.
* `ContinuousLinearMap.HasPositiveMajorant.ae_norm_apply_le_latticeModulus`: if `q < ∞` and `T` has
  a positive majorant, then the lattice modulus is itself a majorant, hence the least one.
* `ContinuousLinearMap.HasPositiveMajorant.isLUB_latticeModulus_apply`: the Riesz–Kantorovich
  formula, if `q < ∞` and `T` has a positive majorant.
* `ContinuousLinearMap.hasTensorExtension_lp_one_count_iff` and
  `ContinuousLinearMap.forall_hasTensorExtension_iff`: for `1 ≤ p, q < ∞`, having a positive
  majorant is equivalent to having a tensor extension to `ℓ¹`, and to having one to every Banach
  space.
* `ContinuousLinearMap.norm_latticeModulus`: `‖|T|‖ = ‖T_{ℓ¹}‖` for `1 ≤ p, q < ∞`, where both
  sides are zero if `T` has no extension to `ℓ¹`. If `T` has a positive majorant, this is the
  largest norm of an extension of `T`
  (`ContinuousLinearMap.HasPositiveMajorant.norm_tensorExtension_le`).
* `ContinuousLinearMap.IsPositiveOnLp.ofRealLI_latticeModulus_apply`: the lattice modulus of a
  positive operator is its restriction to real functions.
* `ContinuousLinearMap.norm_latticeModulus_of_lp_one`: every bounded operator
  `T : L¹(μ) → L^q(ν)`, `q < ∞`, has a positive majorant, and `‖|T|‖ = ‖T‖`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, Section 2.1.
* C. D. Aliprantis and O. Burkinshaw, *Positive Operators*, Springer, 2006, Chapter 1 (the
  modulus of an order bounded operator and the Riesz–Kantorovich formula).
-/

public section

open MeasureTheory
open scoped ENNReal

namespace ContinuousLinearMap

universe u

variable {𝕜 : Type u} {S R : Type*} [RCLike 𝕜] [MeasurableSpace S] [MeasurableSpace R]
  {μ : Measure S} {ν : Measure R} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-! ### The `ℓ¹` bound -/

section LpOne

variable (𝕜) in
/-- The `n`-th unit vector of `ℓ¹ = L¹(ℕ, count)`. -/
private noncomputable def unitVec (n : ℕ) : Lp 𝕜 1 (Measure.count : Measure ℕ) :=
  indicatorConstLp 1 (measurableSet_singleton n)
    ((Measure.count_singleton n).trans_ne ENNReal.one_ne_top) 1

/-- A finite sum of distinct unit vectors of `ℓ¹` with scalar coefficients has norm the sum of the
moduli of the coefficients. -/
private theorem norm_sum_smul_unitVec {ι : Type*} [Fintype ι] {g : ι → ℕ}
    (hg : Function.Injective g) (c : ι → 𝕜) :
    ‖∑ i, c i • unitVec 𝕜 (g i)‖ = ∑ i, ‖c i‖ := by
  simp_rw [unitVec, ← TauCeti.indicatorConstLp_smul, smul_eq_mul, mul_one]
  rw [TauCeti.norm_sum_indicatorConstLp_one _ _
    (fun i j hij ↦ Set.disjoint_singleton.2 (hg.ne hij))]
  simp [measureReal_def]

/-- Placing finitely many functions `ψᵢ` along distinct unit vectors of `ℓ¹` gives an `ℓ¹`-valued
function with pointwise norm `∑ᵢ |ψᵢ|`. -/
private theorem norm_sum_toSpanSingleton_compLp {ι T : Type*} [Fintype ι] [MeasurableSpace T]
    {m : Measure T} {r : ℝ≥0∞} {g : ι → ℕ} (hg : Function.Injective g)
    (ψ : ι → Lp 𝕜 r m) :
    ‖∑ i, (toSpanSingleton 𝕜 (unitVec 𝕜 (g i))).compLp (ψ i)‖ = ‖∑ i, Lp.normLp (ψ i)‖ := by
  have h₃ : ∀ᵐ t ∂m, ∀ i, Lp.normLp (ψ i) t = ‖ψ i t‖ :=
    ae_all_iff.2 fun i ↦ Lp.coeFn_normLp (ψ i)
  have h₄ : ∀ᵐ t ∂m, ∀ i,
      (toSpanSingleton 𝕜 (unitVec 𝕜 (g i))).compLp (ψ i) t = ψ i t • unitVec 𝕜 (g i) :=
    ae_all_iff.2 fun i ↦ ((toSpanSingleton 𝕜 _).coeFn_compLp (ψ i)).mono fun t ht ↦ by
      rw [ht, toSpanSingleton_apply]
  have hF : ∀ᵐ t ∂m, ‖(∑ i, (toSpanSingleton 𝕜 (unitVec 𝕜 (g i))).compLp (ψ i)) t‖ =
      ‖(∑ i, Lp.normLp (ψ i)) t‖ := by
    filter_upwards [Lp.coeFn_finsetSum Finset.univ
        fun i ↦ (toSpanSingleton 𝕜 (unitVec 𝕜 (g i))).compLp (ψ i),
      Lp.coeFn_finsetSum Finset.univ fun i ↦ Lp.normLp (ψ i), h₃, h₄] with t h₁ h₂ h₃ h₄
    rw [h₁, h₂, Finset.sum_apply, Finset.sum_apply]
    simp only [h₃, h₄]
    rw [norm_sum_smul_unitVec hg, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
  exact Lp.norm_eq_norm_of_ae_eq hF

/-- **The `ℓ¹` bound.** If `T : Lᵖ(μ) → L^q(ν)` has a tensor extension `T_{ℓ¹}` to
`ℓ¹ = L¹(ℕ, count)`, then for finitely many `φᵢ ∈ Lᵖ(μ)`,
`‖∑ᵢ |T φᵢ|‖ ≤ ‖T_{ℓ¹}‖ ‖∑ᵢ |φᵢ|‖`. -/
theorem HasTensorExtension.norm_sum_normLp_le {T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ν}
    (h : T.HasTensorExtension (Lp 𝕜 1 (Measure.count : Measure ℕ))) {ι : Type*} [Fintype ι]
    (φ : ι → Lp 𝕜 p μ) :
    ‖∑ i, Lp.normLp (T (φ i))‖ ≤
      ‖T.tensorExtension (Lp 𝕜 1 (Measure.count : Measure ℕ))‖ * ‖∑ i, Lp.normLp (φ i)‖ := by
  set g : ι → ℕ := fun i ↦ (Fintype.equivFin ι i : ℕ)
  have hg : Function.Injective g := Fin.val_injective.comp (Fintype.equivFin ι).injective
  rw [← norm_sum_toSpanSingleton_compLp hg, ← norm_sum_toSpanSingleton_compLp hg]
  simp_rw [← h.tensorExtension_toSpanSingleton_compLp, ← map_sum]
  exact le_opNorm _ _

end LpOne

/-! ### Sums over decompositions -/

section Decomposition

variable {T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ν}

/-- The sums `∑ⱼ |T uⱼ|` over the finite decompositions `v = ∑ⱼ uⱼ` into nonnegative parts. -/
private def decompositionSums (T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ν) (v : Lp ℝ p μ) :
    Set (Lp ℝ q ν) :=
  {a | ∃ (n : ℕ) (u : Fin n → Lp ℝ p μ), (∀ j, 0 ≤ u j) ∧ ∑ j, u j = v ∧
    ∑ j, Lp.normLp (T (Lp.ofRealLI 𝕜 p μ (u j))) = a}

/-- Decompositions may be indexed by any finite type. -/
private theorem sum_mem_decompositionSums {ι : Type*} [Fintype ι] {u : ι → Lp ℝ p μ}
    (hu : ∀ i, 0 ≤ u i) {v : Lp ℝ p μ} (hv : ∑ i, u i = v) :
    ∑ i, Lp.normLp (T (Lp.ofRealLI 𝕜 p μ (u i))) ∈ decompositionSums T v := by
  set e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, u ∘ e.symm, fun j ↦ hu _, ?_, ?_⟩
  · rw [← hv]
    exact e.symm.sum_comp u
  · exact e.symm.sum_comp fun i ↦ Lp.normLp (T (Lp.ofRealLI 𝕜 p μ (u i)))

private theorem self_mem_decompositionSums {v : Lp ℝ p μ} (hv : 0 ≤ v) :
    Lp.normLp (T (Lp.ofRealLI 𝕜 p μ v)) ∈ decompositionSums T v := by
  simpa using sum_mem_decompositionSums (T := T) (u := fun _ : Unit ↦ v) (fun _ ↦ hv) (by simp)

private theorem nonneg_of_mem_decompositionSums {v : Lp ℝ p μ} {a : Lp ℝ q ν}
    (ha : a ∈ decompositionSums T v) : 0 ≤ a := by
  obtain ⟨n, u, -, -, rfl⟩ := ha
  exact Finset.sum_nonneg fun j _ ↦ Lp.normLp_nonneg _

/-- The `ℓ¹` bound bounds every decomposition sum of `v` by `‖T_{ℓ¹}‖ ‖v‖`. -/
private theorem norm_le_of_mem_decompositionSums
    (h : T.HasTensorExtension (Lp 𝕜 1 (Measure.count : Measure ℕ))) {v : Lp ℝ p μ}
    {a : Lp ℝ q ν} (ha : a ∈ decompositionSums T v) :
    ‖a‖ ≤ ‖T.tensorExtension (Lp 𝕜 1 (Measure.count : Measure ℕ))‖ * ‖v‖ := by
  obtain ⟨n, u, hu, rfl, rfl⟩ := ha
  have hsum : ∑ j, Lp.normLp (Lp.ofRealLI 𝕜 p μ (u j)) = ∑ j, u j := by
    simp [abs_of_nonneg (hu _)]
  simpa only [hsum] using h.norm_sum_normLp_le fun j ↦ Lp.ofRealLI 𝕜 p μ (u j)

/-- A majorant `D` of `T` bounds every decomposition sum of `v` by `D v`. -/
private theorem le_of_mem_decompositionSums {D : Lp ℝ p μ →L[ℝ] Lp ℝ q ν}
    (hD : ∀ φ : Lp 𝕜 p μ, Lp.normLp (T φ) ≤ D (Lp.normLp φ)) {v : Lp ℝ p μ} {a : Lp ℝ q ν}
    (ha : a ∈ decompositionSums T v) : a ≤ D v := by
  obtain ⟨n, u, hu, rfl, rfl⟩ := ha
  rw [map_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simpa [abs_of_nonneg (hu j)] using hD (Lp.ofRealLI 𝕜 p μ (u j))

/-- `|T (∑ⱼ xⱼ)| ≤ ∑ⱼ |T xⱼ|` for real classes `xⱼ`. -/
private theorem normLp_apply_sum_le {ι : Type*} (s : Finset ι) (x : ι → Lp ℝ p μ) :
    Lp.normLp (T (Lp.ofRealLI 𝕜 p μ (∑ j ∈ s, x j))) ≤
      ∑ j ∈ s, Lp.normLp (T (Lp.ofRealLI 𝕜 p μ (x j))) := by
  simpa only [map_sum] using Lp.normLp_sum_le _ _

/-- Two decomposition sums of `v` are dominated by the sum along a common refinement. -/
private theorem directedOn_decompositionSums (v : Lp ℝ p μ) :
    DirectedOn (· ≤ ·) (decompositionSums T v) := by
  rintro _ ⟨n, u, hu, rfl, rfl⟩ _ ⟨m, w, hw, hwv, rfl⟩
  obtain ⟨x, hx, hxu, hxw⟩ :=
    (TauCeti.HasRieszInterpolation.of_semilatticeSup (G := Lp ℝ p μ)).exists_refinement_sum
      Finset.univ Finset.univ (fun j _ ↦ hu j) (fun k _ ↦ hw k) hwv.symm
  refine ⟨∑ jk : Fin n × Fin m, Lp.normLp (T (Lp.ofRealLI 𝕜 p μ (x jk.1 jk.2))),
    sum_mem_decompositionSums (fun jk : Fin n × Fin m ↦ hx _ (Finset.mem_univ _) _
      (Finset.mem_univ _))
      (by rw [Fintype.sum_prod_type]; exact Finset.sum_congr rfl hxu), ?_, ?_⟩
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [← hxu j hj]
    exact normLp_apply_sum_le _ _
  · rw [Fintype.sum_prod_type_right]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [← hxw k hk]
    exact normLp_apply_sum_le _ _

/-- Concatenating decompositions of `u` and `w` decomposes `u + w`. -/
private theorem add_mem_decompositionSums {u w : Lp ℝ p μ} {a b : Lp ℝ q ν}
    (ha : a ∈ decompositionSums T u) (hb : b ∈ decompositionSums T w) :
    a + b ∈ decompositionSums T (u + w) := by
  obtain ⟨n, x, hx, rfl, rfl⟩ := ha
  obtain ⟨m, y, hy, rfl, rfl⟩ := hb
  simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] using
    sum_mem_decompositionSums (T := T) (u := Sum.elim x y) (fun i ↦ by cases i <;> simp [*])
      (by simp [Fintype.sum_sum_type])

/-- Splitting a decomposition of `u + w` along `u` and `w`. -/
private theorem exists_le_add_of_mem_decompositionSums {u w : Lp ℝ p μ} (hu : 0 ≤ u)
    (hw : 0 ≤ w) {a : Lp ℝ q ν} (ha : a ∈ decompositionSums T (u + w)) :
    ∃ b ∈ decompositionSums T u, ∃ c ∈ decompositionSums T w, a ≤ b + c := by
  obtain ⟨n, x, hx, hxs, rfl⟩ := ha
  obtain ⟨y, hy, hyx, hyuw⟩ :=
    (TauCeti.HasRieszInterpolation.of_semilatticeSup (G := Lp ℝ p μ)).exists_refinement_sum
      Finset.univ Finset.univ (w := ![u, w]) (fun j _ ↦ hx j)
      (by simp [Fin.forall_fin_two, hu, hw]) (by simp [hxs])
  refine ⟨_, sum_mem_decompositionSums (fun j ↦ hy j (Finset.mem_univ _) 0 (Finset.mem_univ _))
      (by simpa using hyuw 0 (Finset.mem_univ _)), _,
    sum_mem_decompositionSums (fun j ↦ hy j (Finset.mem_univ _) 1 (Finset.mem_univ _))
      (by simpa using hyuw 1 (Finset.mem_univ _)), ?_⟩
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  rw [← hyx j hj]
  simpa only [Fin.sum_univ_two] using normLp_apply_sum_le Finset.univ (y j)

end Decomposition

/-! ### The majorant on the positive cone -/

section PositiveCone

variable {T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ν} {C : ℝ}

/-- The supremum of the decomposition sums of `v`, when it exists, and zero otherwise. -/
private noncomputable def posMajorant (T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ν) (v : Lp ℝ p μ) :
    Lp ℝ q ν :=
  open Classical in
  if h : ∃ g, IsLUB (decompositionSums T v) g then h.choose else 0

/-- Every decomposition sum of every `v ≥ 0` has norm at most `C ‖v‖`. -/
private def DecompositionSumsBound (T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ν) (C : ℝ) : Prop :=
  ∀ v : Lp ℝ p μ, 0 ≤ v → ∀ a ∈ decompositionSums T v, ‖a‖ ≤ C * ‖v‖

/-- For `q < ∞` and `v ≥ 0`, the decomposition sums of `v` have a supremum in their closure. -/
private theorem isLUB_posMajorant (hq : q ≠ ∞) (hC : DecompositionSumsBound T C)
    {v : Lp ℝ p μ} (hv : 0 ≤ v) :
    IsLUB (decompositionSums T v) (posMajorant T v) ∧
      posMajorant T v ∈ closure (decompositionSums T v) := by
  obtain ⟨g, hg, hgc⟩ := Lp.exists_isLUB_mem_closure_of_directedOn hq
    ⟨_, self_mem_decompositionSums hv⟩ (directedOn_decompositionSums v)
    (fun _ ha ↦ nonneg_of_mem_decompositionSums ha)
    ⟨_, by rintro _ ⟨a, ha, rfl⟩; exact hC v hv a ha⟩
  have hex : ∃ g, IsLUB (decompositionSums T v) g := ⟨g, hg⟩
  have heq : posMajorant T v = g := by
    unfold posMajorant
    split_ifs with hh
    · exact hh.choose_spec.unique hg
    · exact absurd hex hh
  exact heq ▸ ⟨hg, hgc⟩

private theorem le_posMajorant (hq : q ≠ ∞) (hC : DecompositionSumsBound T C)
    {v : Lp ℝ p μ} (hv : 0 ≤ v) {a : Lp ℝ q ν} (ha : a ∈ decompositionSums T v) :
    a ≤ posMajorant T v :=
  (isLUB_posMajorant hq hC hv).1.1 ha

private theorem posMajorant_le (hq : q ≠ ∞) (hC : DecompositionSumsBound T C)
    {v : Lp ℝ p μ} (hv : 0 ≤ v) {b : Lp ℝ q ν} (hb : ∀ a ∈ decompositionSums T v, a ≤ b) :
    posMajorant T v ≤ b :=
  (isLUB_posMajorant hq hC hv).1.2 hb

private theorem posMajorant_nonneg (hq : q ≠ ∞) (hC : DecompositionSumsBound T C)
    {v : Lp ℝ p μ} (hv : 0 ≤ v) : 0 ≤ posMajorant T v :=
  (nonneg_of_mem_decompositionSums (self_mem_decompositionSums hv)).trans
    (le_posMajorant hq hC hv (self_mem_decompositionSums hv))

private theorem norm_posMajorant_le (hq : q ≠ ∞) (hC : DecompositionSumsBound T C)
    {v : Lp ℝ p μ} (hv : 0 ≤ v) : ‖posMajorant T v‖ ≤ C * ‖v‖ :=
  closure_minimal (fun a ha ↦ hC v hv a ha) (isClosed_le continuous_norm continuous_const)
    (isLUB_posMajorant hq hC hv).2

private theorem posMajorant_add (hq : q ≠ ∞) (hC : DecompositionSumsBound T C)
    {u w : Lp ℝ p μ} (hu : 0 ≤ u) (hw : 0 ≤ w) :
    posMajorant T (u + w) = posMajorant T u + posMajorant T w := by
  refine le_antisymm (posMajorant_le hq hC (add_nonneg hu hw) fun a ha ↦ ?_) ?_
  · obtain ⟨b, hb, c, hc, hle⟩ := exists_le_add_of_mem_decompositionSums hu hw ha
    exact hle.trans (add_le_add (le_posMajorant hq hC hu hb) (le_posMajorant hq hC hw hc))
  · -- Each `b + c` is a decomposition sum of `u + w`; take suprema in `b`, then in `c`.
    have hc : ∀ c ∈ decompositionSums T w, c ≤ posMajorant T (u + w) - posMajorant T u :=
      fun c hc ↦ le_sub_comm.1 (posMajorant_le hq hC hu fun b hb ↦ le_sub_iff_add_le.2
        (le_posMajorant hq hC (add_nonneg hu hw) (add_mem_decompositionSums hb hc)))
    exact le_sub_iff_add_le'.1 (posMajorant_le hq hC hw hc)

private theorem posMajorant_zero (hq : q ≠ ∞) (hC : DecompositionSumsBound T C) :
    posMajorant T (0 : Lp ℝ p μ) = 0 := by
  have h0 := posMajorant_add hq hC (T := T) le_rfl le_rfl
  rw [add_zero] at h0
  exact left_eq_add.1 h0

/-- The majorant evaluated on differences of nonnegative classes. -/
private theorem posMajorant_sub_eq (hq : q ≠ ∞) (hC : DecompositionSumsBound T C)
    {a b c d : Lp ℝ p μ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (habcd : a - b = c - d) :
    posMajorant T a - posMajorant T b = posMajorant T c - posMajorant T d := by
  have hadd : a + d = c + b := by
    rw [← sub_add_cancel a b, habcd]
    abel
  have := congrArg (posMajorant T) hadd
  rw [posMajorant_add hq hC ha hd, posMajorant_add hq hC hc hb] at this
  rw [sub_eq_sub_iff_add_eq_add, this]

end PositiveCone

/-! ### The majorant as a bounded operator -/

section Majorant

variable {T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ν} {C : ℝ}

/-- `f ↦ D f⁺ - D f⁻` for the majorant `D` on the positive cone. -/
private noncomputable def majorantAddHom (hq : q ≠ ∞) (hC : DecompositionSumsBound T C) :
    Lp ℝ p μ →+ Lp ℝ q ν :=
  .mk' (fun f ↦ posMajorant T f⁺ - posMajorant T f⁻) fun f g ↦ by
    rw [posMajorant_sub_eq hq hC (posPart_nonneg (f + g)) (negPart_nonneg (f + g))
      (add_nonneg (posPart_nonneg f) (posPart_nonneg g))
      (add_nonneg (negPart_nonneg f) (negPart_nonneg g)) (by
        rw [posPart_sub_negPart, add_sub_add_comm, posPart_sub_negPart, posPart_sub_negPart]),
      posMajorant_add hq hC (posPart_nonneg f) (posPart_nonneg g),
      posMajorant_add hq hC (negPart_nonneg f) (negPart_nonneg g)]
    abel

private theorem majorantAddHom_apply (hq : q ≠ ∞) (hC : DecompositionSumsBound T C)
    (f : Lp ℝ p μ) : majorantAddHom hq hC f = posMajorant T f⁺ - posMajorant T f⁻ :=
  rfl

private theorem abs_majorantAddHom_le (hq : q ≠ ∞) (hC : DecompositionSumsBound T C)
    (f : Lp ℝ p μ) : |majorantAddHom hq hC f| ≤ posMajorant T |f| := by
  have habs : posMajorant T |f| = posMajorant T f⁺ + posMajorant T f⁻ := by
    rw [← posMajorant_add hq hC (posPart_nonneg f) (negPart_nonneg f), posPart_add_negPart]
  have h₁ := posMajorant_nonneg hq hC (posPart_nonneg f)
  have h₂ := posMajorant_nonneg hq hC (negPart_nonneg f)
  rw [majorantAddHom_apply, habs]
  refine abs_le'.2 ⟨(sub_le_self _ h₂).trans (le_add_of_nonneg_right h₂), ?_⟩
  rw [neg_sub]
  exact (sub_le_self _ h₁).trans (le_add_of_nonneg_left h₁)

private theorem norm_majorantAddHom_le (hq : q ≠ ∞) (hC : DecompositionSumsBound T C)
    (f : Lp ℝ p μ) : ‖majorantAddHom hq hC f‖ ≤ C * ‖f‖ :=
  calc ‖majorantAddHom hq hC f‖ ≤ ‖posMajorant T |f|‖ := norm_le_norm_of_abs_le_abs (by
        rw [abs_of_nonneg (posMajorant_nonneg hq hC (abs_nonneg f))]
        exact abs_majorantAddHom_le hq hC f)
    _ ≤ C * ‖|f|‖ := norm_posMajorant_le hq hC (abs_nonneg f)
    _ = C * ‖f‖ := by rw [norm_abs_eq_norm]

/-- The positive majorant as a bounded operator `Lᵖ(μ; ℝ) → L^q(ν; ℝ)`. An additive map with a
norm bound is real-linear. -/
private noncomputable def majorant (hq : q ≠ ∞) (hC : DecompositionSumsBound T C) :
    Lp ℝ p μ →L[ℝ] Lp ℝ q ν :=
  (majorantAddHom hq hC).toRealLinearMap
    (AddMonoidHomClass.continuous_of_bound _ C (norm_majorantAddHom_le hq hC))

/-- On a nonnegative class the bounded operator is the majorant on the positive cone. -/
private theorem majorant_apply_of_nonneg (hq : q ≠ ∞) (hC : DecompositionSumsBound T C)
    {f : Lp ℝ p μ} (hf : 0 ≤ f) : majorant hq hC f = posMajorant T f := by
  rw [majorant, AddMonoidHom.coe_toRealLinearMap, majorantAddHom_apply, posPart_of_nonneg hf,
    negPart_of_nonneg hf, posMajorant_zero hq hC, sub_zero]

private theorem norm_majorant_le (hq : q ≠ ∞) (hC : DecompositionSumsBound T C) (hC₀ : 0 ≤ C) :
    ‖majorant hq hC‖ ≤ C :=
  opNorm_le_bound _ hC₀ (norm_majorantAddHom_le hq hC)

end Majorant

/-! ### Testing majorants on nonnegative functions -/

section Domination

variable {T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ν} {D : Lp ℝ p μ →L[ℝ] Lp ℝ q ν}

/-- Majorants in terms of the order of `L^q`. -/
private theorem forall_normLp_apply_le_iff :
    (∀ φ : Lp 𝕜 p μ, Lp.normLp (T φ) ≤ D (Lp.normLp φ)) ↔
      ∀ φ : Lp 𝕜 p μ, ∀ᵐ t ∂ν, ‖T φ t‖ ≤ D (Lp.normLp φ) t := by
  refine forall_congr' fun φ ↦ ?_
  rw [← Lp.coeFn_le]
  refine Filter.eventually_congr ?_
  filter_upwards [Lp.coeFn_normLp (T φ)] with t ht
  rw [ht]

/-- If `|T v| ≤ D v` for `v ≥ 0`, then `|T φ| ≤ D |φ|` for every simple function `φ`. -/
private theorem normLp_apply_toLp_simpleFunc_le
    (hD : ∀ v : Lp ℝ p μ, 0 ≤ v → Lp.normLp (T (Lp.ofRealLI 𝕜 p μ v)) ≤ D v)
    (g : SimpleFunc S 𝕜) (hg : MemLp g p μ) :
    Lp.normLp (T (hg.toLp g)) ≤ D (Lp.normLp (hg.toLp g)) := by
  induction g using SimpleFunc.induction with
  | @const c s hs =>
    -- A multiple of an indicator is `|φ|` times a constant of modulus at most one.
    set φ := hg.toLp _
    have hφ : φ = (c * ((‖c‖⁻¹ : ℝ) : 𝕜)) • Lp.ofRealLI 𝕜 p μ (Lp.normLp φ) := by
      refine Lp.ext ?_
      filter_upwards [hg.coeFn_toLp, Lp.coeFn_ofRealLI_normLp (𝕜 := 𝕜) φ,
        Lp.coeFn_smul (c * ((‖c‖⁻¹ : ℝ) : 𝕜)) (Lp.ofRealLI 𝕜 p μ (Lp.normLp φ))] with x h₁ h₂ h₃
      rw [h₃, Pi.smul_apply, h₂, h₁]
      by_cases hx : x ∈ s <;> by_cases hc : c = 0 <;> simp [hx, hc]
    have hc : ‖c * ((‖c‖⁻¹ : ℝ) : 𝕜)‖ ≤ 1 := by
      by_cases hc : c = 0 <;> simp [hc]
    rw [hφ, map_smul, Lp.normLp_smul, ← hφ]
    exact (smul_le_of_le_one_left (Lp.normLp_nonneg _) hc).trans (hD _ (Lp.normLp_nonneg φ))
  | @add f g hfg hf' hg' =>
    have hdisj : Disjoint (Function.support f) (Function.support g) := hfg
    obtain ⟨hf, hg₁⟩ := (memLp_add_of_disjoint hdisj f.aestronglyMeasurable).1 hg
    have hadd : hg.toLp _ = hf.toLp f + hg₁.toLp g := MemLp.toLp_add hf hg₁
    have hnorm : Lp.normLp (hf.toLp f + hg₁.toLp g) =
        Lp.normLp (hf.toLp f) + Lp.normLp (hg₁.toLp g) := by
      refine Lp.ext ?_
      filter_upwards [Lp.coeFn_normLp (hf.toLp f + hg₁.toLp g), Lp.coeFn_add (hf.toLp f)
        (hg₁.toLp g), Lp.coeFn_add (Lp.normLp (hf.toLp f)) (Lp.normLp (hg₁.toLp g)),
        Lp.coeFn_normLp (hf.toLp f), Lp.coeFn_normLp (hg₁.toLp g), hf.coeFn_toLp,
        hg₁.coeFn_toLp] with x h₁ h₂ h₃ h₄ h₅ h₆ h₇
      rw [h₁, h₂, h₃, Pi.add_apply, Pi.add_apply, h₄, h₅, h₆, h₇]
      by_cases hx : f x = 0
      · simp [hx]
      · simp [Function.notMem_support.1 (Set.disjoint_left.1 hdisj hx)]
    rw [hadd, hnorm, map_add, map_add]
    exact (Lp.normLp_add_le _ _).trans (add_le_add (hf' hf) (hg' hg₁))

/-- **Majorants are tested on nonnegative functions.** Let `1 ≤ p, q ≤ ∞`. If a bounded operator
`D : Lᵖ(μ; ℝ) → L^q(ν; ℝ)` satisfies `|T v| ≤ D v` almost everywhere for every real `v ≥ 0`, then
`|T φ| ≤ D |φ|` almost everywhere for every `φ ∈ Lᵖ(μ)`, real or complex. -/
theorem ae_norm_apply_le_of_forall_nonneg
    (hD : ∀ v : Lp ℝ p μ, 0 ≤ v → ∀ᵐ t ∂ν, ‖T (Lp.ofRealLI 𝕜 p μ v) t‖ ≤ D v t)
    (φ : Lp 𝕜 p μ) : ∀ᵐ t ∂ν, ‖T φ t‖ ≤ D (Lp.normLp φ) t := by
  have hD' (v : Lp ℝ p μ) (hv : 0 ≤ v) : Lp.normLp (T (Lp.ofRealLI 𝕜 p μ v)) ≤ D v := by
    rw [← Lp.coeFn_le]
    filter_upwards [hD v hv, Lp.coeFn_normLp (T (Lp.ofRealLI 𝕜 p μ v))] with t ht ht'
    rwa [ht']
  refine forall_normLp_apply_le_iff.1 (fun φ ↦ ?_) φ
  have hclosed : IsClosed {φ : Lp 𝕜 p μ | Lp.normLp (T φ) ≤ D (Lp.normLp φ)} :=
    isClosed_le (Lp.continuous_normLp.comp T.continuous) (D.continuous.comp Lp.continuous_normLp)
  refine hclosed.closure_subset (Metric.mem_closure_iff.2 fun ε hε ↦ ?_)
  -- Simple functions are dense at every exponent, since `𝕜` is a proper space.
  obtain ⟨g, hg⟩ := (Lp.memLp φ).exists_simpleFunc_eLpNorm_sub_lt_of_properSpace
    (ENNReal.ofReal_pos.2 hε).ne'
  have hgLp : MemLp g p μ := by
    have hsub : MemLp (⇑φ - ⇑g) p μ :=
      (memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le Fact.out)).2 (hg.trans ENNReal.ofReal_lt_top)
    simpa using (Lp.memLp φ).sub hsub
  refine ⟨hgLp.toLp g, normLp_apply_toLp_simpleFunc_le hD' g hgLp, ?_⟩
  rw [← ENNReal.ofReal_lt_ofReal_iff hε, ← edist_dist, Lp.edist_def]
  refine (eLpNorm_congr_ae ?_).trans_lt hg
  exact (Filter.EventuallyEq.refl _ _).sub hgLp.coeFn_toLp

/-- A sum of majorants is a majorant of the sum. -/
private theorem ae_norm_add_apply_le {U : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ν}
    {E : Lp ℝ p μ →L[ℝ] Lp ℝ q ν} (hU : ∀ φ : Lp 𝕜 p μ, ∀ᵐ t ∂ν, ‖U φ t‖ ≤ E (Lp.normLp φ) t)
    (hT : ∀ φ : Lp 𝕜 p μ, ∀ᵐ t ∂ν, ‖T φ t‖ ≤ D (Lp.normLp φ) t) (φ : Lp 𝕜 p μ) :
    ∀ᵐ t ∂ν, ‖(U + T) φ t‖ ≤ (E + D) (Lp.normLp φ) t :=
  forall_normLp_apply_le_iff.1 (fun φ ↦ (Lp.normLp_add_le _ _).trans
    (add_le_add (forall_normLp_apply_le_iff.2 hU φ) (forall_normLp_apply_le_iff.2 hT φ))) φ

/-- `‖c‖ D` is a majorant of `c T`. -/
private theorem ae_norm_smul_apply_le (c : 𝕜)
    (hT : ∀ φ : Lp 𝕜 p μ, ∀ᵐ t ∂ν, ‖T φ t‖ ≤ D (Lp.normLp φ) t) (φ : Lp 𝕜 p μ) :
    ∀ᵐ t ∂ν, ‖(c • T) φ t‖ ≤ (‖c‖ • D) (Lp.normLp φ) t :=
  forall_normLp_apply_le_iff.1 (fun φ ↦ (Lp.normLp_smul c (T φ)).trans_le
    (smul_le_smul_of_nonneg_left (forall_normLp_apply_le_iff.2 hT φ) (norm_nonneg c))) φ

/-- A composition of majorants is a majorant of the composition. -/
private theorem ae_norm_comp_apply_le {R' : Type*} [MeasurableSpace R'] {ν' : Measure R'}
    {r : ℝ≥0∞} [Fact (1 ≤ r)] {T₁ : Lp 𝕜 q ν →L[𝕜] Lp 𝕜 r ν'} {D₁ : Lp ℝ q ν →L[ℝ] Lp ℝ r ν'}
    (hT₁ : ∀ ψ : Lp 𝕜 q ν, ∀ᵐ t ∂ν', ‖T₁ ψ t‖ ≤ D₁ (Lp.normLp ψ) t)
    (hT : ∀ φ : Lp 𝕜 p μ, ∀ᵐ t ∂ν, ‖T φ t‖ ≤ D (Lp.normLp φ) t) (φ : Lp 𝕜 p μ) :
    ∀ᵐ t ∂ν', ‖(T₁ ∘L T) φ t‖ ≤ (D₁ ∘L D) (Lp.normLp φ) t :=
  forall_normLp_apply_le_iff.1 (fun φ ↦ (forall_normLp_apply_le_iff.2 hT₁ (T φ)).trans
    ((Lp.coeFn_le _ _).1 ((isPositiveOnLp_of_ae_norm_le hT₁).ae_le_of_ae_le
      ((Lp.coeFn_le _ _).2 (forall_normLp_apply_le_iff.2 hT φ))))) φ

end Domination

/-! ### Operators with a positive majorant and their lattice modulus -/

section Modulus

variable {T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ν} {D : Lp ℝ p μ →L[ℝ] Lp ℝ q ν}

/-- A bounded operator `T : Lᵖ(μ) → L^q(ν)` *has a positive majorant* if some positive operator
`D : Lᵖ(μ; ℝ) → L^q(ν; ℝ)` satisfies `|T φ| ≤ D |φ|` almost everywhere for every `φ`. -/
def HasPositiveMajorant (T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ν) : Prop :=
  ∃ D : Lp ℝ p μ →L[ℝ] Lp ℝ q ν, D.IsPositiveOnLp ∧
    ∀ φ : Lp 𝕜 p μ, ∀ᵐ t ∂ν, ‖T φ t‖ ≤ D (Lp.normLp φ) t

/-- The definition of `ContinuousLinearMap.HasPositiveMajorant`. -/
theorem hasPositiveMajorant_iff :
    T.HasPositiveMajorant ↔ ∃ D : Lp ℝ p μ →L[ℝ] Lp ℝ q ν, D.IsPositiveOnLp ∧
      ∀ φ : Lp 𝕜 p μ, ∀ᵐ t ∂ν, ‖T φ t‖ ≤ D (Lp.normLp φ) t :=
  Iff.rfl

/-- A bounded real operator `D` with `|T φ| ≤ D |φ|` almost everywhere for every `φ` is a positive
majorant of `T`: its positivity is automatic. -/
theorem HasPositiveMajorant.intro (D : Lp ℝ p μ →L[ℝ] Lp ℝ q ν)
    (hTD : ∀ φ : Lp 𝕜 p μ, ∀ᵐ t ∂ν, ‖T φ t‖ ≤ D (Lp.normLp φ) t) : T.HasPositiveMajorant :=
  ⟨D, isPositiveOnLp_of_ae_norm_le hTD, hTD⟩

/-- A sum of operators with a positive majorant has a positive majorant. -/
theorem HasPositiveMajorant.add {U : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ν} (hU : U.HasPositiveMajorant)
    (hT : T.HasPositiveMajorant) : (U + T).HasPositiveMajorant :=
  have ⟨_, _, hE⟩ := hU
  have ⟨_, _, hD⟩ := hT
  .intro _ (ae_norm_add_apply_le hE hD)

/-- A scalar multiple of an operator with a positive majorant has a positive majorant. -/
theorem HasPositiveMajorant.smul (c : 𝕜) (hT : T.HasPositiveMajorant) :
    (c • T).HasPositiveMajorant :=
  have ⟨_, _, hD⟩ := hT
  .intro _ (ae_norm_smul_apply_le c hD)

/-- A composition of operators with a positive majorant has a positive majorant. -/
theorem HasPositiveMajorant.comp {R' : Type*} [MeasurableSpace R'] {ν' : Measure R'} {r : ℝ≥0∞}
    [Fact (1 ≤ r)] {T₁ : Lp 𝕜 q ν →L[𝕜] Lp 𝕜 r ν'} (h₁ : T₁.HasPositiveMajorant)
    (hT : T.HasPositiveMajorant) : (T₁ ∘L T).HasPositiveMajorant :=
  have ⟨_, _, hD₁⟩ := h₁
  have ⟨_, _, hD⟩ := hT
  .intro _ (ae_norm_comp_apply_le hD₁ hD)

/-- `D` is a majorant of `T` below every other majorant on the nonnegative functions. -/
private def IsLeastMajorant (T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ν) (D : Lp ℝ p μ →L[ℝ] Lp ℝ q ν) : Prop :=
  (∀ φ : Lp 𝕜 p μ, ∀ᵐ t ∂ν, ‖T φ t‖ ≤ D (Lp.normLp φ) t) ∧
    ∀ D' : Lp ℝ p μ →L[ℝ] Lp ℝ q ν, (∀ φ : Lp 𝕜 p μ, ∀ᵐ t ∂ν, ‖T φ t‖ ≤ D' (Lp.normLp φ) t) →
      ∀ v, 0 ≤ v → D v ≤ D' v

/-- The **lattice modulus** `|T|` of a bounded operator `T : Lᵖ(μ) → L^q(ν)`: the least positive
majorant of `T` if there is one, and zero otherwise. Positive majorants are compared on the
nonnegative functions. For `q < ∞` there is a least one as soon as `T` has a positive majorant
(`ContinuousLinearMap.HasPositiveMajorant.ae_norm_apply_le_latticeModulus`). -/
noncomputable def latticeModulus (T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ν) : Lp ℝ p μ →L[ℝ] Lp ℝ q ν :=
  open Classical in if h : ∃ D, IsLeastMajorant T D then h.choose else 0

/-- The lattice modulus is zero when there is no positive majorant. -/
theorem latticeModulus_of_not_hasPositiveMajorant (h : ¬ T.HasPositiveMajorant) :
    T.latticeModulus = 0 := by
  rw [latticeModulus, dite_eq_right]
  exact fun ⟨D, hD⟩ ↦ h (.intro D hD.1)

/-- **Uniqueness of the lattice modulus.** A majorant of `T` below every other majorant on the
nonnegative functions is the lattice modulus of `T`. -/
theorem latticeModulus_eq_of_forall_le
    (hTD : ∀ φ : Lp 𝕜 p μ, ∀ᵐ t ∂ν, ‖T φ t‖ ≤ D (Lp.normLp φ) t)
    (hle : ∀ D' : Lp ℝ p μ →L[ℝ] Lp ℝ q ν,
      (∀ φ : Lp 𝕜 p μ, ∀ᵐ t ∂ν, ‖T φ t‖ ≤ D' (Lp.normLp φ) t) → ∀ v, 0 ≤ v → D v ≤ D' v) :
    T.latticeModulus = D := by
  have h : ∃ D, IsLeastMajorant T D := ⟨D, hTD, hle⟩
  have hpos (v : Lp ℝ p μ) (hv : 0 ≤ v) : T.latticeModulus v = D v := by
    rw [latticeModulus, dite_eq_left h]
    exact (h.choose_spec.2 D hTD v hv).antisymm (hle _ h.choose_spec.1 v hv)
  ext1 f
  rw [← posPart_sub_negPart f, map_sub, map_sub, hpos _ (posPart_nonneg f),
    hpos _ (negPart_nonneg f)]

/-- **The lattice modulus is below every majorant**: `|T| v ≤ D v` for every majorant `D` of `T` and
every `v ≥ 0`. If `T` has no least majorant, then `|T| = 0` and this says that `D v ≥ 0`. For
`q < ∞`, `|T|` is itself a majorant as soon as there is one
(`ContinuousLinearMap.HasPositiveMajorant.ae_norm_apply_le_latticeModulus`). -/
theorem latticeModulus_apply_le (hTD : ∀ φ : Lp 𝕜 p μ, ∀ᵐ t ∂ν, ‖T φ t‖ ≤ D (Lp.normLp φ) t)
    {v : Lp ℝ p μ} (hv : 0 ≤ v) : T.latticeModulus v ≤ D v := by
  rw [latticeModulus]
  split_ifs with h
  · exact h.choose_spec.2 D hTD v hv
  · exact (Lp.coeFn_nonneg _).1
      ((isPositiveOnLp_of_ae_norm_le hTD).ae_nonneg ((Lp.coeFn_nonneg v).2 hv))

/-- The lattice modulus is a positive operator. -/
theorem isPositiveOnLp_latticeModulus (T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ν) :
    T.latticeModulus.IsPositiveOnLp := by
  rw [latticeModulus]
  split_ifs with h
  · exact isPositiveOnLp_of_ae_norm_le h.choose_spec.1
  · exact isPositiveOnLp_iff.2 fun _ _ ↦ (Lp.coeFn_nonneg (0 : Lp ℝ q ν)).2 le_rfl

/-- The norm of the lattice modulus is at most the norm of every majorant: `‖|T|‖ ≤ ‖D‖` for every
majorant `D` of `T`. For `q < ∞`, `|T|` is itself a majorant as soon as there is one
(`ContinuousLinearMap.HasPositiveMajorant.ae_norm_apply_le_latticeModulus`), so it then has the
least norm among them. -/
theorem norm_latticeModulus_le (hTD : ∀ φ : Lp 𝕜 p μ, ∀ᵐ t ∂ν, ‖T φ t‖ ≤ D (Lp.normLp φ) t) :
    ‖T.latticeModulus‖ ≤ ‖D‖ := by
  refine opNorm_le_bound _ (norm_nonneg _) fun f ↦ norm_le_opNorm_mul_norm_of_ae_norm_le
    (ae_norm_apply_le_of_forall_nonneg (fun v hv ↦ ?_) f)
  filter_upwards [(Lp.coeFn_le _ _).2 (latticeModulus_apply_le hTD hv),
    (isPositiveOnLp_latticeModulus T).ae_nonneg ((Lp.coeFn_nonneg v).2 hv)] with t h₁ h₂
  simpa [abs_of_nonneg h₂] using h₁

/-- The zero operator has lattice modulus zero. -/
@[simp]
theorem latticeModulus_zero : (0 : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ν).latticeModulus = 0 :=
  latticeModulus_eq_of_forall_le
    (forall_normLp_apply_le_iff.1 fun φ ↦ by simp) fun _ hD' _ hv ↦ (Lp.coeFn_nonneg _).1
      ((isPositiveOnLp_of_ae_norm_le hD').ae_nonneg ((Lp.coeFn_nonneg _).2 hv))

/-- If `D` is the least majorant of `T` and `c ≠ 0`, then `|c| D` is that of `c T`. -/
private theorem IsLeastMajorant.smul (h : IsLeastMajorant T D) {c : 𝕜} (hc : c ≠ 0) :
    IsLeastMajorant (c • T) (‖c‖ • D) := by
  refine ⟨ae_norm_smul_apply_le c h.1, fun D' hD' v hv ↦ ?_⟩
  have hle := h.2 (‖c⁻¹‖ • D') (by simpa [smul_smul, hc] using ae_norm_smul_apply_le c⁻¹ hD') v hv
  rw [smul_apply, norm_inv, le_inv_smul_iff_of_pos (norm_pos_iff.2 hc)] at hle
  exact hle

/-- The lattice modulus is absolutely homogeneous: `|c T| = |c| |T|`. -/
@[simp]
theorem latticeModulus_smul (c : 𝕜) (T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ν) :
    (c • T).latticeModulus = ‖c‖ • T.latticeModulus := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul 𝕜 T, latticeModulus_zero, norm_zero, zero_smul ℝ T.latticeModulus]
  by_cases h : ∃ D, IsLeastMajorant T D
  · obtain ⟨D, hD⟩ := h
    rw [latticeModulus_eq_of_forall_le hD.1 hD.2,
      latticeModulus_eq_of_forall_le (hD.smul hc).1 (hD.smul hc).2]
  · have h' : ¬ ∃ D, IsLeastMajorant (c • T) D := fun ⟨D, hD⟩ ↦
      h ⟨_, by simpa [smul_smul, hc] using hD.smul (inv_ne_zero hc)⟩
    rw [latticeModulus, latticeModulus, dite_eq_right h, dite_eq_right h']
    ext1 v
    simp

/-- An operator and its negative have the same lattice modulus. -/
@[simp]
theorem latticeModulus_neg (T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ν) :
    (-T).latticeModulus = T.latticeModulus := by
  rw [← neg_one_smul 𝕜 T, latticeModulus_smul, norm_neg, norm_one, one_smul ℝ T.latticeModulus]

private theorem ae_norm_apply_le_majorant {C : ℝ} (hq : q ≠ ∞) (hC : DecompositionSumsBound T C)
    (φ : Lp 𝕜 p μ) : ∀ᵐ t ∂ν, ‖T φ t‖ ≤ majorant hq hC (Lp.normLp φ) t := by
  refine ae_norm_apply_le_of_forall_nonneg (fun v hv ↦ ?_) φ
  have hle := le_posMajorant hq hC hv (self_mem_decompositionSums hv)
  rw [← majorant_apply_of_nonneg hq hC hv, ← Lp.coeFn_le] at hle
  filter_upwards [hle, Lp.coeFn_normLp (T (Lp.ofRealLI 𝕜 p μ v))] with t ht ht'
  rwa [ht'] at ht

private theorem latticeModulus_eq_majorant {C : ℝ} (hq : q ≠ ∞) (hC : DecompositionSumsBound T C) :
    T.latticeModulus = majorant hq hC :=
  latticeModulus_eq_of_forall_le (ae_norm_apply_le_majorant hq hC) fun D' hD' v hv ↦ by
    rw [majorant_apply_of_nonneg hq hC hv]
    exact posMajorant_le hq hC hv fun a ha ↦
      le_of_mem_decompositionSums (forall_normLp_apply_le_iff.2 hD') ha

/-- The decomposition sums of an operator with a positive majorant are bounded in norm. -/
private theorem HasPositiveMajorant.exists_norm_le (h : T.HasPositiveMajorant) :
    ∃ C : ℝ, DecompositionSumsBound T C := by
  obtain ⟨D, -, hD⟩ := h
  refine ⟨‖D‖, fun v _ a ha ↦ (norm_le_norm_of_abs_le_abs ?_).trans (D.le_opNorm v)⟩
  rw [abs_of_nonneg (nonneg_of_mem_decompositionSums ha)]
  exact (le_of_mem_decompositionSums (forall_normLp_apply_le_iff.2 hD) ha).trans (le_abs_self _)

/-- **The lattice modulus is a majorant.** For `q < ∞`, if `T : Lᵖ(μ) → L^q(ν)` has a positive
majorant, then `|T φ| ≤ |T| |φ|` almost everywhere for every `φ`. -/
theorem HasPositiveMajorant.ae_norm_apply_le_latticeModulus (hq : q ≠ ∞) (h : T.HasPositiveMajorant)
    (φ : Lp 𝕜 p μ) : ∀ᵐ t ∂ν, ‖T φ t‖ ≤ T.latticeModulus (Lp.normLp φ) t := by
  obtain ⟨C, hC⟩ := h.exists_norm_le
  rw [latticeModulus_eq_majorant hq hC]
  exact ae_norm_apply_le_majorant hq hC φ

/-- **Riesz–Kantorovich formula.** For `q < ∞`, if `T : Lᵖ(μ) → L^q(ν)` has a positive majorant and
`v ≥ 0`, then `|T| v` is the least upper bound of the sums `∑ⱼ |T uⱼ|` over the finite
decompositions `v = ∑ⱼ uⱼ` into nonnegative parts. -/
theorem HasPositiveMajorant.isLUB_latticeModulus_apply (hq : q ≠ ∞) (h : T.HasPositiveMajorant)
    {v : Lp ℝ p μ} (hv : 0 ≤ v) :
    IsLUB {a : Lp ℝ q ν | ∃ (n : ℕ) (u : Fin n → Lp ℝ p μ), (∀ j, 0 ≤ u j) ∧ ∑ j, u j = v ∧
      ∑ j, Lp.normLp (T (Lp.ofRealLI 𝕜 p μ (u j))) = a} (T.latticeModulus v) := by
  obtain ⟨C, hC⟩ := h.exists_norm_le
  rw [latticeModulus_eq_majorant hq hC, majorant_apply_of_nonneg hq hC hv]
  exact (isLUB_posMajorant hq hC hv).1

/-- For `q < ∞`, an operator with a positive majorant has norm at most that of its lattice
modulus. -/
theorem HasPositiveMajorant.norm_le_norm_latticeModulus (hq : q ≠ ∞) (h : T.HasPositiveMajorant) :
    ‖T‖ ≤ ‖T.latticeModulus‖ :=
  opNorm_le_bound _ (norm_nonneg _) fun φ ↦
    norm_le_opNorm_mul_norm_of_ae_norm_le (h.ae_norm_apply_le_latticeModulus hq φ)

/-- **Triangle inequality for the lattice modulus.** For `q < ∞`, if `U` and `T` have positive
majorants, then `|U + T| v ≤ |U| v + |T| v` for `v ≥ 0`. -/
theorem HasPositiveMajorant.latticeModulus_add_apply_le (hq : q ≠ ∞)
    {U : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ν} (hU : U.HasPositiveMajorant) (hT : T.HasPositiveMajorant)
    {v : Lp ℝ p μ} (hv : 0 ≤ v) :
    (U + T).latticeModulus v ≤ U.latticeModulus v + T.latticeModulus v :=
  latticeModulus_apply_le (ae_norm_add_apply_le (hU.ae_norm_apply_le_latticeModulus hq)
    (hT.ae_norm_apply_le_latticeModulus hq)) hv

/-- **The lattice modulus is submultiplicative.** If `T : Lᵖ(μ) → L^q(ν)` and
`T₁ : L^q(ν) → L^r(ν')` have positive majorants and `q, r < ∞`, then `|T₁ T| v ≤ |T₁| (|T| v)` for
`v ≥ 0`. -/
theorem HasPositiveMajorant.latticeModulus_comp_apply_le {R' : Type*} [MeasurableSpace R']
    {ν' : Measure R'} {r : ℝ≥0∞} [Fact (1 ≤ r)] (hq : q ≠ ∞) (hr : r ≠ ∞)
    {T₁ : Lp 𝕜 q ν →L[𝕜] Lp 𝕜 r ν'} (h₁ : T₁.HasPositiveMajorant) (hT : T.HasPositiveMajorant)
    {v : Lp ℝ p μ} (hv : 0 ≤ v) :
    (T₁ ∘L T).latticeModulus v ≤ T₁.latticeModulus (T.latticeModulus v) :=
  latticeModulus_apply_le (ae_norm_comp_apply_le (h₁.ae_norm_apply_le_latticeModulus hr)
    (hT.ae_norm_apply_le_latticeModulus hq)) hv

end Modulus

/-! ### Positive operators -/

section Positive

variable {T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ν}

/-- A positive operator is its own least positive majorant, on real functions. -/
private theorem IsPositiveOnLp.exists_latticeModulus_eq (hT : T.IsPositiveOnLp) :
    T.HasPositiveMajorant ∧ ‖T.latticeModulus‖ = ‖T‖ ∧
      ∀ g, Lp.ofRealLI 𝕜 q ν (T.latticeModulus g) = T (Lp.ofRealLI 𝕜 p μ g) := by
  obtain ⟨D, hD, hnorm, hDT⟩ := hT.exists_real_restriction
  have hnormLp (v : Lp ℝ p μ) (hv : 0 ≤ v) : Lp.normLp (T (Lp.ofRealLI 𝕜 p μ v)) = D v := by
    rw [← hDT, Lp.normLp_ofRealLI,
      abs_of_nonneg ((Lp.coeFn_nonneg _).1 (hD.ae_nonneg ((Lp.coeFn_nonneg v).2 hv)))]
  have hmaj := ae_norm_apply_le_of_forall_nonneg (T := T) (D := D) fun v hv ↦ by
    filter_upwards [Lp.coeFn_normLp (T (Lp.ofRealLI 𝕜 p μ v))] with t ht
    rw [← ht, hnormLp v hv]
  have hmod : T.latticeModulus = D := latticeModulus_eq_of_forall_le hmaj fun D' hD' v hv ↦ by
    have h := forall_normLp_apply_le_iff.2 hD' (Lp.ofRealLI 𝕜 p μ v)
    rwa [hnormLp v hv, Lp.normLp_ofRealLI, abs_of_nonneg hv] at h
  exact ⟨.intro D hmaj, by rw [hmod, hnorm], by rw [hmod]; exact hDT⟩

/-- A positive operator has a positive majorant. -/
theorem IsPositiveOnLp.hasPositiveMajorant (hT : T.IsPositiveOnLp) : T.HasPositiveMajorant :=
  hT.exists_latticeModulus_eq.1

/-- The lattice modulus of a positive operator `T` is the restriction of `T` to real functions. -/
theorem IsPositiveOnLp.ofRealLI_latticeModulus_apply (hT : T.IsPositiveOnLp) (g : Lp ℝ p μ) :
    Lp.ofRealLI 𝕜 q ν (T.latticeModulus g) = T (Lp.ofRealLI 𝕜 p μ g) :=
  hT.exists_latticeModulus_eq.2.2 g

/-- The lattice modulus of a positive operator `T` has norm `‖T‖`. -/
theorem IsPositiveOnLp.norm_latticeModulus (hT : T.IsPositiveOnLp) : ‖T.latticeModulus‖ = ‖T‖ :=
  hT.exists_latticeModulus_eq.2.1

/-- A positive operator on real functions is its own lattice modulus. -/
theorem IsPositiveOnLp.latticeModulus_eq {T : Lp ℝ p μ →L[ℝ] Lp ℝ q ν} (hT : T.IsPositiveOnLp) :
    T.latticeModulus = T := by
  ext1 g
  simpa using hT.ofRealLI_latticeModulus_apply g

/-- The lattice modulus is its own lattice modulus. -/
@[simp]
theorem latticeModulus_latticeModulus (T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ν) :
    T.latticeModulus.latticeModulus = T.latticeModulus :=
  (isPositiveOnLp_latticeModulus T).latticeModulus_eq

end Positive

/-! ### Tensor extensions and positive majorants -/

section TensorExtension

variable {T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ν}

/-- **Positive majorants from `ℓ¹`-valued extensions.** For `1 ≤ p ≤ ∞` and `1 ≤ q < ∞`, if
`T : Lᵖ(μ) → L^q(ν)` has a tensor extension to `ℓ¹ = L¹(ℕ, count)`, then it has a positive
majorant. -/
theorem HasTensorExtension.hasPositiveMajorant (hq : q ≠ ∞)
    (h : T.HasTensorExtension (Lp 𝕜 1 (Measure.count : Measure ℕ))) : T.HasPositiveMajorant :=
  .intro (majorant hq fun _ _ _ ↦ norm_le_of_mem_decompositionSums h)
    (ae_norm_apply_le_majorant hq _)

/-- **Operators with a positive majorant extend to Bochner spaces.** For `p < ∞`, an operator
`T : Lᵖ(μ) → L^q(ν)` with a positive majorant has a tensor extension to every Banach space `X`. -/
theorem HasPositiveMajorant.hasTensorExtension (X : Type*) [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X] (hp : p ≠ ∞) (h : T.HasPositiveMajorant) :
    T.HasTensorExtension X :=
  have ⟨_, _, hD⟩ := h
  hasTensorExtension_of_ae_norm_le X hp hD

/-- For `1 ≤ p, q < ∞`, an operator `T : Lᵖ(μ) → L^q(ν)` has a tensor extension to
`ℓ¹ = L¹(ℕ, count)` exactly when it has a positive majorant. -/
theorem hasTensorExtension_lp_one_count_iff (hp : p ≠ ∞) (hq : q ≠ ∞) :
    T.HasTensorExtension (Lp 𝕜 1 (Measure.count : Measure ℕ)) ↔ T.HasPositiveMajorant :=
  ⟨fun h ↦ h.hasPositiveMajorant hq, fun h ↦ h.hasTensorExtension _ hp⟩

/-- **Operators that extend to every Banach space.** For `1 ≤ p, q < ∞`, a bounded operator
`T : Lᵖ(μ) → L^q(ν)` has a tensor extension to every Banach space exactly when it has a positive
majorant. The Banach spaces range over the universe of `𝕜`, which contains `ℓ¹`. A positive
majorant gives extensions in every universe
(`ContinuousLinearMap.HasPositiveMajorant.hasTensorExtension`). -/
theorem forall_hasTensorExtension_iff (hp : p ≠ ∞) (hq : q ≠ ∞) :
    (∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X],
      T.HasTensorExtension X) ↔ T.HasPositiveMajorant :=
  ⟨fun h ↦ (h _).hasPositiveMajorant hq, fun h X _ _ _ ↦ h.hasTensorExtension X hp⟩

/-- For `1 ≤ p, q < ∞`, the extension of an operator with a positive majorant has norm at most that
of its lattice modulus, for every fibre. The fibre `ℓ¹` attains this bound
(`ContinuousLinearMap.norm_latticeModulus`). -/
theorem HasPositiveMajorant.norm_tensorExtension_le {X : Type*} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (hp : p ≠ ∞) (hq : q ≠ ∞) (h : T.HasPositiveMajorant) :
    ‖T.tensorExtension X‖ ≤ ‖T.latticeModulus‖ :=
  norm_tensorExtension_le_of_ae_norm_le hp (h.ae_norm_apply_le_latticeModulus hq)

/-- **The norm of the lattice modulus.** For `1 ≤ p, q < ∞`, the lattice modulus of
`T : Lᵖ(μ) → L^q(ν)` has the norm of `T.tensorExtension ℓ¹`, where `ℓ¹ = L¹(ℕ, count)`. Both norms
are zero if `T` has no tensor extension to `ℓ¹`, even if it has extensions to other spaces. -/
theorem norm_latticeModulus (hp : p ≠ ∞) (hq : q ≠ ∞) (T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ν) :
    ‖T.latticeModulus‖ = ‖T.tensorExtension (Lp 𝕜 1 (Measure.count : Measure ℕ))‖ := by
  by_cases h : T.HasPositiveMajorant
  · refine le_antisymm ?_ (h.norm_tensorExtension_le hp hq)
    have hC : DecompositionSumsBound T ‖T.tensorExtension (Lp 𝕜 1 (Measure.count : Measure ℕ))‖ :=
      fun _ _ _ ↦ norm_le_of_mem_decompositionSums (h.hasTensorExtension _ hp)
    rw [latticeModulus_eq_majorant hq hC]
    exact norm_majorant_le hq hC (norm_nonneg _)
  · rw [latticeModulus_of_not_hasPositiveMajorant h, tensorExtension_zero_of_not_hasTensorExtension
      (mt (HasTensorExtension.hasPositiveMajorant hq) h), norm_zero, norm_zero]

end TensorExtension

/-! ### Operators on `L¹` -/

section LpOneSource

variable (T : Lp 𝕜 1 μ →L[𝕜] Lp 𝕜 q ν)

/-- For `q < ∞`, every bounded operator `T : L¹(μ) → L^q(ν)` has a positive majorant. -/
theorem hasPositiveMajorant_of_lp_one (hq : q ≠ ∞) : T.HasPositiveMajorant :=
  HasTensorExtension.hasPositiveMajorant hq
    (.intro (T.lpOneTensorExtension _) T.lpOneTensorExtension_toSpanSingleton_compLp)

/-- For `q < ∞`, the lattice modulus of a bounded operator `T : L¹(μ) → L^q(ν)` has norm `‖T‖`. -/
theorem norm_latticeModulus_of_lp_one (hq : q ≠ ∞) : ‖T.latticeModulus‖ = ‖T‖ := by
  refine le_antisymm ?_ ((T.hasPositiveMajorant_of_lp_one hq).norm_le_norm_latticeModulus hq)
  rw [norm_latticeModulus ENNReal.one_ne_top hq, ← eq_tensorExtension_of_forall ENNReal.one_ne_top
    T.lpOneTensorExtension_toSpanSingleton_compLp]
  exact norm_lpOneTensorExtension_le T

end LpOneSource

end ContinuousLinearMap
