/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Count
public import TauCeti.MeasureTheory.Function.Lp.Norm
public import TauCeti.MeasureTheory.Function.Lp.Operator.TensorExtension.Basic
import Mathlib.Algebra.Order.Group.Pointwise.Bounds
import Mathlib.MeasureTheory.Function.SimpleFuncDense
import TauCeti.Algebra.Order.Group.DimensionGroup.Basic
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Indicator
import TauCeti.MeasureTheory.Function.Lp.Order

/-!
# Positive majorants from `ℓ¹`-valued extensions

Let `T : Lᵖ(μ) → L^q(ν)` be a bounded operator between scalar Lebesgue spaces over a nontrivially
normed field `𝕜`, and write `ℓ¹` for `L¹(ℕ, count)`. If `T` has a tensor extension to `ℓ¹`-valued
functions, write `T_{ℓ¹}` for the extension `T.tensorExtension ℓ¹` (the unique one when `p < ∞`;
for `p = ∞` a chosen one). Then `T` is bounded on finite `ℓ¹`-sums
(`ContinuousLinearMap.HasTensorExtension.norm_sum_normLp_le`):

`‖∑ᵢ |T φᵢ|‖_{L^q} ≤ ‖T_{ℓ¹}‖ ‖∑ᵢ |φᵢ|‖_{Lᵖ}`.

For `𝕜 = ℝ` or `ℂ` and `1 ≤ p, q < ∞`, such a bound with any constant `C ≥ 0` in place of
`‖T_{ℓ¹}‖` gives a **positive majorant**
(`ContinuousLinearMap.exists_positive_majorant_of_norm_sum_normLp_le`): a positive real operator
`D : Lᵖ(μ; ℝ) → L^q(ν; ℝ)` with `‖D‖ ≤ C` and `|T φ| ≤ D |φ|` almost everywhere for every `φ`. In
particular a tensor extension to `ℓ¹` gives one with `‖D‖ ≤ ‖T_{ℓ¹}‖`
(`ContinuousLinearMap.HasTensorExtension.exists_positive_majorant`). These theorems assert only the
existence of such a `D`, its positivity, the norm bound and the domination.

The witness `D` is built privately from the Riesz–Kantorovich formula: for `u ≥ 0`, `D u` is the
least upper bound in `L^q` of the sums `∑ⱼ |T uⱼ|` over the finite decompositions `u = ∑ⱼ uⱼ` into
nonnegative parts, and `D f = D f⁺ - D f⁻` in general. This least upper bound exists because
nonempty directed families with bounded norms in `L^q`, `q < ∞`, have one
(`MeasureTheory.Lp.exists_isLUB_mem_closure_of_directedOn`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, Section 2.1.
* C. D. Aliprantis and O. Burkinshaw, *Positive Operators*, Springer, 2006, Chapter 1 (the
  modulus of an order bounded operator and the Riesz–Kantorovich formula).
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace ContinuousLinearMap

variable {𝕜 S R : Type*} [MeasurableSpace S] [MeasurableSpace R]
  {μ : Measure S} {ν : Measure R} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-! ### The `ℓ¹` bound -/

section LpOne

variable [NontriviallyNormedField 𝕜]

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

/-- **The `ℓ¹` bound.** If `T : Lᵖ(μ) → L^q(ν)` has a tensor extension to `ℓ¹ = L¹(ℕ, count)`,
then for finitely many `φᵢ ∈ Lᵖ(μ)`, `‖∑ᵢ |T φᵢ|‖ ≤ ‖T_{ℓ¹}‖ ‖∑ᵢ |φᵢ|‖`, where `T_{ℓ¹}` is the
extension `T.tensorExtension ℓ¹` (unique when `p < ∞`, a chosen witness when `p = ∞`). -/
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

variable [RCLike 𝕜]

/-! ### Sums over decompositions -/

section Decomposition

variable {T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ν} {C : ℝ}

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

/-- A bound `C` on finite sums `∑ᵢ |T φᵢ|` bounds every decomposition sum of `v` by `C ‖v‖`. -/
private theorem norm_le_of_mem_decompositionSums
    (hC : ∀ (n : ℕ) (φ : Fin n → Lp 𝕜 p μ),
    ‖∑ i, Lp.normLp (T (φ i))‖ ≤ C * ‖∑ i, Lp.normLp (φ i)‖)
    {v : Lp ℝ p μ} {a : Lp ℝ q ν} (ha : a ∈ decompositionSums T v) : ‖a‖ ≤ C * ‖v‖ := by
  obtain ⟨n, u, hu, rfl, rfl⟩ := ha
  have hsum : ∑ j, Lp.normLp (Lp.ofRealLI 𝕜 p μ (u j)) = ∑ j, u j := by
    simp [abs_of_nonneg (hu _)]
  simpa only [hsum] using hC n fun j ↦ Lp.ofRealLI 𝕜 p μ (u j)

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

/-- Scaling a decomposition of `v` by `c ≥ 0` decomposes `c • v`. -/
private theorem smul_mem_decompositionSums {v : Lp ℝ p μ} {a : Lp ℝ q ν}
    (ha : a ∈ decompositionSums T v) {c : ℝ} (hc : 0 ≤ c) :
    c • a ∈ decompositionSums T (c • v) := by
  obtain ⟨n, u, hu, rfl, rfl⟩ := ha
  refine ⟨n, fun j ↦ c • u j, fun j ↦ smul_nonneg hc (hu j), by rw [Finset.smul_sum], ?_⟩
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, map_smul_of_tower, Lp.normLp_smul, Real.norm_of_nonneg hc]

end Decomposition

/-! ### The majorant on the positive cone -/

section PositiveCone

variable {T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ν} {C : ℝ}

/-- The supremum of the decomposition sums of `v`, when it exists, and zero otherwise. -/
private noncomputable def posMajorant (T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ν) (v : Lp ℝ p μ) :
    Lp ℝ q ν :=
  open Classical in
  if h : ∃ g, IsLUB (decompositionSums T v) g then h.choose else 0

/-- For `q < ∞` and `v ≥ 0`, the decomposition sums of `v` have a supremum in their closure. -/
private theorem isLUB_posMajorant (hq : q ≠ ∞)
    (hC : ∀ (n : ℕ) (φ : Fin n → Lp 𝕜 p μ),
    ‖∑ i, Lp.normLp (T (φ i))‖ ≤ C * ‖∑ i, Lp.normLp (φ i)‖)
    {v : Lp ℝ p μ} (hv : 0 ≤ v) :
    IsLUB (decompositionSums T v) (posMajorant T v) ∧
      posMajorant T v ∈ closure (decompositionSums T v) := by
  obtain ⟨g, hg, hgc⟩ := Lp.exists_isLUB_mem_closure_of_directedOn hq
    ⟨_, self_mem_decompositionSums hv⟩ (directedOn_decompositionSums v)
    ⟨_, by rintro _ ⟨a, ha, rfl⟩; exact norm_le_of_mem_decompositionSums hC ha⟩
  have hex : ∃ g, IsLUB (decompositionSums T v) g := ⟨g, hg⟩
  have heq : posMajorant T v = g := by
    unfold posMajorant
    split_ifs with hh
    · exact hh.choose_spec.unique hg
    · exact absurd hex hh
  exact heq ▸ ⟨hg, hgc⟩

variable (hq : q ≠ ∞)
  (hC : ∀ (n : ℕ) (φ : Fin n → Lp 𝕜 p μ),
      ‖∑ i, Lp.normLp (T (φ i))‖ ≤ C * ‖∑ i, Lp.normLp (φ i)‖)
include hq hC

private theorem le_posMajorant {v : Lp ℝ p μ} (hv : 0 ≤ v) {a : Lp ℝ q ν}
    (ha : a ∈ decompositionSums T v) : a ≤ posMajorant T v :=
  (isLUB_posMajorant hq hC hv).1.1 ha

private theorem posMajorant_nonneg {v : Lp ℝ p μ} (hv : 0 ≤ v) : 0 ≤ posMajorant T v :=
  (nonneg_of_mem_decompositionSums (self_mem_decompositionSums hv)).trans
    (le_posMajorant hq hC hv (self_mem_decompositionSums hv))

private theorem norm_posMajorant_le {v : Lp ℝ p μ} (hv : 0 ≤ v) :
    ‖posMajorant T v‖ ≤ C * ‖v‖ := by
  have hcl : IsClosed {a : Lp ℝ q ν | ‖a‖ ≤ C * ‖v‖} :=
    isClosed_le continuous_norm continuous_const
  exact closure_minimal (fun a ha ↦ norm_le_of_mem_decompositionSums hC ha) hcl
    (isLUB_posMajorant hq hC hv).2

open Pointwise in
/-- Concatenating and splitting decompositions show that the decomposition sums of `u + w` and the
sums `b + c` of decomposition sums of `u` and of `w` have the same upper bounds. -/
private theorem posMajorant_add {u w : Lp ℝ p μ} (hu : 0 ≤ u) (hw : 0 ≤ w) :
    posMajorant T (u + w) = posMajorant T u + posMajorant T w := by
  have hub : upperBounds (decompositionSums T (u + w)) =
      upperBounds (decompositionSums T u + decompositionSums T w) := by
    refine Set.Subset.antisymm (fun a ha ↦ ?_) fun a ha d hd ↦ ?_
    · rintro _ ⟨b, hb, c, hc, rfl⟩
      exact ha (add_mem_decompositionSums hb hc)
    · obtain ⟨b, hb, c, hc, hle⟩ := exists_le_add_of_mem_decompositionSums hu hw hd
      exact hle.trans (ha (Set.add_mem_add hb hc))
  exact (isLUB_posMajorant hq hC (add_nonneg hu hw)).1.unique ((isLUB_congr hub).2
    (IsLUB.add (isLUB_posMajorant hq hC hu).1 (isLUB_posMajorant hq hC hw).1))

/-- Scaling by `c > 0` maps the decomposition sums of `v` onto those of `c • v`. -/
private theorem posMajorant_smul {v : Lp ℝ p μ} (hv : 0 ≤ v) {c : ℝ} (hc : 0 < c) :
    posMajorant T (c • v) = c • posMajorant T v := by
  have hset : decompositionSums T (c • v) = OrderIso.smulRight hc '' decompositionSums T v := by
    refine Set.Subset.antisymm (fun a ha ↦ ⟨c⁻¹ • a, ?_, ?_⟩) ?_
    · simpa only [inv_smul_smul₀ hc.ne'] using
        smul_mem_decompositionSums ha (inv_nonneg.2 hc.le)
    · rw [OrderIso.smulRight_apply, smul_inv_smul₀ hc.ne']
    · rintro _ ⟨a, ha, rfl⟩
      rw [OrderIso.smulRight_apply]
      exact smul_mem_decompositionSums ha hc.le
  refine (isLUB_posMajorant hq hC (smul_nonneg hc.le hv)).1.unique ?_
  rw [hset, ← OrderIso.smulRight_apply hc]
  exact (OrderIso.smulRight hc).isLUB_image'.2 (isLUB_posMajorant hq hC hv).1

private theorem posMajorant_zero : posMajorant T (0 : Lp ℝ p μ) = 0 := by
  have h0 := posMajorant_add hq hC (T := T) le_rfl le_rfl
  rw [add_zero] at h0
  exact left_eq_add.1 h0

/-- The majorant evaluated on differences of nonnegative classes. -/
private theorem posMajorant_sub_eq {a b c d : Lp ℝ p μ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (habcd : a - b = c - d) :
    posMajorant T a - posMajorant T b = posMajorant T c - posMajorant T d := by
  have hadd : a + d = c + b := by
    rw [← sub_add_cancel a b, habcd]
    abel
  have := congrArg (posMajorant T) hadd
  rw [posMajorant_add hq hC ha hd, posMajorant_add hq hC hc hb] at this
  rw [sub_eq_sub_iff_add_eq_add, this]

/-- `f ↦ D f⁺ - D f⁻` is positively homogeneous. -/
private theorem posMajorant_sub_smul (f : Lp ℝ p μ) {c : ℝ} (hc : 0 < c) :
    posMajorant T (c • f)⁺ - posMajorant T (c • f)⁻ =
      c • (posMajorant T f⁺ - posMajorant T f⁻) := by
  rw [posMajorant_sub_eq hq hC (posPart_nonneg (c • f)) (negPart_nonneg (c • f))
    (smul_nonneg hc.le (posPart_nonneg f)) (smul_nonneg hc.le (negPart_nonneg f)) (by
      rw [posPart_sub_negPart, ← smul_sub, posPart_sub_negPart]),
    posMajorant_smul hq hC (posPart_nonneg f) hc, posMajorant_smul hq hC (negPart_nonneg f) hc,
    ← smul_sub]

end PositiveCone

/-! ### The majorant as a bounded operator -/

section Majorant

variable {T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ν} {C : ℝ} (hq : q ≠ ∞)
  (hC : ∀ (n : ℕ) (φ : Fin n → Lp 𝕜 p μ),
      ‖∑ i, Lp.normLp (T (φ i))‖ ≤ C * ‖∑ i, Lp.normLp (φ i)‖)

/-- `f ↦ D f⁺ - D f⁻` for the majorant `D` on the positive cone. -/
private noncomputable def majorantₗ : Lp ℝ p μ →ₗ[ℝ] Lp ℝ q ν where
  toFun f := posMajorant T f⁺ - posMajorant T f⁻
  map_add' f g := by
    rw [posMajorant_sub_eq hq hC (posPart_nonneg (f + g)) (negPart_nonneg (f + g))
      (add_nonneg (posPart_nonneg f) (posPart_nonneg g))
      (add_nonneg (negPart_nonneg f) (negPart_nonneg g)) (by
        rw [posPart_sub_negPart, add_sub_add_comm, posPart_sub_negPart, posPart_sub_negPart]),
      posMajorant_add hq hC (posPart_nonneg f) (posPart_nonneg g),
      posMajorant_add hq hC (negPart_nonneg f) (negPart_nonneg g)]
    abel
  map_smul' c f := by
    rw [RingHom.id_apply]
    rcases lt_trichotomy c 0 with hc | rfl | hc
    · -- Write `c • f = (-c) • (-f)`; negation swaps the positive and negative parts.
      have hneg := posMajorant_sub_smul hq hC (-f) (neg_pos.2 hc)
      rwa [neg_smul_neg, posPart_neg, negPart_neg, ← neg_sub (posMajorant T f⁺),
        neg_smul_neg] at hneg
    · simp [posMajorant_zero hq hC]
    · exact posMajorant_sub_smul hq hC f hc

private theorem majorantₗ_apply (f : Lp ℝ p μ) :
    majorantₗ hq hC f = posMajorant T f⁺ - posMajorant T f⁻ :=
  rfl

include hq hC in
/-- On a nonnegative class the linear majorant is the majorant on the positive cone. -/
private theorem majorantₗ_of_nonneg {f : Lp ℝ p μ} (hf : 0 ≤ f) :
    majorantₗ hq hC f = posMajorant T f := by
  rw [majorantₗ_apply, posPart_of_nonneg hf, negPart_of_nonneg hf, posMajorant_zero hq hC,
    sub_zero]

include hq hC in
private theorem abs_majorantₗ_le (f : Lp ℝ p μ) : |majorantₗ hq hC f| ≤ posMajorant T |f| := by
  have habs : posMajorant T |f| = posMajorant T f⁺ + posMajorant T f⁻ := by
    rw [← posMajorant_add hq hC (posPart_nonneg f) (negPart_nonneg f), posPart_add_negPart]
  have h₁ := posMajorant_nonneg hq hC (posPart_nonneg f)
  have h₂ := posMajorant_nonneg hq hC (negPart_nonneg f)
  rw [majorantₗ_apply, habs]
  refine abs_le'.2 ⟨(sub_le_self _ h₂).trans (le_add_of_nonneg_right h₂), ?_⟩
  rw [neg_sub]
  exact (sub_le_self _ h₁).trans (le_add_of_nonneg_left h₁)

/-- The positive majorant as a bounded operator `Lᵖ(μ; ℝ) → L^q(ν; ℝ)`. -/
private noncomputable def majorant : Lp ℝ p μ →L[ℝ] Lp ℝ q ν :=
  (majorantₗ hq hC).mkContinuous C fun f ↦ by
    calc ‖majorantₗ hq hC f‖ ≤ ‖posMajorant T |f|‖ := norm_le_norm_of_abs_le_abs (by
          rw [abs_of_nonneg (posMajorant_nonneg hq hC (abs_nonneg f))]
          exact abs_majorantₗ_le hq hC f)
      _ ≤ _ := norm_posMajorant_le hq hC (abs_nonneg f)
      _ = _ := by rw [norm_abs_eq_norm]

private theorem majorant_apply (f : Lp ℝ p μ) : majorant hq hC f = majorantₗ hq hC f :=
  rfl

end Majorant

/-! ### Domination -/

/-- At a point `s`, a weighted sum over the values `c` of a simple function `σ` of functions cut
off to the level sets `σ ⁻¹' {c}` reduces to the term `c = σ s`, provided each weight vanishes at
zero. -/
private theorem sum_range_indicator_preimage_apply {β M : Type*} [AddCommMonoid M]
    (σ : SimpleFunc S β) (w : β → ℝ → M) (hw : ∀ c, w c 0 = 0) (f : S → ℝ) (s : S) :
    ∑ c : σ.range, w c ((σ ⁻¹' {(c : β)}).indicator f s) = w (σ s) (f s) := by
  rw [Finset.sum_coe_sort σ.range fun c ↦ w c ((σ ⁻¹' {c}).indicator f s),
    Finset.sum_eq_single_of_mem (σ s) (σ.mem_range_self s) fun c _ hc ↦ by
      rw [Set.indicator_of_notMem (fun hs : s ∈ σ ⁻¹' {c} ↦ hc (Set.mem_singleton_iff.1 hs).symm),
        hw]]
  exact congrArg (w (σ s))
    (Set.indicator_of_mem (s := σ ⁻¹' {σ s}) (Set.mem_preimage.2 (Set.mem_singleton _)) f)

/-- Multiplying `|φ|` by a simple function `σ` recombines the decomposition of `|φ|` along the
level sets of `σ`, with the values of `σ` as coefficients. -/
private theorem exists_toLp_simpleFunc_mul_eq (σ : SimpleFunc S 𝕜) (φ : Lp 𝕜 p μ)
    (hσ : MemLp (fun s ↦ σ s * (‖φ s‖ : 𝕜)) p μ) :
    ∃ u : σ.range → Lp ℝ p μ, (∀ c, 0 ≤ u c) ∧ ∑ c, u c = Lp.normLp φ ∧
      hσ.toLp _ = ∑ c : σ.range, (c : 𝕜) • Lp.ofRealLI 𝕜 p μ (u c) := by
  have hmem (c : 𝕜) : MemLp ((σ ⁻¹' {c}).indicator fun s ↦ ‖φ s‖) p μ :=
    (Lp.memLp φ).norm.indicator (σ.measurableSet_preimage {c}).nullMeasurableSet
  have hu : ∀ᵐ s ∂μ, ∀ c : σ.range, (hmem c).toLp _ s = (σ ⁻¹' {(c : 𝕜)}).indicator
      (fun s ↦ ‖φ s‖) s :=
    ae_all_iff.2 fun c ↦ (hmem c).coeFn_toLp
  refine ⟨fun c ↦ (hmem c).toLp _, fun c ↦ ?_, Lp.ext ?_, Lp.ext ?_⟩
  · rw [← Lp.coeFn_nonneg]
    filter_upwards [(hmem c).coeFn_toLp] with s hs
    rw [hs]
    exact Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) s
  · filter_upwards [Lp.coeFn_finsetSum Finset.univ fun c : σ.range ↦ (hmem c).toLp _,
      Lp.coeFn_normLp φ, hu] with s h₁ h₂ h₃
    rw [h₁, h₂, Finset.sum_apply]
    simp only [h₃]
    exact sum_range_indicator_preimage_apply σ (fun _ x ↦ x) (fun _ ↦ rfl) _ s
  · filter_upwards [hσ.coeFn_toLp, Lp.coeFn_finsetSum Finset.univ fun c : σ.range ↦
        (c : 𝕜) • Lp.ofRealLI 𝕜 p μ ((hmem c).toLp _), hu,
      ae_all_iff.2 fun c : σ.range ↦ Lp.coeFn_smul (c : 𝕜) (Lp.ofRealLI 𝕜 p μ ((hmem c).toLp _)),
      ae_all_iff.2 fun c : σ.range ↦ Lp.coeFn_ofRealLI (𝕜 := 𝕜) ((hmem c).toLp _)]
      with s h₁ h₂ h₃ h₄ h₅
    rw [h₁, h₂, Finset.sum_apply]
    simp only [h₄, h₅, h₃, Pi.smul_apply, smul_eq_mul]
    exact (sum_range_indicator_preimage_apply σ (fun c x ↦ c * (x : 𝕜)) (by simp)
      (fun s ↦ ‖φ s‖) s).symm

section Domination

variable {T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ν} {C : ℝ} (hq : q ≠ ∞)
  (hC : ∀ (n : ℕ) (φ : Fin n → Lp 𝕜 p μ),
      ‖∑ i, Lp.normLp (T (φ i))‖ ≤ C * ‖∑ i, Lp.normLp (φ i)‖)
include hq hC

/-- Recombining a decomposition of `v` with coefficients of modulus at most one stays below the
majorant of `v`. -/
private theorem normLp_sum_smul_le_posMajorant {ι : Type*} [Fintype ι] {u : ι → Lp ℝ p μ}
    (hu : ∀ i, 0 ≤ u i) {v : Lp ℝ p μ} (hv : ∑ i, u i = v) {c : ι → 𝕜} (hc : ∀ i, ‖c i‖ ≤ 1) :
    Lp.normLp (T (∑ i, c i • Lp.ofRealLI 𝕜 p μ (u i))) ≤ posMajorant T v := by
  have hv0 : 0 ≤ v := hv ▸ Finset.sum_nonneg fun i _ ↦ hu i
  refine le_trans ?_ (le_posMajorant hq hC hv0 (sum_mem_decompositionSums hu hv))
  rw [map_sum]
  refine (Lp.normLp_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [map_smul, Lp.normLp_smul]
  exact smul_le_of_le_one_left (Lp.normLp_nonneg _) (hc i)

/-- **Domination.** `|T φ| ≤ D |φ|` for the majorant `D`, proved by approximating the phase of `φ`
by simple functions with values in the closed unit ball. -/
private theorem normLp_le_posMajorant (hp : p ≠ ∞) (φ : Lp 𝕜 p μ) :
    Lp.normLp (T φ) ≤ posMajorant T (Lp.normLp φ) := by
  -- The phase `φ / |φ|` and simple approximations `σ n` of it in the closed unit ball.
  set sgn : 𝕜 → 𝕜 := fun z ↦ z * ((‖z‖⁻¹ : ℝ) : 𝕜)
  have hsgn : Measurable sgn := by fun_prop
  have hsgn₁ (z : 𝕜) : sgn z ∈ Metric.closedBall (0 : 𝕜) 1 := by
    rcases eq_or_ne z 0 with rfl | hz
    · simp [sgn]
    · simp [sgn, norm_mul, hz]
  have hsgn_mul (z : 𝕜) : sgn z * (‖z‖ : 𝕜) = z := by
    rcases eq_or_ne z 0 with rfl | hz
    · simp [sgn]
    · rw [mul_assoc, ← RCLike.ofReal_mul, inv_mul_cancel₀ (norm_ne_zero_iff.2 hz),
        RCLike.ofReal_one, mul_one]
  have hφm : Measurable fun s ↦ sgn (φ s) := hsgn.comp (Lp.stronglyMeasurable φ).measurable
  have h0 : (0 : 𝕜) ∈ Metric.closedBall (0 : 𝕜) 1 := Metric.mem_closedBall_self zero_le_one
  set σ : ℕ → SimpleFunc S 𝕜 := fun n ↦ SimpleFunc.approxOn (fun s ↦ sgn (φ s)) hφm
    (Metric.closedBall 0 1) 0 h0 n
  have hσ₁ (n : ℕ) (s : S) : ‖σ n s‖ ≤ 1 := by
    simpa using SimpleFunc.approxOn_mem hφm h0 n s
  -- The functions `s ↦ σ n s * |φ s|` are dominated by `|φ|` and tend to `φ`.
  set us : ℕ → S → 𝕜 := fun n s ↦ σ n s * (‖φ s‖ : 𝕜)
  have hle (n : ℕ) : ∀ᵐ s ∂μ, ‖us n s‖ ≤ ‖φ s‖ := Eventually.of_forall fun s ↦ by
    simpa [us, norm_mul] using mul_le_of_le_one_left (norm_nonneg (φ s)) (hσ₁ n s)
  have hus (n : ℕ) : MemLp (us n) p μ :=
    (Lp.memLp φ).of_le ((σ n).stronglyMeasurable.aestronglyMeasurable.mul
      ((RCLike.continuous_ofReal.comp continuous_norm).comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable φ))) (hle n)
  have hlim : Tendsto (fun n ↦ (hus n).toLp (us n)) atTop (𝓝 φ) :=
    TauCeti.tendsto_toLp_of_ae_tendsto_of_norm_le hp hus (Eventually.of_forall
      fun _ ↦ rfl) hle (Eventually.of_forall fun s ↦ by
        simpa [us, hsgn_mul] using (SimpleFunc.tendsto_approxOn hφm h0
          (subset_closure (hsgn₁ (φ s)))).mul_const ((‖φ s‖ : 𝕜)))
  -- Each approximation recombines the decomposition of `|φ|` along the level sets of `σ n`.
  have hbound (n : ℕ) : Lp.normLp (T ((hus n).toLp (us n))) ≤ posMajorant T (Lp.normLp φ) := by
    obtain ⟨u, hu, hsum, heq⟩ := exists_toLp_simpleFunc_mul_eq (σ n) φ (hus n)
    rw [heq]
    refine normLp_sum_smul_le_posMajorant hq hC hu hsum fun c ↦ ?_
    obtain ⟨s, hs⟩ := SimpleFunc.mem_range.1 c.property
    rw [← hs]
    exact hσ₁ n s
  exact le_of_tendsto' ((Lp.continuous_normLp.comp T.continuous).tendsto φ |>.comp hlim) hbound

end Domination

/-- **Positive majorants from the `ℓ¹` bound.** For `1 ≤ p, q < ∞`, if `T : Lᵖ(μ) → L^q(ν)`
satisfies `‖∑ᵢ |T φᵢ|‖ ≤ C ‖∑ᵢ |φᵢ|‖` for all finite families `φᵢ ∈ Lᵖ(μ)`, with `C ≥ 0`, then
there is a positive real operator `D : Lᵖ(μ; ℝ) → L^q(ν; ℝ)` with `‖D‖ ≤ C` and `|T φ| ≤ D |φ|`
almost everywhere for every `φ ∈ Lᵖ(μ)`. -/
theorem exists_positive_majorant_of_norm_sum_normLp_le (hp : p ≠ ∞) (hq : q ≠ ∞)
    {T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ν} {C : ℝ} (hC₀ : 0 ≤ C)
    (hC : ∀ (n : ℕ) (φ : Fin n → Lp 𝕜 p μ),
      ‖∑ i, Lp.normLp (T (φ i))‖ ≤ C * ‖∑ i, Lp.normLp (φ i)‖) :
    ∃ D : Lp ℝ p μ →L[ℝ] Lp ℝ q ν, D.IsPositiveOnLp ∧ ‖D‖ ≤ C ∧
      ∀ φ : Lp 𝕜 p μ, ∀ᵐ t ∂ν, ‖T φ t‖ ≤ D (Lp.normLp φ) t := by
  refine ⟨majorant hq hC, isPositiveOnLp_iff.2 fun f hf ↦ ?_,
    LinearMap.mkContinuous_norm_le _ hC₀ _, fun φ ↦ ?_⟩
  · have hf' : 0 ≤ f := (Lp.coeFn_nonneg f).1 hf
    rw [majorant_apply, majorantₗ_of_nonneg hq hC hf']
    exact (Lp.coeFn_nonneg _).2 (posMajorant_nonneg hq hC hf')
  · have hle := (Lp.coeFn_le _ _).2 (normLp_le_posMajorant hq hC hp φ)
    rw [← majorantₗ_of_nonneg hq hC (Lp.normLp_nonneg φ), ← majorant_apply hq hC] at hle
    filter_upwards [hle, Lp.coeFn_normLp (T φ)] with t ht ht'
    rwa [ht'] at ht

/-- **Positive majorants from `ℓ¹`-valued extensions.** For `1 ≤ p, q < ∞`, if
`T : Lᵖ(μ) → L^q(ν)` has a tensor extension to `ℓ¹ = L¹(ℕ, count)`, then there is a positive real
operator `D : Lᵖ(μ; ℝ) → L^q(ν; ℝ)` with `‖D‖ ≤ ‖T_{ℓ¹}‖` and `|T φ| ≤ D |φ|` almost everywhere for
every `φ ∈ Lᵖ(μ)`. Here `T_{ℓ¹}` is `T.tensorExtension ℓ¹`, the unique extension since `p < ∞`. -/
theorem HasTensorExtension.exists_positive_majorant (hp : p ≠ ∞) (hq : q ≠ ∞)
    {T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ν} (h : T.HasTensorExtension (Lp 𝕜 1 (Measure.count : Measure ℕ))) :
    ∃ D : Lp ℝ p μ →L[ℝ] Lp ℝ q ν, D.IsPositiveOnLp ∧
      ‖D‖ ≤ ‖T.tensorExtension (Lp 𝕜 1 (Measure.count : Measure ℕ))‖ ∧
      ∀ φ : Lp 𝕜 p μ, ∀ᵐ t ∂ν, ‖T φ t‖ ≤ D (Lp.normLp φ) t :=
  exists_positive_majorant_of_norm_sum_normLp_le hp hq (norm_nonneg _)
    fun _ φ ↦ h.norm_sum_normLp_le φ

end ContinuousLinearMap
