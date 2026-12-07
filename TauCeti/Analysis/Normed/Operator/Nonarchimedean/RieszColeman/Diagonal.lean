/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.Nonarchimedean.RieszColeman.FiniteSlope
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Diagonal
import TauCeti.Analysis.Normed.Group.NullFamily
import TauCeti.Analysis.Normed.Operator.Nonarchimedean.RieszColeman.UnitRoot
import TauCeti.Analysis.Normed.Operator.RowCompact.Diagonal
import TauCeti.LinearAlgebra.Matrix.Charpoly.Reverse
import TauCeti.NumberTheory.NewtonPolygon.Factorization
import TauCeti.RingTheory.Valuation.NormNormalization

/-!
# Finite-slope summands of diagonal operators

Let `K` be a complete ultrametric field whose norm comes from a real additive valuation `v` with
base `b > 1`, and let `u = diag (d i)` be the diagonal operator on `C₀(ι, K)` of a family `d`
tending to zero along the cofinite filter. For a real cutoff `h`, the coordinates with
`v (d i) ≤ h` form a finite set `T`, and `u` is block diagonal for the splitting of `C₀(ι, K)`
into the finite block `K ^ T` and the coordinates outside `T`. On the block `u` is invertible with
determinant `∏ i ∈ T, (1 - d i X)`, all of whose slopes are at most `h`, while on the complement
`u` has operator norm less than `b ^ (-h)` and therefore no slopes at most `h`. Hence:

* the polynomial factor `Q_(≤h)` of the slope factorisation of the Fredholm series `H_u` at the
  cutoff `h` is `∏ᶠ i with v (d i) ≤ h, (1 - d i X)`;
* the multiplicity of a slope `σ` of `H_u` is the number of indices with `v (d i) = σ`;
* the finite-slope projector at `h`, whose range is `M_(≤h)`, is the coordinate projection onto
  the indices with `v (d i) ≤ h`;
* the projector of a pure-slope factor of slope `σ`, whose range is the pure-slope summand
  `M_(=σ)`, is the coordinate projection onto the indices with `v (d i) = σ`.

No ordering of the entries is assumed, and slopes may have any finite multiplicity. These are the
basic examples of finite-slope decompositions: for `diag (p ^ i)` on `C₀(ℕ, ℚ_p)` the summand
`M_(≤h)` is spanned by the `e i` with `i ≤ h`.

## Main results

* `ZeroAtInftyContinuousMap.eq_finprod_of_isEntirePreparation_diagonalCLM`: the polynomial factor
  of the slope factorisation at `h` is `∏ᶠ i with v (d i) ≤ h, (1 - d i X)`.
* `ZeroAtInftyContinuousMap.newtonSlopeMultiplicity_charPowerSeries_diagonalCLM`: slope
  multiplicities count the entries of each valuation.
* `ZeroAtInftyContinuousMap.eq_indicatorCLM_of_isEntirePreparation_diagonalCLM`: the finite-slope
  projector at `h` is the coordinate projection onto `{i | v (d i) ≤ h}`.
* `ZeroAtInftyContinuousMap.eq_indicatorCLM_of_dvd_diagonalCLM`: the pure-slope projector of
  slope `σ` is the coordinate projection onto `{i | v (d i) = σ}`.

## References

* J.-P. Serre, *Endomorphismes complètement continus des espaces de Banach p-adiques*,
  Publ. Math. IHÉS **12** (1962), 69–85, §§5 and 7.
* R. Coleman, *p-adic Banach spaces and families of modular forms*, Invent. Math. **127** (1997),
  417–479, Appendix A.
-/

public section

open Filter Topology Polynomial ContinuousLinearMap
open PowerSeries (IsEntire)
open TauCeti.PowerSeries (IsEntirePreparation)
open scoped ZeroAtInfty BoundedContinuousFunction PowerSeries

namespace ZeroAtInftyContinuousMap

variable {ι K : Type*} [TopologicalSpace ι] [DiscreteTopology ι] [NontriviallyNormedField K]

section Block

/-! ### The finite coordinate block -/

variable (K) [DecidableEq ι] (T : Finset ι)

/-- The inclusion of the coordinates in `T` into `C₀(ι, K)`. -/
private noncomputable def blockIncl : (T → K) →L[K] C₀(ι, K) :=
  ⟨Fintype.linearCombination K fun t : T ↦ single (t : ι) (1 : K),
    (Fintype.linearCombination K _).continuous_on_pi⟩

/-- The restriction of `C₀(ι, K)` to the coordinates in `T`. -/
private noncomputable def blockRestr : C₀(ι, K) →L[K] (T → K) :=
  ContinuousLinearMap.pi fun t : T ↦ evalCLM K (t : ι)

variable {K T}

private theorem blockIncl_apply (x : T → K) (i : ι) :
    blockIncl K T x i = if h : i ∈ T then x ⟨i, h⟩ else 0 := by
  rw [blockIncl, coe_mk', Fintype.linearCombination_apply, ← evalCLM_apply (𝕜 := K) i, map_sum]
  simp only [evalCLM_apply, smul_single_one, single_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨i, h⟩] <;> grind
  · exact Finset.sum_eq_zero fun t _ ↦ by grind

private theorem blockIncl_comp_blockRestr :
    (blockIncl K T).comp (blockRestr K T) = indicatorCLM K (T : Set ι) := by
  ext f i
  by_cases hi : i ∈ T <;> simp [blockIncl_apply, blockRestr, hi]

private theorem blockRestr_comp_blockIncl :
    (blockRestr K T).comp (blockIncl K T) = .id K (T → K) := by
  ext x t
  simp [blockIncl_apply, blockRestr]

/-- The finite block and the complementary coordinates split `C₀(ι, K)`. -/
private theorem blockIncl_comp_blockRestr_add :
    (blockIncl K T).comp (blockRestr K T) +
      (indicatorCLM K (T : Set ι)ᶜ).comp (indicatorCLM K (T : Set ι)ᶜ) = .id K C₀(ι, K) := by
  rw [blockIncl_comp_blockRestr]
  ext f i
  by_cases hi : i ∈ T <;> simp [hi]

variable (d : ι →ᵇ K)

private theorem indicatorCLM_compl_comp_diagonalCLM_comp_blockIncl :
    (indicatorCLM K (T : Set ι)ᶜ).comp ((diagonalCLM d).comp (blockIncl K T)) = 0 := by
  ext x i
  by_cases hi : i ∈ T <;> simp [hi, blockIncl_apply]

omit [DecidableEq ι] in
private theorem blockRestr_comp_diagonalCLM_comp_indicatorCLM_compl :
    (blockRestr K T).comp ((diagonalCLM d).comp (indicatorCLM K (T : Set ι)ᶜ)) = 0 := by
  ext x t
  simp [blockRestr]

private theorem blockRestr_comp_diagonalCLM_comp_blockIncl_apply (x : T → K) (t : T) :
    (blockRestr K T).comp ((diagonalCLM d).comp (blockIncl K T)) x t = x t * d t := by
  simp [blockRestr, blockIncl_apply]

/-- On the finite block, `det (1 - X u) = ∏ i ∈ T, (1 - d i X)`. -/
private theorem projectiveCharpolyRev_block :
    ((blockRestr K T).comp ((diagonalCLM d).comp (blockIncl K T)) :
      (T → K) →ₗ[K] (T → K)).projectiveCharpolyRev = ∏ i ∈ T, (1 - C (d i) * X) := by
  rw [LinearMap.projectiveCharpolyRev_eq_reverse_charpoly,
    (Pi.basisFun K T).reverse_charpoly_of_apply _ (fun t ↦ d t) fun t ↦ ?_]
  · exact Finset.prod_coe_sort T fun i ↦ 1 - C (d i) * X
  ext t'
  rw [Pi.basisFun_apply, coe_coe, blockRestr_comp_diagonalCLM_comp_blockIncl_apply]
  by_cases h : t' = t <;> simp [h]

/-- On the finite block, `u` is invertible when its entries there are nonzero. -/
private theorem isUnit_block (hd : ∀ i ∈ T, d i ≠ 0) :
    IsUnit ((blockRestr K T).comp ((diagonalCLM d).comp (blockIncl K T)) :
      (T → K) →ₗ[K] (T → K)) := by
  have hinj : Function.Injective
      ((blockRestr K T).comp ((diagonalCLM d).comp (blockIncl K T)) : (T → K) →ₗ[K] (T → K)) :=
    fun x y hxy ↦ funext fun t ↦ by
      have := congrFun hxy t
      simp only [coe_coe, blockRestr_comp_diagonalCLM_comp_blockIncl_apply] at this
      exact mul_right_cancel₀ (hd t t.property) this
  exact (Module.End.isUnit_iff _).2 ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩

omit [DecidableEq ι] in
/-- Off the finite block, `u` has operator norm less than `c` when its entries there do. -/
private theorem norm_compl_lt (hd : Tendsto d cofinite (𝓝 0)) {c : ℝ} (hc : 0 < c)
    (hT : ∀ i ∉ T, ‖d i‖ < c) :
    ‖(indicatorCLM K (T : Set ι)ᶜ).comp ((diagonalCLM d).comp (indicatorCLM K (T : Set ι)ᶜ))‖ <
      c := by
  classical
  -- The entries off `T` form a null family, so their norms attain a maximum `c' < c`.
  let f : ι → K := fun i ↦ if i ∈ T then 0 else d i
  have hf : Tendsto f cofinite (𝓝 0) :=
    hd.congr' <| T.finite_toSet.eventually_cofinite_notMem.mono fun i hi ↦ by
      simp [f, Finset.mem_coe.not.1 hi]
  obtain ⟨c', hc'0, hc'c, hc'⟩ : ∃ c', 0 ≤ c' ∧ c' < c ∧ ∀ i, ‖f i‖ ≤ c' := by
    rcases isEmpty_or_nonempty ι with hι | hι
    · exact ⟨0, le_rfl, hc, fun i ↦ isEmptyElim i⟩
    obtain ⟨i₀, hi₀⟩ := hf.exists_forall_norm_le
    refine ⟨‖f i₀‖, norm_nonneg _, ?_, hi₀⟩
    by_cases h : i₀ ∈ T
    · simpa [f, h] using hc
    · simpa [f, h] using hT i₀ h
  refine (opNorm_le_bound _ hc'0 fun x ↦ (norm_le (by positivity)).2 fun i ↦ ?_).trans_lt hc'c
  by_cases hi : i ∈ T
  · rw [comp_apply, coe_indicatorCLM, Set.indicator_of_notMem (by simpa using hi), norm_zero]
    positivity
  · have := hc' i
    simp only [f, hi] at this
    simpa [hi, norm_mul, mul_comm] using
      mul_le_mul (norm_coe_le_norm x i) this (norm_nonneg _) (norm_nonneg _)

end Block

section Valuation

variable [IsUltrametricDist K] [CompleteSpace K] (v : AddValuation K (WithTop ℝ)) {b : ℝ}
  (hb : 1 < b) (hv : ∀ x ≠ 0, ‖x‖ = b ^ (-(v x).untop₀)) {d : ι →ᵇ K}

include hb hv

omit [CompleteSpace K] in
/-- An entry has valuation at most `h` exactly when its norm is at least `b ^ (-h)`. -/
private theorem le_coe_iff (x : K) (h : ℝ) : v x ≤ h ↔ b ^ (-h) ≤ ‖x‖ := by
  rw [AddValuation.eq_ofNorm_of_norm_eq_rpow v hb hv]
  exact AddValuation.ofNorm_le_coe_iff hb

omit [DiscreteTopology ι] [CompleteSpace K] in
/-- Only finitely many entries of a null family have valuation at most `h`. -/
private theorem finite_setOf_le (hd : Tendsto d cofinite (𝓝 0)) (h : ℝ) :
    {i | v (d i) ≤ h}.Finite := by
  have hpos : 0 < b ^ (-h) := Real.rpow_pos_of_pos (zero_lt_one.trans hb) _
  refine (eventually_cofinite.1 ((tendsto_zero_iff_norm_tendsto_zero.1 hd).eventually
    (gt_mem_nhds hpos))).subset fun i hi ↦ ?_
  simpa [le_coe_iff v hb hv] using hi

omit [DiscreteTopology ι] [IsUltrametricDist K] [CompleteSpace K] hb hv in
/-- The slopes of `∏ i ∈ T, (1 - d i X)` are the valuations of the nonzero entries `d i`. -/
private theorem newtonSlopes_prod (T : Finset ι) (hT : ∀ i ∈ T, d i ≠ 0) :
    (∏ i ∈ T, (1 - C (d i) * X)).newtonSlopes v = ∑ i ∈ T, {(v (d i)).untop₀} := by
  have hv0 : ∀ x, v x = ⊤ → x = 0 := fun _ ↦ v.top_iff.mp
  rw [Polynomial.newtonSlopes_prod v T _ fun i _ ↦ newtonPolygon_ne_top_of_ne_zero hv0
    fun h ↦ by simpa using congrArg (fun p : K[X] ↦ p.coeff 0) h]
  exact Finset.sum_congr rfl fun i hi ↦
    newtonSlopes_one_sub_C_mul_X v (v.ne_top_iff.mpr (hT i hi))

omit hb hv in
/-- The Fredholm series of `diag (d i)` is the determinant of any finite block times the Fredholm
series of the complementary block. -/
private theorem charPowerSeries_diagonalCLM_eq_mul (hd : Tendsto d cofinite (𝓝 0))
    (T : Finset ι) :
    (diagonalCLM d).charPowerSeries = (∏ i ∈ T, (1 - C (d i) * X) : K[X]) *
      ((indicatorCLM K (T : Set ι)ᶜ).comp
        ((diagonalCLM d).comp (indicatorCLM K (T : Set ι)ᶜ))).charPowerSeries := by
  classical
  have hu : (diagonalCLM d).IsPrCompact :=
    isPrCompact_iff_isRowCompact.2 (isRowCompact_diagonalCLM hd)
  have hC := hu.hasPr_source
  rw [← projectiveCharpolyRev_block (T := T) d]
  exact TauCeti.charPowerSeries_eq_projectiveCharpolyRev_mul_of_split hu
    (hC.of_retract _ _ blockRestr_comp_blockIncl) hC _ _ _ _ blockIncl_comp_blockRestr_add
    (indicatorCLM_compl_comp_diagonalCLM_comp_blockIncl (T := T) d)

omit [DiscreteTopology ι] [IsUltrametricDist K] [CompleteSpace K] hb hv in
private theorem coeff_zero_prod (T : Finset ι) : (∏ i ∈ T, (1 - C (d i) * X)).coeff 0 = 1 := by
  simp [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]

/-- The coordinate splitting at the finite set `T` of entries of valuation at most `h` gives the
slope factorisation of the Fredholm series at `h`: its polynomial factor is the determinant
`∏ i ∈ T, (1 - d i X)` of the finite block, and its entire factor is the Fredholm series of the
complementary block. -/
private theorem isEntirePreparation_block (hd : Tendsto d cofinite (𝓝 0)) (h : ℝ) (T : Finset ι)
    (hT : ∀ i, i ∈ T ↔ v (d i) ≤ h) :
    IsEntirePreparation (b ^ h)
      (∑ᶠ σ ∈ Set.Iic h, (diagonalCLM d).charPowerSeries.newtonSlopeMultiplicity v σ)
      (diagonalCLM d).charPowerSeries (∏ i ∈ T, (1 - C (d i) * X))
      ((indicatorCLM K (T : Set ι)ᶜ).comp
        ((diagonalCLM d).comp (indicatorCLM K (T : Set ι)ᶜ))).charPowerSeries := by
  classical
  have hu : (diagonalCLM d).IsPrCompact :=
    isPrCompact_iff_isRowCompact.2 (isRowCompact_diagonalCLM hd)
  have hT0 : ∀ i ∈ T, d i ≠ 0 := fun i hi h0 ↦ by simpa [h0] using (hT i).1 hi
  have hpos : 0 < b ^ (-h) := Real.rpow_pos_of_pos (zero_lt_one.trans hb) _
  have hC := hu.hasPr_source
  have hcompl := (hu.comp_clm (indicatorCLM K (T : Set ι)ᶜ) hC).clm_comp
    (indicatorCLM K (T : Set ι)ᶜ) hC
  rw [← projectiveCharpolyRev_block (T := T) d]
  refine hu.isEntirePreparation_of_split v hb hv
    (hC.of_retract _ _ blockRestr_comp_blockIncl) hC _ _ _ _ blockIncl_comp_blockRestr_add
    (indicatorCLM_compl_comp_diagonalCLM_comp_blockIncl (T := T) d) (fun σ hσ ↦ ?_) fun σ hσ ↦ ?_
  · -- The slopes of the finite block are the valuations `v (d i) ≤ h`, `i ∈ T`.
    rw [projectiveCharpolyRev_block, newtonSlopes_prod v T hT0] at hσ
    obtain ⟨i, hi, hσi⟩ := Multiset.mem_sum.1 hσ
    rw [Multiset.mem_singleton.1 hσi, ← WithTop.coe_le_coe,
      WithTop.coe_untop₀_of_ne_top (v.ne_top_iff.mpr (hT0 i hi))]
    exact (hT i).1 hi
  · -- Off `T` the operator norm is less than `b ^ (-h)`, which excludes slopes at most `h`.
    by_contra hne
    have hlt := norm_compl_lt (T := T) d hd hpos fun i hi ↦ not_le.1 fun hle ↦
      hi ((hT i).2 ((le_coe_iff v hb hv _ h).2 hle))
    have := hcompl.rpow_neg_le_norm v hb hv hne
    linarith [Real.rpow_le_rpow_of_exponent_le hb.le (neg_le_neg hσ)]

/-- **The finite-slope factor of a diagonal operator.** Let `d` be a null family. The polynomial
factor of the normalised entire preparation of the Fredholm series of `diag (d i)` at `b ^ h`, in
the degree `N_h` of slopes at most `h`, is `∏ᶠ i with v (d i) ≤ h, (1 - d i X)`. -/
theorem eq_finprod_of_isEntirePreparation_diagonalCLM (hd : Tendsto d cofinite (𝓝 0)) {h : ℝ}
    {Q : K[X]} {S : K⟦X⟧}
    (hQS : IsEntirePreparation (b ^ h)
      (∑ᶠ σ ∈ Set.Iic h, (diagonalCLM d).charPowerSeries.newtonSlopeMultiplicity v σ)
      (diagonalCLM d).charPowerSeries Q S) :
    Q = ∏ᶠ i ∈ {i | v (d i) ≤ h}, (1 - C (d i) * X) := by
  classical
  have hfin := finite_setOf_le v hb hv hd h
  have hu : (diagonalCLM d).IsPrCompact :=
    isPrCompact_iff_isRowCompact.2 (isRowCompact_diagonalCLM hd)
  rw [finprod_mem_eq_finite_toFinset_prod _ hfin]
  exact (hQS.unique (isEntirePreparation_block v hb hv hd h hfin.toFinset fun i ↦ by simp)
    (hu.isMulDistinguished_finsum_newtonSlopeMultiplicity v hb hv h)
    (Real.rpow_pos_of_pos (zero_lt_one.trans hb) h)).1

/-- **Slopes of a diagonal operator.** For a null family `d`, the multiplicity of a slope `σ` of
the Fredholm series of `diag (d i)` is the number of entries of valuation `σ`. -/
theorem newtonSlopeMultiplicity_charPowerSeries_diagonalCLM (hd : Tendsto d cofinite (𝓝 0))
    (σ : ℝ) :
    (diagonalCLM d).charPowerSeries.newtonSlopeMultiplicity v σ = {i | v (d i) = σ}.ncard := by
  classical
  have hfin := finite_setOf_le v hb hv hd σ
  set T := hfin.toFinset
  have hT0 : ∀ i ∈ T, d i ≠ 0 := fun i hi h0 ↦ by simp [T, h0] at hi
  have hQS := isEntirePreparation_block v hb hv hd σ T fun i ↦ by simp [T]
  have hcount := hQS.newtonSlopeMultiplicity_left v hb hv
    (isPrCompact_iff_isRowCompact.2 (isRowCompact_diagonalCLM hd)
      |>.isMulDistinguished_finsum_newtonSlopeMultiplicity v hb hv σ).toIsDistinguished σ
  simp only [le_refl, ↓reduceIte, Polynomial.newtonSlopeMultiplicity_coe,
    newtonSlopes_prod v T hT0, Multiset.count_sum'] at hcount
  have hset : {i | v (d i) = σ} = ↑(T.filter fun i ↦ (v (d i)).untop₀ = σ) := by
    ext i
    simp only [Set.mem_ofPred_eq, Finset.coe_filter, T, Set.Finite.mem_toFinset]
    refine ⟨fun hi ↦ ⟨hi.le, by simp [hi]⟩, fun ⟨hle, hi⟩ ↦ ?_⟩
    rw [← hi, WithTop.coe_untop₀_of_ne_top (ne_top_of_le_ne_top WithTop.coe_ne_top hle)]
  rw [← hcount, hset, Set.ncard_coe_finset, Finset.card_filter]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Multiset.count_singleton, eq_comm]

omit hb hv in
/-- If the determinant `∏ i ∈ T, (1 - d i X)` of a finite block of nonzero entries is coprime to
the Fredholm series `S` of the complementary block, the Riesz–Coleman projection of `diag (d i)`
for it is the coordinate projection onto `T`. -/
private theorem eq_indicatorCLM_of_isCoprime (hd : Tendsto d cofinite (𝓝 0)) (T : Finset ι)
    (hT0 : ∀ i ∈ T, d i ≠ 0) {S : K⟦X⟧} (hS : S.IsEntire)
    (hSeq : ((indicatorCLM K (T : Set ι)ᶜ).comp
      ((diagonalCLM d).comp (indicatorCLM K (T : Set ι)ᶜ))).charPowerSeries = S)
    (hcop : IsCoprime (IsEntire.polynomialHom (∏ i ∈ T, (1 - C (d i) * X)))
      ⟨S, IsEntire.mem_subring.mpr hS⟩) {E : C₀(ι, K) →L[K] C₀(ι, K)}
    (hE : IsRieszColemanProjection (diagonalCLM d) (∏ i ∈ T, (1 - C (d i) * X)) E) :
    E = indicatorCLM K (T : Set ι) := by
  classical
  have hu : (diagonalCLM d).IsPrCompact :=
    isPrCompact_iff_isRowCompact.2 (isRowCompact_diagonalCLM hd)
  have hC := hu.hasPr_source
  subst hSeq
  rw [← projectiveCharpolyRev_block (T := T) d] at hE hcop
  rw [← blockIncl_comp_blockRestr]
  exact hu.eq_comp_of_split_of_isCoprime (hC.of_retract _ _ blockRestr_comp_blockIncl) hC _ _ _ _
    blockIncl_comp_blockRestr_add (indicatorCLM_compl_comp_diagonalCLM_comp_blockIncl (T := T) d)
    (blockRestr_comp_diagonalCLM_comp_indicatorCLM_compl (T := T) d) (isUnit_block d hT0) hcop hE

/-- **The finite-slope projector of a diagonal operator.** Let `d` be a null family, and let `E`
be the Riesz–Coleman projection of `diag (d i)` for the polynomial factor of the normalised entire
preparation of its Fredholm series at `b ^ h`, in the degree `N_h` of slopes at most `h`. Then `E`
is the coordinate projection onto the indices with `v (d i) ≤ h`: the finite-slope summand
`M_(≤h)` is spanned by the corresponding coordinate vectors. -/
theorem eq_indicatorCLM_of_isEntirePreparation_diagonalCLM (hd : Tendsto d cofinite (𝓝 0))
    {h : ℝ} {Q : K[X]} {S : K⟦X⟧} {E : C₀(ι, K) →L[K] C₀(ι, K)}
    (hQS : IsEntirePreparation (b ^ h)
      (∑ᶠ σ ∈ Set.Iic h, (diagonalCLM d).charPowerSeries.newtonSlopeMultiplicity v σ)
      (diagonalCLM d).charPowerSeries Q S)
    (hE : IsRieszColemanProjection (diagonalCLM d) Q E) :
    E = indicatorCLM K {i | v (d i) ≤ h} := by
  classical
  have hfin := finite_setOf_le v hb hv hd h
  have hu : (diagonalCLM d).IsPrCompact :=
    isPrCompact_iff_isRowCompact.2 (isRowCompact_diagonalCLM hd)
  have hT := isEntirePreparation_block v hb hv hd h hfin.toFinset fun i ↦ by simp
  obtain ⟨rfl, rfl⟩ := hQS.unique hT
    (hu.isMulDistinguished_finsum_newtonSlopeMultiplicity v hb hv h)
    (Real.rpow_pos_of_pos (zero_lt_one.trans hb) h)
  rw [← hfin.coe_toFinset]
  exact eq_indicatorCLM_of_isCoprime hd _ (fun i hi h0 ↦ by simp [h0] at hi) hT.isEntire rfl
    (hT.isCoprime (hu.isMulDistinguished_finsum_newtonSlopeMultiplicity v hb hv h)
      (Real.rpow_pos_of_pos (zero_lt_one.trans hb) h)) hE

omit [DiscreteTopology ι] [IsUltrametricDist K] [CompleteSpace K] hb hv in
/-- Every slope of the factor of `∏ i ∈ T, (1 - d i X)` over the entries of valuation `σ` is
`σ`. -/
private theorem forall_mem_newtonSlopes_prod_filter_eq (T : Finset ι) (hT0 : ∀ i ∈ T, d i ≠ 0)
    (σ : ℝ) :
    ∀ s ∈ (∏ i ∈ T.filter (fun i ↦ v (d i) = σ), (1 - C (d i) * X)).newtonSlopes v, s = σ := by
  intro s hs
  rw [newtonSlopes_prod v _ fun i hi ↦ hT0 i (Finset.mem_filter.1 hi).1] at hs
  obtain ⟨i, hi, hs⟩ := Multiset.mem_sum.1 hs
  rw [Multiset.mem_singleton.1 hs, (Finset.mem_filter.1 hi).2, WithTop.untop₀_coe]

omit [DiscreteTopology ι] [IsUltrametricDist K] [CompleteSpace K] hb hv in
/-- No slope of the factor of `∏ i ∈ T, (1 - d i X)` over the entries of valuation other than `σ`
is `σ`. -/
private theorem forall_mem_newtonSlopes_prod_filter_ne (T : Finset ι) (hT0 : ∀ i ∈ T, d i ≠ 0)
    (σ : ℝ) :
    ∀ s ∈ (∏ i ∈ T.filter (fun i ↦ ¬v (d i) = σ), (1 - C (d i) * X)).newtonSlopes v, s ≠ σ := by
  intro s hs heq
  have hT0' : ∀ i ∈ T.filter (fun i ↦ ¬v (d i) = σ), d i ≠ 0 :=
    fun i hi ↦ hT0 i (Finset.mem_filter.1 hi).1
  rw [newtonSlopes_prod v _ hT0'] at hs
  obtain ⟨i, hi, hs⟩ := Multiset.mem_sum.1 hs
  refine (Finset.mem_filter.1 hi).2 ?_
  rw [← heq, Multiset.mem_singleton.1 hs,
    WithTop.coe_untop₀_of_ne_top (v.ne_top_iff.mpr (hT0' i hi))]

omit [DiscreteTopology ι] [IsUltrametricDist K] [CompleteSpace K] hb hv in
/-- `∏ i ∈ T, (1 - d i X)` has degree `#T` when the entries `d i`, `i ∈ T`, are nonzero. -/
private theorem natDegree_prod_one_sub (T : Finset ι) (hT0 : ∀ i ∈ T, d i ≠ 0) :
    (∏ i ∈ T, (1 - C (d i) * X)).natDegree = T.card := by
  have hlin (i : ι) (hi : i ∈ T) : (1 - C (d i) * X).natDegree = 1 := by
    rw [show (1 : K[X]) - C (d i) * X = C (-d i) * X + C 1 by simp [sub_eq_neg_add]]
    exact natDegree_linear (neg_ne_zero.2 (hT0 i hi))
  rw [Polynomial.natDegree_prod _ _ fun i hi h0 ↦ by simpa [h0] using hlin i hi,
    Finset.sum_congr rfl hlin, Finset.card_eq_sum_ones]

omit [DiscreteTopology ι] [IsUltrametricDist K] [CompleteSpace K] hb hv in
/-- A factor `g` of `∏ i ∈ T, (1 - d i X)` whose slopes all equal `σ` divides the factor over the
entries of valuation `σ`, which is coprime to the remaining factor. -/
private theorem dvd_prod_filter_of_dvd (T : Finset ι) (hT0 : ∀ i ∈ T, d i ≠ 0) {σ : ℝ}
    {g : K[X]} (hgT : g ∣ ∏ i ∈ T, (1 - C (d i) * X)) (hg : ∀ s ∈ g.newtonSlopes v, s = σ) :
    g ∣ ∏ i ∈ T.filter (fun i ↦ v (d i) = σ), (1 - C (d i) * X) := by
  rw [← Finset.prod_filter_mul_prod_filter_not T (fun i ↦ v (d i) = σ)] at hgT
  have hc1 := coeff_zero_prod (d := d) (T.filter fun i ↦ ¬v (d i) = σ)
  have hgne : g ≠ 0 := by
    rintro rfl
    simpa [coeff_zero_prod] using congrArg (fun p : K[X] ↦ p.coeff 0) (zero_dvd_iff.1 hgT)
  refine (isCoprime_of_disjoint_newtonSlopes v hgne (fun h0 ↦ by simp [h0] at hc1)
    (by simp [hc1]) (Multiset.disjoint_left.2 fun hs₁ hs₂ ↦
      forall_mem_newtonSlopes_prod_filter_ne v T hT0 σ _ hs₂ (hg _ hs₁))).dvd_of_dvd_mul_right hgT

/-- In the slope factorisation at `b ^ h`, with `T` the entries of valuation at most `h`, the
factor of `∏ i ∈ T, (1 - d i X)` over the entries of valuation `σ` has a Riesz–Coleman projection,
and every such projection is the coordinate projection onto those entries. -/
private theorem exists_isRieszColemanProjection_prod_filter (hd : Tendsto d cofinite (𝓝 0))
    {h : ℝ} (T : Finset ι) (hT : ∀ i, i ∈ T ↔ v (d i) ≤ h) (σ : ℝ) :
    ∃ E, IsRieszColemanProjection (diagonalCLM d)
        (∏ i ∈ T.filter (fun i ↦ v (d i) = σ), (1 - C (d i) * X)) E ∧
      E = indicatorCLM K (T.filter (fun i ↦ v (d i) = σ) : Set ι) := by
  classical
  have hu : (diagonalCLM d).IsPrCompact :=
    isPrCompact_iff_isRowCompact.2 (isRowCompact_diagonalCLM hd)
  have hT0 : ∀ i ∈ T, d i ≠ 0 := fun i hi h0 ↦ by simpa [h0] using (hT i).1 hi
  have hprep := isEntirePreparation_block v hb hv hd h T hT
  set Tσ := T.filter fun i ↦ v (d i) = σ
  have hσ0 : ∀ i ∈ Tσ, d i ≠ 0 := fun i hi ↦ hT0 i (Finset.mem_filter.1 hi).1
  have hgσc := Finset.prod_filter_mul_prod_filter_not T (fun i ↦ v (d i) = σ)
    fun i ↦ 1 - C (d i) * X
  set gσ := ∏ i ∈ Tσ, (1 - C (d i) * X)
  set c := ∏ i ∈ T.filter (fun i ↦ ¬v (d i) = σ), (1 - C (d i) * X)
  have hgσ1 : gσ.coeff 0 = 1 := coeff_zero_prod Tσ
  have hc1 : c.coeff 0 = 1 := coeff_zero_prod _
  have hgσne : gσ ≠ 0 := fun h0 ↦ by simp [h0] at hgσ1
  -- `gσ` is coprime to `c`, hence to the entire factor `c * S` of the Fredholm series.
  have hgσcop : IsCoprime gσ c := isCoprime_of_disjoint_newtonSlopes v hgσne
    (fun h0 ↦ by simp [h0] at hc1) (by simp [hc1]) (Multiset.disjoint_left.2 fun hs₁ hs₂ ↦
      forall_mem_newtonSlopes_prod_filter_ne v T hT0 σ _ hs₂
        (forall_mem_newtonSlopes_prod_filter_eq v T hT0 σ _ hs₁))
  have hcopσ := hprep.isCoprime_of_isCoprime_mul_eq
    (hu.isMulDistinguished_finsum_newtonSlopeMultiplicity v hb hv h)
    (Real.rpow_pos_of_pos (zero_lt_one.trans hb) h) hgσcop hgσc
  have hS := (PowerSeries.isEntire_coe c).mul hprep.isEntire
  have hH : (diagonalCLM d).charPowerSeries = (gσ : K⟦X⟧) * ((c : K⟦X⟧) *
      ((indicatorCLM K (T : Set ι)ᶜ).comp
        ((diagonalCLM d).comp (indicatorCLM K (T : Set ι)ᶜ))).charPowerSeries) := by
    rw [hprep.eq_mul, ← hgσc, Polynomial.coe_mul, mul_assoc]
  -- The complementary block of `Tσ` has Fredholm series `c * S`, by cancelling `gσ`.
  have hSσ := charPowerSeries_diagonalCLM_eq_mul hd Tσ
  rw [hH] at hSσ
  replace hSσ := (mul_left_cancel₀ (Polynomial.coe_eq_zero_iff.not.2 hgσne) hSσ).symm
  obtain ⟨E, hE⟩ := hu.exists_isRieszColemanProjection (leadingCoeff_ne_zero.mpr hgσne).isUnit
    hS hH hcopσ
  exact ⟨E, hE, eq_indicatorCLM_of_isCoprime hd Tσ hσ0 hS hSσ hcopσ hE⟩

/-- **Pure-slope projectors of a diagonal operator.** Let `d` be a null family, let
`H = Q * S` be the normalised entire preparation of the Fredholm series of `diag (d i)` at `b ^ h`
in the degree `N_h`, and let `σ ≤ h`. Suppose that `g ∣ Q` has only the slope `σ` and degree the
multiplicity of `σ`, as for the slope-`σ` factor of
`ContinuousLinearMap.IsPrCompact.exists_isRieszColemanProjection_pureSlope`. Then the
Riesz–Coleman projection of `diag (d i)` for `g` is the coordinate projection onto the indices with
`v (d i) = σ`: the pure-slope summand `M_(=σ)` is spanned by the corresponding coordinate vectors.
-/
theorem eq_indicatorCLM_of_dvd_diagonalCLM (hd : Tendsto d cofinite (𝓝 0)) {h σ : ℝ}
    (hσh : σ ≤ h) {Q g : K[X]} {S : K⟦X⟧} {E : C₀(ι, K) →L[K] C₀(ι, K)}
    (hQS : IsEntirePreparation (b ^ h)
      (∑ᶠ s ∈ Set.Iic h, (diagonalCLM d).charPowerSeries.newtonSlopeMultiplicity v s)
      (diagonalCLM d).charPowerSeries Q S)
    (hgQ : g ∣ Q) (hg : ∀ s ∈ g.newtonSlopes v, s = σ)
    (hgdeg : g.natDegree = (diagonalCLM d).charPowerSeries.newtonSlopeMultiplicity v σ)
    (hE : IsRieszColemanProjection (diagonalCLM d) g E) :
    E = indicatorCLM K {i | v (d i) = σ} := by
  classical
  have hfin := finite_setOf_le v hb hv hd h
  set T := hfin.toFinset
  have hu : (diagonalCLM d).IsPrCompact :=
    isPrCompact_iff_isRowCompact.2 (isRowCompact_diagonalCLM hd)
  have hT0 : ∀ i ∈ T, d i ≠ 0 := fun i hi h0 ↦ by simp [T, h0] at hi
  have hT : ∀ i, i ∈ T ↔ v (d i) ≤ h := fun i ↦ by simp [T]
  obtain ⟨rfl, -⟩ := hQS.unique (isEntirePreparation_block v hb hv hd h T hT)
    (hu.isMulDistinguished_finsum_newtonSlopeMultiplicity v hb hv h)
    (Real.rpow_pos_of_pos (zero_lt_one.trans hb) h)
  set Tσ := T.filter fun i ↦ v (d i) = σ
  have hσ0 : ∀ i ∈ Tσ, d i ≠ 0 := fun i hi ↦ hT0 i (Finset.mem_filter.1 hi).1
  have hset : {i | v (d i) = σ} = ↑Tσ := by
    ext i
    simp only [Set.mem_ofPred_eq, Finset.coe_filter, Tσ, T, Set.Finite.mem_toFinset]
    exact ⟨fun hi ↦ ⟨hi.trans_le (WithTop.coe_le_coe.2 hσh), hi⟩, And.right⟩
  -- `g` divides the slope-`σ` factor `gσ` of `Q`, and both have degree `#Tσ`.
  have hdeg : (∏ i ∈ Tσ, (1 - C (d i) * X)).natDegree ≤ g.natDegree := by
    rw [hgdeg, newtonSlopeMultiplicity_charPowerSeries_diagonalCLM v hb hv hd, hset,
      Set.ncard_coe_finset, natDegree_prod_one_sub Tσ hσ0]
  obtain ⟨Eσ, hEσ, rfl⟩ := exists_isRieszColemanProjection_prod_filter v hb hv hd T hT σ
  rw [hset]
  exact hEσ.eq_of_dvd_of_natDegree_le hE
    (leadingCoeff_ne_zero.mpr fun h0 ↦ by
      simpa [h0] using (coeff_zero_prod (d := d) (T.filter fun i ↦ v (d i) = σ)).symm).isUnit
    (dvd_prod_filter_of_dvd v T hT0 hgQ hg) hdeg

end Valuation

end ZeroAtInftyContinuousMap
