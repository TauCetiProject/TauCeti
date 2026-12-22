/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Distribution.PolydiscStage
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Matrix.Basic

/-!
# Re-expansion of power series on polydiscs along affine maps

A function analytic on a polydisc of `ℤ_pᶥ` is again analytic on every polydisc that an affine map
sends into it. In the coordinates `w` of the source, the map is `w ↦ s + t w`, coordinate by
coordinate. Substituting it into the power series `∑ₙ vⁿ • cₙ` and collecting the monomials `wʲ`
re-expands the series in the source coordinates.

* On the level of coefficients, `TauCeti.MvAnalyticStage.reexpand s t c` is the coefficient family
  of `∑ₙ (s + t w)ⁿ • cₙ` in the monomials `wʲ`, with `(s + t w)ⁿ = ∏ᵢ (sᵢ + tᵢ wᵢ) ^ nᵢ`. Its
  coefficient `∏ᵢ (nᵢ choose jᵢ) sᵢ^(nᵢ - jᵢ) tᵢ^jᵢ` is
  `TauCeti.MvAnalyticStage.reexpandScalar`, a product of the one-variable scalars
  `TauCeti.AnalyticStage.reexpandScalar`. The coefficient of `wʲ` is bounded by `∏ᵢ ‖tᵢ‖ ^ jᵢ`
  times the coefficients of degree at least `j` (`TauCeti.MvAnalyticStage.norm_reexpand_le`).
  Summing the re-expanded series at `w` gives the original series at `s + t w`
  (`TauCeti.MvAnalyticStage.hasSum_prod_pow_smul_reexpand`); the proof exchanges the order of a
  double sum, which converges because the coefficients tend to zero and the re-expansion scalars
  are `p`-adic integers.
* On the level of polydisc stages, `TauCeti.polydiscReexpand S σ s t` pulls a family of restricted
  power series on the polydisc charts `T` back along a map sending the chart `b` of `T'` affinely
  into the chart `σ b`, by `w ↦ s b + t b w`. It is the continuous linear map
  `Matrix.toZeroAtInftySMulCLM` of the matrix of re-expansion scalars, it does not increase the
  Gauss norm, and its realization is the realization of the original family at the affine image
  (`TauCeti.polydiscEval_polydiscReexpand`).

These are the several-variable counterparts of `TauCeti.AnalyticStage.reexpand` and
`TauCeti.AnalyticStage.reexpandMap`.

## Main definitions

* `TauCeti.MvAnalyticStage.reexpand`: re-expansion of a coefficient family along an affine
  substitution.
* `TauCeti.polydiscReexpand`: the pullback of a polydisc stage along affine chart maps.

## Main results

* `TauCeti.MvAnalyticStage.hasSum_prod_pow_smul_reexpand`: summing a re-expansion.
* `TauCeti.polydiscEval_polydiscReexpand`: the realization of a pullback.

## References

* G. Dospinescu, V. Paškūnas, B. Schraen, *Infinitesimal characters in arithmetic families*,
  arXiv:2012.01041 (2020), §7, proof of Theorem 7.4.
* P. Schneider, *p-Adic Lie Groups*, Grundlehren der mathematischen Wissenschaften 344,
  Springer, 2011, §§5–6.
-/

public section

open Filter Topology
open scoped ZeroAtInfty

variable {p : ℕ} [hp : Fact p.Prime]

namespace TauCeti

/-! ### Re-expansion of coefficient families -/

namespace MvAnalyticStage

section Reexpansion

variable {ι : Type*} [Fintype ι]

/-- The coefficient `∏ᵢ (nᵢ choose jᵢ) sᵢ^(nᵢ - jᵢ) tᵢ^jᵢ` of the monomial `vʲ = ∏ᵢ vᵢ ^ jᵢ` in
`∏ᵢ (sᵢ + tᵢ vᵢ) ^ nᵢ`. -/
noncomputable def reexpandScalar (s t : ι → ℤ_[p]) (n j : ι → ℕ) : ℤ_[p] :=
  ∏ i, AnalyticStage.reexpandScalar (s i) (t i) (n i) (j i)

/-- The re-expansion scalar in several variables is the product of the one-variable ones. -/
theorem reexpandScalar_def (s t : ι → ℤ_[p]) (n j : ι → ℕ) :
    reexpandScalar s t n j = ∏ i, AnalyticStage.reexpandScalar (s i) (t i) (n i) (j i) := by
  rw [reexpandScalar]

/-- The re-expansion scalar vanishes unless `j ≤ n`: `(s + t v)ⁿ` has no monomial `vʲ` of larger
degree in some variable. -/
theorem reexpandScalar_eq_zero_of_not_le (s t : ι → ℤ_[p]) {n j : ι → ℕ} (hjn : ¬j ≤ n) :
    reexpandScalar s t n j = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, n i < j i := by simpa [Pi.le_def] using hjn
  exact Finset.prod_eq_zero (Finset.mem_univ i) (AnalyticStage.reexpandScalar_of_lt _ _ hi)

/-- The re-expansion scalar of the monomial `vʲ` has norm at most `∏ᵢ ‖tᵢ‖ ^ jᵢ`. -/
theorem norm_reexpandScalar_le (s t : ι → ℤ_[p]) (n j : ι → ℕ) :
    ‖reexpandScalar s t n j‖ ≤ ∏ i, ‖t i‖ ^ j i := by
  rw [reexpandScalar, norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦
    AnalyticStage.norm_reexpandScalar_le _ _ _ _

/-- The binomial theorem in re-expansion scalars: summing `wʲ` against the re-expansion scalars of
degree `n` gives `∏ᵢ (sᵢ + tᵢ wᵢ) ^ nᵢ`. Only the finitely many `j ≤ n` contribute. -/
theorem hasSum_prod_pow_mul_reexpandScalar (s t w : ι → ℤ_[p]) (n : ι → ℕ) :
    HasSum (fun j ↦ (∏ i, w i ^ j i) * reexpandScalar s t n j) (∏ i, (s i + t i * w i) ^ n i) := by
  classical
  have hfin : ∏ i, (s i + t i * w i) ^ n i =
      ∑ j ∈ Fintype.piFinset fun i ↦ Finset.range (n i + 1),
        (∏ i, w i ^ j i) * reexpandScalar s t n j := by
    simp_rw [← AnalyticStage.sum_pow_mul_reexpandScalar, Finset.prod_univ_sum, reexpandScalar_def,
      ← Finset.prod_mul_distrib]
  rw [hfin]
  refine hasSum_sum_of_ne_finset_zero fun j hj ↦ ?_
  rw [reexpandScalar_eq_zero_of_not_le, mul_zero]
  exact fun hjn ↦ hj (Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr
    (Nat.lt_succ_of_le (hjn i)))

section Coefficients

variable {E : Type*} [AddCommMonoid E] [TopologicalSpace E] [Module ℤ_[p] E]

/-- The coefficients `∑ₙ (∏ᵢ (nᵢ choose jᵢ) sᵢ^(nᵢ - jᵢ) tᵢ^jᵢ) • cₙ` of the series
`∑ₙ (s + t v)ⁿ • cₙ` in the monomials `vʲ`, where `(s + t v)ⁿ = ∏ᵢ (sᵢ + tᵢ vᵢ) ^ nᵢ`. -/
noncomputable def reexpand (s t : ι → ℤ_[p]) (c : (ι → ℕ) → E) (j : ι → ℕ) : E :=
  ∑' n, reexpandScalar s t n j • c n

/-- A re-expanded coefficient as a sum over the original coefficients. -/
theorem reexpand_def (s t : ι → ℤ_[p]) (c : (ι → ℕ) → E) (j : ι → ℕ) :
    reexpand s t c j = ∑' n, reexpandScalar s t n j • c n := by
  rw [reexpand]

end Coefficients

section Seminormed

variable {E : Type*} [SeminormedAddCommGroup E] [Module ℤ_[p] E] [IsBoundedSMul ℤ_[p] E]

/-- For coefficients tending to zero, the series defining a re-expanded coefficient converges. -/
theorem hasSum_reexpand [IsUltrametricDist E] [CompleteSpace E] (s t : ι → ℤ_[p])
    {c : (ι → ℕ) → E} (hc : Tendsto c cofinite (𝓝 0)) (j : ι → ℕ) :
    HasSum (fun n ↦ reexpandScalar s t n j • c n) (reexpand s t c j) :=
  (summable_smul_of_tendsto_of_norm_le_one hc fun _ ↦ PadicInt.norm_le_one _).hasSum

/-- The coefficient of `vʲ` in a re-expansion along `s + t v` is bounded by `∏ᵢ ‖tᵢ‖ ^ jᵢ` times
any bound on the coefficients `cₙ` with `j ≤ n`: only these contribute. -/
theorem norm_reexpand_le [IsUltrametricDist E] (s t : ι → ℤ_[p]) {c : (ι → ℕ) → E} {C : ℝ}
    {j : ι → ℕ} (hc : ∀ n, j ≤ n → ‖c n‖ ≤ C) :
    ‖reexpand s t c j‖ ≤ (∏ i, ‖t i‖ ^ j i) * C := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hc j le_rfl)
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun n ↦ ?_
  by_cases hjn : j ≤ n
  · exact (norm_smul_le _ _).trans <|
      mul_le_mul (norm_reexpandScalar_le s t n j) (hc n hjn) (norm_nonneg _) (by positivity)
  · rw [reexpandScalar_eq_zero_of_not_le s t hjn, zero_smul, norm_zero]
    positivity

end Seminormed

variable {E : Type*} [NormedAddCommGroup E] [Module ℤ_[p] E] [IsBoundedSMul ℤ_[p] E]
  [IsUltrametricDist E] [CompleteSpace E]

/-- **Summing a re-expansion.** For coefficients tending to zero, summing the re-expanded series
`∑ⱼ wʲ • reexpand s t c j` at `w` gives the original series `∑ₙ (s + t w)ⁿ • cₙ`. -/
theorem hasSum_prod_pow_smul_reexpand (s t : ι → ℤ_[p]) {c : (ι → ℕ) → E}
    (hc : Tendsto c cofinite (𝓝 0)) (w : ι → ℤ_[p]) :
    HasSum (fun j ↦ (∏ i, w i ^ j i) • reexpand s t c j)
      (∑' n, (∏ i, (s i + t i * w i) ^ n i) • c n) := by
  -- The double series `∑_{(j, n)} (wʲ R(n, j)) • cₙ`, whose term vanishes unless `j ≤ n`.
  set F : (ι → ℕ) × (ι → ℕ) → E := fun x ↦
    ((∏ i, w i ^ x.1 i) * reexpandScalar s t x.2 x.1) • c x.2
  have hF : Tendsto F cofinite (𝓝 0) := by
    refine NormedAddGroup.tendsto_nhds_zero.mpr fun ε hε ↦ ?_
    have hc' := NormedAddGroup.tendsto_nhds_zero.mp hc ε hε
    rw [eventually_cofinite] at hc' ⊢
    refine (hc'.biUnion fun n _ ↦ (Set.Finite.pi fun i ↦ Set.finite_Iic (n i)).prod
      (Set.finite_singleton n)).subset fun x hx ↦ ?_
    rw [Set.mem_ofPred_eq, not_lt] at hx
    have hle : x.1 ≤ x.2 := by
      by_contra hle
      simp only [F, reexpandScalar_eq_zero_of_not_le s t hle, mul_zero, zero_smul, norm_zero] at hx
      exact hε.not_ge hx
    exact Set.mem_biUnion (x := x.2) (not_lt.mpr (hx.trans (PadicInt.norm_smul_le_norm _ _)))
      ⟨fun i _ ↦ hle i, rfl⟩
  have hFs := (NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero hF).hasSum
  -- Summing first over `n` gives the re-expanded series, first over `j` the original one.
  convert hFs.prod_fiberwise fun j ↦ by
    simpa only [F, mul_smul] using (hasSum_reexpand s t hc j).const_smul (∏ i, w i ^ j i)
  exact (((Equiv.prodComm _ _).hasSum_iff.mpr hFs).prod_fiberwise fun n ↦
    (hasSum_prod_pow_mul_reexpandScalar s t w n).smul_const (c n)).tsum_eq

end Reexpansion

end MvAnalyticStage

/-! ### Pullback of polydisc stages along affine chart maps -/

section PolydiscReexpand

open MvAnalyticStage

variable {T T' ι E : Type*} [TopologicalSpace T] [DiscreteTopology T]
  [TopologicalSpace T'] [DiscreteTopology T'] [Finite T'] [Fintype ι]
  [NormedAddCommGroup E] [Module ℤ_[p] E] [IsBoundedSMul ℤ_[p] E] [IsUltrametricDist E]
  [CompleteSpace E]
  (S : Type*) [Semiring S] [Module S E] [ContinuousConstSMul S E] [SMulCommClass ℤ_[p] S E]
  (σ : T' → T) (s t : T' → ι → ℤ_[p])

omit [TopologicalSpace T] [DiscreteTopology T] [TopologicalSpace T'] [DiscreteTopology T']
  [Finite T'] in
/-- The entries of the matrix of the pullback have norm at most `1`. -/
private theorem norm_polydiscReexpand_entry_le [DecidableEq T] (x : T' × (ι → ℕ))
    (y : T × (ι → ℕ)) :
    ‖if σ x.1 = y.1 then reexpandScalar (s x.1) (t x.1) y.2 x.2 else 0‖ ≤ 1 := by
  split_ifs
  · exact PadicInt.norm_le_one _
  · simp

omit [TopologicalSpace T] [DiscreteTopology T] [TopologicalSpace T'] [DiscreteTopology T'] in
/-- The columns of the matrix of the pullback are finitely supported: the coefficient of degree
`n` on the chart `a` only contributes to the coefficients of degree at most `n` on the finitely
many charts over `a`. -/
private theorem tendsto_polydiscReexpand_entry [DecidableEq T] (y : T × (ι → ℕ)) :
    Tendsto (fun x : T' × (ι → ℕ) ↦
      if σ x.1 = y.1 then reexpandScalar (s x.1) (t x.1) y.2 x.2 else 0) cofinite (𝓝 0) := by
  refine tendsto_const_nhds.congr' (eventually_cofinite.mpr <|
    (Set.finite_univ.prod (Set.Finite.pi fun i ↦ Set.finite_Iic (y.2 i))).subset
      fun x hx ↦ ⟨trivial, fun i _ ↦ ?_⟩)
  by_contra hi
  refine hx ?_
  dsimp only
  split_ifs
  · exact (reexpandScalar_eq_zero_of_not_le _ _ fun h ↦ hi (h i)).symm
  · rfl

open Classical in
/-- The **pullback of polydisc stages along affine chart maps**. Given a map `σ : T' → T` of
charts and, for each chart `b` of `T'`, the affine map `w ↦ s b + t b w` of `ℤ_pᶥ`, coordinate by
coordinate, a family of restricted power series `∑ₙ vⁿ • c(a, n)` on the charts of `T` pulls back
to the family `∑ₙ (s b + t b w)ⁿ • c(σ b, n)` on the charts of `T'`, re-expanded in the monomials
`wʲ`. It is the map of the matrix whose entry at `((b, j), (a, n))` is the re-expansion scalar
`reexpandScalar (s b) (t b) n j` when `σ b = a`, and zero otherwise. It does not increase the
Gauss norm. -/
noncomputable def polydiscReexpand : C₀(T × (ι → ℕ), E) →L[S] C₀(T' × (ι → ℕ), E) :=
  Matrix.toZeroAtInftySMulCLM S (R := ℤ_[p]) (fun x y ↦
      if σ x.1 = y.1 then reexpandScalar (s x.1) (t x.1) y.2 x.2 else 0)
    (tendsto_polydiscReexpand_entry σ s t) ⟨1, norm_polydiscReexpand_entry_le σ s t⟩

open Classical in
/-- The coefficients of the pullback on the chart `b` re-expand those of `c` on the chart `σ b`
along `s b + t b w`. -/
@[simp]
theorem polydiscReexpand_apply (c : C₀(T × (ι → ℕ), E)) (b : T') (j : ι → ℕ) :
    polydiscReexpand S σ s t c (b, j) = reexpand (s b) (t b) (fun n ↦ c (σ b, n)) j := by
  refine (Matrix.toZeroAtInftySMulCLM_apply S _ _ _ c (b, j)).trans ?_
  rw [reexpand_def, ← (Prod.mk_right_injective (σ b)).tsum_eq]
  · simp only [↓reduceIte]
  · rintro ⟨a, n⟩ hy
    obtain rfl : σ b = a := by
      by_contra h
      exact hy (by simp only [h, ↓reduceIte, zero_smul])
    exact ⟨n, rfl⟩

open Classical in
/-- The pullback does not increase the Gauss norm. -/
theorem norm_polydiscReexpand_le (c : C₀(T × (ι → ℕ), E)) :
    ‖polydiscReexpand S σ s t c‖ ≤ ‖c‖ :=
  (Matrix.norm_toZeroAtInftySMulCLM_apply_le S _ _ _ zero_le_one
    (norm_polydiscReexpand_entry_le σ s t) c).trans_eq (one_mul _)

/-- **Realization of the pullback.** The pullback realizes, on the chart `b` at `w`, to the
realization of `c` on the chart `σ b` at the affine image `s b + t b w`. -/
@[simp]
theorem polydiscEval_polydiscReexpand [Finite T] (c : C₀(T × (ι → ℕ), E)) (b : T')
    (w : ι → ℤ_[p]) :
    polydiscEval p S (polydiscReexpand S σ s t c) (b, w) =
      polydiscEval p S c (σ b, fun i ↦ s b i + t b i * w i) := by
  simp only [polydiscEval_apply, polydiscReexpand_apply]
  exact (hasSum_prod_pow_smul_reexpand _ _
    (c.tendsto_cofinite.comp (Prod.mk_right_injective _).tendsto_cofinite) w).tsum_eq

end PolydiscReexpand

end TauCeti
