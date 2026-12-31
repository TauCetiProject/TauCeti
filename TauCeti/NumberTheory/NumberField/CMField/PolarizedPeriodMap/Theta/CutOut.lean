/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.CutOutAt
public import TauCeti.NumberTheory.NumberField.CMField.PolarizedPeriodMap.GoodReduction
public import TauCeti.RingTheory.MvPolynomial.CutOut
public import TauCeti.NumberTheory.NumberField.CMField.PolarizedPeriodMap.Theta.Ranks
import TauCeti.Analysis.Complex.AppellHumbert.Torsion.Reduction
import TauCeti.Analysis.Complex.AppellHumbert.Torsion.NormBall
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic

/-!
# Reduced theta vectors are cut out by the level points

Let `x` be a polarized period map for PEL data `D` (`TauCeti.PolarizedPeriodMap`), with period
lattice `Λ_0`, Riemann form `E_B`, level `r` (`TauCeti.PELData.paddedNorm`), and theta coordinates
`θ_t`, `t ∈ T`, built from a nonzero theta function `ϑ` for `Λ_Λ`. Suppose `(B, χ_D)` for `Λ_0`
has good reduction at a valuation `v`, `φ` maps the valuation ring of `v` onto a field `k`, and
`q z` are integral homogeneous coordinates of the theta vector `(θ_t (z))_t` at every `z ∈ V`.

A form `f` of degree `r ^ j` with integral coefficients is *small* at the chart `c` when `f (θ)`
has theta norm below that of `θ_c ^ r ^ j`. At points `pt b` meeting every class of the dual of
`Λ_0` for `r ^ j E_B` modulo `Λ_0`, smallness is the vanishing of the reduction of `f` at the
reduced coordinates `φ ∘ p b`. Multiplying by `X_c ^ e` to reach degree `r ^ (j + 1)`, where all
points of `V` cover, smallness is also the vanishing at every `φ ∘ q z` with `φ (q z c) ≠ 0`.
So the ideal of the vectors `φ ∘ q z` in the chart `c` (`TauCeti.chartIdeal`) is cut out by the
points `φ ∘ p b` (`TauCeti.IsCutOut`), and the reductions of the norm ball of degree `r ^ j` give
its ranks: the dimensions `σ_j` (`AddSubgroup.thetaRank`) of the theta functions of
`r ^ j (B, χ_D)`.

## Main results

* `TauCeti.PolarizedPeriodMap.thetaNorm_aeval_thetaCoord_lt_iff`: small forms are read off at
  points covering the dual lattice.
* `TauCeti.PolarizedPeriodMap.thetaNorm_aeval_thetaCoord_lt_iff_chart`: small forms are read off
  in a chart.
* `TauCeti.PolarizedPeriodMap.isCutOut_chartIdeal`: the reduced theta vectors are cut out by
  points covering the duals, with ranks `σ_j`.
* `TauCeti.PolarizedPeriodMap.isCutOut_chartIdeal_levelTorsion`: the reduced theta vectors are
  cut out by the level points.
* `TauCeti.PolarizedPeriodMap.isCutOutAt_range_map`,
  `TauCeti.PolarizedPeriodMap.isCutOutAt_range_map_levelTorsion`: scheme-level cut-out statement at
  a `k`-point with linear systems whose homogeneous coordinates are the reduced coordinates at
  covering points or level points.
* `TauCeti.PolarizedPeriodMap.isCutOutAt_range_thetaCoord`: specialization to the trivial valuation
  on `ℂ`, cutting out the complex theta vectors at a complex point.

## Provenance

Adapted from `New.ThetaTori.ThetaTorus.isCutOutAt_reduction` and the lemmas before it
(`surjective_map_homogeneous`, `IsSmallForm`, `isSmallForm_iff_forall_eval_map_eq_zero`,
`isSmallForm_mul_X_pow_iff`, `finrank_imageMod_eq_thetaRanks`,
`mem_iff_forall_eval_transition_eq_zero`) in `src/Lib/Shimura/ThetaNormality/RiemannRelation.lean`,
and `New.ThetaTori.ThetaTorus.isCutOutAt_range_thetaCoord` in
`src/Lib/Shimura/ThetaModuli/FamilyFromPoints.lean`,
of leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (lineage: grh-lean,
https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

noncomputable section

open AlgebraicGeometry TauCeti.AlgebraicGeometry Module IsDedekindDomain
  IsDedekindDomain.FiniteAdeleRing NumberField MvPolynomial
open scoped NNReal NumberField.AdeleRing

namespace TauCeti.PolarizedPeriodMap

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} {φ₀ : Φ}
  {n : Type*} [Fintype n] [DecidableEq n] {D : PELData E Φ φ₀ n} {g : GL n 𝔸ᶠ[E]}
  {ℓ : Matrix n n ℂ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {x : PolarizedPeriodMap D g ℓ V} {v : Valuation ℂ ℝ≥0} {ϑ : V → ℂ}

/-- The facts shared by the proofs below: for `d = r ^ j`, `d • (B, χ_D)` is positive, `θ_c ^ d`
is one of its theta functions, and the forms of degree `d` in the `θ_t` are the ball of
`θ_c ^ d`. -/
private theorem thetaCutOut_setup
    (hG : (x.appellHumbertData x.periodLattice (x.latticeOver_mono bot_le)).HasGoodReduction v
      D.paddedNorm)
    (hϑ : ϑ ∈ (x.appellHumbertData (x.latticeOver D.lagrangian) le_rfl).thetaSpace)
    (c : D.dualTorsion) (j : ℕ) :
    (D.paddedNorm ^ j •
        x.appellHumbertData x.periodLattice (x.latticeOver_mono bot_le)).IsPositive ∧
      x.thetaCoord ϑ c ^ D.paddedNorm ^ j ∈ (D.paddedNorm ^ j •
        x.appellHumbertData x.periodLattice (x.latticeOver_mono bot_le)).thetaSpace ∧
      (homogeneousSubmodule D.dualTorsion v.valuationSubring (D.paddedNorm ^ j)).map
          (aeval (x.thetaCoord ϑ)).toLinearMap =
        (D.paddedNorm ^ j • x.appellHumbertData x.periodLattice
          (x.latticeOver_mono bot_le)).normBall v (x.thetaCoord ϑ c ^ D.paddedNorm ^ j) := by
  have hϑ₀ := x.thetaSpace_appellHumbertData_le le_rfl (x.latticeOver_mono bot_le) hϑ
  refine ⟨(x.isPositive_appellHumbertData _).nsmul (pow_ne_zero j D.paddedNorm_ne_zero),
    AppellHumbertData.pow_mem_thetaSpace_nsmul (thetaCoord_mem_thetaSpace hϑ₀ c) _, ?_⟩
  rw [map_homogeneousSubmodule_aeval_eq_span_range_pow]
  exact span_thetaCoord_pow_eq_normBall hG hϑ c j

/-- **Small forms are read off at points covering the dual lattice.** Let `(B, χ_D)` for `Λ_0`
have good reduction at `v` with level `r`, `φ` map the valuation ring of `v` onto a field, `ϑ ≠ 0`
be a theta function for `Λ_Λ`, and `pt b`, `b ∈ I`, points of `V` meeting every class of the
dual of `Λ_0` for `r ^ j E_B` modulo `Λ_0`, at which `p b` are integral homogeneous coordinates
of the theta vector `(θ_t (pt b))_t`. Then a form `f` of degree `r ^ j` with integral
coefficients has `f (θ)` of theta norm below that of `θ_c ^ r ^ j` exactly when its reduction
vanishes at every `φ (p b)`. -/
theorem thetaNorm_aeval_thetaCoord_lt_iff {k : Type*} [Field k] {φ : v.valuationSubring →+* k}
    (hφ : Function.Surjective φ)
    (hG : (x.appellHumbertData x.periodLattice (x.latticeOver_mono bot_le)).HasGoodReduction v
      D.paddedNorm)
    (hϑ : ϑ ∈ (x.appellHumbertData (x.latticeOver D.lagrangian) le_rfl).thetaSpace)
    (hϑ0 : ϑ ≠ 0) (c : D.dualTorsion) (j : ℕ) {I : Type*} {pt : I → V}
    (hpt : ∀ u ∈ (D.paddedNorm ^ j • x.form.riemannForm).dualSubmodule x.periodLattice,
      ∃ b, pt b - u ∈ x.periodLattice)
    {p : I → D.dualTorsion → v.valuationSubring}
    (hp : ∀ b, ∃ s : ℂ, (∀ t, x.thetaCoord ϑ t (pt b) = s * p b t) ∧ ∃ t, IsUnit (p b t))
    {f : MvPolynomial D.dualTorsion v.valuationSubring}
    (hf : f ∈ homogeneousSubmodule D.dualTorsion v.valuationSubring (D.paddedNorm ^ j)) :
    AppellHumbertData.thetaNorm x.periodLattice v (D.paddedNorm ^ j • x.form)
        (aeval (x.thetaCoord ϑ) f) <
      AppellHumbertData.thetaNorm x.periodLattice v (D.paddedNorm ^ j • x.form)
        (x.thetaCoord ϑ c ^ D.paddedNorm ^ j) ↔ ∀ b, φ (eval (p b) f) = 0 := by
  have := x.finiteDimensional
  have := x.discreteTopology_latticeOver bot_le
  have := x.isZLattice_latticeOver bot_le
  obtain ⟨hD', hθc, hball⟩ := thetaCutOut_setup hG hϑ c j
  set d := D.paddedNorm ^ j
  obtain ⟨N, hN, hNL⟩ := (hG.nsmul_pow j).exists_val_eq_one_nsmul_mem
  have hform : (d • x.appellHumbertData x.periodLattice (x.latticeOver_mono bot_le)).form =
      d • x.form := by
    rw [AppellHumbertData.form_nsmul, form_appellHumbertData]
  have hRF : (d • x.appellHumbertData x.periodLattice (x.latticeOver_mono bot_le)).riemannForm =
      d • x.form.riemannForm := by
    rw [AppellHumbertData.riemannForm_eq_form_riemannForm, hform,
      ContinuousLinearMap.riemannForm_nsmul]
  have hϑ₀ := x.thetaSpace_appellHumbertData_le le_rfl (x.latticeOver_mono bot_le) hϑ
  choose s hs hu using hp
  have hs0 (b : I) : s b ≠ 0 := by
    intro h0
    obtain ⟨t, ht⟩ := exists_thetaCoord_apply_ne_zero hϑ₀ hϑ0 (pt b)
    exact ht (by rw [hs, h0, zero_mul])
  have hval {F : MvPolynomial D.dualTorsion v.valuationSubring}
      (hF : F ∈ homogeneousSubmodule D.dualTorsion v.valuationSubring d) (b : I) :
      aeval (x.thetaCoord ϑ) F (pt b) / s b ^ d = (eval (p b) F : ℂ) := by
    rw [((mem_homogeneousSubmodule _ _).mp hF).aeval_apply_eq_pow_mul fun t ↦ by
      rw [hs b t, ValuationSubring.algebraMap_apply], ValuationSubring.algebraMap_apply]
    field_simp [pow_ne_zero d (hs0 b)]
  have key := hD'.thetaNorm_lt_iff_forall_valuation_lt_one hN hNL hθc (pt := pt)
    (by rwa [hRF]) (s := fun b ↦ s b ^ d) (fun b y hy ↦ ?_) (fun b ↦ ?_)
    (hball ▸ Submodule.mem_map_of_mem hf)
  · rw [hform] at key
    refine key.trans (forall_congr' fun b ↦ ?_)
    rw [AlgHom.toLinearMap_apply, hval hf, ← Valuation.mem_maximalIdeal_iff (v := v),
      ← IsLocalRing.ker_eq_maximalIdeal φ hφ, RingHom.mem_ker]
  · rw [← hball] at hy
    obtain ⟨F, hF, rfl⟩ := hy
    rw [AlgHom.toLinearMap_apply, hval hF]
    exact (eval (p b) F).property
  · obtain ⟨t, ht⟩ := hu b
    have hX : X t ^ d ∈ homogeneousSubmodule D.dualTorsion v.valuationSubring d :=
      (mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X_pow t d)
    refine ⟨aeval (x.thetaCoord ϑ) (X t ^ d), hball ▸ Submodule.mem_map_of_mem hX, ?_⟩
    rw [hval ((mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X_pow t d))]
    simpa using (Valuation.valuationSubring.integers v).one_of_isUnit (ht.pow d)

/-- **Small forms are read off in a chart.** Under the hypotheses of
`TauCeti.PolarizedPeriodMap.thetaNorm_aeval_thetaCoord_lt_iff`, let `q z` be integral homogeneous
coordinates of the theta vector at every `z ∈ V`. Then a form `f` of degree `r ^ j` with integral
coefficients has `f (θ)` of theta norm below that of `θ_c ^ r ^ j` exactly when its reduction
vanishes at every `φ (q z)` with `φ (q z c) ≠ 0`. -/
theorem thetaNorm_aeval_thetaCoord_lt_iff_chart {k : Type*} [Field k]
    {φ : v.valuationSubring →+* k} (hφ : Function.Surjective φ)
    (hG : (x.appellHumbertData x.periodLattice (x.latticeOver_mono bot_le)).HasGoodReduction v
      D.paddedNorm)
    (hϑ : ϑ ∈ (x.appellHumbertData (x.latticeOver D.lagrangian) le_rfl).thetaSpace)
    (hϑ0 : ϑ ≠ 0) {q : V → D.dualTorsion → v.valuationSubring}
    (hq : ∀ z, ∃ s : ℂ, (∀ t, x.thetaCoord ϑ t z = s * q z t) ∧ ∃ t, IsUnit (q z t))
    (c : D.dualTorsion) (j : ℕ) {f : MvPolynomial D.dualTorsion v.valuationSubring}
    (hf : f ∈ homogeneousSubmodule D.dualTorsion v.valuationSubring (D.paddedNorm ^ j)) :
    AppellHumbertData.thetaNorm x.periodLattice v (D.paddedNorm ^ j • x.form)
        (aeval (x.thetaCoord ϑ) f) <
      AppellHumbertData.thetaNorm x.periodLattice v (D.paddedNorm ^ j • x.form)
        (x.thetaCoord ϑ c ^ D.paddedNorm ^ j) ↔
      ∀ z, φ (q z c) ≠ 0 → φ (eval (q z) f) = 0 := by
  have := x.finiteDimensional
  have := x.discreteTopology_latticeOver bot_le
  have := x.isZLattice_latticeOver bot_le
  obtain ⟨e, he, hdeg⟩ : ∃ e, 0 < e ∧ D.paddedNorm ^ (j + 1) = D.paddedNorm ^ j + e :=
    ⟨_, Nat.sub_pos_of_lt (Nat.pow_lt_pow_right D.one_lt_paddedNorm (Nat.lt_succ_self j)),
      (Nat.add_sub_of_le (Nat.pow_le_pow_right D.one_lt_paddedNorm.le (Nat.le_succ j))).symm⟩
  have hg : f * X c ^ e ∈
      homogeneousSubmodule D.dualTorsion v.valuationSubring (D.paddedNorm ^ (j + 1)) := by
    rw [mem_homogeneousSubmodule, hdeg]
    exact ((mem_homogeneousSubmodule _ _).mp hf).mul (isHomogeneous_X_pow c e)
  have h := thetaNorm_aeval_thetaCoord_lt_iff hφ hG hϑ hϑ0 c (j + 1) (pt := id)
    (fun u _ ↦ ⟨u, by simp⟩) hq hg
  simp only [map_mul, map_pow, eval_X, mul_eq_zero, pow_eq_zero_iff he.ne'] at h
  simp only [or_iff_not_imp_right] at h
  rw [← h]
  -- `f X_c ^ e` has degree `r ^ (j + 1)`, where all points of `V` cover the duals, and both theta
  -- norms scale by the theta norm of `θ_c ^ e`
  have hϑ₀ := x.thetaSpace_appellHumbertData_le le_rfl (x.latticeOver_mono bot_le) hϑ
  have hθ := thetaCoord_mem_thetaSpace hϑ₀ c
  have hball := (thetaCutOut_setup hG hϑ c j).2.2
  have hmem : aeval (x.thetaCoord ϑ) f ∈ (D.paddedNorm ^ j • x.appellHumbertData x.periodLattice
      (x.latticeOver_mono bot_le)).normBall v (x.thetaCoord ϑ c ^ D.paddedNorm ^ j) :=
    hball ▸ Submodule.mem_map_of_mem hf
  have hfθ := (AppellHumbertData.mem_normBall.mp hmem).1
  have hmul := hG.hasMultiplicativeThetaNorm.thetaNorm_mul
    (hG.toIsAmpleType.nsmul (pow_ne_zero j D.paddedNorm_ne_zero)) (hG.toIsAmpleType.nsmul he.ne')
    hfθ (AppellHumbertData.pow_mem_thetaSpace_nsmul hθ e)
  simp only [AppellHumbertData.form_nsmul, form_appellHumbertData] at hmul
  have hρ0 : AppellHumbertData.thetaNorm x.periodLattice v x.form (x.thetaCoord ϑ c) ≠ 0 :=
    (AppellHumbertData.thetaNorm_pos
      (AppellHumbertData.differentiable_of_mem_thetaSpace hθ).continuous
      (thetaCoord_ne_zero hϑ0 c)).ne'
  have hρt : AppellHumbertData.thetaNorm x.periodLattice v x.form (x.thetaCoord ϑ c) ≠ ⊤ := by
    have h' := hG.toIsAmpleType.thetaNorm_eq_coe_iSup (v := v) hθ
    simp only [form_appellHumbertData] at h'
    rw [h']
    exact ENNReal.coe_ne_top
  have hform : D.paddedNorm ^ (j + 1) • x.form = D.paddedNorm ^ j • x.form + e • x.form :=
    hdeg ▸ add_nsmul x.form _ _
  rw [aeval_X, AppellHumbertData.thetaNorm_nsmul_pow, AppellHumbertData.thetaNorm_nsmul_pow,
    hform, hmul, hdeg, pow_add, AppellHumbertData.thetaNorm_nsmul_pow,
    ENNReal.mul_lt_mul_iff_left (pow_ne_zero _ hρ0) (ENNReal.pow_ne_top hρt)]

/-- **The reduced theta vectors are cut out by points covering the duals.** Let `(B, χ_D)` for
`Λ_0` have good reduction at `v` with level `r`, `φ` map the valuation ring of `v` onto a field
`k`, `ϑ ≠ 0` be a theta function for `Λ_Λ`, and `q z` integral homogeneous coordinates of the theta
vector at every `z ∈ V`. Let `pt b`, `b ∈ I`, be points of `V` meeting every class of the dual of
`Λ_0` for `r ^ j E_B` modulo `Λ_0` for each `j ≤ i`, at which `p b` are integral homogeneous
coordinates of the theta vector. Then the ideal of the vectors `φ ∘ q z` in the chart `c` is cut
out by the points `φ ∘ p b` with ranks up to `i`, and its forms of degree `r ^ j` have dimension
`σ_j = AddSubgroup.thetaRank` modulo the ideal. -/
theorem isCutOut_chartIdeal {k : Type*} [Field k] {φ : v.valuationSubring →+* k}
    (hφ : Function.Surjective φ)
    (hG : (x.appellHumbertData x.periodLattice (x.latticeOver_mono bot_le)).HasGoodReduction v
      D.paddedNorm)
    (hϑ : ϑ ∈ (x.appellHumbertData (x.latticeOver D.lagrangian) le_rfl).thetaSpace)
    (hϑ0 : ϑ ≠ 0) {q : V → D.dualTorsion → v.valuationSubring}
    (hq : ∀ z, ∃ s : ℂ, (∀ t, x.thetaCoord ϑ t z = s * q z t) ∧ ∃ t, IsUnit (q z t))
    (c : D.dualTorsion) (i : ℕ) {I : Type*} {pt : I → V}
    (hpt : ∀ j ≤ i, ∀ u ∈ (D.paddedNorm ^ j • x.form.riemannForm).dualSubmodule x.periodLattice,
      ∃ b, pt b - u ∈ x.periodLattice)
    {p : I → D.dualTorsion → v.valuationSubring}
    (hp : ∀ b, ∃ s : ℂ, (∀ t, x.thetaCoord ϑ t (pt b) = s * p b t) ∧ ∃ t, IsUnit (p b t)) :
    IsCutOut D.paddedNorm i (D.dualTorsion.thetaRank D.paddedNorm) c (fun b s ↦ φ (p b s))
      (chartIdeal (Set.range fun z s ↦ φ (q z s)) c) := by
  set J := chartIdeal (Set.range fun z s ↦ φ (q z s)) c
  have hsmall (j : ℕ) {f : MvPolynomial D.dualTorsion v.valuationSubring}
      (hf : f ∈ homogeneousSubmodule D.dualTorsion v.valuationSubring (D.paddedNorm ^ j)) :
      f.map φ ∈ J ↔ AppellHumbertData.thetaNorm x.periodLattice v (D.paddedNorm ^ j • x.form)
          (aeval (x.thetaCoord ϑ) f) <
        AppellHumbertData.thetaNorm x.periodLattice v (D.paddedNorm ^ j • x.form)
          (x.thetaCoord ϑ c ^ D.paddedNorm ^ j) :=
    (((mem_homogeneousSubmodule _ _).mp hf).map φ |>.mem_chartIdeal_iff.trans <| by
      simp only [Set.forall_mem_range, map_eval, Function.comp_def]).trans
      (thetaNorm_aeval_thetaCoord_lt_iff_chart hφ hG hϑ hϑ0 hq c j hf).symm
  refine ⟨X_sub_one_mem_chartIdeal, fun j ↦ ?_, fun j hj f hf ↦ ?_⟩
  · have := x.finiteDimensional
    have := x.discreteTopology_latticeOver bot_le
    have := x.isZLattice_latticeOver bot_le
    obtain ⟨hD', hθc, hball⟩ := thetaCutOut_setup hG hϑ c j
    set d := D.paddedNorm ^ j
    obtain ⟨N, hN, hNL⟩ := (hG.nsmul_pow j).exists_val_eq_one_nsmul_mem
    have hθ0 : x.thetaCoord ϑ c ^ d ≠ 0 := by
      obtain ⟨z, hz⟩ := Function.ne_iff.mp (thetaCoord_ne_zero hϑ0 c)
      exact Function.ne_iff.mpr ⟨z, by simpa using pow_ne_zero d hz⟩
    rw [← LinearMap.range_domRestrict] at hball
    let red : homogeneousSubmodule D.dualTorsion v.valuationSubring d →ₛₗ[φ]
        MvPolynomial D.dualTorsion k ⧸ J :=
      { toFun f := Ideal.Quotient.mk J (f.val.map φ)
        map_add' := by simp
        map_smul' a f := by
          simp only [Submodule.coe_smul, smul_eq_C_mul, map_mul, map_C]
          rw [← map_mul, ← smul_eq_C_mul]
          exact map_smul (Ideal.Quotient.mkₐ k J) (φ a) _ }
    have hfr := hD'.finrank_span_range_eq_finrank_thetaSpace hN hNL hθc hθ0 hball hφ
      (reduction := red) fun (w : homogeneousSubmodule D.dualTorsion v.valuationSubring d) ↦ by
        rw [AppellHumbertData.form_nsmul, form_appellHumbertData]
        exact Ideal.Quotient.eq_zero_iff_mem.trans (hsmall j w.property)
    have hspan : (homogeneousSubmodule D.dualTorsion k d).map (Ideal.Quotient.mkₐ k J).toLinearMap =
        Submodule.span k (Set.range red) := by
      refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
      · rintro _ ⟨g, hg, rfl⟩
        obtain ⟨f, hf, rfl⟩ := ((mem_homogeneousSubmodule _ _).mp hg).exists_map_eq hφ
        exact Submodule.subset_span ⟨⟨f, (mem_homogeneousSubmodule _ _).mpr hf⟩, rfl⟩
      · rintro _ ⟨w, rfl⟩
        exact ⟨w.val.map φ, (mem_homogeneousSubmodule _ _).mpr
          (((mem_homogeneousSubmodule _ _).mp w.property).map φ), rfl⟩
    rw [hspan, hfr, x.finrank_thetaSpace_pow_nsmul_appellHumbertData j]
  · obtain ⟨g, hg, rfl⟩ := ((mem_homogeneousSubmodule _ _).mp hf).exists_map_eq hφ
    replace hg := (mem_homogeneousSubmodule _ _).mpr hg
    rw [hsmall j hg, thetaNorm_aeval_thetaCoord_lt_iff hφ hG hϑ hϑ0 c j (hpt j hj) hp hg]
    exact forall_congr' fun b ↦ by rw [map_eval, Function.comp_def]

/-- **The reduced theta vectors are cut out by the level points.** Under the hypotheses of
`TauCeti.PolarizedPeriodMap.isCutOut_chartIdeal`, let `p l` be integral homogeneous coordinates
of the theta vector at the point `a_l` over each level class `l`. Then the ideal of the vectors
`φ ∘ q z` in the chart `c` is cut out by the points `φ ∘ p l` with ranks `σ_j` up to the
exponent bound of `D`. -/
theorem isCutOut_chartIdeal_levelTorsion {k : Type*} [Field k] {φ : v.valuationSubring →+* k}
    (hφ : Function.Surjective φ)
    (hG : (x.appellHumbertData x.periodLattice (x.latticeOver_mono bot_le)).HasGoodReduction v
      D.paddedNorm)
    (hϑ : ϑ ∈ (x.appellHumbertData (x.latticeOver D.lagrangian) le_rfl).thetaSpace)
    (hϑ0 : ϑ ≠ 0) {q : V → D.dualTorsion → v.valuationSubring}
    (hq : ∀ z, ∃ s : ℂ, (∀ t, x.thetaCoord ϑ t z = s * q z t) ∧ ∃ t, IsUnit (q z t))
    (c : D.dualTorsion) {p : D.levelTorsion → D.dualTorsion → v.valuationSubring}
    (hp : ∀ l : D.levelTorsion, ∃ s : ℂ,
      (∀ t, x.thetaCoord ϑ t (x.liftPoint l) = s * p l t) ∧ ∃ t, IsUnit (p l t)) :
    IsCutOut D.paddedNorm D.exponentBound (D.dualTorsion.thetaRank D.paddedNorm) c
      (fun l s ↦ φ (p l s)) (chartIdeal (Set.range fun z s ↦ φ (q z s)) c) :=
  isCutOut_chartIdeal hφ hG hϑ hϑ0 hq c D.exponentBound
    (pt := fun l : D.levelTorsion ↦ x.liftPoint l)
    (fun _ hj _ hu ↦ x.exists_liftPoint_levelTorsion_sub_mem_periodLattice hj hu) hp

/-- **The reduced theta vectors are cut out at a point by linear systems.** Under the hypotheses of
`TauCeti.PolarizedPeriodMap.isCutOut_chartIdeal`, if `t` is a `k`-point of a scheme `S` at which
linear systems `(L b, s b)` have homogeneous coordinates `φ ∘ p b`, then the ideals of
`{φ ∘ q z : z ∈ V}` are cut out at `t` by the `(L b, s b)` with ranks `σ_j` up to `i`. -/
theorem isCutOutAt_range_map.{u} {k : Type u} [Field k] {φ : v.valuationSubring →+* k}
    (hφ : Function.Surjective φ)
    (hG : (x.appellHumbertData x.periodLattice (x.latticeOver_mono bot_le)).HasGoodReduction v
      D.paddedNorm)
    (hϑ : ϑ ∈ (x.appellHumbertData (x.latticeOver D.lagrangian) le_rfl).thetaSpace)
    (hϑ0 : ϑ ≠ 0) {q : V → D.dualTorsion → v.valuationSubring}
    (hq : ∀ z, ∃ s : ℂ, (∀ t, x.thetaCoord ϑ t z = s * q z t) ∧ ∃ t, IsUnit (q z t))
    (i : ℕ) {I : Type*} {pt : I → V}
    (hpt : ∀ j ≤ i, ∀ u ∈ (D.paddedNorm ^ j • x.form.riemannForm).dualSubmodule x.periodLattice,
      ∃ b, pt b - u ∈ x.periodLattice)
    {p : I → D.dualTorsion → v.valuationSubring}
    (hp : ∀ b, ∃ s : ℂ, (∀ t, x.thetaCoord ϑ t (pt b) = s * p b t) ∧ ∃ t, IsUnit (p b t))
    {S : Scheme.{u}} {t : Spec (.of k) ⟶ S} {L : I → InvertibleSheaf S}
    {s : ∀ b, D.dualTorsion → Γ((L b).obj, ⊤)}
    (ht : ∀ b, t.IsHomogeneousCoordinates (L b).obj (s b) fun j ↦
      (Scheme.ΓSpecIso (.of k)).inv (φ (p b j))) :
    t.IsCutOutAt D.paddedNorm i (D.dualTorsion.thetaRank D.paddedNorm) L s
      (Set.range fun z j ↦ φ (q z j)) := by
  rw [Scheme.Hom.isCutOutAt_iff_forall_isCutOut ht]
  simp only [CategoryTheory.Iso.inv_hom_id_apply]
  refine ⟨fun b ↦ ?_, fun c ↦ isCutOut_chartIdeal hφ hG hϑ hϑ0 hq c i hpt hp⟩
  obtain ⟨_, _, j, hj⟩ := hp b
  exact ⟨j, (hj.map φ).ne_zero⟩

/-- **The reduced theta vectors are cut out at a point by the level-point linear systems.**
Under the hypotheses of `TauCeti.PolarizedPeriodMap.isCutOut_chartIdeal_levelTorsion`, if `t` is a
`k`-point of a scheme `S` at which linear systems `(L l, s l)` have homogeneous coordinates
`φ ∘ p l` for each level class `l`, then the ideals of `{φ ∘ q z : z ∈ V}` are cut out at `t` by
the `(L l, s l)` with ranks `σ_j` up to the exponent bound of `D`. -/
theorem isCutOutAt_range_map_levelTorsion.{u} {k : Type u} [Field k]
    {φ : v.valuationSubring →+* k} (hφ : Function.Surjective φ)
    (hG : (x.appellHumbertData x.periodLattice (x.latticeOver_mono bot_le)).HasGoodReduction v
      D.paddedNorm)
    (hϑ : ϑ ∈ (x.appellHumbertData (x.latticeOver D.lagrangian) le_rfl).thetaSpace)
    (hϑ0 : ϑ ≠ 0) {q : V → D.dualTorsion → v.valuationSubring}
    (hq : ∀ z, ∃ s : ℂ, (∀ t, x.thetaCoord ϑ t z = s * q z t) ∧ ∃ t, IsUnit (q z t))
    {p : D.levelTorsion → D.dualTorsion → v.valuationSubring}
    (hp : ∀ l : D.levelTorsion, ∃ s : ℂ,
      (∀ t, x.thetaCoord ϑ t (x.liftPoint l) = s * p l t) ∧ ∃ t, IsUnit (p l t))
    {S : Scheme.{u}} {t : Spec (.of k) ⟶ S} {L : D.levelTorsion → InvertibleSheaf S}
    {s : ∀ l, D.dualTorsion → Γ((L l).obj, ⊤)}
    (ht : ∀ l, t.IsHomogeneousCoordinates (L l).obj (s l) fun j ↦
      (Scheme.ΓSpecIso (.of k)).inv (φ (p l j))) :
    t.IsCutOutAt D.paddedNorm D.exponentBound (D.dualTorsion.thetaRank D.paddedNorm) L s
      (Set.range fun z j ↦ φ (q z j)) :=
  isCutOutAt_range_map hφ hG hϑ hϑ0 hq D.exponentBound
    (pt := fun l : D.levelTorsion ↦ x.liftPoint l)
    (fun _ hj _ hu ↦ x.exists_liftPoint_levelTorsion_sub_mem_periodLattice hj hu) hp ht

/-- **The complex theta vectors are cut out at a complex point by the level-point linear systems.**
Specializing `TauCeti.PolarizedPeriodMap.isCutOutAt_range_map_levelTorsion` to the trivial
valuation on `ℂ`, if `t` is a `ℂ`-point of a scheme `S` at which linear systems `(L l, s l)` have
homogeneous coordinates `(θ_j (a_l))_j` for each level class `l`, then the ideals of
`{(θ_j (z))_j : z ∈ V}` are cut out at `t` by the `(L l, s l)` with ranks `σ_j` up to the
exponent bound of `D`. -/
theorem isCutOutAt_range_thetaCoord
    (hϑ : ϑ ∈ (x.appellHumbertData (x.latticeOver D.lagrangian) le_rfl).thetaSpace)
    (hϑ0 : ϑ ≠ 0) {S : Scheme.{0}} {t : Spec (.of ℂ) ⟶ S}
    {L : D.levelTorsion → InvertibleSheaf S} {s : ∀ l, D.dualTorsion → Γ((L l).obj, ⊤)}
    (ht : ∀ l, t.IsHomogeneousCoordinates (L l).obj (s l) fun j ↦
      (Scheme.ΓSpecIso (.of ℂ)).inv (x.thetaCoord ϑ j (x.liftPoint l))) :
    t.IsCutOutAt D.paddedNorm D.exponentBound (D.dualTorsion.thetaRank D.paddedNorm) L s
      (Set.range fun z j ↦ x.thetaCoord ϑ j z) := by
  have hϑ₀ := x.thetaSpace_appellHumbertData_le le_rfl (x.latticeOver_mono bot_le) hϑ
  let φ : (1 : Valuation ℂ ℝ≥0).valuationSubring →+* ℂ :=
    (1 : Valuation ℂ ℝ≥0).valuationSubring.subtype
  have hmem (c : ℂ) : c ∈ (1 : Valuation ℂ ℝ≥0).valuationSubring := by
    simp [Valuation.one_apply_le_one]
  have hφ : Function.Surjective φ := fun c ↦ ⟨⟨c, hmem c⟩, rfl⟩
  have hcoords (z : V) : ∃ r : ℂ,
      (∀ j, x.thetaCoord ϑ j z = r * (⟨x.thetaCoord ϑ j z, hmem _⟩ :
        (1 : Valuation ℂ ℝ≥0).valuationSubring)) ∧
      ∃ j, IsUnit (⟨x.thetaCoord ϑ j z, hmem _⟩ :
        (1 : Valuation ℂ ℝ≥0).valuationSubring) := by
    obtain ⟨j, hj⟩ := exists_thetaCoord_apply_ne_zero hϑ₀ hϑ0 z
    refine ⟨1, fun _ ↦ (one_mul _).symm, j, ?_⟩
    exact (Valuation.valuationSubring.integers (1 : Valuation ℂ ℝ≥0)).isUnit_of_one'
      (Valuation.one_apply_of_ne_zero hj)
  exact isCutOutAt_range_map_levelTorsion (v := 1) hφ x.hasGoodReduction_one hϑ hϑ0
    hcoords (fun l ↦ hcoords (x.liftPoint l)) ht

end TauCeti.PolarizedPeriodMap
