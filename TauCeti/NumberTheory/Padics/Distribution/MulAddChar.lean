/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Distribution.Amice.Character
public import TauCeti.NumberTheory.Padics.Distribution.Convolution
public import TauCeti.NumberTheory.Padics.Measure.Weight
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Curry
import TauCeti.Analysis.Normed.Module.InfiniteSum

/-!
# Twisting locally analytic functions and distributions by additive characters

For `t` with `‖t‖ < 1` in a complete ultrametric normed `ℚ_p`-algebra, the additive character
`χ_t(x) = (1 + t) ^ x` of `ℤ_p` is locally analytic: for `‖t‖ < r_h` it is the evaluation of the
coefficient vector `TauCeti.AnalyticStage.addCharExpansion p h t` of the analytic stage `LA_h`,
and `r_h → 1`. This file multiplies locally analytic functions by `χ_t`, and dually twists
locally analytic distributions by `χ_t`: `(χ_t μ)(f) = μ(χ_t f)`.

On an analytic stage, the product of two functions analytic on every disc `a + pʰℤ_p` is
analytic on every such disc, with the Cauchy product of the two power series as coefficients:

`(g • c)(a, n) = ∑_{i + j = n} g(a, i) • c(a, j)`.

This is `TauCeti.AnalyticStage.smulLeft g`, a continuous linear map of norm at most `‖g‖`, which
evaluates to the pointwise product (`eval_smulLeft`). It is defined for a coefficient vector `g`
with values in a normed ring `R` acting on the coefficient module `E`.

Multiplying by the expansion of `χ_t` at a level `k` where `χ_t` is analytic, after re-expanding a
vector of level `h ≤ k` to level `k`, gives multiplication by `χ_t` on the locally analytic
functions, `TauCeti.LocallyAnalytic.mulAddChar t ht`. Its values do not depend on the chosen
level (`mulAddChar_ofStage`), since a locally analytic function with coefficients in a
`ℚ_p`-module is determined by its evaluation.

Its transpose is the twist `TauCeti.LocallyAnalyticDistribution.mulAddChar t ht` of
distributions. On a stage, it is the restriction of `μ` to a level `k` where `χ_t` is analytic
composed with the multiplication by the expansion of `χ_t`, so it bounds the stage seminorm of
level `h` by that of level `k`. It extends the measure weighted by `χ_t`
(`mulAddChar_ofMeasure`), and it multiplies the point mass `δ_x` by `χ_t(x)`. Its effect on Amice
transforms is in `TauCeti.NumberTheory.Padics.Distribution.Amice.MulAddChar`.

## Main definitions

* `TauCeti.AnalyticStage.smulLeft S g`: multiplication by the coefficient vector `g` on the
  analytic stage `LA_h(E)`, by Cauchy products on each disc.
* `TauCeti.LocallyAnalytic.mulAddChar t ht`: multiplication by `χ_t` on `LA(ℤ_p, R)`.
* `TauCeti.LocallyAnalyticDistribution.mulAddChar t ht`: the twist `μ ↦ χ_t μ` of distributions.

## Main results

* `TauCeti.AnalyticStage.eval_smulLeft`: the product of coefficient vectors evaluates to the
  product of their evaluations.
* `TauCeti.LocallyAnalytic.eval_mulAddChar`: `χ_t f` evaluates to `x ↦ χ_t(x) f(x)`.
* `TauCeti.LocallyAnalytic.mulAddChar_ofStage`: `χ_t f` is computed on every stage where `χ_t`
  is analytic.
* `TauCeti.LocallyAnalyticDistribution.stage_mulAddChar`,
  `TauCeti.LocallyAnalyticDistribution.stageSeminorm_mulAddChar_le`: the stages and stage
  seminorms of a twist.
* `TauCeti.LocallyAnalyticDistribution.mulAddChar_ofMeasure`,
  `TauCeti.LocallyAnalyticDistribution.mulAddChar_dirac`: compatibility with measures and point
  masses.

## References

* P. Colmez, *Fonctions d'une variable p-adique*, Astérisque 330 (2010), §II.4.
-/

public section

open Filter Topology
open scoped ZeroAtInfty

namespace TauCeti

variable {p : ℕ} [hp : Fact p.Prime]

namespace AnalyticStage

/-! ### Products of coefficient vectors -/

section SMulLeft

variable {h : ℕ} {R E : Type*} [NormedRing R] [IsUltrametricDist R] [CompleteSpace R]
  [NormedAddCommGroup E] [IsUltrametricDist E] [CompleteSpace E] [Module R E] [IsBoundedSMul R E]

/-- The coefficient of `wⁿ` in the product of the power series of `g` and of `c` on the disc
of `a`. -/
private noncomputable def smulLeftCoeff (g : AnalyticStage p h R) (c : AnalyticStage p h E)
    (a : ZMod (p ^ h)) (n : ℕ) : E :=
  ∑ ij ∈ Finset.antidiagonal n, g (a, ij.1) • c (a, ij.2)

omit hp in
/-- The Cauchy product of two null sequences in a complete ultrametric space is summable, hence
null. -/
private theorem tendsto_smulLeftCoeff (g : AnalyticStage p h R) (c : AnalyticStage p h E)
    (a : ZMod (p ^ h)) : Tendsto (smulLeftCoeff g c a) cofinite (𝓝 0) :=
  (Summable.sum_smul_antidiagonal_of_nonarchimedean
    (NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (tendsto_apply_mk g a))
    (NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (tendsto_apply_mk c a))
    ).tendsto_cofinite_zero

omit hp [IsUltrametricDist R] [CompleteSpace R] [CompleteSpace E] in
private theorem norm_smulLeftCoeff_le (g : AnalyticStage p h R) (c : AnalyticStage p h E)
    (a : ZMod (p ^ h)) (n : ℕ) : ‖smulLeftCoeff g c a n‖ ≤ ‖g‖ * ‖c‖ :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun _ _ ↦
    (norm_smul_le _ _).trans <| mul_le_mul (g.norm_coe_le_norm _) (c.norm_coe_le_norm _)
      (norm_nonneg _) (norm_nonneg _)

/-- The product of `g` and `c` as a vector of `LA_h(E)`, assembled disc by disc. -/
private noncomputable def smulLeftVec (g : AnalyticStage p h R) (c : AnalyticStage p h E) :
    AnalyticStage p h E :=
  ZeroAtInftyContinuousMap.uncurry <| ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty
    ⟨fun a ↦ ZeroAtInftyContinuousMap.mkOfDiscrete (smulLeftCoeff g c a)
      (tendsto_smulLeftCoeff g c a), continuous_of_discreteTopology⟩

private theorem smulLeftVec_apply (g : AnalyticStage p h R) (c : AnalyticStage p h E)
    (i : ZMod (p ^ h) × ℕ) : smulLeftVec g c i = smulLeftCoeff g c i.1 i.2 := by
  simp [smulLeftVec, ZeroAtInftyContinuousMap.coe_mkOfDiscrete]

variable (S : Type*) [Semiring S] [Module S E] [ContinuousConstSMul S E] [SMulCommClass R S E]

/-- **Multiplication by a coefficient vector** `g ∈ LA_h(R)` on the analytic stage `LA_h(E)`: on
the disc of `a`, the power series of `g • c` is the Cauchy product of those of `g` and `c`,
with coefficients `∑_{i + j = n} g(a, i) • c(a, j)`. -/
noncomputable def smulLeft (g : AnalyticStage p h R) :
    AnalyticStage p h E →L[S] AnalyticStage p h E :=
  let L : AnalyticStage p h E →ₗ[S] AnalyticStage p h E :=
    { toFun := smulLeftVec g
      map_add' c d := by
        ext i
        simp [smulLeftVec_apply, smulLeftCoeff, smul_add, Finset.sum_add_distrib]
      map_smul' s c := by
        ext i
        simp [smulLeftVec_apply, smulLeftCoeff, smul_comm _ s, Finset.smul_sum] }
  { L with
    cont := AddMonoidHomClass.continuous_of_bound L ‖g‖ fun c ↦
      (ZeroAtInftyContinuousMap.norm_le (by positivity)).mpr fun i ↦ by
        simpa only [L, LinearMap.coe_mk, AddHom.coe_mk, smulLeftVec_apply] using
          norm_smulLeftCoeff_le g c i.1 i.2 }

/-- The coefficients of `g • c` on the disc of `a` are the Cauchy products of those of `g` and
`c`. -/
theorem smulLeft_apply (g : AnalyticStage p h R) (c : AnalyticStage p h E) (a : ZMod (p ^ h))
    (n : ℕ) :
    smulLeft S g c (a, n) = ∑ ij ∈ Finset.antidiagonal n, g (a, ij.1) • c (a, ij.2) :=
  smulLeftVec_apply g c (a, n)

/-- Multiplication by `g` scales norms by at most `‖g‖`. -/
theorem norm_smulLeft_le (g : AnalyticStage p h R) (c : AnalyticStage p h E) :
    ‖smulLeft S g c‖ ≤ ‖g‖ * ‖c‖ :=
  (ZeroAtInftyContinuousMap.norm_le (by positivity)).mpr fun i ↦
    smulLeft_apply S g c i.1 i.2 ▸ norm_smulLeftCoeff_le g c i.1 i.2

/-- Multiplication by `g` has operator norm at most `‖g‖`. -/
theorem opNorm_smulLeft_le {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E]
    [SMulCommClass R 𝕜 E] (g : AnalyticStage p h R) :
    ‖smulLeft (E := E) 𝕜 g‖ ≤ ‖g‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg g) (norm_smulLeft_le 𝕜 g)

/-- **The product of coefficient vectors evaluates to the product of their evaluations.** -/
@[simp]
theorem eval_smulLeft [Module ℤ_[p] R] [IsBoundedSMul ℤ_[p] R] [Module ℤ_[p] E]
    [IsBoundedSMul ℤ_[p] E] [SMulCommClass ℤ_[p] S E] [IsScalarTower ℤ_[p] R E]
    [SMulCommClass ℤ_[p] R E] (g : AnalyticStage p h R) (c : AnalyticStage p h E) (x : ℤ_[p]) :
    eval S (smulLeft S g c) x = eval ℤ_[p] g x • eval S c x := by
  obtain ⟨⟨a, w⟩, rfl⟩ := (PadicInt.discHomeomorph p h).surjective x
  rw [PadicInt.discHomeomorph_apply]
  -- Both sides are the sums of the Cauchy product of the two power series at `w`.
  refine (hasSum_eval_natCast_val_add_mul S (smulLeft S g c) a w).unique <|
    ((hasSum_eval_natCast_val_add_mul ℤ_[p] g a w).sum_smul_antidiagonal_of_nonarchimedean
      (hasSum_eval_natCast_val_add_mul S c a w)).congr_fun fun n ↦ ?_
  rw [smulLeft_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  rw [← Finset.mem_antidiagonal.mp hij, pow_add, smul_assoc, ← smul_comm _ (g (a, ij.1)),
    smul_smul, mul_comm]

end SMulLeft

end AnalyticStage

/-! ### Multiplication of locally analytic functions by a character -/

namespace LocallyAnalytic

open AnalyticStage

omit hp in
/-- Every radius below `1` is exceeded by some radius `r_k`. -/
private theorem exists_lt_amiceRadius {r : ℝ} (hr : r < 1) : ∃ k, r < amiceRadius p k :=
  ((tendsto_amiceRadius (p := p)).eventually (lt_mem_nhds hr)).exists

/-- A chosen level `k` with `r < r_k`, used to define `mulAddChar`. -/
private noncomputable def addCharLevel {r : ℝ} (hr : r < 1) : ℕ :=
  (exists_lt_amiceRadius (p := p) hr).choose

private theorem lt_amiceRadius_max {r : ℝ} (hr : r < 1) (h : ℕ) :
    r < amiceRadius p (max h (addCharLevel (p := p) hr)) :=
  (exists_lt_amiceRadius hr).choose_spec.trans_le
    (strictMono_amiceRadius.monotone (le_max_right _ _))

variable {R : Type*} [NormedCommRing R] [Algebra ℤ_[p] R] [IsBoundedSMul ℤ_[p] R]
  [Module ℚ_[p] R] [IsBoundedSMul ℚ_[p] R] [IsUltrametricDist R] [CompleteSpace R]

omit [IsBoundedSMul ℤ_[p] R] [IsBoundedSMul ℚ_[p] R] [IsUltrametricDist R] [CompleteSpace R] in
/-- A `ℚ_p`-module has no `p`-torsion. -/
private theorem isSMulRegular_p : IsSMulRegular R (p : ℤ_[p]) := fun x y hxy ↦ by
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  simp only [Nat.cast_smul_eq_nsmul ℤ_[p], ← Nat.cast_smul_eq_nsmul ℚ_[p]] at hxy
  rw [← inv_smul_smul₀ hp0 x, hxy, inv_smul_smul₀ hp0 y]

/-- The expansion of `χ_t` at the level `k` evaluates to `χ_t`. -/
private theorem eval_addCharExpansion_apply {t : R} (ht : ‖t‖ < 1)
    {k : ℕ} (hk : ‖t‖ < amiceRadius p k) (x : ℤ_[p]) :
    AnalyticStage.eval ℤ_[p] (addCharExpansion p k t hk) x =
      PadicInt.addChar_of_value_at_one t (tendsto_pow_atTop_nhds_zero_of_norm_lt_one ht) x := by
  rw [eval_addCharExpansion ℤ_[p] hk]

/-- Multiplication by `χ_t` from the stage of level `h` to a stage of level `k ≥ h` at which
`χ_t` is analytic: re-expansion to level `k` followed by multiplication by the expansion of
`χ_t`. -/
private noncomputable def stageMulAddChar {t : R} {h k : ℕ} (hhk : h ≤ k)
    (hk : ‖t‖ < amiceRadius p k) : AnalyticStage p h R →L[R] AnalyticStage p k R :=
  smulLeft R (addCharExpansion p k t hk) ∘L transitionLE R hhk

private theorem eval_stageMulAddChar {t : R} (ht : ‖t‖ < 1) {h k : ℕ} (hhk : h ≤ k)
    (hk : ‖t‖ < amiceRadius p k) (c : AnalyticStage p h R) (x : ℤ_[p]) :
    AnalyticStage.eval R (stageMulAddChar hhk hk c) x =
      PadicInt.addChar_of_value_at_one t (tendsto_pow_atTop_nhds_zero_of_norm_lt_one ht) x *
        AnalyticStage.eval R c x := by
  rw [stageMulAddChar, ContinuousLinearMap.comp_apply, eval_smulLeft, eval_transitionLE,
    eval_addCharExpansion_apply ht hk, smul_eq_mul]

/-- **Multiplication by the character `χ_t(x) = (1 + t) ^ x`** on the locally analytic functions
`LA(ℤ_p, R)`, for `‖t‖ < 1`. A vector of level `h` is re-expanded to a level at which `χ_t` is
analytic and multiplied there by the expansion of `χ_t`. -/
noncomputable def mulAddChar (t : R) (ht : ‖t‖ < 1) :
    LocallyAnalytic p R R →ₗ[R] LocallyAnalytic p R R :=
  Module.DirectLimit.lift R ℕ _ _
    (fun h ↦ ofStage R (max h (addCharLevel (p := p) ht)) ∘ₗ
      (stageMulAddChar (le_max_left h _) (lt_amiceRadius_max ht h)).toLinearMap)
    fun h k hhk c ↦ eval_injective R isSMulRegular_p <| ContinuousMap.ext fun x ↦ by
      simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, eval_ofStage,
        eval_stageMulAddChar ht, eval_transitionLE]

private theorem mulAddChar_ofStage_max (t : R) (ht : ‖t‖ < 1) (h : ℕ) (c : AnalyticStage p h R) :
    mulAddChar t ht (ofStage R h c) = ofStage R (max h (addCharLevel (p := p) ht))
      (stageMulAddChar (le_max_left h _) (lt_amiceRadius_max ht h) c) :=
  lift_ofStage R _ _ h c

/-- **Multiplication by `χ_t` evaluates to the pointwise product** `x ↦ χ_t(x) f(x)`. -/
@[simp]
theorem eval_mulAddChar {t : R} (ht : ‖t‖ < 1) (f : LocallyAnalytic p R R) (x : ℤ_[p]) :
    eval R (mulAddChar t ht f) x =
      PadicInt.addChar_of_value_at_one t (tendsto_pow_atTop_nhds_zero_of_norm_lt_one ht) x *
        eval R f x := by
  obtain ⟨h, c, rfl⟩ := exists_ofStage R f
  rw [mulAddChar_ofStage_max, eval_ofStage, eval_ofStage, eval_stageMulAddChar ht]

/-- **Multiplication by `χ_t` is computed on every stage where `χ_t` is analytic:** for a vector
`c` of level `h` and a level `k ≥ h` with `‖t‖ < r_k`, `χ_t c` is the class of the expansion of
`χ_t` at level `k` times the re-expansion of `c` to level `k`. -/
theorem mulAddChar_ofStage {t : R} (ht : ‖t‖ < 1) {h k : ℕ} (hhk : h ≤ k)
    (hk : ‖t‖ < amiceRadius p k) (c : AnalyticStage p h R) :
    mulAddChar t ht (ofStage R h c) =
      ofStage R k (smulLeft R (addCharExpansion p k t hk) (transitionLE R hhk c)) :=
  eval_injective R isSMulRegular_p <| ContinuousMap.ext fun x ↦ by
    rw [eval_mulAddChar ht, eval_ofStage,
      eval_ofStage, ← ContinuousLinearMap.comp_apply (smulLeft R _), ← stageMulAddChar,
      eval_stageMulAddChar ht]

/-- Multiplication by the trivial character `χ_0 = 1` is the identity. -/
@[simp]
theorem mulAddChar_zero (f : LocallyAnalytic p R R) :
    mulAddChar (0 : R) (by simp) f = f := by
  refine eval_injective R isSMulRegular_p <| ContinuousMap.ext fun x ↦ ?_
  rw [eval_mulAddChar, ← PadicInt.eq_addChar_of_value_at_one _ (κ := 1) continuous_const
    (by simp)]
  simp

end LocallyAnalytic

/-! ### Twisting distributions by a character -/

namespace LocallyAnalyticDistribution

open AnalyticStage LocallyAnalytic

variable {K : Type*} [NontriviallyNormedField K] [Algebra ℤ_[p] K] [IsBoundedSMul ℤ_[p] K]
  [Module ℚ_[p] K] [IsBoundedSMul ℚ_[p] K] [IsUltrametricDist K] [CompleteSpace K]

/-- **The twist of a locally analytic distribution by the character** `χ_t(x) = (1 + t) ^ x`,
for `‖t‖ < 1`: `(χ_t μ)(f) = μ(χ_t f)`. -/
noncomputable def mulAddChar (t : K) (ht : ‖t‖ < 1) :
    LocallyAnalyticDistribution p K →ₗ[K] LocallyAnalyticDistribution p K :=
  dualMap (LocallyAnalytic.mulAddChar t ht) (k := fun h ↦ max h (addCharLevel (p := p) ht))
    (fun h ↦ smulLeft K (addCharExpansion p _ t (lt_amiceRadius_max ht h)) ∘L
      transitionLE K (le_max_left h _))
    fun _ c ↦ LocallyAnalytic.mulAddChar_ofStage ht _ _ c

/-- The distribution `χ_t μ` takes the value `μ(χ_t f)` on `f`. -/
@[simp]
theorem coe_mulAddChar_apply {t : K} (ht : ‖t‖ < 1) (μ : LocallyAnalyticDistribution p K)
    (f : LocallyAnalytic p K K) :
    (mulAddChar t ht μ : Module.Dual K (LocallyAnalytic p K K)) f =
      (μ : Module.Dual K (LocallyAnalytic p K K)) (LocallyAnalytic.mulAddChar t ht f) :=
  coe_dualMap_apply μ f

/-- The restriction of `χ_t μ` to the stage of level `h` is the restriction of `μ` to any level
`k ≥ h` with `‖t‖ < r_k`, composed with re-expansion to level `k` and multiplication by the
expansion of `χ_t`. -/
theorem stage_mulAddChar {t : K} (ht : ‖t‖ < 1) {h k : ℕ} (hhk : h ≤ k)
    (hk : ‖t‖ < amiceRadius p k) (μ : LocallyAnalyticDistribution p K) :
    stage h (mulAddChar t ht μ) =
      stage k μ ∘L smulLeft K (addCharExpansion p k t hk) ∘L transitionLE K hhk := by
  ext c
  simp [stage_apply, LocallyAnalytic.mulAddChar_ofStage ht hhk hk]

/-- The twist by `χ_t` bounds the stage seminorm of level `h` by the stage seminorm of any level
`k ≥ h` with `‖t‖ < r_k`. -/
theorem stageSeminorm_mulAddChar_le {t : K} (ht : ‖t‖ < 1) {h k : ℕ} (hhk : h ≤ k)
    (hk : ‖t‖ < amiceRadius p k) (μ : LocallyAnalyticDistribution p K) :
    stageSeminorm h (mulAddChar t ht μ) ≤ stageSeminorm k μ := by
  rw [stageSeminorm_apply, stageSeminorm_apply, stage_mulAddChar ht hhk hk]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
    mul_le_of_le_one_right (norm_nonneg _) <| (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  exact (mul_le_mul ((opNorm_smulLeft_le _).trans (norm_addCharExpansion_le hk))
    (opNorm_transitionLE_le_one hhk) (by positivity) zero_le_one).trans_eq (one_mul 1)

/-- The twist by the trivial character `χ_0 = 1` is the identity. -/
@[simp]
theorem mulAddChar_zero (μ : LocallyAnalyticDistribution p K) :
    mulAddChar (0 : K) (by simp) μ = μ :=
  Subtype.ext <| LinearMap.ext fun f ↦ by simp

/-- On the distribution of a measure, the twist by `χ_t` is the measure weighted by `χ_t`. -/
@[simp]
theorem mulAddChar_ofMeasure {t : K} (ht : ‖t‖ < 1) (μ : AbstractMeasure ℤ_[p] K K) :
    mulAddChar t ht (ofMeasure μ) = ofMeasure (AbstractMeasure.weight
      ⟨PadicInt.addChar_of_value_at_one t (tendsto_pow_atTop_nhds_zero_of_norm_lt_one ht),
        PadicInt.continuous_addChar_of_value_at_one _⟩ μ) := by
  refine Subtype.ext <| LinearMap.ext fun f ↦ ?_
  rw [coe_mulAddChar_apply, coe_ofMeasure_apply, coe_ofMeasure_apply, AbstractMeasure.weight_apply]
  congr 1
  ext x
  simp [eval_mulAddChar ht]

/-- The twist by `χ_t` multiplies the point mass `δ_x` by `χ_t(x)`. -/
@[simp]
theorem mulAddChar_dirac {t : K} (ht : ‖t‖ < 1) (x : ℤ_[p]) :
    mulAddChar t ht (dirac x) =
      PadicInt.addChar_of_value_at_one t (tendsto_pow_atTop_nhds_zero_of_norm_lt_one ht) x •
        dirac (K := K) x :=
  Subtype.ext <| LinearMap.ext fun f ↦ by simp

end LocallyAnalyticDistribution

end TauCeti
