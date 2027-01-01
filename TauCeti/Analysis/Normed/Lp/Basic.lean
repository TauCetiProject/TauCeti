/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.Analysis.Normed.Lp.lpHolder
import Mathlib.Analysis.Real.Cardinality
import Mathlib.LinearAlgebra.Basis.VectorSpace
import TauCeti.Analysis.Normed.Lp.Holder
import TauCeti.Analysis.Normed.Module.Basic
import TauCeti.Analysis.Normed.Operator.Dense.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Summable
import TauCeti.LinearAlgebra.LinearIndependent.Sequence

/-!
# Coordinates on `lp`

The characteristic equation, single-coordinate isometric inclusion (`lp.singleLI`), and
single-coordinate retraction identities for Mathlib's bundled coordinate evaluation
(`lp.evalCLM_apply`, `lp.evalCLM_comp_singleContinuousLinearMap`,
`lp.leftInverse_evalCLM_singleContinuousLinearMap`, `lp.evalCLM_surjective`) let users compute
with `lp.evalCLM` without unfolding its construction as a bounded linear map, and the ℓ¹ norm is
the sum of the norms of the coordinates (`lp.hasSum_norm_one`, and `lp.hasSum_enorm_one` for
extended norms), and the squared ℓ² norm is the sum of their squares (`lp.hasSum_norm_sq`,
with the real coordinate formula
`lp.norm_sq_eq_tsum_sq`); `lp.ofCoeffs` assembles a coefficient family into `lp E p`; for
`1 ≤ p` the ℓ¹ norm bounds the `ℓ^p` norm (`lp.norm_le_tsum_norm`). Sequences whose coordinates
have the same norms have the same `ℓᵖ` norm (`lp.norm_eq_of_forall_norm_eq`), and a sequence
dominated by a multiple of a real sequence in `ℓᵖ` lies in `ℓᵖ`, with a bound on its norm
(`lp.exists_eq_and_norm_le_of_forall_norm_le_mul`); the sequence
`lp.toNorm f` of coordinate norms of `f ∈ ℓᵖ` has coordinates `‖f i‖` (`lp.coe_toNorm`) and
`ℓᵖ` norm `‖f‖` (`lp.norm_toNorm`). For `1 ≤ p < ∞` the `p`-th power of the extended `ℓᵖ` norm
is the sum of the `p`-th powers of the extended norms of the coordinates
(`lp.enorm_rpow_eq_tsum`). Coordinates pass to limits: if `fₙ → f` in `ℓᵖ` and each `e (fₙ i)`
is `A xₙ` for continuous `e`, `A` and `xₙ → x`, then `e (f i) = A x`
(`lp.map_apply_eq_of_tendsto`). For Hölder conjugate exponents `p` and `q`, including `1` and `∞`,
every finite sum of `‖f i‖ ‖g i‖` is at most `‖f‖ ‖g‖` (`lp.sum_norm_mul_norm_le`). For `0 < p ≤ q`
the `ℓ^q` norm of a sequence is at most its `ℓᵖ` norm (`lp.norm_le_norm_of_exponent_le`), the norm
form of Mathlib's inclusion `Memℓp.of_exponent_ge`. A sequence indexed by `ℕ` whose terms are
bounded by a geometric sequence `C rⁱ` with `r < 1` lies in every `ℓᵖ` with `p ≠ 0`
(`Memℓp.of_norm_le_geometric`), and for `1 ≤ p` its `ℓᵖ` norm is at most `C (1 - r)⁻¹`
(`lp.norm_le_of_norm_le_geometric`). The same membership holds for a sequence indexed by `ℤ`
bounded by `C r^{|i|}` (`Memℓp.of_norm_le_geometric_natAbs`). Rescaling an infinite linearly
independent sequence, an
infinite-dimensional normed space therefore contains, for each `p ≠ 0`, a linearly independent
sequence in `ℓᵖ` (`lp.exists_linearIndependent`). Membership in `ℓᵖ` is unchanged by a unit scalar
factor (`IsUnit.memℓp_smul_iff`), and conversely, for `p ≠ 0` the geometric sequence `rⁱ`, or a
nonzero multiple `C rⁱ` of it, lies in `ℓᵖ` exactly when `‖r‖ < 1`, or `‖r‖ = 1` and `p = ∞`
(`TauCeti.memℓp_pow_iff`, `TauCeti.memℓp_const_mul_pow_iff`); for `r = 2ᵗ` the condition reads
`t < 0`, or `t = 0` and `p = ∞` (`TauCeti.memℓp_const_mul_two_rpow_pow_iff`).
The scalar coordinate vectors are
linearly independent, and vectors in the span of single-coordinate vectors vanish outside the
corresponding indices. These algebraic facts hold over normed rings at every exponent; over a ring
with the strong rank condition, for instance a field, `lp` over an infinite index type is therefore
not a finite module (`lp.not_finite`). Finite sums of single-coordinate vectors over a finset `s`
along a map `g` evaluate to the corresponding entry at `g j` (`j ∈ s`) when `g` is injective on `s`
(`lp.sum_single_apply_of_injOn_of_mem`) and vanish at coordinates not equal to any `g i` (`i ∈ s`)
(`lp.sum_single_apply_eq_zero_of_forall_ne`), so their support is contained in `g '' s`
(`lp.support_sum_single_subset`), and the `p`-th power of their extended norm is the sum of the
`p`-th powers of the extended norms of the entries for `1 ≤ p < ∞`
(`lp.enorm_sum_single_of_injOn`). If the `N` entries have norm at most `C`, the norm of the sum is
at most `N^{1/p} C` (`lp.norm_sum_single_le_card_rpow_mul`).
For distinct indices `i ≠ j`, the norm of a difference of two
single-coordinate vectors equals `(‖x‖ ^ p + ‖y‖ ^ p) ^ (1 / p)` for `0 < p < ∞`
(`lp.norm_single_sub_single_of_ne`), and the distance between them equals
`(‖x‖ ^ p + ‖y‖ ^ p) ^ (1 / p)` for `1 ≤ p < ∞` (`lp.dist_single_single_of_ne`), so distinct unit
coordinate vectors in `ℓ²` sit at pairwise distance `√2` (`lp.dist_single_one_eq_sqrt_two`).
Subtracting a finite sum of coordinate vectors
zeroes out those coordinates (`lp.sub_sum_single_apply`) and does not increase the `ℓᵖ` norm, for
any `p` (`lp.norm_sub_sum_single_le`); in `ℓ∞`, a family vanishing at infinity is the sum of
its coordinate vectors (`lp.hasSum_single_of_tendsto_cofinite`). For `1 ≤ p < ∞`,
`lp.hasSum_single` gives density of finitely supported families (`lp.dense_setOf_finite_support`).
Coordinate vectors commute with
`star` (`lp.single_star`) and, in `ℓ∞`, with multiplication (`lp.single_mul`). In `ℓ²`, the
squared norm of a finite sum of single-coordinate vectors is the sum of the squared norms of its
coordinates
(`lp.norm_sum_single_sq`, and `lp.enorm_sum_single` for the extended norm). It follows that the
operators `v ↦ (aᵢ v)ᵢ` from `F` to `ℓ²(F)` and `(wᵢ) ↦ ∑ᵢ aᵢ wᵢ` from `ℓ²(F)` to `F`, for finitely
many scalars `aᵢ`, have norm at most `‖(aᵢ)‖_{ℓ²}` (`lp.norm_sum_single_comp_lsmul_le`,
`lp.norm_sum_lsmul_comp_evalCLM_le`).

A uniformly bounded family of operators with a common domain assembles into an `ℓ∞`-valued
operator (`ContinuousLinearMap.piLpInfty`), with the same norm bound.

For `p ≠ ∞`, every sequence in `ℓᵖ` has countable support (`Memℓp.countable_dsupport`,
`lp.countable_dsupport`). The norms of its terms tend to `0` along the cofinite filter
(`Memℓp.tendsto_norm_cofinite_zero`). For `1 ≤ p ≤ ∞`, if `lp E p` is separable then every fibre
`E i` is separable (`lp.separableSpace_apply_of_separableSpace`) and `{i | Nontrivial (E i)}` is
countable because the open balls of radius `‖v i‖ / 2` around `lp.single p i (v i)` (`v i ≠ 0`) are
pairwise disjoint (`lp.countable_nontrivial_of_separableSpace`, `lp.countable_of_separableSpace`,
`lp.not_separableSpace_of_not_countable`); for instance `lp E p` over `[a, b]` (`a < b`) with
nontrivial fibres is nonseparable (`lp.not_separableSpace_Icc`). Conversely, for `1 ≤ p < ∞`,
separable fibres and countably many nontrivial fibres suffice for separability
(`lp.separableSpace_of_countable_nontrivial`, `lp.separableSpace`), yielding the full
characterization `lp.separableSpace_iff` (and `lp.separableSpace_iff_countable` when every fibre is
nontrivial and separable).

The single-coordinate embedding `lp.single p i` is injective at every exponent
(`lp.single_injective`), so `lp E p` is nontrivial whenever at least one summand is
(`lp.nontrivial_at`, `lp.nontrivial_iff`, `lp.instNontrivial`, `lp.instNontrivialOfNonempty`).

For `p ≠ ∞` the coordinate vectors span a dense subspace, so a uniformly bounded family of
operators on `lp E p` that converges on every `single i x` converges at every vector
(`lp.tendsto_apply_of_tendsto_apply_single`). For `q ≠ ∞`, a continuous linear map `T` out of
scalar `ℓ^q` is given by its coordinate series `T x = ∑ i, xᵢ • T eᵢ`
(`ContinuousLinearMap.hasSum_smul_lp_single`), so an operator out of `ℓ^q` into a Hausdorff space is
determined by its values on the unit coordinate vectors (`ContinuousLinearMap.ext_lp_of_ne_top`).
On ℓ¹, a uniform bound `C` on the norms `‖T eᵢ‖` bounds `‖T‖`
(`ContinuousLinearMap.opNorm_lpOne_le`), so the norm of `T` is the supremum of the norms `‖T eᵢ‖`
(`ContinuousLinearMap.norm_eq_ciSup_norm_lp_single`,
`ContinuousLinearMap.nnnorm_eq_ciSup_nnnorm_lp_single`). For iterated `ℓᵖ` spaces (`1 ≤ p`), the
uncurried sequence lies in `ℓᵖ` on the product index type (`lp.memℓp_prod`), and for `1 ≤ p < ∞`
the `p`-th powers of the doubly indexed coordinate norms are summable
(`lp.summable_norm_rpow_prod`).


## References

* F. Albiac and N. J. Kalton, *Topics in Banach Space Theory*, Chapter 1.
* J. B. Conway, *A Course in Functional Analysis*, 2nd ed., §I.4.
* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré Conjecture](https://github.com/frenzymath/PoincareConjecture)
-/

public section

open scoped ENNReal NNReal lp Topology
open Filter

namespace ContinuousLinearMap

variable {ι 𝕜 X : Type*} {E : ι → Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]

/-- A uniformly bounded family of operators, assembled into an operator with values in `ℓ∞`. -/
noncomputable def piLpInfty (f : ∀ i, X →L[𝕜] E i) (C : ℝ≥0) (hf : ∀ i, ‖f i‖₊ ≤ C) :
    X →L[𝕜] lp E ∞ :=
  LinearMap.mkContinuous
    { toFun x := ⟨fun i ↦ f i x, memℓp_infty ⟨C * ‖x‖, by
        rintro _ ⟨i, rfl⟩
        exact (f i).le_of_opNorm_le (mod_cast hf i) x⟩⟩
      map_add' x y := lp.ext <| funext fun i ↦ (f i).map_add x y
      map_smul' c x := lp.ext <| funext fun i ↦ (f i).map_smul c x }
    C fun x ↦ lp.norm_le_of_forall_le (by positivity) fun i ↦
      (f i).le_of_opNorm_le (mod_cast hf i) x

/-- Each coordinate of the assembled operator is the corresponding member of the family. -/
@[simp]
theorem piLpInfty_apply (f : ∀ i, X →L[𝕜] E i) (C : ℝ≥0) (hf : ∀ i, ‖f i‖₊ ≤ C)
    (x : X) (i : ι) : piLpInfty f C hf x i = f i x := (rfl)

/-- The norm of the assembled operator is at most the uniform bound. -/
theorem nnnorm_piLpInfty_le (f : ∀ i, X →L[𝕜] E i) (C : ℝ≥0) (hf : ∀ i, ‖f i‖₊ ≤ C) :
    ‖piLpInfty f C hf‖₊ ≤ C := by
  refine opNNNorm_le_bound _ _ fun x ↦ ?_
  exact_mod_cast lp.norm_le_of_forall_le (by positivity : 0 ≤ (C : ℝ) * ‖x‖)
    fun i ↦ (f i).le_of_opNorm_le (mod_cast hf i) x

end ContinuousLinearMap

/-- For `p ≠ ∞`, a sequence in `ℓᵖ` vanishes outside a countable set of indices. -/
theorem Memℓp.countable_dsupport {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    {p : ℝ≥0∞} {f : ∀ i, E i} (hf : Memℓp f p) (hp : p ≠ ∞) : {i | f i ≠ 0}.Countable := by
  rcases eq_or_ne p 0 with rfl | hp0
  · exact hf.finite_dsupport.countable
  · have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
    refine (hf.summable hpr).countable_support.mono fun i hi ↦ ?_
    exact (Real.rpow_pos_of_pos (norm_pos_iff.2 hi) p.toReal).ne'

/-- For `p ≠ ∞`, the norms of the terms of a sequence in `ℓᵖ` tend to `0` along the cofinite
filter. -/
theorem Memℓp.tendsto_norm_cofinite_zero {ι : Type*} {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] {p : ℝ≥0∞} {f : ∀ i, E i} (hf : Memℓp f p) (hp : p ≠ ∞) :
    Tendsto (fun i ↦ ‖f i‖) cofinite (𝓝 0) := by
  rcases eq_or_ne p 0 with rfl | hp0
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [(memℓp_zero_iff.1 hf).compl_mem_cofinite] with i hi
    simpa [eq_comm] using hi
  · have hp' := ENNReal.toReal_pos hp0 hp
    exact TauCeti.tendsto_cofinite_zero_of_summable_rpow hp' (fun _ ↦ norm_nonneg _)
      (hf.summable hp')

namespace lp

variable {iota : Type*} {E : iota → Type*} [∀ i, NormedAddCommGroup (E i)] {p : ENNReal}

/-- Assemble coefficients in `lp E p`, returning zero when they do not belong to `ℓᵖ`. -/
noncomputable def ofCoeffs (p : ENNReal) (a : ∀ i, E i) : lp E p := by
  classical
  exact if ha : Memℓp a p then ⟨a, ha⟩ else 0

@[simp] theorem ofCoeffs_apply {a : ∀ i, E i} (ha : Memℓp a p)
    (i : iota) : ofCoeffs p a i = a i := by
  simp only [ofCoeffs, dite_eq_left ha, lp.coe_mk]

/-- Decoding coefficients outside `ℓᵖ` gives zero. -/
@[simp] theorem ofCoeffs_of_not_memℓp {a : ∀ i, E i} (ha : ¬Memℓp a p) : ofCoeffs p a = 0 := by
  simp [ofCoeffs, ha]

@[simp] theorem ofCoeffs_coe (x : lp E p) : ofCoeffs p (⇑x) = x := by
  apply lp.ext
  funext i
  exact ofCoeffs_apply (lp.memℓp x) i

@[simp] theorem ofCoeffs_zero : ofCoeffs p (0 : ∀ i, E i) = 0 := by
  simpa only [FunLike.coe_zero] using ofCoeffs_coe (0 : lp E p)

end lp

namespace lp

variable {ι 𝕜 : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [NormedRing 𝕜] [∀ i, Module 𝕜 (E i)] [∀ i, IsBoundedSMul 𝕜 (E i)]
  {p : ℝ≥0∞}

/-- The bundled coordinate evaluation returns the corresponding coordinate. -/
@[simp]
theorem evalCLM_apply [Fact (1 ≤ p)] (i : ι) (x : lp E p) : evalCLM 𝕜 E p i x = x i := (rfl)

/-- The ℓ¹ norm is the sum of the norms of the coordinates. -/
theorem hasSum_norm_one (y : lp E 1) : HasSum (fun i ↦ ‖y i‖) ‖y‖ := by
  simpa using lp.hasSum_norm (p := 1) (by simp) y

/-- A second difference of the norm of `E i` is at most that of the norm of the `ℓ¹` sum. -/
theorem secondDiff_norm_apply_le [∀ i, NormedSpace ℝ (E i)] (x v : lp E 1) (i : ι) :
    ‖x i + v i‖ + ‖x i - v i‖ - 2 * ‖x i‖ ≤ ‖x + v‖ + ‖x - v‖ - 2 * ‖x‖ :=
  le_hasSum (((hasSum_norm_one (x + v)).add (hasSum_norm_one (x - v))).sub
    ((hasSum_norm_one x).mul_left 2)) i fun _ _ ↦
      sub_nonneg.2 (TauCeti.two_mul_norm_le_norm_add_norm_of_add_eq (add_add_sub_cancel _ _ _))

/-- The square of the ℓ² norm is the sum of the squared norms of the coordinates. -/
theorem hasSum_norm_sq (y : lp E 2) : HasSum (fun i ↦ ‖y i‖ ^ 2) (‖y‖ ^ 2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using lp.hasSum_norm (p := 2) (by simp) y

/-- The squared norm of a real `ℓ²` sequence is the sum of its coordinate squares. -/
theorem norm_sq_eq_tsum_sq (x : lp (fun _ : ι => ℝ) 2) : ‖x‖ ^ 2 = ∑' i, x i ^ 2 := by
  simpa only [Real.norm_eq_abs, sq_abs] using (lp.hasSum_norm_sq x).tsum_eq.symm

/-- **The `ℓᵖ` norms decrease in the exponent.** For `0 < p ≤ q`, a sequence `f ∈ ℓᵖ` lies in
`ℓ^q` (`Memℓp.of_exponent_ge`), and its `ℓ^q` norm is at most its `ℓᵖ` norm. More generally, the
`ℓ^q` norm of any `g` dominated coordinatewise by `f` is at most the `ℓᵖ` norm of `f`. -/
theorem norm_le_norm_of_exponent_le {q : ℝ≥0∞} (hp : p ≠ 0) (hpq : p ≤ q) {f : lp E p}
    {g : lp E q} (hfg : ∀ i, ‖g i‖ ≤ ‖f i‖) : ‖g‖ ≤ ‖f‖ := by
  rcases eq_or_ne q ∞ with rfl | hq
  · exact norm_le_of_forall_le (norm_nonneg' f) fun i ↦ (hfg i).trans (norm_apply_le_norm hp f i)
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp (ne_top_of_le_ne_top hq hpq)
  have hpq' : p.toReal ≤ q.toReal := ENNReal.toReal_mono hq hpq
  have hqr : 0 < q.toReal := hpr.trans_le hpq'
  -- Split `t ^ q = t ^ (q - p) * t ^ p` and bound the first factor by `‖f‖ ^ (q - p)`.
  have hsplit (t : ℝ) (ht : 0 ≤ t) : t ^ q.toReal = t ^ (q.toReal - p.toReal) * t ^ p.toReal := by
    rw [← Real.rpow_add' ht (by simpa using hqr.ne'), sub_add_cancel]
  refine norm_le_of_forall_sum_le hqr (norm_nonneg' f) fun s ↦ ?_
  calc ∑ i ∈ s, ‖g i‖ ^ q.toReal
      ≤ ∑ i ∈ s, ‖f‖ ^ (q.toReal - p.toReal) * ‖f i‖ ^ p.toReal := by
        gcongr with i
        grw [hfg i]
        rw [hsplit _ (norm_nonneg _)]
        gcongr
        exact norm_apply_le_norm hp f i
    _ = ‖f‖ ^ (q.toReal - p.toReal) * ∑ i ∈ s, ‖f i‖ ^ p.toReal := (Finset.mul_sum ..).symm
    _ ≤ ‖f‖ ^ (q.toReal - p.toReal) * ‖f‖ ^ p.toReal :=
        mul_le_mul_of_nonneg_left (sum_rpow_le_norm_rpow hpr f s)
          (Real.rpow_nonneg (norm_nonneg' f) _)
    _ = ‖f‖ ^ q.toReal := (hsplit _ (norm_nonneg' f)).symm

/-- For `1 ≤ p`, the `ℓ^p` norm of a sequence is at most its `ℓ¹` norm. -/
theorem norm_le_tsum_norm [Fact (1 ≤ p)] (f : lp E p)
    (hf : Summable fun i ↦ ‖f i‖) : ‖f‖ ≤ ∑' i, ‖f i‖ := by
  -- The same sequence, viewed in `ℓ¹`, where its norm is the sum of the norms of its coordinates.
  let g : lp E 1 := ⟨f, memℓp_gen (by simpa using hf)⟩
  calc ‖f‖ ≤ ‖g‖ := norm_le_norm_of_exponent_le one_ne_zero Fact.out fun _ ↦ le_rfl
    _ = ∑' i, ‖f i‖ := (hasSum_norm_one g).tsum_eq.symm

/-- The extended ℓ¹ norm is the sum of the extended norms of the coordinates. -/
theorem hasSum_enorm_one (y : lp E 1) : HasSum (fun i ↦ ‖y i‖ₑ) ‖y‖ₑ := by
  simp only [eNorm_eq_nnNorm]
  exact ENNReal.hasSum_coe.2 (NNReal.hasSum_coe.1 (hasSum_norm_one y))

/-- For `1 ≤ p < ∞`, the `p`-th power of the extended `ℓᵖ` norm is the sum of the `p`-th powers of
the extended norms of the coordinates. -/
theorem enorm_rpow_eq_tsum [Fact (1 ≤ p)] (hp : 0 < p.toReal) (f : lp E p) :
    ‖f‖ₑ ^ p.toReal = ∑' i, ‖f i‖ₑ ^ p.toReal := by
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le, lp.norm_rpow_eq_tsum hp,
    ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) ((lp.memℓp f).summable hp)]
  simp_rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le, ofReal_norm]

/-- Two sequences whose coordinates have the same norms have the same `ℓᵖ` norm. For instance,
the sequence of norms `i ↦ ‖f i‖` of `f ∈ ℓᵖ` has `ℓᵖ` norm `‖f‖`. -/
theorem norm_eq_of_forall_norm_eq {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)] {f : lp E p}
    {g : lp F p} (h : ∀ i, ‖f i‖ = ‖g i‖) : ‖f‖ = ‖g‖ := by
  rcases eq_or_ne p 0 with rfl | hp
  · have hs : {i | f i ≠ 0} = {i | g i ≠ 0} := by
      ext i
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← norm_ne_zero_iff, h i, norm_ne_zero_iff]
    simp only [norm_eq_card_dsupport, hs]
  · exact (norm_mono hp fun i ↦ (h i).le).antisymm (norm_mono hp fun i ↦ (h i).ge)

/-- **Domination by a multiple of a real `ℓᵖ` sequence.** For `p ≠ 0` and `0 ≤ K`, if the entries
of a family `f` satisfy `‖f j‖ ≤ K w j` for some real sequence `w ∈ ℓᵖ`, then `f` is the family of
entries of an element of `ℓᵖ` of norm at most `K ‖w‖`. -/
theorem exists_eq_and_norm_le_of_forall_norm_le_mul (hp : p ≠ 0) {K : ℝ} (hK : 0 ≤ K)
    (w : lp (fun _ : ι ↦ ℝ) p) {f : ∀ i, E i} (h : ∀ j, ‖f j‖ ≤ K * w j) :
    ∃ f' : lp E p, (∀ j, f' j = f j) ∧ ‖f'‖ ≤ K * ‖w‖ := by
  have hle (j : ι) : ‖f j‖ ≤ (K • w) j := by
    simpa only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] using h j
  refine ⟨⟨f, (lp.memℓp (K • w)).mono hle⟩, fun _ ↦ rfl, ?_⟩
  calc _ ≤ ‖K • w‖ := lp.norm_mono hp fun j ↦ (hle j).trans (Real.le_norm_self _)
    _ = K * ‖w‖ := by rw [lp.norm_const_smul hp, Real.norm_of_nonneg hK]

-- Mathlib does not mark `lp.norm_toNorm` as a simp lemma; the sequence of coordinate norms has
-- the same norm as `f`, so `simp` uses it here.
attribute [simp] norm_toNorm

/-- **Coordinates of a limit in `ℓᵖ`.** If `fₙ → f` in `ℓᵖ`, `xₙ → x`, and `e (fₙ i) = A xₙ` for
continuous maps `e` and `A` into a Hausdorff space, then `e (f i) = A x`. -/
theorem map_apply_eq_of_tendsto [Fact (1 ≤ p)] {α X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] {l : Filter α} [l.NeBot] {F : α → lp E p} {f : lp E p}
    (hF : Tendsto F l (𝓝 f)) {x : α → X} {y : X} (hx : Tendsto x l (𝓝 y)) {i : ι}
    {e : E i → Y} (he : Continuous e) {A : X → Y} (hA : Continuous A)
    (h : ∀ n, e (F n i) = A (x n)) : e (f i) = A y :=
  tendsto_nhds_unique (((he.tendsto _).comp (tendsto_pi_nhds.1
    ((lp.uniformContinuous_coe.continuous.tendsto f).comp hF) i)).congr h) ((hA.tendsto y).comp hx)

/-- The coordinates of the Hölder pairing `lp.holderL r B hBK e f` are `B i (e i) (f i)`. -/
@[simp]
theorem holderL_apply_apply_coe {𝕜 : Type*} [RCLike 𝕜] {F G : ι → Type*}
    [∀ i, NormedSpace 𝕜 (E i)] [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace 𝕜 (F i)]
    [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace 𝕜 (G i)] {q : ℝ≥0∞} (r : ℝ≥0∞)
    [p.HolderTriple q r] [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)]
    (B : (i : ι) → E i →L[𝕜] F i →L[𝕜] G i) {K : ℝ≥0} (hBK : ∀ i, ‖B i‖ ≤ K) (e : lp E p)
    (f : lp F q) (i : ι) : holderL r B hBK e f i = B i (e i) (f i) := by
  rw [holderL, LinearMap.mkContinuous₂_apply, coe_holderₗ_apply_apply]

/-- **Hölder's inequality in `ℓᵖ`, for finite sums.** For Hölder conjugate exponents `p` and `q`,
every finite sum of `‖f i‖ ‖g i‖` is at most `‖f‖ ‖g‖`. Unlike `lp.tsum_mul_le_mul_norm`, this
allows the exponents `1` and `∞`. -/
theorem sum_norm_mul_norm_le {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)] {q : ℝ≥0∞}
    [p.HolderConjugate q] (f : lp E p) (g : lp F q) (s : Finset ι) :
    ∑ i ∈ s, ‖f i‖ * ‖g i‖ ≤ ‖f‖ * ‖g‖ := by
  have : Fact (1 ≤ p) := ⟨ENNReal.HolderConjugate.one_le p q⟩
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  -- Multiply the sequences of norms pointwise into `ℓ¹`; that product has norm at most
  -- `‖f‖ * ‖g‖`.
  have h1 := sum_rpow_le_norm_rpow (p := 1) (by simp) (mulL ℝ ℝ 1 (toNorm f) (toNorm g)) s
  simp only [ENNReal.toReal_one, Real.rpow_one, mulL_apply_apply, coe_toNorm, norm_mul,
    norm_norm] at h1
  simpa using h1.trans (norm_mulL_apply_apply_le ℝ ℝ 1 (toNorm f) (toNorm g))

section Single

variable [DecidableEq ι]

/-- The scalar coordinate vectors in `lp` are linearly independent. -/
theorem linearIndependent_single_one :
    LinearIndependent 𝕜 (fun i : ι ↦ lp.single p i (1 : 𝕜)) := by
  apply LinearIndependent.of_comp (FunLike.coeLinearMap 𝕜 (lp (fun _ : ι ↦ 𝕜) p))
  have hcoe : FunLike.coeLinearMap 𝕜 (lp (fun _ : ι ↦ 𝕜) p) ∘
      (fun i : ι ↦ lp.single p i (1 : 𝕜)) = fun i ↦ Pi.single i (1 : 𝕜) := by
    funext i
    exact lp.coeFn_single p i 1
  rw [hcoe]
  exact Pi.linearIndependent_single_one ι 𝕜

/-- A vector in the span of a family of single-coordinate vectors vanishes outside their indices. -/
theorem apply_eq_zero_of_mem_span_single {κ : Type*} (f : κ → ι) {v : ∀ j, E (f j)}
    {x : lp E p} (hx : x ∈ Submodule.span 𝕜 (Set.range fun j ↦ lp.single p (f j) (v j)))
    {i : ι} (hi : i ∉ Set.range f) : x i = 0 := by
  have hle : Submodule.span 𝕜 (Set.range fun j ↦ lp.single p (f j) (v j)) ≤
      LinearMap.ker (evalₗ (𝕜 := 𝕜) E p i) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    apply LinearMap.mem_ker.mpr
    rw [evalₗ_apply]
    exact lp.single_apply_ne p (f j) (v j) (fun hij ↦ hi ⟨j, hij.symm⟩)
  simpa only [evalₗ_apply] using LinearMap.mem_ker.mp (hle hx)

/-- Evaluating a finite sum of single-coordinate vectors `∑ i ∈ s, lp.single p (g i) (v i)` at
`g j` for `j ∈ s` recovers `v j`, provided `g` is injective on `s`. -/
theorem sum_single_apply_of_injOn_of_mem {κ : Type*} {s : Finset κ} {g : κ → ι}
    {v : ∀ i, E (g i)} {j : κ} (hg : Set.InjOn g s) (hj : j ∈ s) :
    (∑ i ∈ s, lp.single p (g i) (v i)) (g j) = v j := by
  rw [FunLike.coe_sum, Finset.sum_apply, Finset.sum_eq_single j
    (fun i hi hne ↦ lp.single_apply_ne p (g i) (v i) fun h ↦ hne (hg hi hj h.symm))
    (fun h ↦ absurd hj h), lp.single_apply_self]

/-- Evaluating a finite sum of single-coordinate vectors `∑ i ∈ s, lp.single p (g i) (v i)` at a
coordinate `k` not equal to `g i` for any `i ∈ s` returns `0`. -/
theorem sum_single_apply_eq_zero_of_forall_ne {κ : Type*} {s : Finset κ} {g : κ → ι}
    {v : ∀ i, E (g i)} {k : ι} (hk : ∀ i ∈ s, k ≠ g i) :
    (∑ i ∈ s, lp.single p (g i) (v i)) k = 0 := by
  rw [FunLike.coe_sum, Finset.sum_apply]
  exact Finset.sum_eq_zero fun i hi ↦ lp.single_apply_ne p (g i) (v i) (hk i hi)

/-- The norm of a finite sum of coordinate vectors at distinct indices is the `ℓᵖ` norm of
their values, even when the sum is indexed by a different type. -/
theorem norm_sum_single_of_injOn {κ : Type*} {s : Finset κ} {g : κ → ι}
    (hp : 0 < p.toReal) (hg : Set.InjOn g s) (v : ∀ i, E (g i)) :
    ‖∑ i ∈ s, lp.single p (g i) (v i)‖ ^ p.toReal = ∑ i ∈ s, ‖v i‖ ^ p.toReal := by
  classical
  rw [lp.norm_rpow_eq_tsum hp]
  calc
    ∑' k, ‖(∑ i ∈ s, lp.single p (g i) (v i)) k‖ ^ p.toReal =
        ∑ k ∈ s.image g, ‖(∑ i ∈ s, lp.single p (g i) (v i)) k‖ ^ p.toReal := by
      apply tsum_eq_sum
      intro k hk
      rw [sum_single_apply_eq_zero_of_forall_ne (by simpa [eq_comm] using hk)]
      simp [Real.zero_rpow hp.ne']
    _ = ∑ i ∈ s, ‖v i‖ ^ p.toReal := by
      rw [Finset.sum_image hg]
      exact Finset.sum_congr rfl fun i hi ↦ by
        rw [sum_single_apply_of_injOn_of_mem hg hi]

/-- The `p`-th power of the extended norm of a finite sum of coordinate vectors at distinct
indices is the sum of the `p`-th powers of the extended norms of their values, even when the sum is
indexed by a different type. -/
theorem enorm_sum_single_of_injOn [Fact (1 ≤ p)] {κ : Type*} {s : Finset κ} {g : κ → ι}
    (hp : 0 < p.toReal) (hg : Set.InjOn g s) (v : ∀ i, E (g i)) :
    ‖∑ i ∈ s, lp.single p (g i) (v i)‖ₑ ^ p.toReal = ∑ i ∈ s, ‖v i‖ₑ ^ p.toReal := by
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le,
    norm_sum_single_of_injOn hp hg, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
  simp_rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le, ofReal_norm]

/-- If the `N` entries of a finite sum of single-coordinate vectors have norm at most `C`, then the
`ℓᵖ` norm of the sum is at most `N^{1/p} C`, where `1/∞ = 0`. -/
theorem norm_sum_single_le_card_rpow_mul (hp : 0 < p) {s : Finset ι} {f : ∀ i, E i} {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ i ∈ s, ‖f i‖ ≤ C) :
    ‖∑ i ∈ s, lp.single p i (f i)‖ ≤ (s.card : ℝ) ^ p.toReal⁻¹ * C := by
  rcases eq_or_ne p ∞ with rfl | hp'
  · rw [ENNReal.toReal_top, inv_zero, Real.rpow_zero, one_mul]
    refine lp.norm_le_of_forall_le hC fun j ↦ ?_
    simp only [FunLike.coe_sum, Finset.sum_apply, lp.coeFn_single, Finset.sum_pi_single]
    split_ifs with hj
    · exact hf j hj
    · simpa using hC
  · have hr : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hp'
    rw [← Real.rpow_le_rpow_iff (lp.norm_nonneg' _) (by positivity) hr, lp.norm_sum_single hr,
      Real.mul_rpow (by positivity) hC, Real.rpow_inv_rpow (Nat.cast_nonneg _) hr.ne',
      ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun i hi ↦
      Real.rpow_le_rpow (norm_nonneg _) (hf i hi) hr.le

/-- The support of a finite sum of single-coordinate vectors is contained in the image of its
indexing finset. -/
theorem support_sum_single_subset {κ : Type*} {s : Finset κ} {g : κ → ι}
    {v : ∀ i, E (g i)} :
    {k | (∑ i ∈ s, lp.single p (g i) (v i)) k ≠ 0} ⊆ Set.image g (s : Set κ) := by
  intro k hk
  by_contra h
  apply hk
  apply sum_single_apply_eq_zero_of_forall_ne
  intro i hi hki
  exact h ⟨i, hi, hki.symm⟩

/-- For `0 < p < ∞` and distinct indices `i ≠ j`, the `ℓᵖ` norm of the difference of two
single-coordinate vectors is `(‖x‖ ^ p + ‖y‖ ^ p) ^ (1 / p)`. -/
theorem norm_single_sub_single_of_ne (hp : 0 < p.toReal) {i j : ι} (hij : i ≠ j)
    (x : E i) (y : E j) :
    ‖lp.single p i x - lp.single p j y‖ = (‖x‖ ^ p.toReal + ‖y‖ ^ p.toReal) ^ (1 / p.toReal) := by
  let f : ∀ k, E k := Pi.single i x + Pi.single j (-y)
  have hsum : ∑ k ∈ ({i, j} : Finset ι), lp.single p k (f k) =
      lp.single p i x - lp.single p j y := by
    rw [Finset.sum_pair hij, sub_eq_add_neg, ← lp.single_neg]
    simp [f, hij, hij.symm]
  rw [one_div, Real.eq_rpow_inv (lp.norm_nonneg' _) (by positivity) hp.ne', ← hsum,
    lp.norm_sum_single hp, Finset.sum_pair hij]
  simp [f, hij, hij.symm]

/-- For `1 ≤ p < ∞` and distinct indices `i ≠ j`, the distance between `lp.single p i x` and
`lp.single p j y` is `(‖x‖ ^ p + ‖y‖ ^ p) ^ (1 / p)`. -/
theorem dist_single_single_of_ne [Fact (1 ≤ p)] (hp : p ≠ ∞) {i j : ι}
    (hij : i ≠ j) (x : E i) (y : E j) :
    dist (lp.single p i x) (lp.single p j y) =
      (‖x‖ ^ p.toReal + ‖y‖ ^ p.toReal) ^ (1 / p.toReal) := by
  have hp₀ : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  rw [dist_eq_norm, norm_single_sub_single_of_ne hp₀ hij]

/-- Distinct unit coordinate vectors in `ℓ²(ι, G)` sit at pairwise distance `√2`. -/
theorem dist_single_one_eq_sqrt_two {G : Type*} [NormedAddCommGroup G] [One G] [NormOneClass G]
    {i j : ι} (hij : i ≠ j) :
    dist (lp.single (E := fun _ : ι ↦ G) 2 i 1) (lp.single 2 j 1) = √2 := by
  rw [dist_single_single_of_ne (by simp) hij, Real.sqrt_eq_rpow]
  norm_num

omit [DecidableEq ι] in
/-- For an infinite index type, the scalar sequence space `lp` is not a finite module. -/
theorem not_finite [Infinite ι] [StrongRankCondition 𝕜] :
    ¬ Module.Finite 𝕜 (lp (fun _ : ι ↦ 𝕜) p) := fun _ ↦ by
  classical
  exact Module.Finite.not_linearIndependent_of_infinite _
    (linearIndependent_single_one (ι := ι) (𝕜 := 𝕜) (p := p))

end Single

/-- The single-coordinate inclusion `lp.single p i` as a linear isometry (`1 ≤ p ≤ ∞`). This is
the `lp` counterpart of `PiLp.singleLI` in `TauCeti.Analysis.Normed.Lp.PiLp.Basic`. -/
noncomputable def singleLI (𝕜 : Type*) (E : ι → Type*) [∀ i, NormedAddCommGroup (E i)]
    [NormedRing 𝕜] [∀ i, Module 𝕜 (E i)] [∀ i, IsBoundedSMul 𝕜 (E i)]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] [DecidableEq ι] (i : ι) : E i →ₗᵢ[𝕜] lp E p where
  toLinearMap := (singleContinuousLinearMap 𝕜 E p i).toLinearMap
  norm_map' := lp.norm_single (zero_lt_one.trans_le Fact.out) i

/-- Applying `lp.singleLI` gives `lp.single`. -/
@[simp]
theorem singleLI_apply [Fact (1 ≤ p)] [DecidableEq ι] (i : ι) (x : E i) :
    singleLI 𝕜 E p i x = lp.single p i x :=
  (rfl)

/-- Forgetting the isometry on `lp.singleLI` recovers `lp.singleContinuousLinearMap`. -/
@[simp]
theorem toContinuousLinearMap_singleLI [Fact (1 ≤ p)] [DecidableEq ι] (i : ι) :
    (singleLI 𝕜 E p i).toContinuousLinearMap = singleContinuousLinearMap 𝕜 E p i := by
  ext x
  rfl

/-- Evaluating a single-coordinate vector at its own coordinate is the identity continuous linear
map. -/
@[simp]
theorem evalCLM_comp_singleContinuousLinearMap [Fact (1 ≤ p)] [DecidableEq ι] (i : ι) :
    (evalCLM 𝕜 E p i).comp (singleContinuousLinearMap 𝕜 E p i) = .id 𝕜 (E i) := by
  ext x
  simp

/-- Bundled coordinate evaluation at `i` is a left inverse to the single-coordinate inclusion at
`i`. -/
theorem leftInverse_evalCLM_singleContinuousLinearMap [Fact (1 ≤ p)] [DecidableEq ι] (i : ι) :
    Function.LeftInverse (evalCLM 𝕜 E p i) (singleContinuousLinearMap 𝕜 E p i) :=
  fun x ↦ by simp

/-- Bundled coordinate evaluation on `lp E p` is surjective at every coordinate. -/
theorem evalCLM_surjective [Fact (1 ≤ p)] (i : ι) :
    Function.Surjective (evalCLM 𝕜 E p i) := by
  classical
  exact fun x ↦ ⟨lp.single p i x, by simp⟩

/-- The square of the `ℓ²` norm of a finite sum of single-coordinate vectors is the sum of the
squared norms of the coordinates. -/
theorem norm_sum_single_sq [DecidableEq ι] (f : ∀ i, E i) (s : Finset ι) :
    ‖∑ i ∈ s, lp.single 2 i (f i)‖ ^ 2 = ∑ i ∈ s, ‖f i‖ ^ 2 := by
  simpa [Real.rpow_two] using lp.norm_sum_single (E := E) (p := 2) (by norm_num) f s

/-- The extended `ℓ²` norm of a finite sum of single-coordinate vectors is the square root of the
sum of the squared extended norms of the coordinates. -/
theorem enorm_sum_single [DecidableEq ι] (f : ∀ i, E i) (s : Finset ι) :
    ‖∑ i ∈ s, lp.single 2 i (f i)‖ₑ = (∑ i ∈ s, ‖f i‖ₑ ^ 2) ^ (2⁻¹ : ℝ) := by
  have h : ‖∑ i ∈ s, lp.single 2 i (f i)‖ = (∑ i ∈ s, ‖f i‖ ^ 2) ^ (2⁻¹ : ℝ) := by
    rw [← norm_sum_single_sq, ← one_div, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]
  rw [← ofReal_norm, h, ← ENNReal.ofReal_rpow_of_nonneg
      (Finset.sum_nonneg fun _ _ ↦ by positivity) (by norm_num),
    ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
  simp_rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- Evaluating `v - ∑ i ∈ s, lp.single p i (v i)` at coordinate `j` gives `0` on `s` and `v j`
outside `s`. -/
theorem sub_sum_single_apply [DecidableEq ι] (v : lp E p) (s : Finset ι) (j : ι) :
    (v - ∑ i ∈ s, lp.single p i (v i)) j = if j ∈ s then 0 else v j := by
  simp only [FunLike.coe_sub, FunLike.coe_sum, lp.coeFn_single, Pi.sub_apply, Finset.sum_apply,
    Finset.sum_pi_single]
  split_ifs <;> simp

/-- Subtracting the partial sum of coordinate vectors over a finite set `s` does not increase the
`ℓᵖ` norm, for every exponent `p` (including `p = 0`, where the norm counts the nonzero coordinates,
and `p = ∞`). -/
theorem norm_sub_sum_single_le [DecidableEq ι] (v : lp E p) (s : Finset ι) :
    ‖v - ∑ i ∈ s, lp.single p i (v i)‖ ≤ ‖v‖ := by
  rcases eq_or_ne p 0 with rfl | hp
  · -- For `p = 0` the norm counts the nonzero coordinates, and no new ones appear.
    rw [norm_eq_card_dsupport, norm_eq_card_dsupport, Nat.cast_le]
    refine Finset.card_le_card (Set.Finite.toFinset_subset_toFinset.2 fun j hj ↦ ?_)
    rw [Set.mem_ofPred_eq, sub_sum_single_apply] at hj
    split_ifs at hj
    exacts [(hj rfl).elim, hj]
  · refine lp.norm_mono hp fun j ↦ ?_
    rw [sub_sum_single_apply]
    split_ifs <;> simp

/-- A bounded family whose coordinate norms tend to `0` along the cofinite filter is the sum in
`lp E ∞` of its coordinates, each placed at its index. -/
theorem hasSum_single_of_tendsto_cofinite [DecidableEq ι] {a : lp E ∞}
    (ha : Tendsto (fun i ↦ ‖a i‖) cofinite (𝓝 0)) :
    HasSum (fun i ↦ lp.single ∞ i (a i)) a := by
  refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
  have hfin := ha.eventually (gt_mem_nhds (half_pos hε))
  refine ⟨(eventually_cofinite.1 hfin).toFinset, fun s hs ↦ ?_⟩
  rw [dist_comm, dist_eq_norm]
  refine (lp.norm_le_of_forall_le (half_pos hε).le fun j ↦ ?_).trans_lt (half_lt_self hε)
  rw [sub_sum_single_apply]
  split_ifs with hj
  · simpa using (half_pos hε).le
  · have hj' : ‖a j‖ < ε / 2 := by
      by_contra h
      exact hj (hs (by simpa using h))
    exact hj'.le

variable (p) in
/-- The family supported at `i` with value `star a` is the adjoint of the one with value `a`. -/
@[simp]
theorem single_star [DecidableEq ι] [∀ i, StarAddMonoid (E i)] [∀ i, NormedStarGroup (E i)]
    (i : ι) (a : E i) : lp.single p i (star a) = star (lp.single p i a) :=
  lp.ext <| funext fun j ↦ by simp [Pi.single_star]

/-- The family supported at `i` with value `a * b` is the product of those with values `a` and
`b`. -/
@[simp]
theorem single_mul [DecidableEq ι] {A : ι → Type*} [∀ i, NonUnitalNormedRing (A i)] (i : ι)
    (a b : A i) : lp.single ∞ i (a * b) = lp.single ∞ i a * lp.single ∞ i b :=
  lp.ext <| by simp [lp.coeFn_single, Pi.single_mul]

section Operator

open ContinuousLinearMap

variable {𝕜 R F : Type*} [NontriviallyNormedField 𝕜] [NormedRing R] [NormedAlgebra 𝕜 R]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [Module R F] [IsBoundedSMul R F]
  [IsScalarTower 𝕜 R F] [DecidableEq ι]

/-- The operator `v ↦ (aᵢ v)ᵢ` from `F` to `ℓ²(F)` has norm at most `‖(aᵢ)‖_{ℓ²}`. -/
theorem norm_sum_single_comp_lsmul_le (s : Finset ι) (a : ι → R) :
    ‖∑ i ∈ s, (lp.singleContinuousLinearMap 𝕜 (fun _ : ι ↦ F) 2 i).comp (lsmul 𝕜 R (a i))‖ ≤
      ‖∑ i ∈ s, lp.single 2 i (a i)‖ := by
  refine opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  simp only [sum_apply, coe_comp, Function.comp_apply, lsmul_apply,
    lp.singleContinuousLinearMap_apply]
  rw [lp.norm_sum_single_sq, mul_pow, lp.norm_sum_single_sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_smul_le _ _) 2

/-- The operator `(wᵢ) ↦ ∑ᵢ aᵢ wᵢ` from `ℓ²(F)` to `F` has norm at most `‖(aᵢ)‖_{ℓ²}`. -/
theorem norm_sum_lsmul_comp_evalCLM_le (s : Finset ι) (a : ι → R) :
    ‖∑ i ∈ s, (lsmul 𝕜 R (a i)).comp (lp.evalCLM 𝕜 (fun _ : ι ↦ F) 2 i)‖ ≤
      ‖∑ i ∈ s, lp.single 2 i (a i)‖ := by
  refine opNorm_le_bound _ (norm_nonneg _) fun w ↦ ?_
  have ha : √(∑ i ∈ s, ‖a i‖ ^ 2) = ‖∑ i ∈ s, lp.single 2 i (a i)‖ := by
    rw [← lp.norm_sum_single_sq, Real.sqrt_sq (norm_nonneg _)]
  have hw : √(∑ i ∈ s, ‖w i‖ ^ 2) ≤ ‖w‖ := by
    refine Real.sqrt_le_iff.2 ⟨norm_nonneg _, ?_⟩
    simpa [Real.rpow_two] using lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) w s
  simp only [sum_apply, coe_comp, Function.comp_apply, lsmul_apply, evalCLM_apply]
  calc ‖∑ i ∈ s, a i • w i‖
      ≤ ∑ i ∈ s, ‖a i‖ * ‖w i‖ := (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦
        norm_smul_le _ _)
    _ ≤ √(∑ i ∈ s, ‖a i‖ ^ 2) * √(∑ i ∈ s, ‖w i‖ ^ 2) := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ ‖∑ i ∈ s, lp.single 2 i (a i)‖ * ‖w‖ := by rw [ha]; gcongr

end Operator

section NonzeroEntries

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] [Countable ι]

/-- For a countable index set, the points of `lp E p` with no zero entry form a `G_δ` set. -/
theorem isGδ_setOf_forall_apply_ne_zero : IsGδ {x : lp E p | ∀ i, x i ≠ 0} := by
  rw [Set.ofPred_forall]
  exact .iInter_of_isOpen fun i ↦
    isOpen_ne_fun (lp.lipschitzWith_one_eval p i).continuous continuous_const

/-- For a countable family of normed additive groups in which zero is not isolated, the
points of `lp E p` with no zero entry are dense. -/
theorem dense_setOf_forall_apply_ne_zero [∀ i, NeBot (𝓝[≠] (0 : E i))] :
    Dense {x : lp E p | ∀ i, x i ≠ 0} := by
  intro x
  rw [Metric.mem_closure_iff]
  intro ε hε
  -- Perturb only the zero entries, with a total error less than ε.
  obtain ⟨δ, hδ, c, hc, hcε⟩ :=
    NNReal.exists_pos_sum_of_countable (Real.toNNReal_pos.mpr hε).ne' ι
  have aux (i : ι) : ∃ w : E i, x i + w ≠ 0 ∧ ‖w‖ ≤ δ i := by
    by_cases hi : x i = 0
    · have h : (0 : E i) ∈ closure {0}ᶜ := mem_closure_iff_nhdsWithin_neBot.mpr inferInstance
      obtain ⟨w, hw, hwδ⟩ := Metric.mem_closure_iff.mp h _ (NNReal.coe_pos.mpr (hδ i))
      exact ⟨w, by simpa [hi] using hw, by simpa using hwδ.le⟩
    · exact ⟨0, by simpa using hi, by simp⟩
  choose w hw hle using aux
  have hs := NNReal.hasSum_coe.mpr hc
  have hw' := hs.summable.of_nonneg_of_le (fun i ↦ norm_nonneg (w i)) hle
  let v : lp E p := ⟨w, Memℓp.of_exponent_ge
    (memℓp_gen (by simpa using hw')) (Fact.out : 1 ≤ p)⟩
  refine ⟨x + v, hw, ?_⟩
  rw [dist_eq_norm, sub_add_cancel_left, norm_neg]
  exact ((norm_le_tsum_norm v hw').trans (hw'.tsum_le_tsum hle hs.summable)).trans_lt
    (by simpa [hs.tsum_eq, Real.toNNReal_of_nonneg hε.le] using NNReal.coe_lt_coe.mpr hcε)

end NonzeroEntries

section Density

/-- Finitely supported families are dense in `lp E p` for `1 ≤ p < ∞`. -/
theorem dense_setOf_finite_support {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    Dense {f : lp E p | Set.Finite {i | f i ≠ 0}} := by
  classical
  intro f
  refine mem_closure_of_tendsto (lp.hasSum_single hp f) (Eventually.of_forall fun s ↦ ?_)
  rw [Set.mem_ofPred_eq]
  exact (s.finite_toSet.image id).subset (support_sum_single_subset (g := id))

variable {ι 𝕜 : Type*} {E : ι → Type*} [NontriviallyNormedField 𝕜]
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Bounded convergence on coordinate vectors.** For `p ≠ ∞`, a uniformly bounded family of
operators on `lp E p` that converges at every coordinate vector `single i x` converges at every
vector. -/
theorem tendsto_apply_of_tendsto_apply_single [DecidableEq ι] {Z : Type*}
    [SeminormedAddCommGroup Z] [NormedSpace 𝕜 Z] (hp : p ≠ ∞) {α : Type*} {l : Filter α}
    {f : α → lp E p →L[𝕜] Z} {g : lp E p →L[𝕜] Z} {C : ℝ} (hC : ∀ᶠ a in l, ‖f a‖ ≤ C)
    (h : ∀ i (x : E i), Tendsto (fun a ↦ f a (lp.single p i x)) l (𝓝 (g (lp.single p i x))))
    (x : lp E p) : Tendsto (fun a ↦ f a x) l (𝓝 (g x)) := by
  let D : Submodule 𝕜 (lp E p) :=
    { carrier := {y | Tendsto (fun a ↦ f a y) l (𝓝 (g y))}
      add_mem' := fun hy hz ↦ by simpa only [Set.mem_ofPred_eq, map_add] using hy.add hz
      zero_mem' := by simpa only [Set.mem_ofPred_eq, map_zero] using tendsto_const_nhds
      smul_mem' := fun c y hy ↦ by simpa only [Set.mem_ofPred_eq, map_smul] using hy.const_smul c }
  have hD : Dense (D : Set (lp E p)) := fun y ↦
    mem_closure_of_tendsto (lp.hasSum_single hp y)
      (Eventually.of_forall fun s ↦ D.sum_mem fun i _ ↦ h i (y i))
  exact ContinuousLinearMap.tendsto_apply_of_dense hD hC (fun y hy ↦ hy) x

end Density

section Nontrivial

variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] {p : ℝ≥0∞}

/-- The single-coordinate embedding `lp.single p i` is injective at every exponent. -/
theorem single_injective [DecidableEq ι] (p : ℝ≥0∞) (i : ι) :
    Function.Injective (lp.single (E := E) p i) :=
  fun _ _ hab => by simpa only [lp.single_apply_self] using congr($hab i)

/-- `lp E p` is nontrivial whenever at least one summand `E i` is nontrivial. -/
theorem nontrivial_at (i : ι) [Nontrivial (E i)] : Nontrivial (lp E p) := by
  classical
  exact (single_injective p i).nontrivial

/-- `lp E p` is nontrivial if and only if at least one summand `E i` is nontrivial. -/
theorem nontrivial_iff : Nontrivial (lp E p) ↔ ∃ i, Nontrivial (E i) := by
  refine ⟨fun ⟨x, y, hxy⟩ => ?_, fun ⟨i, _⟩ => nontrivial_at i⟩
  by_contra! h
  exact hxy (lp.ext (funext fun i => (h i).elim (x i) (y i)))

/-- `lp E p` is nontrivial when `ι` is inhabited and `E default` is nontrivial. -/
instance instNontrivial [Inhabited ι] [Nontrivial (E default)] : Nontrivial (lp E p) :=
  nontrivial_at default

/-- `lp E p` is nontrivial when `ι` is nonempty and every summand `E i` is nontrivial. -/
instance instNontrivialOfNonempty [Nonempty ι] [∀ i, Nontrivial (E i)] : Nontrivial (lp E p) :=
  ‹Nonempty ι›.elim fun i => nontrivial_at i

end Nontrivial

/-- For `p ≠ ∞`, every vector of `lp E p` vanishes outside a countable set of indices. -/
theorem countable_dsupport (hp : p ≠ ∞) (f : lp E p) : {i | f i ≠ 0}.Countable :=
  (lp.memℓp f).countable_dsupport hp

section Separability

/-- Each coordinate fibre of a separable `lp E p` space (`1 ≤ p ≤ ∞`) is separable, since it embeds
isometrically via `lp.single p i`. -/
theorem separableSpace_apply_of_separableSpace [Fact (1 ≤ p)]
    [TopologicalSpace.SeparableSpace (lp E p)] (i : ι) :
    TopologicalSpace.SeparableSpace (E i) := by
  classical
  have := UniformSpace.secondCountable_of_separable (lp E p)
  have := (lp.isometry_single (E := E) (p := p) i).isEmbedding.secondCountableTopology
  infer_instance

/-- If `lp E p` (`1 ≤ p ≤ ∞`) is separable, at most countably many fibres `E i` are nontrivial. -/
theorem countable_nontrivial_of_separableSpace [Fact (1 ≤ p)]
    [TopologicalSpace.SeparableSpace (lp E p)] :
    {i | Nontrivial (E i)}.Countable := by
  classical
  let v : ∀ i, E i := fun i ↦ if h : ∃ x : E i, x ≠ 0 then h.choose else 0
  have hv {i : ι} (hi : Nontrivial (E i)) : v i ≠ 0 := by
    have hex : ∃ x : E i, x ≠ 0 := exists_ne 0
    simpa only [v, dite_eq_left hex] using hex.choose_spec
  have hd : {i | Nontrivial (E i)}.PairwiseDisjoint
      fun i : ι ↦ Metric.ball (lp.single p i (v i)) (‖v i‖ / 2) := by
    intro i _ j _ hij
    refine Metric.ball_disjoint_ball ?_
    have hi' := (lp.lipschitzWith_one_eval p i).dist_le_mul
      (lp.single p i (v i)) (lp.single p j (v j))
    have hj' := (lp.lipschitzWith_one_eval p j).dist_le_mul
      (lp.single p i (v i)) (lp.single p j (v j))
    simp only [NNReal.coe_one, one_mul, lp.single_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne hij, Pi.single_eq_of_ne' hij, dist_zero_right, dist_zero_left] at hi' hj'
    linarith
  exact hd.countable_of_isOpen (fun _ _ ↦ Metric.isOpen_ball)
    fun i hi ↦ ⟨_, Metric.mem_ball_self (half_pos (norm_pos_iff.2 (hv hi)))⟩

variable (E p) in
/-- If `lp E p` (`1 ≤ p`) is separable and every fibre `E i` is nontrivial, then the index type `ι`
is countable. -/
theorem countable_of_separableSpace [∀ i, Nontrivial (E i)] [Fact (1 ≤ p)]
    [TopologicalSpace.SeparableSpace (lp E p)] : Countable ι :=
  Set.countable_univ_iff.mp <|
    (countable_nontrivial_of_separableSpace (E := E) (p := p)).mono
      fun i _ ↦ (inferInstance : Nontrivial (E i))

/-- For a finite exponent `1 ≤ p < ∞`, `lp E p` is separable when every fibre `E i` is separable
and at most countably many fibres are nontrivial. -/
theorem separableSpace_of_countable_nontrivial [∀ i, TopologicalSpace.SeparableSpace (E i)]
    [Fact (1 ≤ p)] (hc : {i | Nontrivial (E i)}.Countable) (hp : p ≠ ∞) :
    TopologicalSpace.SeparableSpace (lp E p) := by
  classical
  have := hc.to_subtype
  set S : Set (lp E p) := ⋃ i : {i // Nontrivial (E i)}, Set.range (lp.single p i.val)
  have hS : TopologicalSpace.IsSeparable S :=
    .iUnion fun i ↦ TopologicalSpace.isSeparable_range (lp.isometry_single i.val).continuous
  rw [← TopologicalSpace.isSeparable_univ_iff]
  -- Every element is the limit of the finite sums of its coordinate vectors, whose nonzero terms
  -- lie in the additive span of `S`.
  refine (hS.span (R := ℕ)).closure.mono fun f _ ↦
    mem_closure_of_tendsto (lp.hasSum_single hp f) (Filter.Eventually.of_forall fun s ↦ ?_)
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  by_cases hfi : f i = 0
  · simp [hfi]
  · exact Submodule.subset_span (Set.mem_iUnion.2 ⟨⟨i, ⟨⟨f i, 0, hfi⟩⟩⟩, f i, rfl⟩)

/-- For a finite exponent and a countable index type, `lp E p` is separable when every `E i` is.
-/
theorem separableSpace [Countable ι] [∀ i, TopologicalSpace.SeparableSpace (E i)]
    [Fact (1 ≤ p)] (hp : p ≠ ⊤) : TopologicalSpace.SeparableSpace (lp E p) :=
  separableSpace_of_countable_nontrivial (Set.to_countable _) hp

/-- **Separability of `lp E p` (`1 ≤ p < ∞`).** For a finite exponent `1 ≤ p < ∞`, `lp E p` is
separable if and only if every coordinate fibre `E i` is separable and `{i | Nontrivial (E i)}` is
countable. -/
theorem separableSpace_iff [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    TopologicalSpace.SeparableSpace (lp E p) ↔
      (∀ i, TopologicalSpace.SeparableSpace (E i)) ∧ {i | Nontrivial (E i)}.Countable :=
  ⟨fun _ ↦ ⟨separableSpace_apply_of_separableSpace (p := p),
      countable_nontrivial_of_separableSpace (p := p)⟩,
    fun ⟨_, hc⟩ ↦ separableSpace_of_countable_nontrivial hc hp⟩

/-- For `1 ≤ p < ∞` and nontrivial separable fibres `E i`, `lp E p` is separable if and only if the
index type `ι` is countable. -/
theorem separableSpace_iff_countable [∀ i, Nontrivial (E i)]
    [∀ i, TopologicalSpace.SeparableSpace (E i)] [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    TopologicalSpace.SeparableSpace (lp E p) ↔ Countable ι :=
  ⟨fun _ ↦ countable_of_separableSpace E p, fun _ ↦ separableSpace hp⟩

/-- Over an uncountable index type with nontrivial fibres `E i`, `lp E p` (`1 ≤ p ≤ ∞`) is not
separable. -/
theorem not_separableSpace_of_not_countable [∀ i, Nontrivial (E i)] [Fact (1 ≤ p)]
    (hι : ¬ Countable ι) : ¬ TopologicalSpace.SeparableSpace (lp E p) :=
  fun _ ↦ hι (countable_of_separableSpace E p)

/-- Over a nondegenerate closed real interval `[a, b]` (`a < b`) with nontrivial fibres `E i`,
`lp E p` (`1 ≤ p ≤ ∞`) is not separable; in particular `ℓ²([0, 1], 𝕜)` is not separable. -/
theorem not_separableSpace_Icc {a b : ℝ} {E : Set.Icc a b → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, Nontrivial (E i)] [Fact (1 ≤ p)] (hab : a < b) :
    ¬ TopologicalSpace.SeparableSpace (lp E p) :=
  not_separableSpace_of_not_countable fun hc ↦
    hab.not_ge (Cardinal.Real.Icc_countable_iff.mp (Set.countable_coe_iff.mp hc))

end Separability

/-- For an element `ζ` of an iterated `ℓᵖ` space (`1 ≤ p` and `0 < p.toReal`), the `p`-th powers of
the coordinate norms `‖ζ x.1 x.2‖ ^ p.toReal` are summable over `ι₁ × ι₂`. -/
theorem summable_norm_rpow_prod {ι₁ ι₂ : Type*} {G : ι₁ → ι₂ → Type*}
    [∀ i j, NormedAddCommGroup (G i j)] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 0 < p.toReal)
    (ζ : lp (fun i ↦ lp (G i) p) p) :
    Summable fun x : ι₁ × ι₂ ↦ ‖ζ x.1 x.2‖ ^ p.toReal :=
  (summable_prod_of_nonneg fun _ ↦ by positivity).2
    ⟨fun i ↦ (lp.memℓp (ζ i)).summable hp, ((lp.memℓp ζ).summable hp).congr fun i ↦ by
      simpa using (lp.hasSum_norm hp (ζ i)).tsum_eq.symm⟩

/-- An element `ζ` of an iterated `ℓᵖ` space (`1 ≤ p`) lies in `ℓᵖ` on `ι₁ × ι₂`. -/
theorem memℓp_prod {ι₁ ι₂ : Type*} {G : ι₁ → ι₂ → Type*} [∀ i j, NormedAddCommGroup (G i j)]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (ζ : lp (fun i ↦ lp (G i) p) p) :
    Memℓp (fun x : ι₁ × ι₂ ↦ ζ x.1 x.2) p := by
  rcases eq_or_ne p ∞ with rfl | hp
  · refine memℓp_infty ⟨‖ζ‖, ?_⟩
    rintro _ ⟨⟨i, j⟩, rfl⟩
    exact (lp.norm_apply_le_norm ENNReal.top_ne_zero (ζ i) j).trans
      (lp.norm_apply_le_norm ENNReal.top_ne_zero ζ i)
  · exact memℓp_gen <| lp.summable_norm_rpow_prod
      (ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp) ζ

end lp

section Smul

variable {ι 𝕜 : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] {p : ℝ≥0∞} [NormedRing 𝕜]
  [∀ i, Module 𝕜 (E i)] [∀ i, IsBoundedSMul 𝕜 (E i)]

/-- Multiplying a sequence by a unit does not change whether it lies in `ℓᵖ`. -/
theorem IsUnit.memℓp_smul_iff {c : 𝕜} (hc : IsUnit c) {f : ∀ i, E i} :
    Memℓp (c • f) p ↔ Memℓp f p := by
  obtain ⟨u, rfl⟩ := hc
  refine ⟨fun hf ↦ ?_, fun hf ↦ hf.const_smul _⟩
  simpa [smul_smul] using hf.const_smul (↑u⁻¹ : 𝕜)

end Smul

section Geometric

variable {E : ℕ → Type*} [∀ i, NormedAddCommGroup (E i)] {p : ℝ≥0∞} {C r : ℝ}

/-- A sequence whose terms are bounded by a geometric sequence `C rⁱ` with `r < 1` lies in every
`ℓᵖ` with `p ≠ 0`. For `r < 0` the bounds force the sequence to vanish. -/
theorem Memℓp.of_norm_le_geometric {f : ∀ i, E i} (hr1 : r < 1)
    (hf : ∀ i, ‖f i‖ ≤ C * r ^ i) (hp : p ≠ 0) : Memℓp f p := by
  rcases sign_cases_of_C_mul_pow_nonneg fun i ↦ (norm_nonneg _).trans (hf i) with rfl | ⟨hC0, hr0⟩
  · obtain rfl : f = 0 := funext fun i ↦ norm_le_zero_iff.1 (by simpa using hf i)
    exact zero_memℓp
  have hgeom (t : ℝ≥0∞) (ht : 0 < t.toReal) : Memℓp f t := by
    refine memℓp_gen <| Summable.of_nonneg_of_le (fun i ↦ by positivity) (fun i ↦ ?_)
      ((summable_geometric_of_lt_one (by positivity)
        (Real.rpow_lt_one hr0 hr1 ht)).mul_left (C ^ t.toReal))
    calc ‖f i‖ ^ t.toReal ≤ (C * r ^ i) ^ t.toReal :=
          Real.rpow_le_rpow (norm_nonneg _) (hf i) ht.le
      _ = C ^ t.toReal * (r ^ t.toReal) ^ i := by
          rw [Real.mul_rpow hC0.le (by positivity), Real.rpow_pow_comm hr0]
  rcases eq_or_ne p ∞ with rfl | hptop
  · exact (hgeom 1 (by simp)).of_exponent_ge le_top
  · exact hgeom p (ENNReal.toReal_pos hp hptop)

/-- A two-sided sequence whose terms are bounded by `C r^{|i|}` with `r < 1` lies in every `ℓᵖ`
with `p ≠ 0`. -/
theorem Memℓp.of_norm_le_geometric_natAbs {G : ℤ → Type*} [∀ i, NormedAddCommGroup (G i)]
    {f : ∀ i, G i} (hr1 : r < 1) (hf : ∀ i, ‖f i‖ ≤ C * r ^ i.natAbs)
    (hp : p ≠ 0) : Memℓp f p := by
  -- Each half of the sequence is dominated by the geometric sequence `C rⁱ`.
  have hnat := Memℓp.of_norm_le_geometric (f := fun i : ℕ ↦ f i) hr1 (fun i ↦ hf i) hp
  have hneg := Memℓp.of_norm_le_geometric (f := fun i : ℕ ↦ f (-i)) hr1
    (fun i ↦ (hf (-i)).trans_eq (by rw [Int.natAbs_neg, Int.natAbs_natCast])) hp
  rcases p.trichotomy with rfl | rfl | hp'
  · exact absurd rfl hp
  · obtain ⟨A, hA⟩ := memℓp_infty_iff.1 hnat
    obtain ⟨B, hB⟩ := memℓp_infty_iff.1 hneg
    refine memℓp_infty ⟨max A B, ?_⟩
    rintro _ ⟨i, rfl⟩
    obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg i
    · exact le_max_of_le_left (hA ⟨n, rfl⟩)
    · exact le_max_of_le_right (hB ⟨n, rfl⟩)
  · exact memℓp_gen (Summable.of_nat_of_neg (hnat.summable hp') (hneg.summable hp'))

/-- For `1 ≤ p`, a sequence in `ℓᵖ` whose terms are bounded by a geometric sequence `C rⁱ` with
`r < 1` has `ℓᵖ` norm at most `C (1 - r)⁻¹`. For `r < 0` the bounds force the sequence to vanish. -/
theorem lp.norm_le_of_norm_le_geometric [Fact (1 ≤ p)] {f : lp E p} (hr1 : r < 1)
    (hf : ∀ i, ‖f i‖ ≤ C * r ^ i) : ‖f‖ ≤ C * (1 - r)⁻¹ := by
  rcases sign_cases_of_C_mul_pow_nonneg fun i ↦ (norm_nonneg _).trans (hf i) with rfl | ⟨_, hr0⟩
  · obtain rfl : f = 0 := lp.ext (funext fun i ↦ norm_le_zero_iff.1 (by simpa using hf i))
    simp
  have hgeom := (summable_geometric_of_lt_one hr0 hr1).mul_left C
  calc ‖f‖ ≤ ∑' i, ‖f i‖ :=
        lp.norm_le_tsum_norm f (hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hf)
    _ ≤ ∑' i, C * r ^ i :=
        (hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hf).tsum_le_tsum hf hgeom
    _ = C * (1 - r)⁻¹ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]

/-- An infinite-dimensional normed space contains a linearly independent sequence lying in `ℓᵖ`,
for every `p ≠ 0`. -/
theorem lp.exists_linearIndependent {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {p : ℝ≥0∞} (hp : p ≠ 0)
    (hE : ¬ FiniteDimensional 𝕜 E) : ∃ ξ : ℓ^p(ℕ, E), LinearIndependent 𝕜 fun n ↦ ξ n := by
  -- An infinite linearly independent sequence `v`, taken from a basis of `E`.
  obtain ⟨v, hv⟩ := Module.exists_linearIndependent_nat_of_not_finite hE
  -- Rescaled to norms below `2⁻ⁿ`, it lies in `ℓᵖ`.
  choose c hc0 hc using fun n ↦ NormedField.exists_norm_lt 𝕜
    (div_pos (pow_pos (by norm_num : (0 : ℝ) < 2⁻¹) n) (norm_pos_iff.2 (hv.ne_zero n)))
  have hmem : Memℓp (fun n ↦ c n • v n) p :=
    Memℓp.of_norm_le_geometric (C := 1) (r := 2⁻¹) (by norm_num) (fun n ↦ by
      rw [norm_smul, one_mul]
      exact (le_div_iff₀ (norm_pos_iff.2 (hv.ne_zero n))).1 (hc n).le) hp
  exact ⟨⟨_, hmem⟩, hv.units_smul fun n ↦ Units.mk0 (c n) (norm_pos_iff.1 (hc0 n))⟩

namespace TauCeti

/-- **Geometric sequences in `ℓᵖ`.** For `p ≠ 0`, the geometric sequence `rⁱ` lies in `ℓᵖ`
exactly when `‖r‖ < 1`, or when `‖r‖ = 1` and `p = ∞`. -/
theorem memℓp_pow_iff {R : Type*} [NormedRing R] [NormOneClass R] [NormMulClass R] {r : R}
    (hp : p ≠ 0) : Memℓp (fun i : ℕ ↦ r ^ i) p ↔ ‖r‖ < 1 ∨ ‖r‖ = 1 ∧ p = ∞ := by
  refine ⟨fun hf ↦ ?_, ?_⟩
  · by_contra h
    push Not at h
    -- The terms do not decrease: `1 ≤ ‖rⁱ‖`.
    have hle (i : ℕ) : 1 ≤ ‖r ^ i‖ := (norm_pow r i).symm ▸ one_le_pow₀ h.1
    rcases eq_or_ne p ∞ with rfl | hptop
    · -- For `p = ∞`, `‖r‖ > 1` and the terms are unbounded.
      have hr : 1 < ‖r‖ := h.1.lt_of_ne fun h' ↦ h.2 h'.symm rfl
      obtain ⟨M, hM⟩ := hf.bddAbove
      have ht : Tendsto (fun i : ℕ ↦ ‖r ^ i‖) atTop atTop := by
        simp_rw [norm_pow]
        exact tendsto_pow_atTop_atTop_of_one_lt hr
      obtain ⟨i, hi⟩ := (ht.eventually_gt_atTop M).exists
      exact hi.not_ge (hM ⟨i, rfl⟩)
    · -- For `p < ∞`, the terms of a sequence in `ℓᵖ` tend to zero.
      have ht := hf.tendsto_norm_cofinite_zero hptop
      rw [Nat.cofinite_eq_atTop] at ht
      obtain ⟨i, hi⟩ := (ht.eventually (gt_mem_nhds zero_lt_one)).exists
      exact hi.not_ge (hle i)
  · rintro (hr | ⟨hr, rfl⟩)
    · exact Memℓp.of_norm_le_geometric (C := 1) hr
        (fun i ↦ by rw [norm_pow, one_mul]) hp
    · exact memℓp_infty ⟨1, by rintro _ ⟨i, rfl⟩; simp [norm_pow, hr]⟩

/-- **Nonzero multiples of geometric sequences in `ℓᵖ`.** For `C ≠ 0` and `p ≠ 0`, the sequence
`C rⁱ` lies in `ℓᵖ` exactly when `‖r‖ < 1`, or when `‖r‖ = 1` and `p = ∞`. -/
theorem memℓp_const_mul_pow_iff {𝕜 : Type*} [NormedDivisionRing 𝕜] {C r : 𝕜} (hC : C ≠ 0)
    (hp : p ≠ 0) : Memℓp (fun i : ℕ ↦ C * r ^ i) p ↔ ‖r‖ < 1 ∨ ‖r‖ = 1 ∧ p = ∞ :=
  (hC.isUnit.memℓp_smul_iff (f := fun i : ℕ ↦ r ^ i)).trans (memℓp_pow_iff hp)

/-- **Nonzero multiples of dyadic geometric sequences in `ℓᵖ`.** For real `C ≠ 0` and `p ≠ 0`, the
sequence `C (2ᵗ)ⁱ` lies in `ℓᵖ` exactly when `t < 0`, or when `t = 0` and `p = ∞`. -/
theorem memℓp_const_mul_two_rpow_pow_iff {t : ℝ} (hC : C ≠ 0) (hp : p ≠ 0) :
    Memℓp (fun i : ℕ ↦ C * ((2 : ℝ) ^ t) ^ i) p ↔ t < 0 ∨ t = 0 ∧ p = ∞ := by
  rw [memℓp_const_mul_pow_iff hC hp, Real.norm_of_nonneg (by positivity), ← Real.rpow_zero 2,
    Real.rpow_lt_rpow_left_iff one_lt_two, Real.rpow_right_inj two_pos (by norm_num)]

end TauCeti

end Geometric

namespace ContinuousLinearMap

section Coordinates

variable {𝕜 ι E : Type*} [DecidableEq ι] {q : ℝ≥0∞} [Fact (1 ≤ q)]

section NormedRing

variable [NormedRing 𝕜] [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]

/-- A continuous linear map on `ℓ^q` scales its value on a unit coordinate vector:
`T (z • eᵢ) = z • T eᵢ`. -/
theorem apply_lp_single (T : lp (fun _ : ι ↦ 𝕜) q →L[𝕜] E) (i : ι) (z : 𝕜) :
    T (lp.single q i z) = z • T (lp.single q i 1) := by
  rw [← T.map_smul, ← lp.single_smul, smul_eq_mul, mul_one]

/-- For `q < ∞`, every continuous linear map `T` on `ℓ^q` is given by its coordinate series:
`T x = ∑ i, xᵢ • T eᵢ`. -/
theorem hasSum_smul_lp_single (hq : q ≠ ∞) (T : lp (fun _ : ι ↦ 𝕜) q →L[𝕜] E)
    (x : lp (fun _ : ι ↦ 𝕜) q) :
    HasSum (fun i ↦ x i • T (lp.single q i 1)) (T x) := by
  convert (lp.hasSum_single hq x).map T T.continuous using 1
  ext i
  exact (T.apply_lp_single i (x i)).symm

/-- For `q < ∞`, two continuous linear maps on `ℓ^q` with values in a Hausdorff space are equal as
soon as they agree on every unit coordinate vector `eᵢ`. -/
theorem ext_lp_of_ne_top [T2Space E] (hq : q ≠ ∞) {T₁ T₂ : lp (fun _ : ι ↦ 𝕜) q →L[𝕜] E}
    (h : ∀ i, T₁ (lp.single q i 1) = T₂ (lp.single q i 1)) : T₁ = T₂ := by
  ext x
  refine (T₁.hasSum_smul_lp_single hq x).unique ?_
  simpa only [h] using T₂.hasSum_smul_lp_single hq x

end NormedRing

variable [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The value of a continuous linear map on `ℓ^q` at a unit coordinate vector has norm at most
the norm of the map. -/
theorem norm_apply_lp_single_le (T : lp (fun _ : ι ↦ 𝕜) q →L[𝕜] E) (i : ι) :
    ‖T (lp.single q i 1)‖ ≤ ‖T‖ := by
  simpa [lp.norm_single (zero_lt_one.trans_le Fact.out)] using
    T.le_opNorm (lp.single q i (1 : 𝕜))

/-- The norms of the values of a continuous linear map on `ℓ^q` at the unit coordinate vectors
are bounded above (by the norm of the map). -/
theorem bddAbove_range_norm_apply_lp_single (T : lp (fun _ : ι ↦ 𝕜) q →L[𝕜] E) :
    BddAbove (Set.range fun i ↦ ‖T (lp.single q i 1)‖) :=
  ⟨‖T‖, Set.forall_mem_range.2 T.norm_apply_lp_single_le⟩

/-- A continuous linear map on ℓ¹ whose values on the unit coordinate vectors have norm at most
`C ≥ 0` has norm at most `C`. -/
theorem opNorm_lpOne_le (T : lp (fun _ : ι ↦ 𝕜) 1 →L[𝕜] E) {C : ℝ} (hC : 0 ≤ C)
    (hT : ∀ i, ‖T (lp.single 1 i 1)‖ ≤ C) : ‖T‖ ≤ C := by
  refine T.opNorm_le_bound hC fun x ↦ ?_
  -- Bound each term of `T x = ∑ i, xᵢ • T eᵢ` by `‖xᵢ‖ * C`; these sum to `‖x‖ * C`.
  rw [mul_comm]
  exact (T.hasSum_smul_lp_single ENNReal.one_ne_top x).norm_le_of_bounded
    ((lp.hasSum_norm_one x).mul_right _) fun i ↦
      (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left (hT i) (norm_nonneg _))

/-- The norm of a continuous linear map on ℓ¹ is the supremum of the norms of its values on the
unit coordinate vectors. For an empty index type both sides are `0`. -/
theorem norm_eq_ciSup_norm_lp_single (T : lp (fun _ : ι ↦ 𝕜) 1 →L[𝕜] E) :
    ‖T‖ = ⨆ i, ‖T (lp.single 1 i 1)‖ :=
  le_antisymm
    (T.opNorm_lpOne_le (Real.iSup_nonneg fun _ ↦ norm_nonneg _)
      fun i ↦ le_ciSup T.bddAbove_range_norm_apply_lp_single i)
    (Real.iSup_le T.norm_apply_lp_single_le (norm_nonneg T))

/-- The nonnegative norm of a continuous linear map on ℓ¹ is the supremum of the nonnegative norms
of its values on the unit coordinate vectors. -/
theorem nnnorm_eq_ciSup_nnnorm_lp_single (T : lp (fun _ : ι ↦ 𝕜) 1 →L[𝕜] E) :
    ‖T‖₊ = ⨆ i, ‖T (lp.single 1 i 1)‖₊ :=
  NNReal.eq <| by simpa only [coe_nnNorm, NNReal.coe_iSup] using T.norm_eq_ciSup_norm_lp_single

end Coordinates

end ContinuousLinearMap
