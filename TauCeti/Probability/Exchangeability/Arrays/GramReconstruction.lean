/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.IdentDistrib
public import TauCeti.Probability.Exchangeability.ConditionallyIID.Basic
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Dimension
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Isometry
import TauCeti.MeasureTheory.Constructions.Polish.Limit
import TauCeti.MeasureTheory.Function.SpecialFunctions.GramSchmidt.GramMatrix
import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.MeasureTheory.Measure.OpenPos
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.StandardBorel
import TauCeti.Probability.Exchangeability.ConditionallyIID.Map
import TauCeti.Probability.Exchangeability.ConditionallyIID.Support
import TauCeti.Probability.Exchangeability.ConditionallyIID.WeakConvergence

/-!
# Recovering a random measure from the Gram array of its samples

Let `ν` be a random probability measure on `H × [0, ∞)`, where `H` is a separable real inner product
space, and let `(x l, a l)`, `l ∈ ℕ`, be a sample which is conditionally i.i.d. given `ν`. The
array of the sample has the entries

`R i j = ⟪x i, x j⟫ + a i` if `i = j`, and `R i j = ⟪x i, x j⟫` otherwise.

These are the arrays of the Dovbysh–Sudakov representation. This file proves that `R` determines
`ν` up to a linear isometry of `H`, and that it does so measurably: there is one measurable map `Γ`
from arrays to probability measures on `F × [0, ∞)`, where `F` is a fixed infinite-dimensional
Hilbert space such as `ℓ²(ℕ, ℝ)`, such that almost surely `Γ R` is the image of `ν` under
`(x, a) ↦ (U x, a)` for a linear isometry `U : H → F`. The isometry depends on the sample. No
boundedness or integrability is assumed.

Hence two random measures whose Gram arrays have the same law cannot be distinguished by a
functional which is invariant under linear isometries. In spin glass theory the array is the array
of overlaps, which is what the model gives access to, and `ν` is the asymptotic Gibbs measure.

## Main results

* `TauCeti.Probability.exists_measurable_forall_ae_eq_map_prodMap`: the map `Γ`.
* `TauCeti.Probability.exists_measurable_forall_ae_eq_map`: the case `a = 0`, for random measures
  on `H` and Gram arrays.
* `TauCeti.Probability.ConditionallyIIDWith.identDistrib_of_gram_add_diag` and
  `TauCeti.Probability.ConditionallyIIDWith.identDistrib_of_gram`: if the arrays have the same law,
  functionals invariant under linear isometries have the same law.
* `TauCeti.Probability.not_exists_forall_ae_eq_map_linearIsometryEquiv`: the isometry `U` cannot be
  taken surjective, even if `H = F` and `ν` is not random.

## Implementation notes

The proof follows Panchenko, with two changes. He separates `a l` from `‖x l‖²` by choosing, for
each `l`, further sample points close to `x l`. Here `a l` is written as an infimum over finite sets
`s` of indices, so that it is a measurable function of the array: if `l ∉ s`, the quantity

`R l l - 2 / #s * ∑ j ∈ s, R l j + 1 / #s ^ 2 * ∑ j ∈ s, ∑ k ∈ s, R j k`

equals `a l + ‖x l - (∑ j ∈ s, x j) / #s‖ ^ 2 + (∑ j ∈ s, a j) / #s ^ 2`. This is at least `a l`,
and it is close to `a l` if `s` is large and `(x j, a j)` is close to `(x l, a l)` for `j ∈ s`. Such
sets exist because `(x l, a l)` lies in the support of `ν`, and so is a cluster point of the sample.
Secondly, vectors with the Gram matrix `⟪x i, x j⟫` are computed in `F` in such a way that the
isometry is defined on all of `H`; see `TauCeti.exists_measurable_linearIsometry_apply_eq`. The
empirical measures of the computed sample converge to `Γ R`.

Panchenko's Lemma 1.7 is stated with an orthogonal operator `U`. The last theorem shows that this
is too strong for a measure on an infinite-dimensional space.

## References

* D. Panchenko, *The Sherrington–Kirkpatrick Model*, Springer, 2013, Lemma 1.7.
* D. Panchenko, *On the Dovbysh–Sudakov representation result*, Electron. Commun. Probab. **15**
  (2010), 330–338, Lemma 4.

The result is also formalized in LML (<https://github.com/anhhuyalex/LML> at commit
477c577e8a38291ddc5917668cc0c93abcb08267, Apache 2.0), in the file
`DovbyshSudakovReconstruction.lean` of the directory
`LeanMachineLearning/ForMathlib/Probability/Exchangeable/DovbyshSudakov`
(`exists_measurable_dovbysh_reconstruction` and
`not_exists_dovbysh_reconstruction_linearIsometryEquiv`), with a different proof, by an infinite
Cholesky factorization.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory TopologicalSpace
open scoped InnerProductSpace NNReal Topology lp

namespace TauCeti

namespace Probability

/-! ### The diagonal terms -/

section Diagonal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- For the Gram matrix `R` of vectors `x j`, this is the squared distance from `x l` to the average
of the `x j` with `j ∈ s`. -/
private noncomputable def sqDistAverage (R : ℕ × ℕ → ℝ) (l : ℕ) (s : Finset ℕ) : ℝ :=
  R (l, l) - 2 * (#s : ℝ)⁻¹ * ∑ j ∈ s, R (l, j) + (#s : ℝ)⁻¹ ^ 2 * ∑ j ∈ s, ∑ k ∈ s, R (j, k)

private theorem measurable_sqDistAverage (l : ℕ) (s : Finset ℕ) :
    Measurable fun R ↦ sqDistAverage R l s := by
  unfold sqDistAverage
  fun_prop

/-- The effect of additional terms on the diagonal: the `l`-th one is added in full, those in `s`
are divided by `#s ^ 2`. -/
private theorem sqDistAverage_gram_add_diag (x : ℕ → H × ℝ≥0) {l : ℕ} {s : Finset ℕ} (hl : l ∉ s) :
    sqDistAverage
        (fun p ↦ ⟪(x p.1).1, (x p.2).1⟫_ℝ + if p.1 = p.2 then ((x p.1).2 : ℝ) else 0) l s =
      (x l).2 + (‖(x l).1 - (#s : ℝ)⁻¹ • ∑ j ∈ s, (x j).1‖ ^ 2 +
        (#s : ℝ)⁻¹ ^ 2 * ∑ j ∈ s, ((x j).2 : ℝ)) := by
  have h1 : ∑ j ∈ s, (⟪(x l).1, (x j).1⟫_ℝ + if l = j then ((x l).2 : ℝ) else 0) =
      ⟪(x l).1, ∑ j ∈ s, (x j).1⟫_ℝ := by
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [ite_eq_right (ne_of_mem_of_not_mem hj hl).symm, add_zero]
  have h2 : ∑ j ∈ s, ∑ k ∈ s, (⟪(x j).1, (x k).1⟫_ℝ + if j = k then ((x j).2 : ℝ) else 0) =
      ‖∑ j ∈ s, (x j).1‖ ^ 2 + ∑ j ∈ s, ((x j).2 : ℝ) := by
    rw [← real_inner_self_eq_norm_sq, sum_inner, ← sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [sum_add_distrib, inner_sum, sum_ite_eq, hj, ite_true]
  have h3 : ‖(x l).1 - (#s : ℝ)⁻¹ • ∑ j ∈ s, (x j).1‖ ^ 2 = ‖(x l).1‖ ^ 2 -
      2 * ((#s : ℝ)⁻¹ * ⟪(x l).1, ∑ j ∈ s, (x j).1⟫_ℝ) +
        (#s : ℝ)⁻¹ ^ 2 * ‖∑ j ∈ s, (x j).1‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, inner_smul_right, mul_pow]
    rw [Real.norm_eq_abs, sq_abs]
  rw [sqDistAverage, h1, h2, h3]
  simp only [ite_true, real_inner_self_eq_norm_sq]
  ring

/-- **The diagonal terms are determined by the array**, at the indices `l` for which `x l` is a
cluster point of the sequence `x`. -/
private theorem iInf_sqDistAverage (x : ℕ → H × ℝ≥0) {l : ℕ} (h : MapClusterPt (x l) atTop x) :
    ⨅ s : {s : Finset ℕ // s.Nonempty ∧ l ∉ s}, sqDistAverage
      (fun p ↦ ⟪(x p.1).1, (x p.2).1⟫_ℝ + if p.1 = p.2 then ((x p.1).2 : ℝ) else 0) l s =
        (x l).2 := by
  have : Nonempty {s : Finset ℕ // s.Nonempty ∧ l ∉ s} := ⟨{l + 1}, by simp⟩
  refine ciInf_eq_of_forall_ge_of_forall_gt_exists_lt (fun s ↦ ?_) fun w hw ↦ ?_
  · rw [sqDistAverage_gram_add_diag x s.property.2]
    exact le_add_of_nonneg_right (add_nonneg (sq_nonneg _)
      (mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ ↦ NNReal.coe_nonneg _)))
  · -- Average over `n` terms close to `x l`.
    let δ : ℝ := (w - (x l).2) / 2
    have hδ : 0 < δ := half_pos (sub_pos.2 hw)
    let V : Set (H × ℝ≥0) := {y | ‖(x l).1 - y.1‖ < √δ ∧ (y.2 : ℝ) < (x l).2 + 1}
    have hV : V ∈ 𝓝 (x l) := by
      refine IsOpen.mem_nhds (.inter
        (isOpen_lt (continuous_const.sub continuous_fst).norm continuous_const)
        (isOpen_lt (NNReal.continuous_coe.comp continuous_snd) continuous_const)) ⟨?_, ?_⟩
      · simpa using hδ
      · exact lt_add_one _
    have hinf : {j | x j ∈ V}.Infinite :=
      Nat.frequently_atTop_iff_infinite.1 (mapClusterPt_iff_frequently.1 h _ hV)
    obtain ⟨n, hn⟩ := exists_nat_gt (((x l).2 + 1) / δ)
    have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
    obtain ⟨s, hs, hsn⟩ := (hinf.sdiff (Set.finite_singleton l)).exists_subset_card_eq n
    have hsne : s.Nonempty := card_pos.1 (by rw [hsn]; exact_mod_cast hn0)
    have hls : l ∉ s := fun hl ↦ (hs hl).2 rfl
    refine ⟨⟨s, hsne, hls⟩, ?_⟩
    rw [sqDistAverage_gram_add_diag x hls, hsn]
    have h1 : ‖(x l).1 - (n : ℝ)⁻¹ • ∑ j ∈ s, (x j).1‖ < √δ := by
      have : (n : ℝ)⁻¹ • ∑ j ∈ s, (x j).1 = ∑ j ∈ s, (n : ℝ)⁻¹ • (x j).1 := smul_sum
      rw [← dist_eq_norm, dist_comm, ← Metric.mem_ball, this]
      refine (convex_ball _ _).sum_mem (fun _ _ ↦ by positivity) (by simp [hsn, hn0.ne'])
        fun j hj ↦ ?_
      rw [Metric.mem_ball, dist_comm, dist_eq_norm]
      exact (hs hj).1.1
    have h2 : ∑ j ∈ s, ((x j).2 : ℝ) ≤ n * ((x l).2 + 1) := by
      rw [← hsn, ← nsmul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun j hj ↦ (hs hj).1.2.le
    have h3 : ‖(x l).1 - (n : ℝ)⁻¹ • ∑ j ∈ s, (x j).1‖ ^ 2 < δ := by
      rw [← Real.sq_sqrt hδ.le]
      gcongr
    have h4 : (n : ℝ)⁻¹ ^ 2 * ∑ j ∈ s, ((x j).2 : ℝ) < δ := by
      calc _ ≤ (n : ℝ)⁻¹ ^ 2 * (n * ((x l).2 + 1)) := by gcongr
        _ = ((x l).2 + 1) / n := by field_simp
        _ < δ := by rwa [div_lt_comm₀ hn0 hδ]
    have : w = (x l).2 + δ + δ := by simp only [δ]; ring
    linarith

end Diagonal

/-! ### The random measure as a function of the array -/

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [MeasurableSpace F] [BorelSpace F]

/-- The case of a separable space `F` in `exists_measurable_forall_ae_eq_map_prodMap`. -/
private theorem exists_measurable_forall_ae_eq_map_prodMap_of_separableSpace
    [SeparableSpace F] (hF : ¬ FiniteDimensional ℝ F) :
    ∃ Γ : (ℕ × ℕ → ℝ) → ProbabilityMeasure (F × ℝ≥0), Measurable Γ ∧
      ∀ {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
        [SeparableSpace H] [MeasurableSpace H] [BorelSpace H] {μ : Measure Ω}
        [IsFiniteMeasure μ] {X : ℕ → Ω → H × ℝ≥0} {ν : Ω → ProbabilityMeasure (H × ℝ≥0)},
        ConditionallyIIDWith μ X ν → ∀ᵐ ω ∂μ, ∃ U : H →ₗᵢ[ℝ] F,
          Γ (fun p ↦ ⟪(X p.1 ω).1, (X p.2 ω).1⟫_ℝ +
              if p.1 = p.2 then ((X p.1 ω).2 : ℝ) else 0) =
            (ν ω).map (Prod.map U id) := by
  have : SecondCountableTopology F := UniformSpace.secondCountable_of_separable _
  obtain ⟨y, hy, hyU⟩ := exists_measurable_linearIsometry_apply_eq hF
  -- From an array `R` compute the diagonal terms `d l R`, the Gram matrix `G R` without them, and a
  -- sequence `z l R` in `F × [0, ∞)` with the array `R`.
  let d (l : ℕ) (R : ℕ × ℕ → ℝ) : ℝ :=
    ⨅ s : {s : Finset ℕ // s.Nonempty ∧ l ∉ s}, sqDistAverage R l s
  let G (R : ℕ × ℕ → ℝ) (p : ℕ × ℕ) : ℝ := R p - if p.1 = p.2 then d p.1 R else 0
  let z (l : ℕ) (R : ℕ × ℕ → ℝ) : F × ℝ≥0 := (y l (G R), (d l R).toNNReal)
  have hd (l : ℕ) : Measurable (d l) := .iInf fun s ↦ measurable_sqDistAverage l s
  have hG : Measurable G := Measurable.of_eval fun p ↦ by
    refine (measurable_pi_apply p).sub ?_
    split_ifs
    exacts [hd p.1, measurable_const]
  have hz (l : ℕ) : Measurable (z l) := ((hy l).comp hG).prodMk (hd l).real_toNNReal
  -- Take the limit of the empirical measures of this sequence.
  obtain ⟨Γ, hΓ, hΓlim⟩ := exists_measurable_forall_tendsto_eq (l := atTop)
    fun n ↦ measurable_empiricalMeasure (X := z) n fun l _ ↦ hz l
  refine ⟨Γ, hΓ, fun {Ω H} _ _ _ _ _ _ μ _ X ν h ↦ ?_⟩
  have : SecondCountableTopology H := UniformSpace.secondCountable_of_separable H
  filter_upwards [h.tendsto_empiricalMeasure_ae, h.ae_forall_mem_support] with ω hlim hsupp
  let x (l : ℕ) : H × ℝ≥0 := X l ω
  let R (p : ℕ × ℕ) : ℝ := ⟪(x p.1).1, (x p.2).1⟫_ℝ + if p.1 = p.2 then ((x p.1).2 : ℝ) else 0
  have hdx (l : ℕ) : d l R = (x l).2 :=
    iInf_sqDistAverage x (hlim.mapClusterPt_of_empiricalMeasure (hsupp l))
  have hGx : G R = fun p ↦ ⟪(x p.1).1, (x p.2).1⟫_ℝ := by
    funext p
    simp only [G, hdx, R, add_sub_cancel_right]
  obtain ⟨U, hU⟩ := hyU fun l ↦ (x l).1
  have hUc : Continuous (Prod.map U id : H × ℝ≥0 → F × ℝ≥0) :=
    U.continuous.prodMap continuous_id
  have hzx : (fun l ↦ z l R) = Prod.map U id ∘ x := by
    funext l
    simp only [z, hdx, hGx, Real.toNNReal_coe, Function.comp_apply, Prod.map, hU, id]
  refine ⟨U, hΓlim R _ ?_⟩
  refine (((ProbabilityMeasure.continuous_map hUc).tendsto _).comp hlim).congr fun n ↦ ?_
  exact (map_empiricalMeasure hUc.measurable x n).trans
    (congrArg (empiricalMeasure · n) hzx.symm)

/-- **A random measure is recovered from the Gram array of its samples, up to an isometry.** Let `F`
be an infinite-dimensional real Hilbert space. There is a measurable map `Γ` from arrays to
probability measures on `F × [0, ∞)` with the following property. Let `(x l, a l)` be conditionally
i.i.d. given a random measure `ν ω` on `H × [0, ∞)`, where `H` is a separable real inner product
space, complete or not, and let `R` be the array with entries `⟪x i, x j⟫`, plus `a i` if `i = j`.
Then, almost surely, `Γ R` is the image of `ν ω` under `(x, a) ↦ (U x, a)` for some linear isometry
`U : H → F`.

The map `Γ` does not depend on `H` nor on the random measure; the isometry `U` depends on `ω`. -/
theorem exists_measurable_forall_ae_eq_map_prodMap (hF : ¬ FiniteDimensional ℝ F) :
    ∃ Γ : (ℕ × ℕ → ℝ) → ProbabilityMeasure (F × ℝ≥0), Measurable Γ ∧
      ∀ {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
        [SeparableSpace H] [MeasurableSpace H] [BorelSpace H] {μ : Measure Ω}
        [IsFiniteMeasure μ] {X : ℕ → Ω → H × ℝ≥0} {ν : Ω → ProbabilityMeasure (H × ℝ≥0)},
        ConditionallyIIDWith μ X ν → ∀ᵐ ω ∂μ, ∃ U : H →ₗᵢ[ℝ] F,
          Γ (fun p ↦ ⟪(X p.1 ω).1, (X p.2 ω).1⟫_ℝ +
              if p.1 = p.2 then ((X p.1 ω).2 : ℝ) else 0) =
            (ν ω).map (Prod.map U id) := by
  -- Transport the result for the separable space `ℓ²` to `F` along an isometry `J`.
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℝ F
  have : Infinite w := b.infinite_iff_not_finiteDimensional.2 hF
  let J : ℓ²(ℕ, ℝ) →ₗᵢ[ℝ] F := (default : HilbertBasis ℕ ℝ ℓ²(ℕ, ℝ)).linearIsometryOfOrthonormal
    (b.orthonormal.comp _ (Infinite.natEmbedding w).injective)
  borelize ℓ²(ℕ, ℝ)
  have hJ : Measurable (Prod.map J id : ℓ²(ℕ, ℝ) × ℝ≥0 → F × ℝ≥0) :=
    J.continuous.measurable.prodMap measurable_id
  have : SeparableSpace ℓ²(ℕ, ℝ) := lp.separableSpace ENNReal.ofNat_ne_top
  obtain ⟨Γ, hΓ, h⟩ := exists_measurable_forall_ae_eq_map_prodMap_of_separableSpace
    ((default : HilbertBasis ℕ ℝ ℓ²(ℕ, ℝ)).infinite_iff_not_finiteDimensional.1 inferInstance)
  refine ⟨fun R ↦ (Γ R).map (Prod.map J id),
    (TauCeti.MeasureTheory.measurable_probabilityMeasure_map hJ).comp hΓ,
    fun {Ω H} _ _ _ _ _ _ μ _ X ν hX ↦ ?_⟩
  filter_upwards [h hX] with ω ⟨U, hU⟩
  have hUm : Measurable (Prod.map U id : H × ℝ≥0 → ℓ²(ℕ, ℝ) × ℝ≥0) :=
    U.continuous.measurable.prodMap measurable_id
  refine ⟨J.comp U, ProbabilityMeasure.toMeasure_injective ?_⟩
  rw [hU]
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map hJ hUm, Prod.map_comp_map, LinearIsometry.coe_comp, Function.id_comp]

/-- **A random measure on an inner product space is recovered from the Gram array of its samples, up
to an isometry.** Let `F` be an infinite-dimensional real Hilbert space. There is a measurable map
`Γ` from arrays to probability measures on `F` such that, for every sequence `x l` in a separable
real inner product space `H` which is conditionally i.i.d. given a random measure `ν ω`, almost
surely `Γ` maps the array `⟪x i, x j⟫` to the image of `ν ω` under some linear isometry `H → F`. -/
theorem exists_measurable_forall_ae_eq_map (hF : ¬ FiniteDimensional ℝ F) :
    ∃ Γ : (ℕ × ℕ → ℝ) → ProbabilityMeasure F, Measurable Γ ∧
      ∀ {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
        [SeparableSpace H] [MeasurableSpace H] [BorelSpace H] {μ : Measure Ω}
        [IsFiniteMeasure μ] {X : ℕ → Ω → H} {ν : Ω → ProbabilityMeasure H},
        ConditionallyIIDWith μ X ν → ∀ᵐ ω ∂μ, ∃ U : H →ₗᵢ[ℝ] F,
          Γ (fun p ↦ ⟪X p.1 ω, X p.2 ω⟫_ℝ) = (ν ω).map U := by
  obtain ⟨Γ, hΓ, h⟩ := exists_measurable_forall_ae_eq_map_prodMap hF
  refine ⟨fun R ↦ (Γ R).map Prod.fst,
    (TauCeti.MeasureTheory.measurable_probabilityMeasure_map measurable_fst).comp hΓ,
    fun {Ω H} _ _ _ _ _ _ μ _ X ν hX ↦ ?_⟩
  have hm : Measurable fun x : H ↦ (x, (0 : ℝ≥0)) := measurable_id.prodMk measurable_const
  filter_upwards [h (hX.map_values hm)] with ω ⟨U, hU⟩
  refine ⟨U, ?_⟩
  simp only [NNReal.coe_zero, ite_self, add_zero] at hU
  have hUm : Measurable (Prod.map U id : H × ℝ≥0 → F × ℝ≥0) :=
    U.continuous.measurable.prodMap measurable_id
  apply ProbabilityMeasure.toMeasure_injective
  rw [hU]
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map hUm hm, Measure.map_map measurable_fst (hUm.comp hm)]
  simp only [Function.comp_def, Prod.map_fst]

/-! ### Functionals invariant under isometries -/

section IdentDistrib

/-- If `f` and `f'` have the same law, so do two random variables which are almost surely the same
measurable function `g` of `f` and `f'`. -/
private theorem identDistrib_of_ae_eq_comp {Ω Ω' γ β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [MeasurableSpace γ] [MeasurableSpace β] {μ : Measure Ω} {μ' : Measure Ω'}
    {f : Ω → γ} {f' : Ω' → γ} (hf : IdentDistrib f f' μ μ') {g : γ → β} (hg : Measurable g)
    {φ : Ω → β} {φ' : Ω' → β} (h : g ∘ f =ᵐ[μ] φ) (h' : g ∘ f' =ᵐ[μ'] φ') :
    IdentDistrib φ φ' μ μ' :=
  ((IdentDistrib.of_ae_eq (hg.comp_aemeasurable hf.aemeasurable_fst) h).symm.trans
    (hf.comp hg)).trans (.of_ae_eq (hg.comp_aemeasurable hf.aemeasurable_snd) h')

universe u v

variable {Ω Ω' : Type u} {H H' : Type v} [MeasurableSpace Ω] [MeasurableSpace Ω']
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [SeparableSpace H]
  [MeasurableSpace H] [BorelSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [SeparableSpace H']
  [MeasurableSpace H'] [BorelSpace H']
  {μ : Measure Ω} {μ' : Measure Ω'} [IsFiniteMeasure μ] [IsFiniteMeasure μ']
  {β : Type*} [MeasurableSpace β]

/-- **The law of the array determines the random measure up to isometry**, for random measures `ν`
on `H × [0, ∞)` and `ν'` on `H' × [0, ∞)`. Suppose that the arrays `⟪x i, x j⟫`, plus `a i` if
`i = j`, of the samples of `ν` and `ν'` have the same law. Then every functional invariant under
linear isometries has the same law for `ν` and `ν'`.

Since `H` and `H'` may differ, the functional is given on each space, by `Φ` and `Φ'`; both are
obtained by transport along isometries from a measurable functional `Ψ` for the
infinite-dimensional space `F`. If `H = H' = F`, take `Φ = Φ' = Ψ`. -/
theorem ConditionallyIIDWith.identDistrib_of_gram_add_diag (hF : ¬ FiniteDimensional ℝ F)
    {X : ℕ → Ω → H × ℝ≥0} {ν : Ω → ProbabilityMeasure (H × ℝ≥0)}
    (h : ConditionallyIIDWith μ X ν) {X' : ℕ → Ω' → H' × ℝ≥0}
    {ν' : Ω' → ProbabilityMeasure (H' × ℝ≥0)} (h' : ConditionallyIIDWith μ' X' ν')
    (hgram : IdentDistrib
      (fun ω (p : ℕ × ℕ) ↦ ⟪(X p.1 ω).1, (X p.2 ω).1⟫_ℝ +
        if p.1 = p.2 then ((X p.1 ω).2 : ℝ) else 0)
      (fun ω p ↦ ⟪(X' p.1 ω).1, (X' p.2 ω).1⟫_ℝ +
        if p.1 = p.2 then ((X' p.1 ω).2 : ℝ) else 0) μ μ')
    {Ψ : ProbabilityMeasure (F × ℝ≥0) → β} (hΨ : Measurable Ψ)
    {Φ : ProbabilityMeasure (H × ℝ≥0) → β}
    (hΦ : ∀ (U : H →ₗᵢ[ℝ] F) η, Ψ (η.map (Prod.map U id)) = Φ η)
    {Φ' : ProbabilityMeasure (H' × ℝ≥0) → β}
    (hΦ' : ∀ (U : H' →ₗᵢ[ℝ] F) η, Ψ (η.map (Prod.map U id)) = Φ' η) :
    IdentDistrib (fun ω ↦ Φ (ν ω)) (fun ω ↦ Φ' (ν' ω)) μ μ' := by
  obtain ⟨Γ, hΓ, hν⟩ := exists_measurable_forall_ae_eq_map_prodMap hF
  refine identDistrib_of_ae_eq_comp hgram (hΨ.comp hΓ) ?_ ?_
  · filter_upwards [hν h] with ω ⟨U, hU⟩
    simp only [Function.comp_apply, hU, hΦ]
  · filter_upwards [hν h'] with ω ⟨U, hU⟩
    simp only [Function.comp_apply, hU, hΦ']

/-- **The law of the Gram array determines the random measure up to isometry.** Suppose that the
arrays `⟪x i, x j⟫` of the samples of two random measures `ν` on `H` and `ν'` on `H'` have the same
law. Then every functional invariant under linear isometries has the same law for `ν` and `ν'`. The
functional is given by `Φ` on `H`, by `Φ'` on `H'`, and by the measurable function `Ψ` on the
infinite-dimensional space `F`. If `H = H' = F`, take `Φ = Φ' = Ψ`. -/
theorem ConditionallyIIDWith.identDistrib_of_gram (hF : ¬ FiniteDimensional ℝ F)
    {X : ℕ → Ω → H} {ν : Ω → ProbabilityMeasure H} (h : ConditionallyIIDWith μ X ν)
    {X' : ℕ → Ω' → H'} {ν' : Ω' → ProbabilityMeasure H'} (h' : ConditionallyIIDWith μ' X' ν')
    (hgram : IdentDistrib (fun ω (p : ℕ × ℕ) ↦ ⟪X p.1 ω, X p.2 ω⟫_ℝ)
      (fun ω p ↦ ⟪X' p.1 ω, X' p.2 ω⟫_ℝ) μ μ')
    {Ψ : ProbabilityMeasure F → β} (hΨ : Measurable Ψ)
    {Φ : ProbabilityMeasure H → β} (hΦ : ∀ (U : H →ₗᵢ[ℝ] F) η, Ψ (η.map U) = Φ η)
    {Φ' : ProbabilityMeasure H' → β} (hΦ' : ∀ (U : H' →ₗᵢ[ℝ] F) η, Ψ (η.map U) = Φ' η) :
    IdentDistrib (fun ω ↦ Φ (ν ω)) (fun ω ↦ Φ' (ν' ω)) μ μ' := by
  obtain ⟨Γ, hΓ, hν⟩ := exists_measurable_forall_ae_eq_map hF
  refine identDistrib_of_ae_eq_comp hgram (hΨ.comp hΓ) ?_ ?_
  · filter_upwards [hν h] with ω ⟨U, hU⟩
    simp only [Function.comp_apply, hU, hΦ]
  · filter_upwards [hν h'] with ω ⟨U, hU⟩
    simp only [Function.comp_apply, hU, hΦ']

end IdentDistrib

/-! ### The isometry need not be surjective -/

omit [MeasurableSpace F] [BorelSpace F] in
/-- A separable infinite-dimensional Hilbert space has a linear isometry into the orthogonal
complement of a nonzero vector. -/
private theorem exists_linearIsometry_forall_inner_eq_zero [SeparableSpace F]
    (hF : ¬ FiniteDimensional ℝ F) :
    ∃ (S : F →ₗᵢ[ℝ] F) (e : F), e ≠ 0 ∧ ∀ v, ⟪e, S v⟫_ℝ = 0 := by
  obtain ⟨_, b₀, -⟩ := exists_hilbertBasis ℝ F
  obtain ⟨i⟩ := b₀.nonempty_equiv_nat hF
  -- The shift `b n ↦ b (n + 1)` of a Hilbert basis.
  let b : HilbertBasis ℕ ℝ F := b₀.reindex i
  refine ⟨b.linearIsometryOfOrthonormal (b.orthonormal.comp _ Nat.succ_injective), b 0,
    b.orthonormal.ne_zero 0, fun v ↦ ?_⟩
  have hv := LinearMap.mem_range_self
    (b.linearIsometryOfOrthonormal (b.orthonormal.comp _ Nat.succ_injective)).toLinearMap v
  rw [b.range_linearIsometryOfOrthonormal_comp b Nat.succ_injective] at hv
  exact Submodule.inner_right_of_mem_orthogonal
    (Submodule.subset_span (Set.mem_image_of_mem _ (by simp))) hv

/-- **The isometry cannot be taken surjective.** Let `F` be a separable infinite-dimensional real
Hilbert space. No function `Γ` of an array, measurable or not, has the property that for every
probability measure `η` on `F` and almost every i.i.d. sample `x` from `η`, the value of `Γ` at the
array `⟪x i, x j⟫` is the image of `η` under a *surjective* linear isometry of `F`. Indeed, let `S`
be a linear isometry which is not surjective. The samples `x` and `S ∘ x` have the same array, so
the image of `η` under some surjective isometry `U` would also be its image under `V ∘ S`, for a
surjective `V`. This is impossible if `η` charges every nonempty open set: the first image charges
every nonempty open set, and the second does not. -/
theorem not_exists_forall_ae_eq_map_linearIsometryEquiv [SeparableSpace F]
    (hF : ¬ FiniteDimensional ℝ F) :
    ¬ ∃ Γ : (ℕ × ℕ → ℝ) → ProbabilityMeasure F, ∀ η : ProbabilityMeasure F,
      ∀ᵐ x ∂Measure.infinitePi fun _ : ℕ ↦ (η : Measure F), ∃ U : F ≃ₗᵢ[ℝ] F,
        Γ (fun p ↦ ⟪x p.1, x p.2⟫_ℝ) = η.map U := by
  rintro ⟨Γ, hΓ⟩
  obtain ⟨η₀, hη₀, hη⟩ := Measure.exists_isProbabilityMeasure_isOpenPosMeasure F
  let η : ProbabilityMeasure F := ⟨η₀, hη₀⟩
  have hη : (η : Measure F).IsOpenPosMeasure := hη
  obtain ⟨S, e, he, hSe⟩ := exists_linearIsometry_forall_inner_eq_zero hF
  have hS : Measurable S := S.continuous.measurable
  have hmap : (Measure.infinitePi fun _ : ℕ ↦ (η.map S : Measure F)) =
      (Measure.infinitePi fun _ : ℕ ↦ (η : Measure F)).map fun x n ↦ S (x n) := by
    simp only [ProbabilityMeasure.toMeasure_map]
    exact (Measure.infinitePi_map_pi (fun _ : ℕ ↦ (η : Measure F)) fun _ ↦ hS).symm
  have hηS := hΓ (η.map S)
  rw [hmap] at hηS
  obtain ⟨x, ⟨U, hU⟩, V, hV⟩ :=
    ((hΓ η).and (ae_of_ae_map (Measurable.aemeasurable (by fun_prop)) hηS)).exists
  simp only [S.inner_map_map] at hV
  -- The images of `η` under `U` and `V ∘ S` agree, but only the first charges the open set `A`.
  have hUV : (η : Measure F).map U = ((η : Measure F).map S).map V := by
    simpa only [ProbabilityMeasure.toMeasure_map] using
      congrArg ProbabilityMeasure.toMeasure (hU.symm.trans hV)
  let A : Set F := {v | ⟪V e, v⟫_ℝ ≠ 0}
  have hA : IsOpen A := isOpen_ne_fun (by fun_prop) (by fun_prop)
  have hzero : ((η : Measure F).map S).map V A = 0 := by
    rw [Measure.map_map V.continuous.measurable hS,
      Measure.map_apply (V.continuous.measurable.comp hS) hA.measurableSet]
    simp [A, hSe]
  rw [← hUV, Measure.map_apply U.continuous.measurable hA.measurableSet] at hzero
  exact (hA.preimage U.continuous).measure_ne_zero (η : Measure F)
    ⟨U.symm (V e), by simpa [A] using he⟩ hzero

end Probability

end TauCeti
