/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Adapted
public import TauCeti.Topology.ContinuousMap.MvPolynomial
import TauCeti.Algebra.Algebra.Subalgebra.Basic
import TauCeti.Analysis.MomentProblem.SupportFromMoments
import TauCeti.Analysis.Normed.Group.Pi

/-!
# Haviland's theorem

A linear functional `L` on the real polynomials in the variables `ι` is a `K`-*moment functional*
when some measure carried by `K ⊆ ℝ^ι` integrates every polynomial `p` to `L p`. **Haviland's
theorem** says that for finite `ι` and closed `K` this happens exactly when `L p ≥ 0` for every
polynomial `p` that is nonnegative on `K`.

## Main definitions

* `TauCeti.IsMomentFunctional K L`: `L` is integration of polynomials against a measure carried
  by `K`.

## Main statements

* `TauCeti.haviland`: **Haviland's theorem**.
* `IsClosed.stochel`: a functional has a representing measure on a closed set if and only if
  each even-degree truncation has one.
* `TauCeti.isAdapted_range_toContinuousMapOnAlgHom`: the restrictions of polynomials to a closed
  set `K ⊆ ℝ^ι`, for finite `ι`, form an adapted subspace of `C(K, ℝ)`.
* `TauCeti.IsMomentFunctional.mono`, `TauCeti.IsMomentFunctional.nonneg`: a `K`-moment functional
  is a `K'`-moment functional for `K ⊆ K'`, and is nonnegative on polynomials nonnegative on `K`.
* `TauCeti.isMomentFunctional_iff_forall_monomial`: it suffices to test a representing measure on
  monomials.
* `TauCeti.isMomentFunctional_empty_iff`: the only `∅`-moment functional is `0`.
* `TauCeti.isMomentFunctional_aeval_iff`: evaluation at `a` is a `K`-moment functional exactly when
  `a ∈ K`, for countable `ι`.

## Implementation notes

The restrictions of polynomials to `K` form a subalgebra of `C(K, ℝ)` containing `∑ xᵢ²`, which
tends to infinity at infinity, so they are an adapted space. A functional nonnegative on the
polynomials nonnegative on `K` factors through restriction to `K`, and the representation theorem on
adapted spaces, `TauCeti.nonneg_iff_exists_measure_of_isAdapted`, applies on the locally compact
space `K`.

## References

* E. K. Haviland, *On the momentum problem for distribution functions in more than one dimension.
  II*, Amer. J. Math. 58 (1936), 164–168.
* K. Schmüdgen, *The Moment Problem*, Graduate Texts in Mathematics 277, Springer, 2017,
  Definition 1.2 (p. 14), Theorem 1.12 (p. 17) and Theorem 17.7 (p. 419).
-/

public section

open Filter MeasureTheory MvPolynomial Set Topology

namespace TauCeti

variable {ι : Type*} {K K' : Set (ι → ℝ)} {L : MvPolynomial ι ℝ →ₗ[ℝ] ℝ}

/-- `L` is a **`K`-moment functional** (Schmüdgen, Definition 1.2): some measure carried by `K`
makes every polynomial `p` integrable, with integral `L p`. Such a measure is finite, of total mass
`L 1`. -/
def IsMomentFunctional (K : Set (ι → ℝ)) (L : MvPolynomial ι ℝ →ₗ[ℝ] ℝ) : Prop :=
  ∃ μ : Measure (ι → ℝ), μ Kᶜ = 0 ∧
    ∀ p : MvPolynomial ι ℝ, Integrable (fun x ↦ eval x p) μ ∧ ∫ x, eval x p ∂μ = L p

/-- `L` is a `K`-moment functional exactly when some measure carried by `K` makes every polynomial
`p` integrable, with integral `L p`. -/
theorem isMomentFunctional_iff : IsMomentFunctional K L ↔
    ∃ μ : Measure (ι → ℝ), μ Kᶜ = 0 ∧
      ∀ p : MvPolynomial ι ℝ, Integrable (fun x ↦ eval x p) μ ∧ ∫ x, eval x p ∂μ = L p :=
  Iff.rfl

/-- `L` is a `K`-moment functional exactly when some measure carried by `K` makes every monomial
`x^a` integrable, with integral `L (x^a)`. -/
theorem isMomentFunctional_iff_forall_monomial : IsMomentFunctional K L ↔
    ∃ μ : Measure (ι → ℝ), μ Kᶜ = 0 ∧ ∀ a : ι →₀ ℕ,
      Integrable (fun x ↦ a.prod fun i n ↦ x i ^ n) μ ∧
        ∫ x, a.prod (fun i n ↦ x i ^ n) ∂μ = L (monomial a 1) := by
  rw [isMomentFunctional_iff]
  refine exists_congr fun μ ↦ and_congr_right fun _ ↦
    ⟨fun h a ↦ by simpa [eval_monomial] using h (monomial a 1), fun h p ↦ ?_⟩
  induction p using MvPolynomial.induction_on' with
  | monomial a c =>
    have hc : monomial a c = c • monomial a (1 : ℝ) := by rw [smul_monomial, smul_eq_mul, mul_one]
    simp only [hc, map_smul, smul_eval, eval_monomial, one_mul, smul_eq_mul]
    exact ⟨(h a).1.const_mul c, by rw [integral_const_mul, (h a).2]⟩
  | add p q hp hq =>
    simp only [map_add]
    exact ⟨hp.1.add hq.1, by rw [integral_add hp.1 hq.1, hp.2, hq.2]⟩

namespace IsMomentFunctional

/-- A `K`-moment functional is a `K'`-moment functional for every larger set `K'`. -/
theorem mono (h : IsMomentFunctional K L) (hK : K ⊆ K') : IsMomentFunctional K' L :=
  let ⟨μ, hμK, hμ⟩ := h
  ⟨μ, measure_mono_null (compl_subset_compl.2 hK) hμK, hμ⟩

/-- A `K`-moment functional is nonnegative on every polynomial nonnegative on `K`. -/
theorem nonneg (h : IsMomentFunctional K L) {p : MvPolynomial ι ℝ}
    (hp : ∀ x ∈ K, 0 ≤ eval x p) : 0 ≤ L p := by
  obtain ⟨μ, hμK, hμ⟩ := h
  rw [← (hμ p).2]
  refine integral_nonneg_of_ae ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hμK] with x hx
  exact hp x (notMem_compl_iff.1 hx)

end IsMomentFunctional

/-- The only `∅`-moment functional is `0`. -/
@[simp]
theorem isMomentFunctional_empty_iff : IsMomentFunctional ∅ L ↔ L = 0 := by
  refine ⟨fun h ↦ LinearMap.ext fun p ↦ le_antisymm ?_ (h.nonneg (by simp)), ?_⟩
  · simpa using h.nonneg (p := -p) (by simp)
  · rintro rfl
    exact ⟨0, by simp, fun p ↦ by simp⟩

/-- For countably many variables, evaluation at a point `a` is a `K`-moment functional exactly when
`a ∈ K`. In particular, in one variable, evaluation at `2` is not a `[-1, 1]`-moment functional. -/
@[simp]
theorem isMomentFunctional_aeval_iff [Countable ι] {a : ι → ℝ} :
    IsMomentFunctional K (aeval a : MvPolynomial ι ℝ →ₐ[ℝ] ℝ).toLinearMap ↔ a ∈ K := by
  constructor
  · rintro ⟨μ, hμK, hμ⟩
    by_contra ha
    have hμa (p : MvPolynomial ι ℝ) : ∫ x, eval x p ∂μ = eval a p :=
      (hμ p).2.trans (by simp [aeval_eq_eval])
    -- `μ` is carried by the zero set of the polynomials vanishing at `a`, which is `{a} ⊆ Kᶜ`
    have hμz := (integral_eq_zero_and_measure_compl_zeroLocus (fun p ↦ (hμ p).1)
      (RingHom.ker (eval a)) fun p hp ↦ ((hμa p).trans (RingHom.mem_ker.1 hp)).ge).2
    have hμ0 : μ = 0 := by
      refine ae_eq_bot.1 (eventually_false_iff_eq_bot.1 ?_)
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hμz,
        measure_eq_zero_iff_ae_notMem.1 hμK] with x hx hxK
      have hxa (i : ι) : x i = a i := by
        have := (notMem_compl_iff.1 hx) (X i - C (a i)) (by simp [RingHom.mem_ker])
        simpa [sub_eq_zero] using this
      exact ha (funext hxa ▸ notMem_compl_iff.1 hxK)
    simpa [hμ0] using hμa 1
  · intro ha
    refine ⟨Measure.dirac a, by simp [ha], fun p ↦ ⟨integrable_dirac (by simp), ?_⟩⟩
    simp [integral_dirac, aeval_eq_eval]

/-- The restrictions of polynomials to a closed set `K ⊆ ℝ^ι`, for finite `ι`, form an adapted
subspace of `C(K, ℝ)`. -/
theorem isAdapted_range_toContinuousMapOnAlgHom [Finite ι] (hK : IsClosed K) :
    IsAdapted (LinearMap.range (toContinuousMapOnAlgHom K).toLinearMap) := by
  have := Fintype.ofFinite ι
  -- the squared Euclidean norm is a polynomial tending to infinity at infinity
  have h : Tendsto (fun x : ι → ℝ ↦ ∑ i, x i ^ 2) (cocompact (ι → ℝ)) atTop :=
    tendsto_atTop_mono (fun x ↦ by simpa using Pi.norm_pow_le_sum_norm_pow x two_ne_zero)
      ((tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cocompact_atTop)
  rw [AlgHom.range_toLinearMap]
  refine isAdapted_toSubmodule_of_tendsto_atTop _ (AlgHom.mem_range_self _ (∑ i, X i ^ 2))
    ((h.comp hK.isClosedEmbedding_subtypeVal.tendsto_cocompact).congr fun x ↦ ?_)
  rw [Function.comp_apply, toContinuousMapOnAlgHom_apply]
  simp

/-- **Haviland's theorem** (Schmüdgen, Theorem 1.12). For finite `ι` and a closed set `K ⊆ ℝ^ι`, a
linear functional on the real polynomials in the variables `ι` is nonnegative on every polynomial
nonnegative on `K` exactly when it is integration against a measure carried by `K`. -/
theorem haviland [Finite ι] (hK : IsClosed K) (L : MvPolynomial ι ℝ →ₗ[ℝ] ℝ) :
    (∀ p : MvPolynomial ι ℝ, (∀ x ∈ K, 0 ≤ eval x p) → 0 ≤ L p) ↔ IsMomentFunctional K L := by
  refine ⟨fun hL ↦ ?_, fun h p hp ↦ h.nonneg hp⟩
  have : LocallyCompactSpace K := hK.isClosedEmbedding_subtypeVal.locallyCompactSpace
  let R := (toContinuousMapOnAlgHom K).toLinearMap.rangeRestrict
  have hRs : Function.Surjective R := LinearMap.surjective_rangeRestrict _
  have hR (p : MvPolynomial ι ℝ) (x : K) : (R p : C(K, ℝ)) x = eval x.val p := by simp [R]
  -- a polynomial vanishing on `K` is in the kernel of `L`, so `L` descends to restrictions to `K`
  have hker : LinearMap.ker R ≤ LinearMap.ker L := fun p hp ↦ by
    have hp0 (x) (hx : x ∈ K) : eval x p = 0 := by
      rw [← hR p ⟨x, hx⟩, LinearMap.mem_ker.1 hp]
      simp
    refine LinearMap.mem_ker.2 (le_antisymm ?_ (hL p fun x hx ↦ (hp0 x hx).ge))
    simpa using hL (-p) fun x hx ↦ by simp [hp0 x hx]
  let L' := LinearMap.liftOfSurjective hRs ⟨L, hker⟩
  have hL' (p : MvPolynomial ι ℝ) : L' (R p) = L p := LinearMap.equivOfSurjective_apply hRs hker
  obtain ⟨μ, -, hμ⟩ := (nonneg_iff_exists_measure_of_isAdapted
      (isAdapted_range_toContinuousMapOnAlgHom hK) L').1 fun f hf ↦ by
    obtain ⟨p, rfl⟩ := hRs f
    rw [hL']
    exact hL p fun x hx ↦ by simpa [hR] using ContinuousMap.le_def.1 hf ⟨x, hx⟩
  have hemb : MeasurableEmbedding (Subtype.val : K → ι → ℝ) := .subtypeVal hK.measurableSet
  refine ⟨μ.map Subtype.val, ?_, fun p ↦ ?_⟩
  · rw [hemb.map_apply]
    simp
  · have hRp : ⇑(R p : C(K, ℝ)) = fun x : K ↦ eval x.val p := funext (hR p)
    rw [hemb.integrable_map_iff, hemb.integral_map, Function.comp_def, ← hL']
    simpa only [hRp] using hμ (R p)

/-- **Stochel's theorem.** A functional on polynomials has a representing measure on a
closed set if and only if each even-degree truncation does. The measures need not be
compatible across degrees. -/
theorem _root_.IsClosed.stochel [Finite ι] (hK : IsClosed K) :
    IsMomentFunctional K L ↔ ∀ n : ℕ, ∃ μ : Measure (ι → ℝ), μ Kᶜ = 0 ∧
      ∀ p : MvPolynomial ι ℝ, p.totalDegree ≤ 2 * n →
        Integrable (fun x ↦ eval x p) μ ∧ ∫ x, eval x p ∂μ = L p := by
  refine ⟨fun ⟨μ, hμ, hL⟩ _ ↦ ⟨μ, hμ, fun p _ ↦ hL p⟩, fun h ↦ (haviland hK L).mp ?_⟩
  intro p hp
  obtain ⟨μ, hμ, hL⟩ := h p.totalDegree
  rw [← (hL p (by omega)).2]
  exact integral_nonneg_of_ae (ae_iff.mpr hμ |>.mono hp)

end TauCeti
