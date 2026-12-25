/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.Analysis.MomentProblem.AdaptedSpace

/-!
# Haviland's theorem

A linear functional `L` on the real polynomials in finitely many variables is a `K`-*moment
functional* when some measure carried by `K ⊆ ℝ^ι` integrates every polynomial `p` to `L p`.
**Haviland's theorem** says that for closed `K` this happens exactly when `L p ≥ 0` for every
polynomial `p` that is nonnegative on `K`.

## Main definitions

* `TauCeti.IsMomentFunctional K L`: `L` is integration of polynomials against a measure carried
  by `K`.

## Main statements

* `TauCeti.haviland`: **Haviland's theorem**.
* `TauCeti.isMomentFunctional_empty_iff`: the only `∅`-moment functional is `0`.
* `TauCeti.isMomentFunctional_aeval_iff`: evaluation at `a` is a `K`-moment functional exactly when
  `a ∈ K`, for countable `ι`.

## Implementation notes

The restrictions of polynomials to `K` form a subalgebra of `C(K, ℝ)` containing `∑ xᵢ²`, which
tends to infinity at infinity, so they are an adapted space. A functional nonnegative on the
polynomials nonnegative on `K` factors through restriction to `K`, and the representation theorem on
adapted spaces, `Submodule.IsAdapted.nonneg_iff_exists_measure`, applies on the locally compact
space `K`.

## References

* E. K. Haviland, *On the momentum problem for distribution functions in more than one dimension.
  II*, Amer. J. Math. 58 (1936), 164–168.
* K. Schmüdgen, *The Moment Problem*, Graduate Texts in Mathematics 277, Springer, 2017,
  Definition 1.2 (p. 14) and Theorem 1.12 (p. 17).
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

theorem isMomentFunctional_iff : IsMomentFunctional K L ↔
    ∃ μ : Measure (ι → ℝ), μ Kᶜ = 0 ∧
      ∀ p : MvPolynomial ι ℝ, Integrable (fun x ↦ eval x p) μ ∧ ∫ x, eval x p ∂μ = L p :=
  Iff.rfl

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

/-- Evaluation at a point `a` is a `K`-moment functional exactly when `a ∈ K`. In particular
evaluation at `2` is not a `[-1, 1]`-moment functional. -/
@[simp]
theorem isMomentFunctional_aeval_iff [Countable ι] {a : ι → ℝ} :
    IsMomentFunctional K (aeval a : MvPolynomial ι ℝ →ₐ[ℝ] ℝ).toLinearMap ↔ a ∈ K := by
  constructor
  · rintro ⟨μ, hμK, hμ⟩
    by_contra ha
    -- the polynomials `(xᵢ - aᵢ)²` have integral zero, so `μ` is carried by `{a} ⊆ Kᶜ`
    have h0 (i : ι) : ∀ᵐ x ∂μ, x i = a i := by
      have h := hμ ((X i - C (a i)) ^ 2)
      filter_upwards [(integral_eq_zero_iff_of_nonneg (fun x ↦ by simp [sq_nonneg]) h.1).1
        (by simpa using h.2)] with x hx
      simpa [sub_eq_zero] using hx
    have hμ0 : μ = 0 := by
      refine ae_eq_bot.1 (eventually_false_iff_eq_bot.1 ?_)
      filter_upwards [ae_all_iff.2 h0, measure_eq_zero_iff_ae_notMem.1 hμK] with x hx hxK
      exact ha (funext hx ▸ notMem_compl_iff.1 hxK)
    simpa [hμ0] using (hμ 1).2
  · intro ha
    refine ⟨Measure.dirac a, by simp [ha], fun p ↦ ⟨integrable_dirac (by simp), ?_⟩⟩
    simp [integral_dirac, aeval_eq_eval]

/-- Restriction of polynomials to a set `K`, as an algebra homomorphism to `C(K, ℝ)`. -/
private noncomputable def restrictHom (K : Set (ι → ℝ)) : MvPolynomial ι ℝ →ₐ[ℝ] C(K, ℝ) :=
  aeval fun i ↦ ⟨fun x ↦ x.val i, (continuous_apply i).comp continuous_subtypeVal⟩

private theorem restrictHom_apply (p : MvPolynomial ι ℝ) (x : K) :
    restrictHom K p x = eval x.val p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [restrictHom]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rw [map_mul, mul_apply, hp]
    simp [restrictHom]

/-- The sum of the squares of the coordinates tends to infinity at infinity on a closed subset of
`ℝ^ι`. -/
private theorem tendsto_restrictHom_sum_sq [Fintype ι] (hK : IsClosed K) :
    Tendsto (restrictHom K (∑ i, X i ^ 2)) (cocompact K) atTop := by
  have h : Tendsto (fun x : ι → ℝ ↦ ‖x‖ ^ 2) (cocompact (ι → ℝ)) atTop :=
    (tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cocompact_atTop
  refine tendsto_atTop_mono (fun x ↦ ?_) (h.comp hK.isClosedEmbedding_subtypeVal.tendsto_cocompact)
  rw [Function.comp_apply, restrictHom_apply]
  simp only [map_sum, map_pow, eval_X]
  have hs : 0 ≤ ∑ i, x.val i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  rw [← Real.le_sqrt (norm_nonneg _) hs, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  exact fun i ↦ Real.abs_le_sqrt
    (Finset.single_le_sum (fun j _ ↦ sq_nonneg (x.val j)) (Finset.mem_univ i))

/-- **Haviland's theorem** (Schmüdgen, Theorem 1.12). For a closed set `K ⊆ ℝ^ι`, a linear
functional on polynomials is nonnegative on every polynomial nonnegative on `K` exactly when it is
integration against a measure carried by `K`. -/
theorem haviland [Finite ι] (hK : IsClosed K) (L : MvPolynomial ι ℝ →ₗ[ℝ] ℝ) :
    (∀ p : MvPolynomial ι ℝ, (∀ x ∈ K, 0 ≤ eval x p) → 0 ≤ L p) ↔ IsMomentFunctional K L := by
  refine ⟨fun hL ↦ ?_, fun h p hp ↦ h.nonneg hp⟩
  have := Fintype.ofFinite ι
  have : LocallyCompactSpace K := hK.isClosedEmbedding_subtypeVal.locallyCompactSpace
  let R : MvPolynomial ι ℝ →ₗ[ℝ] C(K, ℝ) := (restrictHom K).toLinearMap
  have hR (p : MvPolynomial ι ℝ) (x : K) : R p x = eval x.val p := restrictHom_apply p x
  have hE : (LinearMap.range R).IsAdapted :=
    (restrictHom K).range.isAdapted_toSubmodule ⟨_, rfl⟩ (tendsto_restrictHom_sum_sq hK)
  -- a polynomial vanishing on `K` is in the kernel of `L`, so `L` descends to restrictions to `K`
  have hker : LinearMap.ker R ≤ LinearMap.ker L := fun p hp ↦ by
    have hp0 (x) (hx : x ∈ K) : eval x p = 0 := by
      rw [← hR p ⟨x, hx⟩, LinearMap.mem_ker.1 hp, zero_apply]
    refine LinearMap.mem_ker.2 (le_antisymm ?_ (hL p fun x hx ↦ (hp0 x hx).ge))
    simpa using hL (-p) fun x hx ↦ by simp [hp0 x hx]
  let L' : LinearMap.range R →ₗ[ℝ] ℝ :=
    (LinearMap.ker R).liftQ L hker ∘ₗ R.quotKerEquivRange.symm.toLinearMap
  have hL' (p : MvPolynomial ι ℝ) : L' ⟨R p, p, rfl⟩ = L p := by
    have : R.quotKerEquivRange.symm ⟨R p, p, rfl⟩ = (LinearMap.ker R).mkQ p :=
      R.quotKerEquivRange_symm_apply_image p _
    simp [L', this]
  obtain ⟨μ, -, hμ⟩ := (hE.nonneg_iff_exists_measure L').1 <| by
    rintro ⟨_, p, rfl⟩ hp
    rw [hL']
    exact hL p fun x hx ↦ (hp ⟨x, hx⟩).trans_eq (hR p ⟨x, hx⟩)
  have hemb : MeasurableEmbedding (Subtype.val : K → ι → ℝ) := .subtypeVal hK.measurableSet
  refine ⟨μ.map Subtype.val, ?_, fun p ↦ ?_⟩
  · rw [hemb.map_apply]
    simp
  · have hRp : (fun x : K ↦ eval x.val p) = R p := funext fun x ↦ (hR p x).symm
    rw [hemb.integrable_map_iff, hemb.integral_map, Function.comp_def, hRp, ← hL']
    exact hμ ⟨R p, p, rfl⟩

end TauCeti
