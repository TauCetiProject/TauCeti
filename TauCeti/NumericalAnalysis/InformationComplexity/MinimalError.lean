/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Basic
public import TauCeti.NumericalAnalysis.InformationComplexity.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.SeparationQuotient.Section
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.CommonKernel

/-!
# The minimal error on the unit ball is the approximation number

For a bounded linear `S` and `F` the closed unit ball, with all continuous linear functionals
allowed, the minimal error `e(n)` (`TauCeti.minimalError`) is at most the approximation number
`aₙ(S)`, the distance from `S` to the maps of rank at most `n`, and when the domain of `S` is an
inner product space it equals `aₙ(S)`.

The upper bound holds on every seminormed space: for a map `R` of rank at most `n`, its
quotient-valued map `q ∘ R` factors through `n` functionals. The reconstruction agrees with `R`
modulo the zero-seminorm subspace, giving error at most `‖S - R‖`; the bound follows from the
definition of `aₙ(S)` as an infimum over such `R`
(`ContinuousLinearMap.singularValue_def`). The lower bound is the radius of information: every
`f` in the unit ball of the common kernel `K` of the given functionals carries the same
information as `-f`, so the error is at least `‖S f‖`, and `aₙ(S) ≤ ‖S|_K‖` by
`ContinuousLinearMap.singularValue_le_nnnorm_comp_iInf_ker`, the common-kernel form of the
orthogonal-tail bound `ContinuousLinearMap.singularValue_le_nnnorm_comp_orthogonal`. Neither
compactness nor completeness is needed.

## Main results

* `ContinuousLinearMap.exists_algorithmError_closedBall_le_nnnorm_sub`: a map `R` of rank at
  most `n` gives an algorithm using `n` functionals with error at most `‖S - R‖` on the unit
  ball.
* `ContinuousLinearMap.minimalError_closedBall_le_singularValue`: between seminormed spaces,
  `e(n) ≤ aₙ(S)`.
* `ContinuousLinearMap.singularValue_le_minimalError_closedBall`: from an inner product space to
  a seminormed space, `aₙ(S) ≤ e(n)` for every class of functionals.
* `ContinuousLinearMap.singularValue_le_of_informationComplexity_closedBall_le`: on an inner
  product space, `n(ε) ≤ n` gives `aₙ(S) ≤ ε`.
* `ContinuousLinearMap.singularValue_eq_zero_of_forall_informationComplexity_le`: on an inner
  product space, `n(ε) ≤ j` for every `ε ∈ (0, 1)` gives `a_j(S) = 0`.
* `ContinuousLinearMap.minimalError_closedBall_eq_singularValue`: from an inner product space to
  a seminormed space, `e(n) = aₙ(S)`.
* `ContinuousLinearMap.informationComplexity_closedBall_le_of_singularValue_lt`: between
  seminormed spaces, with all continuous linear functionals, `aₙ(S) < ε` gives `n(ε) ≤ n`.
* `ContinuousLinearMap.singularValue_le_of_informationComplexity_closedBall_le`: from an inner
  product space to a seminormed space, for every class of functionals, `n(ε) ≤ n` gives
  `aₙ(S) ≤ ε`.

## References

* E. Novak and H. Wozniakowski, *Tractability of Multivariate Problems, Volume I: Linear
  Information*, EMS Tracts in Mathematics 6, European Mathematical Society, 2008, Theorem 4.2,
  (4.6), p. 91; Corollary 4.12, p. 119.
-/

public section

noncomputable section

open Metric TauCeti
open scoped ENNReal NNReal

namespace ContinuousLinearMap

section Normed

variable {E G : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [SeminormedAddCommGroup G]
  [NormedSpace ℝ G]

/-- A bounded map `R` of rank at most `n` gives `n` continuous linear functionals and a
continuous linear decoder whose worst-case error on the unit ball is at most `‖S - R‖`. -/
theorem exists_algorithmError_closedBall_le_nnnorm_sub (S : E →L[ℝ] G) {n : ℕ}
    {R : E →L[ℝ] G} (hR : R.rank ≤ n) : ∃ (L : Fin n → StrongDual ℝ E) (φ : (Fin n → ℝ) →L[ℝ] G),
      algorithmError S (closedBall 0 1) L φ ≤ ‖S - R‖₊ := by
  set q := SeparationQuotient.mkCLM ℝ G
  set R' := q ∘L R
  set W := LinearMap.range (R' : E →ₗ[ℝ] SeparationQuotient G)
  have : FiniteDimensional ℝ W := Module.rank_lt_aleph0_iff.mp
    ((rank_comp_le_of_rank_le q hR).trans_lt (Cardinal.natCast_lt_aleph0))
  have hm : Module.finrank ℝ W ≤ n := Module.finrank_le_of_rank_le (rank_comp_le_of_rank_le q hR)
  set b := Module.finBasis ℝ W
  -- The information is the coordinate vector `C f` of `R' f`; the algorithm decodes it.
  set C : E →L[ℝ] (Fin (Module.finrank ℝ W) → ℝ) :=
    b.equivFunL.toContinuousLinearMap ∘L R'.rangeRestrict
  set out := SeparationQuotient.outCLM ℝ G
  let L : Fin (Module.finrank ℝ W) → StrongDual ℝ E := fun i ↦ proj i ∘L C
  let φ : (Fin (Module.finrank ℝ W) → ℝ) →L[ℝ] G :=
    out ∘L W.subtypeL ∘L b.equivFunL.symm.toContinuousLinearMap
  have herr : algorithmError S (closedBall 0 1) L φ ≤ ‖S - R‖₊ := by
    refine algorithmError_le_iff.2 fun f hf ↦ ?_
    -- In the quotient the reconstruction is `R' f`, so the error at `f` is `‖(S - R) f‖`.
    have hdecode : q (φ (fun i ↦ L i f)) = R' f := by
      simp only [φ, L, comp_apply, proj_apply, C, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.symm_apply_apply, Submodule.subtypeL_apply, out, q,
        SeparationQuotient.mkCLM_apply, SeparationQuotient.mk_outCLM]
      exact R'.coe_codRestrict_apply _ _ f
    have hq : q (S f - φ fun i ↦ L i f) = q ((S - R) f) := by
      rw [map_sub, hdecode, sub_apply, map_sub]
      exact congrArg (q (S f) - ·) (comp_apply q R f)
    have hq' : ‖S f - φ fun i ↦ L i f‖₊ = ‖(S - R) f‖₊ := by
      simpa only [q, SeparationQuotient.mkCLM_apply, SeparationQuotient.nnNorm_mk] using
        congrArg (‖·‖₊) hq
    rw [eNorm_eq_nnNorm, hq']
    exact_mod_cast (S - R).unit_le_opNorm f (mem_closedBall_zero_iff.1 hf)
  refine ⟨Function.extend (Fin.castLE hm) L 0, φ ∘L Pi.compRightL ℝ (fun _ : Fin n ↦ ℝ)
    (Fin.castLE hm), ?_⟩
  have hpad : (φ ∘L Pi.compRightL ℝ (fun _ : Fin n ↦ ℝ) (Fin.castLE hm) :
      (Fin n → ℝ) → G) = fun y ↦ φ (y ∘ Fin.castLE hm) := by
    funext y
    rw [comp_apply]
    exact congrArg φ (funext fun i ↦ Pi.compRightL_apply ℝ _ (Fin.castLE hm) y i)
  rw [hpad]
  exact (algorithmError_extend_castLE hm L 0 φ).trans_le herr

/-- With all continuous linear functionals allowed, a bounded map `R` of rank at most `n`
bounds the minimal error on the unit ball by `‖S - R‖`. -/
theorem minimalError_closedBall_le_nnnorm_sub (S : E →L[ℝ] G) {n : ℕ} {R : E →L[ℝ] G}
    (hR : R.rank ≤ n) : minimalError S (closedBall 0 1) Set.univ n ≤ ‖S - R‖₊ := by
  obtain ⟨L, φ, h⟩ := S.exists_algorithmError_closedBall_le_nnnorm_sub hR
  exact (minimalError_le_algorithmError (fun _ ↦ Set.mem_univ _) φ).trans h

/-- **Upper bound for the minimal error.** For a bounded linear map `S` between seminormed
spaces, on the unit ball and with all continuous linear functionals allowed, the minimal
error `e(n)` is at most the approximation number `aₙ(S)`. -/
theorem minimalError_closedBall_le_singularValue (S : E →L[ℝ] G) (n : ℕ) :
    minimalError S (closedBall 0 1) Set.univ n ≤ S.singularValue n := by
  have : Nonempty {R : E →L[ℝ] G // R.rank ≤ n} := ⟨⟨0, by simp⟩⟩
  rw [singularValue_def, ENNReal.coe_iInf]
  exact le_iInf fun R ↦ S.minimalError_closedBall_le_nnnorm_sub R.property

/-- If `aₙ(S) < ε`, then `n` continuous linear functionals suffice for error `ε` on the unit
ball: `n(ε) ≤ n`. -/
theorem informationComplexity_closedBall_le_of_singularValue_lt (S : E →L[ℝ] G) {n : ℕ}
    {ε : ℝ≥0∞} (h : (S.singularValue n : ℝ≥0∞) < ε) :
    informationComplexity S (closedBall 0 1) Set.univ ε ≤ n :=
  informationComplexity_le_of_minimalError_lt
    ((S.minimalError_closedBall_le_singularValue n).trans_lt h)

end Normed

section InnerProduct

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [SeminormedAddCommGroup G]
  [NormedSpace ℝ G]

/-- **Lower bound for the minimal error** (the radius of information). For a bounded linear map
`S` from an inner product space to a seminormed space, on the unit ball, every algorithm using `n`
continuous linear functionals has worst-case error at least `aₙ(S)`. -/
theorem singularValue_le_minimalError_closedBall (S : H →L[ℝ] G) (n : ℕ)
    (Λ : Set (StrongDual ℝ H)) :
    (S.singularValue n : ℝ≥0∞) ≤ minimalError S (closedBall 0 1) Λ n := by
  refine le_minimalError_iff.2 fun L _ φ ↦ ?_
  refine (ENNReal.coe_le_coe.2 (S.singularValue_le_nnnorm_comp_iInf_ker L)).trans ?_
  -- On the unit ball of the common kernel, `x` and `-x` carry the same information, so the
  -- error is at least `‖S x‖`.
  let N : H →ₗ[ℝ] (Fin n → ℝ) := LinearMap.pi fun i ↦ (L i).toLinearMap
  have hK : N.ker = ⨅ i, LinearMap.ker (L i : H →ₗ[ℝ] ℝ) := LinearMap.ker_pi _
  have hbound := initialError_inter_ker_le (S := S) (F := closedBall 0 1)
    (fun x hx ↦ by simpa only [mem_closedBall_zero_iff, norm_neg] using hx)
    (fun x ↦ S.map_neg x) N.toAddMonoidHom φ
  rw [← initialError_closedBall, initialError_le_iff, algorithmError_def]
  rintro ⟨x, hxK⟩ hx
  simp only [comp_apply, Submodule.subtypeL_apply]
  have hx1 : x ∈ closedBall (0 : H) 1 := by
    simpa only [mem_closedBall_zero_iff, ← Submodule.norm_coe] using hx
  have hxN : x ∈ N.ker := by rwa [hK]
  have hN (f : H) : N.toAddMonoidHom f = fun i ↦ L i f := by
    funext i
    simp only [N, LinearMap.toAddMonoidHom_coe, LinearMap.pi_apply, coe_coe]
  simpa only [hN] using
    (enorm_le_initialError (S := S) (F := closedBall 0 1 ∩ N.toAddMonoidHom.ker)
      ⟨hx1, AddMonoidHom.mem_ker.2 (LinearMap.mem_ker.1 hxN)⟩).trans hbound

/-- **Approximation numbers from the complexity.** For a bounded linear map `S` from a real inner
product space to a seminormed space, on the unit ball with any class of linear functionals,
`n(ε) ≤ n` gives `aₙ(S) ≤ ε`. -/
theorem singularValue_le_of_informationComplexity_closedBall_le
    (S : H →L[ℝ] G) {Λ : Set (StrongDual ℝ H)} {n : ℕ} {ε : ℝ≥0∞}
    (h : informationComplexity S (closedBall 0 1) Λ ε ≤ n) :
    (S.singularValue n : ℝ≥0∞) ≤ ε :=
  (S.singularValue_le_minimalError_closedBall n Set.univ).trans
    (minimalError_le_of_informationComplexity_le Set.univ_nonempty
      ((informationComplexity_le_of_subset (Set.subset_univ Λ)).trans h))

/-- **Vanishing approximation numbers.** For a bounded linear map `S` from a real inner product
space to a seminormed space, on the unit ball with any class of linear functionals, if
`n(ε) ≤ j` for every `ε ∈ (0, 1)`, then `a_j(S) = 0`. -/
theorem singularValue_eq_zero_of_forall_informationComplexity_le
    (S : H →L[ℝ] G) {Λ : Set (StrongDual ℝ H)} {j : ℕ}
    (h : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      informationComplexity S (closedBall 0 1) Λ (ENNReal.ofReal ε) ≤ j) :
    S.singularValue j = 0 := by
  -- `a_j(S) ≤ ε` for every `ε ∈ (0, 1)`
  have key (ε : ℝ) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) : (S.singularValue j : ℝ) ≤ ε := by
    have := S.singularValue_le_of_informationComplexity_closedBall_le (h ε hε)
    rwa [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_ofReal_iff hε.1.le] at this
  exact NNReal.coe_eq_zero.1 (le_antisymm
    ((isGLB_Ioo (zero_lt_one : (0 : ℝ) < 1)).2 (fun {ε} hε ↦ key ε hε))
    (NNReal.coe_nonneg _))

/-- **The minimal error on the unit ball is the approximation number** (Novak–Wozniakowski,
Corollary 4.12, p. 119, there for compact `S` between Hilbert spaces). For a bounded linear map
`S` from an inner product space to a seminormed space, with all continuous linear functionals
allowed, `e(n) = aₙ(S)`; neither compactness nor completeness is needed. -/
@[simp]
theorem minimalError_closedBall_eq_singularValue (S : H →L[ℝ] G) (n : ℕ) :
    minimalError S (closedBall 0 1) Set.univ n = S.singularValue n :=
  (S.minimalError_closedBall_le_singularValue n).antisymm
    (S.singularValue_le_minimalError_closedBall n Set.univ)

/-- If `n` functionals from some class `Λ` suffice for error `ε` on the unit ball, then
`aₙ(S) ≤ ε`. -/
theorem singularValue_le_of_informationComplexity_closedBall_le (S : H →L[ℝ] G) {n : ℕ}
    {Λ : Set (StrongDual ℝ H)} {ε : ℝ≥0∞}
    (h : informationComplexity S (closedBall 0 1) Λ ε ≤ n) : (S.singularValue n : ℝ≥0∞) ≤ ε :=
  (S.singularValue_le_minimalError_closedBall n Set.univ).trans
    (minimalError_le_of_informationComplexity_le Set.univ_nonempty
      ((informationComplexity_le_of_subset (Set.subset_univ Λ)).trans h))

end InnerProduct

end ContinuousLinearMap
