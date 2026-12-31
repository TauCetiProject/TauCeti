/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Holder
public import TauCeti.Probability.RandomSums.CoefficientLaw
public import TauCeti.Probability.RandomSums.Duality
public import TauCeti.Probability.RandomSums.FirstChaos.Truncation
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Normed.Module.WeaklyUnconditionallyCauchy
import TauCeti.Analysis.Normed.Operator.BanachSteinhaus
import TauCeti.Analysis.Normed.Operator.Basic
import TauCeti.MeasureTheory.Function.Lp.Biorthogonal.Transpose
import TauCeti.MeasureTheory.Function.Lp.BochnerDual.ElementaryTensor
import TauCeti.MeasureTheory.Function.Lp.BochnerDual.OperatorNorm
import TauCeti.MeasureTheory.Function.Lp.Integral.Basic
import TauCeti.Probability.RandomSums.FirstChaos.C0
import TauCeti.Probability.RandomSums.LpC0

/-!
# The dual of the span of random sums

Let `p` and `q` be Hölder conjugate exponents and let the scalar coordinates `a i ∈ Lᵖ(μ)` have
biorthogonal tests `b i ∈ L^q(μ)`. Write `V` for the closed span `firstChaos a X` of the coefficient
sums `∑ i, a i ⊗ x i` in `Lᵖ(μ; X)`, and `W` for the closed span of the sums `∑ i, conj (b i) ⊗ φ i`
in `L^q(μ; X⋆)`. Integration pairs `W` with `V`, which gives a contraction
`TauCeti.firstChaos.dualMap` from `W` to the dual of `V`. This file proves that it is an isomorphism
when the coefficient series of functionals converge, and estimates its inverse by the norms of the
truncations `P_t f = ∑ i ∈ t, a i ⊗ ∫ conj (b i) f` of `Lᵖ(μ; X)`
(`TauCeti.BiorthogonalAt.truncation`).

A functional `φ` on `V` has the coefficients `x ↦ φ (a i ⊗ x)` in `X⋆`, and the candidate for its
representative is the series of the terms `conj (b i) ⊗ φ (a i ⊗ ·)`
(`TauCeti.BiorthogonalAt.dualTerm`). If this series is summable for every functional, then its
partial sums are uniformly bounded by the Banach–Steinhaus theorem, and integration is an
isomorphism `TauCeti.BiorthogonalAt.dualEquiv` of `W` with the dual of `V`. This needs no assumption
on the measure.

The sum of the terms with `i ∈ t` pairs with `f ∈ Lᵖ(μ; X)` to `φ (P_t f)`. The resulting estimates
use that `L^q(μ; X⋆)` embeds isometrically into the dual of `Lᵖ(μ; X)`. Therefore the measure is
assumed semifinite in them if `p = 1`: every measurable set of nonzero measure contains a measurable
subset of finite nonzero measure. For `p ≠ 1` the measure is arbitrary.

* The sum of the terms with `i ∈ t` has norm at most `‖P_t‖ ‖φ‖`
  (`TauCeti.BiorthogonalAt.norm_sum_dualTerm_le`). In particular the truncations of `L^q(μ; X⋆)` for
  the exchanged system have the norms of the truncations of `Lᵖ(μ; X)`, if `μ` is semifinite also in
  the case `p = ∞` (`TauCeti.BiorthogonalAt.norm_truncation_conj_symm`).
* If arbitrarily large truncations have norm at most `K`, then `‖G‖ ≤ K ‖⟨G, ·⟩‖` for `G ∈ W`
  (`TauCeti.BiorthogonalAt.norm_le_mul_norm_dualMap`).
* For finitely many coordinates, integration is an isomorphism, and the least nonnegative constant
  `K` in this estimate is the norm of the projection of `Lᵖ(μ; X)` onto `V`
  (`TauCeti.BiorthogonalAt.isLeast_norm_truncation_univ` and
  `TauCeti.BiorthogonalAt.exists_continuousLinearEquiv_dual_firstChaos`).

If all truncations are bounded by `K`, then the finite subsums of the series of a functional `φ` are
bounded by `K ‖φ‖`. By the theorem of Bessaga and Pełczyński the series is therefore summable if
`L^q(μ; X⋆)` contains no copy of `c₀`, which for `q < ∞` holds if `X⋆` contains none
(`TauCeti.BiorthogonalAt.summable_dualTerm_of_forall_not_antilipschitzWith`). For independent
coordinates with a common unit law, such as real signs or uniform complex phases, the series is
always summable: if there are infinitely many coordinates, bounded truncations exclude copies of
`c₀`, and for finitely many coordinates the series is a finite sum. Hence for such coordinates, over
an arbitrary index set and for `1 < p`, uniformly bounded truncations of `Lᵖ(μ; X)` imply that
integration identifies `W` with the dual of `V`
(`ProbabilityTheory.iIndepFun.exists_continuousLinearEquiv_dual_firstChaos`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Proposition 6.3.4, pp. 29–33, and Proposition 7.4.14, pp. 117–118.
-/

public section

noncomputable section

open MeasureTheory ContinuousLinearMap Filter
open scoped ENNReal NNReal ComplexConjugate ZeroAtInfty

namespace TauCeti

/-! ### Operators into a dual space

These facts are stated for abstract normed spaces `E` and `F` and applied to closed subspaces of
Bochner spaces. For a subspace `V` of `Lᵖ(μ; X)` instance search does not find the norm of operators
on the dual of `V`, so general results about bounded operators do not apply to the dual of `V`
directly. -/

section Operator

variable {𝕜 E F ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {T : E →L[𝕜] StrongDual 𝕜 F}
  {S : ι → StrongDual 𝕜 F →L[𝕜] E}

/-- Suppose that for every `x` in the dense range of `f` the sufficiently large partial sums of
`∑ i, S i (T x)` are equal to `x`. If arbitrarily large partial sums of the operators `S i` are
bounded by `K`, then `‖x‖ ≤ K ‖T x‖` for every `x`. -/
private theorem norm_le_mul_norm_of_eventually_sum_eq {α : Type*} {f : α → E} (hf : DenseRange f)
    (hST : ∀ a, ∀ᶠ t in atTop, ∑ i ∈ t, S i (T (f a)) = f a) {K : ℝ}
    (hK : ∃ᶠ t in atTop, ∀ φ, ‖∑ i ∈ t, S i φ‖ ≤ K * ‖φ‖) (x : E) : ‖x‖ ≤ K * ‖T x‖ := by
  refine hf.induction_on x (isClosed_le continuous_norm (T.continuous.norm.const_mul K)) fun a ↦ ?_
  obtain ⟨t, ht, hat⟩ := (hK.and_eventually (hST a)).exists
  simpa only [hat] using ht (T (f a))

/-- If the series `∑ i, S i φ` converges for every functional `φ`, then its partial sums are bounded
by a common multiple of `‖φ‖`. This is `ContinuousLinearMap.exists_norm_sum_le_of_forall_summable`,
stated for a dual space because its instance arguments are not found when it is applied to the dual
of a closed span. -/
private theorem exists_forall_norm_sum_apply_le (hS : ∀ φ, Summable fun i ↦ S i φ) :
    ∃ K, ∀ (t : Finset ι) (φ : StrongDual 𝕜 F), ‖∑ i ∈ t, S i φ‖ ≤ K * ‖φ‖ :=
  (exists_norm_sum_le_of_forall_summable hS).imp fun _ hK t φ ↦ by
    simpa only [sum_apply] using le_of_opNorm_le _ (hK t) φ

/-- An operator into a dual space that is bounded below is injective. This is
`ContinuousLinearMap.injective_of_forall_norm_le`, stated for a dual space because its instance
arguments are not found when it is applied to the dual of a closed span. -/
private theorem injective_of_norm_le_mul_norm {K : ℝ} (hK : ∀ x, ‖x‖ ≤ K * ‖T x‖) :
    Function.Injective T :=
  injective_of_forall_norm_le hK

/-- A bijective operator from a Banach space to a dual space is an isomorphism. -/
private def equivOfBijective [CompleteSpace E] (hT : Function.Bijective T) :
    E ≃L[𝕜] StrongDual 𝕜 F :=
  .ofBijective T (LinearMap.ker_eq_bot.2 hT.1) (LinearMap.range_eq_top.2 hT.2)

private theorem coe_equivOfBijective [CompleteSpace E] (hT : Function.Bijective T) :
    (equivOfBijective hT : E →L[𝕜] StrongDual 𝕜 F) = T :=
  ContinuousLinearEquiv.coe_ofBijective _ _ _

end Operator

/-! ### The integral pairing of two spans -/

namespace firstChaos

variable {Ω ι κ 𝕜 X : Type*} [MeasurableSpace Ω] [RCLike 𝕜] [NormedAddCommGroup X]
  [NormedSpace 𝕜 X] {μ : Measure Ω} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
  [q.HolderConjugate p] (a : ι → Lp 𝕜 p μ) (c : κ → Lp 𝕜 q μ)

variable (X) in
/-- The integral pairing `G ↦ (F ↦ ∫ G ω (F ω) dμ)` between the closed span of the coefficient sums
`∑ j, c j ⊗ φ j` in `L^q(μ; X⋆)` and the closed span of the coefficient sums `∑ i, a i ⊗ x i` in
`Lᵖ(μ; X)`, for Hölder conjugate exponents. It is the restriction of `TauCeti.bochnerDualMap` to the
two spans. -/
def dualMap : firstChaos c (StrongDual 𝕜 X) →L[𝕜] StrongDual 𝕜 (firstChaos a X) :=
  ((firstChaos a X).subtypeL.precomp 𝕜).comp
    ((bochnerDualMap 𝕜 X μ p q).comp (firstChaos c (StrongDual 𝕜 X)).subtypeL)

/-- The pairing of two spans is the restriction of the pairing of the Bochner spaces. -/
theorem dualMap_apply_eq_bochnerDualMap (G : firstChaos c (StrongDual 𝕜 X)) (F : firstChaos a X) :
    dualMap X a c G F = bochnerDualMap 𝕜 X μ p q G F := by
  simp only [dualMap, comp_apply, precomp_apply, Submodule.subtypeL_apply]

/-- The integral formula for the pairing of two spans. -/
@[simp]
theorem dualMap_apply (G : firstChaos c (StrongDual 𝕜 X)) (F : firstChaos a X) :
    dualMap X a c G F = ∫ ω, (G : Lp (StrongDual 𝕜 X) q μ) ω ((F : Lp X p μ) ω) ∂μ :=
  (dualMap_apply_eq_bochnerDualMap a c G F).trans (bochnerDualMap_apply _ _)

/-- The pairing of two spans is a contraction: Hölder's inequality. -/
theorem norm_dualMap_apply_le (G : firstChaos c (StrongDual 𝕜 X)) : ‖dualMap X a c G‖ ≤ ‖G‖ :=
  opNorm_le_bound _ (norm_nonneg G) fun F ↦ by
    rw [dualMap_apply_eq_bochnerDualMap]
    exact le_of_opNorm_le _ (norm_bochnerDualMap_apply_le (G : Lp (StrongDual 𝕜 X) q μ)) _

/-- The pairing of two elementary tensors is the product of the scalar pairings. -/
theorem dualMap_chaosTerm_chaosTerm (j : κ) (φ : StrongDual 𝕜 X) (i : ι) (x : X) :
    dualMap X a c (chaosTerm c j φ) (chaosTerm a i x) = (∫ ω, c j ω * a i ω ∂μ) * φ x := by
  rw [dualMap_apply_eq_bochnerDualMap, coe_chaosTerm, coe_chaosTerm,
    bochnerDualMap_apply_toSpanSingleton_compLp, Lp.integral_smul_toSpanSingleton_compLp,
    smul_apply, smul_eq_mul]

end firstChaos

namespace BiorthogonalAt

variable {Ω ι 𝕜 X : Type*} [MeasurableSpace Ω] [RCLike 𝕜] [NormedAddCommGroup X]
  [NormedSpace 𝕜 X] {μ : Measure Ω} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
  [q.HolderConjugate p] {a b : ι → Ω → 𝕜} (h : BiorthogonalAt a b p μ)

/-! ### The series of a functional -/

/-- The pairing of elementary tensors for the coordinates `a i` and the conjugated tests
`conj (b j)` is diagonal. -/
@[simp high]
theorem dualMap_chaosTerm_chaosTerm [DecidableEq ι] (i j : ι) (φ : StrongDual 𝕜 X) (x : X) :
    firstChaos.dualMap X h.coord (h.conj_symm q).coord (chaosTerm (h.conj_symm q).coord j φ)
      (chaosTerm h.coord i x) = if i = j then φ x else 0 := by
  have hint : ∫ ω, (h.conj_symm q).coord j ω * h.coord i ω ∂μ = if i = j then 1 else 0 := by
    rw [← h.integral_mul_conj i j]
    refine integral_congr_ae ?_
    filter_upwards [(h.conj_symm q).coeFn_coord j, h.coeFn_coord i] with ω h₁ h₂
    rw [h₁, h₂, mul_comm]
  rw [firstChaos.dualMap_chaosTerm_chaosTerm, hint]
  split_ifs <;> simp

variable (q) in
/-- The `i`-th term `conj (b i) ⊗ φ (a i ⊗ ·)` of the coefficient series of a functional `φ` on the
closed span of the sums `∑ i, a i ⊗ x i` in `Lᵖ(μ; X)`. It is an element of the closed span of the
conjugated tests in `L^q(μ; X⋆)`. -/
def dualTerm (i : ι) : StrongDual 𝕜 (firstChaos h.coord X) →L[𝕜]
    firstChaos (h.conj_symm q).coord (StrongDual 𝕜 X) :=
  (chaosTerm (h.conj_symm q).coord i).comp ((chaosTerm h.coord i).precomp 𝕜)

/-- The `i`-th term of the series of `φ` is the elementary tensor of `conj (b i)` with the `i`-th
coefficient `x ↦ φ (a i ⊗ x)` of `φ`. -/
theorem dualTerm_apply (i : ι) (φ : StrongDual 𝕜 (firstChaos h.coord X)) :
    h.dualTerm q i φ = chaosTerm (h.conj_symm q).coord i (φ.comp (chaosTerm h.coord i)) := by
  simp only [dualTerm, comp_apply, precomp_apply]

/-- The `i`-th coefficient of the functional given by a finite sum `∑ j, conj (b j) ⊗ c j` is
`c i`. -/
@[simp]
theorem dualMap_synthesis_comp_chaosTerm (c : ι →₀ StrongDual 𝕜 X) (i : ι) :
    (firstChaos.dualMap X h.coord (h.conj_symm q).coord (firstChaos.synthesis _ c)).comp
      (chaosTerm h.coord i) = c i := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => rw [map_add, map_add, add_comp, hc, hd, add_apply]
  | single j φ =>
    ext x
    rw [firstChaos.synthesis_single, comp_apply, h.dualMap_chaosTerm_chaosTerm,
      Finsupp.single_apply]
    simp only [eq_comm (a := i)]
    split_ifs <;> simp

/-- The sum of the coefficient series of `φ`, if it converges, represents `φ`. -/
theorem dualMap_tsum_dualTerm {φ : StrongDual 𝕜 (firstChaos h.coord X)}
    (hs : Summable fun i ↦ h.dualTerm q i φ) :
    firstChaos.dualMap X h.coord (h.conj_symm q).coord (∑' i, h.dualTerm q i φ) = φ := by
  classical
  refine firstChaos.continuousLinearMap_ext fun i x ↦ ?_
  have hterm (j : ι) : (firstChaos.dualMap X h.coord (h.conj_symm q).coord).flip
      (chaosTerm h.coord i x) (h.dualTerm q j φ) =
        if i = j then φ (chaosTerm h.coord i x) else 0 := by
    rw [flip_apply, dualTerm_apply, h.dualMap_chaosTerm_chaosTerm]
    split_ifs with hij
    · rw [hij, comp_apply]
    · rfl
  have hsum := ((firstChaos.dualMap X h.coord (h.conj_symm q).coord).flip
    (chaosTerm h.coord i x)).hasSum hs.hasSum
  simp only [hterm] at hsum
  rw [← flip_apply]
  exact hsum.unique (hasSum_ite_eq' i _)

/-- Sufficiently large partial sums of the coefficient series of the functional given by a finite
sum `∑ j, conj (b j) ⊗ c j` are equal to this finite sum. -/
theorem eventually_sum_dualTerm_dualMap_synthesis (c : ι →₀ StrongDual 𝕜 X) :
    ∀ᶠ t in atTop, ∑ i ∈ t, h.dualTerm q i (firstChaos.dualMap X h.coord (h.conj_symm q).coord
      (firstChaos.synthesis _ c)) = firstChaos.synthesis (h.conj_symm q).coord c := by
  filter_upwards [eventually_ge_atTop c.support] with t hct
  simp only [dualTerm_apply, h.dualMap_synthesis_comp_chaosTerm]
  rw [firstChaos.synthesis_eq_lsum, Finsupp.lsum_apply]
  exact (Finsupp.sum_of_support_subset c hct _ fun i _ ↦ map_zero _).symm

/-- If arbitrarily large partial sums of the coefficient series of every functional `φ` have norm at
most `K ‖φ‖`, then the pairing with the span in `Lᵖ(μ; X)` determines the norm of `G` in the span of
the conjugated tests up to the factor `K`. -/
theorem norm_le_mul_norm_dualMap_of_norm_sum_dualTerm_le {K : ℝ}
    (hK : ∃ᶠ t in atTop, ∀ φ : StrongDual 𝕜 (firstChaos h.coord X),
      ‖∑ i ∈ t, h.dualTerm q i φ‖ ≤ K * ‖φ‖)
    (G : firstChaos (h.conj_symm q).coord (StrongDual 𝕜 X)) :
    ‖G‖ ≤ K * ‖firstChaos.dualMap X h.coord (h.conj_symm q).coord G‖ :=
  norm_le_mul_norm_of_eventually_sum_eq
    (T := firstChaos.dualMap X h.coord (h.conj_symm q).coord) (S := fun i : ι ↦ h.dualTerm q i)
    (firstChaos.denseRange_synthesis (h.conj_symm q).coord)
    h.eventually_sum_dualTerm_dualMap_synthesis hK G

/-! ### The dual of the span -/

section Equiv

variable (hs : ∀ φ : StrongDual 𝕜 (firstChaos h.coord X), Summable fun i ↦ h.dualTerm q i φ)

include hs in
/-- If the coefficient series of every functional converges, then its partial sums are bounded by a
common multiple of the norm of the functional. -/
theorem exists_forall_norm_sum_dualTerm_le :
    ∃ K, ∀ (t : Finset ι) (φ : StrongDual 𝕜 (firstChaos h.coord X)),
      ‖∑ i ∈ t, h.dualTerm q i φ‖ ≤ K * ‖φ‖ :=
  exists_forall_norm_sum_apply_le hs

include hs in
/-- If the coefficient series of every functional converges, then an element of the span of the
conjugated tests is determined by its pairing with the span in `Lᵖ(μ; X)`. -/
theorem dualMap_injective :
    Function.Injective (firstChaos.dualMap X h.coord (h.conj_symm q).coord) :=
  (h.exists_forall_norm_sum_dualTerm_le hs).elim fun _ hK ↦ injective_of_norm_le_mul_norm
    (h.norm_le_mul_norm_dualMap_of_norm_sum_dualTerm_le (.of_forall hK))

include hs in
/-- If the coefficient series of every functional converges, then integration represents every
functional on the span. -/
theorem dualMap_surjective :
    Function.Surjective (firstChaos.dualMap X h.coord (h.conj_symm q).coord) :=
  fun φ ↦ ⟨_, h.dualMap_tsum_dualTerm (hs φ)⟩

/-- **The dual of the span of coefficient sums.** If the coefficient series of every functional
converges, then integration identifies the closed span of the conjugated tests in `L^q(μ; X⋆)` with
the dual of the closed span of the coordinates in `Lᵖ(μ; X)`. -/
def dualEquiv : firstChaos (h.conj_symm q).coord (StrongDual 𝕜 X) ≃L[𝕜]
    StrongDual 𝕜 (firstChaos h.coord X) :=
  equivOfBijective ⟨h.dualMap_injective hs, h.dualMap_surjective hs⟩

/-- The isomorphism with the dual is given by integration. -/
@[simp]
theorem coe_dualEquiv : (h.dualEquiv hs : firstChaos (h.conj_symm q).coord (StrongDual 𝕜 X)
    →L[𝕜] StrongDual 𝕜 (firstChaos h.coord X)) =
      firstChaos.dualMap X h.coord (h.conj_symm q).coord :=
  coe_equivOfBijective _

/-- The value of the isomorphism with the dual is the integral pairing. -/
@[simp]
theorem dualEquiv_apply (G : firstChaos (h.conj_symm q).coord (StrongDual 𝕜 X)) :
    h.dualEquiv hs G = firstChaos.dualMap X h.coord (h.conj_symm q).coord G := by
  rw [← ContinuousLinearEquiv.coe_coe, coe_dualEquiv]

/-- The representative of a functional is the sum of its coefficient series. -/
theorem dualEquiv_symm_apply (φ : StrongDual 𝕜 (firstChaos h.coord X)) :
    (h.dualEquiv hs).symm φ = ∑' i, h.dualTerm q i φ := by
  rw [ContinuousLinearEquiv.symm_apply_eq, dualEquiv_apply, h.dualMap_tsum_dualTerm (hs φ)]

/-- The representative of the functional given by `G` is `G`. -/
@[simp]
theorem dualEquiv_symm_dualMap (G : firstChaos (h.conj_symm q).coord (StrongDual 𝕜 X)) :
    (h.dualEquiv hs).symm (firstChaos.dualMap X h.coord (h.conj_symm q).coord G) = G := by
  rw [← h.dualEquiv_apply hs, ContinuousLinearEquiv.symm_apply_apply]

/-- Integration against the representative of `φ` is `φ`. -/
@[simp]
theorem dualMap_dualEquiv_symm (φ : StrongDual 𝕜 (firstChaos h.coord X)) :
    firstChaos.dualMap X h.coord (h.conj_symm q).coord ((h.dualEquiv hs).symm φ) = φ := by
  rw [← h.dualEquiv_apply hs, ContinuousLinearEquiv.apply_symm_apply]

end Equiv

/-! ### Truncations in duality -/

variable [NormedSpace ℝ X] [CompleteSpace X]

/-- The partial sum over `t` of the coefficient series of `φ` pairs with `f ∈ Lᵖ(μ; X)` to the value
of `φ` at the truncation of `f` to `t`. -/
theorem bochnerDualMap_sum_dualTerm (t : Finset ι) (φ : StrongDual 𝕜 (firstChaos h.coord X))
    (f : Lp X p μ) :
    bochnerDualMap 𝕜 X μ p q
        (∑ i ∈ t, h.dualTerm q i φ : firstChaos (h.conj_symm q).coord (StrongDual 𝕜 X)) f =
      φ (h.truncation X t f) := by
  rw [← flip_apply, Submodule.coe_sum, map_sum, h.truncation_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [flip_apply, dualTerm_apply, coe_chaosTerm, bochnerDualMap_toSpanSingleton_compLp_apply,
    comp_apply]
  congr 2
  exact integral_congr_ae (((h.conj_symm q).coeFn_coord i).mono fun ω hω ↦ by simp only [hω])

/-- The partial sums of the coefficient series of `φ` have norm at most `‖φ‖` times the norm of the
truncation. If `p = 1`, the measure is assumed semifinite. -/
theorem norm_sum_dualTerm_le (t : Finset ι)
    (hμ : p ≠ 1 ∨ ∀ s, MeasurableSet s → μ s ≠ 0 → ∃ t ⊆ s, MeasurableSet t ∧ μ t ≠ 0 ∧ μ t < ∞)
    (φ : StrongDual 𝕜 (firstChaos h.coord X)) :
    ‖∑ i ∈ t, h.dualTerm q i φ‖ ≤ ‖h.truncation X t‖ * ‖φ‖ := by
  rw [← Submodule.norm_coe, ← norm_bochnerDualMap_of_ne_one_or_semifinite (p := p) hμ]
  refine opNorm_le_bound _ (by positivity) fun f ↦ ?_
  rw [h.bochnerDualMap_sum_dualTerm]
  calc ‖φ (h.truncation X t f)‖ ≤ ‖φ‖ * (‖h.truncation X t‖ * ‖f‖) :=
        φ.le_opNorm_of_le (le_opNorm _ _)
    _ = ‖h.truncation X t‖ * ‖φ‖ * ‖f‖ := by ring

omit [Fact (1 ≤ p)] [Fact (1 ≤ q)] in
/-- The coordinates of the exchanged system are the conjugated tests. -/
private theorem coeFn_coord_conj_symm (i : ι) : (h.conj_symm q).coord i =ᵐ[μ]
    fun ω ↦ conj ((h.memLp_right i).toLp (b i) ω) :=
  ((h.conj_symm q).coeFn_coord i).trans
    ((h.memLp_right i).coeFn_toLp.mono fun ω hω ↦ by simp only [hω])

omit [Fact (1 ≤ p)] [Fact (1 ≤ q)] in
/-- The tests of the exchanged system are the conjugated coordinates. -/
private theorem coeFn_toLp_conj_symm (i : ι) :
    ((h.conj_symm q).memLp_right i).toLp (fun ω ↦ conj (a i ω)) =ᵐ[μ]
      fun ω ↦ conj (h.coord i ω) :=
  ((h.conj_symm q).memLp_right i).coeFn_toLp.trans
    ((h.coeFn_coord i).mono fun ω hω ↦ by simp only [hω])

/-- The truncation of `L^q(μ; X⋆)` for the exchanged system is the transpose of the truncation of
`Lᵖ(μ; X)`. -/
theorem bochnerDualMap_truncation (t : Finset ι) (g : Lp (StrongDual 𝕜 X) q μ) (f : Lp X p μ) :
    bochnerDualMap 𝕜 X μ p q
        ((h.conj_symm q).truncation (StrongDual 𝕜 X) t g : Lp (StrongDual 𝕜 X) q μ) f =
      bochnerDualMap 𝕜 X μ p q g (h.truncation X t f : Lp X p μ) := by
  simpa only [← subtypeL_comp_truncation, comp_apply, Submodule.subtypeL_apply] using
    bochnerDualMap_finiteCoordinateOperator (fun i : t ↦ h.coeFn_toLp_conj_symm (q := q) i)
      (fun i : t ↦ h.coeFn_coord_conj_symm (q := q) i) g f

/-- **Truncations in duality have equal norms.** The truncation of `L^q(μ; X⋆)` for the exchanged
system has the norm of the truncation of `Lᵖ(μ; X)`. If one of the exponents is one, the measure is
assumed semifinite. -/
theorem norm_truncation_conj_symm (t : Finset ι)
    (hp : p ≠ 1 ∨ ∀ s, MeasurableSet s → μ s ≠ 0 → ∃ t ⊆ s, MeasurableSet t ∧ μ t ≠ 0 ∧ μ t < ∞)
    (hp' : p ≠ ∞ ∨ ∀ s, MeasurableSet s → μ s ≠ 0 → ∃ t ⊆ s, MeasurableSet t ∧ μ t ≠ 0 ∧ μ t < ∞) :
    ‖(h.conj_symm q).truncation (StrongDual 𝕜 X) t‖ = ‖h.truncation X t‖ := by
  rw [norm_truncation, norm_truncation]
  exact norm_finiteCoordinateOperator_eq_of_ae_eq_conj hp hp'
    (fun i : t ↦ h.coeFn_toLp_conj_symm (q := q) i) fun i : t ↦ h.coeFn_coord_conj_symm (q := q) i

/-- If arbitrarily large truncations of `Lᵖ(μ; X)` have norm at most `K`, then the pairing with the
span in `Lᵖ(μ; X)` determines the norm of `G` in the span of the conjugated tests up to the
factor `K`. If `p = 1`, the measure is assumed semifinite. -/
theorem norm_le_mul_norm_dualMap
    (hμ : p ≠ 1 ∨ ∀ s, MeasurableSet s → μ s ≠ 0 → ∃ t ⊆ s, MeasurableSet t ∧ μ t ≠ 0 ∧ μ t < ∞)
    {K : ℝ} (hK : ∃ᶠ t in atTop, ‖h.truncation X t‖ ≤ K)
    (G : firstChaos (h.conj_symm q).coord (StrongDual 𝕜 X)) :
    ‖G‖ ≤ K * ‖firstChaos.dualMap X h.coord (h.conj_symm q).coord G‖ :=
  h.norm_le_mul_norm_dualMap_of_norm_sum_dualTerm_le
    (hK.mono fun t ht φ ↦ (h.norm_sum_dualTerm_le t hμ φ).trans (by gcongr)) G

/-- The inverse of the isomorphism with the dual has every bound of arbitrarily large truncations as
a bound. If `p = 1`, the measure is assumed semifinite. -/
theorem norm_dualEquiv_symm_apply_le
    (hs : ∀ φ : StrongDual 𝕜 (firstChaos h.coord X), Summable fun i ↦ h.dualTerm q i φ)
    (hμ : p ≠ 1 ∨ ∀ s, MeasurableSet s → μ s ≠ 0 → ∃ t ⊆ s, MeasurableSet t ∧ μ t ≠ 0 ∧ μ t < ∞)
    {K : ℝ} (hK : ∃ᶠ t in atTop, ‖h.truncation X t‖ ≤ K)
    (φ : StrongDual 𝕜 (firstChaos h.coord X)) : ‖(h.dualEquiv hs).symm φ‖ ≤ K * ‖φ‖ := by
  simpa only [dualMap_dualEquiv_symm] using
    h.norm_le_mul_norm_dualMap hμ hK ((h.dualEquiv hs).symm φ)

/-! ### Finitely many coordinates -/

/-- **Lower bound for the norming constant.** If the pairing with the span in `Lᵖ(μ; X)` determines
norms in the span of the conjugated tests up to a factor `K`, then the norm of a truncation of
`Lᵖ(μ; X)` is at most `K` times the norm of its restriction to the span. -/
theorem norm_truncation_le_mul_of_forall_norm_le (t : Finset ι) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ G : firstChaos (h.conj_symm q).coord (StrongDual 𝕜 X),
      ‖G‖ ≤ K * ‖firstChaos.dualMap X h.coord (h.conj_symm q).coord G‖) :
    ‖h.truncation X t‖ ≤ K * ‖(h.truncation X t).comp (firstChaos h.coord X).subtypeL‖ := by
  refine opNorm_le_bound _ (by positivity) fun f ↦ ?_
  -- Let `ψ` norm the truncation of `f`. The functional `ψ ∘ P_t` is represented by a finite sum.
  obtain ⟨ψ, hψ, hψf⟩ := exists_dual_vector'' 𝕜 (h.truncation X t f)
  have hG : firstChaos.dualMap X h.coord (h.conj_symm q).coord (∑ i ∈ t, h.dualTerm q i ψ) =
      ψ.comp ((h.truncation X t).comp (firstChaos h.coord X).subtypeL) := by
    refine ContinuousLinearMap.ext fun F ↦ ?_
    rw [firstChaos.dualMap_apply_eq_bochnerDualMap, h.bochnerDualMap_sum_dualTerm, comp_apply,
      comp_apply, Submodule.subtypeL_apply]
  have hGn : ‖∑ i ∈ t, h.dualTerm q i ψ‖ ≤
      K * ‖(h.truncation X t).comp (firstChaos h.coord X).subtypeL‖ := by
    refine (hK _).trans ?_
    rw [hG]
    gcongr
    exact (opNorm_comp_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hψ)
  calc ‖h.truncation X t f‖ = ‖ψ (h.truncation X t f)‖ := by rw [hψf]; simp
    _ = ‖bochnerDualMap 𝕜 X μ p q (∑ i ∈ t, h.dualTerm q i ψ :
          firstChaos (h.conj_symm q).coord (StrongDual 𝕜 X)) f‖ := by
        rw [h.bochnerDualMap_sum_dualTerm]
    _ ≤ ‖∑ i ∈ t, h.dualTerm q i ψ‖ * ‖f‖ := le_of_opNorm_le _ (norm_bochnerDualMap_apply_le _) f
    _ ≤ _ := by gcongr

/-- For finitely many coordinates, the norm of the projection `f ↦ ∑ i, a i ⊗ ∫ conj (b i) f` of
`Lᵖ(μ; X)` is the least nonnegative constant `K` with `‖G‖ ≤ K ‖⟨G, ·⟩‖` for all `G` in the span of
the conjugated tests, where the pairing `⟨G, ·⟩` is a functional on the span in `Lᵖ(μ; X)`. If
`p = 1`, the measure is assumed semifinite. -/
theorem isLeast_norm_truncation_univ [Fintype ι]
    (hμ : p ≠ 1 ∨ ∀ s, MeasurableSet s → μ s ≠ 0 → ∃ t ⊆ s, MeasurableSet t ∧ μ t ≠ 0 ∧ μ t < ∞) :
    IsLeast {K : ℝ | 0 ≤ K ∧ ∀ G : firstChaos (h.conj_symm q).coord (StrongDual 𝕜 X),
      ‖G‖ ≤ K * ‖firstChaos.dualMap X h.coord (h.conj_symm q).coord G‖}
      ‖h.truncation X Finset.univ‖ := by
  classical
  refine ⟨⟨norm_nonneg (h.truncation X Finset.univ),
      h.norm_le_mul_norm_dualMap hμ (by simp [OrderTop.atTop_eq])⟩,
    fun K hK ↦ (h.norm_truncation_le_mul_of_forall_norm_le Finset.univ hK.1 hK.2).trans
      (mul_le_of_le_one_right hK.1 ?_)⟩
  have hid : (h.truncation X Finset.univ).comp (firstChaos h.coord X).subtypeL =
      .id 𝕜 (firstChaos h.coord X) := by
    refine firstChaos.continuousLinearMap_ext fun i x ↦ ?_
    simp
  rw [hid]
  exact norm_id_le

/-- **Duality for finitely many coordinates.** For a finite biorthogonal system, integration
identifies the span of the conjugated tests in `L^q(μ; X⋆)` with the dual of the span of the
coordinates in `Lᵖ(μ; X)`. The isomorphism `J` is a contraction, and the least nonnegative constant
`K` with `‖G‖ ≤ K ‖J G‖` is the norm of the projection `f ↦ ∑ i, a i ⊗ ∫ conj (b i) f` of
`Lᵖ(μ; X)`. If `p = 1`, the measure is assumed semifinite. -/
theorem exists_continuousLinearEquiv_dual_firstChaos [Fintype ι]
    (hμ : p ≠ 1 ∨ ∀ s, MeasurableSet s → μ s ≠ 0 → ∃ t ⊆ s, MeasurableSet t ∧ μ t ≠ 0 ∧ μ t < ∞) :
    ∃ J : firstChaos (h.conj_symm q).coord (StrongDual 𝕜 X) ≃L[𝕜]
        StrongDual 𝕜 (firstChaos h.coord X),
      (∀ G F, J G F = ∫ ω, (G : Lp (StrongDual 𝕜 X) q μ) ω ((F : Lp X p μ) ω) ∂μ) ∧
      (∀ G, ‖J G‖ ≤ ‖G‖) ∧
      IsLeast {K : ℝ | 0 ≤ K ∧ ∀ G, ‖G‖ ≤ K * ‖J G‖} ‖h.truncation X Finset.univ‖ := by
  refine ⟨h.dualEquiv fun _ ↦ .of_finite, ?_⟩
  simp only [dualEquiv_apply]
  exact ⟨firstChaos.dualMap_apply _ _, firstChaos.norm_dualMap_apply_le _ _,
    h.isLeast_norm_truncation_univ hμ⟩

/-! ### Spaces without copies of `c₀` -/

/-- **Convergence of the coefficient series.** Let `1 < p`, let the truncations of `Lᵖ(μ; X)` be
uniformly bounded, and suppose that `X⋆` contains no copy of `c₀`. Then the coefficient series of
every functional on the span of the coordinates converges unconditionally in `L^q(μ; X⋆)`. -/
theorem summable_dualTerm_of_forall_not_antilipschitzWith (hp : p ≠ 1) {K : ℝ}
    (hK : ∀ t, ‖h.truncation X t‖ ≤ K)
    (hX : ∀ (T : C₀(ℕ, 𝕜) →L[𝕜] StrongDual 𝕜 X) (B : ℝ≥0), ¬AntilipschitzWith B T)
    (φ : StrongDual 𝕜 (firstChaos h.coord X)) : Summable fun i ↦ h.dualTerm q i φ := by
  have hp1 : 1 < p := (Fact.out : 1 ≤ p).lt_of_ne' hp
  have hq : q ≠ ∞ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt q p).2 hp1).ne
  refine summable_of_forall_not_antilipschitzWith (𝕜 := 𝕜) (fun T B hT ↦ ?_)
    ⟨K * ‖φ‖, fun t ↦ (h.norm_sum_dualTerm_le t (.inl hp) φ).trans (by gcongr; exact hK t)⟩
  exact Probability.forall_not_antilipschitzWith_Lp_of_forall_not_antilipschitzWith hq hX
    ((firstChaos (h.conj_symm q).coord (StrongDual 𝕜 X)).subtypeL.comp T) (B * 1)
      ((firstChaos (h.conj_symm q).coord
        (StrongDual 𝕜 X)).subtypeₗᵢ.isometry.antilipschitzWith.comp hT)

end BiorthogonalAt

end TauCeti

/-! ### Independent coordinates with a unit law -/

namespace ProbabilityTheory.iIndepFun

open TauCeti

variable {Ω ι 𝕜 X : Type*} [MeasurableSpace Ω] [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedSpace 𝕜 X] [CompleteSpace X]
  {μ : Measure Ω} {ν : Measure 𝕜} [IsProbabilityMeasure ν] {ξ : ι → Ω → 𝕜}
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [q.HolderConjugate p]

/-- For independent coordinates with a common unit law and `1 < p`, uniformly bounded truncations of
`Lᵖ(μ; X)` make the coefficient series of every functional on the span converge unconditionally in
`L^q(μ; X⋆)`. -/
theorem summable_dualTerm (hi : iIndepFun ξ μ) (hν : ν.IsUnitLaw) (hξ : ∀ i, HasLaw (ξ i) ν μ)
    (hp : p ≠ 1) {K : ℝ}
    (hK : ∀ t, ‖(hν.biorthogonalAt_self (fun _ _ hij ↦ hi.indepFun hij) hξ p).truncation X t‖ ≤ K)
    (φ : StrongDual 𝕜
      (firstChaos (hν.biorthogonalAt_self (fun _ _ hij ↦ hi.indepFun hij) hξ p).coord X)) :
    Summable fun i ↦
      (hν.biorthogonalAt_self (fun _ _ hij ↦ hi.indepFun hij) hξ p).dualTerm q i φ := by
  cases finite_or_infinite ι
  · exact .of_finite
  have := hi.isProbabilityMeasure
  have h : BiorthogonalAt ξ ξ p μ := hν.biorthogonalAt_self (fun _ _ hij ↦ hi.indepFun hij) hξ p
  have hm : Measurable (conj : 𝕜 → 𝕜) := RCLike.continuous_conj.measurable
  have hconj : HasLaw (conj : 𝕜 → 𝕜) ν ν := ⟨hm.aemeasurable, hν.map_star_eq⟩
  exact h.summable_dualTerm_of_forall_not_antilipschitzWith hp hK
    (hν.forall_not_antilipschitzWith_of_norm_truncation_le (p := q)
      (hi.comp (fun _ ↦ conj) fun _ ↦ hm) (fun i ↦ hconj.comp (hξ i)) fun t ↦
        (h.norm_truncation_conj_symm t (.inl hp) (.inr fun s hs h0 ↦
          ⟨s, subset_rfl, hs, h0, measure_lt_top μ s⟩)).trans_le (hK t)) φ

/-- **The dual of the span of random sums.** Let `ξ i`, `i ∈ ι`, be independent coordinates with a
common unit law, such as real signs or uniform complex phases, over an arbitrary index set, and let
`1 < p`. If the truncations `f ↦ ∑ i ∈ t, ξ i ⊗ ∫ conj (ξ i) f` of `Lᵖ(μ; X)` to finite sets `t`
have norm at most `K`, then integration identifies the closed span of the sums
`∑ i, conj (ξ i) ⊗ φ i` in `L^q(μ; X⋆)` with the dual of the closed span of the sums
`∑ i, ξ i ⊗ x i` in `Lᵖ(μ; X)`. The isomorphism is a contraction, and its inverse has norm at most
`K`. -/
theorem exists_continuousLinearEquiv_dual_firstChaos (hi : iIndepFun ξ μ) (hν : ν.IsUnitLaw)
    (hξ : ∀ i, HasLaw (ξ i) ν μ) (hp : p ≠ 1) {K : ℝ}
    (hK : ∀ t, ‖(hν.biorthogonalAt_self (fun _ _ hij ↦ hi.indepFun hij) hξ p).truncation X t‖ ≤ K) :
    ∃ J : firstChaos ((hν.biorthogonalAt_self (fun _ _ hij ↦ hi.indepFun hij) hξ p).conj_symm
          q).coord (StrongDual 𝕜 X) ≃L[𝕜]
        StrongDual 𝕜
          (firstChaos (hν.biorthogonalAt_self (fun _ _ hij ↦ hi.indepFun hij) hξ p).coord X),
      (∀ G F, J G F = ∫ ω, (G : Lp (StrongDual 𝕜 X) q μ) ω ((F : Lp X p μ) ω) ∂μ) ∧
      (∀ G, ‖J G‖ ≤ ‖G‖) ∧
      ∀ G, ‖G‖ ≤ K * ‖J G‖ := by
  have h : BiorthogonalAt ξ ξ p μ := hν.biorthogonalAt_self (fun _ _ hij ↦ hi.indepFun hij) hξ p
  refine ⟨h.dualEquiv fun φ ↦ hi.summable_dualTerm hν hξ hp hK φ, ?_⟩
  simp only [BiorthogonalAt.dualEquiv_apply]
  exact ⟨firstChaos.dualMap_apply _ _, firstChaos.norm_dualMap_apply_le _ _,
    h.norm_le_mul_norm_dualMap (.inl hp) (.of_forall hK)⟩

end ProbabilityTheory.iIndepFun
