/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.ClosedRange
public import TauCeti.Analysis.Fredholm.ContinuousFamily
public import TauCeti.Analysis.Normed.Operator.Compact.RieszTheory

import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Topology.Algebra.Module.Equiv.Prod
import TauCeti.Analysis.Normed.Operator.Basic
import TauCeti.Analysis.Normed.Operator.ClosedRange
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank

/-!
# Compact perturbations of Fredholm operators and Atkinson's theorem

A continuous linear map between Banach spaces is Fredholm exactly when it is invertible modulo
compact operators (Atkinson's theorem). Consequently a compact perturbation of a Fredholm operator
is Fredholm, with the same index. This is the last of the three classical stability statements
for the Fredholm index, after finite-rank perturbations (`TauCeti.Analysis.Fredholm.FiniteRank`)
and small perturbations (`TauCeti.Analysis.Fredholm.SmallPerturbation`). The parametrix form is
the one used for elliptic operators, whose parametrices invert them modulo compact remainders.

The starting point is the Riesz--Schauder theory of
`TauCeti.Analysis.Normed.Operator.Compact.RieszTheory`: for a compact operator `K` the kernel of
`1 - K` is finite dimensional and its cokernel is finite dimensional, so `1 - K` is Fredholm.

The two sides of a parametrix `S` of `T` are used separately. If `S ∘ T - 1` is compact, the
identity `x = S (T x) - (S ∘ T - 1) x` is an estimate `‖x‖ ≤ ‖S‖ ‖T x‖ + ‖K x‖` with compact
error, so `T` has finite-dimensional kernel. The same identity makes a bounded sequence with
convergent `T`-images converge along a subsequence, so `T` has closed range, with no completeness
assumption. If `T ∘ S - 1` is compact, the range of `T` contains the range of the Fredholm operator
`T ∘ S`, so it has finite codimension. Conversely, a continuous quasi-inverse of a Fredholm
operator inverts it modulo finite-rank, hence compact, operators. A parametrix of `T` is also a
parametrix of `T + C` for `C` compact, which gives the perturbation statement.

The index statement is then a connectedness argument rather than a new computation: the family
`c ↦ T + c • C` is a continuous family of Fredholm operators over the preconnected parameter space
`𝕜`, so the local constancy of the index proved in `TauCeti.Analysis.Fredholm.ContinuousFamily`
forces the values at `c = 0` and `c = 1` to agree. Additivity of the index under composition
then shows that a parametrix of `T` has index `-index T`.

## Main declarations

* `TauCeti.isFredholm_one_sub` and `TauCeti.isFredholm_one_add`: `1 - K` and `1 + K` are Fredholm
  for `K` compact.
* `ContinuousLinearMap.finiteDimensional_ker_of_isCompactOperator_comp_sub_one` and
  `ContinuousLinearMap.isClosed_range_of_isCompactOperator_comp_sub_one`: an operator with a
  left parametrix modulo compact operators has finite-dimensional kernel and closed range.
* `ContinuousLinearMap.cofg_range_of_isCompactOperator_comp_sub_one`: an operator with a right
  parametrix modulo compact operators has finite-codimensional range.
* `ContinuousLinearMap.exists_isCompactOperator_comp_sub_one_of_comp_eq_one_add_add` and
  `ContinuousLinearMap.cofg_range_of_comp_eq_one_add_add`: an operator that a right parametrix
  inverts only up to a compact operator plus an operator of norm less than one has a right
  parametrix modulo compact operators, hence finite-codimensional range, as for parametrices
  spliced from inverses of approximate models; likewise on the left
  (`ContinuousLinearMap.exists_isCompactOperator_comp_sub_one_of_comp_eq_one_add_add_left`,
  `ContinuousLinearMap.finiteDimensional_ker_of_comp_eq_one_add_add`), and an operator with both
  is Fredholm (`ContinuousLinearMap.IsFredholm.of_comp_eq_one_add_add`).
* `ContinuousLinearMap.IsFredholm.of_isCompactOperator_comp_sub_one`,
  `ContinuousLinearMap.IsFredholm.exists_isCompactOperator_comp_sub_one` and
  `TauCeti.isFredholm_iff_exists_isCompactOperator_comp_sub_one`: Atkinson's theorem.
* `ContinuousLinearMap.IsFredholm.add_of_isCompactOperator`,
  `ContinuousLinearMap.IsFredholm.of_isCompactOperator_sub`: a compact perturbation of a Fredholm
  operator is Fredholm.
* `ContinuousLinearMap.IsInvertible.isInvertible_add_of_isCompactOperator_of_injective`: an
  injective compact perturbation of an invertible operator between Banach spaces is invertible.
* `ContinuousLinearMap.index_add_of_isCompactOperator`: a compact perturbation leaves the
  index unchanged.
* `ContinuousLinearMap.index_one_sub_eq_zero` and
  `ContinuousLinearMap.index_one_add_eq_zero`: `1 - K` and `1 + K` have index `0` for `K`
  compact.
* `ContinuousLinearMap.index_eq_neg_of_isCompactOperator_comp_sub_one`: a parametrix modulo
  compact operators has the opposite index.
* `ContinuousLinearMap.IsFredholm.exists_isInvertible_hasFiniteRange_sub_of_index_eq_zero` and
  `ContinuousLinearMap.IsFredholm.exists_isInvertible_sub_isCompactOperator_of_index_eq_zero`: an
  index-zero Fredholm operator has an invertible finite-rank, hence compact, perturbation.
* `ContinuousLinearMap.IsFredholm.joinedIn_of_isCompactOperator_sub`: an affine compact
  perturbation stays in the Fredholm locus.

The finite-defect completion and affine path are adapted from
[AtiyahSinger/Analysis/FredholmPaths.lean][fredholm-paths] in Lean-Atiyah-Singer.
They are supplementary analytic steps for the Fredholm path argument of Lawson--Michelsohn,
*Spin Geometry*, III §7, Lemmas 7.6--7.7, p. 203.

## References

* F. V. Atkinson, *The normal solubility of linear equations in normed spaces*, Mat. Sbornik
  N.S. 28 (70) (1951), 3--14.
* J. B. Conway, *A Course in Functional Analysis*, Chapter XI.
* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, Appendix A.1, whose
  conventions for Fredholm operators are followed here.
* H. B. Lawson, Jr., and M.-L. Michelsohn, *Spin Geometry*, Princeton Mathematical Series 38,
  Princeton University Press, 1989, Chapter III, §7, Lemmas 7.6--7.7, p. 203,
  [DOI](https://doi.org/10.1515/9781400883912).

[fredholm-paths]: https://github.com/alpha-squared-labs/Lean-Atiyah-Singer/blob/09fc7bab3f9ff606901bde4b5a5580470da63a70/AtiyahSinger/Analysis/FredholmPaths.lean
-/

public section

namespace TauCeti

open Module

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜] [CompleteSpace 𝕜]
variable [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
variable [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]

/-- **Riesz--Schauder**: a compact perturbation of the identity is a Fredholm operator. -/
theorem isFredholm_one_sub {K : E →L[𝕜] E} (hK : IsCompactOperator K) :
    ContinuousLinearMap.IsFredholm (1 - K : E →L[𝕜] E) :=
  ContinuousLinearMap.IsFredholm.of_finite_ker_coker _
    hK.finiteDimensional_ker_one_sub
    (IsCompactOperator.finiteDimensional_quotient_range_one_sub hK)

/-- **Riesz--Schauder**, in the form in which compact perturbations of the identity arise below. -/
theorem isFredholm_one_add {K : E →L[𝕜] E} (hK : IsCompactOperator K) :
    ContinuousLinearMap.IsFredholm (1 + K : E →L[𝕜] E) := by
  have hneg : IsCompactOperator (-K : E →L[𝕜] E) := by
    simpa only [FunLike.coe_neg] using hK.neg
  have hrw : (1 + K : E →L[𝕜] E) = 1 - (-K) := by abel
  rw [hrw]
  exact isFredholm_one_sub hneg

variable {T C : E →L[𝕜] F} {S : F →L[𝕜] E}

omit [IsRCLikeNormedField 𝕜] [CompleteSpace E] [CompleteSpace F] in
/-- An operator with a left parametrix modulo compact operators has finite-dimensional kernel:
if `S ∘ T - 1` is compact then `ker T` is finite dimensional. No completeness of `E` or `F` is
needed. -/
theorem _root_.ContinuousLinearMap.finiteDimensional_ker_of_isCompactOperator_comp_sub_one
    (T : E →L[𝕜] F) {S : F →L[𝕜] E} (hST : IsCompactOperator (S.comp T - 1 : E →L[𝕜] E)) :
    FiniteDimensional 𝕜 T.ker :=
  T.finiteDimensional_ker_of_compact_estimate hST
    (T.norm_le_opNorm_mul_norm_add_norm_comp_sub_one S)

omit [IsRCLikeNormedField 𝕜] [CompleteSpace 𝕜] [CompleteSpace E] [CompleteSpace F] in
/-- An operator with a left parametrix modulo compact operators has closed range: if `S ∘ T - 1`
is compact then `range T` is closed. No completeness of `E`, `F` or the scalar field is needed. -/
theorem _root_.ContinuousLinearMap.isClosed_range_of_isCompactOperator_comp_sub_one
    (T : E →L[𝕜] F) {S : F →L[𝕜] E} (hST : IsCompactOperator (S.comp T - 1 : E →L[𝕜] E)) :
    IsClosed (T.range : Set F) :=
  T.isClosed_range_of_exists_subseq_tendsto fun {_ v y} hv hTv ↦ by
    -- `v = S (T v) - (S ∘ T - 1) v`, and both terms converge along a subsequence.
    obtain ⟨z, ψ, hψ, hz⟩ := hST.exists_subseq_tendsto hv
    refine ⟨S y - z, ψ, hψ, ?_⟩
    simpa using ((S.continuous.tendsto y).comp (hTv.comp hψ.tendsto_atTop)).sub hz

omit [CompleteSpace E] in
/-- An operator with a right parametrix modulo compact operators has finite-codimensional range:
if `T ∘ S - 1` is compact then `F ⧸ range T` is finite dimensional. Between Banach spaces the
range is then closed by `ContinuousLinearMap.isClosed_range_of_finite_coker`. -/
theorem _root_.ContinuousLinearMap.cofg_range_of_isCompactOperator_comp_sub_one
    (T : E →L[𝕜] F) {S : F →L[𝕜] E} (hTS : IsCompactOperator (T.comp S - 1 : F →L[𝕜] F)) :
    T.range.CoFG := by
  have hrw : T.comp S = 1 + (T.comp S - 1) := by abel
  have hfred := isFredholm_one_add hTS
  rw [← hrw] at hfred
  -- The range of `T` contains the range of the Fredholm operator `T ∘ S`.
  have hrange : (T.comp S).range ≤ T.range := by
    rintro y ⟨z, rfl⟩
    exact ⟨S z, rfl⟩
  exact hfred.finite_coker.of_le hrange

omit [IsRCLikeNormedField 𝕜] [CompleteSpace 𝕜] [CompleteSpace E] in
/-- A right parametrix modulo a compact operator and an operator of norm less than one yields a
right parametrix modulo compact operators: if `T ∘ S = 1 + K + R` with `K` compact and `‖R‖ < 1`,
then `S (1 + R)⁻¹` is a right parametrix of `T` modulo the compact operator `K (1 + R)⁻¹`. -/
theorem _root_.ContinuousLinearMap.exists_isCompactOperator_comp_sub_one_of_comp_eq_one_add_add
    (T : E →L[𝕜] F) {S : F →L[𝕜] E} {K R : F →L[𝕜] F} (hTS : T.comp S = 1 + K + R)
    (hK : IsCompactOperator K) (hR : ‖R‖ < 1) :
    ∃ S' : F →L[𝕜] E, IsCompactOperator (T.comp S' - 1 : F →L[𝕜] F) := by
  set U : (F →L[𝕜] F)ˣ := Units.oneSub (-R) (by rwa [norm_neg])
  set Uinv : F →L[𝕜] F := ↑U⁻¹
  have hU : (1 + R).comp Uinv = 1 := by
    rw [← ContinuousLinearMap.mul_def, ← sub_neg_eq_add,
      ← Units.val_oneSub (-R) (by rwa [norm_neg]), Units.mul_inv]
  refine ⟨S.comp Uinv, ?_⟩
  rw [← ContinuousLinearMap.comp_assoc, hTS, add_right_comm, ContinuousLinearMap.add_comp, hU,
    add_sub_cancel_left]
  exact hK.comp_clm _

omit [CompleteSpace E] in
/-- An operator with a right parametrix modulo a compact operator and an operator of norm less than
one has finite-codimensional range: if `T ∘ S = 1 + K + R` with `K` compact and `‖R‖ < 1`, then
`T` has a right parametrix modulo compact operators
(`ContinuousLinearMap.exists_isCompactOperator_comp_sub_one_of_comp_eq_one_add_add`). -/
theorem _root_.ContinuousLinearMap.cofg_range_of_comp_eq_one_add_add (T : E →L[𝕜] F)
    {S : F →L[𝕜] E} {K R : F →L[𝕜] F} (hTS : T.comp S = 1 + K + R) (hK : IsCompactOperator K)
    (hR : ‖R‖ < 1) : T.range.CoFG :=
  have ⟨_, hS'⟩ := T.exists_isCompactOperator_comp_sub_one_of_comp_eq_one_add_add hTS hK hR
  T.cofg_range_of_isCompactOperator_comp_sub_one hS'

omit [IsRCLikeNormedField 𝕜] [CompleteSpace 𝕜] [CompleteSpace F] in
/-- A left parametrix modulo a compact operator and an operator of norm less than one yields a
left parametrix modulo compact operators: if `S ∘ T = 1 + K + R` with `K` compact and `‖R‖ < 1`,
then `(1 + R)⁻¹ S` is a left parametrix of `T` modulo the compact operator `(1 + R)⁻¹ K`. -/
theorem _root_.ContinuousLinearMap.exists_isCompactOperator_comp_sub_one_of_comp_eq_one_add_add_left
    (T : E →L[𝕜] F) {S : F →L[𝕜] E} {K R : E →L[𝕜] E} (hST : S.comp T = 1 + K + R)
    (hK : IsCompactOperator K) (hR : ‖R‖ < 1) :
    ∃ S' : F →L[𝕜] E, IsCompactOperator (S'.comp T - 1 : E →L[𝕜] E) := by
  set U : (E →L[𝕜] E)ˣ := Units.oneSub (-R) (by rwa [norm_neg])
  set Uinv : E →L[𝕜] E := ↑U⁻¹
  have hU : Uinv.comp (1 + R) = 1 := by
    rw [← ContinuousLinearMap.mul_def, ← sub_neg_eq_add,
      ← Units.val_oneSub (-R) (by rwa [norm_neg]), Units.inv_mul]
  refine ⟨Uinv.comp S, ?_⟩
  rw [ContinuousLinearMap.comp_assoc, hST, add_right_comm, ContinuousLinearMap.comp_add, hU,
    add_sub_cancel_left]
  exact hK.clm_comp _

omit [IsRCLikeNormedField 𝕜] [CompleteSpace F] in
/-- An operator with a left parametrix modulo a compact operator and an operator of norm less than
one has finite-dimensional kernel: if `S ∘ T = 1 + K + R` with `K` compact and `‖R‖ < 1`, then `T`
has a left parametrix modulo compact operators
(`ContinuousLinearMap.exists_isCompactOperator_comp_sub_one_of_comp_eq_one_add_add_left`). -/
theorem _root_.ContinuousLinearMap.finiteDimensional_ker_of_comp_eq_one_add_add (T : E →L[𝕜] F)
    {S : F →L[𝕜] E} {K R : E →L[𝕜] E} (hST : S.comp T = 1 + K + R) (hK : IsCompactOperator K)
    (hR : ‖R‖ < 1) : FiniteDimensional 𝕜 T.ker :=
  have ⟨_, hS'⟩ := T.exists_isCompactOperator_comp_sub_one_of_comp_eq_one_add_add_left hST hK hR
  T.finiteDimensional_ker_of_isCompactOperator_comp_sub_one hS'

/-- **Atkinson's theorem**, parametrix direction: an operator between Banach spaces with a
two-sided parametrix modulo compact operators is Fredholm. -/
theorem _root_.ContinuousLinearMap.IsFredholm.of_isCompactOperator_comp_sub_one
    (hST : IsCompactOperator (S.comp T - 1 : E →L[𝕜] E))
    (hTS : IsCompactOperator (T.comp S - 1 : F →L[𝕜] F)) :
    ContinuousLinearMap.IsFredholm T :=
  ContinuousLinearMap.IsFredholm.of_finite_ker_coker T
    (T.finiteDimensional_ker_of_isCompactOperator_comp_sub_one hST)
    (T.cofg_range_of_isCompactOperator_comp_sub_one hTS)

/-- **Atkinson's theorem up to small errors**: an operator between Banach spaces that an operator
`S` inverts on both sides up to a compact operator plus an operator of norm less than one is
Fredholm: if `S ∘ T = 1 + K + R` and `T ∘ S = 1 + K' + R'` with `K`, `K'` compact and
`‖R‖, ‖R'‖ < 1`. This is the form taken by parametrices spliced from inverses of models that
approximate `T` only up to a small error. -/
theorem _root_.ContinuousLinearMap.IsFredholm.of_comp_eq_one_add_add {K R : E →L[𝕜] E}
    {K' R' : F →L[𝕜] F} (hST : S.comp T = 1 + K + R) (hK : IsCompactOperator K) (hR : ‖R‖ < 1)
    (hTS : T.comp S = 1 + K' + R') (hK' : IsCompactOperator K') (hR' : ‖R'‖ < 1) :
    ContinuousLinearMap.IsFredholm T :=
  ContinuousLinearMap.IsFredholm.of_finite_ker_coker T
    (T.finiteDimensional_ker_of_comp_eq_one_add_add hST hK hR)
    (T.cofg_range_of_comp_eq_one_add_add hTS hK' hR')

/-- A Fredholm operator has a two-sided parametrix modulo compact operators: any continuous
quasi-inverse, which inverts it modulo operators of finite rank, will do. -/
theorem _root_.ContinuousLinearMap.IsFredholm.exists_isCompactOperator_comp_sub_one
    {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [LocallyCompactSpace 𝕜]
    [TopologicalSpace E] [AddCommGroup E] [Module 𝕜 E] [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E]
    [TopologicalSpace F] [AddCommGroup F] [Module 𝕜 F] [IsTopologicalAddGroup F]
    [ContinuousSMul 𝕜 F]
    {T : E →L[𝕜] F} (hT : ContinuousLinearMap.IsFredholm T) :
    ∃ S : F →L[𝕜] E, IsCompactOperator (S.comp T - 1 : E →L[𝕜] E) ∧
      IsCompactOperator (T.comp S - 1 : F →L[𝕜] F) := by
  have : CompleteSpace 𝕜 :=
    IsLeftUniformAddGroup.completeSpace_of_weaklyLocallyCompactSpace 𝕜
  obtain ⟨pkg⟩ := hT.nonempty_fredholmPackage
  have hS := pkg.isQuasiInverse
  refine ⟨pkg.quasiInverse, ?_, ?_⟩ <;> apply LinearMap.HasFiniteRange.isCompactOperator
  · simpa only [ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.toLinearMap_comp,
      ContinuousLinearMap.toLinearMap_one, Module.End.one_eq_id] using
      LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange.mp hS.1
  · simpa only [ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.toLinearMap_comp,
      ContinuousLinearMap.toLinearMap_one, Module.End.one_eq_id] using
      LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange.mp hS.2

/-- **Atkinson's theorem**: an operator between Banach spaces is Fredholm if and only if it is
invertible modulo compact operators. -/
theorem isFredholm_iff_exists_isCompactOperator_comp_sub_one :
    ContinuousLinearMap.IsFredholm T ↔ ∃ S : F →L[𝕜] E,
      IsCompactOperator (S.comp T - 1 : E →L[𝕜] E) ∧
        IsCompactOperator (T.comp S - 1 : F →L[𝕜] F) :=
  let := IsRCLikeNormedField.rclike 𝕜
  ⟨fun hT ↦ hT.exists_isCompactOperator_comp_sub_one,
    fun ⟨_, hST, hTS⟩ ↦ .of_isCompactOperator_comp_sub_one hST hTS⟩

/-- A compact perturbation of a Fredholm operator between Banach spaces is Fredholm: a
parametrix of `T` modulo compact operators is also one of `T + C`. -/
theorem _root_.ContinuousLinearMap.IsFredholm.add_of_isCompactOperator
    (hT : ContinuousLinearMap.IsFredholm T) (hC : IsCompactOperator C) :
    ContinuousLinearMap.IsFredholm (T + C) := by
  let := IsRCLikeNormedField.rclike 𝕜
  obtain ⟨S, hST, hTS⟩ := hT.exists_isCompactOperator_comp_sub_one
  refine .of_isCompactOperator_comp_sub_one (S := S) ?_ ?_
  · have hrw : S.comp (T + C) - 1 = (S.comp T - 1) + S.comp C := by
      rw [ContinuousLinearMap.comp_add]
      abel
    rw [hrw, FunLike.coe_add]
    exact hST.add (hC.clm_comp S)
  · have hrw : (T + C).comp S - 1 = (T.comp S - 1) + C.comp S := by
      rw [ContinuousLinearMap.add_comp]
      abel
    rw [hrw, FunLike.coe_add]
    exact hTS.add (hC.comp_clm S)

/-- An operator differing by a compact operator from a Fredholm operator between Banach spaces is
Fredholm: `C = T + (C - T)` (`ContinuousLinearMap.IsFredholm.add_of_isCompactOperator`). -/
theorem _root_.ContinuousLinearMap.IsFredholm.of_isCompactOperator_sub
    (hT : ContinuousLinearMap.IsFredholm T) (hC : IsCompactOperator ⇑(C - T)) :
    ContinuousLinearMap.IsFredholm C := by
  simpa using hT.add_of_isCompactOperator hC

/-- A compact perturbation leaves the Fredholm index unchanged.

The scalar family `c ↦ T + c • C` is a continuous family of Fredholm operators over the
preconnected parameter space `𝕜`, so its index is constant; comparing `c = 0` with `c = 1` gives
the claim. -/
theorem _root_.ContinuousLinearMap.index_add_of_isCompactOperator
    (hT : ContinuousLinearMap.IsFredholm T)
    (hC : IsCompactOperator C) : ContinuousLinearMap.index (T + C) = ContinuousLinearMap.index T :=
      by
  let _i := IsRCLikeNormedField.rclike 𝕜
  have hpre : PreconnectedSpace 𝕜 :=
    ⟨(convex_univ : Convex ℝ (Set.univ : Set 𝕜)).isPreconnected⟩
  have hcont : Continuous fun c : 𝕜 => T + c • C := by fun_prop
  have hfred : ∀ c : 𝕜, ContinuousLinearMap.IsFredholm (T + c • C) := fun c =>
    hT.add_of_isCompactOperator (by simpa using hC.smul c)
  simpa using Continuous.index_eq_of_preconnectedSpace hcont hfred 1 0

/-- A compact perturbation of the identity has index `0`. -/
@[simp]
theorem _root_.ContinuousLinearMap.index_one_sub_eq_zero {K : E →L[𝕜] E} (hK : IsCompactOperator K)
    :
    ContinuousLinearMap.index (1 - K : E →L[𝕜] E) = 0 := by
  have hneg : IsCompactOperator (-K : E →L[𝕜] E) := by
    simpa only [FunLike.coe_neg] using hK.neg
  have hrw : (1 - K : E →L[𝕜] E) = ContinuousLinearMap.id 𝕜 E + (-K) := by
    ext x
    simp [sub_eq_add_neg]
  rw [hrw, ContinuousLinearMap.index_add_of_isCompactOperator .id hneg,
    ContinuousLinearMap.index_id]

/-- A compact perturbation of the identity has index `0`, in additive form. -/
@[simp]
theorem _root_.ContinuousLinearMap.index_one_add_eq_zero {K : E →L[𝕜] E} (hK : IsCompactOperator K)
    :
    ContinuousLinearMap.index (1 + K : E →L[𝕜] E) = 0 := by
  have hrw : (1 + K : E →L[𝕜] E) = ContinuousLinearMap.id 𝕜 E + K := rfl
  rw [hrw, ContinuousLinearMap.index_add_of_isCompactOperator .id hK, ContinuousLinearMap.index_id]

/-- A parametrix modulo compact operators of a Fredholm operator has the opposite index:
if `S ∘ T - 1` and `T ∘ S - 1` are compact then `index S = -index T`. -/
theorem _root_.ContinuousLinearMap.index_eq_neg_of_isCompactOperator_comp_sub_one
    (hST : IsCompactOperator (S.comp T - 1 : E →L[𝕜] E))
    (hTS : IsCompactOperator (T.comp S - 1 : F →L[𝕜] F)) :
    ContinuousLinearMap.index S = -ContinuousLinearMap.index T := by
  have hT : ContinuousLinearMap.IsFredholm T := .of_isCompactOperator_comp_sub_one hST hTS
  have hS : ContinuousLinearMap.IsFredholm S := .of_isCompactOperator_comp_sub_one hTS hST
  have hcomp := hS.index_comp hT
  have hrw : S.comp T = 1 + (S.comp T - 1) := by abel
  rw [← ContinuousLinearMap.index_def, hrw, ContinuousLinearMap.index_one_add_eq_zero hST] at hcomp
  rw [ContinuousLinearMap.index_def, ContinuousLinearMap.index_def]
  omega


end TauCeti

namespace ContinuousLinearMap

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜] [CompleteSpace 𝕜]
variable [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
variable [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]

/-- An injective compact perturbation of an invertible operator between Banach spaces
is invertible. -/
theorem IsInvertible.isInvertible_add_of_isCompactOperator_of_injective {A T : E →L[𝕜] F}
    (hA : A.IsInvertible) (hT : IsCompactOperator T) (hinj : Function.Injective (A + T)) :
    (A + T).IsInvertible := by
  refine (hA.isFredholm.add_of_isCompactOperator hT).isInvertible_of_injective_of_index_eq_zero
    hinj ?_
  rw [index_add_of_isCompactOperator hA.isFredholm hT]
  exact index_eq_zero_of_bijective A hA.bijective

omit [IsRCLikeNormedField 𝕜] [CompleteSpace E] [CompleteSpace F] in
/-- An index-zero Fredholm operator can be made invertible by a perturbation of finite rank. This
holds over any complete nontrivially normed field. -/
theorem IsFredholm.exists_isInvertible_hasFiniteRange_sub_of_index_eq_zero
    {T : E →L[𝕜] F} (hT : T.IsFredholm) (hind : T.index = 0) :
    ∃ C : E →L[𝕜] F, C.IsInvertible ∧ ((C - T : E →L[𝕜] F) : E →ₗ[𝕜] F).HasFiniteRange := by
  -- The Fredholm package isolates the only missing block: kernel to cokernel.
  obtain ⟨pkg⟩ := hT.nonempty_fredholmPackage
  let := pkg.decDom.finite_X₀
  let := pkg.decCodom.finite_X₀
  have hcoker : Module.finrank 𝕜 (F ⧸ pkg.decCodom.X₁) =
      Module.finrank 𝕜 pkg.decCodom.X₀ :=
    (pkg.decCodom.X₁.quotientEquivOfIsTopCompl pkg.decCodom.X₀
      pkg.decCodom.isTopCompl).toLinearEquiv.finrank_eq
  have hdim : Module.finrank 𝕜 pkg.decDom.X₀ = Module.finrank 𝕜 pkg.decCodom.X₀ := by
    rw [ContinuousLinearMap.index_def, LinearMap.index_eq_finrank_sub,
      pkg.ker_eq, pkg.range_eq, hcoker] at hind
    omega
  let e₀ : pkg.decDom.X₀ ≃L[𝕜] pkg.decCodom.X₀ :=
    ContinuousLinearEquiv.ofFinrankEq hdim
  -- Complete the diagonal operator with an isomorphism of the finite missing blocks.
  let dE : (pkg.decDom.X₁ × pkg.decDom.X₀) ≃L[𝕜] E :=
    pkg.decDom.X₁.prodEquivOfIsTopCompl pkg.decDom.X₀ pkg.decDom.isTopCompl
  let dF : (pkg.decCodom.X₁ × pkg.decCodom.X₀) ≃L[𝕜] F :=
    pkg.decCodom.X₁.prodEquivOfIsTopCompl pkg.decCodom.X₀ pkg.decCodom.isTopCompl
  let C : E ≃L[𝕜] F := dE.symm.trans ((pkg.equiv.prodCongr e₀).trans dF)
  let P₀ : E →L[𝕜] pkg.decDom.X₀ :=
    pkg.decDom.X₀.projectionOntoL pkg.decDom.X₁ pkg.decDom.isTopCompl.symm
  let K : E →L[𝕜] F := pkg.decCodom.X₀.subtypeL.comp (e₀.toContinuousLinearMap.comp P₀)
  -- `K` factors through the finite-dimensional space `pkg.decCodom.X₀`.
  have hK : (K : E →ₗ[𝕜] F).HasFiniteRange := by
    simp only [K, ContinuousLinearMap.toLinearMap_comp]
    exact LinearMap.HasFiniteRange.of_finite_dom.comp_right _
  have hCT : (C : E →L[𝕜] F) - T = K := by
    ext x
    have hTx : T x = (pkg.equiv (pkg.decDom.proj x) : F) :=
      DFunLike.congr_fun pkg.eq_equiv x
    simp only [sub_apply, hTx, C, dE, dF,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.trans_apply,
      Submodule.prodEquivOfIsTopCompl_symm_apply, ContinuousLinearEquiv.prodCongr_apply,
      Submodule.prodEquivOfIsTopCompl_apply]
    simp [K, P₀, FredholmDecomposition.proj]
  refine ⟨C, ⟨C, rfl⟩, ?_⟩
  rwa [hCT]

omit [IsRCLikeNormedField 𝕜] [CompleteSpace 𝕜] [CompleteSpace E] [CompleteSpace F] in
/-- An index-zero Fredholm operator can be made invertible by a compact perturbation. This holds
over any locally compact nontrivially normed field, where finite-rank operators are compact. -/
theorem IsFredholm.exists_isInvertible_sub_isCompactOperator_of_index_eq_zero
    [LocallyCompactSpace 𝕜] {T : E →L[𝕜] F} (hT : T.IsFredholm) (hind : T.index = 0) :
    ∃ C : E →L[𝕜] F, C.IsInvertible ∧ IsCompactOperator (C - T) := by
  have : CompleteSpace 𝕜 := IsLeftUniformAddGroup.completeSpace_of_weaklyLocallyCompactSpace 𝕜
  obtain ⟨C, hC, hfin⟩ := hT.exists_isInvertible_hasFiniteRange_sub_of_index_eq_zero hind
  exact ⟨C, hC, hfin.isCompactOperator⟩

/-- An affine compact perturbation gives a norm-continuous path through Fredholm operators. -/
theorem IsFredholm.joinedIn_of_isCompactOperator_sub
    {T₀ T₁ : E →L[𝕜] F} (hT₀ : ContinuousLinearMap.IsFredholm T₀)
    (hK : IsCompactOperator (T₁ - T₀)) :
    JoinedIn {T : E →L[𝕜] F | T.IsFredholm} T₀ T₁ := by
  let _i := IsRCLikeNormedField.rclike 𝕜
  let γ : Path T₀ T₁ :=
    ((Path.segment (0 : 𝕜) 1).map (f := fun c ↦ T₀ + c • (T₁ - T₀))
      (continuous_const.add (continuous_id.smul continuous_const))).cast
      (by simp) (by simp)
  refine ⟨γ, fun t ↦ ?_⟩
  simpa only [γ, Path.cast_coe, Path.map_coe, Function.comp_apply, Set.mem_ofPred_eq] using
    hT₀.add_of_isCompactOperator (hK.smul ((Path.segment (0 : 𝕜) 1) t))

end ContinuousLinearMap

end
