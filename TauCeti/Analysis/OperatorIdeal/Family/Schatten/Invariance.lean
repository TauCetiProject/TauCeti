/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Scale
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Rank
import TauCeti.Analysis.InnerProductSpace.RankOne
import TauCeti.Analysis.Normed.Operator.Compact.Interpolation
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Adjoint
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Compact
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Power

/-!
# Ideal property and invariances of the extended Schatten gauge

For `1 ≤ p ≤ ∞`, the extended Schatten gauge `‖X‖_p` (`TauCeti.schattenGauge`) depends only on
the approximation numbers `aₙ(X)` and is monotone in them: if `aₙ(Y) ≤ c aₙ(X)` for every `n`,
then `‖Y‖_p ≤ c ‖X‖_p` (`TauCeti.schattenGauge_le_of_singularValue_le`). For `p < ∞` this is
monotonicity of `(Σ' aₙ^p)^(1/p)`; at `p = ∞`, `Y` is compact when `X` is, its approximation
numbers tending to zero, and `‖Y‖ = a₀(Y) ≤ c a₀(X) = c‖X‖`.

Together with the inequality `aₙ(V X W) ≤ ‖V‖ aₙ(X) ‖W‖` and the adjoint invariance
`aₙ(X†) = aₙ(X)`, this gives, for bounded operators between Hilbert spaces in any universes:

* `‖V X W‖_p ≤ ‖V‖ ‖X‖_p ‖W‖` (`TauCeti.schattenGauge_comp_comp_le`), and its one-sided forms
  `‖V X‖_p ≤ ‖V‖ ‖X‖_p` (`TauCeti.schattenGauge_comp_le_left`) and `‖X W‖_p ≤ ‖X‖_p ‖W‖`
  (`TauCeti.schattenGauge_comp_le_right`);
* `‖A X B‖_p ≤ ‖X‖_p` for contractions `A`, `B`
  (`TauCeti.schattenGauge_comp_comp_le_of_norm_le_one`);
* `‖X†‖_p = ‖X‖_p` (`TauCeti.schattenGauge_adjoint`);
* `‖U X W†‖_p = ‖X‖_p` for isometries `U`, `W`, in particular `‖U X U†‖_p = ‖X‖_p`
  (`TauCeti.schattenGauge_linearIsometry_comp_comp_adjoint`): `X = U†(U X W†)W`;
* `‖U X W⁻¹‖_p = ‖X‖_p` for linear isometric equivalences `U`, `W`
  (`TauCeti.schattenGauge_linearIsometryEquiv_comp_comp_symm`);
* finite-rank operators lie in every `S_p` (`TauCeti.schattenGauge_lt_top_of_rank_le`), their
  approximation numbers vanishing from the rank on; in particular every operator into a
  finite-dimensional space does
  (`TauCeti.mem_finiteSubmodule_schattenOperatorGauge_of_finiteDimensional`);
* an operator of rank at most one has a single nonzero approximation number, so all its Schatten
  gauges, including the compact endpoint, are its operator norm
  (`TauCeti.schattenGauge_of_rank_le_one`); in particular `‖x ⊗ y*‖_p = ‖x‖ ‖y‖` for every `p`
  (`TauCeti.schattenGauge_rankOne`);
* the Gram operator controls the squared gauge: `‖X‖_q² ≤ ‖X† X‖_p` for `q ≥ 2p`
  (`ContinuousLinearMap.sq_schattenGauge_le_schattenGauge_adjoint_comp_self`), including infinite
  gauges and the compact endpoint; this is the constant-one square estimate used in Cotlar's
  doubling argument for Schatten-valued Hilbert transforms;
* if the Gram operator `X† X` lies in `S_p`, then `X` lies in `S_q` for every `q ≥ 2p`
  (`TauCeti.mem_finiteSubmodule_schattenOperatorGauge_of_adjoint_comp_self_mem`), since
  `aₙ(X)² ≤ aₙ(X† X)`.

The corresponding statements for the Schatten classes are
`TauCeti.comp_comp_mem_finiteSubmodule_schattenOperatorGauge`,
`TauCeti.adjoint_mem_finiteSubmodule_schattenOperatorGauge_iff` and
`TauCeti.mem_finiteSubmodule_schattenOperatorGauge_of_rank_le`. The ideal property packages as
the two-sided multiplication `A ↦ V A W : S_p(E, F) → S_p(E', F')`
(`TauCeti.SchattenClass.compCompₗ`); for isometries `U`, `U'` the map `A ↦ U A U'†` has the
contraction `B ↦ U† B U'` as a left inverse (`TauCeti.SchattenClass.compCompₗ_adjoint_compCompₗ`).
The resulting isometric embedding is `LinearIsometry.schattenClassMap`. For linear isometric
equivalences `V`, `W` the map `X ↦ V X W⁻¹` is an isometric equivalence of Schatten classes
(`LinearIsometryEquiv.schattenClassCongr`), with `symm`, `refl` and `trans` lemmas and
compatibility with the inclusions `S_p ⊆ S_q`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Section 5.4 (Cotlar's doubling argument).
* B. Simon, *Trace Ideals and Their Applications*, second edition, AMS, 2005, Chapter 2.
* I. C. Gohberg, M. G. Krein, *Introduction to the Theory of Linear Nonselfadjoint Operators*,
  Translations of Mathematical Monographs 18, AMS, 1969, Chapter III.
-/

public section

noncomputable section

open Filter ContinuousLinearMap
open scoped ENNReal InnerProduct NNReal Topology

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
  {E F E' F' : Type*}
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  [NormedAddCommGroup E'] [InnerProductSpace 𝕜 E'] [CompleteSpace E']
  [NormedAddCommGroup F'] [InnerProductSpace 𝕜 F'] [CompleteSpace F']

/-- The `∞` case of `schattenGauge_le_of_singularValue_le`. -/
private theorem schattenGauge_top_le_of_singularValue_le {X : E →L[𝕜] F} {Y : E' →L[𝕜] F'}
    {c : ℝ≥0} (h : ∀ n, Y.singularValue n ≤ c * X.singularValue n) :
    schattenGauge ∞ Y ≤ c * schattenGauge ∞ X := by
  by_cases hX : IsCompactOperator X
  · have hY : IsCompactOperator Y := by
      refine isCompactOperator_of_tendsto_singularValue
        (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ ↦ bot_le) h)
      simpa using hX.tendsto_singularValue.const_mul c
    rw [schattenGauge_top_of_isCompactOperator hX, schattenGauge_top_of_isCompactOperator hY,
      eNorm_eq_nnNorm, eNorm_eq_nnNorm, ← singularValue_zero, ← singularValue_zero,
      ← ENNReal.coe_mul]
    exact ENNReal.coe_le_coe.2 (h 0)
  · rw [schattenGauge_top_of_not_isCompactOperator hX]
    rcases eq_or_ne c 0 with rfl | hc
    · have hY0 : Y = 0 := by
        rw [← nnNorm_eq_zero, ← singularValue_zero]
        simpa using h 0
      rw [hY0, schattenGauge_top_of_isCompactOperator isCompactOperator_zero]
      simp
    · rw [ENNReal.mul_top (ENNReal.coe_ne_zero.2 hc)]
      exact le_top

/-- **Monotonicity in the approximation numbers.** If `aₙ(Y) ≤ c aₙ(X)` for every `n`, then
`‖Y‖_p ≤ c ‖X‖_p`. -/
theorem schattenGauge_le_of_singularValue_le {X : E →L[𝕜] F} {Y : E' →L[𝕜] F'} {c : ℝ≥0}
    (h : ∀ n, Y.singularValue n ≤ c * X.singularValue n) :
    schattenGauge p Y ≤ c * schattenGauge p X := by
  by_cases hp' : p = ∞
  · subst hp'
    exact schattenGauge_top_le_of_singularValue_le h
  simp only [schattenGauge_of_ne_top p hp', OperatorIdealFamily.schatten_def,
    SymmetricGauge.operatorIdealFamily_gauge]
  exact SymmetricGauge.opGauge_le_of_singularValue_le _ h

/-- Operators with the same approximation numbers have the same extended Schatten gauges. -/
theorem schattenGauge_eq_of_sameSingularValues {X : E →L[𝕜] F} {Y : E' →L[𝕜] F'}
    (h : SameSingularValues Y X) : schattenGauge p Y = schattenGauge p X := by
  have h := (sameSingularValues_iff Y X).1 h
  refine le_antisymm ?_ ?_
  · simpa using schattenGauge_le_of_singularValue_le p (c := 1) fun n ↦ by simp [h n]
  · simpa using schattenGauge_le_of_singularValue_le p (c := 1) fun n ↦ by simp [h n]

/-- **Ideal property.** `‖V X W‖_p ≤ ‖V‖ ‖X‖_p ‖W‖` for bounded `V` and `W`. -/
theorem schattenGauge_comp_comp_le (V : F →L[𝕜] F') (X : E →L[𝕜] F) (W : E' →L[𝕜] E) :
    schattenGauge p (V ∘L X ∘L W) ≤ ‖V‖ₑ * schattenGauge p X * ‖W‖ₑ := by
  have := schattenGauge_le_of_singularValue_le p (X := X) (Y := V ∘L X ∘L W)
    (c := ‖V‖₊ * ‖W‖₊) fun n ↦ (singularValue_comp_comp_le V X W n).trans_eq (by ring)
  rw [eNorm_eq_nnNorm, eNorm_eq_nnNorm]
  calc _ ≤ _ := this
    _ = _ := by push_cast; ring

/-- **Left ideal property.** `‖V X‖_p ≤ ‖V‖ ‖X‖_p` for bounded `V`. -/
theorem schattenGauge_comp_le_left (V : F →L[𝕜] F') (X : E →L[𝕜] F) :
    schattenGauge p (V ∘L X) ≤ ‖V‖ₑ * schattenGauge p X := by
  rw [eNorm_eq_nnNorm]
  exact schattenGauge_le_of_singularValue_le p (V.singularValue_comp_le_left X)

/-- **Right ideal property.** `‖X W‖_p ≤ ‖X‖_p ‖W‖` for bounded `W`. -/
theorem schattenGauge_comp_le_right (X : E →L[𝕜] F) (W : E' →L[𝕜] E) :
    schattenGauge p (X ∘L W) ≤ schattenGauge p X * ‖W‖ₑ := by
  rw [eNorm_eq_nnNorm, mul_comm]
  exact schattenGauge_le_of_singularValue_le p fun n ↦
    (X.singularValue_comp_le_right W n).trans_eq (mul_comm _ _)

/-- **Adjoint invariance.** `‖X†‖_p = ‖X‖_p`. -/
@[simp]
theorem schattenGauge_adjoint (X : E →L[𝕜] F) : schattenGauge p (X†) = schattenGauge p X :=
  schattenGauge_eq_of_sameSingularValues p <|
    (sameSingularValues_iff _ _).2 (singularValue_adjoint X)

/-- Composition on both sides by contractions does not increase the extended Schatten gauge:
`‖A X B‖_p ≤ ‖X‖_p` when `‖A‖ ≤ 1` and `‖B‖ ≤ 1`. -/
theorem schattenGauge_comp_comp_le_of_norm_le_one {A : F →L[𝕜] F'} {B : E' →L[𝕜] E}
    (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) (X : E →L[𝕜] F) :
    schattenGauge p (A ∘L X ∘L B) ≤ schattenGauge p X := by
  simpa using schattenGauge_le_of_singularValue_le p (c := 1) fun n ↦ by
    simpa using singularValue_comp_comp_le_of_norm_le_one hA hB X n

/-- **Isometry invariance.** For isometries `U` and `W`, `‖U X W†‖_p = ‖X‖_p`; in particular
`‖U X U†‖_p = ‖X‖_p`. -/
theorem schattenGauge_linearIsometry_comp_comp_adjoint (U : F →ₗᵢ[𝕜] F') (X : E →L[𝕜] F)
    (W : E →ₗᵢ[𝕜] E') :
    schattenGauge p (U.toContinuousLinearMap ∘L X ∘L W.toContinuousLinearMap†) =
      schattenGauge p X := by
  have hU := (norm_map_iff_adjoint_comp_self U.toContinuousLinearMap).1 U.norm_map
  have hW := (norm_map_iff_adjoint_comp_self W.toContinuousLinearMap).1 W.norm_map
  refine le_antisymm (schattenGauge_comp_comp_le_of_norm_le_one p
    U.norm_toContinuousLinearMap_le W.norm_adjoint_toContinuousLinearMap_le X) ?_
  have hX : X = U.toContinuousLinearMap† ∘L
      (U.toContinuousLinearMap ∘L X ∘L W.toContinuousLinearMap†) ∘L
        W.toContinuousLinearMap := by
    simp only [← comp_assoc, hU]
    simp [comp_assoc, hW, one_def]
  calc schattenGauge p X
      = schattenGauge p (U.toContinuousLinearMap† ∘L
          (U.toContinuousLinearMap ∘L X ∘L W.toContinuousLinearMap†) ∘L
            W.toContinuousLinearMap) := congrArg _ hX
    _ ≤ _ := schattenGauge_comp_comp_le_of_norm_le_one p U.norm_adjoint_toContinuousLinearMap_le
        W.norm_toContinuousLinearMap_le _

/-- **Unitary invariance.** For linear isometric equivalences `U` and `W`,
`‖U X W⁻¹‖_p = ‖X‖_p`. -/
theorem schattenGauge_linearIsometryEquiv_comp_comp_symm (U : F ≃ₗᵢ[𝕜] F') (X : E →L[𝕜] F)
    (W : E ≃ₗᵢ[𝕜] E') :
    schattenGauge p ((U : F →L[𝕜] F') ∘L X ∘L (W.symm : E' →L[𝕜] E)) = schattenGauge p X := by
  rw [← LinearIsometryEquiv.adjoint_eq_symm]
  exact schattenGauge_linearIsometry_comp_comp_adjoint p U.toLinearIsometry X W.toLinearIsometry

/-- The extended Schatten `∞`-gauge of a finite-rank operator is its operator norm. -/
theorem schattenGauge_top_of_rank_le {X : E →L[𝕜] F} {k : ℕ} (hX : X.rank ≤ k) :
    schattenGauge ∞ X = ‖X‖ₑ :=
  schattenGauge_top_of_isCompactOperator (isCompactOperator_of_rank_le hX)

/-- **Finite-rank operators lie in every Schatten class.** -/
theorem schattenGauge_lt_top_of_rank_le {X : E →L[𝕜] F} {k : ℕ} (hX : X.rank ≤ k) :
    schattenGauge p X < ∞ := by
  by_cases hp' : p = ∞
  · subst hp'
    exact (schattenGauge_top_lt_top_iff X).2 (isCompactOperator_of_rank_le hX)
  have hr : 0 < p.toReal :=
    zero_lt_one.trans_le ((ENNReal.dichotomy p).resolve_left hp')
  have hsum : Summable fun n ↦ X.singularValue n ^ p.toReal := by
    refine summable_of_ne_finset_zero (s := Finset.range k) fun n hn ↦ ?_
    rw [singularValue_eq_zero_of_rank_le
      (hX.trans (by exact_mod_cast (not_lt.1 (Finset.mem_range.not.1 hn)))),
      NNReal.zero_rpow hr.ne']
  simpa only [OperatorGauge.mem_finiteSubmodule, schattenOperatorGauge_apply] using
    (mem_finiteSubmodule_schattenOperatorGauge_iff p hp' X).2 hsum

/-- Every Schatten gauge of an operator of rank at most one is its operator norm. -/
theorem schattenGauge_of_rank_le_one {X : E →L[𝕜] F} (hX : X.rank ≤ 1) :
    schattenGauge p X = ‖X‖ₑ := by
  rcases eq_or_ne p ∞ with rfl | hp
  · exact schattenGauge_top_of_rank_le (k := 1) (by simpa using hX)
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  rw [schattenGauge_eq_tsum_of_ne_top p hp, tsum_eq_single 0 fun n hn ↦ ?_,
    X.singularValue_zero, ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one,
    eNorm_eq_nnNorm]
  rw [X.singularValue_eq_zero_of_rank_le
    (hX.trans (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn)), ENNReal.coe_zero,
    ENNReal.zero_rpow_of_pos hp0]

/-- Every Schatten gauge of the rank-one operator `z ↦ ⟪y, z⟫ x` is `‖x‖ ‖y‖`. -/
@[simp]
theorem schattenGauge_rankOne (x : F) (y : E) :
    schattenGauge p (InnerProductSpace.rankOne 𝕜 x y) = ‖x‖ₑ * ‖y‖ₑ := by
  rw [schattenGauge_of_rank_le_one p (InnerProductSpace.rank_rankOne_le x y),
    InnerProductSpace.eNorm_rankOne]

/-- Finite-rank operators lie in every Schatten class `S_p`. -/
theorem mem_finiteSubmodule_schattenOperatorGauge_of_rank_le {X : E →L[𝕜] F} {k : ℕ}
    (hX : X.rank ≤ k) : X ∈ (schattenOperatorGauge p E F).finiteSubmodule :=
  OperatorGauge.mem_finiteSubmodule.2 <| by
    simpa only [schattenOperatorGauge_apply] using schattenGauge_lt_top_of_rank_le p hX

/-- The Schatten classes of operators between nonzero Hilbert spaces are nonzero, since they contain
the operators of rank one. -/
instance [Nontrivial E] [Nontrivial F] : Nontrivial (SchattenClass 𝕜 p E F) := by
  obtain ⟨e, he⟩ := exists_ne (0 : E)
  obtain ⟨f, hf⟩ := exists_ne (0 : F)
  refine ⟨⟨⟨InnerProductSpace.rankOne 𝕜 f e, mem_finiteSubmodule_schattenOperatorGauge_of_rank_le p
    (k := 1) (by exact_mod_cast InnerProductSpace.rank_rankOne_le f e)⟩, 0, fun h ↦ ?_⟩⟩
  simpa [he, hf] using congrArg OperatorGauge.Carrier.toContinuousLinearMap h

/-- Every operator into a finite-dimensional space belongs to every Schatten class `S_p`. -/
theorem mem_finiteSubmodule_schattenOperatorGauge_of_finiteDimensional [FiniteDimensional 𝕜 F]
    (X : E →L[𝕜] F) : X ∈ (schattenOperatorGauge p E F).finiteSubmodule :=
  mem_finiteSubmodule_schattenOperatorGauge_of_rank_le p (k := Module.finrank 𝕜 F) <|
    (LinearMap.rank_le_range _).trans_eq (Module.finrank_eq_rank 𝕜 F).symm

/-- The canonical embedding of finite-rank operators from `E` to `F` in `S_p(E, F)`,
for `1 ≤ p ≤ ∞`. -/
def finiteRankToSchatten : ContinuousLinearMap.finiteRange 𝕜 E F →ₗ[𝕜] SchattenClass 𝕜 p E F :=
  (ContinuousLinearMap.finiteRange 𝕜 E F).subtype.liftOperatorGaugeCarrier fun A ↦ by
    obtain ⟨k, hk⟩ := (mem_finiteRange_iff_exists_rank_le ..).mp A.property
    exact mem_finiteSubmodule_schattenOperatorGauge_of_rank_le p hk

@[simp]
theorem toContinuousLinearMap_finiteRankToSchatten (A : ContinuousLinearMap.finiteRange 𝕜 E F) :
    (finiteRankToSchatten p A).toContinuousLinearMap = A.val := by
  simp [finiteRankToSchatten]

/-- A finite-rank operator is determined by its image in the Schatten class. -/
theorem finiteRankToSchatten_injective :
    Function.Injective (finiteRankToSchatten (𝕜 := 𝕜) (E := E) (F := F) p) := by
  intro A B h
  apply Subtype.ext
  simpa only [toContinuousLinearMap_finiteRankToSchatten] using
    congrArg OperatorGauge.Carrier.toContinuousLinearMap h

/-- A Schatten element comes from the finite-rank submodule exactly when its underlying
operator has finite range. -/
@[simp high]
theorem mem_range_finiteRankToSchatten {A : SchattenClass 𝕜 p E F} :
    A ∈ LinearMap.range (finiteRankToSchatten p) ↔
      A.toContinuousLinearMap.toLinearMap.HasFiniteRange := by
  constructor
  · rintro ⟨B, rfl⟩
    simpa only [toContinuousLinearMap_finiteRankToSchatten] using
      (mem_finiteRange_iff_hasFiniteRange ..).mp B.property
  · intro hA
    refine ⟨⟨A.toContinuousLinearMap, (mem_finiteRange_iff_hasFiniteRange ..).mpr hA⟩, ?_⟩
    exact OperatorGauge.Carrier.ext (toContinuousLinearMap_finiteRankToSchatten p _)

@[simp]
theorem inclusion_finiteRankToSchatten {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q)
    (A : ContinuousLinearMap.finiteRange 𝕜 E F) :
    SchattenClass.inclusion hpq (finiteRankToSchatten p A) = finiteRankToSchatten q A :=
  OperatorGauge.Carrier.ext (by simp)

/-- The Schatten classes form a two-sided ideal: `X ∈ S_p` implies `V X W ∈ S_p`. -/
theorem comp_comp_mem_finiteSubmodule_schattenOperatorGauge (V : F →L[𝕜] F') {X : E →L[𝕜] F}
    (hX : X ∈ (schattenOperatorGauge p E F).finiteSubmodule) (W : E' →L[𝕜] E) :
    V ∘L X ∘L W ∈ (schattenOperatorGauge p E' F').finiteSubmodule := by
  rw [OperatorGauge.mem_finiteSubmodule, schattenOperatorGauge_apply] at hX ⊢
  refine (schattenGauge_comp_comp_le p V X W).trans_lt ?_
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top eNorm_lt_top hX) eNorm_lt_top

/-- An operator lies in `S_p` exactly when its adjoint does. -/
theorem adjoint_mem_finiteSubmodule_schattenOperatorGauge_iff (X : E →L[𝕜] F) :
    X† ∈ (schattenOperatorGauge p F E).finiteSubmodule ↔
      X ∈ (schattenOperatorGauge p E F).finiteSubmodule := by
  simp only [OperatorGauge.mem_finiteSubmodule, schattenOperatorGauge_apply,
    schattenGauge_adjoint]

/-- The extended Schatten gauge of a Gram operator bounds the square of the Schatten
`q`-gauge whenever `2p ≤ q`. No Schatten membership or compactness is assumed. -/
theorem _root_.ContinuousLinearMap.sq_schattenGauge_le_schattenGauge_adjoint_comp_self
    (X : E →L[𝕜] F) (p : ℝ≥0∞) [Fact (1 ≤ p)] {q : ℝ≥0∞} [Fact (1 ≤ q)] (hpq : 2 * p ≤ q) :
    schattenGauge q X ^ 2 ≤ schattenGauge p (X† ∘L X) := by
  by_cases hp : p = ∞
  · subst p
    obtain rfl : q = ∞ := top_le_iff.mp (by simpa using hpq)
    by_cases hX : IsCompactOperator X
    · rw [schattenGauge_top_of_isCompactOperator hX,
        schattenGauge_top_of_isCompactOperator (hX.clm_comp (X†))]
      exact le_of_eq (by
        rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
          norm_adjoint_comp_self, pow_two])
    · rw [schattenGauge_top_of_not_isCompactOperator
        (fun h ↦ hX h.of_adjoint_comp_self)]
      exact le_top
  have hpR : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  have : Fact (1 ≤ 2 * p) :=
    ⟨(Fact.out : 1 ≤ p).trans (le_mul_of_one_le_left zero_le (by norm_num))⟩
  have hsq : schattenGauge (2 * p) X ^ 2 ≤ schattenGauge p (X† ∘L X) := by
    apply (ENNReal.rpow_le_rpow_iff hpR).mp
    have hpow : (schattenGauge (2 * p) X ^ 2) ^ p.toReal =
        schattenGauge (2 * p) X ^ (2 * p).toReal := by
      rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul,
        ENNReal.toReal_mul, ENNReal.toReal_ofNat]
    rw [hpow, rpow_schattenGauge_of_ne_top _ (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hp),
      rpow_schattenGauge_of_ne_top p hp]
    apply tsum_le_tsum
    intro n
    have hn : (X.singularValue n : ℝ≥0∞) ^ 2 ≤
        ((X† ∘L X).singularValue n : ℝ≥0∞) := by
      exact_mod_cast (X.singularValue_adjoint_comp_self n).ge
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.rpow_mul,
      ENNReal.rpow_two] using ENNReal.rpow_le_rpow hn hpR.le
  exact (pow_le_pow_left₀ (by positivity) (schattenGauge_le_of_le (2 * p) hpq X) 2).trans hsq

/-- **Square-root estimate.** If the Gram operator `X† X` lies in `S_p`, then `X` lies in `S_q`
for every `q ≥ 2p`. -/
theorem mem_finiteSubmodule_schattenOperatorGauge_of_adjoint_comp_self_mem {q : ℝ≥0∞}
    [Fact (1 ≤ q)] (hpq : 2 * p ≤ q) {X : E →L[𝕜] F}
    (hX : X† ∘L X ∈ (schattenOperatorGauge p E E).finiteSubmodule) :
    X ∈ (schattenOperatorGauge q E F).finiteSubmodule := by
  rw [OperatorGauge.mem_finiteSubmodule, schattenOperatorGauge_apply] at hX ⊢
  have hsq := (X.sq_schattenGauge_le_schattenGauge_adjoint_comp_self p hpq).trans_lt hX
  simpa only [ENNReal.pow_lt_top_iff, OfNat.ofNat_ne_zero, or_false] using hsq

/-! ### Two-sided multiplication on a Schatten class -/

namespace SchattenClass

variable {p}

/-- Two-sided multiplication `A ↦ V A W : S_p(E, F) → S_p(E', F')` by bounded operators
`V : F → F'` and `W : E' → E`. -/
def compCompₗ (V : F →L[𝕜] F') (W : E' →L[𝕜] E) :
    SchattenClass 𝕜 p E F →ₗ[𝕜] SchattenClass 𝕜 p E' F' where
  toFun A := ⟨V ∘L A.toContinuousLinearMap ∘L W,
    comp_comp_mem_finiteSubmodule_schattenOperatorGauge p V A.mem_finiteSubmodule W⟩
  map_add' A B := OperatorGauge.Carrier.ext <| by
    simp [OperatorGauge.Carrier.toContinuousLinearMap_add, comp_add, add_comp]
  map_smul' c A := OperatorGauge.Carrier.ext <| by
    simp [OperatorGauge.Carrier.toContinuousLinearMap_smul]

@[simp]
theorem toContinuousLinearMap_compCompₗ (V : F →L[𝕜] F') (W : E' →L[𝕜] E)
    (A : SchattenClass 𝕜 p E F) :
    (compCompₗ V W A).toContinuousLinearMap = V ∘L A.toContinuousLinearMap ∘L W :=
  (rfl)

/-- For isometries `U : F → F'` and `U' : E → E'`, `B ↦ U† B U'` is a left inverse of
`A ↦ U A U'†`. -/
@[simp]
theorem compCompₗ_adjoint_compCompₗ (U : F →ₗᵢ[𝕜] F') (U' : E →ₗᵢ[𝕜] E')
    (A : SchattenClass 𝕜 p E F) :
    compCompₗ (U.toContinuousLinearMap†) U'.toContinuousLinearMap
        (compCompₗ U.toContinuousLinearMap (U'.toContinuousLinearMap†) A) = A := by
  have hU := (norm_map_iff_adjoint_comp_self U.toContinuousLinearMap).1 U.norm_map
  have hU' := (norm_map_iff_adjoint_comp_self U'.toContinuousLinearMap).1 U'.norm_map
  refine OperatorGauge.Carrier.ext ?_
  simp only [toContinuousLinearMap_compCompₗ, ← comp_assoc, hU]
  simp [comp_assoc, hU', one_def]

end SchattenClass

end TauCeti

namespace LinearIsometry

open TauCeti TauCeti.SchattenClass

variable {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {E F E' F' E'' F'' : Type*}
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  [NormedAddCommGroup E'] [InnerProductSpace 𝕜 E'] [CompleteSpace E']
  [NormedAddCommGroup F'] [InnerProductSpace 𝕜 F'] [CompleteSpace F']
  [NormedAddCommGroup E''] [InnerProductSpace 𝕜 E''] [CompleteSpace E'']
  [NormedAddCommGroup F''] [InnerProductSpace 𝕜 F''] [CompleteSpace F'']

/-- Isometries `V : F → F'` and `W : E → E'` embed `S_p(E, F)` isometrically into `S_p(E', F')` by
`X ↦ V X W†`. -/
def schattenClassMap (V : F →ₗᵢ[𝕜] F') (W : E →ₗᵢ[𝕜] E') :
    SchattenClass 𝕜 p E F →ₗᵢ[𝕜] SchattenClass 𝕜 p E' F' where
  toLinearMap := compCompₗ V.toContinuousLinearMap (W.toContinuousLinearMap†)
  norm_map' X := by
    rw [← toReal_eNorm, ← toReal_eNorm X, enorm_eq_schattenGauge, enorm_eq_schattenGauge,
      toContinuousLinearMap_compCompₗ]
    exact congrArg ENNReal.toReal
      (schattenGauge_linearIsometry_comp_comp_adjoint p V X.toContinuousLinearMap W)

/-- The linear map underlying the isometric embedding is the two-sided multiplication
`X ↦ V X W†`. -/
@[simp]
theorem toLinearMap_schattenClassMap (V : F →ₗᵢ[𝕜] F') (W : E →ₗᵢ[𝕜] E') :
    (schattenClassMap (p := p) V W).toLinearMap =
      compCompₗ V.toContinuousLinearMap (W.toContinuousLinearMap†) :=
  (rfl)

/-- The operator underlying the image of `X` is `V X W†`. -/
@[simp]
theorem toContinuousLinearMap_schattenClassMap (V : F →ₗᵢ[𝕜] F') (W : E →ₗᵢ[𝕜] E')
    (X : SchattenClass 𝕜 p E F) :
    (schattenClassMap V W X).toContinuousLinearMap =
      V.toContinuousLinearMap ∘L X.toContinuousLinearMap ∘L W.toContinuousLinearMap† :=
  toContinuousLinearMap_compCompₗ _ _ X

/-- Compressing the embedded operator to its original corner recovers it. -/
@[simp]
theorem compCompₗ_adjoint_schattenClassMap (V : F →ₗᵢ[𝕜] F') (W : E →ₗᵢ[𝕜] E')
    (X : SchattenClass 𝕜 p E F) :
    compCompₗ (V.toContinuousLinearMap†) W.toContinuousLinearMap (V.schattenClassMap W X) = X :=
  compCompₗ_adjoint_compCompₗ V W X

/-- The identities of `E` and `F` induce the identity of `S_p(E, F)`. -/
@[simp]
theorem schattenClassMap_id :
    schattenClassMap (p := p) (LinearIsometry.id : F →ₗᵢ[𝕜] F) (LinearIsometry.id : E →ₗᵢ[𝕜] E) =
      LinearIsometry.id :=
  LinearIsometry.ext fun X ↦ OperatorGauge.Carrier.ext <| by
    ext
    simp [adjoint_id]

/-- The embeddings of Schatten classes along isometries compose. -/
theorem schattenClassMap_comp (V' : F' →ₗᵢ[𝕜] F'') (V : F →ₗᵢ[𝕜] F') (W' : E' →ₗᵢ[𝕜] E'')
    (W : E →ₗᵢ[𝕜] E') :
    schattenClassMap (p := p) (V'.comp V) (W'.comp W) =
      (schattenClassMap V' W').comp (schattenClassMap V W) :=
  LinearIsometry.ext fun X ↦ OperatorGauge.Carrier.ext <| by
    have h : (W'.comp W).toContinuousLinearMap† =
        W.toContinuousLinearMap† ∘L W'.toContinuousLinearMap† := by
      rw [← adjoint_comp]
      -- The operator of a composition of isometries is by definition the composition.
      rfl
    ext
    simp [h]

end LinearIsometry

namespace LinearIsometryEquiv

open TauCeti TauCeti.SchattenClass

variable {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {E F E' F' E'' F'' : Type*}
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  [NormedAddCommGroup E'] [InnerProductSpace 𝕜 E'] [CompleteSpace E']
  [NormedAddCommGroup F'] [InnerProductSpace 𝕜 F'] [CompleteSpace F']
  [NormedAddCommGroup E''] [InnerProductSpace 𝕜 E''] [CompleteSpace E'']
  [NormedAddCommGroup F''] [InnerProductSpace 𝕜 F''] [CompleteSpace F'']

/-- Linear isometric equivalences `V : F ≃ F'` and `W : E ≃ E'` identify the Schatten classes
`S_p(E, F)` and `S_p(E', F')` isometrically by `X ↦ V X W⁻¹`. For `V = W` this is conjugation by a
unitary. -/
def schattenClassCongr (V : F ≃ₗᵢ[𝕜] F') (W : E ≃ₗᵢ[𝕜] E') :
    SchattenClass 𝕜 p E F ≃ₗᵢ[𝕜] SchattenClass 𝕜 p E' F' where
  toLinearEquiv := .ofLinearMap (compCompₗ (V : F →L[𝕜] F') (W.symm : E' →L[𝕜] E))
    (compCompₗ (V.symm : F' →L[𝕜] F) (W : E →L[𝕜] E'))
    (LinearMap.ext fun _ ↦ OperatorGauge.Carrier.ext <| by ext; simp)
    (LinearMap.ext fun _ ↦ OperatorGauge.Carrier.ext <| by ext; simp)
  norm_map' X := by
    rw [← toReal_eNorm, ← toReal_eNorm X, enorm_eq_schattenGauge, enorm_eq_schattenGauge,
      LinearEquiv.coe_ofLinearMap, toContinuousLinearMap_compCompₗ]
    exact congrArg ENNReal.toReal
      (schattenGauge_linearIsometryEquiv_comp_comp_symm p V X.toContinuousLinearMap W)

/-- The operator underlying the image of `X` is `V X W⁻¹`. -/
@[simp]
theorem toContinuousLinearMap_schattenClassCongr (V : F ≃ₗᵢ[𝕜] F') (W : E ≃ₗᵢ[𝕜] E')
    (X : SchattenClass 𝕜 p E F) :
    (V.schattenClassCongr W X).toContinuousLinearMap =
      (V : F →L[𝕜] F') ∘L X.toContinuousLinearMap ∘L (W.symm : E' →L[𝕜] E) :=
  toContinuousLinearMap_compCompₗ _ _ X

/-- The inverse of `X ↦ V X W⁻¹` is `Y ↦ V⁻¹ Y W`. -/
@[simp]
theorem schattenClassCongr_symm (V : F ≃ₗᵢ[𝕜] F') (W : E ≃ₗᵢ[𝕜] E') :
    (V.schattenClassCongr W).symm = V.symm.schattenClassCongr (p := p) W.symm :=
  LinearIsometryEquiv.ext fun _ ↦ (LinearIsometryEquiv.symm_apply_eq _).2 <|
    OperatorGauge.Carrier.ext <| by ext; simp

/-- The identities induce the identity of `S_p(E, F)`. -/
@[simp]
theorem schattenClassCongr_refl :
    (refl 𝕜 F).schattenClassCongr (refl 𝕜 E) = refl 𝕜 (SchattenClass 𝕜 p E F) :=
  LinearIsometryEquiv.ext fun X ↦ OperatorGauge.Carrier.ext <| by ext; simp

/-- The identifications along composed equivalences compose. -/
theorem schattenClassCongr_trans (V : F ≃ₗᵢ[𝕜] F') (V' : F' ≃ₗᵢ[𝕜] F'') (W : E ≃ₗᵢ[𝕜] E')
    (W' : E' ≃ₗᵢ[𝕜] E'') :
    (V.trans V').schattenClassCongr (W.trans W') =
      (V.schattenClassCongr (p := p) W).trans (V'.schattenClassCongr W') :=
  LinearIsometryEquiv.ext fun X ↦ OperatorGauge.Carrier.ext <| by ext; simp

/-- As an isometric embedding, `X ↦ V X W⁻¹` is the embedding `X ↦ V X W†` along the underlying
isometries. -/
theorem toLinearIsometry_schattenClassCongr (V : F ≃ₗᵢ[𝕜] F') (W : E ≃ₗᵢ[𝕜] E') :
    (V.schattenClassCongr W).toLinearIsometry =
      V.toLinearIsometry.schattenClassMap (p := p) W.toLinearIsometry :=
  LinearIsometry.ext fun X ↦ OperatorGauge.Carrier.ext <| by
    simp [toContinuousLinearMap_toLinearIsometry, W.adjoint_eq_symm]

/-- The identification commutes with the inclusions `S_p ⊆ S_q`. -/
@[simp]
theorem inclusion_schattenClassCongr {q : ℝ≥0∞} [Fact (1 ≤ q)] (hpq : p ≤ q)
    (V : F ≃ₗᵢ[𝕜] F') (W : E ≃ₗᵢ[𝕜] E') (X : SchattenClass 𝕜 p E F) :
    inclusion hpq (V.schattenClassCongr W X) = V.schattenClassCongr W (inclusion hpq X) :=
  OperatorGauge.Carrier.ext <| by simp

end LinearIsometryEquiv
