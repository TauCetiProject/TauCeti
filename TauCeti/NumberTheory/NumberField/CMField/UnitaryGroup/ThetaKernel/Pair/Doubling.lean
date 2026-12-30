/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.ThetaFunctional
public import TauCeti.MeasureTheory.Group.OrbitCutoff.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.RationalVectors
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Pair.MatrixCoeff
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Form
import TauCeti.NumberTheory.NumberField.CMField.IntegralAdeleNorm
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SignedSpace
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Hom.Graph.Basic
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Hom.Lagrangian.Summable
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Hom.TorusMajorant

/-!
# Uniform doubling bounds in Weil's range

Let `E` be a CM field with CM type `Φ` and Weil data `W`, containing a primitive fourth and a
primitive seventh root of unity, and let `V` (rank `n`, signs `s`) and `T` (rank `n′`, signs `s′`)
be framed hermitian spaces over `E` in Weil's range `2 |n| < |n′|` (or with `n` empty).

For any continuous linear form `θ` on `𝒮(Hom(V, T))` invariant under the rational vectors of
`Hom(V, T)` and any left-invariant measure `μ` on `G(s′)` finite on compact sets, both sides of
the doubling identity — with norms inside — are bounded uniformly in the characters `a`, `b`, the
data `f′`, `f`, and the points `g′`, `g ∈ G(s)` by a single finite constant `C` times
`‖ω_{1,b}(g′, 1) f′‖ · ‖ω_{1,b}(g, 1) f‖`:

* the integral over `[U(T)] = Γ_T \ G(s′)` of
  `‖conj θ(ω_{a,b}(g′, x) f′) · θ(ω_{a,b}(g, x) f)‖`, obtained from the uniform torus majorant
  for the doubled space `V ⊕ V⁻`
  (`Matrix.CompleteSplitting.exists_lintegral_ne_top_enorm_apply_splitWeilRep_normalizedTorus_le`);
* the sum over the rational points `γ ∈ Γ_V` of `‖c_b(f, f′; g′⁻¹ γ g)‖`, obtained from the
  summability of the operator norms of the Lagrangian zero terms of `V ⊕ V⁻`
  (`Matrix.CompleteSplitting.exists_summable_norm_zeroTerm_comp_normalizedTorus_le`) and the
  identification of the zero term along the graph of a rational isometry with the matrix
  coefficient (`TauCeti.WeilData.zeroTerm_graphSplitting_doubledDatum_pairWeilRep`).

## Main results

* `TauCeti.WeilData.exists_lintegral_enorm_conj_mul_le`: the uniform bound for the integral of the
  product of two theta kernels over `[U(T)]`.
* `TauCeti.WeilData.exists_tsum_enorm_weilMatrixCoeff_le`: the uniform bound for the sum of
  matrix coefficients over `Γ_V`.
* `TauCeti.WeilData.exists_doubling_bound`: both bounds together with a single finite constant.

## Attribution

Adapted from `New.SiegelWeil.exists_doubling_bound` in
`src/Lib/SiegelWeil/RallisInner/Doubling.lean` of
https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6` (Apache 2.0, descended
from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC). There the canonical theta
functional is fixed and the bound is derived from the Siegel–Weil theorem; here `θ` is any bounded
form invariant under the rational vectors, the integral and rational-sum bounds are also provided
separately (each using only its own convergence input, the torus majorant and Lagrangian
summability), and the degenerate case `IsEmpty n` is included.

## References

* S. Rallis, *L-functions and the oscillator representation*, Lecture Notes in Mathematics 1245,
  Springer, 1987.
* J.-S. Li, *Non-vanishing theorems for the cohomology of certain arithmetic quotients*,
  J. Reine Angew. Math. 428 (1992), 177–217.
-/

public section
noncomputable section

open ContinuousLinearMap Matrix MeasureTheory NumberField NumberField.IsCMField
open TauCeti.FramedHermitianSpace TauCeti.GlobalNumberFields.HeckeCharacter TauCeti.ReproducingModel
open scoped ComplexConjugate ENNReal NNReal NumberField.AdeleRing

namespace TauCeti.WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {s' : n' → ℤˣ}
  {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)

/-- At `(g, 1)`, the pair Weil representation `ω_{a,b}(g, 1)` does not depend on the target
character `a`. -/
private theorem pairWeilRep_mk_one_eq (a b : normOneAutomorphicCharacters E)
    (g : adelicUnitaryGroup E s) (f : W.spaceOfData (pairSigns s' s)) :
    W.pairWeilRep s s' a b h₄ h₇ (g, 1) f = W.pairWeilRep s s' 1 b h₄ h₇ (g, 1) f := by
  simp only [pairWeilRep_apply, pairCharacter_apply, map_one, OneMemClass.coe_one, one_mul]

/-- Pointwise bound on `‖conj (r • θ₀)(ω_{a,b}(g′, x) f′) · (r • θ₀)(ω_{a,b}(g, x) f)‖ₑ` from a
bound on `Θ(ω_split(1, x) d)` at the doubled datum `d`. -/
private theorem enorm_conj_smul_mul_le [DecidableEq (InfinitePlace E)]
    {u : (IsDedekindDomain.FiniteAdeleRing.integralAdeles (𝓞 E) E)ˣ} (hu : star u * u = -1)
    {c : ℂ} {θ₀ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ}
    {Θ : W.spaceOfData (pairSigns s' (Sum.elim s (-s))) →L[ℂ] ℂ}
    (hc : ∀ f' f, Θ (W.doubledDatum hu c f' f) = conj (θ₀ f') * θ₀ f)
    {N : adelicUnitaryGroup E s' → ℝ≥0∞}
    (hker : ∀ (x : adelicUnitaryGroup E s') (d : W.spaceOfData (pairSigns s' (Sum.elim s (-s)))),
      ‖Θ (W.splitWeilRep (Sum.elim s (-s)) s' h₄ h₇ (1, x) d)‖ₑ ≤ N x * ‖d‖ₑ)
    (r : ℂ) (a b : normOneAutomorphicCharacters E) (f' f : W.spaceOfData (pairSigns s' s))
    (g' g : adelicUnitaryGroup E s) (x : adelicUnitaryGroup E s') :
    ‖conj ((r • θ₀) (W.pairWeilRep s s' a b h₄ h₇ (g', x) f')) *
      (r • θ₀) (W.pairWeilRep s s' a b h₄ h₇ (g, x) f)‖ₑ ≤
      ‖r‖ₑ ^ 2 * (N x * ‖W.doubledDatum hu c (W.pairWeilRep s s' 1 b h₄ h₇ (g', 1) f')
        (W.pairWeilRep s s' 1 b h₄ h₇ (g, 1) f)‖ₑ) := by
  have hsplit : Θ (W.splitWeilRep (Sum.elim s (-s)) s' h₄ h₇ (1, x)
      (W.doubledDatum hu c (W.pairWeilRep s s' 1 b h₄ h₇ (g', 1) f')
        (W.pairWeilRep s s' 1 b h₄ h₇ (g, 1) f))) =
      conj (θ₀ (W.pairWeilRep s s' a b h₄ h₇ (g', x) f')) *
        θ₀ (W.pairWeilRep s s' a b h₄ h₇ (g, x) f) := by
    simpa only [W.pairWeilRep_mk_one_eq h₄ h₇ a b] using
      W.apply_splitWeilRep_doubledDatum hu h₄ h₇ hc a b f' f g' g x
  have hscale :
      conj ((r • θ₀) (W.pairWeilRep s s' a b h₄ h₇ (g', x) f')) *
        (r • θ₀) (W.pairWeilRep s s' a b h₄ h₇ (g, x) f) =
      (conj r * r) * (conj (θ₀ (W.pairWeilRep s s' a b h₄ h₇ (g', x) f')) *
        θ₀ (W.pairWeilRep s s' a b h₄ h₇ (g, x) f)) := by
    simp only [_root_.smul_apply, smul_eq_mul, map_mul]
    ring
  rw [hscale, ← hsplit, eNorm_mul, eNorm_mul, ← ofReal_norm, RCLike.norm_conj, ofReal_norm, ← sq]
  exact mul_le_mul_right (hker x _) _

/-- **Uniform integral bound for the doubling kernel in Weil's range.** Let `θ` be a continuous
linear form on `𝒮(Hom(V, T))` invariant under the rational vectors, `μ` a left-invariant measure on
`G(s′)` finite on compact sets, and suppose `2 |n| < |n′|` whenever `n′` is nonempty. Then there
is a finite `C` (depending only on `V`, `T`, `W`, `θ`, `μ`) such that for all characters `a`, `b`,
all data `f′`, `f`, and all `g′`, `g ∈ G(s)`,
`∫⁻ x, ‖conj θ(ω_{a,b}(g′, x) f′) · θ(ω_{a,b}(g, x) f)‖ₑ ∂(cutoffMeasure μ) ≤
  C · ‖ω_{1,b}(g′, 1) f′‖ₑ · ‖ω_{1,b}(g, 1) f‖ₑ`. -/
theorem exists_lintegral_enorm_conj_mul_le
    (V : FramedHermitianSpace E s) (T : FramedHermitianSpace E s')
    [MeasurableSpace (adelicUnitaryGroup E s')] [BorelSpace (adelicUnitaryGroup E s')]
    (μ : Measure (adelicUnitaryGroup E s')) [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ]
    {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ}
    (hθ : IsLatticeInvariant (V.hom T).rationalVectors θ)
    (hp : Nonempty n' → 2 * Fintype.card n < Fintype.card n') :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧
      ∀ (a b : normOneAutomorphicCharacters E) (f' f : W.spaceOfData (pairSigns s' s))
        (g' g : adelicUnitaryGroup E s),
        ∫⁻ x : adelicUnitaryGroup E s',
            ‖conj (θ (W.pairWeilRep s s' a b h₄ h₇ (g', x) f')) *
              θ (W.pairWeilRep s s' a b h₄ h₇ (g, x) f)‖ₑ
            ∂(T.rationalPoints.cutoffMeasure μ) ≤
          C * (‖W.pairWeilRep s s' 1 b h₄ h₇ (g', 1) f'‖ₑ *
            ‖W.pairWeilRep s s' 1 b h₄ h₇ (g, 1) f‖ₑ) := by
  have : DecidableEq (InfinitePlace E) := Classical.decEq _
  obtain ⟨u, hu⟩ := exists_star_mul_self_eq_neg_one h₄ h₇
  obtain ⟨ν, θ₀, _, _, hθ₀⟩ := W.exists_isProbabilityMeasure_isThetaFunctional (V.hom T)
  obtain ⟨r, rfl⟩ : ∃ r : ℂ, θ = r • θ₀ :=
    ⟨_, hθ₀.eq_smul (W.isSelfDualLattice_rationalVectors _) hθ⟩
  obtain ⟨ν₂, Θ, _, _, hΘ⟩ := W.exists_isProbabilityMeasure_isThetaFunctional
    ((V.sum (V.neg (coe_star_mul_self_eq_neg_one hu))).hom T)
  obtain ⟨c, -, hc⟩ := W.exists_norm_eq_one_apply_doubledDatum hu V T hθ₀ hΘ
  let P := V.graphSplitting (coe_star_mul_self_eq_neg_one hu) 1
  obtain ⟨N, hN_meas, hN_fin, hN⟩ :=
    P.exists_lintegral_ne_top_enorm_apply_splitWeilRep_normalizedTorus_le
      T W μ hΘ.isLatticeInvariant h₄ h₇ hp
  have hker (x : adelicUnitaryGroup E s') (d : W.spaceOfData (pairSigns s' (Sum.elim s (-s)))) :
      ‖Θ (W.splitWeilRep (Sum.elim s (-s)) s' h₄ h₇ (1, x) d)‖ₑ ≤ N x * ‖d‖ₑ := by
    simpa only [CompleteSplitting.normalizedTorus_zero, ContinuousLinearMap.one_def,
      ContinuousLinearMap.id_apply] using hN x 0 d
  let D := W.doubledDatum (s := s) (s' := s') hu c
  refine ⟨‖r‖ₑ ^ 2 * (∫⁻ x, N x ∂(T.rationalPoints.cutoffMeasure μ)) * ‖D‖ₑ,
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top eNorm_ne_top) hN_fin) eNorm_ne_top,
    fun a b f' f g' g ↦ ?_⟩
  let d := D (W.pairWeilRep s s' 1 b h₄ h₇ (g', 1) f') (W.pairWeilRep s s' 1 b h₄ h₇ (g, 1) f)
  have hd : ‖d‖ₑ ≤ ‖D‖ₑ *
      (‖W.pairWeilRep s s' 1 b h₄ h₇ (g', 1) f'‖ₑ *
        ‖W.pairWeilRep s s' 1 b h₄ h₇ (g, 1) f‖ₑ) :=
    (le_opENorm₂ D ..).trans_eq (mul_assoc ..)
  calc ∫⁻ x, ‖conj ((r • θ₀) (W.pairWeilRep s s' a b h₄ h₇ (g', x) f')) *
          (r • θ₀) (W.pairWeilRep s s' a b h₄ h₇ (g, x) f)‖ₑ
          ∂(T.rationalPoints.cutoffMeasure μ)
      ≤ ∫⁻ x, ‖r‖ₑ ^ 2 * (N x * ‖d‖ₑ) ∂(T.rationalPoints.cutoffMeasure μ) :=
        lintegral_mono (W.enorm_conj_smul_mul_le h₄ h₇ hu hc hker r a b f' f g' g)
    _ = ‖r‖ₑ ^ 2 * ((∫⁻ x, N x ∂(T.rationalPoints.cutoffMeasure μ)) * ‖d‖ₑ) := by
        rw [lintegral_const_mul _ (hN_meas.mul_const _), lintegral_mul_const _ hN_meas]
    _ ≤ ‖r‖ₑ ^ 2 * (∫⁻ x, N x ∂(T.rationalPoints.cutoffMeasure μ)) * ‖D‖ₑ *
        (‖W.pairWeilRep s s' 1 b h₄ h₇ (g', 1) f'‖ₑ *
          ‖W.pairWeilRep s s' 1 b h₄ h₇ (g, 1) f‖ₑ) := by
        grw [hd]
        simp only [mul_assoc]
        exact le_rfl

include h₄ h₇ in
/-- At `x = 0`, the uniform torus bound gives a summable majorant for the operator norms of the
Lagrangian zero terms. -/
private theorem exists_summable_norm_zeroTerm_le {p : Type*} [Fintype p] [DecidableEq p]
    {V : FramedHermitianSpace E s} (P : CompleteSplitting V.gram p)
    (T : FramedHermitianSpace E s')
    {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ}
    (hθ : IsLatticeInvariant (V.hom T).rationalVectors θ)
    (hm : 2 * Fintype.card p < Fintype.card n') :
    ∃ M : {L : Submodule E (n → E) // V.gram.IsLagrangian L} → ℝ≥0, Summable M ∧
      ∀ L, ‖L.property.zeroTerm T W θ‖ ≤ M L := by
  obtain ⟨M, hM_sum, hM⟩ :=
    P.exists_summable_norm_zeroTerm_comp_normalizedTorus_le T W hθ h₄ h₇ hm
  refine ⟨M, hM_sum, fun L ↦ ContinuousLinearMap.opNorm_le_bound _ (NNReal.coe_nonneg _) fun x ↦ ?_⟩
  calc ‖L.property.zeroTerm T W θ x‖
      = ‖(L.property.zeroTerm T W θ ∘L P.normalizedTorus W s' h₄ h₇ 0) x‖ := by
        rw [ContinuousLinearMap.comp_apply, CompleteSplitting.normalizedTorus_zero,
          one_apply_eq_self]
    _ ≤ ‖L.property.zeroTerm T W θ ∘L P.normalizedTorus W s' h₄ h₇ 0‖ * ‖x‖ := le_opNorm _ x
    _ ≤ M L * ‖x‖ := mul_le_mul_of_nonneg_right (hM L 0) (norm_nonneg x)

/-- Reindexing the sum of matrix coefficients over `Γ_V` as the sum of zero terms along the graph
Lagrangians of `V ⊕ V⁻`. -/
private theorem tsum_enorm_weilMatrixCoeff_eq_tsum_zeroTerm [DecidableEq (InfinitePlace E)]
    {u : (IsDedekindDomain.FiniteAdeleRing.integralAdeles (𝓞 E) E)ˣ} (hu : star u * u = -1)
    (V : FramedHermitianSpace E s) (T : FramedHermitianSpace E s')
    {ν : Measure (((n' × n → InfiniteAdeleRing E) × (n' × n → 𝔸ᶠ[E])) ⧸
      (V.hom T).rationalVectors.range)} [IsProbabilityMeasure ν] [ν.IsAddRightInvariant]
    {θ₀ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ}
    (hθ₀ : IsThetaFunctional (V.hom T).rationalVectors ν θ₀)
    {Θ : W.spaceOfData (pairSigns s' (Sum.elim s (-s))) →L[ℂ] ℂ}
    {c : ℂ} (hc : ∀ f' f, Θ (W.doubledDatum hu c f' f) = conj (θ₀ f') * θ₀ f)
    (b : normOneAutomorphicCharacters E) (f' f : W.spaceOfData (pairSigns s' s))
    (g' g : adelicUnitaryGroup E s) :
    ∑' γ : V.rationalPoints,
        ‖W.weilMatrixCoeff s s' b h₄ h₇ f f' (g'⁻¹ * ((γ : adelicUnitaryGroup E s) * g))‖ₑ =
      ∑' δ : unitaryGroupOf V.gram,
        ‖(V.graphSplitting (coe_star_mul_self_eq_neg_one hu) δ).isLagrangian_lagrangian.zeroTerm
          T W Θ (W.doubledDatum hu c (W.pairWeilRep s s' 1 b h₄ h₇ (g', 1) f')
            (W.pairWeilRep s s' 1 b h₄ h₇ (g, 1) f))‖ₑ := by
  let e : unitaryGroupOf V.gram ≃ V.rationalPoints :=
    (unitaryGroupOf.negInvEquiv V.gram).trans
      ((MonoidHom.ofInjective V.rationalEmbedding_injective).trans
        (MulEquiv.subgroupCongr V.rationalPoints_def.symm)).toEquiv
  rw [← e.tsum_eq]
  refine tsum_congr fun δ ↦ ?_
  have hδε : ((δ : GL n E) : Matrix n n E) *
      (((unitaryGroupOf.negInvEquiv V.gram δ : GL n E) : Matrix n n E)) = -1 := by
    rw [unitaryGroupOf.coe_negInvEquiv, Units.val_neg, Matrix.mul_neg, Units.mul_inv]
  have hzero := W.zeroTerm_graphSplitting_doubledDatum_pairWeilRep hu h₄ h₇ 1 b hθ₀ hc
    hδε f' f g' g
  rw [← W.weilMatrixCoeff_def s s' b h₄ h₇] at hzero
  exact congrArg ENorm.eNorm hzero.symm

/-- The `Nonempty n` case of `exists_tsum_enorm_weilMatrixCoeff_le`. -/
private theorem exists_tsum_enorm_weilMatrixCoeff_le_of_nonempty
    (V : FramedHermitianSpace E s) (s' : n' → ℤˣ)
    (h_rank : 2 * Fintype.card n < Fintype.card n') :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧
      ∀ (b : normOneAutomorphicCharacters E) (f' f : W.spaceOfData (pairSigns s' s))
        (g' g : adelicUnitaryGroup E s),
        ∑' γ : V.rationalPoints,
            ‖W.weilMatrixCoeff s s' b h₄ h₇ f f' (g'⁻¹ * ((γ : adelicUnitaryGroup E s) * g))‖ₑ ≤
          C * (‖W.pairWeilRep s s' 1 b h₄ h₇ (g', 1) f'‖ₑ *
            ‖W.pairWeilRep s s' 1 b h₄ h₇ (g, 1) f‖ₑ) := by
  have : DecidableEq (InfinitePlace E) := Classical.decEq _
  obtain ⟨u, hu⟩ := exists_star_mul_self_eq_neg_one h₄ h₇
  obtain ⟨T⟩ := FramedHermitianSpace.nonempty_of_isPrimitiveRoot h₄ h₇ s'
  obtain ⟨ν, θ₀, _, _, hθ₀⟩ := W.exists_isProbabilityMeasure_isThetaFunctional (V.hom T)
  obtain ⟨ν₂, Θ, _, _, hΘ⟩ := W.exists_isProbabilityMeasure_isThetaFunctional
    ((V.sum (V.neg (coe_star_mul_self_eq_neg_one hu))).hom T)
  obtain ⟨c, -, hc⟩ := W.exists_norm_eq_one_apply_doubledDatum hu V T hθ₀ hΘ
  obtain ⟨M, hM_sum, hM⟩ := W.exists_summable_norm_zeroTerm_le h₄ h₇
    (V.graphSplitting (coe_star_mul_self_eq_neg_one hu) 1) T hΘ.isLatticeInvariant h_rank
  let lagMap : unitaryGroupOf V.gram →
      {L : Submodule E (n ⊕ n → E) //
        (V.sum (V.neg (coe_star_mul_self_eq_neg_one hu))).gram.IsLagrangian L} :=
    fun δ ↦ ⟨(V.graphSplitting (coe_star_mul_self_eq_neg_one hu) δ).lagrangian,
      (V.graphSplitting (coe_star_mul_self_eq_neg_one hu) δ).isLagrangian_lagrangian⟩
  have hlag_inj : Function.Injective lagMap := fun δ₁ δ₂ h ↦
    V.lagrangian_graphSplitting_injective (coe_star_mul_self_eq_neg_one hu)
      (congrArg Subtype.val h)
  set Z : ℝ≥0∞ := ∑' δ : unitaryGroupOf V.gram, (M (lagMap δ) : ℝ≥0∞)
  have hZ : Z ≠ ∞ :=
    ((tsum_comp_le_tsum_of_injective hlag_inj fun L ↦ (M L : ℝ≥0∞)).trans_lt
      (ENNReal.tsum_coe_ne_top_iff_summable.2 hM_sum).lt_top).ne
  let D := W.doubledDatum (s := s) (s' := s') hu c
  refine ⟨Z * ‖D‖ₑ, ENNReal.mul_ne_top hZ eNorm_ne_top, fun b f' f g' g ↦ ?_⟩
  let d := D (W.pairWeilRep s s' 1 b h₄ h₇ (g', 1) f') (W.pairWeilRep s s' 1 b h₄ h₇ (g, 1) f)
  have hd : ‖d‖ₑ ≤ ‖D‖ₑ *
      (‖W.pairWeilRep s s' 1 b h₄ h₇ (g', 1) f'‖ₑ *
        ‖W.pairWeilRep s s' 1 b h₄ h₇ (g, 1) f‖ₑ) :=
    (le_opENorm₂ D ..).trans_eq (mul_assoc ..)
  calc ∑' γ : V.rationalPoints,
          ‖W.weilMatrixCoeff s s' b h₄ h₇ f f' (g'⁻¹ * ((γ : adelicUnitaryGroup E s) * g))‖ₑ
      = ∑' δ : unitaryGroupOf V.gram,
          ‖(V.graphSplitting (coe_star_mul_self_eq_neg_one hu) δ).isLagrangian_lagrangian.zeroTerm
            T W Θ d‖ₑ :=
        W.tsum_enorm_weilMatrixCoeff_eq_tsum_zeroTerm h₄ h₇ hu V T hθ₀ hc b f' f g' g
    _ ≤ Z * ‖d‖ₑ := by
        rw [← ENNReal.tsum_mul_right]
        refine tsum_le_tsum fun δ ↦ ?_
        rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
        exact ENNReal.ofReal_le_ofReal
          ((le_opNorm _ d).trans (mul_le_mul_of_nonneg_right (hM (lagMap δ)) (norm_nonneg d)))
    _ ≤ Z * ‖D‖ₑ *
        (‖W.pairWeilRep s s' 1 b h₄ h₇ (g', 1) f'‖ₑ *
          ‖W.pairWeilRep s s' 1 b h₄ h₇ (g, 1) f‖ₑ) := by
        grw [hd]
        simp only [mul_assoc]
        exact le_rfl

/-- **Uniform rational-sum bound for matrix coefficients in Weil's range.** Suppose
`2 |n| < |n′|` whenever `n` is nonempty. Then there is a finite `C` (depending only on `V`, `s′`,
`W`) such that for every character `b`, all data `f′`, `f`, and all `g′`, `g ∈ G(s)`,
`∑' γ : Γ_V, ‖c_b(f, f′; g′⁻¹ γ g)‖ₑ ≤ C · ‖ω_{1,b}(g′, 1) f′‖ₑ · ‖ω_{1,b}(g, 1) f‖ₑ`. -/
theorem exists_tsum_enorm_weilMatrixCoeff_le
    (V : FramedHermitianSpace E s) (s' : n' → ℤˣ)
    (h_rank : Nonempty n → 2 * Fintype.card n < Fintype.card n') :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧
      ∀ (b : normOneAutomorphicCharacters E) (f' f : W.spaceOfData (pairSigns s' s))
        (g' g : adelicUnitaryGroup E s),
        ∑' γ : V.rationalPoints,
            ‖W.weilMatrixCoeff s s' b h₄ h₇ f f' (g'⁻¹ * ((γ : adelicUnitaryGroup E s) * g))‖ₑ ≤
          C * (‖W.pairWeilRep s s' 1 b h₄ h₇ (g', 1) f'‖ₑ *
            ‖W.pairWeilRep s s' 1 b h₄ h₇ (g, 1) f‖ₑ) := by
  by_cases hn : Nonempty n
  · exact W.exists_tsum_enorm_weilMatrixCoeff_le_of_nonempty h₄ h₇ V s' (h_rank hn)
  · -- When `n` is empty, `G(s)` and `Γ_V` are subsingletons, so the sum has a single term.
    have : IsEmpty n := not_nonempty_iff.1 hn
    refine ⟨‖(innerSL : W.spaceOfData (pairSigns s' s) →L⋆[ℂ]
        W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ)‖ₑ, eNorm_ne_top, fun b f' f g' g ↦ ?_⟩
    rw [tsum_eq_single (1 : V.rationalPoints)
      (fun γ hγ ↦ absurd (Subsingleton.elim γ 1) hγ)]
    have hg' : g' = 1 := Subsingleton.elim _ _
    have hg : g = 1 := Subsingleton.elim _ _
    rw [hg', hg, OneMemClass.coe_one, inv_one, one_mul, one_mul, weilMatrixCoeff_one,
      Prod.mk_one_one, map_one, one_apply_eq_self, one_apply_eq_self]
    exact (le_opENorm₂ innerSL f' f).trans_eq (mul_assoc ..)

/-- **Uniform doubling bounds in Weil's range.** Let `θ` be a continuous linear form on
`𝒮(Hom(V, T))` invariant under the rational vectors, `μ` a left-invariant measure on `G(s′)`
finite on compact sets, and suppose `2 |n| < |n′|` whenever `n` is nonempty. Then there is a
finite `C` (depending only on `V`, `T`, `W`, `θ`, `μ`) such that for all characters `a`, `b`, all
data `f′`, `f`, and all `g′`, `g ∈ G(s)`, both
`∫⁻ x, ‖conj θ(ω_{a,b}(g′, x) f′) · θ(ω_{a,b}(g, x) f)‖ₑ ∂(cutoffMeasure μ)` and
`∑' γ : Γ_V, ‖c_b(f, f′; g′⁻¹ γ g)‖ₑ` are at most
`C · ‖ω_{1,b}(g′, 1) f′‖ₑ · ‖ω_{1,b}(g, 1) f‖ₑ`. -/
theorem exists_doubling_bound
    (V : FramedHermitianSpace E s) (T : FramedHermitianSpace E s')
    [MeasurableSpace (adelicUnitaryGroup E s')] [BorelSpace (adelicUnitaryGroup E s')]
    (μ : Measure (adelicUnitaryGroup E s')) [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ]
    {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ}
    (hθ : IsLatticeInvariant (V.hom T).rationalVectors θ)
    (h_rank : Nonempty n → 2 * Fintype.card n < Fintype.card n') :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧
      ∀ (a b : normOneAutomorphicCharacters E) (f' f : W.spaceOfData (pairSigns s' s))
        (g' g : adelicUnitaryGroup E s),
        ∫⁻ x : adelicUnitaryGroup E s',
            ‖conj (θ (W.pairWeilRep s s' a b h₄ h₇ (g', x) f')) *
              θ (W.pairWeilRep s s' a b h₄ h₇ (g, x) f)‖ₑ
            ∂(T.rationalPoints.cutoffMeasure μ) ≤
          C * (‖W.pairWeilRep s s' 1 b h₄ h₇ (g', 1) f'‖ₑ *
            ‖W.pairWeilRep s s' 1 b h₄ h₇ (g, 1) f‖ₑ) ∧
        ∑' γ : V.rationalPoints,
            ‖W.weilMatrixCoeff s s' b h₄ h₇ f f' (g'⁻¹ * ((γ : adelicUnitaryGroup E s) * g))‖ₑ ≤
          C * (‖W.pairWeilRep s s' 1 b h₄ h₇ (g', 1) f'‖ₑ *
            ‖W.pairWeilRep s s' 1 b h₄ h₇ (g, 1) f‖ₑ) := by
  have hp : Nonempty n' → 2 * Fintype.card n < Fintype.card n' := fun hn' ↦ by
    by_cases hn : Nonempty n
    · exact h_rank hn
    · have : IsEmpty n := not_nonempty_iff.1 hn
      simpa using Fintype.card_pos_iff.2 hn'
  obtain ⟨C₁, hC₁, h₁⟩ := W.exists_lintegral_enorm_conj_mul_le h₄ h₇ V T μ hθ hp
  obtain ⟨C₂, hC₂, h₂⟩ := W.exists_tsum_enorm_weilMatrixCoeff_le h₄ h₇ V s' h_rank
  refine ⟨max C₁ C₂, by simp [hC₁, hC₂], fun a b f' f g' g ↦
    ⟨(h₁ a b f' f g' g).trans (by gcongr; exact le_max_left ..),
     (h₂ b f' f g' g).trans (by gcongr; exact le_max_right ..)⟩⟩

end TauCeti.WeilData
