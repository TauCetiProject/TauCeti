/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.Weighted.Cluster.Gaussian.Model.MeasureMap.Derivative
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import TauCeti.Analysis.BoundedVariation.Weighted.Cluster.Gaussian.Model.CellTail

/-!
# The measure map of the canonical Gaussian model clusters is a diffeomorphism

Let `Ψ(x) = γ(x + Ω^m)` be the measure map of the canonical model clusters
(`TauCeti.modelMeasureMap`) on the tangent space `simplexTangent (Fin q)` of the probability
simplex. For `2 ≤ q` this file proves that `Ψ` is a diffeomorphism onto the open simplex
`{v | v_i > 0 for all i, Σ_i v_i = 1}`:

* the derivative `−L_{A^m(x)}/√2` is injective on the tangent space, since the model interface
  areas are positive and so `⟨a, L_{A^m(x)} a⟩ = Σ_{i<j} A^m_ij(x) (a_i − a_j)²` is positive for
  `a ≠ 0` (`TauCeti.inner_interfaceOperator_modelInterfaceArea_pos`);
* the image is the open simplex (`TauCeti.range_modelMeasureMap`), so every vector of positive
  numbers with sum `1` is the vector of cell measures of exactly one translated model cluster
  (`TauCeti.existsUnique_modelMeasureMap_eq`);
* the inverse is `C^∞` on the open simplex (`TauCeti.contDiffOn_invFun_modelMeasureMap`).

The image lies in the open simplex, which is connected, and is open there by the inverse function
theorem. It is also relatively closed: if the measures `Ψ_i(x)` are bounded below by a positive
number, then every coordinate `x_i` is bounded above, since the measure of `x + Ω^m_i` tends to `0`
when `x_i → ∞`. The coordinates have sum zero, so `x` stays in a compact set.

## References

* E. Milman, J. Neeman, *The Gaussian double-bubble and multi-bubble conjectures*,
  Ann. of Math. (2022), Lemma 2.1.
-/

public section

noncomputable section

open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace TauCeti

variable {q : ℕ}

/-! ### The derivative is invertible -/

/-- **The interface operator of the model areas is positive definite on the tangent space.** For
`2 ≤ q`, every apex `x` and every nonzero `a` with coordinate sum `0`, `⟨a, L_{A^m(x)} a⟩ > 0`. -/
theorem inner_interfaceOperator_modelInterfaceArea_pos (hq : 2 ≤ q) (x : simplexTangent (Fin q))
    {a : EuclideanSpace ℝ (Fin q)} (ha : a ∈ simplexTangent (Fin q)) (ha0 : a ≠ 0) :
    0 < ⟪a, interfaceOperator q (fun i j => (modelInterfaceArea q i j x).toReal) a⟫ := by
  have : NeZero q := ⟨by omega⟩
  exact inner_interfaceOperator_self_pos (fun _ _ _ => ENNReal.toReal_nonneg)
    SimpleGraph.connected_top (fun _ _ hij _ => toReal_modelInterfaceArea_pos hq x hij.ne) ha ha0

/-- The measure map followed by the orthogonal projection onto the tangent space has an invertible
derivative at every apex. -/
private theorem exists_hasStrictFDerivAt_equiv (hq : 2 ≤ q) (x : simplexTangent (Fin q)) :
    ∃ A : simplexTangent (Fin q) ≃L[ℝ] simplexTangent (Fin q),
      HasStrictFDerivAt
        (fun y => (simplexTangent (Fin q)).orthogonalProjectionOnto (modelMeasureMap q y))
        (A : simplexTangent (Fin q) →L[ℝ] simplexTangent (Fin q)) x := by
  set P := (simplexTangent (Fin q)).orthogonalProjectionOnto
  set LA := interfaceOperator q fun i j => (modelInterfaceArea q i j x).toReal
  set L := P.comp (-(√2)⁻¹ • LA.comp (simplexTangent (Fin q)).subtypeL)
  have hL : HasStrictFDerivAt (fun y => P (modelMeasureMap q y)) L x :=
    P.hasStrictFDerivAt.comp x ((contDiff_modelMeasureMap q).contDiffAt.hasStrictFDerivAt
      (hasFDerivAt_modelMeasureMap hq x) (by simp))
  have hinj : Function.Injective L.toLinearMap := by
    refine LinearMap.ker_eq_bot.1 ((Submodule.eq_bot_iff _).2 fun w hw => ?_)
    by_contra hw0
    have hpos := inner_interfaceOperator_modelInterfaceArea_pos hq x w.property
      (by simpa using hw0)
    have h0 : ⟪w, L w⟫ = 0 := by
      rw [show L w = 0 from hw, inner_zero_right]
    have h1 : ⟪w, L w⟫ = -(√2)⁻¹ * ⟪(w : EuclideanSpace ℝ (Fin q)), LA w⟫ := by
      rw [← real_inner_smul_right]
      exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left w _
    have h2 : (0 : ℝ) < (√2)⁻¹ := by positivity
    nlinarith [mul_pos h2 hpos]
  let A := (LinearEquiv.ofInjectiveEndo L.toLinearMap hinj).toContinuousLinearEquiv
  have hA : (A : simplexTangent (Fin q) →L[ℝ] simplexTangent (Fin q)) = L := by
    ext1 w
    rfl
  exact ⟨A, hA ▸ hL⟩

/-! ### The image -/

/-- The apexes at which every cell measure is at least a given positive number lie in a compact
set. -/
private theorem exists_isCompact_of_le_modelMeasureMap (hq : 2 ≤ q) {ε : Fin q → ℝ}
    (hε : ∀ i, 0 < ε i) :
    ∃ K : Set (simplexTangent (Fin q)), IsCompact K ∧
      ∀ x, (∀ i, ε i < modelMeasureMap q x i) → x ∈ K := by
  have h (i : Fin q) : ∃ R : ℝ, ∀ x : simplexTangent (Fin q), R ≤ x.val i →
      modelMeasureMap q x i < ε i := by
    have ht := tendsto_measureReal_stdGaussian_translatedModelCell hq
      (l := comap (fun x : simplexTangent (Fin q) => x.val i) atTop) (x := id) i tendsto_comap
    obtain ⟨s, hs, hsub⟩ := mem_comap.1 (ht.eventually_lt_const (hε i))
    obtain ⟨R, hR⟩ := mem_atTop_sets.1 hs
    exact ⟨R, fun x hx => by simpa [measureReal_def] using hsub (hR _ hx)⟩
  choose R hR using h
  set M := ∑ i, |R i|
  let e : simplexTangent (Fin q) →ₗ[ℝ] (Fin q → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin q → ℝ)).toLinearMap ∘ₗ (simplexTangent (Fin q)).subtype
  have he : IsClosedEmbedding e := LinearMap.isClosedEmbedding_of_injective
    (LinearMap.ker_eq_bot.2 ((WithLp.linearEquiv 2 ℝ (Fin q → ℝ)).injective.comp
      Subtype.val_injective))
  refine ⟨e ⁻¹' Icc (fun _ => -(q * M)) fun _ => M, he.isCompact_preimage isCompact_Icc,
    fun x hx => ?_⟩
  have hle (i : Fin q) : x.val i ≤ M := by
    have h1 : x.val i < R i := lt_of_not_ge fun h => lt_asymm (hx i) (hR i x h)
    exact (h1.le.trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun i => |R i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  refine ⟨fun i => ?_, hle⟩
  -- The coordinates have sum zero, so an upper bound for all of them gives a lower bound.
  change -(q * M) ≤ x.val i
  have hs := mem_simplexTangent.1 x.property
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hs
  have h2 : ∑ j ∈ Finset.univ.erase i, x.val j ≤ q * M := calc
    _ ≤ (Finset.univ.erase i).card • M := Finset.sum_le_card_nsmul _ _ _ fun j _ => hle j
    _ ≤ q * M := by
      rw [nsmul_eq_mul]
      gcongr
      simp
  linarith

/-- The vectors of the tangent space whose translate by `c` has positive coordinates form a
preconnected set. -/
private theorem isPreconnected_setOf_forall_add_pos (c : EuclideanSpace ℝ (Fin q)) :
    IsPreconnected {t : simplexTangent (Fin q) | ∀ i, 0 < (t.val + c) i} := by
  refine Convex.isPreconnected ?_
  simp only [ofPred_forall]
  refine convex_iInter fun i => ?_
  intro s hs t ht a b ha hb hab
  simp only [mem_ofPred_eq, PiLp.add_apply, Submodule.coe_add, Submodule.coe_smul,
    PiLp.smul_apply, smul_eq_mul] at hs ht ⊢
  have h : a * s.val i + b * t.val i + c i = a * (s.val i + c i) + b * (t.val i + c i) := by
    linear_combination (-c i) * hab
  rw [h]
  rcases ha.eq_or_lt with rfl | ha
  · have : b = 1 := by linarith
    simpa [this] using ht
  · nlinarith [mul_pos ha hs, mul_nonneg hb ht.le]

/-- **The image of the measure map is the open simplex.** For `2 ≤ q`, the vectors of cell measures
of the translated model clusters are exactly the vectors of positive numbers with sum `1`. -/
theorem range_modelMeasureMap (hq : 2 ≤ q) :
    range (modelMeasureMap q) = {v | (∀ i, 0 < v i) ∧ ∑ i, v i = 1} := by
  have hq0 : 0 < q := two_pos.trans_le hq
  refine Subset.antisymm (range_subset_iff.2 fun x =>
    ⟨modelMeasureMap_pos x, sum_modelMeasureMap hq0 x⟩) ?_
  -- Translate `Ψ` to a map of the tangent space to itself.
  let c := modelMeasureMap q 0
  have hmem (v : EuclideanSpace ℝ (Fin q)) (hv : ∑ i, v i = 1) :
      v - c ∈ simplexTangent (Fin q) := by
    rw [mem_simplexTangent]
    simp [Finset.sum_sub_distrib, hv, c, sum_modelMeasureMap hq0, -modelMeasureMap_apply]
  let Φ : simplexTangent (Fin q) → simplexTangent (Fin q) := fun x =>
    ⟨modelMeasureMap q x - c, hmem _ (sum_modelMeasureMap hq0 x)⟩
  let P := (simplexTangent (Fin q)).orthogonalProjectionOnto
  have hΦP : Φ = fun x => P (modelMeasureMap q x) - P c := by
    funext x
    rw [← map_sub]
    exact ((simplexTangent (Fin q)).orthogonalProjectionOnto_mem_subspace_eq_self (Φ x)).symm
  have hΦ : Continuous Φ :=
    ((contDiff_modelMeasureMap q).continuous.sub continuous_const).subtype_mk _
  have hopen : IsOpen (range Φ) := by
    choose A hA using exists_hasStrictFDerivAt_equiv hq
    rw [hΦP]
    exact ((Homeomorph.subRight (P c)).isOpenMap.comp
      (isOpenMap_of_hasStrictFDerivAt_equiv hA)).isOpen_range
  let S : Set (simplexTangent (Fin q)) := {t | ∀ i, 0 < (t.val + c) i}
  have hS : IsPreconnected S := isPreconnected_setOf_forall_add_pos c
  have hsub : S ⊆ range Φ := by
    refine hS.subset_of_closure_inter_subset hopen ⟨0, fun i => ?_, 0, ?_⟩ ?_
    · simpa [c, -modelMeasureMap_apply] using modelMeasureMap_pos (0 : simplexTangent (Fin q)) i
    · exact Subtype.ext (sub_self c)
    rintro v ⟨hv, hvS⟩
    obtain ⟨K, hK, hKsub⟩ := exists_isCompact_of_le_modelMeasureMap hq
      (ε := fun i => (v.val + c) i / 2) fun i => half_pos (hvS i)
    let N : Set (simplexTangent (Fin q)) := {t | ∀ i, (v.val + c) i / 2 < (t.val + c) i}
    have hN : IsOpen N := by
      simp only [N, ofPred_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (by fun_prop)
    have h1 : N ∩ range Φ ⊆ Φ '' K := by
      rintro _ ⟨ht, x, rfl⟩
      exact ⟨x, hKsub x fun i => by simpa [Φ, -modelMeasureMap_apply] using ht i, rfl⟩
    have h2 := closure_mono h1 (hN.inter_closure ⟨fun i => half_lt_self (hvS i), hv⟩)
    rw [(hK.image hΦ).isClosed.closure_eq] at h2
    exact image_subset_range _ _ h2
  rintro v ⟨hv, hv1⟩
  obtain ⟨x, hx⟩ := hsub (show (⟨v - c, hmem v hv1⟩ : simplexTangent (Fin q)) ∈ S from
    fun i => by simpa using hv i)
  exact ⟨x, sub_left_injective (congrArg Subtype.val hx)⟩

/-- For `2 ≤ q`, every vector of positive numbers with sum `1` is the vector of cell measures of
exactly one translated model cluster. -/
theorem existsUnique_modelMeasureMap_eq (hq : 2 ≤ q) {v : EuclideanSpace ℝ (Fin q)}
    (hv : ∀ i, 0 < v i) (hv1 : ∑ i, v i = 1) : ∃! x, modelMeasureMap q x = v := by
  obtain ⟨x, hx⟩ := (range_modelMeasureMap hq).ge ⟨hv, hv1⟩
  exact ⟨x, hx, fun y hy => modelMeasureMap_injective q (hy.trans hx.symm)⟩

/-! ### The inverse -/

/-- **The inverse of the measure map is `C^∞`** on the open simplex, for `2 ≤ q`. -/
theorem contDiffOn_invFun_modelMeasureMap (hq : 2 ≤ q) :
    ContDiffOn ℝ ∞ (Function.invFun (modelMeasureMap q)) {v | (∀ i, 0 < v i) ∧ ∑ i, v i = 1} := by
  have hq0 : 0 < q := two_pos.trans_le hq
  have hinv := Function.leftInverse_invFun (modelMeasureMap_injective q)
  let P := (simplexTangent (Fin q)).orthogonalProjectionOnto
  intro v hv
  obtain ⟨x, rfl⟩ := (range_modelMeasureMap hq).ge hv
  obtain ⟨A, hA⟩ := exists_hasStrictFDerivAt_equiv hq x
  have hF : ContDiffAt ℝ ∞ (fun y => P (modelMeasureMap q y)) x :=
    P.contDiff.contDiffAt.comp x (contDiff_modelMeasureMap q).contDiffAt
  let g := hF.localInverse hA.hasFDerivAt (by simp)
  have hg : ContDiffAt ℝ ∞ (fun w => g (P w)) (modelMeasureMap q x) :=
    (hF.to_localInverse hA.hasFDerivAt (by simp)).comp (modelMeasureMap q x)
      P.contDiff.contDiffAt
  -- Points of the open simplex with the same projection to the tangent space are equal.
  have hP {w w' : EuclideanSpace ℝ (Fin q)} (hw : ∑ i, w i = 1) (hw' : ∑ i, w' i = 1)
      (h : P w = P w') : w = w' := by
    have hmem : w - w' ∈ simplexTangent (Fin q) := by
      rw [mem_simplexTangent]
      simp [Finset.sum_sub_distrib, hw, hw']
    have h0 : P (w - w') = 0 := by rw [map_sub, h, sub_self]
    have h1 := (simplexTangent (Fin q)).orthogonalProjectionOnto_mem_subspace_eq_self
      ⟨w - w', hmem⟩
    exact sub_eq_zero.1 (congrArg Subtype.val (h1.symm.trans h0))
  have hev : ∀ᶠ w in 𝓝 (modelMeasureMap q x), P (modelMeasureMap q (g (P w))) = P w :=
    P.continuous.continuousAt.eventually
      ((hF.hasStrictFDerivAt hA.hasFDerivAt (by simp)).eventually_right_inverse)
  have heq {w : EuclideanSpace ℝ (Fin q)} (hw : ∑ i, w i = 1)
      (h : P (modelMeasureMap q (g (P w))) = P w) :
      Function.invFun (modelMeasureMap q) w = g (P w) := by
    rw [← hP (sum_modelMeasureMap hq0 _) hw h, hinv]
    rw [hP (sum_modelMeasureMap hq0 _) hw h]
  refine hg.contDiffWithinAt.congr_of_eventuallyEq ?_ (heq hv.2 hev.self_of_nhds)
  filter_upwards [hev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with w hw hwS
  exact heq hwS.2 hw

end TauCeti
