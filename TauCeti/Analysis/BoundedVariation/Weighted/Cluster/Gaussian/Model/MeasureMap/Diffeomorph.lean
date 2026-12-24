/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.Weighted.Cluster.Gaussian.Model.MeasureMap.Derivative
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import TauCeti.Analysis.BoundedVariation.Weighted.Cluster.Gaussian.Model.CellTail
import TauCeti.Analysis.BoundedVariation.Weighted.Cluster.Gaussian.Model.Perimeter

/-!
# The measure map of the canonical Gaussian model clusters is a diffeomorphism

Let `Ψ(x) = γ(x + Ω^m)` be the measure map of the canonical model clusters
(`TauCeti.modelMeasureMap`) on the tangent space `simplexTangent (Fin q)` of the probability
simplex. For `0 < q` this file proves that `Ψ` is a diffeomorphism onto the open simplex
`{v | v_i > 0 for all i, Σ_i v_i = 1}` (`TauCeti.modelMeasureMap_diffeomorph`):

* the derivative `−L_{A^m(x)}/√2` is injective on the tangent space, since the model interface
  areas are positive and so `⟨a, L_{A^m(x)} a⟩ = Σ_{i<j} A^m_ij(x) (a_i − a_j)²` is positive for
  `a ≠ 0` (`TauCeti.inner_interfaceOperator_modelInterfaceArea_pos`), and `L_{A^m(x)}` is an
  automorphism of the tangent space (`TauCeti.modelInterfaceOperatorEquiv`);
* the image is the open simplex (`TauCeti.range_modelMeasureMap`), so every vector of positive
  numbers with sum `1` is the vector of cell measures of exactly one translated model cluster
  (`TauCeti.existsUnique_modelMeasureMap_eq`);
* the inverse `Function.invFun Ψ` (`TauCeti.modelMeasureMap_invFun`,
  `TauCeti.invFun_modelMeasureMap`) is `C^∞` on the open simplex
  (`TauCeti.contDiffOn_invFun_modelMeasureMap`). Its derivative at `Ψ(x)`, along the tangent
  space, is `−√2 L_{A^m(x)}⁻¹` (`TauCeti.hasStrictFDerivAt_invFun_modelMeasureMap`).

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
every apex `x` and every nonzero `a` with coordinate sum `0`, `⟨a, L_{A^m(x)} a⟩ > 0`. -/
theorem inner_interfaceOperator_modelInterfaceArea_pos (x : simplexTangent (Fin q))
    {a : EuclideanSpace ℝ (Fin q)} (ha : a ∈ simplexTangent (Fin q)) (ha0 : a ≠ 0) :
    0 < ⟪a, interfaceOperator q (fun i j => (modelInterfaceArea q i j x).toReal) a⟫ := by
  have : NeZero q := ⟨by
    rintro rfl
    exact ha0 (Subsingleton.elim _ _)⟩
  exact inner_interfaceOperator_self_pos (fun _ _ _ => ENNReal.toReal_nonneg)
    SimpleGraph.connected_top (fun _ _ hij _ => toReal_modelInterfaceArea_pos x hij.ne) ha ha0

/-- **The interface operator of the model areas as an automorphism of the tangent space**: the
restriction of `L_{A^m(x)}` to `simplexTangent (Fin q)`, which is invertible because it is positive
definite. The derivative of the measure map at `x` is `−(√2)⁻¹` times this map
(`TauCeti.hasFDerivAt_modelMeasureMap`, `TauCeti.coe_modelInterfaceOperatorEquiv_apply`). -/
def modelInterfaceOperatorEquiv (x : simplexTangent (Fin q)) :
    simplexTangent (Fin q) ≃L[ℝ] simplexTangent (Fin q) :=
  (LinearEquiv.ofInjectiveEndo
    ((interfaceOperator q fun i j => (modelInterfaceArea q i j x).toReal).toLinearMap.restrict
      fun a _ => interfaceOperator_apply_mem_simplexTangent _ a) <| by
    refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
    by_contra hw0
    have hpos := inner_interfaceOperator_modelInterfaceArea_pos x w.property (by simpa using hw0)
    have h0 := congrArg Subtype.val hw
    rw [LinearMap.coe_restrict_apply, ContinuousLinearMap.coe_coe, Submodule.coe_zero] at h0
    simp [h0] at hpos).toContinuousLinearEquiv

/-- `TauCeti.modelInterfaceOperatorEquiv x` is the interface operator of the model areas at `x`. -/
@[simp]
theorem coe_modelInterfaceOperatorEquiv_apply (x w : simplexTangent (Fin q)) :
    (modelInterfaceOperatorEquiv x w : EuclideanSpace ℝ (Fin q)) =
      interfaceOperator q (fun i j => (modelInterfaceArea q i j x).toReal) w := by
  rw [modelInterfaceOperatorEquiv, LinearEquiv.coe_toContinuousLinearEquiv',
    LinearEquiv.coe_ofInjectiveEndo, LinearMap.coe_restrict_apply, ContinuousLinearMap.coe_coe]

/-- The measure map followed by the orthogonal projection `P` onto the tangent space has the
invertible strict derivative `−(√2)⁻¹ L_{A^m(x)}` at every apex `x`. Since `Ψ` takes values in a
translate of the tangent space, `P ∘ Ψ` is `Ψ` in a linear coordinate of that translate. -/
theorem hasStrictFDerivAt_orthogonalProjectionOnto_modelMeasureMap (x : simplexTangent (Fin q)) :
    HasStrictFDerivAt
      (fun y => (simplexTangent (Fin q)).orthogonalProjectionOnto (modelMeasureMap q y))
      (((modelInterfaceOperatorEquiv x).trans (ContinuousLinearEquiv.smulLeft
        (Units.mk0 (-(√2)⁻¹) (by simp))) : simplexTangent (Fin q) ≃L[ℝ] simplexTangent (Fin q)) :
          simplexTangent (Fin q) →L[ℝ] simplexTangent (Fin q)) x := by
  have h := (simplexTangent (Fin q)).orthogonalProjectionOnto.hasStrictFDerivAt.comp x
    ((contDiff_modelMeasureMap q).contDiffAt.hasStrictFDerivAt (hasFDerivAt_modelMeasureMap x)
      (by simp))
  refine h.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
  -- `L_{A^m(x)} w` already lies in the tangent space, so the projection fixes it.
  have hP := (simplexTangent (Fin q)).orthogonalProjectionOnto_mem_subspace_eq_self
    (modelInterfaceOperatorEquiv x w)
  rw [coe_modelInterfaceOperatorEquiv_apply] at hP
  simp [hP, Units.smul_def]

/-! ### The image -/

/-- The apexes at which every cell measure is greater than given positive numbers lie in a compact
set. -/
private theorem exists_isCompact_of_lt_modelMeasureMap {ε : Fin q → ℝ}
    (hε : ∀ i, 0 < ε i) :
    ∃ K : Set (simplexTangent (Fin q)), IsCompact K ∧
      ∀ x, (∀ i, ε i < modelMeasureMap q x i) → x ∈ K := by
  obtain hq | hq := lt_or_ge q 2
  · have := subsingleton_simplexTangent (ι := Fin q) (by rw [Fintype.card_fin]; omega)
    exact ⟨univ, subsingleton_univ.isCompact, fun x _ => mem_univ x⟩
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
  have he_apply (x : simplexTangent (Fin q)) (i : Fin q) : e x i = x.val i := by
    simp [e]
  refine ⟨e ⁻¹' Icc (fun _ => -(q * M)) fun _ => M, he.isCompact_preimage isCompact_Icc,
    fun x hx => ?_⟩
  have hle (i : Fin q) : x.val i ≤ M := by
    have h1 : x.val i < R i := lt_of_not_ge fun h => lt_asymm (hx i) (hR i x h)
    exact (h1.le.trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun i => |R i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  refine mem_preimage.2 (mem_Icc.2 ⟨fun i => ?_, fun i => (he_apply x i).trans_le (hle i)⟩)
  -- The coordinates have sum zero, so an upper bound for all of them gives a lower bound.
  rw [he_apply]
  have hs := mem_simplexTangent.1 x.property
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hs
  have h2 : ∑ j ∈ Finset.univ.erase i, x.val j ≤ q * M := calc
    _ ≤ (Finset.univ.erase i).card • M := Finset.sum_le_card_nsmul _ _ _ fun j _ => hle j
    _ ≤ q * M := by
      rw [nsmul_eq_mul]
      gcongr
      simp
  linarith

/-- **The image of the measure map is the open simplex.** For `0 < q`, the vectors of cell measures
of the translated model clusters are exactly the vectors of positive numbers with sum `1`. -/
theorem range_modelMeasureMap (hq0 : 0 < q) :
    range (modelMeasureMap q) = {v | (∀ i, 0 < v i) ∧ ∑ i, v i = 1} := by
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
    rw [hΦP]
    exact ((Homeomorph.subRight (P c)).isOpenMap.comp
      (isOpenMap_of_hasStrictFDerivAt_equiv
        hasStrictFDerivAt_orthogonalProjectionOnto_modelMeasureMap)).isOpen_range
  let S : Set (simplexTangent (Fin q)) := {t | ∀ i, 0 < (t.val + c) i}
  have hS : IsPreconnected S := (simplexTangent.convex_setOf_forall_add_pos c).isPreconnected
  have hsub : S ⊆ range Φ := by
    refine hS.subset_of_closure_inter_subset hopen ⟨0, fun i => ?_, 0, ?_⟩ ?_
    · simpa [c, -modelMeasureMap_apply] using modelMeasureMap_pos (0 : simplexTangent (Fin q)) i
    · exact Subtype.ext (sub_self c)
    rintro v ⟨hv, hvS⟩
    obtain ⟨K, hK, hKsub⟩ := exists_isCompact_of_lt_modelMeasureMap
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

/-- Every vector of positive numbers with sum `1` is the vector of cell measures of exactly one
translated model cluster. -/
theorem existsUnique_modelMeasureMap_eq {v : EuclideanSpace ℝ (Fin q)} (hv : ∀ i, 0 < v i)
    (hv1 : ∑ i, v i = 1) : ∃! x, modelMeasureMap q x = v := by
  have hq0 : 0 < q := Nat.pos_of_ne_zero (by rintro rfl; simp at hv1)
  obtain ⟨x, hx⟩ := (range_modelMeasureMap hq0).ge ⟨hv, hv1⟩
  exact ⟨x, hx, fun y hy => modelMeasureMap_injective q (hy.trans hx.symm)⟩

/-! ### The inverse -/

/-- `Function.invFun (modelMeasureMap q)` is a left inverse of the measure map. -/
@[simp]
theorem invFun_modelMeasureMap (x : simplexTangent (Fin q)) :
    Function.invFun (modelMeasureMap q) (modelMeasureMap q x) = x :=
  Function.leftInverse_invFun (modelMeasureMap_injective q) x

/-- On the open simplex, `Function.invFun (modelMeasureMap q)` is a right inverse of the measure
map. It is a left inverse everywhere (`TauCeti.invFun_modelMeasureMap`). -/
theorem modelMeasureMap_invFun {v : EuclideanSpace ℝ (Fin q)} (hv : ∀ i, 0 < v i)
    (hv1 : ∑ i, v i = 1) :
    modelMeasureMap q (Function.invFun (modelMeasureMap q) v) = v :=
  Function.invFun_eq (existsUnique_modelMeasureMap_eq hv hv1).exists

/-- **The inverse of the measure map is `C^∞`** on the open simplex. -/
theorem contDiffOn_invFun_modelMeasureMap (q : ℕ) :
    ContDiffOn ℝ ∞ (Function.invFun (modelMeasureMap q)) {v | (∀ i, 0 < v i) ∧ ∑ i, v i = 1} := by
  let P := (simplexTangent (Fin q)).orthogonalProjectionOnto
  intro v hv
  have hq0 : 0 < q := Nat.pos_of_ne_zero (by rintro rfl; simp at hv)
  obtain ⟨x, rfl⟩ := (range_modelMeasureMap hq0).ge hv
  have hA := hasStrictFDerivAt_orthogonalProjectionOnto_modelMeasureMap x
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
    have hw' : modelMeasureMap q (g (P w)) = w := hP (sum_modelMeasureMap hq0 _) hw h
    calc Function.invFun (modelMeasureMap q) w
        = Function.invFun (modelMeasureMap q) (modelMeasureMap q (g (P w))) :=
          congrArg _ hw'.symm
      _ = g (P w) := invFun_modelMeasureMap _
  refine hg.contDiffWithinAt.congr_of_eventuallyEq ?_ (heq hv.2 hev.self_of_nhds)
  filter_upwards [hev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with w hw hwS
  exact heq hwS.2 hw

/-- **The derivative of the inverse of the measure map.** At `Ψ(x)`, in the directions of the
tangent space, the inverse of the measure map has the strict derivative `−√2 L_{A^m(x)}⁻¹`, where
`L_{A^m(x)}` is the interface operator of the model areas as an automorphism of the tangent space
(`TauCeti.modelInterfaceOperatorEquiv`). -/
theorem hasStrictFDerivAt_invFun_modelMeasureMap (x : simplexTangent (Fin q)) :
    HasStrictFDerivAt
      (fun w : simplexTangent (Fin q) =>
        Function.invFun (modelMeasureMap q) (modelMeasureMap q x + w))
      (-√2 • ((modelInterfaceOperatorEquiv x).symm :
        simplexTangent (Fin q) →L[ℝ] simplexTangent (Fin q))) 0 := by
  obtain rfl | hq0 := q.eq_zero_or_pos
  · exact ((hasStrictFDerivAt_const x 0).congr_of_eventuallyEq
      (.of_forall fun _ => Subsingleton.elim _ _)).congr_fderiv (Subsingleton.elim _ _)
  let P := (simplexTangent (Fin q)).orthogonalProjectionOnto
  let T (w : simplexTangent (Fin q)) : EuclideanSpace ℝ (Fin q) := modelMeasureMap q x + w
  have hT : Continuous T := by fun_prop
  have hT0 : T 0 = modelMeasureMap q x := by simp [T, -modelMeasureMap_apply]
  -- Near `0`, the points `Ψ(x) + w` lie in the open simplex.
  have hmem : ∀ᶠ w in 𝓝 0, T w ∈ {v | (∀ i, 0 < v i) ∧ ∑ i, v i = 1} := by
    have hpos : ∀ᶠ w in 𝓝 0, ∀ i, 0 < T w i := Filter.eventually_all.2 fun i =>
      (show Continuous fun w => T w i by fun_prop).continuousAt.eventually_const_lt
        (by beta_reduce; rw [hT0]; exact modelMeasureMap_pos x i)
    filter_upwards [hpos] with w hw
    refine ⟨hw, ?_⟩
    simp [T, Finset.sum_add_distrib, sum_modelMeasureMap hq0 x, mem_simplexTangent.1 w.property,
      -modelMeasureMap_apply]
  have hcont : ContinuousAt (fun w => Function.invFun (modelMeasureMap q) (T w)) 0 :=
    ((contDiffOn_invFun_modelMeasureMap q).continuousOn _ hmem.self_of_nhds).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hT.continuousAt, hmem⟩)
  -- There `w` is recovered from `Ψ⁻¹(Ψ(x) + w)` by the projected measure map.
  have hinv : ∀ᶠ w in 𝓝 0,
      P (modelMeasureMap q (Function.invFun (modelMeasureMap q) (T w))) -
        P (modelMeasureMap q x) = w := by
    filter_upwards [hmem] with w hw
    rw [modelMeasureMap_invFun hw.1 hw.2, map_add, add_sub_cancel_left]
    exact (simplexTangent (Fin q)).orthogonalProjectionOnto_mem_subspace_eq_self w
  have hx : Function.invFun (modelMeasureMap q) (T 0) = x := by rw [hT0, invFun_modelMeasureMap]
  let e : simplexTangent (Fin q) ≃L[ℝ] simplexTangent (Fin q) :=
    (modelInterfaceOperatorEquiv x).trans
      (ContinuousLinearEquiv.smulLeft (Units.mk0 (-(√2)⁻¹) (by simp)))
  have hA : HasStrictFDerivAt (fun y => P (modelMeasureMap q y) - P (modelMeasureMap q x))
      (e : simplexTangent (Fin q) →L[ℝ] simplexTangent (Fin q))
      (Function.invFun (modelMeasureMap q) (T 0)) := by
    rw [hx]
    exact (hasStrictFDerivAt_orthogonalProjectionOnto_modelMeasureMap x).sub_const _
  refine (HasStrictFDerivAt.of_local_left_inverse hcont hA hinv).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun w => (ContinuousLinearEquiv.symm_apply_eq _).2 ?_
  simp [e, Units.smul_def]

/-- **The measure map is a diffeomorphism onto the open simplex.** For `0 < q`, `Ψ` is injective
with image the open simplex, and `Ψ` and its inverse on the open simplex are `C^∞`. At every apex
`x` the derivative of `Ψ` is `−L_{A^m(x)}/√2`, where the model interface areas `A^m_ij(x)` of
distinct labels are positive. Hence the derivative is invertible, as a map of the tangent space
(`TauCeti.modelInterfaceOperatorEquiv`). -/
theorem modelMeasureMap_diffeomorph (hq0 : 0 < q) :
    Function.Injective (modelMeasureMap q) ∧
      range (modelMeasureMap q) = {v | (∀ i, 0 < v i) ∧ ∑ i, v i = 1} ∧
      ContDiff ℝ ∞ (modelMeasureMap q) ∧
      ContDiffOn ℝ ∞ (Function.invFun (modelMeasureMap q))
        {v | (∀ i, 0 < v i) ∧ ∑ i, v i = 1} ∧
      ∀ x, HasFDerivAt (modelMeasureMap q)
          (-(√2)⁻¹ • (interfaceOperator q fun i j => (modelInterfaceArea q i j x).toReal).comp
            (simplexTangent (Fin q)).subtypeL) x ∧
        ∀ i j, i ≠ j → 0 < (modelInterfaceArea q i j x).toReal :=
  ⟨modelMeasureMap_injective q, range_modelMeasureMap hq0, contDiff_modelMeasureMap q,
    contDiffOn_invFun_modelMeasureMap q, fun x =>
      ⟨hasFDerivAt_modelMeasureMap x, fun _ _ hij => toReal_modelInterfaceArea_pos x hij⟩⟩

end TauCeti
