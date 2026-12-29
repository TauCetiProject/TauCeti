/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.PosOpValMeasure.Integral
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap.Commutative
import TauCeti.Analysis.CStarAlgebra.Stinespring.Basic
import TauCeti.Analysis.CStarAlgebra.Stinespring.Uniqueness
import TauCeti.Analysis.InnerProductSpace.OperatorIdentities

/-!
# Naimark's dilation theorem

Every positive operator-valued measure (POVM) `E` on a measurable space `X`, acting on a complex
Hilbert space `H`, is the compression of a projection-valued measure (PVM) `Q` on a larger
Hilbert space `K` by an isometry `V : H →L[ℂ] K`: `E(B) = V† ∘L Q(B) ∘L V` for every measurable set
`B ⊆ X`. Moreover, `K` can be chosen minimal, in the sense that the linear span of
`{Q(B) (V ξ) | B measurable, ξ ∈ H}` is dense in `K`, and any two minimal dilations are intertwined
by a unique unitary preserving the isometric embedding and every spectral projection.

The proof applies Stinespring's dilation theorem (`CompletelyPositiveMap.stinespring` and
`CompletelyPositiveMap.existsUnique_unitary_of_minimal`) to the bounded Borel operator integral
`E.integral`, which is completely positive because its domain `BoundedBorelFunction X` is a
commutative unital C⋆-algebra (`PositiveLinearMap.toCompletelyPositiveMapOfCommDomain`). The
resulting `⋆`-representation restricts on indicators to a finitely additive orthogonal-projection
family; strong countable additivity on the minimal dilation space follows from countable additivity
of the diagonal measures `E.diag ξ` on the dense span of `{Q(S) (V ξ)}` together with the uniform
norm bound on projection tails.

The spectral order on `BoundedBorelFunction X` is introduced strictly inside private helpers so
no global `PartialOrder` instance is placed on `BoundedBorelFunction X`.

## Main declarations

* `PosOpValMeasure.naimark`: existential statement of minimal Naimark dilation.
* `PosOpValMeasure.Naimark`, `naimarkOp`, `naimarkPVM`: a chosen minimal Naimark dilation of `E`.
* `PosOpValMeasure.isometry_naimarkOp`, `naimark_effect`, `topologicalClosure_span_naimark`:
  isometry, compression identity, and minimality.
* `PosOpValMeasure.norm_integral_le`: the sharp contraction bound `‖E.integral f‖ ≤ ‖f‖`.
* `PosOpValMeasure.isometry_of_naimark_effect`: any dilation identity forces `V` to be an isometry.
* `PosOpValMeasure.existsUnique_unitary_of_minimal`, `naimarkEquiv`, `naimarkEquiv_unique`,
  `existsUnique_naimarkEquiv`: unitary uniqueness of minimal Naimark dilations.
* `PosOpValMeasure.subsingleton_naimark`: zero dilation when `H` is trivial.
* `ProjValMeasure.toPosOpValMeasure_isMinimalDilation` and
  `ProjValMeasure.existsUnique_unitary_of_minimal_toPosOpValMeasure`: a PVM is its own minimal
  Naimark dilation.

## References

* V. Paulsen, *Completely Bounded Maps and Operator Algebras*, Cambridge University Press, 2002,
  Theorem 4.6.
* M. A. Naimark, *On a representation of additive operator set functions*, C. R. (Doklady) Acad.
  Sci. URSS 41 (1943), 359–361.
* W. F. Stinespring, *Positive functions on C⋆-algebras*, Proc. Amer. Math. Soc. 6 (1955),
  211–216, Theorems 1, 3, and 4.
-/

public section

universe u v w w'

open MeasureTheory Filter Topology Function
open scoped ComplexOrder CStarAlgebra InnerProductSpace ENNReal

namespace TauCeti

section Helpers

private lemma indicator_eq_sum_simpleFunc {X : Type*} [MeasurableSpace X]
    (s : SimpleFunc X ℂ) :
    BoundedBorelFunction.ofSimpleFunc s =
      ∑ c ∈ s.range,
        c • BoundedBorelFunction.indicator (s ⁻¹' {c}) (s.measurableSet_fiber c) 1 := by
  ext x
  rw [sum_apply, Finset.sum_eq_single_of_mem (s x) (s.mem_range_self x)]
  · simp
  · intro c _ hc
    simp [Ne.symm hc]

private lemma sum_proj_eq_biUnion
    {X : Type*} [MeasurableSpace X] {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K]
    (q : ∀ B : Set X, MeasurableSet B → (K →L[ℂ] K))
    (hempty : q ∅ MeasurableSet.empty = 0)
    (hunion : ∀ B₁ B₂ hB₁ hB₂, Disjoint B₁ B₂ →
      q (B₁ ∪ B₂) (hB₁.union hB₂) = q B₁ hB₁ + q B₂ hB₂)
    (hcongr : ∀ {B₁ B₂} hB₁ hB₂, B₁ = B₂ → q B₁ hB₁ = q B₂ hB₂)
    {f : ℕ → Set X} (hf : ∀ n, MeasurableSet (f n)) (hdisj : Pairwise (Disjoint on f)) (N : ℕ) :
    ∑ k ∈ Finset.range N, q (f k) (hf k) =
      q (⋃ k ∈ Finset.range N, f k) (Finset.measurableSet_biUnion _ fun k _ => hf k) := by
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact ((hcongr _ MeasurableSet.empty (by simp)).trans hempty).symm
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have hd : Disjoint (⋃ k ∈ Finset.range n, f k) (f n) :=
      Set.disjoint_iUnion_left.mpr fun k => Set.disjoint_iUnion_left.mpr fun hk =>
        hdisj (Nat.ne_of_lt (Finset.mem_range.mp hk))
    rw [← hunion _ _ _ _ hd]
    exact hcongr _ _
      (by ext x; simp [Finset.mem_range, le_iff_lt_or_eq, or_comm])

private lemma norm_sq_apply_of_isStarProjection {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {T : K →L[ℂ] K} (hT : IsStarProjection T) (v : K) :
    ‖T v‖ ^ 2 = RCLike.re ⟪v, T v⟫_ℂ := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
  congr 1
  rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
    hT.isSelfAdjoint.star_eq, ← mul_apply_eq_comp, hT.isIdempotentElem.eq]

private lemma norm_sq_sub_sum_proj_of_pairwise_disjoint
    {X : Type*} [MeasurableSpace X] {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K]
    (q : ∀ B : Set X, MeasurableSet B → (K →L[ℂ] K))
    (hstar : ∀ B hB, IsStarProjection (q B hB))
    (hinter : ∀ B₁ B₂ hB₁ hB₂, q B₁ hB₁ * q B₂ hB₂ = q (B₁ ∩ B₂) (hB₁.inter hB₂))
    (hempty : q ∅ MeasurableSet.empty = 0)
    (hunion : ∀ B₁ B₂ hB₁ hB₂, Disjoint B₁ B₂ →
      q (B₁ ∪ B₂) (hB₁.union hB₂) = q B₁ hB₁ + q B₂ hB₂)
    (hcongr : ∀ {B₁ B₂} hB₁ hB₂, B₁ = B₂ → q B₁ hB₁ = q B₂ hB₂)
    {f : ℕ → Set X} (hf : ∀ n, MeasurableSet (f n)) (hdisj : Pairwise (Disjoint on f)) (N : ℕ) :
    let P_U := q (⋃ n, f n) (MeasurableSet.iUnion hf)
    let P_N := ∑ k ∈ Finset.range N, q (f k) (hf k)
    IsStarProjection (P_U - P_N) ∧
      ∀ x : K,
        ‖(P_U - P_N) x‖ ^ 2 = ‖P_U x‖ ^ 2 - ∑ k ∈ Finset.range N, ‖q (f k) (hf k) x‖ ^ 2 := by
  intro P_U P_N
  have hN : MeasurableSet (⋃ k ∈ Finset.range N, f k) :=
    Finset.measurableSet_biUnion _ fun k _ => hf k
  have hU_m : MeasurableSet (⋃ n, f n) := MeasurableSet.iUnion hf
  have hdiff_m : MeasurableSet ((⋃ n, f n) \ ⋃ k ∈ Finset.range N, f k) := hU_m.diff hN
  have hPN_eq : P_N = q (⋃ k ∈ Finset.range N, f k) hN :=
    sum_proj_eq_biUnion q hempty hunion hcongr hf hdisj N
  have hPN_star : IsStarProjection P_N := hPN_eq ▸ hstar _ _
  have hsub_le : (⋃ k ∈ Finset.range N, f k) ⊆ ⋃ n, f n :=
    Set.iUnion₂_subset fun k _ => Set.subset_iUnion f k
  have hU : q (⋃ n, f n) hU_m =
      q (⋃ k ∈ Finset.range N, f k) hN + q ((⋃ n, f n) \ ⋃ k ∈ Finset.range N, f k) hdiff_m :=
    (hcongr _ _ (Set.union_sdiff_cancel hsub_le).symm).trans
      (hunion _ _ hN hdiff_m Set.disjoint_sdiff_right)
  have hR_star : IsStarProjection (P_U - P_N) :=
    (show P_U - P_N = q ((⋃ n, f n) \ ⋃ k ∈ Finset.range N, f k) hdiff_m by
      rw [hPN_eq]; exact sub_eq_of_eq_add' hU) ▸ hstar _ _
  have hmul : P_N * P_U = P_N := by
    rw [hPN_eq, hinter]; exact hcongr _ _ (Set.inter_eq_left.mpr hsub_le)
  refine ⟨hR_star, fun x => ?_⟩
  have hPN_norm : ‖P_N x‖ ^ 2 = ∑ k ∈ Finset.range N, ‖q (f k) (hf k) x‖ ^ 2 := by
    rw [norm_sq_apply_of_isStarProjection hPN_star x]
    simp only [P_N, sum_apply, inner_sum, map_sum]
    exact Finset.sum_congr rfl fun k _ => (norm_sq_apply_of_isStarProjection (hstar _ _) x).symm
  have habs := LinearMap.norm_sub_sq_of_isSymmetric_idempotent_absorption
    P_N.toLinearMap P_U.toLinearMap hPN_star.isSelfAdjoint.isSymmetric
    (congrArg ContinuousLinearMap.toLinearMap hPN_star.isIdempotentElem.eq)
    (congrArg ContinuousLinearMap.toLinearMap hmul) x
  rw [sub_apply, norm_sub_rev]
  simpa [hPN_norm] using habs

private lemma norm_sq_proj_apply_of_inter
    {X : Type*} [MeasurableSpace X] {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (E : PosOpValMeasure X H) (V : H →L[ℂ] K)
    (q : ∀ B : Set X, MeasurableSet B → (K →L[ℂ] K))
    (hstar : ∀ B hB, IsStarProjection (q B hB))
    (hinter : ∀ B₁ B₂ hB₁ hB₂, q B₁ hB₁ * q B₂ hB₂ = q (B₁ ∩ B₂) (hB₁.inter hB₂))
    (heff : ∀ B hB, V.adjoint.comp ((q B hB).comp V) = E.effect B hB)
    {B C : Set X} (hB : MeasurableSet B) (hC : MeasurableSet C) (ξ : H) :
    ‖q C hC (q B hB (V ξ))‖ ^ 2 = (E.diag ξ (C ∩ B)).toReal := by
  have hsq : ‖q C hC (q B hB (V ξ))‖ ^ 2 =
      RCLike.re ⟪V ξ, q (C ∩ B) (hC.inter hB) (V ξ)⟫_ℂ := by
    rw [← mul_apply_eq_comp, hinter C B hC hB, norm_sq_eq_re_inner (𝕜 := ℂ)]
    congr 1
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      (hstar _ _).isSelfAdjoint.star_eq, ← mul_apply_eq_comp, (hstar _ _).isIdempotentElem.eq]
  rw [hsq, ← ContinuousLinearMap.adjoint_inner_right]
  have h := congrArg (fun T : H →L[ℂ] H => T ξ) (heff (C ∩ B) (hC.inter hB))
  simpa [E.inner_effect] using congrArg (fun z : H => RCLike.re ⟪ξ, z⟫_ℂ) h

private lemma tendsto_norm_tail_gen
    {X : Type*} [MeasurableSpace X] {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (E : PosOpValMeasure X H) (V : H →L[ℂ] K)
    (q : ∀ B : Set X, MeasurableSet B → (K →L[ℂ] K))
    (hstar : ∀ B hB, IsStarProjection (q B hB))
    (hinter : ∀ B₁ B₂ hB₁ hB₂, q B₁ hB₁ * q B₂ hB₂ = q (B₁ ∩ B₂) (hB₁.inter hB₂))
    (heff : ∀ B hB, V.adjoint.comp ((q B hB).comp V) = E.effect B hB)
    {f : ℕ → Set X} (hf : ∀ n, MeasurableSet (f n)) (hdisj : Pairwise (Disjoint on f))
    (hR : ∀ N x, ‖(q (⋃ n, f n) (MeasurableSet.iUnion hf) -
        ∑ k ∈ Finset.range N, q (f k) (hf k)) x‖ ^ 2 =
      ‖q (⋃ n, f n) (MeasurableSet.iUnion hf) x‖ ^ 2 -
        ∑ k ∈ Finset.range N, ‖q (f k) (hf k) x‖ ^ 2)
    (B : Set X) (hB : MeasurableSet B) (ξ : H) :
    Tendsto
      (fun N => ‖(q (⋃ n, f n) (MeasurableSet.iUnion hf) -
        ∑ k ∈ Finset.range N, q (f k) (hf k)) (q B hB (V ξ))‖)
      atTop (𝓝 0) := by
  have hd' : Pairwise (Disjoint on fun n => f n ∩ B) :=
    fun i j hij => (hdisj hij).mono Set.inter_subset_left Set.inter_subset_left
  have hsq_eq (N : ℕ) :
      ‖(q (⋃ n, f n) (MeasurableSet.iUnion hf) -
          ∑ k ∈ Finset.range N, q (f k) (hf k)) (q B hB (V ξ))‖ ^ 2 =
        (E.diag ξ (⋃ n, f n ∩ B) - ∑ k ∈ Finset.range N, E.diag ξ (f k ∩ B)).toReal := by
    rw [hR N, norm_sq_proj_apply_of_inter E V q hstar hinter heff hB (MeasurableSet.iUnion hf)]
    simp_rw [norm_sq_proj_apply_of_inter E V q hstar hinter heff hB (hf _)]
    rw [Set.iUnion_inter B f,
      ← ENNReal.toReal_sum fun k _ => measure_ne_top (μ := E.diag ξ) (s := f k ∩ B)]
    have hle := sum_measure_le_measure_iUnion (μ := E.diag ξ)
      (fun k => ((hf k).inter hB).nullMeasurableSet) hd'.aedisjoint (Finset.range N)
    rw [← ENNReal.toReal_sub_of_le hle (measure_ne_top (μ := E.diag ξ) (s := ⋃ n, f n ∩ B))]
  have hmass := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (tendsto_measure_iUnion_sub_sum_range (μ := E.diag ξ)
      (fun k => ((hf k).inter hB).nullMeasurableSet) hd'.aedisjoint (measure_ne_top _ _))
  have hsqrt := hmass.sqrt
  rw [ENNReal.toReal_zero, Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun N => by
    simp only [Function.comp_apply]
    rw [← hsq_eq N, Real.sqrt_sq (norm_nonneg _)]

private lemma tendsto_norm_tail_of_dense
    {X : Type*} [MeasurableSpace X] {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (E : PosOpValMeasure X H) (V : H →L[ℂ] K)
    (q : ∀ B : Set X, MeasurableSet B → (K →L[ℂ] K))
    (hstar : ∀ B hB, IsStarProjection (q B hB))
    (hinter : ∀ B₁ B₂ hB₁ hB₂, q B₁ hB₁ * q B₂ hB₂ = q (B₁ ∩ B₂) (hB₁.inter hB₂))
    (hempty : q ∅ MeasurableSet.empty = 0)
    (hunion : ∀ B₁ B₂ hB₁ hB₂, Disjoint B₁ B₂ →
      q (B₁ ∪ B₂) (hB₁.union hB₂) = q B₁ hB₁ + q B₂ hB₂)
    (hcongr : ∀ {B₁ B₂} hB₁ hB₂, B₁ = B₂ → q B₁ hB₁ = q B₂ hB₂)
    (heff : ∀ B hB, V.adjoint.comp ((q B hB).comp V) = E.effect B hB)
    (hmin : (Submodule.span ℂ
      {x : K | ∃ (B : Set X) (hB : MeasurableSet B) (ξ : H),
        x = q B hB (V ξ)}).topologicalClosure = ⊤)
    {f : ℕ → Set X} (hf : ∀ n, MeasurableSet (f n)) (hdisj : Pairwise (Disjoint on f)) (x : K) :
    Tendsto
      (fun N => ‖(q (⋃ n, f n) (MeasurableSet.iUnion hf) -
        ∑ k ∈ Finset.range N, q (f k) (hf k)) x‖)
      atTop (𝓝 0) := by
  let R (N : ℕ) := q (⋃ n, f n) (MeasurableSet.iUnion hf) - ∑ k ∈ Finset.range N, q (f k) (hf k)
  have hR (N : ℕ) := norm_sq_sub_sum_proj_of_pairwise_disjoint q hstar hinter hempty hunion hcongr
    hf hdisj N
  have hnorm_le (N : ℕ) (y : K) : ‖R N y‖ ≤ ‖y‖ := by
    simpa using (R N).le_of_opNorm_le (hR N).1.norm_le y
  let S := Submodule.span ℂ
    {y : K | ∃ (B : Set X) (hB : MeasurableSet B) (ξ : H), y = q B hB (V ξ)}
  have hspan (y : K) (hy : y ∈ S) : Tendsto (fun N => ‖R N y‖) atTop (𝓝 0) := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨B, hB, ξ, rfl⟩
      exact tendsto_norm_tail_gen E V q hstar hinter heff hf hdisj (fun N => (hR N).2) B hB ξ
    · simp
    · intro u v _ _ hu hv
      refine squeeze_zero (fun N => norm_nonneg _) (fun N => ?_) (by simpa using hu.add hv)
      simpa [map_add] using norm_add_le (R N u) (R N v)
    · intro c u _ hu
      simpa [map_smul, norm_smul] using hu.const_mul ‖c‖
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  have hx_cl : x ∈ closure (S : Set K) := Submodule.dense_iff_topologicalClosure_eq_top.mpr hmin x
  obtain ⟨y, hyS, hxy⟩ := Metric.mem_closure_iff.mp hx_cl (ε / 2) (half_pos hε)
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (hspan y hyS) (ε / 2) (half_pos hε)
  refine ⟨N₀, fun N hN => ?_⟩
  have hNy : ‖R N y‖ < ε / 2 := by
    simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hN₀ N hN
  have hNx : ‖R N (x - y)‖ < ε / 2 := (hnorm_le N (x - y)).trans_lt (by rwa [← dist_eq_norm])
  have htri : ‖R N x‖ ≤ ‖R N (x - y)‖ + ‖R N y‖ := by
    simpa [sub_add_cancel] using norm_add_le (R N (x - y)) (R N y)
  have h := (htri.trans_lt (add_lt_add hNx hNy)).trans_eq (add_halves ε)
  simpa [R, Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using h

private lemma topologicalClosure_span_indicator_of_starAlgHom
    {X : Type*} [MeasurableSpace X] {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (π : BoundedBorelFunction X →⋆ₐ[ℂ] (K →L[ℂ] K)) (V : H →L[ℂ] K)
    (hmin : (Submodule.span ℂ
      {x : K | ∃ (f : BoundedBorelFunction X) (ξ : H), x = π f (V ξ)}).topologicalClosure = ⊤) :
    (Submodule.span ℂ
      {x : K | ∃ (B : Set X) (hB : MeasurableSet B) (ξ : H),
        x = π (BoundedBorelFunction.indicator B hB 1) (V ξ)}).topologicalClosure = ⊤ := by
  let S := Submodule.span ℂ
    {x : K | ∃ (B : Set X) (hB : MeasurableSet B) (ξ : H),
      x = π (BoundedBorelFunction.indicator B hB 1) (V ξ)}
  have hmem (f : BoundedBorelFunction X) (ξ : H) : π f (V ξ) ∈ S.topologicalClosure := by
    have hcont : Continuous fun g : BoundedBorelFunction X => π g (V ξ) :=
      (ContinuousLinearMap.apply ℂ K (V ξ)).continuous.comp (map_continuous π)
    refine BoundedBorelFunction.denseRange_ofSimpleFunc.induction_on f
      (S.isClosed_topologicalClosure.preimage hcont) fun s => ?_
    rw [indicator_eq_sum_simpleFunc s, map_sum, sum_apply]
    refine Submodule.sum_mem _ fun c _ => ?_
    rw [map_smul, smul_apply]
    exact Submodule.smul_mem _ _ (Submodule.le_topologicalClosure S
      (Submodule.subset_span ⟨s ⁻¹' {c}, s.measurableSet_fiber c, ξ, rfl⟩))
  rw [eq_top_iff, ← hmin]
  exact Submodule.topologicalClosure_minimal _
    (Submodule.span_le.mpr (by rintro _ ⟨f, ξ, rfl⟩; exact hmem f ξ))
    S.isClosed_topologicalClosure

private lemma tsum_eNorm_sq_proj
    {X : Type*} [MeasurableSpace X] {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (E : PosOpValMeasure X H) (V : H →L[ℂ] K)
    (q : ∀ B : Set X, MeasurableSet B → (K →L[ℂ] K))
    (hstar : ∀ B hB, IsStarProjection (q B hB))
    (hinter : ∀ B₁ B₂ hB₁ hB₂, q B₁ hB₁ * q B₂ hB₂ = q (B₁ ∩ B₂) (hB₁.inter hB₂))
    (hempty : q ∅ MeasurableSet.empty = 0)
    (hunion : ∀ B₁ B₂ hB₁ hB₂, Disjoint B₁ B₂ →
      q (B₁ ∪ B₂) (hB₁.union hB₂) = q B₁ hB₁ + q B₂ hB₂)
    (hcongr : ∀ {B₁ B₂} hB₁ hB₂, B₁ = B₂ → q B₁ hB₁ = q B₂ hB₂)
    (heff : ∀ B hB, V.adjoint.comp ((q B hB).comp V) = E.effect B hB)
    (hmin : (Submodule.span ℂ
      {x : K | ∃ (B : Set X) (hB : MeasurableSet B) (ξ : H),
        x = q B hB (V ξ)}).topologicalClosure = ⊤)
    (x : K) {f : ℕ → Set X} (hf : ∀ n, MeasurableSet (f n)) (hdisj : Pairwise (Disjoint on f)) :
    ‖q (⋃ n, f n) (MeasurableSet.iUnion hf) x‖ₑ ^ 2 = ∑' n, ‖q (f n) (hf n) x‖ₑ ^ 2 := by
  have hR (N : ℕ) := norm_sq_sub_sum_proj_of_pairwise_disjoint q hstar hinter hempty hunion
    hcongr hf hdisj N
  have htend_sq : Tendsto
      (fun N => ‖(q (⋃ n, f n) (MeasurableSet.iUnion hf) -
        ∑ k ∈ Finset.range N, q (f k) (hf k)) x‖ ^ 2)
      atTop (𝓝 0) := by
    simpa using (tendsto_norm_tail_of_dense E V q hstar hinter hempty hunion hcongr heff
      hmin hf hdisj x).pow 2
  have htend_sum : Tendsto (fun N => ∑ k ∈ Finset.range N, ‖q (f k) (hf k) x‖ ^ 2)
      atTop (𝓝 (‖q (⋃ n, f n) (MeasurableSet.iUnion hf) x‖ ^ 2)) :=
    (by simpa using (tendsto_const_nhds.sub htend_sq) : Tendsto _ atTop _).congr fun N => by
      have hN := (hR N).2 x
      rw [sub_apply, sum_apply] at hN
      linarith
  have hsum_real : HasSum (fun n => ‖q (f n) (hf n) x‖ ^ 2)
      (‖q (⋃ n, f n) (MeasurableSet.iUnion hf) x‖ ^ 2) :=
    (hasSum_iff_tendsto_nat_of_nonneg (fun n => sq_nonneg _) _).mpr htend_sum
  have hsum_enn : (∑' n, ENNReal.ofReal (‖q (f n) (hf n) x‖ ^ 2)) =
      ENNReal.ofReal (‖q (⋃ n, f n) (MeasurableSet.iUnion hf) x‖ ^ 2) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => sq_nonneg _) hsum_real.summable,
      hsum_real.tsum_eq]
  have hconv (v : K) : ENNReal.ofReal (‖v‖ ^ 2) = ‖v‖ₑ ^ 2 := by
    rw [ENNReal.ofReal_pow (norm_nonneg v), ofReal_norm]
  simpa only [hconv] using hsum_enn.symm

private lemma indicator_star_one_eq_self {X : Type*} [MeasurableSpace X]
    (B : Set X) (hB : MeasurableSet B) :
    star (BoundedBorelFunction.indicator B hB (1 : BoundedBorelFunction X)) =
      BoundedBorelFunction.indicator B hB 1 := by
  ext x; by_cases hx : x ∈ B <;> simp [hx]

private lemma indicator_union_one_eq_add {X : Type*} [MeasurableSpace X]
    {B₁ B₂ : Set X} (hB₁ : MeasurableSet B₁) (hB₂ : MeasurableSet B₂) (hd : Disjoint B₁ B₂) :
    BoundedBorelFunction.indicator (B₁ ∪ B₂) (hB₁.union hB₂) (1 : BoundedBorelFunction X) =
      BoundedBorelFunction.indicator B₁ hB₁ 1 + BoundedBorelFunction.indicator B₂ hB₂ 1 := by
  ext x
  by_cases h₁ : x ∈ B₁
  · simp [h₁, Set.disjoint_left.mp hd h₁]
  · by_cases h₂ : x ∈ B₂ <;> simp [h₁, h₂]

private noncomputable def pvmOfStarAlgHom
    {X : Type*} [MeasurableSpace X] {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (E : PosOpValMeasure X H) (π : BoundedBorelFunction X →⋆ₐ[ℂ] (K →L[ℂ] K))
    (V : H →L[ℂ] K)
    (hdil : ∀ f, E.integral f = V.adjoint.comp ((π f).comp V))
    (hmin : (Submodule.span ℂ
      {x : K | ∃ (f : BoundedBorelFunction X) (ξ : H), x = π f (V ξ)}).topologicalClosure = ⊤) :
    { Q : ProjValMeasure X K //
      (∀ B hB, Q.proj B hB = π (BoundedBorelFunction.indicator B hB 1)) ∧
      (Submodule.span ℂ
        {x : K | ∃ (B : Set X) (hB : MeasurableSet B) (ξ : H),
          x = Q.proj B hB (V ξ)}).topologicalClosure = ⊤ } := by
  let q (B : Set X) (hB : MeasurableSet B) : K →L[ℂ] K :=
    π (BoundedBorelFunction.indicator B hB 1)
  have hcongr {B₁ B₂ : Set X} (hB₁ : MeasurableSet B₁) (hB₂ : MeasurableSet B₂) (h : B₁ = B₂) :
      q B₁ hB₁ = q B₂ hB₂ := by subst h; rfl
  have huniv : q Set.univ MeasurableSet.univ = ContinuousLinearMap.id ℂ K := by
    simp [q, show BoundedBorelFunction.indicator Set.univ MeasurableSet.univ
      (1 : BoundedBorelFunction X) = 1 by ext x; simp, ContinuousLinearMap.one_def]
  have hempty : q ∅ MeasurableSet.empty = 0 := by
    simp [q, show BoundedBorelFunction.indicator ∅ MeasurableSet.empty
      (1 : BoundedBorelFunction X) = 0 by ext x; simp]
  have hinter (B₁ B₂ : Set X) (hB₁ : MeasurableSet B₁) (hB₂ : MeasurableSet B₂) :
      q B₁ hB₁ * q B₂ hB₂ = q (B₁ ∩ B₂) (hB₁.inter hB₂) := by
    dsimp only [q]; rw [← map_mul, BoundedBorelFunction.indicator_mul_indicator, mul_one]
  have hunion (B₁ B₂ : Set X) (hB₁ : MeasurableSet B₁) (hB₂ : MeasurableSet B₂)
      (hd : Disjoint B₁ B₂) : q (B₁ ∪ B₂) (hB₁.union hB₂) = q B₁ hB₁ + q B₂ hB₂ := by
    dsimp only [q]; rw [← map_add, indicator_union_one_eq_add hB₁ hB₂ hd]
  have hstar (B : Set X) (hB : MeasurableSet B) : IsStarProjection (q B hB) :=
    (isStarProjection_iff' (p := q B hB)).mpr
      ⟨(hinter B B hB hB).trans (hcongr _ _ (Set.inter_self B)),
       by dsimp only [q]; rw [← map_star, indicator_star_one_eq_self]⟩
  have heff (B : Set X) (hB : MeasurableSet B) :
      V.adjoint.comp ((q B hB).comp V) = E.effect B hB := by
    simpa [q, E.integral_indicator hB] using (hdil (BoundedBorelFunction.indicator B hB 1)).symm
  have hmin_q := topologicalClosure_span_indicator_of_starAlgHom π V hmin
  refine ⟨{
    proj := q
    diag := fun x => Measure.ofMeasurable (fun B hB => ‖q B hB x‖ₑ ^ 2) (by simp [hempty])
      (fun _ hf hdisj => tsum_eNorm_sq_proj E V q hstar hinter hempty hunion hcongr heff hmin_q
        x hf hdisj)
    diag_finite := fun x => ⟨by
      rw [Measure.ofMeasurable_apply Set.univ MeasurableSet.univ, huniv,
        ContinuousLinearMap.id_apply]
      exact ENNReal.pow_lt_top eNorm_lt_top⟩
    inner_proj := fun B hB x => by
      rw [Measure.ofMeasurable_apply B hB, ENNReal.toReal_pow, toReal_eNorm]
      have h := norm_sq_apply_of_isStarProjection (hstar B hB) x
      rw [norm_sq_eq_re_inner (𝕜 := ℂ)] at h
      have hidem : ⟪x, q B hB x⟫_ℂ = ⟪q B hB x, q B hB x⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
          (hstar B hB).isSelfAdjoint.star_eq, ← mul_apply_eq_comp,
          (hstar B hB).isIdempotentElem.eq]
      rw [hidem, inner_self_eq_norm_sq_to_K]; norm_cast
    proj_univ := huniv
    proj_inter := hinter }, fun _ _ => rfl, hmin_q⟩

private theorem integral_eq_of_naimark_effect
    {X : Type*} [MeasurableSpace X] {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (E : PosOpValMeasure X H) (V : H →L[ℂ] K) (Q : ProjValMeasure X K)
    (hE : ∀ (B : Set X) (hB : MeasurableSet B),
      E.effect B hB = V.adjoint.comp ((Q.proj B hB).comp V))
    (f : BoundedBorelFunction X) :
    E.integral f = V.adjoint.comp ((Q.integral f).comp V) := by
  have hcont :
      Continuous fun g : BoundedBorelFunction X => V.adjoint.comp ((Q.integral g).comp V) :=
    ((ContinuousLinearMap.compL ℂ H K H V.adjoint).continuous).comp
      (((ContinuousLinearMap.compL ℂ H K K).flip V).continuous.comp Q.continuous_integral)
  refine (congrFun (E.eq_integral_of_continuous hcont fun s => ?_) f).symm
  induction s using SimpleFunc.induction with
  | @const c B hB =>
    rw [SimpleFunc.const_zero, BoundedBorelFunction.ofSimpleFunc_piecewise_const_zero,
      map_smul, map_smul, Q.integral_indicator hB, E.integral_indicator hB, hE B hB]
    ext ξ; simp
  | add _ hs₁ hs₂ =>
    rw [map_add, map_add, map_add, ← hs₁, ← hs₂]
    ext ξ; simp

private theorem stinespring_minimal_of_naimark_minimal
    {X : Type*} [MeasurableSpace X] {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (V : H →L[ℂ] K) (Q : ProjValMeasure X K)
    (hmin : (Submodule.span ℂ
      {x : K | ∃ (B : Set X) (hB : MeasurableSet B) (ξ : H),
        x = Q.proj B hB (V ξ)}).topologicalClosure = ⊤) :
    (Submodule.span ℂ
      {x : K | ∃ (f : BoundedBorelFunction X) (ξ : H),
        x = Q.integral f (V ξ)}).topologicalClosure = ⊤ := by
  rw [eq_top_iff, ← hmin]
  refine Submodule.topologicalClosure_mono (Submodule.span_mono ?_)
  rintro _ ⟨B, hB, ξ, rfl⟩
  exact ⟨BoundedBorelFunction.indicator B hB 1, ξ, by simp [Q.integral_indicator hB]⟩

end Helpers

namespace PosOpValMeasure

variable {X : Type u} [MeasurableSpace X]
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ## Existence, canonical dilation, and norm bound -/

private theorem exists_stinespring_of_integral
    {X : Type u} [MeasurableSpace X] {H : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (E : PosOpValMeasure X H) :
    ∃ (K : Type (max u v)) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
      (_ : CompleteSpace K) (π : BoundedBorelFunction X →⋆ₐ[ℂ] (K →L[ℂ] K)) (V : H →L[ℂ] K),
      (∀ f, E.integral f = V.adjoint.comp ((π f).comp V)) ∧
      (Submodule.span ℂ
        {x : K | ∃ (f : BoundedBorelFunction X) (ξ : H), x = π f (V ξ)}).topologicalClosure = ⊤ ∧
      Isometry V := by
  let _ : PartialOrder (BoundedBorelFunction X) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (BoundedBorelFunction X) := CStarAlgebra.spectralOrderedRing _
  let φ : BoundedBorelFunction X →ₚ[ℂ] (H →L[ℂ] H) :=
    PositiveLinearMap.mk₀ E.integral.toLinearMap fun f hf => by
      obtain ⟨s, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hf
      exact E.integral_nonneg_of_nonneg fun x => by
        rw [FunLike.coe_mul, Pi.mul_apply, BoundedBorelFunction.coe_star, Pi.star_apply]
        exact star_mul_self_nonneg (s x)
  let ψ : BoundedBorelFunction X →CP (H →L[ℂ] H) := φ.toCompletelyPositiveMapOfCommDomain
  have hψ (f : BoundedBorelFunction X) : ψ f = E.integral f :=
    congrFun (PositiveLinearMap.coe_toCompletelyPositiveMapOfCommDomain φ) f
  obtain ⟨K, _, _, _, π, V, hdil, _, hmin, hV⟩ := ψ.stinespring
  exact ⟨K, inferInstance, inferInstance, inferInstance, π, V,
    fun f => by rw [← hψ f]; exact hdil f, hmin, hV.mpr ((hψ 1).trans E.integral_one)⟩

private theorem existsUnique_stinespring_intertwiner
    {X : Type u} [MeasurableSpace X] {H : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {K₁ : Type w} [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
    {K₂ : Type w'} [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
    (E : PosOpValMeasure X H) (V₁ : H →L[ℂ] K₁) (Q₁ : ProjValMeasure X K₁)
    (V₂ : H →L[ℂ] K₂) (Q₂ : ProjValMeasure X K₂)
    (hE₁ : ∀ B hB, E.effect B hB = V₁.adjoint.comp ((Q₁.proj B hB).comp V₁))
    (hmin₁ : (Submodule.span ℂ
      {x : K₁ | ∃ (B : Set X) (hB : MeasurableSet B) (ξ : H),
        x = Q₁.proj B hB (V₁ ξ)}).topologicalClosure = ⊤)
    (hE₂ : ∀ B hB, E.effect B hB = V₂.adjoint.comp ((Q₂.proj B hB).comp V₂))
    (hmin₂ : (Submodule.span ℂ
      {x : K₂ | ∃ (B : Set X) (hB : MeasurableSet B) (ξ : H),
        x = Q₂.proj B hB (V₂ ξ)}).topologicalClosure = ⊤) :
    ∃! U : K₁ ≃ₗᵢ[ℂ] K₂,
      (∀ ξ, U (V₁ ξ) = V₂ ξ) ∧
      ∀ (f : BoundedBorelFunction X) (x : K₁), U (Q₁.integral f x) = Q₂.integral f (U x) := by
  let _ : PartialOrder (BoundedBorelFunction X) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (BoundedBorelFunction X) := CStarAlgebra.spectralOrderedRing _
  let φ : BoundedBorelFunction X →ₚ[ℂ] (H →L[ℂ] H) :=
    PositiveLinearMap.mk₀ E.integral.toLinearMap fun f hf => by
      obtain ⟨s, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hf
      exact E.integral_nonneg_of_nonneg fun x => by
        rw [FunLike.coe_mul, Pi.mul_apply, BoundedBorelFunction.coe_star, Pi.star_apply]
        exact star_mul_self_nonneg (s x)
  let ψ : BoundedBorelFunction X →CP (H →L[ℂ] H) := φ.toCompletelyPositiveMapOfCommDomain
  have hψ (f : BoundedBorelFunction X) : ψ f = E.integral f :=
    congrFun (PositiveLinearMap.coe_toCompletelyPositiveMapOfCommDomain φ) f
  exact ψ.existsUnique_unitary_of_minimal
    Q₁.integral.toNonUnitalStarAlgHom V₁ Q₂.integral.toNonUnitalStarAlgHom V₂
    (fun f => (hψ f).trans (integral_eq_of_naimark_effect E V₁ Q₁ hE₁ f))
    (stinespring_minimal_of_naimark_minimal V₁ Q₁ hmin₁)
    (fun f => (hψ f).trans (integral_eq_of_naimark_effect E V₂ Q₂ hE₂ f))
    (stinespring_minimal_of_naimark_minimal V₂ Q₂ hmin₂)

/-- **Naimark's dilation theorem** on an arbitrary measurable space: every POVM `E` on `X` acting
on `H` is the compression of a PVM `Q` on a Hilbert space `K` by an isometry `V : H →L[ℂ] K`,
with `K` spanned densely by `{Q(B) (V ξ) | B measurable, ξ ∈ H}`. -/
theorem naimark (E : PosOpValMeasure X H) :
    ∃ (K : Type (max u v)) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
      (_ : CompleteSpace K) (V : H →L[ℂ] K) (Q : ProjValMeasure X K),
      Isometry V ∧
      (∀ (B : Set X) (hB : MeasurableSet B),
        E.effect B hB = V.adjoint.comp ((Q.proj B hB).comp V)) ∧
      (Submodule.span ℂ
        {x : K | ∃ (B : Set X) (hB : MeasurableSet B) (ξ : H),
          x = Q.proj B hB (V ξ)}).topologicalClosure = ⊤ := by
  obtain ⟨K, _, _, _, π, V, hdil, hmin, hV⟩ := exists_stinespring_of_integral E
  obtain ⟨Q, hQ, hminQ⟩ := pvmOfStarAlgHom E π V hdil hmin
  refine ⟨K, inferInstance, inferInstance, inferInstance, V, Q, hV, fun B hB => ?_, hminQ⟩
  simpa [hQ B hB, E.integral_indicator hB] using hdil (BoundedBorelFunction.indicator B hB 1)

/-- The sharp contraction bound `‖E.integral f‖ ≤ ‖f‖` for the bounded Borel integral against a
POVM. -/
theorem norm_integral_le (E : PosOpValMeasure X H) (f : BoundedBorelFunction X) :
    ‖E.integral f‖ ≤ ‖f‖ := by
  obtain ⟨K, _, _, _, V, Q, hV, hE, _⟩ := E.naimark
  rw [integral_eq_of_naimark_effect E V Q hE f]
  have hVn : ‖V‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound V zero_le_one fun ξ => by
    rw [one_mul, hV.norm_map_of_map_zero (map_zero V)]
  calc ‖V.adjoint.comp ((Q.integral f).comp V)‖
      ≤ ‖V.adjoint‖ * ‖(Q.integral f).comp V‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖V.adjoint‖ * (‖Q.integral f‖ * ‖V‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    _ = ‖V‖ * (‖Q.integral f‖ * ‖V‖) := by rw [LinearIsometryEquiv.norm_map]
    _ ≤ 1 * (‖f‖ * 1) := by
        gcongr
        exact NonUnitalStarAlgHom.norm_apply_le Q.integral f
    _ = ‖f‖ := by ring

/-- The Hilbert space of a chosen minimal Naimark dilation of `E`. -/
abbrev Naimark (E : PosOpValMeasure X H) : Type (max u v) :=
  E.naimark.choose

noncomputable instance instNormedAddCommGroupNaimark (E : PosOpValMeasure X H) :
    NormedAddCommGroup E.Naimark :=
  E.naimark.choose_spec.choose

noncomputable instance instInnerProductSpaceNaimark (E : PosOpValMeasure X H) :
    InnerProductSpace ℂ E.Naimark :=
  E.naimark.choose_spec.choose_spec.choose

instance instCompleteSpaceNaimark (E : PosOpValMeasure X H) :
    CompleteSpace E.Naimark :=
  E.naimark.choose_spec.choose_spec.choose_spec.choose

/-- The isometric embedding `H →L[ℂ] E.Naimark` of the chosen minimal Naimark dilation. -/
noncomputable def naimarkOp (E : PosOpValMeasure X H) : H →L[ℂ] E.Naimark :=
  E.naimark.choose_spec.choose_spec.choose_spec.choose_spec.choose

/-- The projection-valued measure on `E.Naimark` of the chosen minimal Naimark dilation. -/
noncomputable def naimarkPVM (E : PosOpValMeasure X H) : ProjValMeasure X E.Naimark :=
  E.naimark.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose

/-- The canonical dilation operator `E.naimarkOp` is an isometry. -/
theorem isometry_naimarkOp (E : PosOpValMeasure X H) : Isometry E.naimarkOp :=
  E.naimark.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1

/-- The compression identity `E(B) = V† ∘L Q(B) ∘L V` for the chosen minimal Naimark dilation. -/
@[simp]
theorem naimark_effect (E : PosOpValMeasure X H) (B : Set X) (hB : MeasurableSet B) :
    E.naimarkOp.adjoint.comp ((E.naimarkPVM.proj B hB).comp E.naimarkOp) = E.effect B hB :=
  (E.naimark.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.1 B hB).symm

/-- Minimality of the chosen Naimark dilation: the span of `{Q(B) (V ξ)}` is dense in
`E.Naimark`. -/
theorem topologicalClosure_span_naimark (E : PosOpValMeasure X H) :
    (Submodule.span ℂ
      {x : E.Naimark | ∃ (B : Set X) (hB : MeasurableSet B) (ξ : H),
        x = E.naimarkPVM.proj B hB (E.naimarkOp ξ)}).topologicalClosure = ⊤ :=
  E.naimark.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2

/-! ## Unitary uniqueness of minimal dilations -/

/-- Any dilation identity `E(B) = V† ∘L Q(B) ∘L V` automatically forces `V` to be an isometry
(by evaluating at `Set.univ`). -/
theorem isometry_of_naimark_effect {E : PosOpValMeasure X H}
    {K : Type w} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (V : H →L[ℂ] K) (Q : ProjValMeasure X K)
    (hE : ∀ (B : Set X) (hB : MeasurableSet B),
      E.effect B hB = V.adjoint.comp ((Q.proj B hB).comp V)) :
    Isometry V := by
  have huniv : V.adjoint.comp V = ContinuousLinearMap.id ℂ H := by
    simpa [Q.proj_univ, E.effect_univ] using (hE Set.univ MeasurableSet.univ).symm
  refine (AddMonoidHomClass.isometry_iff_norm V).mpr fun ξ => ?_
  have hinner : ⟪V ξ, V ξ⟫_ℂ = ⟪ξ, ξ⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right]
    simpa using congrArg (fun T : H →L[ℂ] H => ⟪ξ, T ξ⟫_ℂ) huniv
  have hsr : ‖V ξ‖ ^ 2 = ‖ξ‖ ^ 2 := by
    simp only [inner_self_eq_norm_sq_to_K] at hinner
    exact_mod_cast hinner
  nlinarith [norm_nonneg (V ξ), norm_nonneg ξ]

/-- Any two minimal Naimark dilations of `E` are intertwined by a unique unitary preserving the
isometric embedding and every spectral projection. -/
theorem existsUnique_unitary_of_minimal (E : PosOpValMeasure X H)
    {K₁ : Type w} [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
    {K₂ : Type w'} [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
    (V₁ : H →L[ℂ] K₁) (Q₁ : ProjValMeasure X K₁)
    (V₂ : H →L[ℂ] K₂) (Q₂ : ProjValMeasure X K₂)
    (hE₁ : ∀ (B : Set X) (hB : MeasurableSet B),
      E.effect B hB = V₁.adjoint.comp ((Q₁.proj B hB).comp V₁))
    (hmin₁ : (Submodule.span ℂ
      {x : K₁ | ∃ (B : Set X) (hB : MeasurableSet B) (ξ : H),
        x = Q₁.proj B hB (V₁ ξ)}).topologicalClosure = ⊤)
    (hE₂ : ∀ (B : Set X) (hB : MeasurableSet B),
      E.effect B hB = V₂.adjoint.comp ((Q₂.proj B hB).comp V₂))
    (hmin₂ : (Submodule.span ℂ
      {x : K₂ | ∃ (B : Set X) (hB : MeasurableSet B) (ξ : H),
        x = Q₂.proj B hB (V₂ ξ)}).topologicalClosure = ⊤) :
    ∃! U : K₁ ≃ₗᵢ[ℂ] K₂,
      (∀ ξ, U (V₁ ξ) = V₂ ξ) ∧
      ∀ (B : Set X) (hB : MeasurableSet B) (x : K₁), U (Q₁.proj B hB x) = Q₂.proj B hB (U x) := by
  obtain ⟨U, ⟨hUV, hUπ⟩, hUuniq⟩ :=
    existsUnique_stinespring_intertwiner E V₁ Q₁ V₂ Q₂ hE₁ hmin₁ hE₂ hmin₂
  refine ⟨U, ⟨hUV, fun B hB x => by
      simpa [Q₁.integral_indicator hB, Q₂.integral_indicator hB] using
        hUπ (BoundedBorelFunction.indicator B hB 1) x⟩,
    fun W ⟨hWV, hWQ⟩ => hUuniq W ⟨hWV, fun f x => ?_⟩⟩
  have hcl : IsClosed {g : BoundedBorelFunction X | W (Q₁.integral g x) = Q₂.integral g (W x)} :=
    isClosed_eq
      (W.continuous.comp
        ((ContinuousLinearMap.apply ℂ K₁ x).continuous.comp Q₁.continuous_integral))
      ((ContinuousLinearMap.apply ℂ K₂ (W x)).continuous.comp Q₂.continuous_integral)
  refine BoundedBorelFunction.denseRange_ofSimpleFunc.induction_on f hcl fun s => ?_
  rw [indicator_eq_sum_simpleFunc s, map_sum, map_sum, sum_apply, sum_apply, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [map_smul, smul_apply, Q₁.integral_indicator, Q₂.integral_indicator]
  exact congrArg (c • ·) (hWQ (s ⁻¹' {c}) (s.measurableSet_fiber c) x)

section Minimal

variable (E : PosOpValMeasure X H)
  {K : Type w} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (V : H →L[ℂ] K) (Q : ProjValMeasure X K)
  (hE : ∀ (B : Set X) (hB : MeasurableSet B),
    E.effect B hB = V.adjoint.comp ((Q.proj B hB).comp V))
  (hmin : (Submodule.span ℂ
    {x : K | ∃ (B : Set X) (hB : MeasurableSet B) (ξ : H),
      x = Q.proj B hB (V ξ)}).topologicalClosure = ⊤)

include hE hmin in
/-- Existence and uniqueness of the unitary intertwiner from `E.Naimark` to any minimal Naimark
dilation `(K, V, Q)` of `E`. -/
theorem existsUnique_naimarkEquiv :
    ∃! U : E.Naimark ≃ₗᵢ[ℂ] K,
      (∀ ξ, U (E.naimarkOp ξ) = V ξ) ∧
      ∀ (B : Set X) (hB : MeasurableSet B) (x : E.Naimark),
        U (E.naimarkPVM.proj B hB x) = Q.proj B hB (U x) :=
  E.existsUnique_unitary_of_minimal E.naimarkOp E.naimarkPVM V Q
    (fun B hB => (E.naimark_effect B hB).symm) E.topologicalClosure_span_naimark hE hmin

/-- The unique unitary equivalence from `E.Naimark` to any minimal Naimark dilation `(K, V, Q)`
of `E`. -/
noncomputable def naimarkEquiv : E.Naimark ≃ₗᵢ[ℂ] K :=
  (E.existsUnique_naimarkEquiv V Q hE hmin).choose

/-- `E.naimarkEquiv` sends the canonical embedding `E.naimarkOp` to `V`. -/
@[simp]
theorem naimarkEquiv_naimarkOp (ξ : H) :
    E.naimarkEquiv V Q hE hmin (E.naimarkOp ξ) = V ξ :=
  (E.existsUnique_naimarkEquiv V Q hE hmin).choose_spec.1.1 ξ

/-- `E.naimarkEquiv` intertwines the canonical PVM with `Q`. -/
@[simp]
theorem naimarkEquiv_intertwines (B : Set X) (hB : MeasurableSet B) (x : E.Naimark) :
    E.naimarkEquiv V Q hE hmin (E.naimarkPVM.proj B hB x) =
      Q.proj B hB (E.naimarkEquiv V Q hE hmin x) :=
  (E.existsUnique_naimarkEquiv V Q hE hmin).choose_spec.1.2 B hB x

/-- Any unitary `U : E.Naimark ≃ₗᵢ[ℂ] K` intertwining the embedding and every spectral projection
equals `E.naimarkEquiv`. -/
theorem naimarkEquiv_unique (U : E.Naimark ≃ₗᵢ[ℂ] K)
    (hV : ∀ ξ, U (E.naimarkOp ξ) = V ξ)
    (hQ : ∀ (B : Set X) (hB : MeasurableSet B) (x : E.Naimark),
      U (E.naimarkPVM.proj B hB x) = Q.proj B hB (U x)) :
    U = E.naimarkEquiv V Q hE hmin :=
  (E.existsUnique_naimarkEquiv V Q hE hmin).choose_spec.2 U ⟨hV, hQ⟩

end Minimal

/-- On a trivial Hilbert space, the canonical minimal Naimark dilation space is trivial. -/
instance subsingleton_naimark [Subsingleton H] (E : PosOpValMeasure X H) :
    Subsingleton E.Naimark := by
  have hbot : Submodule.span ℂ
      {x : E.Naimark | ∃ (B : Set X) (hB : MeasurableSet B) (ξ : H),
        x = E.naimarkPVM.proj B hB (E.naimarkOp ξ)} = ⊥ := by
    refine le_bot_iff.mp (Submodule.span_le.mpr ?_)
    rintro _ ⟨B, hB, ξ, rfl⟩
    simp [Subsingleton.elim ξ 0]
  have htop : (⊥ : Submodule ℂ E.Naimark) = ⊤ := by
    rw [← E.topologicalClosure_span_naimark, hbot]
    exact le_antisymm bot_le
      (Submodule.topologicalClosure_minimal ⊥ le_rfl (isClosed_singleton (x := (0 : E.Naimark))))
  exact (subsingleton_iff_forall_eq 0).mpr fun x =>
    (Submodule.mem_bot ℂ).mp (htop.symm ▸ Submodule.mem_top (x := x))

end PosOpValMeasure

namespace ProjValMeasure

variable {X : Type u} [MeasurableSpace X]
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A projection-valued measure `P` is a minimal Naimark dilation of itself (with `V = id`). -/
theorem toPosOpValMeasure_isMinimalDilation (P : ProjValMeasure X H) :
    (∀ (B : Set X) (hB : MeasurableSet B),
      P.toPosOpValMeasure.effect B hB =
        (ContinuousLinearMap.id ℂ H).adjoint.comp
          ((P.proj B hB).comp (ContinuousLinearMap.id ℂ H))) ∧
    (Submodule.span ℂ
      {x : H | ∃ (B : Set X) (hB : MeasurableSet B) (ξ : H),
        x = P.proj B hB (ContinuousLinearMap.id ℂ H ξ)}).topologicalClosure = ⊤ := by
  refine ⟨fun B hB => by ext ξ; simp, eq_top_iff.mpr fun x _ => ?_⟩
  exact Submodule.le_topologicalClosure _
    (Submodule.subset_span ⟨Set.univ, MeasurableSet.univ, x, by simp [P.proj_univ]⟩)

/-- Any minimal Naimark dilation of a PVM `P` is uniquely unitarily equivalent to `(H, id, P)`. -/
theorem existsUnique_unitary_of_minimal_toPosOpValMeasure (P : ProjValMeasure X H)
    {K : Type w} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (V : H →L[ℂ] K) (Q : ProjValMeasure X K)
    (hE : ∀ (B : Set X) (hB : MeasurableSet B),
      P.toPosOpValMeasure.effect B hB = V.adjoint.comp ((Q.proj B hB).comp V))
    (hmin : (Submodule.span ℂ
      {x : K | ∃ (B : Set X) (hB : MeasurableSet B) (ξ : H),
        x = Q.proj B hB (V ξ)}).topologicalClosure = ⊤) :
    ∃! U : H ≃ₗᵢ[ℂ] K,
      (∀ ξ, U ξ = V ξ) ∧
      ∀ (B : Set X) (hB : MeasurableSet B) (x : H), U (P.proj B hB x) = Q.proj B hB (U x) :=
  P.toPosOpValMeasure.existsUnique_unitary_of_minimal
    (ContinuousLinearMap.id ℂ H) P V Q
    P.toPosOpValMeasure_isMinimalDilation.1 P.toPosOpValMeasure_isMinimalDilation.2 hE hmin

end ProjValMeasure

end TauCeti
