/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Holomorphic
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import TauCeti.AlgebraicTopology.Singular.LocalHomology.FrameChange
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Isolating
import TauCeti.Analysis.Analytic.IsolatedCriticalPoints
import TauCeti.Analysis.Calculus.DSlope.Analytic
import TauCeti.Analysis.Calculus.DSlope.Integral
import TauCeti.Geometry.Symplectic.JHolomorphic.Coincidence
import TauCeti.LinearAlgebra.Complex.Determinant

/-!
# The count of double points near a critical point of a holomorphic curve

Let `u : ℂ → ℂ²` be holomorphic and injective near `z₀`, with a critical point at `z₀`, such as the
cusp `z ↦ (z ^ 2, z ^ 3)` at the origin. A small perturbation of `u` which is an immersion near `z₀`
acquires double points there: pairs `z ≠ w` with the same image. This file shows that their number,
counted with local intersection numbers, does not depend on the perturbation, and is positive.

The invariant that computes it is the local index at `(z₀, z₀)` of the *divided difference*

`D (z, w) = (u w - u z) / (w - z)`, with `D (z, z) = u' z`,

that is of `(z, w) ↦ dslope u z w`. It is holomorphic on `ℂ²`, and its zeros are the pairs `z ≠ w`
with `u z = u w` and the diagonal pairs `(z, z)` with `u' z = 0`.

* At a double point `(z, w)`, `z ≠ w`, the difference `F (z, w) = u z - u w`, whose local index is
  the local intersection number of the two sheets, is `D` times the nonzero complex number `z - w`.
  So `F` and `D` have the same local index there
  (`TauCeti.HomologicalOrientation.localIndex_eq_localIndex_dslope`).
* When `u` is injective near its critical point `z₀`, the point `(z₀, z₀)` is an isolated zero of
  `D`, so its local index is positive
  (`TauCeti.HomologicalOrientation.localIndex_dslope_pos`).
* Let `u_x` be a family of holomorphic curves with `u_{x₀} = u`. For `x` near `x₀` the divided
  difference of `u_x` has no zeros on the boundary of a small bidisc about `(z₀, z₀)`, and by
  Rouché's principle the same count of zeros in it as `D`. When `u_x` is an immersion on the disc,
  none of these zeros is on the diagonal: they are the double points of `u_x`. So these are finitely
  many, and their local intersection numbers add up to the local index of `D` at `(z₀, z₀)`
  (`TauCeti.HomologicalOrientation.eventually_finite_and_finsum_localIndex_eq`).

Both `(z, w)` and `(w, z)` are counted, so the sum over ordered pairs is twice the sum over the
double points of the image curve: the local index of `D` at `(z₀, z₀)` plays the role of `2 δ`, for
`δ` the number of double points that the singularity of `u` at `z₀` absorbs.

## Main results

* `TauCeti.HomologicalOrientation.localIndex_eq_localIndex_dslope`: the local intersection number at
  a double point is the local index of the divided difference.
* `TauCeti.HomologicalOrientation.localIndex_pos_of_finite_doublePoints`: each of finitely many
  double points of a holomorphic curve counts positively.
* `TauCeti.HomologicalOrientation.localIndex_dslope_pos`: the local index of the divided difference
  at a critical point of a locally injective curve is positive.
* `TauCeti.HomologicalOrientation.eventually_finite_and_finsum_localIndex_eq`: the count of the
  double points of a nearby immersed curve.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS Colloquium
  Publications 52, 2012, Appendix E.2 (the contribution of a critical point to the number of double
  points of a curve).
* J. Milnor, *Singular Points of Complex Hypersurfaces*, Annals of Mathematics Studies 61,
  Princeton University Press, 1968, §10 (the number `δ` of double points of a singularity).
-/

public section

noncomputable section

open Filter Metric Module Set Topology TopologicalSpace

namespace TauCeti

namespace HomologicalOrientation

variable {n : ℕ} (o : HomologicalOrientation (ℂ × ℂ) (ℂ × ℂ) n)
  (hn : finrank ℝ (ℂ × ℂ) = n) {F D : C(ℂ × ℂ, ℂ × ℂ)} {u : ℂ → ℂ × ℂ}

/-- The divided difference vanishes at the double points and at the critical points. -/
private theorem dslope_eq_zero_iff {a b : ℂ} :
    dslope u a b = 0 ↔ a ≠ b ∧ u a = u b ∨ a = b ∧ deriv u a = 0 := by
  rcases eq_or_ne a b with rfl | h
  · simp
  · rw [← smul_eq_zero_iff_right (sub_ne_zero.2 h.symm), sub_smul_dslope, sub_eq_zero]
    simp [h, eq_comm]

private theorem isOpen_offDiag {U : Set ℂ} (hU : IsOpen U) : IsOpen U.offDiag := by
  rw [offDiag_eq_sep_prod]
  exact (hU.prod hU).inter (isOpen_ne_fun continuous_fst continuous_snd)

include hn in
/-- **The local intersection number at a double point through the divided difference.** Let
`u z = u w` with `z ≠ w`. If near `(z, w)` the map `F` is the difference `(a, b) ↦ u a - u b` and
`D` is the divided difference `(a, b) ↦ dslope u a b`, then `F` and `D` have the same local index at
`(z, w)`: `F` is `D` multiplied by the nonzero complex number `a - b`. -/
theorem localIndex_eq_localIndex_dslope {q : ℂ × ℂ} (hq : q.1 ≠ q.2) (h : u q.1 = u q.2)
    (hF : ∀ᶠ p in 𝓝 q, F p = u p.1 - u p.2) (hD : ∀ᶠ p in 𝓝 q, D p = dslope u p.1 p.2) :
    o.localIndex o F q = o.localIndex o D q := by
  let T : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ := fun p ↦
    ((p.1 - p.2) • ContinuousLinearMap.id ℂ (ℂ × ℂ)).restrictScalars ℝ
  have hdet : 0 < (T q).det := LinearMap.det_restrictScalars_pos_iff_injective.2 fun v w hvw ↦
    smul_right_injective _ (sub_ne_zero.2 hq) hvw
  have hT : Continuous T :=
    (ContinuousLinearMap.restrictScalarsL ℂ (ℂ × ℂ) (ℂ × ℂ) ℝ ℝ).continuous.comp (by fun_prop :
      Continuous fun p : ℂ × ℂ ↦ (p.1 - p.2) • ContinuousLinearMap.id ℂ (ℂ × ℂ))
  have key := o.localIndex_eq_sign_det_mul_of_eventually_eq_apply o hn (F := D) (G' := F) (T := T)
    (by
      filter_upwards [hF, hD] with p hp hp'
      rw [hp, hp', ← neg_sub (u p.2), ← sub_smul_dslope, ← neg_smul, neg_sub]
      rfl) hT.continuousAt hdet.ne'
    (by rw [hD.self_of_nhds, dslope_eq_zero_iff]; exact Or.inl ⟨hq, h⟩)
  rw [key, sign_pos hdet, SignType.coe_one, one_mul]

include hn in
/-- **Double points of a holomorphic curve count positively.** Let `u` be holomorphic on an open set
`U` with only finitely many double points there. Then at each of them the local intersection number,
the local index of the difference `(a, b) ↦ u a - u b`, is positive. -/
theorem localIndex_pos_of_finite_doublePoints {U : Set ℂ} (hU : IsOpen U)
    (hu : AnalyticOnNhd ℂ u U) (hfin : {q ∈ U.offDiag | u q.1 = u q.2}.Finite) {q : ℂ × ℂ}
    (hq : q ∈ U.offDiag) (h : u q.1 = u q.2) (hF : ∀ᶠ p in 𝓝 q, F p = u p.1 - u p.2) :
    0 < o.localIndex o F q := by
  have hFa : AnalyticAt ℂ F q :=
    (((hu _ hq.1).comp analyticAt_fst).sub ((hu _ hq.2.1).comp analyticAt_snd)).congr
      (hF.mono fun _ hp ↦ hp.symm)
  refine o.localIndex_pos_of_analyticAt hn hFa ?_
  have hne := (hfin.subset sdiff_subset : ({q ∈ U.offDiag | u q.1 = u q.2} \ {q}).Finite)
    |>.isClosed.isOpen_compl.mem_nhds fun h ↦ h.2 rfl
  filter_upwards [nhdsWithin_le_nhds hF, nhdsWithin_le_nhds hne,
    nhdsWithin_le_nhds ((isOpen_offDiag hU).mem_nhds hq), self_mem_nhdsWithin] with p hp hpS hpU hpq
  rw [hp, hF.self_of_nhds, h, sub_self, sub_ne_zero]
  exact fun hp' ↦ hpS ⟨⟨hpU, hp'⟩, hpq⟩

include hn in
/-- **The divided difference has positive local index at a critical point.** Let `u` be holomorphic
at `z₀` and injective near `z₀`, with `u' z₀ = 0`. Then the local index at `(z₀, z₀)` of the divided
difference `(a, b) ↦ dslope u a b` is positive. -/
theorem localIndex_dslope_pos {z₀ : ℂ} (hu : AnalyticAt ℂ u z₀) (hinj : ∃ U ∈ 𝓝 z₀, U.InjOn u)
    (hcrit : deriv u z₀ = 0) (hD : ∀ᶠ p in 𝓝 (z₀, z₀), D p = dslope u p.1 p.2) :
    0 < o.localIndex o D (z₀, z₀) := by
  obtain ⟨U, hU, hinj⟩ := hinj
  -- `z₀` is isolated in its fibre, so it is an isolated critical point.
  have hderiv : ∀ᶠ z in 𝓝 z₀, z ≠ z₀ → deriv u z ≠ 0 := by
    have hiso : ∀ᶠ z in 𝓝[≠] z₀, u z ≠ u z₀ := by
      filter_upwards [nhdsWithin_le_nhds hU, self_mem_nhdsWithin] with z hz hzz₀ h
      exact hzz₀ (hinj hz (mem_of_mem_nhds hU) h)
    obtain ⟨r, ⟨-, -, hr'⟩, hr⟩ :=
      ((AnalyticAt.eventually_analyticOnNhd_closedBall_and_ne_and_deriv_ne_zero hu hiso).and
        self_mem_nhdsWithin).exists
    exact eventually_of_mem (ball_mem_nhds z₀ hr) hr'
  refine o.localIndex_pos_of_analyticAt hn
    ((hu.dslope_uncurry hu).congr (hD.mono fun _ hp ↦ hp.symm)) ?_
  filter_upwards [nhdsWithin_le_nhds hD, self_mem_nhdsWithin,
    nhdsWithin_le_nhds ((continuous_fst.tendsto (z₀, z₀)).eventually (hderiv.and hU)),
    nhdsWithin_le_nhds ((continuous_snd.tendsto (z₀, z₀)).eventually hU)] with p hp hpne h₁ h₂
  rw [hp, hD.self_of_nhds, dslope_same, hcrit, Ne, dslope_eq_zero_iff]
  rintro (⟨hne, h⟩ | ⟨heq, h⟩)
  · exact hne (hinj h₁.2 h₂ h)
  · exact h₁.1 (fun h ↦ hpne (Prod.ext h (heq ▸ h))) h

/-- A compact set of double points of a holomorphic curve, relatively open in the set of all of them
and at which the curve is immersed, is finite. -/
private theorem finite_doublePoints_of_isCompact (hu : Differentiable ℂ u) {U : Set ℂ}
    (hU : IsOpen U) (hS : IsCompact {q ∈ U.offDiag | u q.1 = u q.2})
    (himm : ∀ z ∈ U, deriv u z ≠ 0) : {q ∈ U.offDiag | u q.1 = u q.2}.Finite := by
  have hfd (z v : ℂ) : fderiv ℝ u z v = v • deriv u z := by
    rw [(hu z).hasDerivAt.complexToReal_fderiv'.fderiv]
    conv_rhs => rw [← Complex.re_add_im v]
    simp [add_smul, mul_smul, mul_comm]
  have hCR : ∀ z ∈ (univ : Set ℂ), fderiv ℝ u z 1 + (Complex.I •
      ContinuousLinearMap.id ℂ (ℂ × ℂ)).restrictScalars ℝ (fderiv ℝ u z Complex.I) = 0 := by
    intro z _
    simp [hfd, smul_smul]
  have hC (m : WithTop ℕ∞) : ContDiffOn ℝ m u univ := (hu.contDiff.restrict_scalars ℝ).contDiffOn
  refine finite_setOf_apply_eq_of_isCompact
    (J := fun _ ↦ (Complex.I • ContinuousLinearMap.id ℂ (ℂ × ℂ)).restrictScalars ℝ) isOpen_univ
    isOpen_univ (hC 2) contDiffOn_const (mapsTo_univ _ _)
    (fun _ _ v ↦ by simp [smul_smul]) hCR isOpen_univ (hC 1) hCR (isOpen_offDiag hU)
    (by simp) hS
    fun q hq _ h ↦ himm _ hq.1 ?_
  simpa [h] using (hfd q.1 1).symm

/-- The open bidisc of radius `r` about `(z₀, z₀)`. -/
private def bidisc (z₀ : ℂ) (r : ℝ) : Opens (ℂ × ℂ) :=
  ⟨ball z₀ r ×ˢ ball z₀ r, isOpen_ball.prod isOpen_ball⟩

private theorem closure_bidisc (z₀ : ℂ) {r : ℝ} (hr : 0 < r) :
    closure (bidisc z₀ r : Set (ℂ × ℂ)) = closedBall z₀ r ×ˢ closedBall z₀ r := by
  simp only [bidisc, Opens.coe_mk, closure_prod_eq, closure_ball z₀ hr.ne']

private theorem isCompact_closure_bidisc (z₀ : ℂ) {r : ℝ} (hr : 0 < r) :
    IsCompact (closure (bidisc z₀ r : Set (ℂ × ℂ))) :=
  closure_bidisc z₀ hr ▸ (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)

/-- **The count of double points as a degree.** Let the holomorphic curve `u` be immersed on the
open disc of radius `r` about `z₀`, and let its divided difference `D` have no zero on the boundary
of the bidisc. Then `u` has finitely many double points in the open disc, and their local
intersection numbers add up to the local degree of `D` on the bidisc at `0`. -/
private theorem finite_and_finsum_localIndex_eq_localDegree (hu : Differentiable ℂ u) {z₀ : ℂ}
    {r : ℝ} (hr : 0 < r) (himm : ∀ z ∈ ball z₀ r, deriv u z ≠ 0)
    (hD : ∀ q, D q = dslope u q.1 q.2)
    (hfr : ∀ q ∈ frontier (bidisc z₀ r : Set (ℂ × ℂ)), D q ≠ 0) :
    {q ∈ (ball z₀ r).offDiag | u q.1 = u q.2}.Finite ∧
      ∀ F : C(ℂ × ℂ, ℂ × ℂ), (∀ q ∈ ball z₀ r ×ˢ ball z₀ r, F q = u q.1 - u q.2) →
        ∑ᶠ q ∈ {q ∈ (ball z₀ r).offDiag | u q.1 = u q.2}, o.localIndex o F q =
          (o.comap (bidisc z₀ r).isOpenEmbedding').localDegree o hn
            (D.restrict (bidisc z₀ r)) 0 := by
  set V := bidisc z₀ r with hV
  -- The zeros of the divided difference in the bidisc are the double points of `u`.
  have hS : D ⁻¹' {0} ∩ V = {q ∈ (ball z₀ r).offDiag | u q.1 = u q.2} := by
    ext q
    simp only [hV, bidisc, mem_inter_iff, mem_preimage, hD, mem_singleton_iff,
      dslope_eq_zero_iff, SetLike.mem_coe, Opens.mem_mk, mem_prod, mem_ofPred_eq, mem_offDiag]
    constructor
    · rintro ⟨⟨hne, h⟩ | ⟨-, h⟩, h₁, h₂⟩
      · exact ⟨⟨h₁, h₂, hne⟩, h⟩
      · exact absurd h (himm _ h₁)
    · rintro ⟨⟨h₁, h₂, hne⟩, h⟩
      exact ⟨Or.inl ⟨hne, h⟩, h₁, h₂⟩
  have hScl : D ⁻¹' {0} ∩ V = D ⁻¹' {0} ∩ closure (V : Set (ℂ × ℂ)) :=
    Subset.antisymm (inter_subset_inter_right _ subset_closure) fun q hq ↦ ⟨hq.1,
      by_contra fun hqV ↦ hfr q (V.isOpen.frontier_eq ▸ ⟨hq.2, hqV⟩) hq.1⟩
  have hfin : {q ∈ (ball z₀ r).offDiag | u q.1 = u q.2}.Finite :=
    finite_doublePoints_of_isCompact hu isOpen_ball (hS ▸ hScl ▸
      (isCompact_closure_bidisc z₀ hr).inter_left (isClosed_singleton.preimage D.continuous)) himm
  refine ⟨hfin, fun F hF ↦ ?_⟩
  have hfinD : (D ⁻¹' {0} ∩ V).Finite := hS ▸ hfin
  rw [o.localDegree_restrict_eq_sum_localIndex o hn hn hfinD,
    ← finsum_mem_eq_finite_toFinset_sum, hS]
  refine finsum_mem_congr (M := ℤ) rfl fun q hq ↦ ?_
  exact o.localIndex_eq_localIndex_dslope hn hq.1.2.2 hq.2
    (eventually_of_mem (V.isOpen.mem_nhds ⟨hq.1.1, hq.1.2.1⟩) hF) (.of_forall hD)

include hn in
/-- **The count of double points near a critical point is invariant.** Let `u x` be a family of
holomorphic curves in `ℂ²` whose derivatives are jointly continuous, and let the curve `u x₀` be
injective on the closed disc of radius `r` about `z₀`, with `z₀` as its only critical point there.
Then for every `x` near `x₀` such that `u x` is an immersion on the open disc, `u x` has finitely
many double points in the open disc, and their local intersection numbers, the local indices of
`F (z, w) = u x z - u x w`, add up to the local index at `(z₀, z₀)` of the divided difference
`D (z, w) = dslope (u x₀) z w` of the unperturbed curve. -/
theorem eventually_finite_and_finsum_localIndex_eq {X : Type*} [TopologicalSpace X]
    {u : X → ℂ → ℂ × ℂ} (hu : ∀ x, Differentiable ℂ (u x))
    (hu' : Continuous fun q : X × ℂ ↦ deriv (u q.1) q.2) {x₀ : X} {z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hinj : (closedBall z₀ r).InjOn (u x₀))
    (hcrit : ∀ z ∈ closedBall z₀ r, deriv (u x₀) z = 0 ↔ z = z₀)
    (hD : ∀ q, D q = dslope (u x₀) q.1 q.2) :
    ∀ᶠ x in 𝓝 x₀, (∀ z ∈ ball z₀ r, deriv (u x) z ≠ 0) →
      {q ∈ (ball z₀ r).offDiag | u x q.1 = u x q.2}.Finite ∧
        ∀ F : C(ℂ × ℂ, ℂ × ℂ), (∀ q ∈ ball z₀ r ×ˢ ball z₀ r, F q = u x q.1 - u x q.2) →
          ∑ᶠ q ∈ {q ∈ (ball z₀ r).offDiag | u x q.1 = u x q.2}, o.localIndex o F q =
            o.localIndex o D (z₀, z₀) := by
  have hcont := continuous_uncurry_dslope hu hu'
  let E (x : X) : C(ℂ × ℂ, ℂ × ℂ) :=
    ⟨fun q ↦ dslope (u x) q.1 q.2, hcont.comp (Continuous.prodMk_right x)⟩
  set V := bidisc z₀ r
  have hVc : IsCompact (closure (V : Set (ℂ × ℂ))) := isCompact_closure_bidisc z₀ hr
  -- The only zero of `D` in the closed bidisc is `(z₀, z₀)`.
  have hz₀V : (z₀, z₀) ∈ V := ⟨mem_ball_self hr, mem_ball_self hr⟩
  have hzero : ∀ q ∈ closure (V : Set (ℂ × ℂ)), D q = 0 → q = (z₀, z₀) := by
    rintro ⟨z, w⟩ hq h
    rw [closure_bidisc z₀ hr] at hq
    rw [hD, dslope_eq_zero_iff] at h
    rcases h with ⟨hne, h⟩ | ⟨rfl : z = w, h⟩
    · exact absurd (hinj hq.1 hq.2 h) hne
    · rw [(hcrit z hq.1).1 h]
  have hDfib : D ⁻¹' {0} ∩ V = {(z₀, z₀)} := by
    refine Subset.antisymm (fun q hq ↦ hzero q (subset_closure hq.2) hq.1)
      (singleton_subset_iff.2 ⟨?_, hz₀V⟩)
    rw [mem_preimage, hD, dslope_same]
    exact (hcrit z₀ (mem_closedBall_self hr.le)).2 rfl
  have hfinD : (D ⁻¹' {0} ∩ V).Finite := hDfib ▸ finite_singleton _
  -- For `x` near `x₀`, the divided difference of `u x` is close to `D` on the boundary.
  obtain ⟨b, hb, hbD, hdeg⟩ := o.exists_pos_forall_localDegree_restrict_eq o hn hn hVc
    (f := D) (y := 0) fun q hq h ↦ (V.isOpen.frontier_eq ▸ hq).2 (hzero q hq.1 h ▸ hz₀V)
  have hnear : ∀ᶠ x in 𝓝 x₀, ∀ q ∈ frontier (V : Set (ℂ × ℂ)), ‖E x q - D q‖ < b := by
    refine (hVc.of_isClosed_subset isClosed_frontier
      frontier_subset_closure).eventually_forall_of_forall_eventually fun q _ ↦ ?_
    have hc : Continuous fun p : X × ℂ × ℂ ↦ ‖E p.1 p.2 - D p.2‖ :=
      (hcont.sub (D.continuous.comp continuous_snd)).norm
    exact hc.continuousAt.eventually_lt continuousAt_const (by simpa [E, hD] using hb)
  filter_upwards [hnear] with x hx himm
  obtain ⟨hfin, hsum⟩ := o.finite_and_finsum_localIndex_eq_localDegree hn (hu x) hr himm
    (D := E x) (fun _ ↦ rfl) fun q hq h ↦ by simpa [h] using (hx q hq).trans_le (hbD q hq)
  refine ⟨hfin, fun F hF ↦ (hsum F hF).trans ?_⟩
  rw [hdeg (E x) hx, o.localDegree_restrict_eq_sum_localIndex o hn hn hfinD,
    ← finsum_mem_eq_finite_toFinset_sum, hDfib, finsum_mem_singleton]

end HomologicalOrientation

end TauCeti
