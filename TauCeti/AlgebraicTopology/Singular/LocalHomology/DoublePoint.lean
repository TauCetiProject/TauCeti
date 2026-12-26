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
import TauCeti.AlgebraicTopology.Singular.LocalHomology.FrameChange
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Isolating
import TauCeti.Analysis.Analytic.IsolatedCriticalPoints
import TauCeti.Analysis.Calculus.DSlope.Analytic
import TauCeti.Analysis.Calculus.DSlope.Continuous
import TauCeti.Analysis.Calculus.FDeriv.RestrictScalars
import TauCeti.Analysis.Normed.Module.Ball.Retraction
import TauCeti.Geometry.Symplectic.JHolomorphic.Coincidence
import TauCeti.LinearAlgebra.Complex.Determinant
import TauCeti.Topology.Separation.Hausdorff

/-!
# The count of double points near a critical point of a holomorphic curve

Let `u : ℂ → ℂ²` be holomorphic and injective near `z₀`, with a critical point at `z₀`, such as the
cusp `z ↦ (z ^ 2, z ^ 3)` at the origin. A small perturbation of `u` which is an immersion near `z₀`
acquires double points there: pairs `z ≠ w` with the same image. This file shows that their number,
counted with local intersection numbers, does not depend on the perturbation, and is positive.

The invariant that computes it is the local index at `(z₀, z₀)` of the *divided difference*

`D (z, w) = (u w - u z) / (w - z)`, with `D (z, z) = u' z`,

that is of `(z, w) ↦ dslope u z w`. It is holomorphic at `(z, w)` wherever `u` is holomorphic at
`z` and at `w` (`AnalyticAt.dslope_uncurry`), in particular near `(z₀, z₀)`, and its zeros are the
pairs `z ≠ w` with `u z = u w` and the diagonal pairs `(z, z)` with `u' z = 0`.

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
  have hTapply (p v : ℂ × ℂ) : T p v = (p.1 - p.2) • v := by simp [T]
  have hdet : 0 < (T q).det := LinearMap.det_restrictScalars_pos_iff_injective.2 fun v w hvw ↦
    smul_right_injective _ (sub_ne_zero.2 hq) hvw
  have hT : Continuous T :=
    (ContinuousLinearMap.restrictScalarsL ℂ (ℂ × ℂ) (ℂ × ℂ) ℝ ℝ).continuous.comp (by fun_prop :
      Continuous fun p : ℂ × ℂ ↦ (p.1 - p.2) • ContinuousLinearMap.id ℂ (ℂ × ℂ))
  have key := o.localIndex_eq_sign_det_mul_of_eventually_eq_apply o hn (F := D) (G' := F) (T := T)
    (by
      filter_upwards [hF, hD] with p hp hp'
      rw [hp, hp', hTapply, dslope_comm, sub_smul_dslope]) hT.continuousAt hdet.ne'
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
  refine o.localIndex_pos_of_apply_eq_sub hn hF (hu _ hq.1) (hu _ hq.2.1) h ?_
  -- The other double points form a closed set, so `q` is an isolated double point.
  have hne := (hfin.subset sdiff_subset : ({q ∈ U.offDiag | u q.1 = u q.2} \ {q}).Finite)
    |>.isClosed.isOpen_compl.mem_nhds fun h ↦ h.2 rfl
  filter_upwards [nhdsWithin_le_nhds hne, nhdsWithin_le_nhds (hU.offDiag.mem_nhds hq),
    self_mem_nhdsWithin] with p hpS hpU hpq hp'
  exact hpS ⟨⟨hpU, hp'⟩, hpq⟩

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
private theorem finite_doublePoints_of_isCompact {U : Set ℂ} (hU : IsOpen U)
    (hu : DifferentiableOn ℂ u U) (hS : IsCompact {q ∈ U.offDiag | u q.1 = u q.2})
    (himm : ∀ z ∈ U, deriv u z ≠ 0) : {q ∈ U.offDiag | u q.1 = u q.2}.Finite := by
  have hfd {z : ℂ} (hz : z ∈ U) (v : ℂ) : fderiv ℝ u z v = v • deriv u z :=
    ((hu z hz).differentiableAt (hU.mem_nhds hz)).fderiv_restrictScalars_eq_smul_deriv ℝ v
  have hCR : ∀ z ∈ U, fderiv ℝ u z 1 + (Complex.I •
      ContinuousLinearMap.id ℂ (ℂ × ℂ)).restrictScalars ℝ (fderiv ℝ u z Complex.I) = 0 := by
    intro z hz
    simp [hfd hz, smul_smul]
  have hC (m : WithTop ℕ∞) : ContDiffOn ℝ m u U := (hu.contDiffOn hU).restrict_scalars ℝ
  refine finite_setOf_apply_eq_of_isCompact
    (J := fun _ ↦ (Complex.I • ContinuousLinearMap.id ℂ (ℂ × ℂ)).restrictScalars ℝ) hU
    isOpen_univ (hC 2) contDiffOn_const (mapsTo_univ _ _)
    (fun _ _ v ↦ by simp [smul_smul]) hCR hU (hC 1) hCR hU.offDiag
    (fun q hq ↦ ⟨hq.1, hq.2.1⟩) hS
    fun q hq _ h ↦ himm _ hq.1 ?_
  simpa [h] using (hfd hq.1 1).symm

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
private theorem finite_and_finsum_localIndex_eq_localDegree {z₀ : ℂ} {r : ℝ}
    (hu : DifferentiableOn ℂ u (ball z₀ r)) (hr : 0 < r) (himm : ∀ z ∈ ball z₀ r, deriv u z ≠ 0)
    (hD : ∀ q ∈ closedBall z₀ r ×ˢ closedBall z₀ r, D q = dslope u q.1 q.2)
    (hfr : ∀ q ∈ frontier (bidisc z₀ r : Set (ℂ × ℂ)), D q ≠ 0) :
    {q ∈ (ball z₀ r).offDiag | u q.1 = u q.2}.Finite ∧
      ∀ F : C(ℂ × ℂ, ℂ × ℂ), (∀ q ∈ ball z₀ r ×ˢ ball z₀ r, F q = u q.1 - u q.2) →
        ∑ᶠ q ∈ {q ∈ (ball z₀ r).offDiag | u q.1 = u q.2}, o.localIndex o F q =
          (o.comap (bidisc z₀ r).isOpenEmbedding').localDegree o hn
            (D.restrict (bidisc z₀ r)) 0 := by
  set V := bidisc z₀ r
  have hDV : ∀ q ∈ V, D q = dslope u q.1 q.2 := fun q hq ↦
    hD q ⟨ball_subset_closedBall hq.1, ball_subset_closedBall hq.2⟩
  -- The zeros of the divided difference in the bidisc are the double points of `u`.
  have hS : D ⁻¹' {0} ∩ V = {q ∈ (ball z₀ r).offDiag | u q.1 = u q.2} := by
    ext q
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_ofPred_eq, mem_offDiag]
    constructor
    · rintro ⟨h, h₁, h₂⟩
      rcases dslope_eq_zero_iff.1 (hDV q ⟨h₁, h₂⟩ ▸ h) with ⟨hne, h⟩ | ⟨-, h⟩
      · exact ⟨⟨h₁, h₂, hne⟩, h⟩
      · exact absurd h (himm _ h₁)
    · rintro ⟨⟨h₁, h₂, hne⟩, h⟩
      exact ⟨hDV q ⟨h₁, h₂⟩ ▸ dslope_eq_zero_iff.2 (Or.inl ⟨hne, h⟩), h₁, h₂⟩
  have hScl : D ⁻¹' {0} ∩ V = D ⁻¹' {0} ∩ closure (V : Set (ℂ × ℂ)) :=
    Subset.antisymm (inter_subset_inter_right _ subset_closure) fun q hq ↦ ⟨hq.1,
      by_contra fun hqV ↦ hfr q (V.isOpen.frontier_eq ▸ ⟨hq.2, hqV⟩) hq.1⟩
  have hfin : {q ∈ (ball z₀ r).offDiag | u q.1 = u q.2}.Finite :=
    finite_doublePoints_of_isCompact isOpen_ball hu (hS ▸ hScl ▸
      (isCompact_closure_bidisc z₀ hr).inter_left (isClosed_singleton.preimage D.continuous)) himm
  refine ⟨hfin, fun F hF ↦ ?_⟩
  have hfinD : (D ⁻¹' {0} ∩ V).Finite := hS ▸ hfin
  rw [o.localDegree_restrict_eq_sum_localIndex o hn hn hfinD,
    ← finsum_mem_eq_finite_toFinset_sum, hS]
  refine finsum_mem_congr (M := ℤ) rfl fun q hq ↦ ?_
  exact o.localIndex_eq_localIndex_dslope hn hq.1.2.2 hq.2
    (eventually_of_mem (V.isOpen.mem_nhds ⟨hq.1.1, hq.1.2.1⟩) hF)
    (eventually_of_mem (V.isOpen.mem_nhds ⟨hq.1.1, hq.1.2.1⟩) hDV)

/-- **The divided differences of a family as continuous maps.** Let the curves `u x` be holomorphic
on an open set `U` containing the closed disc of radius `r` about `z₀`, with jointly continuous
derivatives on `U`. Then there are continuous maps `E x`, depending jointly continuously on `x`,
which agree on the closed bidisc with the divided differences `(a, b) ↦ dslope (u x) a b`. -/
private theorem exists_continuous_eq_dslope {X : Type*} [TopologicalSpace X]
    {u : X → ℂ → ℂ × ℂ} {U : Set ℂ} (hU : IsOpen U) (hu : ∀ x, DifferentiableOn ℂ (u x) U)
    (hu' : ContinuousOn (fun q : X × ℂ ↦ deriv (u q.1) q.2) (univ ×ˢ U)) {z₀ : ℂ} {r : ℝ}
    (hr : 0 < r) (hrU : closedBall z₀ r ⊆ U) :
    ∃ E : X → C(ℂ × ℂ, ℂ × ℂ), Continuous (fun p : X × ℂ × ℂ ↦ E p.1 p.2) ∧
      ∀ x, ∀ q ∈ closedBall z₀ r ×ˢ closedBall z₀ r, E x q = dslope (u x) q.1 q.2 := by
  -- The divided differences are jointly continuous on the bidisc of a radius `δ + r` with
  -- `ball z₀ (δ + r) ⊆ U`; compose them with the retraction `ρ` onto the closed disc.
  obtain ⟨δ, hδ, hδU⟩ := (isCompact_closedBall z₀ r).exists_thickening_subset_open hU hrU
  rw [thickening_closedBall hδ hr.le] at hδU
  have hcont := continuousOn_uncurry_dslope (s := univ) isOpen_ball (convex_ball z₀ (δ + r))
    (fun x _ ↦ (hu x).mono hδU) (hu'.mono (prod_mono subset_rfl hδU))
  set ρ := centeredRadialRetraction z₀ r
  have hρ (z : ℂ) : ρ z ∈ ball z₀ (δ + r) :=
    closedBall_subset_ball (by linarith) (centeredRadialRetraction_mem_closedBall hr.le z)
  have hρc : Continuous ρ :=
    continuous_const.centeredRadialRetraction continuous_const (fun _ ↦ Or.inr hr.le) continuous_id
  have hEc : Continuous fun p : X × ℂ × ℂ ↦ dslope (u p.1) (ρ p.2.1) (ρ p.2.2) :=
    hcont.comp_continuous (f := fun p : X × ℂ × ℂ ↦ (p.1, ρ p.2.1, ρ p.2.2)) (by fun_prop)
      fun p ↦ ⟨mem_univ _, hρ _, hρ _⟩
  refine ⟨fun x ↦ ⟨fun q ↦ dslope (u x) (ρ q.1) (ρ q.2), hEc.comp (Continuous.prodMk_right x)⟩,
    hEc, fun x q hq ↦ ?_⟩
  simp [ρ, centeredRadialRetraction_of_mem_closedBall hq.1,
    centeredRadialRetraction_of_mem_closedBall hq.2]

include hn in
/-- **The count of double points near a critical point is invariant.** Let `u x` be a family of
curves in `ℂ²`, holomorphic on an open set `U` containing the closed disc of radius `r` about `z₀`,
whose derivatives are jointly continuous on `U`. Let the curve `u x₀` be injective on the closed
disc, with `z₀` as its only critical point there. Then for every `x` near `x₀` such that `u x` is
an immersion on the open disc, `u x` has finitely many double points in the open disc, and their
local intersection numbers, the local indices of `F (z, w) = u x z - u x w`, add up to the local
index at `(z₀, z₀)` of the divided difference `D (z, w) = dslope (u x₀) z w` of the unperturbed
curve. -/
theorem eventually_finite_and_finsum_localIndex_eq {X : Type*} [TopologicalSpace X]
    {u : X → ℂ → ℂ × ℂ} {U : Set ℂ} (hU : IsOpen U) (hu : ∀ x, DifferentiableOn ℂ (u x) U)
    (hu' : ContinuousOn (fun q : X × ℂ ↦ deriv (u q.1) q.2) (univ ×ˢ U)) {x₀ : X} {z₀ : ℂ}
    {r : ℝ} (hr : 0 < r) (hrU : closedBall z₀ r ⊆ U) (hinj : (closedBall z₀ r).InjOn (u x₀))
    (hcrit : ∀ z ∈ closedBall z₀ r, deriv (u x₀) z = 0 ↔ z = z₀)
    (hD : ∀ q ∈ closedBall z₀ r ×ˢ closedBall z₀ r, D q = dslope (u x₀) q.1 q.2) :
    ∀ᶠ x in 𝓝 x₀, (∀ z ∈ ball z₀ r, deriv (u x) z ≠ 0) →
      {q ∈ (ball z₀ r).offDiag | u x q.1 = u x q.2}.Finite ∧
        ∀ F : C(ℂ × ℂ, ℂ × ℂ), (∀ q ∈ ball z₀ r ×ˢ ball z₀ r, F q = u x q.1 - u x q.2) →
          ∑ᶠ q ∈ {q ∈ (ball z₀ r).offDiag | u x q.1 = u x q.2}, o.localIndex o F q =
            o.localIndex o D (z₀, z₀) := by
  -- The divided differences of the curves `u x` on the closed bidisc, as continuous maps.
  obtain ⟨E, hEc, hE⟩ := exists_continuous_eq_dslope hU hu hu' hr hrU
  set V := bidisc z₀ r
  have hVc : IsCompact (closure (V : Set (ℂ × ℂ))) := isCompact_closure_bidisc z₀ hr
  -- The only zero of `D` in the closed bidisc is `(z₀, z₀)`.
  have hz₀V : (z₀, z₀) ∈ V := ⟨mem_ball_self hr, mem_ball_self hr⟩
  have hzero : ∀ q ∈ closure (V : Set (ℂ × ℂ)), D q = 0 → q = (z₀, z₀) := by
    rintro ⟨z, w⟩ hq h
    rw [closure_bidisc z₀ hr] at hq
    rw [hD _ hq, dslope_eq_zero_iff] at h
    rcases h with ⟨hne, h⟩ | ⟨rfl : z = w, h⟩
    · exact absurd (hinj hq.1 hq.2 h) hne
    · rw [(hcrit z hq.1).1 h]
  have hDfib : D ⁻¹' {0} ∩ V = {(z₀, z₀)} := by
    refine Subset.antisymm (fun q hq ↦ hzero q (subset_closure hq.2) hq.1)
      (singleton_subset_iff.2 ⟨?_, hz₀V⟩)
    rw [mem_preimage, hD _ ⟨mem_closedBall_self hr.le, mem_closedBall_self hr.le⟩, dslope_same]
    exact (hcrit z₀ (mem_closedBall_self hr.le)).2 rfl
  have hfinD : (D ⁻¹' {0} ∩ V).Finite := hDfib ▸ finite_singleton _
  -- For `x` near `x₀`, the divided difference of `u x` is close to `D` on the boundary.
  obtain ⟨b, hb, hbD, hdeg⟩ := o.exists_pos_forall_localDegree_restrict_eq o hn hn hVc
    (f := D) (y := 0) fun q hq h ↦ (V.isOpen.frontier_eq ▸ hq).2 (hzero q hq.1 h ▸ hz₀V)
  have hnear : ∀ᶠ x in 𝓝 x₀, ∀ q ∈ frontier (V : Set (ℂ × ℂ)), ‖E x q - D q‖ < b := by
    refine (hVc.of_isClosed_subset isClosed_frontier
      frontier_subset_closure).eventually_forall_of_forall_eventually fun q hq ↦ ?_
    have hc : Continuous fun p : X × ℂ × ℂ ↦ ‖E p.1 p.2 - D p.2‖ :=
      (hEc.sub (D.continuous.comp continuous_snd)).norm
    have hq' : q ∈ closedBall z₀ r ×ˢ closedBall z₀ r :=
      closure_bidisc z₀ hr ▸ frontier_subset_closure hq
    refine hc.continuousAt.eventually_lt continuousAt_const ?_
    rwa [hE x₀ q hq', ← hD q hq', sub_self, norm_zero]
  filter_upwards [hnear] with x hx himm
  obtain ⟨hfin, hsum⟩ := o.finite_and_finsum_localIndex_eq_localDegree hn
    ((hu x).mono (ball_subset_closedBall.trans hrU)) hr himm (D := E x) (hE x)
    fun q hq h ↦ by simpa [h] using (hx q hq).trans_le (hbD q hq)
  refine ⟨hfin, fun F hF ↦ (hsum F hF).trans ?_⟩
  rw [hdeg (E x) hx, o.localDegree_restrict_eq_sum_localIndex o hn hn hfinD,
    ← finsum_mem_eq_finite_toFinset_sum, hDfib, finsum_mem_singleton]

end HomologicalOrientation

end TauCeti
