/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Analysis.Complex.Tietze
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Isolating
import TauCeti.AlgebraicTopology.Singular.LocalHomology.LocalIndex
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Homological
import TauCeti.Analysis.Calculus.ContDiff.LocalInjectivity
import TauCeti.Analysis.Calculus.DoublePoints
import TauCeti.Analysis.Complex.CauchyRiemann.Weak.Bootstrap
import TauCeti.Geometry.Symplectic.Complex.Module.Conjugacy
import TauCeti.Geometry.Symplectic.JHolomorphic.Coincidence
import TauCeti.Geometry.Symplectic.JHolomorphic.CriticalPoint
import TauCeti.Geometry.Symplectic.JHolomorphic.IntersectionPositivity.CriticalBranch
import all TauCeti.Geometry.Symplectic.JHolomorphic.IntersectionPositivity.CriticalBranch
import TauCeti.Topology.MetricSpace.HausdorffDimension
import TauCeti.Topology.Separation.Hausdorff

/-!
# Immersed perturbations of critical pseudoholomorphic branches

Let `J` be an almost complex structure of class `C⁴` on a real normed space `V` with `2 < dim V`,
written in coordinates, and let `u : ℂ → V` be a `J`-holomorphic disc which is injective near `a`,
such as a branch of a simple curve; `a` may be a critical point of `u`. This file shows that `u` is
a `C¹` limit of `J`-holomorphic discs which are immersed and have finitely many double points, all
of them close to `a`. If `dim V = 4` and `a` is a critical point, the approximating discs can be
chosen to have at least one double point
(`TauCeti.exists_immersed_perturbation_of_cauchyRiemann`). For example, the holomorphic cusp
`z ↦ (z², z³)` is the limit of the nodal curves `z ↦ (z², z³ - v² z)`, whose double point is
`(v, -v)`.

This is the local step from immersed to general simple curves in the adjunction formula
`c₁(u) = χ + A · A - 2 δ(u)` in a four-manifold: near each critical point the curve is replaced by
an immersed perturbation, `δ(u)` is half the sum of the local intersection indices at the ordered
double points of the result, and each critical point contributes a positive amount to it. For a
perturbation `w` the index at a double point `(z, z')` is positive when it is isolated
(`TauCeti.localIndex_pos_of_eventually_eq_sub_of_cauchyRiemann`). The global formula is not treated
here.

## Proof

Take the family `u_v` of `J`-holomorphic discs with `u_v(a) = u(a)` and `∂ₛu_v(a) = ∂ₛu(a) + v` of
`TauCeti.exists_pos_exists_contDiffOn_uncurry_cauchyRiemann_perturbation`.

* **Double points stay near `a`.** Away from `a` the disc `u` is an injective immersion, so on a
  compact set of pairs small perturbations have no double points there
  (`IsCompact.eventually_forall_eq_of_apply_eq`).
* **Most perturbations are immersed.** For fixed `z` the vector `∂ₛu_v(z)` moves at a definite rate
  with `v`, and for fixed `v` it is Lipschitz in `z`. So the parameters `v` for which it vanishes
  for some `z` form a set of Hausdorff dimension at most `2`
  (`TauCeti.dimH_setOf_exists_mem_eq_le`).
* **Critical points produce double points.** If `du(a) = 0`, then `u(z) - u(a) = o(|z - a|)`, while
  the points `u_v(z)` for `‖v‖ < δ` fill a ball about `u(z)` of radius proportional to `δ |z - a|`.
  Hence `u_{v₀}(z₀) = u(a) = u_{v₀}(a)` for some `z₀ ≠ a` and `v₀` as small as desired. This double
  point is isolated (`TauCeti.eventually_apply_fst_ne_apply_snd_of_isCompact`), so its local index
  is positive, and it persists for all `v` near `v₀`
  (`TauCeti.exists_pos_forall_exists_eq_zero_of_cauchyRiemann`), among which there are immersed
  ones.

## Main results

* `TauCeti.exists_pos_forall_exists_eq_zero_of_cauchyRiemann`: in dimension four, an isolated
  intersection of two pseudoholomorphic discs, possibly critical, persists under every uniformly
  small perturbation.
* `TauCeti.exists_immersed_perturbation_of_cauchyRiemann`: immersed pseudoholomorphic perturbations
  of an injective disc, with double points if the disc is critical in dimension four.

## References

* D. McDuff, *The local behaviour of holomorphic curves in almost complex 4-manifolds*,
  J. Differential Geom. 34 (1991), 143–164.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  AMS Colloquium Publications 52, 2012, Section 2.6 and Appendix E.
-/

public section

noncomputable section

open Complex Filter Function Metric Module Set TopologicalSpace
open scoped Topology

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {J : V → V →L[ℝ] V}

/-! ### Isolated intersections persist -/

/-- In a frame `A : ℂ² → V` which is complex linear at the intersection point, an isolated
intersection of two pseudoholomorphic discs has positive local index. -/
private theorem localIndex_pos_of_frame {u₁ u₂ : ℂ → V} {a b : ℂ} (A : (ℂ × ℂ) ≃L[ℝ] V)
    (hA : ∀ w, A (I • w) = J (u₁ a) (A w)) (hn : finrank ℝ (ℂ × ℂ) = 4)
    (o : HomologicalOrientation (ℂ × ℂ) (ℂ × ℂ) 4) (hJ : ContDiffAt ℝ 3 J (u₁ a))
    (hJJ : ∀ᶠ x in 𝓝 (u₁ a), ∀ v, J x (J x v) = -v) (hu₁ : ContDiffAt ℝ 4 u₁ a)
    (hCR₁ : ∀ᶠ z in 𝓝 a, fderiv ℝ u₁ z 1 + J (u₁ z) (fderiv ℝ u₁ z I) = 0)
    (hu₂ : ContDiffAt ℝ 4 u₂ b)
    (hCR₂ : ∀ᶠ z in 𝓝 b, fderiv ℝ u₂ z 1 + J (u₂ z) (fderiv ℝ u₂ z I) = 0)
    (hab : u₁ a = u₂ b) {F : C(ℂ × ℂ, ℂ × ℂ)}
    (hF : ∀ᶠ q in 𝓝 (a, b), F q = A.symm (u₁ q.1 - u₂ q.2))
    (hiso : ∀ᶠ q in 𝓝[≠] (a, b), F q ≠ 0) : 0 < o.localIndex o F (a, b) := by
  let J' : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ := fun x ↦
    (A.symm : V →L[ℝ] ℂ × ℂ) ∘L J (A x) ∘L (A : ℂ × ℂ →L[ℝ] V)
  have hJ' (u : ℂ → V) (z : ℂ) (h : fderiv ℝ u z 1 + J (u z) (fderiv ℝ u z I) = 0) :
      fderiv ℝ (A.symm ∘ u) z 1 + J' ((A.symm ∘ u) z) (fderiv ℝ (A.symm ∘ u) z I) = 0 := by
    rw [A.symm.comp_fderiv]
    simpa [J'] using congr(A.symm $h)
  refine localIndex_pos_of_eventually_eq_sub_of_cauchyRiemann hn o (J := J')
    (u₁ := A.symm ∘ u₁) (u₂ := A.symm ∘ u₂) ?_ (fun v ↦ ?_) ?_
    (A.symm.contDiff.contDiffAt.comp a hu₁) (hCR₁.mono fun z hz ↦ hJ' u₁ z hz)
    (A.symm.contDiff.contDiffAt.comp b hu₂) (hCR₂.mono fun z hz ↦ hJ' u₂ z hz)
    (congrArg A.symm hab) (hF.mono fun q hq ↦ by rw [hq, map_sub, comp_apply, comp_apply]) hiso
  · exact contDiffAt_const.clm_comp ((ContDiffAt.comp (A.symm (u₁ a)) (by simpa using hJ)
      A.contDiff.contDiffAt).clm_comp contDiffAt_const)
  · simp [J', ← hA]
  · have h : Tendsto A (𝓝 ((A.symm ∘ u₁) a)) (𝓝 (u₁ a)) := by
      simpa using A.continuous.tendsto ((A.symm ∘ u₁) a)
    filter_upwards [h.eventually hJJ] with x hx v
    simp [J', hx]

/-- An isolated zero of nonzero local index persists: every map uniformly close to `F` on a closed
ball in which it is the only zero of `F` has a zero in the ball. -/
private theorem exists_pos_forall_exists_eq_zero_of_localIndex_ne_zero
    (hn : finrank ℝ (ℂ × ℂ) = 4) (o : HomologicalOrientation (ℂ × ℂ) (ℂ × ℂ) 4)
    {F : C(ℂ × ℂ, ℂ × ℂ)} {p : ℂ × ℂ} {s : ℝ} (hs : 0 < s) (hF0 : F p = 0)
    (hF : ∀ q ∈ closedBall p s, F q = 0 → q = p) (ho : o.localIndex o F p ≠ 0) :
    ∃ β > 0, ∀ g : ℂ × ℂ → ℂ × ℂ, ContinuousOn g (closedBall p s) →
      (∀ q ∈ closedBall p s, ‖g q - F q‖ < β) → ∃ q ∈ ball p s, g q = 0 := by
  let U : Opens (ℂ × ℂ) := ⟨ball p s, isOpen_ball⟩
  have hcl : closure (U : Set (ℂ × ℂ)) = closedBall p s := closure_ball _ hs.ne'
  have hfr : frontier (U : Set (ℂ × ℂ)) = sphere p s := frontier_ball _ hs.ne'
  -- The degree of `F` on the ball is not zero, and it is that of every map close to `F`.
  obtain ⟨β, hβ, -, hdeg⟩ := o.exists_pos_forall_localDegree_restrict_eq o hn hn
    (hcl ▸ isCompact_closedBall _ _) (f := F) (y := 0) fun q hq h ↦ by
      rw [hfr] at hq
      rw [hF q (sphere_subset_closedBall hq) h, mem_sphere, dist_self] at hq
      exact hs.ne hq
  have hfib : F ⁻¹' {0} ∩ (U : Set (ℂ × ℂ)) = {p} := by
    refine Subset.antisymm (fun q hq ↦ hF q (ball_subset_closedBall hq.2) hq.1) ?_
    rintro _ rfl
    exact ⟨hF0, mem_ball_self hs⟩
  have hFdeg : (o.comap U.isOpenEmbedding').localDegree o hn (F.restrict U) 0 ≠ 0 := by
    rw [o.localDegree_restrict_eq_sum_localIndex o hn hn (hfib ▸ finite_singleton _)]
    simpa only [hfib, Finite.toFinset_singleton, Finset.sum_singleton] using ho
  refine ⟨β, hβ, fun g hg hgβ ↦ ?_⟩
  obtain ⟨G, hG⟩ := ContinuousMap.exists_restrict_eq (Y := ℂ × ℂ) isClosed_closedBall
    ⟨_, hg.domRestrict⟩
  have hG' (q) (hq : q ∈ closedBall p s) : G q = g q := congr($hG ⟨q, hq⟩)
  obtain ⟨q, hq, hGq⟩ := o.exists_mem_apply_eq_of_localDegree_restrict_ne_zero o hn hn
    (U := U) (f := G) (y := 0) (by
      rw [hdeg G fun q hq ↦ ?_]
      · exact hFdeg
      have hq' := sphere_subset_closedBall (hfr ▸ hq)
      rw [hG' q hq']
      exact hgβ q hq')
  exact ⟨q, hq, (hG' q (ball_subset_closedBall hq)).symm.trans hGq⟩

/-- **Isolated intersections of pseudoholomorphic discs persist.** Let `J` be a field of
endomorphisms of a real four-dimensional space, of class `C³` near a point, with `J² = -1` there,
and let `u₁` and `u₂` be `J`-holomorphic discs of class `C⁴` through this point, `u₁(a) = u₂(b)`;
both may be critical there. If `(a, b)` is an isolated solution of `u₁(z) = u₂(w)`, then on some
arbitrarily small ball about `(a, b)` every continuous map uniformly close to
`(z, w) ↦ u₁(z) - u₂(w)` has a zero: the local index of this zero is positive, hence nonzero. -/
theorem exists_pos_forall_exists_eq_zero_of_cauchyRiemann (hV : finrank ℝ V = 4) {u₁ u₂ : ℂ → V}
    {a b : ℂ} (hJ : ContDiffAt ℝ 3 J (u₁ a)) (hJJ : ∀ᶠ x in 𝓝 (u₁ a), ∀ v, J x (J x v) = -v)
    (hu₁ : ContDiffAt ℝ 4 u₁ a)
    (hCR₁ : ∀ᶠ z in 𝓝 a, fderiv ℝ u₁ z 1 + J (u₁ z) (fderiv ℝ u₁ z I) = 0)
    (hu₂ : ContDiffAt ℝ 4 u₂ b)
    (hCR₂ : ∀ᶠ z in 𝓝 b, fderiv ℝ u₂ z 1 + J (u₂ z) (fderiv ℝ u₂ z I) = 0)
    (hab : u₁ a = u₂ b) (hiso : ∀ᶠ q in 𝓝[≠] (a, b), u₁ q.1 ≠ u₂ q.2) {N : Set (ℂ × ℂ)}
    (hN : N ∈ 𝓝 (a, b)) :
    ∃ s > 0, closedBall (a, b) s ⊆ N ∧ ∃ β > 0, ∀ g : ℂ × ℂ → V,
      ContinuousOn g (closedBall (a, b) s) →
      (∀ q ∈ closedBall (a, b) s, ‖g q - (u₁ q.1 - u₂ q.2)‖ < β) →
        ∃ q ∈ ball (a, b) s, g q = 0 := by
  have : FiniteDimensional ℝ V := .of_finrank_pos (by lia)
  have hn : finrank ℝ (ℂ × ℂ) = 4 := by simp [finrank_real_of_complex]
  -- A frame in which `J` is multiplication by `i` at the intersection point.
  obtain ⟨A, hA⟩ := (J (u₁ a)).exists_continuousLinearEquiv_comp_eq_comp_I_smul_of_finrank_eq
    (V := ℂ × ℂ) (by ext v; simpa using hJJ.self_of_nhds v) (hn.trans hV.symm)
  let o : HomologicalOrientation (ℂ × ℂ) (ℂ × ℂ) 4 :=
    Classical.choice (HomologicalOrientation.nonempty_of_simplyConnectedSpace hn)
  -- A closed ball in `N` on which the discs are continuous and meet only at the centre.
  have hc₁ : ∀ᶠ z in 𝓝 a, ContinuousAt u₁ z :=
    ((hu₁.of_le (m := 1) (by norm_num)).eventually (by simp)).mono fun _ h ↦ h.continuousAt
  have hc₂ : ∀ᶠ z in 𝓝 b, ContinuousAt u₂ z :=
    ((hu₂.of_le (m := 1) (by norm_num)).eventually (by simp)).mono fun _ h ↦ h.continuousAt
  obtain ⟨s, hs, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
    ((eventually_mem_set.2 hN).and ((eventually_nhdsWithin_iff.1 hiso).and
      (hc₁.prodMk_nhds hc₂)))
  have hcont : ContinuousOn (fun q : ℂ × ℂ ↦ A.symm (u₁ q.1 - u₂ q.2)) (closedBall (a, b) s) :=
    fun q hq ↦ (A.symm.continuous.continuousAt.comp
      (((hball hq).2.2.1.comp continuousAt_fst).sub
        ((hball hq).2.2.2.comp continuousAt_snd))).continuousWithinAt
  obtain ⟨F, hF⟩ := ContinuousMap.exists_restrict_eq (Y := ℂ × ℂ) isClosed_closedBall
    ⟨_, hcont.domRestrict⟩
  have hF' (q) (hq : q ∈ closedBall (a, b) s) : F q = A.symm (u₁ q.1 - u₂ q.2) :=
    congr($hF ⟨q, hq⟩)
  have hFne (q) (hq : q ∈ closedBall (a, b) s) (h : F q = 0) : q = (a, b) := by
    rw [hF' q hq, map_eq_zero_iff _ A.symm.injective, sub_eq_zero] at h
    exact by_contra fun hne ↦ (hball hq).2.1 hne h
  have hs' := closedBall_mem_nhds (a, b) hs
  have hpos : 0 < o.localIndex o F (a, b) :=
    localIndex_pos_of_frame A (fun w ↦ by simpa using congr($hA w).symm) hn o
      hJ hJJ hu₁ hCR₁ hu₂ hCR₂ hab (eventually_of_mem hs' hF') (by
      filter_upwards [mem_nhdsWithin_of_mem_nhds hs', self_mem_nhdsWithin] with q hq hne h
        using hne (hFne q hq h))
  obtain ⟨β, hβ, hpers⟩ := exists_pos_forall_exists_eq_zero_of_localIndex_ne_zero hn o hs
    (by rw [hF' _ (mem_closedBall_self hs.le), sub_eq_zero.2 hab, map_zero]) hFne hpos.ne'
  refine ⟨s, hs, fun q hq ↦ (hball hq).1, β / (‖(A.symm : V →L[ℝ] ℂ × ℂ)‖ + 1), by positivity,
    fun g hg hgβ ↦ ?_⟩
  obtain ⟨q, hq, hgq⟩ := hpers (A.symm ∘ g) (A.symm.continuous.comp_continuousOn hg) fun q hq ↦ by
    rw [hF' q hq, comp_apply, ← map_sub]
    refine ((A.symm : V →L[ℝ] ℂ × ℂ).le_opNorm _).trans_lt ?_
    have h := (lt_div_iff₀ (by positivity)).1 (hgβ q hq)
    nlinarith [norm_nonneg (g q - (u₁ q.1 - u₂ q.2))]
  exact ⟨q, hq, (map_eq_zero_iff _ A.symm.injective).1 hgq⟩

/-! ### Perturbations of an injective disc -/

/-- A family of perturbations of a disc `u` which is injective on the ball of radius `r` about `a`
and critical there at most at `a`. The perturbed discs take values in an open set `Ω` on which `J`
is a complex structure of class `C⁴`. -/
private structure IsInjectivePerturbation (J : V → V →L[ℝ] V) (u : ℂ → V) (a : ℂ) (r c : ℝ)
    (Φ : V → ℂ → V) (Ω : Set V) : Prop extends IsPerturbation J u a r c Φ where
  isOpen : IsOpen Ω
  contDiffOn_structure : ContDiffOn ℝ 4 J Ω
  sq_eq : ∀ x ∈ Ω, ∀ w, J x (J x w) = -w
  mapsTo : ∀ v ∈ ball (0 : V) r, MapsTo (Φ v) (ball a r) Ω
  injOn : InjOn u (ball a r)
  fderiv_ne_zero : ∀ z ∈ ball a r, z ≠ a → fderiv ℝ u z ≠ 0

/-- An injective pseudoholomorphic disc of class `C¹` has a family of perturbations. -/
private theorem exists_isInjectivePerturbation [FiniteDimensional ℝ V] {u : ℂ → V} {a : ℂ}
    (hJ : ContDiffAt ℝ 4 J (u a))
    (hJJ : ∀ᶠ x in 𝓝 (u a), ∀ v, J x (J x v) = -v) (hu : ContDiffAt ℝ 1 u a)
    (hCR : ∀ᶠ z in 𝓝 a, fderiv ℝ u z 1 + J (u z) (fderiv ℝ u z I) = 0)
    (hinj : ∃ s ∈ 𝓝 a, InjOn u s) :
    ∃ r > 0, ∃ c > 0, ∃ Φ Ω, IsInjectivePerturbation J u a r c Φ Ω := by
  obtain ⟨s, hs, hinj⟩ := hinj
  obtain ⟨Ω, hΩ, hΩo, haΩ⟩ := _root_.eventually_nhds_iff.1 ((hJ.eventually (by simp)).and hJJ)
  have hJΩ : ContDiffOn ℝ 4 J Ω := fun x hx ↦ (hΩ x hx).1.contDiffWithinAt
  -- A ball on which `u` is an injective `C¹` disc with values in `Ω`.
  obtain ⟨R, hR, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((eventually_mem_set.2 hs).and ((hu.eventually (by simp)).and
      (hCR.and (hu.continuousAt.eventually_mem (hΩo.mem_nhds haΩ)))))
  have huR : ContDiffOn ℝ 1 u (ball a R) := fun z hz ↦ (hball z hz).2.1.contDiffWithinAt
  have hCRI (z) (hz : z ∈ ball a R) : fderiv ℝ u z I = J (u z) (fderiv ℝ u z 1) := by
    rw [eq_neg_of_add_eq_zero_left (hball z hz).2.2.1, map_neg, (hΩ _ (hball z hz).2.2.2).2,
      neg_neg]
  have hu4 : ContDiffOn ℝ 4 u (ball a R) := contDiffOn_of_fderiv_apply_I_eq (ℓ := 4) isOpen_ball
    hΩo hJΩ huR (fun z hz ↦ (hball z hz).2.2.2) (fun z hz ↦ (hΩ _ (hball z hz).2.2.2).2) hCRI
  -- The critical points are isolated.
  have hne : ∃ z ∈ ball a R, ∃ w ∈ ball a R, u z ≠ u w := by
    have hmem : a + (R / 2 : ℝ) ∈ ball a R := by
      rw [mem_ball, dist_self_add_left, norm_real, Real.norm_of_nonneg (by positivity)]
      linarith
    refine ⟨_, hmem, a, mem_ball_self hR, fun h ↦ ?_⟩
    have := hinj (hball _ hmem).1 (hball a (mem_ball_self hR)).1 h
    rw [add_eq_left, ofReal_eq_zero] at this
    linarith
  have hcrit : ∀ᶠ z in 𝓝[≠] a, fderiv ℝ u z ≠ 0 := by
    have h := setOf_fderiv_ne_zero_mem_codiscreteWithin_of_cauchyRiemann_comp isOpen_ball
      (convex_ball a R).isPreconnected (fun z hz ↦ (hΩ _ (hball z hz).2.2.2).1.of_le (by norm_num))
      (fun z hz ↦ ContinuousLinearMap.ext fun v ↦ by simpa using (hΩ _ (hball z hz).2.2.2).2 v)
      huR hCRI hne
    filter_upwards [mem_codiscreteWithin_iff_forall_mem_nhdsNE.1 h a (mem_ball_self hR),
      mem_nhdsWithin_of_mem_nhds (ball_mem_nhds a hR)] with z hz hzR
    exact hz.resolve_right fun h ↦ h hzR
  obtain ⟨R', hR', hcrit⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1 hcrit)
  obtain ⟨r, hr, c, hc, Φ, hΦ⟩ := exists_isPerturbation (hJ.of_le (by norm_num)) hJJ
    (hu4.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hR))) hCR
  obtain ⟨δ, hδ, hΦΩ⟩ := hΦ.exists_pos_forall_mem hr (hΩo.mem_nhds haΩ)
  refine ⟨min (min r δ) (min R R'), by positivity, c, hc, Φ, Ω,
    { hΦ.mono ((min_le_left _ _).trans (min_le_left _ _)) with
      isOpen := hΩo
      contDiffOn_structure := hJΩ
      sq_eq := fun x hx ↦ (hΩ x hx).2
      mapsTo := fun v hv z hz ↦ hΦΩ v (ball_subset_ball ((min_le_left _ _).trans
        (min_le_right _ _)) hv) z (ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hz)
      injOn := hinj.mono fun z hz ↦ (hball z (ball_subset_ball ((min_le_right _ _).trans
        (min_le_left _ _)) hz)).1
      fderiv_ne_zero := fun z hz ↦ hcrit z (ball_subset_ball ((min_le_right _ _).trans
        (min_le_right _ _)) hz) }⟩

namespace IsInjectivePerturbation

variable {u : ℂ → V} {a : ℂ} {r c R : ℝ} {Φ : V → ℂ → V} {Ω : Set V}

private theorem fderiv_apply_I (h : IsInjectivePerturbation J u a r c Φ Ω) {v : V}
    (hv : v ∈ ball 0 r) {z : ℂ} (hz : z ∈ ball a r) :
    fderiv ℝ (Φ v) z I = J (Φ v z) (fderiv ℝ (Φ v) z 1) := by
  rw [eq_neg_of_add_eq_zero_left (h.cauchyRiemann v hv z hz), map_neg,
    h.sq_eq _ (h.mapsTo v hv hz), neg_neg]

/-- By elliptic regularity the perturbed discs are of class `C⁴`. -/
private theorem contDiffOn_apply [FiniteDimensional ℝ V]
    (h : IsInjectivePerturbation J u a r c Φ Ω) {v : V} (hv : v ∈ ball 0 r) :
    ContDiffOn ℝ 4 (Φ v) (ball a r) :=
  contDiffOn_of_fderiv_apply_I_eq (ℓ := 4) isOpen_ball h.isOpen h.contDiffOn_structure
    (fun _ hz ↦ ((h.contDiffAt hv hz).comp _
      (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt)
    (h.mapsTo v hv) (fun _ hz ↦ h.sq_eq _ (h.mapsTo v hv hz)) fun _ hz ↦ h.fderiv_apply_I hv hz

private theorem injective_fderiv (h : IsInjectivePerturbation J u a r c Φ Ω) {v : V}
    (hv : v ∈ ball 0 r) {z : ℂ} (hz : z ∈ ball a r) (h0 : fderiv ℝ (Φ v) z ≠ 0) :
    Injective (fderiv ℝ (Φ v) z) :=
  injective_fderiv_of_cauchyRiemann (h.sq_eq _ (h.mapsTo v hv hz)) (h.cauchyRiemann v hv z hz) h0

/-- The double points of a small perturbation are close to the centre. -/
private theorem eventually_mem_of_apply_eq (h : IsInjectivePerturbation J u a r c Φ Ω)
    (hr : 0 < r) (hR : R < r) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ v in 𝓝 (0 : V), ∀ q ∈ (closedBall a R).offDiag, Φ v q.1 = Φ v q.2 →
      q ∈ ball a ε ×ˢ ball a ε := by
  have h0 : (0 : V) ∈ ball 0 r := mem_ball_self hr
  have hu : Φ 0 = u := funext h.zero_apply
  have hsub : closedBall a R ⊆ ball a r := closedBall_subset_ball hR
  have hQ : IsCompact ((closedBall a R ×ˢ closedBall a R) \ (ball a ε ×ˢ ball a ε)) :=
    ((isCompact_closedBall a R).prod (isCompact_closedBall a R)).diff
      (isOpen_ball.prod isOpen_ball)
  have hcoin (q : ℂ × ℂ) (hq : q ∈ (closedBall a R ×ˢ closedBall a R) \ (ball a ε ×ˢ ball a ε))
      (hq' : Φ 0 q.1 = Φ 0 q.2) : q.1 = q.2 ∧ Injective (fderiv ℝ (Φ 0) q.1) := by
    have heq : q.1 = q.2 := h.injOn (hsub hq.1.1) (hsub hq.1.2) (by rwa [hu] at hq')
    refine ⟨heq, h.injective_fderiv h0 (hsub hq.1.1) ?_⟩
    rw [hu]
    refine h.fderiv_ne_zero _ (hsub hq.1.1) fun hqa ↦ hq.2 ?_
    exact ⟨hqa ▸ mem_ball_self hε, heq ▸ hqa ▸ mem_ball_self hε⟩
  filter_upwards [hQ.eventually_forall_eq_of_apply_eq (fun q hq ↦
    ⟨h.contDiffAt h0 (hsub hq.1.1), h.contDiffAt h0 (hsub hq.1.2)⟩) one_ne_zero hcoin]
    with v hv q hq hq'
  exact by_contra fun hqε ↦ hq.2.2 (hv q ⟨⟨hq.1, hq.2.1⟩, hqε⟩ hq')

/-- Small perturbations are `C¹`-close to `u`. -/
private theorem eventually_norm_sub_lt (h : IsInjectivePerturbation J u a r c Φ Ω)
    (hr : 0 < r) (hR : R < r) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ v in 𝓝 (0 : V), ∀ z ∈ closedBall a R,
      ‖Φ v z - u z‖ < ε ∧ ‖fderiv ℝ (Φ v) z - fderiv ℝ u z‖ < ε := by
  have hu : Φ 0 = u := funext h.zero_apply
  refine (isCompact_closedBall a R).eventually_forall_of_forall_eventually fun z hz ↦ ?_
  have hz' : z ∈ ball a r := closedBall_subset_ball hR hz
  have hΦ : ContDiffAt ℝ 1 (uncurry Φ) (0, z) := h.contDiffAt (mem_ball_self hr) hz'
  have hD : ContinuousAt (fun p : V × ℂ ↦ fderiv ℝ (Φ p.1) p.2) (0, z) :=
    (ContDiffAt.fderiv (m := 0) (f := fun p : V × ℂ ↦ Φ p.1) (g := Prod.snd)
      (ContDiffAt.comp ((0, z), z) (f := fun p : (V × ℂ) × ℂ ↦ (p.1.1, p.2)) hΦ (by fun_prop))
      contDiffAt_snd (by simp)).continuousAt
  have hu₀ : ContinuousAt (fun p : V × ℂ ↦ Φ 0 p.2) (0, z) :=
    hΦ.continuousAt.comp (x := ((0 : V), z)) (f := fun p : V × ℂ ↦ ((0 : V), p.2)) (by fun_prop)
  have hD₀ : ContinuousAt (fun p : V × ℂ ↦ fderiv ℝ (Φ 0) p.2) (0, z) :=
    hD.comp (x := ((0 : V), z)) (f := fun p : V × ℂ ↦ ((0 : V), p.2)) (by fun_prop)
  rw [← hu]
  have h₁ := (hΦ.continuousAt.sub hu₀).norm
  have h₂ := (hD.sub hD₀).norm
  exact (h₁.eventually_lt_const (by simpa [uncurry] using hε)).and
    (h₂.eventually_lt_const (by simpa using hε))

/-- Arbitrarily close to every perturbation there is an immersed one: the critical points of the
perturbed discs depend on two real parameters, so if `dim V > 2` they are absent for a dense set of
perturbations. -/
private theorem exists_mem_forall_fderiv_ne_zero [FiniteDimensional ℝ V]
    (h : IsInjectivePerturbation J u a r c Φ Ω)
    (hc : 0 < c) (hV : 2 < finrank ℝ V) {O : Set V} (hO : IsOpen O) (hOne : O.Nonempty)
    (hOr : O ⊆ ball 0 r) : ∃ v ∈ O, ∀ z ∈ ball a r, fderiv ℝ (Φ v) z ≠ 0 := by
  have hdim := dimH_setOf_exists_mem_eq_le (f := fun v z ↦ fderiv ℝ (Φ v) z 1) (O := O)
    (K := ball a r) (y := 0) hc
    (fun v hv v' hv' z hz ↦ by
      simpa only [dist_eq_norm] using h.le_norm_fderiv_sub v (hOr hv) v' (hOr hv') z hz)
    fun v hv z hz _ ↦ by
      -- The first derivative of the perturbed disc is itself differentiable.
      have hd : DifferentiableAt ℝ (fun z ↦ fderiv ℝ (Φ v) z 1) z :=
        (((h.contDiffOn_apply (hOr hv)).contDiffAt (isOpen_ball.mem_nhds hz)).fderiv_right
          (m := 1) (by norm_num)).differentiableAt one_ne_zero |>.clm_apply
            (differentiableAt_const _)
      obtain ⟨L, hL⟩ := hd.hasFDerivAt.isBigO_sub.bound
      exact ⟨L, mem_nhdsWithin_of_mem_nhds (hL.mono fun z' hz' ↦ by
        simpa only [dist_eq_norm] using hz')⟩
  have hlt : dimH (ball a r) < finrank ℝ V := by
    refine (dimH_mono (subset_univ _)).trans_lt ?_
    rw [Real.dimH_univ_eq_finrank, finrank_real_complex]
    exact_mod_cast hV
  obtain ⟨v, hvO, hv⟩ := (dense_compl_of_dimH_lt_finrank (hdim.trans_lt hlt)).inter_open_nonempty
    O hO hOne
  exact ⟨v, hvO, fun z hz h0 ↦ hv ⟨hvO, z, hz, by rw [h0, zero_apply]⟩⟩

/-- If `u` is critical at `a`, some arbitrarily small perturbation passes a second time through
`u a`, at a point arbitrarily close to `a`. -/
private theorem exists_apply_eq_centre [FiniteDimensional ℝ V]
    (h : IsInjectivePerturbation J u a r c Φ Ω)
    (hc : 0 < c) (hu : fderiv ℝ u a = 0) (hR : 0 < R) (hRr : R ≤ r) {δ : ℝ} (hδ : 0 < δ)
    (hδr : δ < r) : ∃ z ∈ ball a R, z ≠ a ∧ ∃ v ∈ ball (0 : V) δ, Φ v z = u a := by
  have hr : 0 < r := hR.trans_le hRr
  have hua : DifferentiableAt ℝ u a := by
    have := h.differentiableAt (mem_ball_self hr) (mem_ball_self hr)
    rwa [funext h.zero_apply] at this
  -- As `du(a) = 0`, the value `u z` approaches `u a` faster than linearly.
  have hsmall := hua.hasFDerivAt.isLittleO.bound (show 0 < c * δ / 2 by positivity)
  obtain ⟨z, ⟨hz, hzR⟩, hza⟩ := ((hsmall.and (ball_mem_nhds a hR)).filter_mono
    (nhdsWithin_le_nhds (s := {a}ᶜ)) |>.and self_mem_nhdsWithin).exists
  replace hza : z ≠ a := hza
  simp only [hu, zero_apply, sub_zero] at hz
  have hzr : z ∈ ball a r := ball_subset_ball hRr hzR
  have hza0 : 0 < ‖z - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hza)
  have hsub : closedBall (0 : V) δ ⊆ ball 0 r := closedBall_subset_ball hδr
  refine ⟨z, hzR, hza, ?_⟩
  -- The perturbed values `Φ v z`, for `‖v‖ < δ`, fill the ball of radius `c δ |z - a|` about `u z`.
  have hfill : ball (u z) (c * δ * ‖z - a‖) ⊆ (fun v ↦ Φ v z) '' ball 0 δ := by
    refine (convex_ball _ _).isPreconnected.subset_of_closure_inter_subset ?_ ?_ ?_
    · refine isOpen_iff_mem_nhds.2 ?_
      rintro _ ⟨v, hv, rfl⟩
      have hv' := hsub (ball_subset_closedBall hv)
      have hd := (((h.contDiffAt hv' hzr).comp v (f := fun v ↦ (v, z))
        (contDiffAt_id.prodMk contDiffAt_const))).hasStrictFDerivAt_fderiv one_ne_zero
      have hmap := hd.map_nhds_eq_of_surj
        (LinearMap.range_eq_top.2 (h.surjective_fderiv hc hv' hzr hza))
      exact hmap ▸ image_mem_map (isOpen_ball.mem_nhds hv)
    · exact ⟨u z, mem_ball_self (by positivity), 0, mem_ball_self hδ, h.zero_apply z⟩
    · rintro x ⟨hx, hxb⟩
      have hcont : ContinuousOn (fun v ↦ Φ v z) (closedBall 0 δ) := fun v hv ↦
        ((h.contDiffAt (hsub hv) hzr).continuousAt.comp (f := fun v ↦ (v, z))
          (by fun_prop)).continuousWithinAt
      obtain ⟨v, hv, rfl⟩ := ((isCompact_closedBall _ _).image_of_continuousOn
        hcont).isClosed.closure_subset_iff.2 (image_mono ball_subset_closedBall) hx
      refine ⟨v, mem_ball_zero_iff.2 (lt_of_not_ge fun hδv ↦ ?_), rfl⟩
      have h₁ := h.le_norm_sub v (hsub hv) 0 (mem_ball_self hr) z hzr
      rw [h.zero_apply, sub_zero] at h₁
      rw [mem_ball, dist_eq_norm] at hxb
      exact (hxb.trans_le (by gcongr)).not_ge h₁
  obtain ⟨v, hv, hvz⟩ := hfill (show u a ∈ _ by
    rw [mem_ball, dist_comm, dist_eq_norm]
    refine hz.trans_lt ?_
    have : 0 < c * δ * ‖z - a‖ := by positivity
    linarith)
  exact ⟨v, hv, hvz⟩

/-- If `dim V = 4`, an isolated double point of a perturbed disc persists for nearby parameters. -/
private theorem eventually_exists_apply_eq (h : IsInjectivePerturbation J u a r c Φ Ω)
    (hV : finrank ℝ V = 4) (hRr : R ≤ r) {v₀ : V} (hv₀ : v₀ ∈ ball 0 r) {q₀ : ℂ × ℂ}
    (hq₀ : q₀ ∈ (ball a R).offDiag) (heq : Φ v₀ q₀.1 = Φ v₀ q₀.2)
    (hiso : ∀ᶠ q in 𝓝[≠] q₀, Φ v₀ q.1 ≠ Φ v₀ q.2) :
    ∀ᶠ v in 𝓝 v₀, ∃ q ∈ (ball a R).offDiag, Φ v q.1 = Φ v q.2 := by
  have : FiniteDimensional ℝ V := .of_finrank_pos (by lia)
  have hRsub : ball a R ⊆ ball a r := ball_subset_ball hRr
  have hsm {z : ℂ} (hz : z ∈ ball a R) : ContDiffAt ℝ 4 (Φ v₀) z :=
    (h.contDiffOn_apply hv₀).contDiffAt (isOpen_ball.mem_nhds (hRsub hz))
  have hCR {z : ℂ} (hz : z ∈ ball a R) :
      ∀ᶠ z in 𝓝 z, fderiv ℝ (Φ v₀) z 1 + J (Φ v₀ z) (fderiv ℝ (Φ v₀) z I) = 0 :=
    eventually_of_mem (isOpen_ball.mem_nhds hz) fun z hz ↦ h.cauchyRiemann v₀ hv₀ z (hRsub hz)
  have hΩ : Ω ∈ 𝓝 (Φ v₀ q₀.1) := h.isOpen.mem_nhds (h.mapsTo v₀ hv₀ (hRsub hq₀.1))
  obtain ⟨s, -, hsW, β, hβ, hpers⟩ := exists_pos_forall_exists_eq_zero_of_cauchyRiemann hV
    ((h.contDiffOn_structure.contDiffAt hΩ).of_le (by norm_num)) (eventually_of_mem hΩ h.sq_eq)
    (hsm hq₀.1) (hCR hq₀.1) (hsm hq₀.2.1) (hCR hq₀.2.1) heq hiso
    (isOpen_ball.offDiag.mem_nhds hq₀)
  have hdiff {v : V} (hv : v ∈ ball 0 r) {q : ℂ × ℂ} (hq : q ∈ closedBall q₀ s) :
      ContinuousAt (fun p : V × ℂ × ℂ ↦ Φ p.1 p.2.1 - Φ p.1 p.2.2) (v, q) :=
    ((h.contDiffAt hv (hRsub (hsW hq).1)).continuousAt.comp (x := (v, q))
      (f := fun p : V × ℂ × ℂ ↦ (p.1, p.2.1)) (by fun_prop)).sub
    ((h.contDiffAt hv (hRsub (hsW hq).2.1)).continuousAt.comp (x := (v, q))
      (f := fun p : V × ℂ × ℂ ↦ (p.1, p.2.2)) (by fun_prop))
  have hclose : ∀ᶠ v in 𝓝 v₀, ∀ q ∈ closedBall q₀ s,
      ‖(Φ v q.1 - Φ v q.2) - (Φ v₀ q.1 - Φ v₀ q.2)‖ < β :=
    (isCompact_closedBall _ _).eventually_forall_of_forall_eventually fun q hq ↦
      ((hdiff hv₀ hq).sub ((hdiff hv₀ hq).comp (x := (v₀, q))
        (f := fun p : V × ℂ × ℂ ↦ (v₀, p.2)) (by fun_prop))).norm.eventually_lt_const
          (by simpa using hβ)
  filter_upwards [hclose, isOpen_ball.mem_nhds hv₀] with v hv hvr
  obtain ⟨q, hq, hq0⟩ := hpers (fun q ↦ Φ v q.1 - Φ v q.2)
    (fun q hq ↦ ((hdiff hvr hq).comp (x := q) (f := fun q : ℂ × ℂ ↦ (v, q))
      (by fun_prop)).continuousWithinAt) hv
  exact ⟨q, hsW (ball_subset_closedBall hq), sub_eq_zero.1 hq0⟩

/-- **The perturbations of a critical disc have double points.** If `dim V = 4` and `u` is critical
at `a`, then arbitrarily small perturbations, forming a nonempty open set, have double points. -/
private theorem exists_isOpen_forall_exists_apply_eq (h : IsInjectivePerturbation J u a r c Φ Ω)
    (hc : 0 < c) (hV : finrank ℝ V = 4) (hu : fderiv ℝ u a = 0) (hR : 0 < R) (hRr : R < r)
    {N : Set V} (hN : N ∈ 𝓝 0) :
    ∃ O ⊆ N, IsOpen O ∧ O.Nonempty ∧ ∀ v ∈ O, ∃ q ∈ (closedBall a R).offDiag,
      Φ v q.1 = Φ v q.2 := by
  have : FiniteDimensional ℝ V := .of_finrank_pos (by lia)
  have hr := hR.trans hRr
  have hRsub : ball a R ⊆ ball a r := ball_subset_ball hRr.le
  -- A perturbation `v₀` through `u a` at `a` and at `z₀ ≠ a`, with double points close to `a`.
  obtain ⟨δ, hδ, hδN⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem (Filter.inter_mem hN
    (ball_mem_nhds 0 hr)) (h.eventually_mem_of_apply_eq hr hRr (half_pos hR)))
  obtain ⟨z₀, hz₀, hz₀a, v₀, hv₀, hv₀z⟩ := h.exists_apply_eq_centre hc hu hR hRr.le
    (δ := min δ (r / 2)) (by positivity) ((min_le_right _ _).trans_lt (half_lt_self hr))
  replace hv₀ : v₀ ∈ ball 0 δ := ball_subset_ball (min_le_left _ _) hv₀
  obtain ⟨⟨-, hv₀r⟩, hv₀D⟩ := hδN hv₀
  have hv₀0 : v₀ ≠ 0 := by
    rintro rfl
    exact hz₀a (h.injOn (hRsub hz₀) (mem_ball_self hr) (by rw [← h.zero_apply z₀, hv₀z]))
  have hjet : fderiv ℝ (Φ v₀) a ≠ 0 := fun h0 ↦ hv₀0 (by
    simpa [h0, hu] using (h.jet v₀ hv₀r).symm)
  -- This double point is isolated, so it persists.
  have hiso : ∀ᶠ q in 𝓝[≠] (a, z₀), Φ v₀ q.1 ≠ Φ v₀ q.2 := by
    refine eventually_apply_fst_ne_apply_snd_of_isCompact (J := J) (K := closedBall a (R / 2))
      isOpen_ball (convex_ball a R).isPreconnected h.isOpen
      (((h.contDiffOn_apply hv₀r).mono hRsub).of_le (by norm_num))
      (h.contDiffOn_structure.of_le (by norm_num)) ((h.mapsTo v₀ hv₀r).mono_left hRsub)
      (fun z hz ↦ h.sq_eq _ (h.mapsTo v₀ hv₀r (hRsub hz)))
      (fun z hz ↦ h.cauchyRiemann v₀ hv₀r z (hRsub hz)) ?_ (isCompact_closedBall _ _)
      (closedBall_subset_ball (half_lt_self hR)) (fun q hq hq' ↦ ?_)
      ⟨mem_ball_self hR, hz₀, hz₀a.symm⟩ hjet
    · by_contra! hconst
      refine hjet (((hasFDerivAt_const (Φ v₀ a) a).congr_of_eventuallyEq ?_).fderiv)
      filter_upwards [ball_mem_nhds a hR] with z hz using hconst z hz a (mem_ball_self hR)
    · exact prod_mono ball_subset_closedBall ball_subset_closedBall
        (hv₀D q (offDiag_mono ball_subset_closedBall hq) hq')
  have hO := h.eventually_exists_apply_eq hV hRr.le hv₀r (q₀ := (a, z₀))
    ⟨mem_ball_self hR, hz₀, hz₀a.symm⟩ ((h.apply_centre v₀ hv₀r).trans hv₀z.symm) hiso
  refine ⟨interior {v | ∃ q ∈ (ball a R).offDiag, Φ v q.1 = Φ v q.2} ∩ ball 0 δ,
    fun v hv ↦ (hδN hv.2).1.1, isOpen_interior.inter isOpen_ball,
    ⟨v₀, mem_interior_iff_mem_nhds.2 hO, hv₀⟩, fun v hv ↦ ?_⟩
  obtain ⟨q, hq, hq'⟩ := interior_subset hv.1
  exact ⟨q, offDiag_mono ball_subset_closedBall hq, hq'⟩

end IsInjectivePerturbation

/-! ### Immersed perturbations -/

/-- **Immersed perturbations of critical pseudoholomorphic branches.** Let `J` be a field of
endomorphisms of a real normed space `V` of finite dimension greater than two, of class `C⁴` near
`u(a)` and with `J² = -1` there, and let `u` be a `J`-holomorphic disc of class `C¹` near `a` which
is injective near `a`; its derivative may vanish at `a`. Then on some ball of radius `r` about `a`
there are immersed `J`-holomorphic discs `w` with `w(a) = u(a)`, arbitrarily `C¹`-close to `u` on
each smaller closed ball, whose double points in this closed ball are finitely many and arbitrarily
close to `a`.

If `V` has dimension four and `u` is critical at `a`, these discs can be chosen to have a double
point: the critical point of `u` contributes to the number of double points of its immersed
perturbations, although `u` itself has no double points near `a`. -/
theorem exists_immersed_perturbation_of_cauchyRiemann (hV : 2 < finrank ℝ V) {u : ℂ → V} {a : ℂ}
    (hJ : ContDiffAt ℝ 4 J (u a)) (hJJ : ∀ᶠ x in 𝓝 (u a), ∀ v, J x (J x v) = -v)
    (hu : ContDiffAt ℝ 1 u a)
    (hCR : ∀ᶠ z in 𝓝 a, fderiv ℝ u z 1 + J (u z) (fderiv ℝ u z I) = 0)
    (hinj : ∃ s ∈ 𝓝 a, InjOn u s) :
    ∃ r > 0, ∀ R ∈ Ioo 0 r, ∀ ε > 0, ∃ w : ℂ → V,
      ContDiffOn ℝ 4 w (ball a r) ∧ w a = u a ∧
      (∀ z ∈ ball a r, fderiv ℝ w z 1 + J (w z) (fderiv ℝ w z I) = 0) ∧
      (∀ z ∈ ball a r, Injective (fderiv ℝ w z)) ∧
      (∀ z ∈ closedBall a R, ‖w z - u z‖ < ε ∧ ‖fderiv ℝ w z - fderiv ℝ u z‖ < ε) ∧
      (∀ q ∈ (closedBall a R).offDiag, w q.1 = w q.2 → q ∈ ball a ε ×ˢ ball a ε) ∧
      {q ∈ (closedBall a R).offDiag | w q.1 = w q.2}.Finite ∧
      (finrank ℝ V = 4 → fderiv ℝ u a = 0 →
        {q ∈ (closedBall a R).offDiag | w q.1 = w q.2}.Nonempty) := by
  have : FiniteDimensional ℝ V := .of_finrank_pos (by lia)
  obtain ⟨r, hr, c, hc, Φ, Ω, h⟩ := exists_isInjectivePerturbation hJ hJJ hu hCR hinj
  refine ⟨r, hr, fun R hR ε hε ↦ ?_⟩
  -- The perturbations which are close to `u` and have double points only near `a`.
  have hN := Filter.inter_mem (ball_mem_nhds (0 : V) hr) (Filter.inter_mem
    (h.eventually_norm_sub_lt hr hR.2 hε)
    (h.eventually_mem_of_apply_eq hr hR.2 (lt_min hε hR.1)))
  -- An open set of them, consisting of perturbations with double points if `u` is critical at `a`.
  obtain ⟨O, hON, hO, hOne, hOD⟩ : ∃ O ⊆ ball (0 : V) r ∩ _, IsOpen O ∧ O.Nonempty ∧
      (finrank ℝ V = 4 → fderiv ℝ u a = 0 →
        ∀ v ∈ O, ∃ q ∈ (closedBall a R).offDiag, Φ v q.1 = Φ v q.2) := by
    by_cases hcrit : finrank ℝ V = 4 ∧ fderiv ℝ u a = 0
    · obtain ⟨O, hON, hO, hOne, hOD⟩ :=
        h.exists_isOpen_forall_exists_apply_eq hc hcrit.1 hcrit.2 hR.1 hR.2 hN
      exact ⟨O, hON, hO, hOne, fun _ _ ↦ hOD⟩
    · exact ⟨interior _, interior_subset, isOpen_interior, ⟨0, mem_interior_iff_mem_nhds.2 hN⟩,
        fun h₁ h₂ ↦ absurd ⟨h₁, h₂⟩ hcrit⟩
  obtain ⟨v, hvO, himm⟩ := h.exists_mem_forall_fderiv_ne_zero hc hV hO hOne
    fun v hv ↦ (hON hv).1
  obtain ⟨hvr, hvu, hvD⟩ := hON hvO
  have hRr : closedBall a R ⊆ ball a r := closedBall_subset_ball hR.2
  have himm' (z) (hz : z ∈ ball a r) : Injective (fderiv ℝ (Φ v) z) :=
    h.injective_fderiv hvr hz (himm z hz)
  have hsm := h.contDiffOn_apply hvr
  refine ⟨Φ v, hsm, h.apply_centre v hvr, h.cauchyRiemann v hvr, himm', hvu, fun q hq hq' ↦ ?_, ?_,
    fun h₁ h₂ ↦ hOD h₁ h₂ v hvO⟩
  · exact prod_mono (ball_subset_ball (min_le_left _ _)) (ball_subset_ball (min_le_left _ _))
      (hvD q hq hq')
  -- The double points form a compact set of coincidences in the open set of pairs `z ≠ z'`.
  have hcomp := (isCompact_closedBall a R).isCompact_doublePoints (u := Φ v)
    (fun z hz ↦ (hsm.contDiffAt (isOpen_ball.mem_nhds (hRr hz))).of_le (by norm_num))
    fun z hz ↦ himm' z (hRr hz)
  have heq : {q ∈ (closedBall a R).offDiag | Φ v q.1 = Φ v q.2} =
      {q ∈ (ball a R).offDiag | Φ v q.1 = Φ v q.2} := by
    refine Subset.antisymm (fun q hq ↦ ⟨?_, hq.2⟩)
      fun q hq ↦ ⟨offDiag_mono ball_subset_closedBall hq.1, hq.2⟩
    have hq' := prod_mono (ball_subset_ball (min_le_right ε R)) (ball_subset_ball
      (min_le_right ε R)) (hvD q hq.1 hq.2)
    exact ⟨hq'.1, hq'.2, hq.1.2.2⟩
  have hball : ball a R ⊆ ball a r := ball_subset_ball hR.2.le
  rw [heq] at hcomp ⊢
  exact finite_setOf_apply_eq_of_isCompact (J := J) isOpen_ball h.isOpen (hsm.of_le (by norm_num))
    (h.contDiffOn_structure.of_le (by norm_num)) (h.mapsTo v hvr)
    (fun z hz ↦ h.sq_eq _ (h.mapsTo v hvr hz)) (h.cauchyRiemann v hvr) isOpen_ball
    (hsm.of_le (by norm_num)) (h.cauchyRiemann v hvr)
    isOpen_ball.offDiag
    (fun q hq ↦ ⟨hball hq.1, hball hq.2.1⟩) hcomp fun q hq _ ↦ himm _ (hball hq.1)

end TauCeti
