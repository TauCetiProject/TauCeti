/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.VonNeumannAlgebra.Projection.Equivalence
import Mathlib.Analysis.Normed.Operator.Completeness
import TauCeti.Analysis.InnerProductSpace.Gram.Factor
import TauCeti.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.Analysis.VonNeumannAlgebra.Bicommutant
import TauCeti.Analysis.VonNeumannAlgebra.Projection.StrongConvergence
import TauCeti.Topology.Algebra.Module.Spaces.PointwiseConvergenceCLM

/-!
# The comparison theorem for projections

For projections `p, q` of a concrete von Neumann algebra `M`, the **comparison theorem**
(`VonNeumannAlgebra.exists_isCentralProjection_projectionSubequivalent`) produces a central
projection `z` of `M` with `z * p ≼ z * q` and `(1 - z) * q ≼ (1 - z) * p`, where `≼` is
Murray–von Neumann subequivalence `VonNeumannAlgebra.ProjectionSubequivalent`. In a factor the
only central projections are `0` and `1`, so any two projections are comparable
(`VonNeumannAlgebra.IsFactor.projectionSubequivalent_or`).

The theorem is the base of the comparison theory of projections: the Schröder–Bernstein theorem
for projections, the finite/properly infinite decomposition and the halving lemma all start from
it.

Two projections fail to have nonzero equivalent subprojections exactly when their central supports
are orthogonal. The central supports of `p` and `q` are orthogonal exactly when `q * x * p = 0`
for every `x ∈ M` (`VonNeumannAlgebra.centralSupport_mul_centralSupport_eq_zero_iff`). Otherwise
the polar factor of some nonzero `q * x * p` links a nonzero subprojection of `p` to one of `q`
(`VonNeumannAlgebra.exists_projectionEquivalent_of_centralSupport_mul_ne_zero`).

The comparison theorem then follows by exhaustion. Partial isometries `v ∈ M` with initial
projection under `p` and final projection under `q` are preordered by extension,
`w * (star v * v) = v`. Every chain has an upper bound: its strong limit, which exists because
the initial projections increase strongly to their supremum. By Zorn's lemma there is a maximal
`v`. The remainders `p - star v * v` and `q - v * star v` then have orthogonal central supports,
since otherwise `v` would extend. The central support of the first remainder splits the identity
as the theorem requires.

## Main declarations

* `VonNeumannAlgebra.exists_projectionEquivalent_of_centralSupport_mul_ne_zero`: projections
  whose central supports are not orthogonal have nonzero equivalent subprojections.
* `VonNeumannAlgebra.exists_isCentralProjection_projectionSubequivalent`: the comparison theorem.
* `VonNeumannAlgebra.IsFactor.projectionSubequivalent_or`: projections of a factor are
  comparable.

## References

* R. V. Kadison, J. R. Ringrose, *Fundamentals of the Theory of Operator Algebras II*,
  Proposition 6.1.8 and Theorem 6.2.7.
* M. Takesaki, *Theory of Operator Algebras I*, Theorem V.1.8.
* C. Anantharaman, S. Popa, *An introduction to II₁ factors*, Theorem 2.4.8.
-/

public section

open Filter Set Topology

namespace VonNeumannAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H}

/-- Projections `p, q` of `M` whose central supports are not orthogonal have nonzero
Murray–von Neumann equivalent subprojections `e ≤ p` and `f ≤ q`. -/
theorem exists_projectionEquivalent_of_centralSupport_mul_ne_zero {p q : H →L[ℂ] H}
    (hp : IsStarProjection p) (hpM : p ∈ M) (hq : IsStarProjection q) (hqM : q ∈ M)
    (h : M.centralSupport p * M.centralSupport q ≠ 0) :
    ∃ e f, e ≠ 0 ∧ e ≤ p ∧ f ≤ q ∧ ProjectionEquivalent M e f := by
  obtain ⟨x, hx, hxpq⟩ : ∃ x ∈ M, q * x * p ≠ 0 := by
    by_contra! hzero
    exact h ((centralSupport_mul_centralSupport_eq_zero_iff hpM hqM).2 hzero)
  set a := q * x * p
  have haM : a ∈ M := mul_mem (mul_mem hqM hx) hpM
  have hequiv := projectionEquivalent_orthogonal_ker_topologicalClosure_range haM
  refine ⟨_, _, fun he => hxpq ?_, ?_,
    (ContinuousLinearMap.starProjection_topologicalClosure_range_le_iff hq a).2 ?_, hequiv⟩
  · rw [← (ContinuousLinearMap.starProjection_topologicalClosure_range_le_iff
      isStarProjection_starProjection a).1 le_rfl, hequiv.eq_zero_iff.1 he, zero_mul]
  · rw [Submodule.starProjection_inj.2 (ContinuousLinearMap.orthogonal_ker a),
      ContinuousLinearMap.starProjection_topologicalClosure_range_le_iff hp]
    simp only [a, ← ContinuousLinearMap.star_eq_adjoint, star_mul, hp.isSelfAdjoint.star_eq,
      ← mul_assoc, hp.isIdempotentElem.eq]
  · simp only [a, ← mul_assoc, hq.isIdempotentElem.eq]

/-! ### Maximal partial isometries between two projections -/

/-- In a family of partial isometries in `M`, each extending the earlier ones, the initial
projections increase strongly to a projection `P∞` of `M` that every member fixes on the right. -/
private theorem exists_tendsto_star_mul_self_of_extends {ι : Type*} [Preorder ι]
    {v : ι → H →L[ℂ] H} (hvM : ∀ i, v i ∈ M) (hv : ∀ i, IsStarProjection (star (v i) * v i))
    (hext : ∀ ⦃i j⦄, i ≤ j → v j * (star (v i) * v i) = v i) :
    ∃ Pinf : M.Projection,
      (∀ ξ, Tendsto (fun i => (star (v i) * v i) ξ) atTop (𝓝 ((Pinf : H →L[ℂ] H) ξ))) ∧
        ∀ i, v i * Pinf = v i := by
  let P : ι → M.Projection := fun i => ⟨star (v i) * v i, hv i, mul_mem (star_mem (hvM i)) (hvM i)⟩
  have hPI := fun i => TauCeti.isPartialIsometry_iff_isStarProjection_star_mul_self.2 (hv i)
  have hmono : Monotone P := fun i j hij => Projection.le_iff_mul_eq_right.2 <| by
    simpa only [P, Projection.coe_mk] using
      (hPI i).star_mul_self_mul_star_mul_self_of_mul_eq (hPI j) (hext hij)
  refine ⟨⨆ i, P i, by simpa only [P, Projection.coe_mk] using
    Projection.tendsto_iSup_of_monotone hmono, fun i => ?_⟩
  have hle := Projection.le_iff_mul_eq_left.1 (le_iSup P i)
  simp only [P] at hle
  calc v i * ((⨆ i, P i : M.Projection) : H →L[ℂ] H)
    _ = v i * (star (v i) * v i * (⨆ i, P i : M.Projection)) := by
      rw [← mul_assoc, (hPI i).mul_star_mul_self_assoc]
    _ = v i := by rw [hle, (hPI i).mul_star_mul_self_assoc]

/-- In a directed family of partial isometries, each extending the earlier ones, whose initial
projections converge strongly to some `P∞` with `v i * P∞ = v i`, every net `v i ξ` converges. -/
private theorem exists_tendsto_apply_of_extends {ι : Type*} [Preorder ι] [IsDirectedOrder ι]
    [Nonempty ι] {v : ι → H →L[ℂ] H} (hv : ∀ i, (v i).IsPartialIsometry)
    (hext : ∀ ⦃i j⦄, i ≤ j → v j * (star (v i) * v i) = v i) {Pinf : H →L[ℂ] H}
    (hlim : ∀ ξ, Tendsto (fun i => (star (v i) * v i) ξ) atTop (𝓝 (Pinf ξ)))
    (hvP : ∀ i, v i * Pinf = v i) (ξ : H) : ∃ y, Tendsto (fun i => v i ξ) atTop (𝓝 y) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε => ?_⟩)
  obtain ⟨N, hN⟩ := ((hlim ξ).eventually (Metric.ball_mem_nhds _ (half_pos hε))).exists
  -- For `N ≤ n`, `v n ξ - v N ξ = v n (P∞ ξ - P N ξ)`, and `v n` is a contraction.
  have hball : ∀ n, N ≤ n → dist (v n ξ) (v N ξ) < ε / 2 := fun n hn => by
    have hsub : v n ξ - v N ξ = v n (Pinf ξ - (star (v N) * v N) ξ) := by
      rw [map_sub, ← mul_apply_eq_comp, hvP, ← mul_apply_eq_comp, hext hn]
    rw [dist_eq_norm, hsub]
    refine ((hv n).norm_apply_le _).trans_lt ?_
    rw [← dist_eq_norm, dist_comm]
    exact hN
  refine ⟨(fun i => v i ξ) '' Ici N, image_mem_map (Ici_mem_atTop N), ?_⟩
  rintro _ ⟨n, hn, rfl⟩ _ ⟨m, hm, rfl⟩
  calc dist (v n ξ) (v m ξ) ≤ dist (v n ξ) (v N ξ) + dist (v m ξ) (v N ξ) :=
        dist_triangle_right _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hball n hn) (hball m hm)
    _ = ε := add_halves ε

/-- A directed family of partial isometries in `M`, each extending the earlier ones, converges
strongly to a partial isometry `w ∈ M` extending all of them. -/
private theorem exists_extends_of_directed {ι : Type*} [Preorder ι] [IsDirectedOrder ι]
    [Nonempty ι] {v : ι → H →L[ℂ] H} (hvM : ∀ i, v i ∈ M)
    (hv : ∀ i, IsStarProjection (star (v i) * v i))
    (hext : ∀ ⦃i j⦄, i ≤ j → v j * (star (v i) * v i) = v i) :
    ∃ w ∈ M, IsStarProjection (star w * w) ∧ (∀ i, w * (star (v i) * v i) = v i) ∧
      ∀ ξ, Tendsto (fun i => v i ξ) atTop (𝓝 (w ξ)) := by
  have hvPI : ∀ i, (v i).IsPartialIsometry := fun i =>
    ContinuousLinearMap.isPartialIsometry_iff_starMul.2
      (TauCeti.isPartialIsometry_iff_isStarProjection_star_mul_self.2 (hv i))
  obtain ⟨Pinf, hlim, hvP⟩ := exists_tendsto_star_mul_self_of_extends hvM hv hext
  choose y hy using exists_tendsto_apply_of_extends hvPI hext hlim hvP
  -- The pointwise limit is a bounded operator, since every `v i` is a contraction.
  have hbdd : Bornology.IsBounded (range v) := isBounded_iff_forall_norm_le.2 ⟨1, by
    rintro _ ⟨i, rfl⟩
    exact (hvPI i).opNorm_le_one⟩
  set w := ContinuousLinearMap.ofTendstoOfBoundedRange y v (tendsto_pi_nhds.2 hy) hbdd
  have hw : ∀ ξ, Tendsto (fun i => v i ξ) atTop (𝓝 (w ξ)) := fun ξ => by
    simpa only [w, ContinuousLinearMap.ofTendstoOfBoundedRange_apply] using hy ξ
  -- `M` is strong operator closed, so the strong limit `w` lies in `M`.
  have hwM : w ∈ M :=
    ContinuousLinearMap.toPointwiseConvergenceCLM_injective.mem_set_image.1 <|
      M.isClosed_image_toPointwiseConvergenceCLM.mem_of_tendsto
        (PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.2 hw)
        (Eventually.of_forall fun i => ⟨v i, hvM i, rfl⟩)
  -- `w` extends each `v i`.
  have hwP : ∀ i, w * (star (v i) * v i) = v i := fun i => by
    ext ξ
    rw [mul_apply_eq_comp]
    refine tendsto_nhds_unique (hw _) (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop i] with j hj
    have := congr($(hext hj) ξ)
    rw [mul_apply_eq_comp] at this
    exact this.symm
  -- `w` has the pointwise norms of `P∞`, so its initial projection is `P∞`.
  have hstar : star w * w = Pinf := by
    have := ContinuousLinearMap.adjoint_comp_self_eq_adjoint_comp_self_iff.2 fun ξ =>
      tendsto_nhds_unique (hw ξ).norm <| by
        simpa only [(hvPI _).norm_apply_eq_norm_adjoint_comp_self_apply,
          ← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.mul_def] using (hlim ξ).norm
    simp only [← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.mul_def] at this
    rw [this, Pinf.star_coe, Pinf.mul_self]
  exact ⟨w, hwM, hstar ▸ Pinf.isStarProjection, hwP, hw⟩

/-- Partial isometries `v ∈ M` with initial projection under `p` and final projection under `q`,
in multiplicative form: the carrier of the exhaustion in the comparison theorem. -/
private structure PartialIsometryBetween (M : VonNeumannAlgebra H) (p q : H →L[ℂ] H) where
  /-- The underlying operator. -/
  val : H →L[ℂ] H
  /-- The operator lies in `M`. -/
  mem : val ∈ M
  /-- Its initial projection is a star projection, so it is a partial isometry. -/
  isStarProjection : IsStarProjection (star val * val)
  /-- Its initial projection lies under `p`. -/
  mul_right : val * p = val
  /-- Its final projection lies under `q`. -/
  mul_left : q * val = val

private theorem PartialIsometryBetween.isPartialIsometry {p q : H →L[ℂ] H}
    (a : PartialIsometryBetween M p q) : TauCeti.IsPartialIsometry a.val :=
  TauCeti.isPartialIsometry_iff_isStarProjection_star_mul_self.2 a.isStarProjection

/-- Partial isometries between `p` and `q` are preordered by extension: `a ≤ b` when
`b * (star a * a) = a`. -/
private instance {p q : H →L[ℂ] H} : Preorder (PartialIsometryBetween M p q) where
  le a b := b.val * (star a.val * a.val) = a.val
  le_refl a := a.isPartialIsometry.mul_star_mul_self_assoc
  le_trans a b c hab hbc := by
    -- The initial projection of `b` fixes that of `a`, and `c` extends `b`.
    have h := a.isPartialIsometry.star_mul_self_mul_star_mul_self_of_mul_eq b.isPartialIsometry hab
    exact (congrArg (c.val * ·) h.symm).trans (by rw [← mul_assoc, hbc, hab])

/-- The extension preorder unfolded: `a ≤ b` when `b` extends `a`. -/
private theorem PartialIsometryBetween.le_iff {p q : H →L[ℂ] H}
    {a b : PartialIsometryBetween M p q} : a ≤ b ↔ b.val * (star a.val * a.val) = a.val :=
  Iff.rfl

/-- Every chain of partial isometries between `p` and `q`, preordered by extension, is bounded
above: by `0` if it is empty, and otherwise by its strong limit. -/
private theorem PartialIsometryBetween.bddAbove_of_isChain {p q : H →L[ℂ] H}
    {c : Set (PartialIsometryBetween M p q)} (hc : IsChain (· ≤ ·) c) : BddAbove c := by
  rcases c.eq_empty_or_nonempty with rfl | hne
  · exact ⟨⟨0, zero_mem M, by simp [IsStarProjection.zero], zero_mul p, mul_zero q⟩,
      fun a ha => ha.elim⟩
  have : IsDirectedOrder c := hc.directedOn.isDirectedOrder
  have : Nonempty c := hne.to_subtype
  obtain ⟨w, hwM, hw, hwP, hlim⟩ := exists_extends_of_directed (ι := c)
    (fun i => i.val.mem) (fun i => i.val.isStarProjection)
    (fun i j hij => le_iff.1 (Subtype.coe_le_coe.2 hij))
  -- The limit inherits `w * p = w` and `q * w = w` from the chain.
  have hwp : 1 * w = w * p := ContinuousLinearMap.comp_eq_comp_of_tendsto hlim fun i : c =>
    (one_mul _).trans i.val.mul_right.symm
  have hqw : q * w = w * 1 := ContinuousLinearMap.comp_eq_comp_of_tendsto hlim fun i : c =>
    i.val.mul_left.trans (mul_one _).symm
  rw [one_mul] at hwp
  rw [mul_one] at hqw
  exact ⟨⟨w, hwM, hw, hwp.symm, hqw⟩, fun a ha => le_iff.2 (hwP ⟨a, ha⟩)⟩

/-- There is a partial isometry `v ∈ M` with initial projection under `p` and final projection
under `q` that no other such partial isometry properly extends. -/
private theorem exists_maximal_partialIsometry (p q : H →L[ℂ] H) :
    ∃ v ∈ M, IsStarProjection (star v * v) ∧ v * p = v ∧ q * v = v ∧
      ∀ u ∈ M, IsStarProjection (star u * u) → u * p = u → q * u = u →
        u * (star v * v) = v → v * (star u * u) = u := by
  obtain ⟨m, hm⟩ := zorn_le (α := PartialIsometryBetween M p q) fun c hc =>
    PartialIsometryBetween.bddAbove_of_isChain hc
  exact ⟨m.val, m.mem, m.isStarProjection, m.mul_right, m.mul_left, fun u huM hu hup hqu hmu =>
    PartialIsometryBetween.le_iff.1 <| hm (b := ⟨u, huM, hu, hup, hqu⟩) <|
      PartialIsometryBetween.le_iff.2 hmu⟩

/-- A maximal partial isometry `v ∈ M` with `v * p = v` and `q * v = v` leaves no room for a
nonzero partial isometry `u ∈ M` from the remainder `p - star v * v` into the remainder
`q - v * star v`: otherwise `v + u` would properly extend `v`. -/
private theorem eq_zero_of_maximal {p q v u : H →L[ℂ] H} (hp : IsStarProjection p)
    (hq : IsStarProjection q) (hv : IsStarProjection (star v * v)) (hvM : v ∈ M)
    (hvp : v * p = v) (hqv : q * v = v)
    (hmax : ∀ u ∈ M, IsStarProjection (star u * u) → u * p = u → q * u = u →
      u * (star v * v) = v → v * (star u * u) = u)
    (hu : IsStarProjection (star u * u)) (huM : u ∈ M) (hup₁ : u * (p - star v * v) = u)
    (hq₁u : (q - v * star v) * u = u) : u = 0 := by
  have hPI := TauCeti.isPartialIsometry_iff_isStarProjection_star_mul_self.2 hv
  set e := star v * v
  have hle : e ≤ p := hPI.star_mul_self_le_of_mul_eq_self hp hvp
  have hep : e * p = e := (hv.le_iff_mul_eq_left hp).1 hle
  have hpe : p * e = e := (hv.le_iff_mul_eq_right hp).1 hle
  have hq₁s : star (q - v * star v) = q - v * star v := by
    rw [star_sub, hq.isSelfAdjoint.star_eq, star_mul, star_star]
  have hsv : star v * (q - v * star v) = 0 := by
    rw [← hq₁s, ← star_mul, sub_mul, hqv, hPI.mul_star_mul_self, sub_self, star_zero]
  -- `u` maps `p` into `q`, kills `e`, and is orthogonal to `v` on both sides.
  have hup : u * p = u := by rw [← hup₁, mul_assoc, sub_mul, hp.isIdempotentElem.eq, hep]
  have hqu : q * u = u := by
    rw [← hq₁u, ← mul_assoc, mul_sub, hq.isIdempotentElem.eq, ← mul_assoc q v, hqv]
  have hue0 : u * e = 0 := by
    rw [← hup₁, mul_assoc, sub_mul, hpe, hv.isIdempotentElem.eq, sub_self, mul_zero]
  have hvu : star v * u = 0 := by rw [← hq₁u, ← mul_assoc, hsv, zero_mul]
  have huv : star u * v = 0 := by
    have := congrArg star hvu
    rwa [star_mul, star_star, star_zero] at this
  -- `v + u` is a partial isometry extending `v`, with initial projection `e + star u * u`.
  have hsum : star (v + u) * (v + u) = e + star u * u := by
    rw [star_add, add_mul, mul_add, mul_add, hvu, huv, add_zero, zero_add]
  have hee' : e * (star u * u) = 0 := by
    rw [← mul_assoc, ← hv.isSelfAdjoint.star_eq, ← star_mul, hue0, star_zero, zero_mul]
  have hback := hmax (v + u) (add_mem hvM huM) (hsum ▸ hv.add hu hee')
    (by rw [add_mul, hvp, hup]) (by rw [mul_add, hqv, hqu])
    (by rw [add_mul, hue0, add_zero, hPI.mul_star_mul_self_assoc])
  -- Maximality forces `v * (e + star u * u) = v + u`, while `v * (star u * u) = 0`.
  have hve' : v * (star u * u) = 0 := by
    rw [← hPI.mul_star_mul_self_assoc, mul_assoc, hee', mul_zero]
  rwa [hsum, mul_add, hPI.mul_star_mul_self_assoc, hve', add_zero, left_eq_add] at hback

/-- **Comparison theorem.** For projections `p, q` of a von Neumann algebra `M` there is a central
projection `z` of `M` with `z * p ≼ z * q` and `(1 - z) * q ≼ (1 - z) * p`. -/
theorem exists_isCentralProjection_projectionSubequivalent (p q : M.Projection) :
    ∃ z, M.IsCentralProjection z ∧ ProjectionSubequivalent M (z * p) (z * q) ∧
      ProjectionSubequivalent M ((1 - z) * q) ((1 - z) * p) := by
  have hp := p.isStarProjection
  have hq := q.isStarProjection
  obtain ⟨v, hvM, hv, hvp, hqv, hmax⟩ := exists_maximal_partialIsometry (M := M) (p : H →L[ℂ] H) q
  have hPI := TauCeti.isPartialIsometry_iff_isStarProjection_star_mul_self.2 hv
  set e := star v * v
  set f := v * star v
  have hf : IsStarProjection f := hPI.isStarProjection_mul_star_self
  have heM : e ∈ M := mul_mem (star_mem hvM) hvM
  have hfM : f ∈ M := mul_mem hvM (star_mem hvM)
  have hequiv : ProjectionEquivalent M e f := .of_isStarProjection_star_mul_self hvM hv
  have hep : e ≤ p := hPI.star_mul_self_le_of_mul_eq_self hp hvp
  have hfq : f ≤ q := hPI.mul_star_self_le_of_mul_eq_self hq hqv
  set p₁ := (p : H →L[ℂ] H) - e with hp₁_def
  set q₁ := (q : H →L[ℂ] H) - f with hq₁_def
  have hp₁ : IsStarProjection p₁ := (hv.le_iff_isStarProjection_sub hp).1 hep
  have hq₁ : IsStarProjection q₁ := (hf.le_iff_isStarProjection_sub hq).1 hfq
  have hp₁M : p₁ ∈ M := sub_mem p.coe_mem heM
  have hq₁M : q₁ ∈ M := sub_mem q.coe_mem hfM
  -- By maximality of `v`, the remainders `p₁` and `q₁` have orthogonal central supports.
  have horth : M.centralSupport p₁ * M.centralSupport q₁ = 0 := by
    by_contra hne
    obtain ⟨e', f', he'0, he'p, hf'q, he'f'⟩ :=
      exists_projectionEquivalent_of_centralSupport_mul_ne_zero hp₁ hp₁M hq₁ hq₁M hne
    obtain ⟨u, huM, hu, hue, huf⟩ := projectionEquivalent_iff.1 he'f'
    have huPI := ContinuousLinearMap.isPartialIsometry_iff_starMul.1 hu
    have hu0 := eq_zero_of_maximal hp hq hv hvM hvp hqv hmax huPI.isStarProjection_star_mul_self
      huM (huPI.mul_eq_self_of_star_mul_self_le hp₁ (hue ▸ he'p))
      (huPI.mul_eq_self_of_mul_star_self_le hq₁ (huf ▸ hf'q))
    exact he'0 (by rw [← hue, hu0, star_zero, zero_mul])
  -- The central projection `z = 1 - c(p₁)` kills `p₁`, and `1 - z = c(p₁)` kills `q₁`.
  have hc := M.isCentralProjection_centralSupport p₁
  refine ⟨1 - M.centralSupport p₁, hc.one_sub, ?_, ?_⟩
  · have hzp : (1 - M.centralSupport p₁) * p = (1 - M.centralSupport p₁) * e := by
      rw [← sub_eq_zero, ← mul_sub, ← hp₁_def, sub_mul, one_mul, M.centralSupport_mul_self,
        sub_self]
    rw [hzp]
    exact (hequiv.projectionSubequivalent.trans
      (projectionSubequivalent_of_le hf hfM hq q.coe_mem hfq)).mul_left hc.one_sub
  · have hzq : (1 - (1 - M.centralSupport p₁)) * q = (1 - (1 - M.centralSupport p₁)) * f := by
      have : M.centralSupport p₁ * q₁ = 0 := by
        rw [← M.centralSupport_mul_self q₁, ← mul_assoc, horth, zero_mul]
      rw [sub_sub_cancel, ← sub_eq_zero, ← mul_sub, ← hq₁_def, this]
    rw [hzq]
    exact (hequiv.symm.projectionSubequivalent.trans
      (projectionSubequivalent_of_le hv heM hp p.coe_mem hep)).mul_left hc.one_sub.one_sub

/-- **Comparability of projections in a factor.** Any two projections `p, q` of a factor satisfy
`p ≼ q` or `q ≼ p`. -/
theorem IsFactor.projectionSubequivalent_or (hM : M.IsFactor) (p q : M.Projection) :
    ProjectionSubequivalent M p q ∨ ProjectionSubequivalent M q p := by
  obtain ⟨z, hz, hpq, hqp⟩ := exists_isCentralProjection_projectionSubequivalent p q
  rcases hM.isCentralProjection_iff.1 hz with rfl | rfl
  · right
    simpa only [sub_zero, one_mul] using hqp
  · left
    simpa only [one_mul] using hpq

end VonNeumannAlgebra
