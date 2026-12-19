/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.ConeDefect
import TauCeti.Analysis.Normed.Operator.ContinuousLinearEquiv
import TauCeti.Topology.UniformSpace.HeineCantor

/-!
# Freezing the base point of the normal linearization

Let `C` be a pseudoholomorphic curve in an almost complex four-manifold, read in coordinates
`(z, W) ∈ E × N` in which `C` is the zero section, and let `J` be the almost complex structure in
these coordinates. Taubes's analysis of Seiberg–Witten solutions concentrating along `C` compares
the normal dilations `δ_a^* J` with the normal linearization `J_N` of `J` along `C`
(`TauCeti.normalLinearization`), at the rate `O(a)`
(`TauCeti.exists_forall_norm_normalDilation_sub_normalLinearization_le_of_isOpen`). Local
estimates along the curve are then proved with the *base point frozen*: on a ball of radius `σ`
about `z₀` in the base, `J_N` is replaced by the structure `(z, W) ↦ J_N(z₀, W)`, which no longer
depends on the base point.
This replacement costs `O(σ)`, and choosing the freezing scale `σ` tending to zero with `a`, for
instance `σ = √|a|`, the total error `O(a) + O(σ)` still tends to zero. This file proves these
estimates.

**The cost of freezing.** `J_N(z, W)` is built from the one-jet of `J` along the zero section,
`J(z, 0)` and `DJ(z, 0)`, and is affine in that jet, so

`‖J_N(z, W) - J_N(z', W)‖ ≤ ‖J(z, 0) - J(z', 0)‖ + ‖DJ(z, 0) - DJ(z', 0)‖ ‖W‖`

(`TauCeti.norm_normalLinearization_sub_normalLinearization_le`). If `J` is `C²` on an open set
`Ω` and `K` is a compact set with `(z, 0) ∈ Ω` for `(z, W) ∈ K`, then by the mean value inequality
there are `C ≥ 0` and `δ > 0` such that, for `p ∈ K` and `‖z - p.1‖ < δ`,

`‖J_N(z, p.2) - J_N(p)‖ ≤ C ‖z - p.1‖`

(`TauCeti.exists_forall_norm_normalLinearization_sub_normalLinearization_le_of_isOpen`). The
base point `z` need not lie in the projection of `K`: only `δ` is controlled. Combined with the
rate of the normal dilations, when the zero section is `J`-holomorphic,

`‖δ_a^* J(p) - J_N(z, p.2)‖ ≤ C (|a| + ‖z - p.1‖)`

for all small `a ≠ 0`
(`TauCeti.exists_forall_norm_normalDilation_sub_normalLinearization_le_add_of_isOpen`).

**Through a linear identification.** As in
`TauCeti.Geometry.Symplectic.JHolomorphic.Normal.ConeDefect`, the tangent spaces are identified
with a finite-dimensional real inner product space `V` through `e : V ≃L[ℝ] E × N`, a field of
two-vectors `ξ` sits over points `φ x` of `K`, and `J_N x` is `J_N(φ x)` read through `e`. The
frozen structures form a family `J_fr i x`, indexed along a filter, which is `J_N(z₀ i x, (φ x).2)`
read through `e` for base points `z₀ i x` within `σ i` of `(φ x).1`, where `σ i → 0`. Each point
`x` may have its own base point, as for the centres of a cover of the curve by balls of radius
`σ`. Then:

* **rate**: `‖J_fr i x v - J_N x v‖ ≤ C σ i ‖v‖`
  (`TauCeti.exists_eventually_norm_sub_le_mul_of_normalLinearization`), and, for the dilated
  structures `Jₐ a x`, `‖Jₐ a x v - J_fr a x v‖ ≤ C (|a| + σ a) ‖v‖`
  (`TauCeti.exists_eventually_norm_sub_le_mul_add_of_normalDilation`);
* **cone defects**: if a field of two-vectors `Ω x` tames `J_N x` with constant `c₀ > 0` and
  `‖Ω x‖ ≤ B`, then for every field `ξ`

  `∫ dist(ξ, cone(J_N)) ≤ (1 + C σ i) ∫ dist(ξ, cone(J_fr i)) + C σ i ∫ ‖ξ‖`

  (`TauCeti.exists_eventually_integral_infDist_complexLineCone_le_of_normalLinearization`).

So a cone-defect estimate proved for the frozen structures, which are invariant under
translations of the base, transfers to `J_N` at the cost `O(σ)` times the mass, just as an estimate
for the dilated structures transfers at the cost `O(a)`
(`TauCeti.exists_eventually_integral_infDist_complexLineCone_le`).

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918.
* C. H. Taubes, *GR = SW: counting curves and connections*,
  J. Differential Geom. 52 (1999), 453–609.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology exteriorPower
open scoped RealInnerProductSpace

namespace TauCeti

variable {E N V X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup N]
  [NormedSpace ℝ N] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-! ### Freezing the base point in coordinates -/

section Coordinates

variable {J : E × N → E × N →L[ℝ] E × N}

/-- **Freezing the base point of the normal linearization.** Over a fixed normal coordinate `W`,
the normal linearization moves with the base point by at most the change of the one-jet of `J`
along the zero section:
`‖J_N(z, W) - J_N(z', W)‖ ≤ ‖J(z, 0) - J(z', 0)‖ + ‖DJ(z, 0) - DJ(z', 0)‖ ‖W‖`. -/
theorem norm_normalLinearization_sub_normalLinearization_le (J : E × N → E × N →L[ℝ] E × N)
    (z z' : E) (W : N) :
    ‖normalLinearization J (z, W) - normalLinearization J (z', W)‖ ≤
      ‖J (z, 0) - J (z', 0)‖ + ‖fderiv ℝ J (z, 0) - fderiv ℝ J (z', 0)‖ * ‖W‖ := by
  set A := J (z, 0) - J (z', 0)
  set D := fderiv ℝ J (z, 0) - fderiv ℝ J (z', 0)
  -- `J_N` is affine in the one-jet of `J` along the zero section, so the difference is the normal
  -- linearization over the base point `0` of the affine field with value `A` and derivative `D`.
  have hD (x : E × N) : fderiv ℝ (fun q ↦ A + D q) x = D := by
    rw [fderiv_const_add, ContinuousLinearMap.fderiv]
  have h : normalLinearization J (z, W) - normalLinearization J (z', W) =
      normalLinearization (fun q ↦ A + D q) (0, W) := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [sub_apply, normalLinearization_apply, hD, Prod.mk_zero_zero, map_zero, add_zero]
    refine Prod.ext (by simp [A]) ?_
    simp only [Prod.snd_sub, A, D, sub_apply]
    abel
  rw [h]
  refine (norm_normalLinearization_le _ _).trans_eq ?_
  simp [hD, Prod.mk_zero_zero]

/-- Near a compact set `S` of base points whose zero-section points lie in an open set `Ω` on
which `J` is `C²`, there is a uniform `δ > 0` such that the zero-section points over the
`δ`-neighbourhood of `S` stay in `Ω`, with uniformly bounded first and second derivatives of
`J`. -/
private theorem exists_pos_forall_norm_fderiv_le_and_norm_iteratedFDeriv_le
    {Ω : Set (E × N)} (hΩ : IsOpen Ω) (hJ : ContDiffOn ℝ 2 J Ω) {S : Set E} (hS : IsCompact S)
    (hSΩ : ∀ z ∈ S, ((z, 0) : E × N) ∈ Ω) :
    ∃ M δ, 0 < δ ∧ ∀ z ∈ S, ∀ y : E, ‖y - z‖ < δ → ((y, 0) : E × N) ∈ Ω ∧
      ‖fderiv ℝ J (y, 0)‖ ≤ M ∧ ‖iteratedFDeriv ℝ 2 J (y, 0)‖ ≤ M := by
  have hι : Continuous fun z : E ↦ ((z, 0) : E × N) := continuous_id.prodMk continuous_const
  set Ω' : Set E := (fun z : E ↦ ((z, 0) : E × N)) ⁻¹' Ω
  have hmaps : MapsTo (fun z : E ↦ ((z, 0) : E × N)) Ω' Ω := fun _ h ↦ h
  have hJ₁ : ContDiffOn ℝ 1 (fderiv ℝ J) Ω := hJ.fderiv_of_isOpen hΩ (by norm_num)
  have hJ₂ : ContinuousOn (iteratedFDeriv ℝ 2 J) Ω :=
    (hJ.continuousOn_iteratedFDerivWithin le_rfl hΩ.uniqueDiffOn).congr fun _ hx ↦
      (iteratedFDerivWithin_of_isOpen 2 hΩ hx).symm
  -- The size `g` of the first and second derivatives of `J` along the zero section. The norm
  -- needs its normed group named: unifying the topologies of the nested operator spaces through
  -- the generic instance path does not terminate.
  set g : E → ℝ := fun y ↦ ‖fderiv ℝ J (y, 0)‖ + ‖iteratedFDeriv ℝ 2 J (y, 0)‖
  have hg₁ : ContinuousOn (fun y : E ↦ ‖fderiv ℝ J (y, 0)‖) Ω' :=
    ContinuousOn.norm (E := E × N →L[ℝ] E × N →L[ℝ] E × N)
      (f := fun y : E ↦ fderiv ℝ J (y, 0)) (hJ₁.continuousOn.comp hι.continuousOn hmaps)
  have hg₂ : ContinuousOn (fun y : E ↦ ‖iteratedFDeriv ℝ 2 J (y, 0)‖) Ω' :=
    ContinuousOn.norm (E := E × N [×2]→L[ℝ] E × N →L[ℝ] E × N)
      (f := fun y : E ↦ iteratedFDeriv ℝ 2 J (y, 0)) (hJ₂.comp hι.continuousOn hmaps)
  have hg : ContinuousOn g Ω' := hg₁.add hg₂
  -- `g` is bounded on `S`, and moves by less than `1` within `δ₁` of `S`.
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn (f := g) (hg.mono hSΩ)
  obtain ⟨δ₁, hδ₁, hδ₁g⟩ := hS.exists_pos_forall_dist_lt (x := fun y ↦ y)
    continuousOn_id (f := fun q : E × E ↦ g q.2)
    (fun y hy ↦ (hg.continuousAt ((hΩ.preimage hι).mem_nhds (hSΩ y hy))).comp_of_eq
      continuousAt_snd rfl) one_pos
  obtain ⟨δ₂, hδ₂, hδ₂Ω⟩ := hS.exists_thickening_subset_open (hΩ.preimage hι) hSΩ
  refine ⟨max M 0 + 1, min δ₁ δ₂, lt_min hδ₁ hδ₂, fun z hz y hy ↦ ?_⟩
  rw [← dist_eq_norm] at hy
  have hd := hδ₁g z hz y (hy.trans_le (min_le_left _ _))
  rw [Real.dist_eq] at hd
  have hgy : g y ≤ max M 0 + 1 := by
    have := (hM _ hz).trans' (le_abs_self (g z))
    linarith [abs_lt.1 hd, le_max_left M 0]
  exact ⟨hδ₂Ω (mem_thickening_iff.2 ⟨z, hz, hy.trans_le (min_le_right _ _)⟩),
    by linarith [norm_nonneg (iteratedFDeriv ℝ 2 J (y, 0))],
    by linarith [norm_nonneg (fderiv ℝ J (y, 0))]⟩

/-- **The cost of freezing the base point is `O(σ)`, uniformly on compact sets.** If `J` is `C²`
on an open set `Ω` and `K` is a compact set with `(z, 0) ∈ Ω` for `(z, W) ∈ K`, then there are
`C ≥ 0` and `δ > 0` such that for every `p ∈ K` and every base point `z` with `‖z - p.1‖ < δ`,
`(z, 0) ∈ Ω` and `‖J_N(z, p.2) - J_N(p)‖ ≤ C ‖z - p.1‖`. -/
theorem exists_forall_norm_normalLinearization_sub_normalLinearization_le_of_isOpen
    {Ω K : Set (E × N)} (hΩ : IsOpen Ω) (hJ : ContDiffOn ℝ 2 J Ω) (hK : IsCompact K)
    (hKΩ : ∀ p ∈ K, (p.1, 0) ∈ Ω) :
    ∃ C δ, 0 ≤ C ∧ 0 < δ ∧ ∀ p ∈ K, ∀ z : E, ‖z - p.1‖ < δ →
      ((z, 0) : E × N) ∈ Ω ∧
        ‖normalLinearization J (z, p.2) - normalLinearization J p‖ ≤ C * ‖z - p.1‖ := by
  obtain ⟨M, δ, hδ, hMδ⟩ := exists_pos_forall_norm_fderiv_le_and_norm_iteratedFDeriv_le hΩ hJ
    (hK.image continuous_fst) (by rintro _ ⟨p, hp, rfl⟩; exact hKΩ p hp)
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn (f := fun p : E × N ↦ p.2)
    continuous_snd.continuousOn
  refine ⟨max M 0 * (1 + max R 0), δ, by positivity, hδ, fun p hp z hz ↦ ?_⟩
  have hnear := hMδ p.1 (mem_image_of_mem _ hp)
  -- The segment from `(p.1, 0)` to `(z, 0)` stays within `‖z - p.1‖` of `(p.1, 0)`.
  have hseg (x : E × N) (hx : x ∈ segment ℝ ((p.1, 0) : E × N) (z, 0)) :
      x ∈ Ω ∧ ‖fderiv ℝ J x‖ ≤ max M 0 ∧ ‖iteratedFDeriv ℝ 2 J x‖ ≤ max M 0 := by
    rw [← Prod.image_mk_segment_left] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    have hy' : y ∈ closedBall p.1 ‖z - p.1‖ :=
      (convex_closedBall _ _).segment_subset (mem_closedBall_self (norm_nonneg _))
        (by simp [dist_eq_norm]) hy
    rw [mem_closedBall, dist_eq_norm] at hy'
    obtain ⟨h₀, h₁, h₂⟩ := hnear y (hy'.trans_lt hz)
    exact ⟨h₀, h₁.trans (le_max_left _ _), h₂.trans (le_max_left _ _)⟩
  have hdiff : ‖((z, 0) : E × N) - (p.1, 0)‖ = ‖z - p.1‖ := by
    simp [Prod.norm_def]
  have h0 := left_mem_segment ℝ ((p.1, 0) : E × N) (z, 0)
  have h1 := right_mem_segment ℝ ((p.1, 0) : E × N) (z, 0)
  -- The mean value inequality for `J` and for its derivative along the segment. The second
  -- derivative is bounded through `iteratedFDeriv ℝ 2 J`, because Lean does not synthesize the
  -- norm instance on the triply nested operator space of `fderiv ℝ (fderiv ℝ J)`.
  have hJz := (convex_segment _ _).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := J)
    (fun x hx ↦ (hJ.contDiffAt (hΩ.mem_nhds (hseg x hx).1)).differentiableAt (by norm_num))
    (fun x hx ↦ (hseg x hx).2.1) h0 h1
  have hDz := (convex_segment _ _).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (f := fderiv ℝ J) (fun x hx ↦ ((hJ.fderiv_of_isOpen hΩ (m := 1) (by norm_num)).contDiffAt
      (hΩ.mem_nhds (hseg x hx).1)).differentiableAt (by norm_num))
    (fun x hx ↦ by
      rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
      exact (hseg x hx).2.2) h0 h1
  rw [hdiff] at hJz hDz
  refine ⟨(hnear z hz).1, ?_⟩
  have h := norm_normalLinearization_sub_normalLinearization_le J z p.1 p.2
  rw [Prod.mk.eta] at h
  refine h.trans ?_
  have hW : ‖p.2‖ ≤ max R 0 := (hR p hp).trans (le_max_left _ _)
  calc ‖J (z, 0) - J (p.1, 0)‖ + ‖fderiv ℝ J (z, 0) - fderiv ℝ J (p.1, 0)‖ * ‖p.2‖
      ≤ max M 0 * ‖z - p.1‖ + max M 0 * ‖z - p.1‖ * max R 0 := by gcongr
    _ = max M 0 * (1 + max R 0) * ‖z - p.1‖ := by ring

/-- **The dilated structures against the frozen normal linearization.** If `J` is `C²` on an open
set `Ω`, the zero section is `J`-holomorphic where it meets `Ω`, and `K` is a compact set with
`(z, 0) ∈ Ω` for `(z, W) ∈ K`, then there are `C ≥ 0` and `δ > 0` such that for all small `a ≠ 0`,
every `p ∈ K` and every base point `z` with `‖z - p.1‖ < δ`,
`‖δ_a^* J(p) - J_N(z, p.2)‖ ≤ C (|a| + ‖z - p.1‖)`. -/
theorem exists_forall_norm_normalDilation_sub_normalLinearization_le_add_of_isOpen
    {Ω K : Set (E × N)} (hΩ : IsOpen Ω) (hJ : ContDiffOn ℝ 2 J Ω)
    (hJ₀ : ∀ z, (z, 0) ∈ Ω → ∀ v, (J (z, 0) (v, 0)).2 = 0) (hK : IsCompact K)
    (hKΩ : ∀ p ∈ K, (p.1, 0) ∈ Ω) :
    ∃ C δ, 0 ≤ C ∧ 0 < δ ∧ ∀ᶠ a in 𝓝[≠] (0 : ℝ), ∀ p ∈ K, ∀ z : E, ‖z - p.1‖ < δ →
      ‖normalDilation J a p - normalLinearization J (z, p.2)‖ ≤ C * (|a| + ‖z - p.1‖) := by
  obtain ⟨C₁, hC₁⟩ :=
    exists_forall_norm_normalDilation_sub_normalLinearization_le_of_isOpen hΩ hJ hJ₀ hK hKΩ
  obtain ⟨C₂, δ, hC₂, hδ, hC₂δ⟩ :=
    exists_forall_norm_normalLinearization_sub_normalLinearization_le_of_isOpen hΩ hJ hK hKΩ
  refine ⟨max C₁ 0 + C₂, δ, by positivity, hδ, ?_⟩
  filter_upwards [hC₁] with a ha p hp z hz
  calc ‖normalDilation J a p - normalLinearization J (z, p.2)‖
      ≤ ‖normalDilation J a p - normalLinearization J p‖ +
          ‖normalLinearization J (z, p.2) - normalLinearization J p‖ := by
        rw [norm_sub_rev (normalLinearization J (z, p.2))]
        exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ max C₁ 0 * |a| + C₂ * ‖z - p.1‖ :=
        add_le_add ((ha p hp).trans (by gcongr; exact le_max_left _ _)) (hC₂δ p hp z hz).2
    _ ≤ (max C₁ 0 + C₂) * (|a| + ‖z - p.1‖) := by
        have : 0 ≤ max C₁ 0 := le_max_right _ _
        nlinarith [abs_nonneg a, norm_nonneg (z - p.1)]

end Coordinates

/-! ### Freezing through a linear identification -/

section Identification

variable {J : E × N → E × N →L[ℝ] E × N} {U K : Set (E × N)} {e : V ≃L[ℝ] E × N}
  {φ : X → E × N} {J_N : X → AlmostComplexStructure V} {ι : Type*} {l : Filter ι} {σ : ι → ℝ}
  {z₀ : ι → X → E} {J_fr : ι → X → AlmostComplexStructure V}

/-- **The frozen structures converge to the normal linearization at rate `O(σ)`, through a
linear identification.** Let `J` be `C²` on an open set `U`, let `K` be a compact set with
`(z, 0) ∈ U` for `(z, W) ∈ K`, and let `φ x ∈ K`, with `J_N x` the structure `J_N(φ x)` read
through `e : V ≃L[ℝ] E × N`. If, along a filter, `J_fr i x` is `J_N(z₀ i x, (φ x).2)` read through
`e`, for base points with `‖z₀ i x - (φ x).1‖ ≤ σ i` and `σ i → 0`, then there is `C ≥ 0` with
eventually `‖J_fr i x v - J_N x v‖ ≤ C σ i ‖v‖` for all `x` and `v`. -/
theorem exists_eventually_norm_sub_le_mul_of_normalLinearization (hU : IsOpen U)
    (hJ : ContDiffOn ℝ 2 J U) (hK : IsCompact K) (hKU : ∀ p ∈ K, (p.1, 0) ∈ U)
    (hφ : ∀ x, φ x ∈ K) (hJ_N : ∀ x v, e (J_N x v) = normalLinearization J (φ x) (e v))
    (hσ : Tendsto σ l (𝓝 0)) (hz₀ : ∀ᶠ i in l, ∀ x, ‖z₀ i x - (φ x).1‖ ≤ σ i)
    (hJ_fr : ∀ᶠ i in l, ∀ x v,
      e (J_fr i x v) = normalLinearization J (z₀ i x, (φ x).2) (e v)) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ i in l, ∀ x v, ‖J_fr i x v - J_N x v‖ ≤ C * σ i * ‖v‖ := by
  obtain ⟨C, δ, hC, hδ, hCδ⟩ :=
    exists_forall_norm_normalLinearization_sub_normalLinearization_le_of_isOpen hU hJ hK hKU
  refine ⟨‖(e.symm : E × N →L[ℝ] V)‖ * C * ‖(e : V →L[ℝ] E × N)‖, by positivity, ?_⟩
  filter_upwards [hz₀, hJ_fr, hσ.eventually (gt_mem_nhds hδ)] with i hz₀i hJ_fri hσi x v
  -- The difference is `J_N(z₀ i x, (φ x).2) - J_N(φ x)` read through `e`.
  have hv (w : V) : e (J_fr i x w - J_N x w) =
      (normalLinearization J (z₀ i x, (φ x).2) - normalLinearization J (φ x)) (e w) := by
    simp [hJ_fri, hJ_N]
  have hL : ‖normalLinearization J (z₀ i x, (φ x).2) - normalLinearization J (φ x)‖ ≤
      C * σ i :=
    ((hCδ (φ x) (hφ x) (z₀ i x) ((hz₀i x).trans_lt hσi)).2).trans (by gcongr; exact hz₀i x)
  calc _ ≤ _ := ContinuousLinearEquiv.norm_apply_le_of_apply_eq hv v
    _ ≤ ‖(e.symm : E × N →L[ℝ] V)‖ * (C * σ i) * ‖(e : V →L[ℝ] E × N)‖ * ‖v‖ := by gcongr
    _ = _ := by ring

/-- **The dilated structures against the frozen structures, at rate `O(a) + O(σ)`, through a
linear identification.** Let `J` be `C²` on an open set `U` with the zero section
`J`-holomorphic where it meets `U`, let `K` be a compact set with `(z, 0) ∈ U` for `(z, W) ∈ K`,
and let `φ x ∈ K`. If, for small `a ≠ 0`, `Jₐ a x` is `δ_a^* J (φ x)` read through
`e : V ≃L[ℝ] E × N` and `J_fr a x` is `J_N(z₀ a x, (φ x).2)` read through `e`, for base points with
`‖z₀ a x - (φ x).1‖ ≤ σ a` and `σ a → 0`, then there is `C ≥ 0` with
`‖Jₐ a x v - J_fr a x v‖ ≤ C (|a| + σ a) ‖v‖` for all small `a ≠ 0`, all `x` and all `v`. -/
theorem exists_eventually_norm_sub_le_mul_add_of_normalDilation
    {Jₐ : ℝ → X → AlmostComplexStructure V} {σ : ℝ → ℝ} {z₀ : ℝ → X → E}
    {J_fr : ℝ → X → AlmostComplexStructure V} (hU : IsOpen U)
    (hJ : ContDiffOn ℝ 2 J U) (hJ₀ : ∀ z, (z, 0) ∈ U → ∀ v, (J (z, 0) (v, 0)).2 = 0)
    (hK : IsCompact K) (hKU : ∀ p ∈ K, (p.1, 0) ∈ U) (hφ : ∀ x, φ x ∈ K)
    (hJₐ : ∀ᶠ a in 𝓝[≠] 0, ∀ x v, e (Jₐ a x v) = normalDilation J a (φ x) (e v))
    (hσ : Tendsto σ (𝓝[≠] 0) (𝓝 0)) (hz₀ : ∀ᶠ a in 𝓝[≠] 0, ∀ x, ‖z₀ a x - (φ x).1‖ ≤ σ a)
    (hJ_fr : ∀ᶠ a in 𝓝[≠] 0, ∀ x v,
      e (J_fr a x v) = normalLinearization J (z₀ a x, (φ x).2) (e v)) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ a in 𝓝[≠] 0, ∀ x v, ‖Jₐ a x v - J_fr a x v‖ ≤ C * (|a| + σ a) * ‖v‖ := by
  obtain ⟨C, δ, hC, hδ, hCδ⟩ :=
    exists_forall_norm_normalDilation_sub_normalLinearization_le_add_of_isOpen hU hJ hJ₀ hK hKU
  refine ⟨‖(e.symm : E × N →L[ℝ] V)‖ * C * ‖(e : V →L[ℝ] E × N)‖, by positivity, ?_⟩
  filter_upwards [hCδ, hJₐ, hz₀, hJ_fr, hσ.eventually (gt_mem_nhds hδ)]
    with a hCa hJₐa hz₀a hJ_fra hσa x v
  -- The difference is `δ_a^* J (φ x) - J_N(z₀ a x, (φ x).2)` read through `e`.
  have hv (w : V) : e (Jₐ a x w - J_fr a x w) =
      (normalDilation J a (φ x) - normalLinearization J (z₀ a x, (φ x).2)) (e w) := by
    simp [hJₐa, hJ_fra]
  have hL : ‖normalDilation J a (φ x) - normalLinearization J (z₀ a x, (φ x).2)‖ ≤
      C * (|a| + σ a) :=
    (hCa (φ x) (hφ x) (z₀ a x) ((hz₀a x).trans_lt hσa)).trans (by gcongr; exact hz₀a x)
  calc _ ≤ _ := ContinuousLinearEquiv.norm_apply_le_of_apply_eq hv v
    _ ≤ ‖(e.symm : E × N →L[ℝ] V)‖ * (C * (|a| + σ a)) * ‖(e : V →L[ℝ] E × N)‖ * ‖v‖ := by
        gcongr
    _ = _ := by ring

/-- On a nonempty space, a bound `σ i` on the norms of a family of vectors is nonnegative. -/
private theorem eventually_nonneg_of_forall_norm_le {F : Type*} [SeminormedAddCommGroup F]
    [Nonempty X] {f : ι → X → F} (hf : ∀ᶠ i in l, ∀ x, ‖f i x‖ ≤ σ i) : ∀ᶠ i in l, 0 ≤ σ i :=
  hf.mono fun _ h ↦ (norm_nonneg _).trans (h (Classical.arbitrary X))

variable [FiniteDimensional ℝ V] [MeasurableSpace X] {μ : Measure X}

open AlmostComplexStructure in
/-- **The cone defect for the normal linearization through that for frozen structures.** Under
the hypotheses of `TauCeti.exists_eventually_norm_sub_le_mul_of_normalLinearization`, let
two-vectors `Ω x` tame `J_N x` with constant `c₀ > 0`, `Ω x (v, J_N x v) ≥ c₀ ‖v‖²`, with
`‖Ω x‖ ≤ B` and `B ≥ 0`. Then there is a constant `C` such that eventually, for every field `ξ` of
two-vectors,

`∫ dist(ξ, cone(J_N)) ≤ (1 + C σ i) ∫ dist(ξ, cone(J_fr i)) + C σ i ∫ ‖ξ‖`. -/
theorem exists_eventually_integral_infDist_complexLineCone_le_of_normalLinearization
    (hU : IsOpen U) (hJ : ContDiffOn ℝ 2 J U) (hK : IsCompact K) (hKU : ∀ p ∈ K, (p.1, 0) ∈ U)
    (hφ : ∀ x, φ x ∈ K) (hJ_N : ∀ x v, e (J_N x v) = normalLinearization J (φ x) (e v))
    (hσ : Tendsto σ l (𝓝 0)) (hz₀ : ∀ᶠ i in l, ∀ x, ‖z₀ i x - (φ x).1‖ ≤ σ i)
    (hJ_fr : ∀ᶠ i in l, ∀ x v,
      e (J_fr i x v) = normalLinearization J (z₀ i x, (φ x).2) (e v))
    {Ω : X → ⋀[ℝ]^2 V} {c₀ B : ℝ} (hc₀ : 0 < c₀) (hB₀ : 0 ≤ B)
    (hΩ : ∀ x v, c₀ * ‖v‖ ^ 2 ≤ ⟪Ω x, ιMulti ℝ 2 ![v, J_N x v]⟫) (hB : ∀ x, ‖Ω x‖ ≤ B) :
    ∃ C, ∀ᶠ i in l, ∀ ξ : X → ⋀[ℝ]^2 V,
      Integrable (fun x ↦ infDist (ξ x) ((J_fr i x).complexLineCone : Set (⋀[ℝ]^2 V))) μ →
      Integrable (fun x ↦ ‖ξ x‖) μ →
      ∫ x, infDist (ξ x) ((J_N x).complexLineCone : Set (⋀[ℝ]^2 V)) ∂μ ≤
        (1 + C * σ i) * ∫ x, infDist (ξ x) ((J_fr i x).complexLineCone : Set (⋀[ℝ]^2 V)) ∂μ +
          C * σ i * ∫ x, ‖ξ x‖ ∂μ := by
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨0, .of_forall fun i ξ _ _ ↦ by simp [integral_of_isEmpty]⟩
  obtain ⟨C, hC₀, hC⟩ :=
    exists_eventually_norm_sub_le_mul_of_normalLinearization hU hJ hK hKU hφ hJ_N hσ hz₀ hJ_fr
  refine ⟨2 * B / c₀ * C, ?_⟩
  simpa only [mul_assoc] using
    eventually_integral_infDist_complexLineCone_le_add_mul_integral_norm (μ := μ) hc₀ hB₀ hΩ hB
      (by simpa using hσ.const_mul C)
      ((eventually_nonneg_of_forall_norm_le hz₀).mono fun i hi ↦ by positivity) hC

end Identification

end TauCeti
