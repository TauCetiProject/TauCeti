/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Sphere.Meridian
import TauCeti.Dynamics.Flow.FixedLevel
import TauCeti.Topology.Homeomorph.SetCongr

/-!
# The descending discs of the poles of a function of the height

Let `h` be the height function on the unit sphere `Sⁿ` in the direction of a unit vector `v`
(`TauCeti.sphereHeight`), `φ : ℝ → ℝ` a `C²` function, and `Φ` a flow whose orbits are the
negative gradient trajectories of `φ ∘ h` for a metric invariant under the reflections in the
hyperplanes containing `v`, such as the round metric. Suppose that `φ' > 0` on `(c, 1)`, where
`-1 < c < 1` is a critical point of `φ`, so that the north pole `v` is a local maximum of `φ ∘ h`
and the parallel `h = c` is a critical level. This file identifies the descending set of `v`, its
compactification and the trajectories in it.

* **The descending set is the open cap.** The descending (unstable) set `D(v)` of the pole, the
  points whose orbits come from `v`, is the open cap `{h > c}`
  (`TauCeti.unstableSet_eq_preimage_sphereHeight_Ioi_of_deriv_pos`). The band `c < h < 1` is
  filled by the trajectories from `v` to the level `h = c`
  (`TauCeti.biUnion_unstableSet_inter_biUnion_stableSet_eq_preimage_sphereHeight_Ioo_of_deriv_pos`),
  and an orbit starting at or below the critical level `h = c`, which consists of rest points,
  stays there.
* **Its compactification is a disc.** The closure of `D(v)` in the sphere is the closed cap
  `{h ≥ c}` (`TauCeti.closure_unstableSet_eq_preimage_sphereHeight_Ici_of_deriv_pos`); the added
  points, the frontier of `D(v)`, form the critical parallel `h = c`
  (`TauCeti.frontier_unstableSet_eq_preimage_sphereHeight_singleton_of_deriv_pos`). The closed
  cap is the closed unit disc of `(ℝ ∙ v)ᗮ` by the radial homeomorphism
  `TauCeti.sphericalCapHomeomorph`, which carries `D(v)` onto the open disc, the pole to the
  centre and the point at height `t` of the meridian in the direction `u` to
  `√((1 - t) / (1 - c)) • u`
  (`TauCeti.exists_homeomorph_closure_unstableSet_closedBall_of_deriv_pos`).
* **Trajectories become radii.** The trajectory through a point `x ≠ v` of `D(v)` stays on the
  meridian in the direction `u` of `x` and converges to the point of direction `u` of the parallel
  `h = c` (`TauCeti.exists_forall_latitude_eq_flow_of_deriv_pos`). In the disc it therefore runs
  along the radius through `u`, from the centre to the boundary point `u`: the boundary sphere of
  the disc is the space of trajectories from `v` to the level `h = c`, by their endpoint map
  (`TauCeti.exists_homeomorph_quotient_orbitRelOn_preimage_sphereHeight_Ioo_of_deriv_pos`). This
  is the compactified descending manifold `D(v) ∪ 𝓜(v, C)` of the pole, where `𝓜(v, C)` is the
  space of trajectories to the critical parallel `C = {h = c}`, whose own descending set is `C`.

The south pole `-v` is the north pole for the direction `-v`, so the same holds for it when
`φ' < 0` on `(-1, c)`: its descending set is `{h < c}`
(`TauCeti.unstableSet_neg_eq_preimage_sphereHeight_Iio_of_deriv_neg`), its closure is the closed
cap `{h ≤ c}` (`TauCeti.closure_unstableSet_neg_eq_preimage_sphereHeight_Iic_of_deriv_neg`) and its
frontier the parallel `h = c`
(`TauCeti.frontier_unstableSet_neg_eq_preimage_sphereHeight_singleton_of_deriv_neg`). The disc and
the meridian trajectories of the south pole are those of the north pole of `t ↦ φ (-t)` composed
with the height in the direction `-v`, which is `-h`
(`TauCeti.exists_homeomorph_closure_unstableSet_neg_closedBall_of_deriv_neg`,
`TauCeti.exists_forall_latitude_eq_flow_neg_of_deriv_neg`).

For the two-cap function `h²`, with the equator `h = 0` as critical `(n - 1)`-sphere of index `0`
and the poles as maxima of index `n`, the descending sets of the poles are the open hemispheres
(`TauCeti.unstableSet_sq_comp_sphereHeight`, `TauCeti.unstableSet_neg_sq_comp_sphereHeight`),
their compactifications are the closed hemispheres
(`TauCeti.closure_unstableSet_sq_comp_sphereHeight`,
`TauCeti.closure_unstableSet_neg_sq_comp_sphereHeight`), and the descending set of a point of the
equator is that point (`TauCeti.unstableSet_sq_comp_sphereHeight_of_sphereHeight_eq_zero`). So
the sphere is the union of the two hemispherical descending discs, glued along the equator.

## Main results

* `TauCeti.unstableSet_eq_preimage_sphereHeight_Ioi_of_deriv_pos`,
  `TauCeti.unstableSet_neg_eq_preimage_sphereHeight_Iio_of_deriv_neg`: the descending sets of the
  poles are open caps.
* `TauCeti.closure_unstableSet_eq_preimage_sphereHeight_Ici_of_deriv_pos`,
  `TauCeti.closure_unstableSet_neg_eq_preimage_sphereHeight_Iic_of_deriv_neg`,
  `TauCeti.frontier_unstableSet_eq_preimage_sphereHeight_singleton_of_deriv_pos`,
  `TauCeti.frontier_unstableSet_neg_eq_preimage_sphereHeight_singleton_of_deriv_neg`: their
  closures are the closed caps, bounded by the critical parallel.
* `TauCeti.exists_homeomorph_closure_unstableSet_closedBall_of_deriv_pos`,
  `TauCeti.exists_homeomorph_closure_unstableSet_neg_closedBall_of_deriv_neg`: the compactified
  descending sets of the poles are closed discs, by radial homeomorphisms.
* `TauCeti.exists_forall_latitude_eq_flow_of_deriv_pos`,
  `TauCeti.exists_forall_latitude_eq_flow_neg_of_deriv_neg`: their trajectories run along meridians
  to their endpoints.
* `TauCeti.unstableSet_sq_comp_sphereHeight`, `TauCeti.unstableSet_neg_sq_comp_sphereHeight`,
  `TauCeti.unstableSet_sq_comp_sphereHeight_of_sphereHeight_eq_zero`,
  `TauCeti.closure_unstableSet_sq_comp_sphereHeight`,
  `TauCeti.closure_unstableSet_neg_sq_comp_sphereHeight`: the descending sets of `h²`.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §3 (descending manifolds and the comparison with singular
  homology) and §6.2 (Morse–Bott trajectory spaces).
* R. Bott, *Nondegenerate critical manifolds*, Annals of Mathematics 60 (1954), 248–261.
-/

public section

open Bundle Filter Function Metric Module Set Topology TauCeti.Manifold
open scoped Manifold ContDiff RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)] [RiemannianBundle (fun y : sphere (0 : E) 1 ↦ TangentSpace (𝓡 n) y)]
  [IsContMDiffRiemannianBundle (𝓡 n) 1 (EuclideanSpace ℝ (Fin n))
    (fun y : sphere (0 : E) 1 ↦ TangentSpace (𝓡 n) y)]
  {v : sphere (0 : E) 1} {φ : ℝ → ℝ} {c : ℝ} {Φ : Flow ℝ (sphere (0 : E) 1)}

/-! ### The descending set of a pole -/

/-- **The descending set of the north pole is an open cap.** Let the metric be invariant under the
reflections in the hyperplanes containing `v`, let `Φ` be a flow whose orbits are the negative
gradient trajectories of `φ ∘ h`, and let `-1 ≤ c < 1` with `φ' > 0` on `(c, 1)`, where `c` is a
critical point of `φ` or `-1`. Then the points whose orbits come from the north pole `v` are
exactly those of the open cap `{h > c}`. -/
theorem unstableSet_eq_preimage_sphereHeight_Ioi_of_deriv_pos
    (hΦ : ∀ x, IsMIntegralCurve (fun t ↦ Φ t x) (-mgradient (𝓡 n) (φ ∘ sphereHeight v)))
    (hsymm : ∀ u : E, ⟪u, (v : E)⟫ = 0 →
      IsLocalRiemannianIsometry (𝓡 n) (𝓡 n) (ℝ ∙ u)ᗮ.reflection.unitSphereEquiv)
    (hφ : ContDiff ℝ 2 φ) (hc : -1 ≤ c) (hc₁ : c < 1) (hderiv : ∀ t ∈ Ioo c 1, 0 < deriv φ t)
    (hcrit : c = -1 ∨ deriv φ c = 0) :
    Φ.unstableSet v = sphereHeight v ⁻¹' Ioi c := by
  have hcont : Continuous (sphereHeight v) :=
    (contMDiff_sphereHeight (n := n) (m := 0) v).continuous
  ext x
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · -- The level `c` consists of rest points, so an orbit starting at or below it stays there,
    -- while the pole lies at height `1 > c`.
    by_contra hle
    have hfix := flow_apply_eq_of_sphereHeight_eq hΦ hφ
      (hcrit.elim (fun h ↦ .inr (.inl h)) fun h ↦ .inr (.inr h))
    have h := le_of_tendsto' ((hcont.tendsto v).comp (Flow.mem_unstableSet.1 hx)) fun t ↦
      Flow.apply_flow_le_of_le hcont hfix (not_lt.1 hle) t
    rw [sphereHeight_self] at h
    exact hc₁.not_ge h
  rcases (sphereHeight_le_one v x).lt_or_eq with h₁ | h₁
  · -- The band `c < h < 1` is filled by the trajectories from the pole to the level `c`.
    have h := biUnion_unstableSet_inter_biUnion_stableSet_eq_preimage_sphereHeight_Ioo_of_deriv_pos
      hΦ hsymm hφ hc hc₁ le_rfl hderiv hcrit (.inl rfl)
    rw [show sphereHeight v ⁻¹' {1} = {v} from ext fun _ ↦ sphereHeight_eq_one_iff,
      biUnion_singleton] at h
    exact (h.symm.subset ⟨hx, h₁⟩).1
  · -- The pole itself is a rest point.
    rw [sphereHeight_eq_one_iff.1 h₁]
    exact Flow.self_mem_unstableSet_iff.2 <| flow_apply_eq_of_sphereHeight_eq hΦ hφ (.inl rfl) v
      (sphereHeight_self v)

omit [IsContMDiffRiemannianBundle (𝓡 n) 1 (EuclideanSpace ℝ (Fin n))
  (fun y : sphere (0 : E) 1 ↦ TangentSpace (𝓡 n) y)] in
/-- A flow along `-grad (φ ∘ h)` is a flow along `-grad ((φ ∘ neg) ∘ h₋)` for the height `h₋` in
the direction `-v`, since `h₋ = -h`. -/
private theorem neg_sphereHeight_comp
    (hΦ : ∀ x, IsMIntegralCurve (fun t ↦ Φ t x) (-mgradient (𝓡 n) (φ ∘ sphereHeight v))) (x) :
    IsMIntegralCurve (fun t ↦ Φ t x)
      (-mgradient (𝓡 n) ((fun t ↦ φ (-t)) ∘ sphereHeight (-v))) := by
  have h : (fun t ↦ φ (-t)) ∘ sphereHeight (-v) = φ ∘ sphereHeight v := by
    ext y
    simp
  rw [h]
  exact hΦ x

omit [IsContMDiffRiemannianBundle (𝓡 n) 1 (EuclideanSpace ℝ (Fin n))
  (fun y : sphere (0 : E) 1 ↦ TangentSpace (𝓡 n) y)] in
/-- A metric invariant under the reflections in the hyperplanes containing `v` is invariant under
those containing `-v`: they are the same hyperplanes. -/
private theorem neg_hsymm
    (hsymm : ∀ u : E, ⟪u, (v : E)⟫ = 0 →
      IsLocalRiemannianIsometry (𝓡 n) (𝓡 n) (ℝ ∙ u)ᗮ.reflection.unitSphereEquiv) :
    ∀ u : E, ⟪u, ((-v : sphere (0 : E) 1) : E)⟫ = 0 →
      IsLocalRiemannianIsometry (𝓡 n) (𝓡 n) (ℝ ∙ u)ᗮ.reflection.unitSphereEquiv := fun u hu ↦
  hsymm u (by rwa [coe_neg_sphere, inner_neg_right, neg_eq_zero] at hu)

/-- If `φ' < 0` on `(-1, c)`, then `t ↦ φ (-t)` increases on `(-c, 1)`. -/
private theorem deriv_comp_neg_pos (hderiv : ∀ t ∈ Ioo (-1) c, deriv φ t < 0) :
    ∀ t ∈ Ioo (-c) 1, 0 < deriv (fun t ↦ φ (-t)) t := fun t ht ↦ by
  rw [deriv_comp_neg, neg_pos]
  exact hderiv (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- A critical point `c` of `φ` gives the critical point `-c` of `t ↦ φ (-t)`. -/
private theorem deriv_comp_neg_eq_zero (hcrit : deriv φ c = 0) :
    deriv (fun t ↦ φ (-t)) (-c) = 0 := by
  rw [deriv_comp_neg, neg_neg, hcrit, neg_zero]

/-- The level condition `c = 1 ∨ φ'(c) = 0` of the south pole becomes the level condition
`-c = -1 ∨ (t ↦ φ (-t))'(-c) = 0` of the north pole of `t ↦ φ (-t)`. -/
private theorem neg_hcrit (hcrit : c = 1 ∨ deriv φ c = 0) :
    -c = -1 ∨ deriv (fun t ↦ φ (-t)) (-c) = 0 :=
  hcrit.imp (fun h ↦ by rw [h]) deriv_comp_neg_eq_zero

/-- **The descending set of the south pole is an open cap.** Under the hypotheses of
`TauCeti.unstableSet_eq_preimage_sphereHeight_Ioi_of_deriv_pos`, but with `-1 < c ≤ 1`, `φ' < 0` on
`(-1, c)` and `c` a critical point of `φ` or `1`, the points whose orbits come from the south pole
`-v` are exactly those of the open cap `{h < c}`. -/
theorem unstableSet_neg_eq_preimage_sphereHeight_Iio_of_deriv_neg
    (hΦ : ∀ x, IsMIntegralCurve (fun t ↦ Φ t x) (-mgradient (𝓡 n) (φ ∘ sphereHeight v)))
    (hsymm : ∀ u : E, ⟪u, (v : E)⟫ = 0 →
      IsLocalRiemannianIsometry (𝓡 n) (𝓡 n) (ℝ ∙ u)ᗮ.reflection.unitSphereEquiv)
    (hφ : ContDiff ℝ 2 φ) (hc : -1 < c) (hc₁ : c ≤ 1) (hderiv : ∀ t ∈ Ioo (-1) c, deriv φ t < 0)
    (hcrit : c = 1 ∨ deriv φ c = 0) :
    Φ.unstableSet (-v) = sphereHeight v ⁻¹' Iio c := by
  -- The south pole is the north pole of `t ↦ φ (-t)` composed with the height in the direction
  -- `-v`.
  have h := unstableSet_eq_preimage_sphereHeight_Ioi_of_deriv_pos (neg_sphereHeight_comp hΦ)
    (neg_hsymm hsymm) (hφ.comp contDiff_neg) (neg_le_neg hc₁) (by linarith)
    (deriv_comp_neg_pos hderiv) (neg_hcrit hcrit)
  rw [h]
  ext x
  simp

/-! ### The compactified descending set of a pole -/

/-- **The compactified descending set of the north pole is the closed cap.** Under the hypotheses
of `TauCeti.unstableSet_eq_preimage_sphereHeight_Ioi_of_deriv_pos`, with `-1 < c < 1` and
`φ'(c) = 0`, the closure in the sphere of the descending set of `v` is the closed cap
`{h ≥ c}`. -/
theorem closure_unstableSet_eq_preimage_sphereHeight_Ici_of_deriv_pos
    (hΦ : ∀ x, IsMIntegralCurve (fun t ↦ Φ t x) (-mgradient (𝓡 n) (φ ∘ sphereHeight v)))
    (hsymm : ∀ u : E, ⟪u, (v : E)⟫ = 0 →
      IsLocalRiemannianIsometry (𝓡 n) (𝓡 n) (ℝ ∙ u)ᗮ.reflection.unitSphereEquiv)
    (hφ : ContDiff ℝ 2 φ) (hc : c ∈ Ioo (-1 : ℝ) 1) (hderiv : ∀ t ∈ Ioo c 1, 0 < deriv φ t)
    (hcrit : deriv φ c = 0) :
    closure (Φ.unstableSet v) = sphereHeight v ⁻¹' Ici c := by
  rw [unstableSet_eq_preimage_sphereHeight_Ioi_of_deriv_pos hΦ hsymm hφ hc.1.le hc.2 hderiv
    (.inr hcrit)]
  exact closure_setOf_lt_sphereHeight v hc.1 hc.2

/-- **The frontier of the descending set of the north pole is the critical parallel.** Under the
hypotheses of `TauCeti.closure_unstableSet_eq_preimage_sphereHeight_Ici_of_deriv_pos`, the points
added to the descending set of `v` by its closure form the parallel `h = c`. -/
theorem frontier_unstableSet_eq_preimage_sphereHeight_singleton_of_deriv_pos
    (hΦ : ∀ x, IsMIntegralCurve (fun t ↦ Φ t x) (-mgradient (𝓡 n) (φ ∘ sphereHeight v)))
    (hsymm : ∀ u : E, ⟪u, (v : E)⟫ = 0 →
      IsLocalRiemannianIsometry (𝓡 n) (𝓡 n) (ℝ ∙ u)ᗮ.reflection.unitSphereEquiv)
    (hφ : ContDiff ℝ 2 φ) (hc : c ∈ Ioo (-1 : ℝ) 1) (hderiv : ∀ t ∈ Ioo c 1, 0 < deriv φ t)
    (hcrit : deriv φ c = 0) :
    frontier (Φ.unstableSet v) = sphereHeight v ⁻¹' {c} := by
  rw [unstableSet_eq_preimage_sphereHeight_Ioi_of_deriv_pos hΦ hsymm hφ hc.1.le hc.2 hderiv
    (.inr hcrit)]
  exact frontier_setOf_lt_sphereHeight v hc.1 hc.2

/-- **The compactified descending set of the south pole is the closed cap.** Under the hypotheses
of `TauCeti.unstableSet_neg_eq_preimage_sphereHeight_Iio_of_deriv_neg`, with `-1 < c < 1` and
`φ'(c) = 0`, the closure in the sphere of the descending set of `-v` is the closed cap
`{h ≤ c}`. -/
theorem closure_unstableSet_neg_eq_preimage_sphereHeight_Iic_of_deriv_neg
    (hΦ : ∀ x, IsMIntegralCurve (fun t ↦ Φ t x) (-mgradient (𝓡 n) (φ ∘ sphereHeight v)))
    (hsymm : ∀ u : E, ⟪u, (v : E)⟫ = 0 →
      IsLocalRiemannianIsometry (𝓡 n) (𝓡 n) (ℝ ∙ u)ᗮ.reflection.unitSphereEquiv)
    (hφ : ContDiff ℝ 2 φ) (hc : c ∈ Ioo (-1 : ℝ) 1) (hderiv : ∀ t ∈ Ioo (-1) c, deriv φ t < 0)
    (hcrit : deriv φ c = 0) :
    closure (Φ.unstableSet (-v)) = sphereHeight v ⁻¹' Iic c := by
  rw [unstableSet_neg_eq_preimage_sphereHeight_Iio_of_deriv_neg hΦ hsymm hφ hc.1 hc.2.le hderiv
    (.inr hcrit)]
  -- The open cap `{h < c}` is the open cap `{c' < h₋}` around `-v`, with `c' = -c`.
  have h := closure_setOf_lt_sphereHeight (-v) (a := -c) (by linarith [hc.2]) (by linarith [hc.1])
  simp only [sphereHeight_neg, Pi.neg_apply, neg_lt_neg_iff, neg_le_neg_iff] at h
  exact h

/-- **The frontier of the descending set of the south pole is the critical parallel.** Under the
hypotheses of `TauCeti.closure_unstableSet_neg_eq_preimage_sphereHeight_Iic_of_deriv_neg`, the
points added to the descending set of `-v` by its closure form the parallel `h = c`. -/
theorem frontier_unstableSet_neg_eq_preimage_sphereHeight_singleton_of_deriv_neg
    (hΦ : ∀ x, IsMIntegralCurve (fun t ↦ Φ t x) (-mgradient (𝓡 n) (φ ∘ sphereHeight v)))
    (hsymm : ∀ u : E, ⟪u, (v : E)⟫ = 0 →
      IsLocalRiemannianIsometry (𝓡 n) (𝓡 n) (ℝ ∙ u)ᗮ.reflection.unitSphereEquiv)
    (hφ : ContDiff ℝ 2 φ) (hc : c ∈ Ioo (-1 : ℝ) 1) (hderiv : ∀ t ∈ Ioo (-1) c, deriv φ t < 0)
    (hcrit : deriv φ c = 0) :
    frontier (Φ.unstableSet (-v)) = sphereHeight v ⁻¹' {c} := by
  rw [unstableSet_neg_eq_preimage_sphereHeight_Iio_of_deriv_neg hΦ hsymm hφ hc.1 hc.2.le hderiv
    (.inr hcrit)]
  -- The open cap `{h < c}` is the open cap `{c' < h₋}` around `-v`, with `c' = -c`.
  have h := frontier_setOf_lt_sphereHeight (-v) (a := -c) (by linarith [hc.2]) (by linarith [hc.1])
  simp only [sphereHeight_neg, Pi.neg_apply, neg_lt_neg_iff, neg_inj] at h
  exact h

/-- **The compactified descending set of the north pole is a disc.** Under the hypotheses of
`TauCeti.closure_unstableSet_eq_preimage_sphereHeight_Ici_of_deriv_pos`, the closure of the
descending set of `v` is homeomorphic to the closed unit ball of `(ℝ ∙ v)ᗮ`, by a homeomorphism `e`
carrying the descending set onto the open ball and radial along the meridians: the point at height
`t` of the meridian in the direction `u` goes to `√((1 - t) / (1 - c)) • u`. So the pole goes to the
centre, and the trajectories in the descending set, which run along the meridians
(`TauCeti.exists_forall_latitude_eq_flow_of_deriv_pos`), go to the radii, ending at the points of
the boundary sphere. -/
theorem exists_homeomorph_closure_unstableSet_closedBall_of_deriv_pos
    (hΦ : ∀ x, IsMIntegralCurve (fun t ↦ Φ t x) (-mgradient (𝓡 n) (φ ∘ sphereHeight v)))
    (hsymm : ∀ u : E, ⟪u, (v : E)⟫ = 0 →
      IsLocalRiemannianIsometry (𝓡 n) (𝓡 n) (ℝ ∙ u)ᗮ.reflection.unitSphereEquiv)
    (hφ : ContDiff ℝ 2 φ) (hc : c ∈ Ioo (-1 : ℝ) 1) (hderiv : ∀ t ∈ Ioo c 1, 0 < deriv φ t)
    (hcrit : deriv φ c = 0) :
    ∃ e : closure (Φ.unstableSet v) ≃ₜ closedBall (0 : (ℝ ∙ (v : E))ᗮ) 1,
      (∀ x : closure (Φ.unstableSet v),
        (x : sphere (0 : E) 1) ∈ Φ.unstableSet v ↔ ‖(e x : (ℝ ∙ (v : E))ᗮ)‖ < 1) ∧
      ∀ (x : closure (Φ.unstableSet v)) (u : sphere (0 : (ℝ ∙ (v : E))ᗮ) 1) (t : ℝ),
        (x : sphere (0 : E) 1) = latitude v u t →
        (e x : (ℝ ∙ (v : E))ᗮ) = √((1 - t) / (1 - c)) • (u : (ℝ ∙ (v : E))ᗮ) := by
  have hcl := closure_unstableSet_eq_preimage_sphereHeight_Ici_of_deriv_pos hΦ hsymm hφ hc hderiv
    hcrit
  have hD := unstableSet_eq_preimage_sphereHeight_Ioi_of_deriv_pos (Φ := Φ) hΦ hsymm hφ hc.1.le
    hc.2 hderiv (.inr hcrit)
  have hcap : sphereHeight v ⁻¹' Ici c = {x : sphere (0 : E) 1 | c ≤ ⟪(x : E), (v : E)⟫} :=
    ext fun _ ↦ by simp
  refine ⟨(Homeomorph.setCongr (hcl.trans hcap)).trans (sphericalCapHomeomorph v hc), fun x ↦ ?_,
    fun x u t hx ↦ sphericalCapHomeomorph_apply_of_eq_latitude v hc _ hx⟩
  rw [Homeomorph.trans_apply, norm_sphericalCapHomeomorph_apply_lt_one_iff,
    Homeomorph.setCongr_apply]
  simp [hD]

/-- **The trajectories from the north pole run along meridians.** Under the hypotheses of
`TauCeti.unstableSet_eq_preimage_sphereHeight_Ioi_of_deriv_pos`, the orbit of a point `x ≠ v` of the
descending set of `v` stays on the meridian in the direction `u` of `x`, its point at time `t` being
the point of that meridian at height `h (Φ t x)`, and converges to the point of direction `u` of
the level `h = c`. -/
theorem exists_forall_latitude_eq_flow_of_deriv_pos
    (hΦ : ∀ x, IsMIntegralCurve (fun t ↦ Φ t x) (-mgradient (𝓡 n) (φ ∘ sphereHeight v)))
    (hsymm : ∀ u : E, ⟪u, (v : E)⟫ = 0 →
      IsLocalRiemannianIsometry (𝓡 n) (𝓡 n) (ℝ ∙ u)ᗮ.reflection.unitSphereEquiv)
    (hφ : ContDiff ℝ 2 φ) (hc : -1 ≤ c) (hc₁ : c < 1) (hderiv : ∀ t ∈ Ioo c 1, 0 < deriv φ t)
    (hcrit : c = -1 ∨ deriv φ c = 0) {x : sphere (0 : E) 1} (hx : x ∈ Φ.unstableSet v)
    (hxv : x ≠ v) :
    ∃ u : sphere (0 : (ℝ ∙ (v : E))ᗮ) 1,
      (∀ t, latitude v u (sphereHeight v (Φ t x)) = Φ t x) ∧
        Tendsto (fun t ↦ Φ t x) atTop (𝓝 (latitude v u c)) := by
  rw [unstableSet_eq_preimage_sphereHeight_Ioi_of_deriv_pos hΦ hsymm hφ hc hc₁ hderiv hcrit] at hx
  have hband : x ∈ sphereHeight v ⁻¹' Ioo c 1 :=
    ⟨hx, (sphereHeight_le_one v x).lt_of_ne fun h ↦ hxv (sphereHeight_eq_one_iff.1 h)⟩
  obtain ⟨Ψ, hΨ⟩ := exists_homeomorph_quotient_orbitRelOn_preimage_sphereHeight_Ioo_of_deriv_pos
    hΦ hsymm hφ hc hc₁ le_rfl hderiv hcrit (.inl rfl)
  refine ⟨Ψ (Quotient.mk _ ⟨x, hband⟩), fun t ↦ ?_, (hΨ ⟨x, hband⟩).2.2⟩
  -- The point `Φ t x` lies on the orbit of `x`, so it has the same direction.
  have hmem := isInvariant_preimage_sphereHeight_Ioo hΦ hφ hcrit (.inl rfl) t hband
  have hq : (Quotient.mk _ ⟨Φ t x, hmem⟩ : Quotient (Flow.orbitRelOn Φ _)) =
      Quotient.mk _ ⟨x, hband⟩ := Quotient.sound ((Flow.orbitRelOn_apply _ _).2 ⟨t, rfl⟩)
  simpa only [hq] using (hΨ ⟨Φ t x, hmem⟩).1

/-- **The compactified descending set of the south pole is a disc.** Under the hypotheses of
`TauCeti.closure_unstableSet_neg_eq_preimage_sphereHeight_Iic_of_deriv_neg`, the closure of the
descending set of `-v` is homeomorphic to the closed unit ball of `(ℝ ∙ -v)ᗮ`, by a homeomorphism
`e` carrying the descending set onto the open ball and radial along the meridians of `-v`: the point
of the meridian in the direction `u` at height `t` in the direction `-v`, so at height `-t` in the
direction `v`, goes to `√((1 - t) / (1 + c)) • u`. This is
`TauCeti.exists_homeomorph_closure_unstableSet_closedBall_of_deriv_pos` for the north pole `-v` of
`t ↦ φ (-t)` composed with the height in the direction `-v`. -/
theorem exists_homeomorph_closure_unstableSet_neg_closedBall_of_deriv_neg
    (hΦ : ∀ x, IsMIntegralCurve (fun t ↦ Φ t x) (-mgradient (𝓡 n) (φ ∘ sphereHeight v)))
    (hsymm : ∀ u : E, ⟪u, (v : E)⟫ = 0 →
      IsLocalRiemannianIsometry (𝓡 n) (𝓡 n) (ℝ ∙ u)ᗮ.reflection.unitSphereEquiv)
    (hφ : ContDiff ℝ 2 φ) (hc : c ∈ Ioo (-1 : ℝ) 1) (hderiv : ∀ t ∈ Ioo (-1) c, deriv φ t < 0)
    (hcrit : deriv φ c = 0) :
    ∃ e : closure (Φ.unstableSet (-v)) ≃ₜ closedBall (0 : (ℝ ∙ ((-v : sphere (0 : E) 1) : E))ᗮ) 1,
      (∀ x : closure (Φ.unstableSet (-v)),
        (x : sphere (0 : E) 1) ∈ Φ.unstableSet (-v) ↔
          ‖(e x : (ℝ ∙ ((-v : sphere (0 : E) 1) : E))ᗮ)‖ < 1) ∧
      ∀ (x : closure (Φ.unstableSet (-v))) (u : sphere (0 : (ℝ ∙ ((-v : sphere (0 : E) 1) : E))ᗮ) 1)
        (t : ℝ), (x : sphere (0 : E) 1) = latitude (-v) u t →
        (e x : (ℝ ∙ ((-v : sphere (0 : E) 1) : E))ᗮ) =
          √((1 - t) / (1 + c)) • (u : (ℝ ∙ ((-v : sphere (0 : E) 1) : E))ᗮ) := by
  obtain ⟨e, he, hlat⟩ := exists_homeomorph_closure_unstableSet_closedBall_of_deriv_pos
    (neg_sphereHeight_comp hΦ) (neg_hsymm hsymm) (hφ.comp contDiff_neg) (c := -c)
    ⟨by linarith [hc.2], by linarith [hc.1]⟩
    (deriv_comp_neg_pos hderiv) (deriv_comp_neg_eq_zero hcrit)
  exact ⟨e, he, fun x u t hx ↦ by rw [hlat x u t hx, sub_neg_eq_add]⟩

/-- **The trajectories from the south pole run along meridians.** Under the hypotheses of
`TauCeti.unstableSet_neg_eq_preimage_sphereHeight_Iio_of_deriv_neg`, the orbit of a point `x ≠ -v`
of the descending set of `-v` stays on the meridian of `-v` in the direction `u` of `x`, its point
at time `t` being the point of that meridian at height `-h (Φ t x)` in the direction `-v`, and
converges to the point of direction `u` of the level `h = c`. This is
`TauCeti.exists_forall_latitude_eq_flow_of_deriv_pos` for the north pole `-v` of `t ↦ φ (-t)`
composed with the height in the direction `-v`. -/
theorem exists_forall_latitude_eq_flow_neg_of_deriv_neg
    (hΦ : ∀ x, IsMIntegralCurve (fun t ↦ Φ t x) (-mgradient (𝓡 n) (φ ∘ sphereHeight v)))
    (hsymm : ∀ u : E, ⟪u, (v : E)⟫ = 0 →
      IsLocalRiemannianIsometry (𝓡 n) (𝓡 n) (ℝ ∙ u)ᗮ.reflection.unitSphereEquiv)
    (hφ : ContDiff ℝ 2 φ) (hc : -1 < c) (hc₁ : c ≤ 1) (hderiv : ∀ t ∈ Ioo (-1) c, deriv φ t < 0)
    (hcrit : c = 1 ∨ deriv φ c = 0) {x : sphere (0 : E) 1} (hx : x ∈ Φ.unstableSet (-v))
    (hxv : x ≠ -v) :
    ∃ u : sphere (0 : (ℝ ∙ ((-v : sphere (0 : E) 1) : E))ᗮ) 1,
      (∀ t, latitude (-v) u (-sphereHeight v (Φ t x)) = Φ t x) ∧
        Tendsto (fun t ↦ Φ t x) atTop (𝓝 (latitude (-v) u (-c))) := by
  simpa only [sphereHeight_neg, Pi.neg_apply] using
    exists_forall_latitude_eq_flow_of_deriv_pos (neg_sphereHeight_comp hΦ) (neg_hsymm hsymm)
      (hφ.comp contDiff_neg) (c := -c) (neg_le_neg hc₁) (by linarith)
      (deriv_comp_neg_pos hderiv) (neg_hcrit hcrit) hx hxv

/-! ### The two caps of `h²` -/

/-- The northern band `0 < h < 1` of `h²` ends at the critical level `h = 0`, and `t ↦ t²` increases
on it. -/
private theorem deriv_sq_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < deriv (fun t : ℝ ↦ t ^ 2) t :=
  fun t ht ↦ by simpa using mul_pos two_pos ht.1

/-- The southern band `-1 < h < 0` of `h²` ends at the critical level `h = 0`, and `t ↦ t²`
decreases on it. -/
private theorem deriv_sq_neg : ∀ t ∈ Ioo (-1 : ℝ) 0, deriv (fun t : ℝ ↦ t ^ 2) t < 0 :=
  fun t ht ↦ by simpa using mul_neg_of_pos_of_neg two_pos ht.2

/-- **The descending set of the north pole of `h²` is the open northern hemisphere.** -/
theorem unstableSet_sq_comp_sphereHeight
    (hΦ : ∀ x, IsMIntegralCurve (fun t ↦ Φ t x)
      (-mgradient (𝓡 n) ((fun t : ℝ ↦ t ^ 2) ∘ sphereHeight v)))
    (hsymm : ∀ u : E, ⟪u, (v : E)⟫ = 0 →
      IsLocalRiemannianIsometry (𝓡 n) (𝓡 n) (ℝ ∙ u)ᗮ.reflection.unitSphereEquiv) :
    Φ.unstableSet v = sphereHeight v ⁻¹' Ioi 0 :=
  unstableSet_eq_preimage_sphereHeight_Ioi_of_deriv_pos hΦ hsymm (by fun_prop) (by norm_num)
    one_pos deriv_sq_pos (.inr (by simp))

/-- **The descending set of the south pole of `h²` is the open southern hemisphere.** -/
theorem unstableSet_neg_sq_comp_sphereHeight
    (hΦ : ∀ x, IsMIntegralCurve (fun t ↦ Φ t x)
      (-mgradient (𝓡 n) ((fun t : ℝ ↦ t ^ 2) ∘ sphereHeight v)))
    (hsymm : ∀ u : E, ⟪u, (v : E)⟫ = 0 →
      IsLocalRiemannianIsometry (𝓡 n) (𝓡 n) (ℝ ∙ u)ᗮ.reflection.unitSphereEquiv) :
    Φ.unstableSet (-v) = sphereHeight v ⁻¹' Iio 0 :=
  unstableSet_neg_eq_preimage_sphereHeight_Iio_of_deriv_neg hΦ hsymm (by fun_prop) (by norm_num)
    zero_le_one deriv_sq_neg (.inr (by simp))

/-- **The descending set of a point of the equator for `h²` is that point.** The equator is the
critical `(n - 1)`-sphere of `h²` of index `0`: every other point lies in the descending set of a
pole or is a rest point of the equator. -/
theorem unstableSet_sq_comp_sphereHeight_of_sphereHeight_eq_zero
    (hΦ : ∀ x, IsMIntegralCurve (fun t ↦ Φ t x)
      (-mgradient (𝓡 n) ((fun t : ℝ ↦ t ^ 2) ∘ sphereHeight v)))
    (hsymm : ∀ u : E, ⟪u, (v : E)⟫ = 0 →
      IsLocalRiemannianIsometry (𝓡 n) (𝓡 n) (ℝ ∙ u)ᗮ.reflection.unitSphereEquiv)
    {q : sphere (0 : E) 1} (hq : sphereHeight v q = 0) :
    Φ.unstableSet q = {q} := by
  have hfix := flow_apply_eq_of_sphereHeight_eq hΦ (by fun_prop) (c := 0) (.inr (.inr (by simp)))
  refine Subset.antisymm (fun x hx ↦ ?_) <| singleton_subset_iff.2 <|
    Flow.self_mem_unstableSet_iff.2 (hfix q hq)
  rcases lt_trichotomy (sphereHeight v x) 0 with h | h | h
  · -- A point of the open southern hemisphere comes from the south pole, not from `q`.
    have hs : x ∈ Φ.unstableSet (-v) := by
      rw [unstableSet_neg_sq_comp_sphereHeight hΦ hsymm]
      exact h
    have hne : -v ≠ q := fun h' ↦ by simp [← h'] at hq
    exact (disjoint_left.1 (Flow.disjoint_unstableSet hne) hs hx).elim
  · -- A point of the equator is a rest point.
    exact (tendsto_nhds_unique (Flow.mem_unstableSet.1 hx) (tendsto_const_nhds.congr fun t ↦
      (hfix x h t).symm)).symm
  · -- A point of the open northern hemisphere comes from the north pole, not from `q`.
    have hn : x ∈ Φ.unstableSet v := by
      rw [unstableSet_sq_comp_sphereHeight hΦ hsymm]
      exact h
    have hne : v ≠ q := fun h' ↦ by simp [← h'] at hq
    exact (disjoint_left.1 (Flow.disjoint_unstableSet hne) hn hx).elim

/-- **The compactified descending set of the north pole of `h²` is the closed northern
hemisphere.** -/
theorem closure_unstableSet_sq_comp_sphereHeight
    (hΦ : ∀ x, IsMIntegralCurve (fun t ↦ Φ t x)
      (-mgradient (𝓡 n) ((fun t : ℝ ↦ t ^ 2) ∘ sphereHeight v)))
    (hsymm : ∀ u : E, ⟪u, (v : E)⟫ = 0 →
      IsLocalRiemannianIsometry (𝓡 n) (𝓡 n) (ℝ ∙ u)ᗮ.reflection.unitSphereEquiv) :
    closure (Φ.unstableSet v) = sphereHeight v ⁻¹' Ici 0 :=
  closure_unstableSet_eq_preimage_sphereHeight_Ici_of_deriv_pos hΦ hsymm (by fun_prop)
    ⟨by norm_num, by norm_num⟩ deriv_sq_pos (by simp)

/-- **The compactified descending set of the south pole of `h²` is the closed southern
hemisphere.** -/
theorem closure_unstableSet_neg_sq_comp_sphereHeight
    (hΦ : ∀ x, IsMIntegralCurve (fun t ↦ Φ t x)
      (-mgradient (𝓡 n) ((fun t : ℝ ↦ t ^ 2) ∘ sphereHeight v)))
    (hsymm : ∀ u : E, ⟪u, (v : E)⟫ = 0 →
      IsLocalRiemannianIsometry (𝓡 n) (𝓡 n) (ℝ ∙ u)ᗮ.reflection.unitSphereEquiv) :
    closure (Φ.unstableSet (-v)) = sphereHeight v ⁻¹' Iic 0 :=
  closure_unstableSet_neg_eq_preimage_sphereHeight_Iic_of_deriv_neg hΦ hsymm (by fun_prop)
    ⟨by norm_num, by norm_num⟩ deriv_sq_neg (by simp)

end TauCeti
