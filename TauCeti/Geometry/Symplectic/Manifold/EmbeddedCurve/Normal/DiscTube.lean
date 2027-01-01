/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Area
public import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic.PositiveProjection
import TauCeti.Analysis.Complex.PowSubstitution
import TauCeti.Geometry.Manifold.MFDeriv.Basic
import TauCeti.Geometry.Symplectic.JHolomorphic.Disc.Normal.Embedding
import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Normal.Basic
import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic.Fibre

/-!
# Pseudoholomorphic normal discs around an embedded pseudoholomorphic curve

Let `C` be an embedded closed pseudoholomorphic curve
(`TauCeti.EmbeddedPseudoholomorphicCurve`) in a σ-compact Hausdorff almost complex four-manifold
`(X, J)`. Then, for every `m`, `C` has an open neighbourhood `U` with a `C^m` submersion
`p : U → C`, the identity on `C`, whose fibres are embedded pseudoholomorphic discs, the one over
each point of `C` being centred there and transverse to `C`
(`TauCeti.EmbeddedPseudoholomorphicCurve.exists_isOpen_foliation`).

This is the case of a curve in `TauCeti.SmoothEmbedding.exists_isOpen_foliation`: the smooth
embedding of `C` has `J`-invariant tangent planes. The neighbourhood is the tube of normal discs
(`TauCeti.SmoothEmbedding.IsNormalDiscTube`) of `C` for a metric on `X` for which `J` is orthogonal.

The projection `p` need not be pseudoholomorphic, so the projection to `C` of a pseudoholomorphic
curve in `U` need not be holomorphic. It is controlled as follows.

* The fibres of `p` are complex curves, so its vertical spaces are `J`-invariant, and `p` is
  pseudoholomorphic at the points of `C`. There `J` projects positively
  (`TauCeti.SmoothAlmostComplexStructure.ProjectsPositivelyAt`), and since every fibre is connected
  and meets `C`, it does so on all of `U`. Hence every pseudoholomorphic curve in `U` projects to
  `C` preserving the orientation wherever its projection has nonzero differential.
* The Beltrami norms of these projections are given by one continuous function on `U`
  (`TauCeti.SmoothAlmostComplexStructure.projectedBeltramiNorm`), which vanishes on `C`. So they are
  small near `C`
  (`TauCeti.EmbeddedPseudoholomorphicCurve.exists_isOpen_forall_projectedBeltramiNorm_lt`).
* In particular, for each `m ≥ 1`, the projections of the curves in some neighbourhood of `C` have
  dilatation at most a constant `K` with `K p_m (1 - 1/m) < 2`, for `p_m = 2 + 2/m`
  (`TauCeti.EmbeddedPseudoholomorphicCurve.exists_isOpen_forall_pointwiseDilatation_le`).
  This is the margin which keeps the derivatives of branches of degree `m` over `C` in `L^(p_m)`.

## Main results

* `TauCeti.EmbeddedPseudoholomorphicCurve.exists_isOpen_foliation`: the foliation of a neighbourhood
  of the curve by transverse embedded pseudoholomorphic discs, along which `J` projects positively.
* `TauCeti.EmbeddedPseudoholomorphicCurve.exists_isOpen_forall_projectedBeltramiNorm_lt`: the
  projected Beltrami norm is small near the curve.
* `TauCeti.EmbeddedPseudoholomorphicCurve.exists_isOpen_forall_pointwiseDilatation_le`:
  the margin between the dilatation of the projections and the branch exponent.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918.
* C. H. Taubes, *GR = SW: counting curves and connections*, J. Differential Geom. 52 (1999),
  453–609.
-/

public section

open Metric Module Set Topology
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti.EmbeddedPseudoholomorphicCurve

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  {J : SmoothAlmostComplexStructure I X}

/-- **A neighbourhood of an embedded pseudoholomorphic curve is foliated by transverse
pseudoholomorphic discs, along which it projects positively.** Let `C` be an embedded closed
pseudoholomorphic curve in a σ-compact Hausdorff almost complex four-manifold `X`, and let `m : ℕ`.
There are an open neighbourhood `U` of `C`, a map `p : X → C` with `p (C z) = z`, which on `U` is
`C^m` with surjective differentials and along which `J` projects positively, a radius `R > 0` and
maps `D z : ℂ → X`, one for each point `z` of `C`, such that on the disc of radius `R`

* `D z` is a pseudoholomorphic immersion and a topological embedding, with `D z 0 = C z`,
  transverse to `C` at `C z`;
* the image of `D z` is the fibre of `p` over `z` in `U`.

The parametrizations `D z` are not asserted to depend continuously on `z`. -/
theorem exists_isOpen_foliation [SigmaCompactSpace X] (C : EmbeddedPseudoholomorphicCurve J)
    (hE : finrank ℝ E = 4) (m : ℕ) :
    ∃ U : Set X, IsOpen U ∧ range C.toSmoothEmbedding ⊆ U ∧ ∃ p : X → C.carrier,
      ContMDiffOn I 𝓘(ℝ, ℂ) m p U ∧
      (∀ y ∈ U, Function.Surjective (mfderiv I 𝓘(ℝ, ℂ) p y)) ∧
      (∀ z, p (C.toSmoothEmbedding z) = z) ∧ (∀ y ∈ U, J.ProjectsPositivelyAt p y) ∧
      ∃ R > 0, ∃ D : C.carrier → ℂ → X,
        (∀ z, D z 0 = C.toSmoothEmbedding z) ∧
        (∀ z, IsEmbedding ((ball (0 : ℂ) R).domRestrict (D z))) ∧
        (∀ z, ∀ a ∈ ball (0 : ℂ) R, Function.Injective (mfderiv 𝓘(ℝ, ℂ) I (D z) a)) ∧
        (∀ z, ∀ a ∈ ball (0 : ℂ) R, IsPseudoholomorphicAt
          (SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ) J (D z) a) ∧
        (∀ z (u : TangentSpace 𝓘(ℝ, ℂ) z) (a : ℂ),
          (mfderiv 𝓘(ℝ, ℂ) I C.toSmoothEmbedding z u : E) = mfderiv 𝓘(ℝ, ℂ) I (D z) 0 a →
            a = 0) ∧
        ∀ z, D z '' ball 0 R = U ∩ p ⁻¹' {z} := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ C.carrier := IsManifold.restrictScalars ℝ C.isManifold
  -- The projection is used below through its continuous differential, so take it at least `C¹`.
  obtain ⟨U, hU, hCU, p, hpm, hs, R, hR, D, hD0, hDe, hDi, hDh, hDt, hDU⟩ :=
    C.toSmoothEmbedding.exists_isOpen_foliation J (by simp)
      (C.mapsTo_tangentRange_toSmoothEmbedding (by simp)) (by simp [hE]) (m + 1)
  have hp : ContMDiffOn I 𝓘(ℝ, ℂ) 1 p U := hpm.of_le (by simp)
  have hpD (z) {a : ℂ} (ha : a ∈ ball 0 R) : p (D z a) = z :=
    ((hDU z).subset (mem_image_of_mem _ ha)).2
  have hpC (z) : p (C.toSmoothEmbedding z) = z := hD0 z ▸ hpD z (mem_ball_self hR)
  have hpd {y} (hy : y ∈ U) : MDifferentiableAt I 𝓘(ℝ, ℂ) p y :=
    (hp.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt one_ne_zero
  -- The vertical spaces are the tangent spaces of the discs.
  have hJ : ∀ y ∈ U, ∀ v, mfderiv I 𝓘(ℝ, ℂ) p y v = 0 → mfderiv I 𝓘(ℝ, ℂ) p y (J y v) = 0 := by
    intro y hy v hv
    obtain ⟨z, a, ha, rfl⟩ : ∃ z, y ∈ D z '' ball 0 R := ⟨p y, (hDU (p y)).superset ⟨hy, rfl⟩⟩
    refine (hDh _ a ha).mfderiv_apply_eq_zero_of_eventuallyEq_const (hDi _ a ha) (hs _ hy) ?_
      (by simp [hE]) hv
    filter_upwards [isOpen_ball.mem_nhds ha] with b hb
    exact (hpD _ hb).trans (hpD _ ha).symm
  refine ⟨U, hU, hCU, p, hpm.of_le (by simp), hs, hpC, fun y hy ↦ ?_, R, hR, D, hD0, hDe, hDi, hDh, hDt,
    hDU⟩
  -- `J` projects positively at the centre of the disc through `y`, and so on the whole disc.
  have hcentre : C.toSmoothEmbedding (p y) ∈ U := hCU (mem_range_self _)
  have hF : IsPreconnected (U ∩ p ⁻¹' {p y}) := hDU (p y) ▸
    (convex_ball (0 : ℂ) R).isPreconnected.image _
      (continuousOn_iff_continuous_domRestrict.2 (hDe (p y)).continuous)
  have hhol := (C.isPseudoholomorphic_toSmoothEmbedding.isPseudoholomorphicAt
    (p y)).of_comp_eventuallyEq_id (hpd hcentre) (.of_forall hpC) (hJ _ hcentre)
  exact hhol.projectsPositivelyAt.of_isPreconnected hF hU inter_subset_left hp hs hJ
    ⟨hcentre, hpC _⟩ y ⟨hy, rfl⟩

/-- **Near the curve the projection distorts pseudoholomorphic curves little.** Let `p : X → C` be a
map which is `C¹` on an open neighbourhood `U` of `C`, with `p (C z) = z`, along which `J` projects
positively, such as that of `TauCeti.EmbeddedPseudoholomorphicCurve.exists_isOpen_foliation`. For
every `ε > 0` there is a smaller open neighbourhood of `C` on which the projected Beltrami norm of
`J` is less than `ε`. -/
theorem exists_isOpen_forall_projectedBeltramiNorm_lt (C : EmbeddedPseudoholomorphicCurve J)
    {U : Set X} (hU : IsOpen U) (hCU : range C.toSmoothEmbedding ⊆ U) {p : X → C.carrier}
    (hp : ContMDiffOn I 𝓘(ℝ, ℂ) 1 p U)
    (hpC : ∀ z, p (C.toSmoothEmbedding z) = z) (hpos : ∀ y ∈ U, J.ProjectsPositivelyAt p y)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ V : Set X, IsOpen V ∧ range C.toSmoothEmbedding ⊆ V ∧ V ⊆ U ∧
      ∀ y ∈ V, J.projectedBeltramiNorm p y < ε := by
  refine ⟨interior (U ∩ {y | J.projectedBeltramiNorm p y < ε}), isOpen_interior, ?_,
    interior_subset.trans inter_subset_left, fun y hy ↦ (interior_subset hy).2⟩
  rintro _ ⟨z, rfl⟩
  have hz : C.toSmoothEmbedding z ∈ U := hCU (mem_range_self z)
  have hpz := hp.contMDiffAt (hU.mem_nhds hz)
  have hCz := C.isPseudoholomorphic_toSmoothEmbedding.isPseudoholomorphicAt z
  have hpd := hpz.mdifferentiableAt one_ne_zero
  have hhol := hCz.of_comp_eventuallyEq_id hpd (.of_forall hpC)
    fun _ ↦ (hpos _ hz).mfderiv_apply_eq_zero
  exact mem_interior_iff_mem_nhds.2 (Filter.inter_mem (hU.mem_nhds hz)
    (hhol.eventually_projectedBeltramiNorm_lt hpz
      (hpd.surjective_mfderiv_of_eventuallyEq_id hCz.mdifferentiableAt (.of_forall hpC))
      (Filter.mem_of_superset (hU.mem_nhds hz) fun x hx _ ↦ (hpos x hx).mfderiv_apply_eq_zero) hε))

/-- **The margin between distortion and branch exponent near the curve.** Let `p : X → C` be a map
which is `C¹` on an open neighbourhood `U` of `C`, with `p (C z) = z`, along which `J` projects
positively, such as that of `TauCeti.EmbeddedPseudoholomorphicCurve.exists_isOpen_foliation`. For
each `m ≥ 1` there are a smaller open neighbourhood `V` of `C` and a constant `K ≥ 1` with
`K p_m (1 - 1/m) < 2`, where `p_m = 2 + 2/m`, such that at each point which a pseudoholomorphic
curve maps into `V` its projection to `C` has dilatation at most `K`, and preserves the orientation
if its differential there is nonzero. -/
theorem exists_isOpen_forall_pointwiseDilatation_le
    (C : EmbeddedPseudoholomorphicCurve J) {U : Set X} (hU : IsOpen U)
    (hCU : range C.toSmoothEmbedding ⊆ U) {p : X → C.carrier} (hp : ContMDiffOn I 𝓘(ℝ, ℂ) 1 p U)
    (hpC : ∀ z, p (C.toSmoothEmbedding z) = z) (hpos : ∀ y ∈ U, J.ProjectsPositivelyAt p y)
    {m : ℕ} (hm : m ≠ 0) :
    ∃ V : Set X, IsOpen V ∧ range C.toSmoothEmbedding ⊆ V ∧ V ⊆ U ∧
      ∃ K : ℝ, 1 ≤ K ∧ K * ((2 + 2 / (m : ℝ)) * (1 - (m : ℝ)⁻¹)) < 2 ∧
        ∀ {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S] {u : S → X}
          {s : S},
          IsPseudoholomorphicAt (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J u s →
          u s ∈ V →
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (p ∘ u) s ≠ 0 →
            (complexManifoldOrientation ℂ S).IsOrientationPreservingAt
              (complexManifoldOrientation ℂ C.carrier) (p ∘ u) s) ∧
          (p ∘ u).pointwiseDilatation s ≤ K := by
  obtain ⟨k, hk₀, hk, hK, hmargin⟩ := exists_pos_lt_one_one_add_div_one_sub_mul_lt_two hm
  obtain ⟨V, hV, hCV, hVU, hVk⟩ :=
    C.exists_isOpen_forall_projectedBeltramiNorm_lt hU hCU hp hpC hpos hk₀
  refine ⟨V, hV, hCV, hVU, _, hK, hmargin, fun {S} _ _ _ {u s} hu huV ↦ ?_⟩
  have hpd := (hp.contMDiffAt (hU.mem_nhds (hVU huV))).mdifferentiableAt one_ne_zero
  exact ⟨hu.isOrientationPreservingAt_comp hpd (hpos _ (hVU huV)),
    hu.pointwiseDilatation_comp_le hpd (hpos _ (hVU huV)) hk (hVk _ huV).le⟩

end TauCeti.EmbeddedPseudoholomorphicCurve
