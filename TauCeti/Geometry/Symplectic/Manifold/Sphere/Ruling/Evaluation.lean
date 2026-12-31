/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Setoid.Partition
public import TauCeti.Geometry.Symplectic.Manifold.Sphere.Ruling.Moduli
public import TauCeti.Geometry.Manifold.Instances.OnePoint.FubiniStudy
import TauCeti.Geometry.Manifold.Instances.OnePoint.BiholomorphismGroup
import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Positivity
import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Regularity
import TauCeti.Geometry.Symplectic.Manifold.Sphere.Ruling.Compactness
import TauCeti.Geometry.Symplectic.Manifold.Sphere.Ruling.Regularity

/-!
# The evaluation map of the ruling classes of `S² × S²`

Let `S² = OnePoint ℂ` be the Riemann sphere, let `J` be an almost complex structure on `S² × S²` and
let `m n = 0`, for instance `(m, n) = (1, 0)` or `(0, 1)`, the bidegrees of the ruling classes
`A = [S² × pt]` and `B = [pt × S²]`. This file studies the evaluation map `[u, z] ↦ u z` on the
one-marked moduli space `TauCeti.bidegreeMarkedSphereModuli J m n` near its embedded spheres.

**Openness.** If `u` is embedded, the evaluation maps the neighbourhoods of `[u, z]` in the moduli
space onto the neighbourhoods of `u z`
(`TauCeti.map_eval_nhdsWithin_bidegreeMarkedSphereModuli_eq`), for every `J`: the class of `u` has
square zero, so `u` is regular and the points near `u z` lie on `J`-holomorphic spheres near `u`
(`TauCeti.SmoothEmbedding.`
`map_apply_nhdsWithin_setOf_isPseudoholomorphic_eq_of_intersectionForm_nonneg`). These have the same
bidegree as `u`.

**Injectivity.** Two spheres of the class have intersection number zero, so by positivity of
intersections two embedded ones are equal or disjoint
(`TauCeti.range_eq_range_of_mk_mem_bidegreeMarkedSphereModuli`), and an embedded sphere is
determined, up to reparametrization, by any of its points
(`TauCeti.mk_eq_mk_of_mk_mem_bidegreeMarkedSphereModuli`).

**Rulings.** Suppose that all spheres of the moduli space are embedded. Then the evaluation is an
open embedding of the moduli space in `S² × S²`. If moreover `J` is tamed by an equal-area split
form, `m + n = 1` and the moduli space is not empty, then its image is also closed, since the moduli
space is compact (`TauCeti.isCompact_bidegreeMarkedSphereModuli`), so the evaluation is a
homeomorphism and the spheres of the class partition `S² × S²`. That the spheres of a ruling class
are embedded, which follows from the adjunction inequality for singular curves, and that they exist
are hypotheses here, neither of which is proved in this file. Both hold for the product structure,
whose spheres are the horizontal or the vertical leaves
(`TauCeti.bidegreeMarkedSphereModuliOneZeroHomeomorph`).

## Main results

* `TauCeti.map_eval_nhdsWithin_bidegreeMarkedSphereModuli_eq`: the evaluation map is open at the
  embedded spheres.
* `TauCeti.range_eq_range_of_mk_mem_bidegreeMarkedSphereModuli`,
  `TauCeti.mk_eq_mk_of_mk_mem_bidegreeMarkedSphereModuli`: embedded spheres of the class which meet
  are equal.
* `TauCeti.isOpenEmbedding_domRestrict_eval_bidegreeMarkedSphereModuli`: if all spheres of the class
  are embedded, the evaluation map is an open embedding.
* `TauCeti.isHomeomorph_domRestrict_eval_bidegreeMarkedSphereModuli`,
  `TauCeti.exists_mk_mem_bidegreeMarkedSphereModuli_apply_eq`,
  `TauCeti.isPartition_setOf_range_mk_mem_bidegreeMarkedSphereModuli`: if moreover `J` is tame and
  the class is a ruling class with at least one sphere, the evaluation map is a homeomorphism and
  the spheres partition `S² × S²`.

## References

* M. Gromov, *Pseudo holomorphic curves in symplectic manifolds*, Inventiones Mathematicae 82
  (1985), 307–347, §2.4 (the rulings of `S² × S²`).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 9.4.
-/

public section

noncomputable section

open Filter Function Module Set Topology TauCeti.SmoothAlmostComplexStructure
open scoped Manifold ContDiff MatrixGroups Topology TauCeti.ComplexManifold
  TauCeti.DiffeomorphWeakWhitney

namespace TauCeti

attribute [local instance] Complex.finrank_real_complex_fact

attribute [local instance low] chartedSpaceProd

/-- `S² × S²` with its product charts, read with values in the normed space `ℂ × ℂ` as embedded
pseudoholomorphic curves require. -/
local instance instIsManifoldProdRulingEvaluation :
    IsManifold (H := ℂ × ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ (OnePoint ℂ × OnePoint ℂ) :=
  IsManifold.prod (OnePoint ℂ) (OnePoint ℂ)

/-- The product model of `ℂ × ℂ`, read with values in the normed space `ℂ × ℂ`, has no boundary. -/
local instance instBoundarylessProdRulingEvaluation :
    ModelWithCorners.Boundaryless (H := ℂ × ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) :=
  ModelWithCorners.range_eq_univ_prod _ _

variable {J : SmoothAlmostComplexStructure (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ)}
  {m n : ℤ} {u v : NonconstantMap (OnePoint ℂ) (OnePoint ℂ × OnePoint ℂ)} {z w : OnePoint ℂ}

/-! ### The evaluation map near an embedded sphere -/

/-- **The one-marked evaluation map is open at the embedded spheres.** Let `[u, z]` be a point of
the moduli space of `J`-holomorphic spheres of bidegree `(m, n)` in `S² × S²` with `m n = 0`, for
any almost complex structure `J`, and let `u` be a smooth embedding. Then the evaluation
`[v, w] ↦ v w` maps the neighbourhoods of `[u, z]` in the moduli space onto the neighbourhoods of
`u z`. -/
theorem map_eval_nhdsWithin_bidegreeMarkedSphereModuli_eq (hmn : m * n = 0)
    (hu : Quotient.mk _ (u, z) ∈ bidegreeMarkedSphereModuli J m n)
    (hemb : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ u) :
    map MarkedUnparametrizedMap.eval
      (𝓝[bidegreeMarkedSphereModuli J m n] (Quotient.mk _ (u, z))) = 𝓝 (u z) := by
  refine le_antisymm ((MarkedUnparametrizedMap.continuous_eval.tendsto' _ _
    (MarkedUnparametrizedMap.eval_mk u z)).mono_left nhdsWithin_le_nhds) ?_
  obtain ⟨hsm, hhol, hm, hn⟩ := mk_mem_bidegreeMarkedSphereModuli_iff.1 hu
  let f : SmoothEmbedding 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ (OnePoint ℂ)
      (OnePoint ℂ × OnePoint ℂ) := ⟨⟨u, hsm⟩, hemb⟩
  have h0 := f.intersectionForm_homologyClass_self_eq_zero_of_degree_mul_eq_zero hhol
    ((congrArg₂ _ hm hn).trans hmn)
    ((J.orientation finrank_real_complex_prod).toHomologicalOrientation finrank_real_complex_prod)
  have h := f.map_apply_nhdsWithin_setOf_isPseudoholomorphic_eq_of_intersectionForm_nonneg hhol
    finrank_real_complex_prod RiemannSurface.genus_onePoint_complex h0.ge z
  refine h.symm.trans_le fun Q hQ ↦ ?_
  -- The maps near `u` are nonconstant of bidegree `(m, n)`, so those which are smooth and
  -- `J`-holomorphic represent points of the moduli space near `[u, z]`.
  obtain ⟨O, hO, hOQ⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hQ
  have hc : Continuous fun v : NonconstantMap (OnePoint ℂ) (OnePoint ℂ × OnePoint ℂ) ↦
      (Quotient.mk _ (v, z) :
        MarkedUnparametrizedMap PSL(2, ℂ) (OnePoint ℂ) (OnePoint ℂ × OnePoint ℂ)) :=
    continuous_quotient_mk'.comp (.prodMk_left z)
  rw [mem_map]
  filter_upwards [mem_nhdsWithin_of_mem_nhds
    (NonconstantMap.isOpenEmbedding_toContinuousMap.image_mem_nhds.2
      (inter_mem (hc.tendsto u hO) (eventually_mk_mem_bidegreeMarkedSphereModuli hu))),
    self_mem_nhdsWithin]
  rintro _ ⟨v, ⟨hvO, hvm⟩, rfl⟩ ⟨hvs, hvh⟩
  have hvQ := hOQ ⟨hvO, hvm hvs hvh⟩
  rwa [mem_preimage, MarkedUnparametrizedMap.eval_mk] at hvQ

/-! ### Embedded spheres of one class are equal or disjoint -/

/-- **Embedded spheres of a ruling class are equal or disjoint.** For any almost complex structure
`J` on `S² × S²` and `m n = 0`, two embedded `J`-holomorphic spheres of bidegree `(m, n)` which meet
have the same image: their intersection number is zero, and intersections are positive. -/
theorem range_eq_range_of_mk_mem_bidegreeMarkedSphereModuli (hmn : m * n = 0)
    (hu : Quotient.mk _ (u, z) ∈ bidegreeMarkedSphereModuli J m n)
    (hv : Quotient.mk _ (v, w) ∈ bidegreeMarkedSphereModuli J m n)
    (hue : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ u)
    (hve : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ v)
    (hne : (range u ∩ range v).Nonempty) : range u = range v := by
  obtain ⟨hus, huh, hum, hun⟩ := mk_mem_bidegreeMarkedSphereModuli_iff.1 hu
  obtain ⟨hvs, hvh, hvm, hvn⟩ := mk_mem_bidegreeMarkedSphereModuli_iff.1 hv
  let C := EmbeddedPseudoholomorphicCurve.ofSmoothEmbedding ⟨⟨u, hus⟩, hue⟩ huh
  let D := EmbeddedPseudoholomorphicCurve.ofSmoothEmbedding ⟨⟨v, hvs⟩, hve⟩ hvh
  by_contra hCD
  refine not_disjoint_iff_nonempty_inter.2 hne
    (C.disjoint_range_of_intersectionForm_homologyClass_eq_zero_of_range_ne
      ((J.orientation finrank_real_complex_prod).toHomologicalOrientation finrank_real_complex_prod)
      finrank_real_complex_prod D hCD ?_)
  have hCu : C.toContinuousMap = u.toContinuousMap :=
    ContinuousMap.ext fun x ↦ congrFun C.coe_toContinuousMap x
  have hDv : D.toContinuousMap = v.toContinuousMap :=
    ContinuousMap.ext fun x ↦ congrFun D.coe_toContinuousMap x
  rw [EmbeddedPseudoholomorphicCurve.homologyClass_def,
    EmbeddedPseudoholomorphicCurve.homologyClass_def, hCu, hDv]
  rcases mul_eq_zero.1 hmn with h | h
  · exact ContMDiff.intersectionForm_mapFundamentalClass_eq_zero_of_degree_fst_eq_zero
      (u := u.toContinuousMap) (v := v.toContinuousMap) (hus.of_le (by simp))
      (hvs.of_le (by simp)) (hum.trans h) (hvm.trans h) _
  · exact ContMDiff.intersectionForm_mapFundamentalClass_eq_zero_of_degree_snd_eq_zero
      (u := u.toContinuousMap) (v := v.toContinuousMap) (hus.of_le (by simp))
      (hvs.of_le (by simp)) (hun.trans h) (hvn.trans h) _

/-- **An embedded sphere of a ruling class is determined by a point on it.** For any almost complex
structure `J` on `S² × S²` and `m n = 0`, two embedded `J`-holomorphic marked spheres of bidegree
`(m, n)` with the same value at the marked points are Möbius reparametrizations of each other, as
marked spheres. -/
theorem mk_eq_mk_of_mk_mem_bidegreeMarkedSphereModuli (hmn : m * n = 0)
    (hu : Quotient.mk _ (u, z) ∈ bidegreeMarkedSphereModuli J m n)
    (hv : Quotient.mk _ (v, w) ∈ bidegreeMarkedSphereModuli J m n)
    (hue : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ u)
    (hve : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ v)
    (huv : u z = v w) :
    (Quotient.mk _ (u, z) :
      MarkedUnparametrizedMap PSL(2, ℂ) (OnePoint ℂ) (OnePoint ℂ × OnePoint ℂ)) =
        Quotient.mk _ (v, w) := by
  have hr := range_eq_range_of_mk_mem_bidegreeMarkedSphereModuli hmn hu hv hue hve
    ⟨u z, mem_range_self z, huv ▸ mem_range_self w⟩
  obtain ⟨hus, huh, -⟩ := mk_mem_bidegreeMarkedSphereModuli_iff.1 hu
  obtain ⟨hvs, hvh, -⟩ := mk_mem_bidegreeMarkedSphereModuli_iff.1 hv
  let C := EmbeddedPseudoholomorphicCurve.ofSmoothEmbedding ⟨⟨u, hus⟩, hue⟩ huh
  let D := EmbeddedPseudoholomorphicCurve.ofSmoothEmbedding ⟨⟨v, hvs⟩, hve⟩ hvh
  -- The reparametrization between the two curves is a biholomorphism of the Riemann sphere.
  let g := (OnePoint.pslContinuousMulEquivDiffeomorph (n := ω) (by simp)).symm (C.reparam D hr)
  have hg (x : OnePoint ℂ) : v (g • x) = u x :=
    (congrArg v (OnePoint.pslContinuousMulEquivDiffeomorph_symm_smul _ _ x)).trans
      (C.toFun_reparam D hr x)
  refine (Quotient.sound (MulAction.orbitRel_apply.2
    ⟨g, Prod.ext (NonconstantMap.ext fun x ↦ ?_) ?_⟩)).symm
  · exact (NonconstantMap.smul_apply g u x).trans (by rw [← hg, smul_inv_smul])
  · exact hve.isEmbedding.injective ((hg z).trans huv)

/-! ### Rulings by embedded spheres -/

variable (hmn : m * n = 0) (hemb : ∀ (u : NonconstantMap (OnePoint ℂ) (OnePoint ℂ × OnePoint ℂ))
  (z : OnePoint ℂ), Quotient.mk _ (u, z) ∈ bidegreeMarkedSphereModuli J m n →
    Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ u)

include hmn hemb in
/-- **The evaluation map of a class of embedded spheres is an open embedding.** Let `J` be any
almost complex structure on `S² × S²` and `m n = 0`. If all `J`-holomorphic spheres of bidegree
`(m, n)` are embedded, then the one-marked evaluation map is a homeomorphism from their moduli space
onto an open subset of `S² × S²`. -/
theorem isOpenEmbedding_domRestrict_eval_bidegreeMarkedSphereModuli :
    IsOpenEmbedding
      ((bidegreeMarkedSphereModuli J m n).domRestrict MarkedUnparametrizedMap.eval) := by
  refine .of_continuous_injective_isOpenMap
    (MarkedUnparametrizedMap.continuous_eval.comp continuous_subtypeVal) ?_
    (isOpenMap_iff_nhds_le.2 ?_)
  · refine injOn_iff_injective.1 fun x hx y hy hxy ↦ ?_
    induction x using Quotient.inductionOn with | h x =>
    induction y using Quotient.inductionOn with | h y =>
    exact mk_eq_mk_of_mk_mem_bidegreeMarkedSphereModuli hmn hx hy (hemb _ _ hx) (hemb _ _ hy)
      ((MarkedUnparametrizedMap.eval_mk x.1 x.2).symm.trans
        (hxy.trans (MarkedUnparametrizedMap.eval_mk y.1 y.2)))
  · rintro ⟨x, hx⟩
    induction x using Quotient.inductionOn with | h x =>
    rw [domRestrict_eq, ← map_map, map_nhds_subtypeVal,
      map_eval_nhdsWithin_bidegreeMarkedSphereModuli_eq hmn hx (hemb _ _ hx),
      ← MarkedUnparametrizedMap.eval_mk (G := PSL(2, ℂ)) x.1 x.2]
    exact le_rfl

variable {a : ℝ} (hJ : ((a • OnePoint.fubiniStudyForm).prod (a • OnePoint.fubiniStudyForm)).Tames J)
  (hadd : m + n = 1) (hne : (bidegreeMarkedSphereModuli J m n).Nonempty)

include hmn hemb hJ hadd hne

/-- **The evaluation map of a ruling class is a homeomorphism.** Let `J` be an almost complex
structure on `S² × S²` tamed by the split form `pr₁^*(a • ω_FS) + pr₂^*(a • ω_FS)`, and let `(m, n)`
be `(1, 0)` or `(0, 1)`, written as `m n = 0` and `m + n = 1`. If there is a `J`-holomorphic sphere
of bidegree `(m, n)` and all of them are embedded, then the one-marked evaluation map is a
homeomorphism from their moduli space onto `S² × S²`: exactly one marked sphere passes through each
point, and it depends continuously on the point. -/
theorem isHomeomorph_domRestrict_eval_bidegreeMarkedSphereModuli :
    IsHomeomorph ((bidegreeMarkedSphereModuli J m n).domRestrict MarkedUnparametrizedMap.eval) := by
  have ho := isOpenEmbedding_domRestrict_eval_bidegreeMarkedSphereModuli hmn hemb
  have := isCompact_iff_compactSpace.1 (isCompact_bidegreeMarkedSphereModuli hJ hadd)
  have := hne.to_subtype
  exact isHomeomorph_iff_isEmbedding_surjective.2 ⟨ho.isEmbedding, range_eq_univ.1 <|
    IsClopen.eq_univ ⟨(isCompact_range ho.continuous).isClosed, ho.isOpen_range⟩
      (range_nonempty _)⟩

/-- **A sphere of a ruling class passes through every point.** Let `J` be an almost complex
structure on `S² × S²` tamed by the split form `pr₁^*(a • ω_FS) + pr₂^*(a • ω_FS)`, and let `(m, n)`
be `(1, 0)` or `(0, 1)`. If there is a `J`-holomorphic sphere of bidegree `(m, n)` and all of them
are embedded, then every point of `S² × S²` is the value of one of them at its marked point. -/
theorem exists_mk_mem_bidegreeMarkedSphereModuli_apply_eq (x : OnePoint ℂ × OnePoint ℂ) :
    ∃ (u : NonconstantMap (OnePoint ℂ) (OnePoint ℂ × OnePoint ℂ)) (z : OnePoint ℂ),
      Quotient.mk _ (u, z) ∈ bidegreeMarkedSphereModuli J m n ∧ u z = x := by
  obtain ⟨⟨y, hy⟩, hyx⟩ :=
    (isHomeomorph_domRestrict_eval_bidegreeMarkedSphereModuli hmn hemb hJ hadd hne).surjective x
  induction y using Quotient.inductionOn with | h y =>
  exact ⟨y.1, y.2, hy, (MarkedUnparametrizedMap.eval_mk y.1 y.2).symm.trans hyx⟩

/-- **The spheres of a ruling class partition `S² × S²`.** Let `J` be an almost complex structure on
`S² × S²` tamed by the split form `pr₁^*(a • ω_FS) + pr₂^*(a • ω_FS)`, and let `(m, n)` be `(1, 0)`
or `(0, 1)`. If there is a `J`-holomorphic sphere of bidegree `(m, n)` and all of them are embedded,
then through each point of `S² × S²` passes the image of exactly one of them. -/
theorem isPartition_setOf_range_mk_mem_bidegreeMarkedSphereModuli :
    Setoid.IsPartition {L : Set (OnePoint ℂ × OnePoint ℂ) |
      ∃ (u : NonconstantMap (OnePoint ℂ) (OnePoint ℂ × OnePoint ℂ)) (z : OnePoint ℂ),
        Quotient.mk _ (u, z) ∈ bidegreeMarkedSphereModuli J m n ∧ range u = L} := by
  refine ⟨fun ⟨u, _, _, h⟩ ↦ (range_nonempty u).ne_empty h, fun p ↦ ?_⟩
  obtain ⟨u, z, hx, hzp⟩ := exists_mk_mem_bidegreeMarkedSphereModuli_apply_eq hmn hemb hJ hadd hne p
  have hp : p ∈ range u := ⟨z, hzp⟩
  refine ⟨range u, ⟨⟨u, z, hx, rfl⟩, hp⟩, ?_⟩
  rintro _ ⟨⟨v, w, hv, rfl⟩, hpv⟩
  exact range_eq_range_of_mk_mem_bidegreeMarkedSphereModuli hmn hv hx (hemb _ _ hv) (hemb _ _ hx)
    ⟨p, hpv, hp⟩

end TauCeti
