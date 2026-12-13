/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ComplexAnalyticSpace.Manifold
public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Node.VanishingIdeal
public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.StalkPullback
import TauCeti.Geometry.Manifold.ContMDiff.Subtype

/-!
# The node chart `xy = s(b)` as a complex analytic space

Let `U` be an open subset of a finite-dimensional complex vector space `E`, the base, and let
`s : U → ℂ` be holomorphic. The node chart is the hypersurface
`N_s = {(b, x, y) ∈ U × ℂ × ℂ | xy = s(b)}`, the local model of a nodal family near a node with
smoothing parameter `s`. This file makes it a complex analytic space: the closed analytic subspace
of the open set `U × ℂ × ℂ` of `E × ℂ × ℂ` cut out by the principal ideal `(xy - s(b))`. No
condition is imposed on `s`: it may vanish identically (a permanent node) or to higher order, as
in `xy = b²`, where the total space is singular.

## Main definitions

* `TauCeti.holomorphicStructureSheaf.nodeChartAmbient U`: the open set `U × ℂ × ℂ`.
* `TauCeti.holomorphicStructureSheaf.nodeChartEquation hs`: the holomorphic function
  `xy - s(b)` on it, and `TauCeti.holomorphicStructureSheaf.nodeChartIdeal hs` the ideal it
  generates.
* `TauCeti.ComplexAnalyticSpace.nodeChart hs`: the node chart `N_s` as a complex analytic space.
* `TauCeti.ComplexAnalyticSpace.nodeChartProjection hs`: its projection `(b, x, y) ↦ b` to the
  base `U`, as a morphism of complex analytic spaces; the base is the closed analytic subspace of
  `U` cut out by the zero ideal.
* `TauCeti.ComplexAnalyticSpace.nodeChartStalkEquiv hs p`: the stalk of `N_s` at a point `p` is
  the local ring `𝒪_{E × ℂ × ℂ, p} ⧸ (xy - s(b))` of the hypersurface, for the local equation
  `TauCeti.holomorphicStructureSheaf.smoothingEquation` studied in `Node.VanishingIdeal`,
  `Node.Flat` and `OffNodeChart`.

## Main results

* `TauCeti.holomorphicStructureSheaf.mem_zeroLocus_nodeChartIdeal_iff`: the points of `N_s` are
  the points `(b, x, y)` with `xy = s(b)`.
* `TauCeti.ComplexAnalyticSpace.nodeChartProjection_base_apply`: the projection is `(b, x, y) ↦ b`
  on points.
* `TauCeti.ComplexAnalyticSpace.isReduced_stalk_nodeChart`: every stalk of `N_s` is reduced. This
  is the radicality of `(xy - s(b))`
  (`TauCeti.holomorphicStructureSheaf.isRadical_span_smoothingEquation`) read on the analytic
  space, so the node chart is a reduced complex analytic space for every holomorphic `s`, with no
  reducedness assumption on the family.

The stalk comparison pulls germs back along the inclusion of the open set `U × ℂ × ℂ`, which is
a ring isomorphism on stalks (`TauCeti.holomorphicStructureSheaf.stalkPrecompSubtypeValEquiv`), and
identifies the germ of `xy - s(b)` with the local equation through the function germs they
represent.

## References

* J. W. Robbin and D. A. Salamon, *A construction of the Deligne–Mumford orbifold*,
  J. Eur. Math. Soc. **8** (2006), 611–699, for the local models `xy = a` of nodal families.
* Gerd Fischer, *Complex Analytic Geometry*, Lecture Notes in Mathematics 538, Springer, 1976,
  Chapter 0 (closed subspaces of complex spaces).
-/

public noncomputable section

universe u

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry Filter Topology
open scoped Manifold ContDiff

namespace TauCeti.holomorphicStructureSheaf

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Opens E}

/-- The open subset `U × ℂ × ℂ` of `E × ℂ × ℂ` lying over an open subset `U` of the base `E`: the
preimage of `U` under the first projection. -/
def nodeChartAmbient (U : Opens E) : Opens (E × ℂ × ℂ) :=
  Opens.comap ContinuousMap.fst U

omit [NormedSpace ℂ E] in
/-- A point `(b, x, y)` lies in `U × ℂ × ℂ` exactly when `b ∈ U`. -/
@[simp]
theorem mem_nodeChartAmbient {p : E × ℂ × ℂ} : p ∈ nodeChartAmbient U ↔ p.1 ∈ U :=
  Iff.rfl

/-- The base point `b` of a point `(b, x, y)` of `U × ℂ × ℂ`.

The body is exposed so that the underlying point of `nodeChartAmbient.base p` is definitionally
the first coordinate of `p`, as the type of the local equation `smoothingEquation` at `p`
requires. -/
@[expose] def nodeChartAmbient.base (p : nodeChartAmbient U) : U :=
  ⟨p.val.1, mem_nodeChartAmbient.1 p.property⟩

omit [NormedSpace ℂ E] in
/-- The base point of `(b, x, y)` is `b`. -/
@[simp]
theorem nodeChartAmbient.coe_base (p : nodeChartAmbient U) :
    (nodeChartAmbient.base p : E) = p.val.1 :=
  (rfl)

/-- The base point map `U × ℂ × ℂ → U` is analytic. -/
theorem nodeChartAmbient.contMDiff_base :
    ContMDiff 𝓘(ℂ, E × ℂ × ℂ) 𝓘(ℂ, E) ω (nodeChartAmbient.base (U := U)) :=
  (ContMDiff.subtypeVal_comp_iff U _).mp
    ((contMDiff_iff_contDiff.2 contDiff_fst).comp contMDiff_subtypeVal)

variable {s : U → ℂ} (hs : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ω s)

include hs in
/-- The function `(b, x, y) ↦ xy - s(b)` on `U × ℂ × ℂ` is analytic. -/
private theorem contMDiff_nodeChartFunction :
    ContMDiff 𝓘(ℂ, E × ℂ × ℂ) 𝓘(ℂ) ω
      (fun p : nodeChartAmbient U ↦ p.val.2.1 * p.val.2.2 - s (nodeChartAmbient.base p)) :=
  ((contMDiff_iff_contDiff.2 (by fun_prop : ContDiff ℂ ω fun q : E × ℂ × ℂ ↦ q.2.1 * q.2.2)).comp
    contMDiff_subtypeVal).sub (hs.comp nodeChartAmbient.contMDiff_base)

/-- **The equation of the node chart.** The holomorphic function `(b, x, y) ↦ xy - s(b)` on
`U × ℂ × ℂ`. -/
def nodeChartEquation :
    (holomorphicStructureSheaf 𝓘(ℂ, E × ℂ × ℂ) (nodeChartAmbient U)).presheaf.obj (op ⊤) :=
  ofContMDiff (fun p : (⊤ : Opens (nodeChartAmbient U)) ↦
      p.val.val.2.1 * p.val.val.2.2 - s (nodeChartAmbient.base p.val))
    ((contMDiff_nodeChartFunction hs).comp contMDiff_subtypeVal)

/-- The equation of the node chart takes the value `xy - s(b)` at `(b, x, y)`. -/
@[simp]
theorem nodeChartEquation_apply (p : (⊤ : Opens (nodeChartAmbient U))) :
    nodeChartEquation hs p = p.val.val.2.1 * p.val.val.2.2 - s (nodeChartAmbient.base p.val) :=
  ofContMDiff_apply _ _ p

/-- **The ideal of the node chart.** The ideal `(xy - s(b))` of holomorphic functions on
`U × ℂ × ℂ`. -/
def nodeChartIdeal :
    Ideal ((holomorphicStructureSheaf 𝓘(ℂ, E × ℂ × ℂ) (nodeChartAmbient U)).presheaf.obj (op ⊤)) :=
  Ideal.span {nodeChartEquation hs}

/-- The ideal of the node chart is the principal ideal generated by its equation `xy - s(b)`. -/
theorem nodeChartIdeal_eq_span : nodeChartIdeal hs = Ideal.span {nodeChartEquation hs} :=
  (rfl)

/-- The equation `xy - s(b)` lies in the ideal of the node chart. -/
theorem nodeChartEquation_mem_nodeChartIdeal : nodeChartEquation hs ∈ nodeChartIdeal hs :=
  Ideal.subset_span (Set.mem_singleton _)

/-- The ideal of the node chart is finitely generated, by the single equation `xy - s(b)`. -/
theorem nodeChartIdeal_fg : (nodeChartIdeal hs).FG :=
  Submodule.fg_span_singleton _

/-- **The points of the node chart.** A point `(b, x, y)` of `U × ℂ × ℂ` lies on `N_s` exactly
when `xy = s(b)`. -/
@[simp high]
theorem mem_zeroLocus_nodeChartIdeal_iff {p : nodeChartAmbient U} :
    p ∈ closedAnalyticSubspace.zeroLocus (nodeChartIdeal hs) ↔
      p.val.2.1 * p.val.2.2 = s (nodeChartAmbient.base p) := by
  rw [nodeChartIdeal_eq_span, closedAnalyticSubspace.zeroLocus_span_singleton, Set.mem_ofPred_eq,
    nodeChartEquation_apply, sub_eq_zero]

/-- The holomorphic germ of `s` at a point `b` of `U`, as a germ on the base `E`. -/
def nodeChartBaseGerm (b : U) : (holomorphicStructureSheaf 𝓘(ℂ, E) E).presheaf.stalk b.val :=
  (holomorphicStructureSheaf 𝓘(ℂ, E) E).presheaf.germ U b.val b.property (ofContMDiff s hs)

/-- The function germ of `nodeChartBaseGerm hs b` is the germ of any function on `E` that agrees
with `s` on `U`. -/
theorem toFilterGerm_nodeChartBaseGerm (b : U) {l : Filter E} (hl : l ≤ 𝓝 b.val) (S : E → ℂ)
    (hS : ∀ c : U, s c = S c) :
    toFilterGerm 𝓘(ℂ, E) E b.val l hl (nodeChartBaseGerm hs b) = S :=
  toFilterGerm_germ hl b.property _ S fun c ↦ (ofContMDiff_apply _ _ c).trans (hS c)

/-- The germ `nodeChartBaseGerm hs b` takes the value `s(b)` at `b`. -/
@[simp]
theorem eval_nodeChartBaseGerm (b : U) :
    eval 𝓘(ℂ, E) E b.val (nodeChartBaseGerm hs b) = s b :=
  (eval_germ _ _ _ _ _ _).trans (ofContMDiff_apply _ _ b)

/-- The pullback of the local equation `xy - s(b)` at `p` along the inclusion of `U × ℂ × ℂ` is
the germ of `nodeChartEquation hs`: both are represented by `xy - s(b)`. -/
private theorem stalkPrecompSubtypeValEquiv_smoothingEquation (p : nodeChartAmbient U) :
    stalkPrecompSubtypeValEquiv 𝓘(ℂ, E × ℂ × ℂ) (nodeChartAmbient U) p
        (smoothingEquation p.val (nodeChartBaseGerm hs (nodeChartAmbient.base p))) =
      (holomorphicStructureSheaf 𝓘(ℂ, E × ℂ × ℂ) (nodeChartAmbient U)).presheaf.germ ⊤ p
        trivial (nodeChartEquation hs) := by
  classical
  -- The germ of `s` is represented on `E` by `s` extended by zero outside `U`.
  let S : E → ℂ := fun b ↦ if hb : b ∈ U then s ⟨b, hb⟩ else 0
  have hS : toFilterGerm 𝓘(ℂ, E) E p.val.1 (𝓝 p.val.1) le_rfl
      (nodeChartBaseGerm hs (nodeChartAmbient.base p)) = S :=
    toFilterGerm_nodeChartBaseGerm hs (nodeChartAmbient.base p) le_rfl S fun c ↦ by
      simp [S, c.property]
  refine toFilterGerm_nhds_injective p ?_
  rw [toFilterGerm_stalkPrecompSubtypeValEquiv, toFilterGerm_smoothingEquation hS,
    Germ.coe_compTendsto, toFilterGerm_germ le_rfl trivial _
      (fun q : nodeChartAmbient U ↦ q.val.2.1 * q.val.2.2 - s (nodeChartAmbient.base q))
      fun q ↦ nodeChartEquation_apply hs q]
  refine Germ.coe_eq.2 (Eventually.of_forall fun q ↦ ?_)
  have hq : q.val.1 ∈ U := mem_nodeChartAmbient.1 q.property
  simp [S, nodeChartAmbient.base, hq]

/-- **The local ring of the node chart.** At a point `p` of `U × ℂ × ℂ`, the quotient of the
holomorphic stalk by the germs of `nodeChartIdeal hs` is the quotient
`𝒪_{E × ℂ × ℂ, p} ⧸ (xy - s(b))` by the local equation of `N_s`. -/
def nodeChartQuotientEquiv (p : nodeChartAmbient U) :
    (holomorphicStructureSheaf 𝓘(ℂ, E × ℂ × ℂ) (nodeChartAmbient U)).presheaf.stalk p ⧸
        (holomorphicStructureSheaf 𝓘(ℂ, E × ℂ × ℂ) (nodeChartAmbient U)).presheaf.stalkIdeal
          (nodeChartIdeal hs) p ≃+*
      (holomorphicStructureSheaf 𝓘(ℂ, E × ℂ × ℂ) (E × ℂ × ℂ)).presheaf.stalk p.val ⧸
        Ideal.span {smoothingEquation p.val (nodeChartBaseGerm hs (nodeChartAmbient.base p))} :=
  (Ideal.quotientEquiv _ _ (stalkPrecompSubtypeValEquiv 𝓘(ℂ, E × ℂ × ℂ) (nodeChartAmbient U) p) (by
    rw [nodeChartIdeal_eq_span, TopCat.Presheaf.stalkIdeal_span, Set.image_singleton,
      Ideal.map_span, Set.image_singleton]
    exact congrArg (fun a ↦ Ideal.span {a})
      (stalkPrecompSubtypeValEquiv_smoothingEquation hs p).symm)).symm

/-- On classes of germs, `nodeChartQuotientEquiv` pulls a germ at `p` on `E × ℂ × ℂ` back to
`U × ℂ × ℂ`, read backwards. -/
theorem nodeChartQuotientEquiv_symm_mk (p : nodeChartAmbient U)
    (g : (holomorphicStructureSheaf 𝓘(ℂ, E × ℂ × ℂ) (E × ℂ × ℂ)).presheaf.stalk p.val) :
    (nodeChartQuotientEquiv hs p).symm (Ideal.Quotient.mk _ g) =
      Ideal.Quotient.mk _
        (stalkPrecomp 𝓘(ℂ, E × ℂ × ℂ) (nodeChartAmbient U) Subtype.val contMDiff_subtypeVal p
          g) := by
  rw [nodeChartQuotientEquiv, RingEquiv.symm_symm, Ideal.quotientEquiv_mk,
    stalkPrecompSubtypeValEquiv_apply]

end TauCeti.holomorphicStructureSheaf

namespace TauCeti.ComplexAnalyticSpace

open holomorphicStructureSheaf

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {U : Opens E}
  {s : U → ℂ} (hs : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ω s)

/-- **The node chart as a complex analytic space.** The hypersurface
`N_s = {(b, x, y) ∈ U × ℂ × ℂ | xy = s(b)}` with the quotient `(𝒪 ⧸ (xy - s(b)))|_{N_s}` of the
holomorphic functions of `U × ℂ × ℂ`, in universe `u`.

The body is exposed so that the points and stalks of the node chart are definitionally those of the
closed analytic subspace cut out by `xy - s(b)`, as the statements below require. -/
@[expose] def nodeChart : ComplexAnalyticSpace.{u} :=
  ofClosedAnalyticSubspace (nodeChartIdeal hs) (nodeChartIdeal_fg hs)

/-- The underlying object over `Spec (ULift ℂ)` of the node chart is the closed analytic subspace
cut out by `xy - s(b)`. -/
@[simp]
theorem nodeChart_obj :
    (nodeChart.{u} hs).obj = closedAnalyticSubspace.toOver.{u} (nodeChartIdeal hs) :=
  (rfl)

/-- **The projection of the node chart to its base.** The morphism of complex analytic spaces
`N_s ⟶ U` which is `(b, x, y) ↦ b` on points (`nodeChartProjection_base_apply`) and pulls back
holomorphic functions on `U` along it. The base `U` is the complex analytic space cut out on `U` by
the zero ideal, with all holomorphic functions on `U`. -/
def nodeChartProjection : nodeChart.{u} hs ⟶ ofClosedAnalyticSubspace.{u}
    (⊥ : Ideal ((holomorphicStructureSheaf 𝓘(ℂ, E) U).presheaf.obj (op ⊤))) Submodule.fg_bot :=
  ObjectProperty.homMk
    (closedAnalyticSubspace.mapOver nodeChartAmbient.contMDiff_base (Ideal.map_bot.trans_le bot_le))

/-- The underlying morphism of the projection of the node chart is the morphism of closed analytic
subspaces induced by `(b, x, y) ↦ b`. -/
theorem nodeChartProjection_hom :
    (nodeChartProjection.{u} hs).hom =
      closedAnalyticSubspace.mapOver nodeChartAmbient.contMDiff_base
        (Ideal.map_bot.trans_le bot_le) :=
  (rfl)

/-- On points, the projection of the node chart is `(b, x, y) ↦ b`. -/
@[simp]
theorem nodeChartProjection_base_apply
    (p : closedAnalyticSubspace.zeroLocus (nodeChartIdeal hs)) :
    ((nodeChartProjection.{u} hs).hom.left.base (ULift.up p)).down.val =
      nodeChartAmbient.base p.val := by
  rw [nodeChartProjection_hom, closedAnalyticSubspace.mapOver_left]
  exact (congrArg (fun z ↦ Subtype.val (ULift.down z))
    (LocallyRingedSpace.uliftMap_base_apply (closedAnalyticSubspace.map _ _) p)).trans
    (closedAnalyticSubspace.map_base_apply _ _ p)

/-- **The stalks of the node chart.** The stalk of `N_s` at a point `p` is the local ring
`𝒪_{E × ℂ × ℂ, p} ⧸ (xy - s(b))` of the hypersurface `xy = s(b)` in `E × ℂ × ℂ`. -/
def nodeChartStalkEquiv (p : closedAnalyticSubspace.zeroLocus (nodeChartIdeal hs)) :
    (nodeChart.{u} hs).obj.left.presheaf.stalk (ULift.up p) ≃+*
      (holomorphicStructureSheaf 𝓘(ℂ, E × ℂ × ℂ) (E × ℂ × ℂ)).presheaf.stalk p.val.val ⧸
        Ideal.span
          {smoothingEquation p.val.val (nodeChartBaseGerm hs (nodeChartAmbient.base p.val))} :=
  (closedAnalyticSubspace.toOverStalkEquiv _ p).trans (nodeChartQuotientEquiv hs p.val)

/-- On classes of germs, the inverse of `nodeChartStalkEquiv` restricts a germ at `p` on
`E × ℂ × ℂ` to `U × ℂ × ℂ` and takes its class in the stalk of `N_s`. -/
theorem nodeChartStalkEquiv_symm_mk (p : closedAnalyticSubspace.zeroLocus (nodeChartIdeal hs))
    (g : (holomorphicStructureSheaf 𝓘(ℂ, E × ℂ × ℂ) (E × ℂ × ℂ)).presheaf.stalk p.val.val) :
    (nodeChartStalkEquiv.{u} hs p).symm (Ideal.Quotient.mk _ g) =
      (closedAnalyticSubspace.toOverStalkEquiv _ p).symm (Ideal.Quotient.mk _
        (stalkPrecomp 𝓘(ℂ, E × ℂ × ℂ) (nodeChartAmbient U) Subtype.val contMDiff_subtypeVal p.val
          g)) :=
  (RingEquiv.symm_trans_apply _ _ _).trans
    (congrArg _ (nodeChartQuotientEquiv_symm_mk hs p.val g))

/-- **The node chart is reduced.** Every stalk of `N_s` is a reduced ring, for every holomorphic
`s`, including permanent nodes `s = 0` and singular total spaces such as `xy = b²`. -/
theorem isReduced_stalk_nodeChart (z : (nodeChart.{u} hs).obj.left) :
    IsReduced ((nodeChart.{u} hs).obj.left.presheaf.stalk z) := by
  obtain ⟨p⟩ := z
  have := (Ideal.isRadical_iff_quotient_reduced _).mp (isRadical_span_smoothingEquation p.val.val
    (nodeChartBaseGerm hs (nodeChartAmbient.base p.val)))
  exact isReduced_of_injective (nodeChartStalkEquiv hs p).toRingHom
    (nodeChartStalkEquiv hs p).injective

end TauCeti.ComplexAnalyticSpace
