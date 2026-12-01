/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Kernels
public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.Basic
public import TauCeti.Topology.Category.TopCat.Quotient
public import TauCeti.Topology.Sheaves.Cech.OneVanishing
public import TauCeti.Topology.Sheaves.Cech.Pushforward
public import TauCeti.Topology.Sheaves.PointValues

/-!
# The normalization sequence of a glued nodal curve

Let `C = NodalGluing.GluedCurve d` be the nodal curve obtained from the disjoint union
`Σ i, X i` of its normalization components by identifying the two points `fstPoint d f` and
`sndPoint d f` of each flag pair `f`, and let `ν : Σ i, X i ⟶ C` be the normalization map, the
quotient map `TauCeti.TopCat.quotientMk (gluedRelSetoid d)`. A sheaf `𝒢` on the normalization,
such as the sheaf of holomorphic sections of the pullback `u^* TX` of a tangent bundle along a map
`u : C → X`, has at each branch of each node a value map `𝒢_{fstPoint d f} ⟶ T f`,
`𝒢_{sndPoint d f} ⟶ T f` into the fibre `T f` over the node. The sections of `𝒢` on `C` are the
sections of `ν_* 𝒢` whose values on the two branches of every node agree. This file sets up the
**normalization sequence**

`0 ⟶ 𝒢_C ⟶ ν_* 𝒢 ⟶ ∏_nodes T_node`,

whose second map (`TauCeti.NodalGluing.nodeDifference`) sends a section to the differences of its
values on the two branches of the nodes it covers, with values in the sheaf of values at the
nodes (`TauCeti.Topology.pointValuesPresheaf`), and whose first term `𝒢_C` is the kernel of that
map: the sections taking equal values on the two branches of every node
(`TauCeti.NodalGluing.nodeDifference_app_eq_zero_iff`).

The sequence passes the vanishing of degree one Čech cohomology from the normalization to `C`
(`TauCeti.NodalGluing.isZero_cechCohomology_one_kernel_nodeDifference`): if `𝒢` has no degree
one Čech cohomology on the normalization and every family of values at the nodes is the
difference of the branch values of a global section of `𝒢`, then `𝒢_C` has no degree one Čech
cohomology on `C`. The intended application is the vanishing of `H¹(C, u^* TX)` for genus-zero
stable maps to a convex target such as `ℂPⁿ`. There the surjectivity hypothesis is expected to
come from the surjectivity of the twisted coboundary of the dual graph of a tree
(`TauCeti.DualGraph.twistedCoboundary_surjective_of_firstBetti_eq_zero`), once the values of the
sections of each component at its special points can be prescribed. The hypothesis that `𝒢` has
no degree one Čech cohomology on the disjoint union `Σ i, X i` still has to be supplied; it is
not derived here from the components.

## Main definitions

* `TauCeti.NodalGluing.nodeDifference`: the morphism `ν_* 𝒢 ⟶ ∏_nodes T_node`, the difference
  of the values on the two branches of every node.

## Main results

* `TauCeti.NodalGluing.nodeDifference_app_eq_zero_iff`: its kernel consists of the sections with
  equal values on the two branches of every node.
* `TauCeti.NodalGluing.mem_range_kernel_ι_nodeDifference_app_iff`,
  `TauCeti.NodalGluing.kernel_ι_nodeDifference_app_injective`: the sections of the kernel `𝒢_C`
  are the sections of `ν_* 𝒢` with equal values on the two branches of every node.
* `TauCeti.NodalGluing.isZero_cechCohomology_one_kernel_nodeDifference`: the vanishing of degree
  one Čech cohomology of the kernel.

## References

* W. Fulton and R. Pandharipande, *Notes on stable maps and quantum cohomology*, Proc. Sympos. Pure
  Math. 62 (1997), Part 2, 45–96, proof of Lemma 10, for the normalization sequence and the
  vanishing of `H¹(C, μ^* T_X)` on genus-zero curves.
* E. Arbarello, M. Cornalba and P. A. Griffiths, *Geometry of Algebraic Curves, Volume II*,
  Grundlehren der mathematischen Wissenschaften 331, Springer, 2011, Chapter X, §2, for the
  normalization sequence of a nodal curve.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace TauCeti.Topology

open scoped AlgebraicGeometry

universe u

namespace TauCeti.NodalGluing

variable {R : Type u} [Ring R] {ι Flag : Type u} {X : ι → Type u} [∀ i, TopologicalSpace (X i)]
  (d : FlagPairData ι Flag X)

/-- The first point of a flag pair lies in the preimage of an open set of the glued curve exactly
when its node lies in the open set. -/
theorem fstPoint_mem_map_quotientMk_iff {W : Opens (_root_.TopCat.of (GluedCurve d))}
    {f : Flag} :
    fstPoint d f ∈ (Opens.map (TauCeti.TopCat.quotientMk (gluedRelSetoid d))).obj W ↔
      nodeOfFlag d f ∈ W := by
  rw [Opens.mem_map, TauCeti.TopCat.quotientMk_apply, mk_fstPoint]

/-- The second point of a flag pair lies in the preimage of an open set of the glued curve exactly
when its node lies in the open set. -/
theorem sndPoint_mem_map_quotientMk_iff {W : Opens (_root_.TopCat.of (GluedCurve d))}
    {f : Flag} :
    sndPoint d f ∈ (Opens.map (TauCeti.TopCat.quotientMk (gluedRelSetoid d))).obj W ↔
      nodeOfFlag d f ∈ W := by
  rw [Opens.mem_map, TauCeti.TopCat.quotientMk_apply, mk_sndPoint]

variable (G : _root_.TopCat.Presheaf (ModuleCat.{u} R) (_root_.TopCat.of (Σ i, X i)))
  {T : Flag → ModuleCat.{u} R} (e₁ : ∀ f, G.stalk (fstPoint d f) ⟶ T f)
  (e₂ : ∀ f, G.stalk (sndPoint d f) ⟶ T f)

/-- The **difference of the branch values at the nodes**, the morphism `ν_* 𝒢 ⟶ ∏_nodes T_node`
of the normalization sequence of the glued curve. It sends a section `s` of `𝒢` over the preimage
of an open set `W` of the glued curve to the family
`e₁ f (s_{fstPoint d f}) - e₂ f (s_{sndPoint d f})` indexed by the flag pairs `f` whose node lies
in `W`, where `e₁ f` and `e₂ f` are the value maps of `𝒢` at the two branches of the node of
`f`. -/
def nodeDifference :
    (Opens.map (TauCeti.TopCat.quotientMk (gluedRelSetoid d))).op ⋙ G ⟶
      pointValuesPresheaf (nodeOfFlag d) T :=
  -- the value maps of `ν_* 𝒢` at a node: pass to the stalks of `𝒢` at its two branches through
  -- the equalities `ν (fstPoint d f) = nodeOfFlag d f` and `ν (sndPoint d f) = nodeOfFlag d f`
  pointValuesPresheaf.lift
    ((_root_.TopCat.Presheaf.pushforward _ (TauCeti.TopCat.quotientMk (gluedRelSetoid d))).obj G)
    fun f ↦
      _root_.TopCat.Presheaf.stalkSpecializes _
          (specializes_of_eq ((TauCeti.TopCat.quotientMk_apply _ _).trans (mk_fstPoint d f))) ≫
          G.stalkPushforward _ (TauCeti.TopCat.quotientMk (gluedRelSetoid d)) (fstPoint d f) ≫
            e₁ f -
        _root_.TopCat.Presheaf.stalkSpecializes _
          (specializes_of_eq ((TauCeti.TopCat.quotientMk_apply _ _).trans (mk_sndPoint d f))) ≫
          G.stalkPushforward _ (TauCeti.TopCat.quotientMk (gluedRelSetoid d)) (sndPoint d f) ≫
            e₂ f

/-- The difference of the branch values of a section at a node it covers. Not a `simp` lemma: the
type of the coercion on its left-hand side contains `Functor.comp_obj`, which `simp` rewrites
first. -/
theorem nodeDifference_app_apply {W : (Opens (_root_.TopCat.of (GluedCurve d)))ᵒᵖ}
    (s : G.obj (op ((Opens.map (TauCeti.TopCat.quotientMk (gluedRelSetoid d))).obj W.unop)))
    (f : {f // nodeOfFlag d f ∈ W.unop}) :
    ((nodeDifference d G e₁ e₂).app W s : (f : {f // nodeOfFlag d f ∈ W.unop}) → T f) f =
      e₁ f (G.germ _ (fstPoint d f) ((fstPoint_mem_map_quotientMk_iff d).2 f.property) s) -
        e₂ f (G.germ _ (sndPoint d f) ((sndPoint_mem_map_quotientMk_iff d).2 f.property) s) := by
  -- the germ at the node, transported to a branch and pulled back along `ν`, is the germ of `𝒢`
  -- at that branch
  rw [nodeDifference, pointValuesPresheaf.lift_app_apply]
  simp only [ModuleCat.hom_sub, LinearMap.sub_apply, ← ConcreteCategory.comp_apply,
    _root_.TopCat.Presheaf.germ_stalkSpecializes_assoc]
  rw [_root_.TopCat.Presheaf.stalkPushforward_germ_assoc,
    _root_.TopCat.Presheaf.stalkPushforward_germ_assoc]

/-- **The kernel of the normalization sequence.** A section of `ν_* 𝒢` over an open set of the
glued curve lies in the kernel of the difference of branch values exactly when its values on the
two branches of every node in the open set agree. -/
theorem nodeDifference_app_eq_zero_iff {W : (Opens (_root_.TopCat.of (GluedCurve d)))ᵒᵖ}
    (s : G.obj (op ((Opens.map (TauCeti.TopCat.quotientMk (gluedRelSetoid d))).obj W.unop))) :
    (nodeDifference d G e₁ e₂).app W s = 0 ↔
      ∀ (f : Flag) (hf : nodeOfFlag d f ∈ W.unop),
        e₁ f (G.germ _ (fstPoint d f) ((fstPoint_mem_map_quotientMk_iff d).2 hf) s) =
          e₂ f (G.germ _ (sndPoint d f) ((sndPoint_mem_map_quotientMk_iff d).2 hf) s) := by
  refine ⟨fun h f hf ↦ ?_, fun h ↦ pointValuesPresheaf_ext fun f ↦ ?_⟩
  · rw [← sub_eq_zero, ← nodeDifference_app_apply d G e₁ e₂ s ⟨f, hf⟩, h,
      pointValuesPresheaf_zero_apply]
  · rw [nodeDifference_app_apply, h f f.property, sub_self, pointValuesPresheaf_zero_apply]

/-- The sections of the kernel `𝒢_C` of the normalization sequence over an open set of the glued
curve are sections of `ν_* 𝒢`: the inclusion of the kernel is injective on sections. -/
theorem kernel_ι_nodeDifference_app_injective (W : (Opens (_root_.TopCat.of (GluedCurve d)))ᵒᵖ) :
    Function.Injective ((kernel.ι (nodeDifference d G e₁ e₂)).app W) :=
  (ModuleCat.mono_iff_injective _).1 inferInstance

/-- **The sections of the kernel of the normalization sequence.** A section of `ν_* 𝒢` over an
open set of the glued curve comes from a section of the kernel `𝒢_C` exactly when its values on
the two branches of every node in the open set agree. -/
theorem mem_range_kernel_ι_nodeDifference_app_iff
    {W : (Opens (_root_.TopCat.of (GluedCurve d)))ᵒᵖ}
    (s : G.obj (op ((Opens.map (TauCeti.TopCat.quotientMk (gluedRelSetoid d))).obj W.unop))) :
    s ∈ Set.range ((kernel.ι (nodeDifference d G e₁ e₂)).app W) ↔
      ∀ (f : Flag) (hf : nodeOfFlag d f ∈ W.unop),
        e₁ f (G.germ _ (fstPoint d f) ((fstPoint_mem_map_quotientMk_iff d).2 hf) s) =
          e₂ f (G.germ _ (sndPoint d f) ((sndPoint_mem_map_quotientMk_iff d).2 hf) s) := by
  -- kernels of presheaves are computed on sections
  rw [← nodeDifference_app_eq_zero_iff]
  refine ⟨?_, ((evaluation _ _).obj W).exists_map_kernel_ι_eq (nodeDifference d G e₁ e₂) s⟩
  rintro ⟨y, rfl⟩
  exact ((evaluation _ _).obj W).map_map_apply_eq_zero (kernel.condition _) y

/-- **Prescribing the differences at the nodes.** If every family of values at the nodes is the
difference of the branch values of a global section of `𝒢`, then the difference of branch values
is surjective on global sections of `ν_* 𝒢`. -/
theorem nodeDifference_app_top_surjective
    (hsurj : ∀ t : (f : Flag) → T f, ∃ s : G.obj (op ⊤), ∀ f,
      e₁ f (G.germ ⊤ (fstPoint d f) trivial s) - e₂ f (G.germ ⊤ (sndPoint d f) trivial s) = t f) :
    Function.Surjective ((nodeDifference d G e₁ e₂).app (op ⊤)) := by
  intro t
  obtain ⟨s, hs⟩ := hsurj fun f ↦ t ⟨f, trivial⟩
  refine ⟨G.map (homOfLE le_top).op s, pointValuesPresheaf_ext fun f ↦ ?_⟩
  rw [nodeDifference_app_apply, _root_.TopCat.Presheaf.germ_res_apply,
    _root_.TopCat.Presheaf.germ_res_apply]
  exact hs f

/-- **`H¹` of a glued curve from its normalization.** Let `𝒢` be a sheaf of modules on the
normalization `Σ i, X i` of a glued nodal curve `C`, with value maps `e₁ f` and `e₂ f` at the two
branches of the node of each flag pair `f`. If `𝒢` has no degree one Čech cohomology, and every
family of values at the nodes is the difference of the branch values of a global section of `𝒢`,
then the sheaf of sections of `ν_* 𝒢` with equal values on the two branches of every node, the
kernel of `TauCeti.NodalGluing.nodeDifference`, has no degree one Čech cohomology on `C`. -/
theorem isZero_cechCohomology_one_kernel_nodeDifference
    (G : _root_.TopCat.Sheaf (ModuleCat.{u} R) (_root_.TopCat.of (Σ i, X i)))
    (e₁ : ∀ f, G.presheaf.stalk (fstPoint d f) ⟶ T f)
    (e₂ : ∀ f, G.presheaf.stalk (sndPoint d f) ⟶ T f)
    (hG : IsZero ((cechCohomology (_root_.TopCat.of (Σ i, X i)) (ModuleCat.{u} R) 1).obj G.obj))
    (hsurj : ∀ t : (f : Flag) → T f, ∃ s : G.obj.obj (op ⊤), ∀ f,
      e₁ f (G.presheaf.germ ⊤ (fstPoint d f) trivial s) -
        e₂ f (G.presheaf.germ ⊤ (sndPoint d f) trivial s) = t f) :
    IsZero ((cechCohomology (_root_.TopCat.of (GluedCurve d)) (ModuleCat.{u} R) 1).obj
      (kernel (nodeDifference d G.presheaf e₁ e₂))) := by
  -- `ν_* 𝒢` is a sheaf without degree one Čech cohomology, and `nodeDifference` is onto on
  -- global sections. The result is elaborated before it is compared with the goal: elaborating
  -- it against the goal unifies the kernels before their arguments are known, which is slow.
  have h := isZero_cechCohomology_one_kernel_of_surjective
    (G := (Opens.map (TauCeti.TopCat.quotientMk (gluedRelSetoid d))).op ⋙ G.presheaf)
    (_root_.TopCat.Sheaf.pushforward_sheaf_of_sheaf
      (TauCeti.TopCat.quotientMk (gluedRelSetoid d)) G.property)
    (isSheaf_pointValuesPresheaf (nodeOfFlag d) T) (nodeDifference d G.presheaf e₁ e₂)
    (isZero_cechCohomology_one_pushforward G (TauCeti.TopCat.quotientMk (gluedRelSetoid d)) hG)
    (nodeDifference_app_top_surjective d G.presheaf e₁ e₂ hsurj)
  exact h

end TauCeti.NodalGluing
