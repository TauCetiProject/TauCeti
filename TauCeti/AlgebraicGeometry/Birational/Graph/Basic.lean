/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Birational.Dominant
public import Mathlib.AlgebraicGeometry.Noetherian
public import TauCeti.AlgebraicGeometry.Birational.RationalMap.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Composition
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.GraphClosure
public import TauCeti.AlgebraicGeometry.Morphisms.Separated

/-!
# The graph of a rational map

For a rational map `f : X ⤏ Y` with representative `(V, g)` (Mathlib's
`Scheme.RationalMap.representative`), the *graph* `Γ_f` is the scheme-theoretic image of
`γ_f = (ι_V, g) : V → X × Y`, and its *projections* `π_1 : Γ_f → X` and `π_2 : Γ_f → Y` are the
closed immersion `Γ_f → X × Y` followed by the projections of the product. The map `γ_f` factors
through `Γ_f`, with `π_1 ∘ γ_f = ι_V` and `π_2 ∘ γ_f = g`.

This is Tau Ceti's graph closure `TauCeti.AlgebraicGeometry.graphClosure` over the terminal
scheme: `X × Y` is the fibre product `X ×_{Spec ℤ} Y` (Mathlib's `prodIsoPullback` identifies it
with the categorical product), and the definitions below are abbreviations, so the graph closure
API applies to them. For instance, `TauCeti.AlgebraicGeometry.toGraphClosure_graphClosureFst` and
`TauCeti.AlgebraicGeometry.toGraphClosure_graphClosureSnd` give `π_1 ∘ γ_f = ι_V` and
`π_2 ∘ γ_f = g`, and `TauCeti.AlgebraicGeometry.isIso_graphClosureFst_restrict` shows that `π_1`
is an isomorphism over `V` when `Y` is separated and `V → X` is quasi-compact.

Tau Ceti's `Scheme.Hom.isIntegral_image` (in
`TauCeti/AlgebraicGeometry/SchemeTheoreticImage/Basic.lean`) gives that `Γ_f` is integral when `X`
is integral. When `X` is reduced, `Scheme.Hom.range_imageι_of_isReduced` and
`Scheme.Hom.isDominant_toImage_of_isReduced` (same file) show that `Γ_f` is supported on the
closure of the image of `V` and that the factorization `V → Γ_f` is dominant. When `γ_f` is
quasi-compact (for instance when `X` is a Noetherian topological space, or when `V → X` is
quasi-compact and `Y` is quasi-separated), the same holds by Mathlib's instances and Tau Ceti's
`Scheme.Hom.range_imageι`, and `V → Γ_f` is quasi-compact.

A morphism `a : U ⟶ X × Y` such that `i ≫ a` is `γ_f` after some morphism, for a
scheme-theoretically dominant `i : V ⟶ U` (for instance the inclusion of an open dense in a reduced
open `U`), has its scheme-theoretic image inside `Γ_f`
(`AlgebraicGeometry.Scheme.RationalMap.ker_graphLift_le_of_comp_eq`), since kernels can be compared
along a scheme-theoretically dominant morphism
(`AlgebraicGeometry.Scheme.Hom.ker_le_ker_of_comp_eq`). In particular, let `r` be any partial map
representing `f` and `U ⊆ X` a reduced open contained in the domain of `r`. A morphism with source
`U` that is the graph of the restriction of `r` to all of `U` has its image inside `Γ_f`
(`AlgebraicGeometry.Scheme.RationalMap.ker_graphLift_le`): its restriction to `U ∩ W`, for a
dense open `W` on which `r` and the representative of `f` agree, factors through `γ_f`, and
`U ∩ W` is dense in `U`.

When `X` is reduced, or more generally when the domains of the representative and of a partial map
`g` representing `f` are, `Γ_f` does not depend on the representative: the graph of `g` has the
same kernel as `γ_f`. When `g` is over a separated base `S`, `γ_g` factors through the closed
subscheme `X ×_S Y` of `X × Y`, and `Γ_f` is the graph closure over `S` of `g`
(`AlgebraicGeometry.Scheme.RationalMap.graphIsoGraphClosure`), with no separatedness hypothesis
on `Y`. For `X` reduced and `f` an `S`-rational map over a separated base `S`, this gives the
properties of the projections: `π_1` is proper when `Y` is proper over `S`, an isomorphism over
the domain of definition of `f` when `Y` is separated and the inclusion of that domain is
quasi-compact, and a modification when both hold. Over a field `K`, with `X` reduced and
irreducible and `X` and `Y` locally of finite type over `K`, `Γ_f` has the dimension of `X`.

For any rational map `f` over a base `S` (with no reducedness or separatedness hypotheses), `π_2`
is surjective when `f` is dominant and `X` is proper over `S`: the graph closure over `S` of the
restriction of the representative of `f` to a dense open on which it is over `S` maps into `Γ_f`
over `Y`.

Together these give the properties of the graph for a `K`-rational map `f : X ⤏ Y` with `X`
integral and `X` and `Y` proper over a field `K`, for instance projective varieties: `X` is then
Noetherian and `Y` separated, so all the hypotheses above hold.

## Main definitions

* `AlgebraicGeometry.Scheme.RationalMap.graphLift`: the morphism `γ_f = (ι_V, g) : V → X × Y`.
* `AlgebraicGeometry.Scheme.RationalMap.graph`: the graph `Γ_f`.
* `AlgebraicGeometry.Scheme.RationalMap.graphι`: the closed immersion `Γ_f → X × Y`.
* `AlgebraicGeometry.Scheme.RationalMap.graphFst`, `AlgebraicGeometry.Scheme.RationalMap.graphSnd`:
  the projections `π_1` and `π_2`.
* `AlgebraicGeometry.Scheme.RationalMap.toGraph`: the factorization `V → Γ_f` of `γ_f`.
* `AlgebraicGeometry.Scheme.RationalMap.graphIsoGraphClosure`: for a separated base `S` and a
  partial map `g` over `S` representing `f` with reduced domains, the isomorphism of `Γ_f` with
  the graph closure of `g` in `X ×_S Y`.
* `AlgebraicGeometry.Scheme.RationalMap.graphOverι`: for `X` reduced and `f` over a separated base
  `S`, the closed immersion `Γ_f → X ×_S Y`.
* `AlgebraicGeometry.Scheme.RationalMap.graphOver`: over a field `K`, the structure of a scheme over
  `K` on `Γ_f` through `π_1`.

## Main results

* `AlgebraicGeometry.Scheme.RationalMap.ker_graphLift_le_of_comp_eq`: a morphism which, after a
  scheme-theoretically dominant morphism into its source, is `γ_f` after some morphism has its
  image inside `Γ_f`.
* `AlgebraicGeometry.Scheme.RationalMap.ker_graphLift_le`: for a partial map `r` representing `f`
  and a reduced open `U` contained in the domain of `r`, a morphism with source `U` that is the
  graph of the restriction of `r` to all of `U` has its image inside `Γ_f`.
* `AlgebraicGeometry.Scheme.RationalMap.isIntegral_graph`: the graph of a rational map out of an
  integral scheme is integral.
* `AlgebraicGeometry.Scheme.RationalMap.ker_opensGraph_eq_ker_graphLift`: independence of the
  representative.
* `AlgebraicGeometry.Scheme.RationalMap.isProper_graphFst`,
  `AlgebraicGeometry.Scheme.RationalMap.isIso_graphFst_restrict` and
  `AlgebraicGeometry.Scheme.RationalMap.isModification_graphFst`: for `X` reduced and `f` over a
  separated base `S`, `π_1` is proper when `Y` is proper over `S`, an isomorphism over the domain
  of definition of `f` when `Y` is separated and the inclusion of that domain is quasi-compact,
  and a modification when `Y` is proper over `S` and that inclusion is quasi-compact.
* `AlgebraicGeometry.Scheme.RationalMap.isDominant_graphFst` and
  `AlgebraicGeometry.Scheme.RationalMap.isDominant_graphSnd`: `π_1` is dominant, and so is `π_2`
  when `f` is dominant.
* `AlgebraicGeometry.Scheme.RationalMap.comp_graphSnd_eq_of_comp_graphFst`: a morphism into
  `Γ_f` whose composite with `π_1` lands in the domain of definition of `f` has composite with
  `π_2` given by `f` on that domain.
* `AlgebraicGeometry.Scheme.RationalMap.surjective_graphSnd`: `π_2` is surjective for dominant `f`
  over a base `S` over which `X` is proper.
* `AlgebraicGeometry.Scheme.RationalMap.locallyOfFiniteType_graphFst` and
  `AlgebraicGeometry.Scheme.RationalMap.isLocallyNoetherian_graph`: for `X` reduced and `f` over a
  separated base `S` over which `Y` is locally of finite type, `π_1` is locally of finite type, and
  `Γ_f` is locally Noetherian when `X` is.
* `AlgebraicGeometry.Scheme.RationalMap.locallyOfFiniteType_graphOver` and
  `AlgebraicGeometry.Scheme.RationalMap.isProper_graphFst_comp_over`: over a field `K`, for `X`
  reduced, `Γ_f` is locally of finite type, respectively proper, over `K` when `X` and `Y` are.
* `AlgebraicGeometry.Scheme.RationalMap.topologicalKrullDim_graph`: over a field `K`, for `X`
  reduced and irreducible and `X` and `Y` locally of finite type over `K`, `Γ_f` has the dimension
  of `X`.
* `AlgebraicGeometry.Scheme.RationalMap.graph_isIntegral_and_projections`: for `X` integral and
  `f` a `K`-rational map between schemes proper over a field `K`, `Γ_f` is integral of the
  dimension of `X`, `π_1` is proper and an isomorphism over the domain of definition of `f`, and
  `π_2` is surjective when `f` is dominant.

## References

* [T.-C. Dinh and N. Sibony, *Une borne supérieure pour l'entropie topologique d'une application
  rationnelle*, Ann. of Math. 161 (2005)](https://arxiv.org/abs/math/0303271), the graph of a
  rational map and its projections.
-/

public section

open CategoryTheory Limits TopologicalSpace TauCeti.AlgebraicGeometry

noncomputable section

namespace AlgebraicGeometry.Scheme.RationalMap

universe u

variable {X Y S : Scheme.{u}} (f : X ⤏ Y)

/-- The morphism `γ_f = (ι_V, g) : V → X × Y` for the representative `(V, g)` of `f`, with
`X × Y` the fibre product over the terminal scheme. -/
abbrev graphLift :
    f.representative.domain.toScheme ⟶ pullback (terminal.from X) (terminal.from Y) :=
  opensGraph (terminal.from X) (terminal.from Y) f.representative.domain f.representative.hom
    (terminal.hom_ext _ _)

/-- The graph `Γ_f` of a rational map `f : X ⤏ Y`: the scheme-theoretic image of
`γ_f = (ι_V, g) : V → X × Y` for the representative `(V, g)` of `f`, that is, the graph closure
of `g` over the terminal scheme. -/
abbrev graph : Scheme.{u} :=
  graphClosure (terminal.from X) (terminal.from Y) f.representative.domain f.representative.hom
    (terminal.hom_ext _ _)

/-- The closed immersion of the graph `Γ_f` into `X × Y`. -/
abbrev graphι : graph f ⟶ pullback (terminal.from X) (terminal.from Y) :=
  (graphLift f).imageι

/-- The first projection `π_1 : Γ_f → X` of the graph. -/
abbrev graphFst : graph f ⟶ X :=
  graphClosureFst (terminal.from X) (terminal.from Y) f.representative.domain f.representative.hom
    (terminal.hom_ext _ _)

/-- The second projection `π_2 : Γ_f → Y` of the graph. -/
abbrev graphSnd : graph f ⟶ Y :=
  graphClosureSnd (terminal.from X) (terminal.from Y) f.representative.domain f.representative.hom
    (terminal.hom_ext _ _)

/-- The factorization `V → Γ_f` of `γ_f` through the graph. -/
abbrev toGraph : f.representative.domain.toScheme ⟶ graph f :=
  toGraphClosure (terminal.from X) (terminal.from Y) f.representative.domain f.representative.hom
    (terminal.hom_ext _ _)

/-- Out of a Noetherian space, `γ_f` is quasi-compact: its source is an open subspace of a
Noetherian space. -/
instance quasiCompact_graphLift [NoetherianSpace X] : QuasiCompact (graphLift f) :=
  have : NoetherianSpace f.representative.domain.toScheme :=
    NoetherianSpace.set (f.representative.domain : Set X)
  quasiCompact_of_noetherianSpace_source _

/-- The graph of a rational map out of an integral scheme is integral. -/
instance isIntegral_graph [IsIntegral X] : IsIntegral (graph f) :=
  inferInstance

/-- The closed immersion `Γ_f → X × Y` has the kernel of `γ_f`. -/
theorem ker_graphι : (graphι f).ker = (graphLift f).ker := by
  rw [graphι, Hom.imageι, IdealSheafData.ker_subschemeι]

/-- **Independence of the representative.** If the domains of a partial map `g` representing `f`
and of the representative of `f` are reduced (for instance if `X` is), the graph of `g` has the
same kernel as `γ_f`, so the same scheme-theoretic image `Γ_f`. -/
theorem ker_opensGraph_eq_ker_graphLift (g : X.PartialMap Y) [IsReduced g.domain]
    [IsReduced f.representative.domain] (hg : g.toRationalMap = f) :
    (opensGraph (terminal.from X) (terminal.from Y) g.domain g.hom
      (terminal.hom_ext _ _)).ker = (graphLift f).ker := by
  -- `g` and the representative of `f` agree on a dense open `W`, and restricting a graph to a
  -- dense open of a reduced open does not change its kernel
  obtain ⟨W, hW, hWg, hWf, e⟩ :=
    PartialMap.toRationalMap_eq_iff.mp (hg.trans f.toRationalMap_representative.symm)
  have := Opens.isSchemeTheoreticallyDominant_homOfLE (fun x _ ↦ hW x) hWg
  have := Opens.isSchemeTheoreticallyDominant_homOfLE (fun x _ ↦ hW x) hWf
  rw [graphLift, ← ker_opensGraph_homOfLE_comp hWg, ← ker_opensGraph_homOfLE_comp hWf]
  rw [PartialMap.restrict_hom, PartialMap.restrict_hom] at e
  congr 2

section Base

variable (sX : X ⟶ S) (sY : Y ⟶ S)

/-- **The second projection of the graph of a dominant rational map is surjective** when `X` is
proper over a base `S` over which `f` is defined. -/
theorem surjective_graphSnd [f.IsOver sX sY] [IsProper sX] [f.IsDominant] :
    Surjective (graphSnd f) := by
  -- restrict the representative of `f` to a dense open `U` on which it is over `S`
  have : f.representative.toRationalMap.IsOver sX sY := by
    rwa [f.toRationalMap_representative]
  obtain ⟨U, hU, hUV, _⟩ := f.representative.exists_restrict_isOver sX sY
  set g := f.representative.restrict U hU hUV
  set h := opensGraph sX sY g.domain g.hom (g.over sX sY)
  have hgV : g.domain ≤ f.representative.domain := hUV
  have hg : g.hom = X.homOfLE hgV ≫ f.representative.hom := PartialMap.restrict_hom ..
  -- the graph closure of `g` over `S` maps to `Γ_f` over `Y`
  have e : h ≫ pullbackToProd sX sY = X.homOfLE hgV ≫ graphLift f := by
    apply pullback.hom_ext <;> simp [h, hg, Scheme.homOfLE_ι]
  have H : (graphι f).ker ≤ (h.imageι ≫ pullbackToProd sX sY).ker := by
    rw [Scheme.Hom.ker_imageι_comp, e, IdealSheafData.ker_subschemeι]
    exact Scheme.Hom.le_ker_comp _ _
  have e' : IsClosedImmersion.lift _ _ H ≫ graphSnd f =
      graphClosureSnd sX sY g.domain g.hom (g.over sX sY) := by
    simp [h, graphSnd, graphClosureSnd_def]
  suffices Surjective (graphClosureSnd sX sY g.domain g.hom (g.over sX sY)) by
    rw [← e'] at this
    exact Surjective.of_comp (IsClosedImmersion.lift _ _ H) _
  -- the second projection is dominant, since `g` is, and has closed range
  have : IsDominant (toGraphClosure sX sY g.domain g.hom (g.over sX sY) ≫
      graphClosureSnd sX sY g.domain g.hom (g.over sX sY)) := by
    rw [toGraphClosure_graphClosureSnd]
    infer_instance
  have := IsDominant.of_comp (toGraphClosure sX sY g.domain g.hom (g.over sX sY))
    (graphClosureSnd sX sY g.domain g.hom (g.over sX sY))
  exact surjective_of_isDominant_of_isClosed_range _ (Scheme.Hom.isClosedMap _).isClosed_range

variable (g : X.PartialMap Y) [g.IsOver sX sY] [IsReduced g.domain]
  [IsReduced f.representative.domain]

private theorem ker_opensGraph_comp_pullbackToProd (hg : g.toRationalMap = f) :
    (opensGraph sX sY g.domain g.hom (g.over sX sY) ≫ pullbackToProd sX sY).ker =
      (graphLift f).ker := by
  rw [← ker_opensGraph_eq_ker_graphLift f g hg]
  congr 1
  apply pullback.hom_ext <;> simp

variable [S.IsSeparated]

/-- **The graph lies in `X ×_S Y`.** For a separated base `S` and a partial map `g` over `S`
representing `f : X ⤏ Y` whose domain and that of `f.representative` are reduced (for instance
`X` reduced), the graph `Γ_f ⊆ X × Y` is isomorphic to the graph closure of `g` in `X ×_S Y`,
compatibly with the projections. -/
def graphIsoGraphClosure (hg : g.toRationalMap = f) :
    graph f ≅ graphClosure sX sY g.domain g.hom (g.over sX sY) :=
  (Hom.imageIsoOfIsClosedImmersion _ _ (ker_opensGraph_comp_pullbackToProd f sX sY g hg)).symm

/-- The isomorphism `graphIsoGraphClosure` is compatible with the closed immersions into `X × Y`:
the graph closure embeds in `X × Y` through the closed immersion `X ×_S Y → X × Y`. -/
@[reassoc (attr := simp)]
theorem graphIsoGraphClosure_hom_imageι_pullbackToProd (hg : g.toRationalMap = f) :
    (graphIsoGraphClosure f sX sY g hg).hom ≫
      (opensGraph sX sY g.domain g.hom (g.over sX sY)).imageι ≫ pullbackToProd sX sY = graphι f :=
  Hom.imageIsoOfIsClosedImmersion_inv_imageι_comp _ _
    (ker_opensGraph_comp_pullbackToProd f sX sY g hg)

/-- The isomorphism `graphIsoGraphClosure` is compatible with the first projections. -/
@[reassoc (attr := simp)]
theorem graphIsoGraphClosure_hom_graphClosureFst (hg : g.toRationalMap = f) :
    (graphIsoGraphClosure f sX sY g hg).hom ≫
      graphClosureFst sX sY g.domain g.hom (g.over sX sY) = graphFst f := by
  have := graphIsoGraphClosure_hom_imageι_pullbackToProd f sX sY g hg =≫ pullback.fst _ _
  simp only [Category.assoc, pullback.lift_fst, Category.comp_id] at this
  rw [graphClosureFst_def, this]
  exact (graphClosureFst_def _ _ _ _ _).symm

/-- The isomorphism `graphIsoGraphClosure` is compatible with the second projections. -/
@[reassoc (attr := simp)]
theorem graphIsoGraphClosure_hom_graphClosureSnd (hg : g.toRationalMap = f) :
    (graphIsoGraphClosure f sX sY g hg).hom ≫
      graphClosureSnd sX sY g.domain g.hom (g.over sX sY) = graphSnd f := by
  have := graphIsoGraphClosure_hom_imageι_pullbackToProd f sX sY g hg =≫ pullback.snd _ _
  simp only [Category.assoc, pullback.lift_snd, Category.comp_id] at this
  rw [graphClosureSnd_def, this]
  exact (graphClosureSnd_def _ _ _ _ _).symm

end Base

section Projections

variable [IsReduced X]

/-- **The first projection of the graph is proper**, for `X` reduced, when `Y` is proper over a
separated base `S` over which `f` is defined. -/
theorem isProper_graphFst (sX : X ⟶ S) (sY : Y ⟶ S) [S.IsSeparated] [f.IsOver sX sY]
    [IsProper sY] : IsProper (graphFst f) := by
  obtain ⟨g, _, rfl⟩ := f.exists_partialMap_over sX sY
  rw [← graphIsoGraphClosure_hom_graphClosureFst g.toRationalMap sX sY g rfl]
  infer_instance

/-- **The two projections of the graph are over the base**, for `X` reduced and an `S`-rational map
`f` over a separated base `S`: they have the same composite with the structure morphisms. -/
theorem graphFst_comp_eq_graphSnd_comp (sX : X ⟶ S) (sY : Y ⟶ S) [S.IsSeparated]
    [f.IsOver sX sY] : graphFst f ≫ sX = graphSnd f ≫ sY := by
  obtain ⟨g, _, rfl⟩ := f.exists_partialMap_over sX sY
  rw [← graphIsoGraphClosure_hom_graphClosureFst g.toRationalMap sX sY g rfl,
    ← graphIsoGraphClosure_hom_graphClosureSnd g.toRationalMap sX sY g rfl, Category.assoc,
    Category.assoc, graphClosureFst_comp]

section FibreProduct

variable (sX : X ⟶ S) (sY : Y ⟶ S) [S.IsSeparated] [f.IsOver sX sY]

/-- The inclusion `Γ_f ⟶ X ×_S Y` of the graph of an `S`-rational map `f : X ⤏ Y`, for a separated
base `S`, with components the two projections of the graph. It is a closed immersion. -/
def graphOverι : graph f ⟶ pullback sX sY :=
  pullback.lift (graphFst f) (graphSnd f) (graphFst_comp_eq_graphSnd_comp f sX sY)

/-- The first component of `Γ_f ⟶ X ×_S Y` is the first projection of the graph. -/
@[reassoc (attr := simp)]
theorem graphOverι_fst : graphOverι f sX sY ≫ pullback.fst sX sY = graphFst f :=
  pullback.lift_fst _ _ _

/-- The second component of `Γ_f ⟶ X ×_S Y` is the second projection of the graph. -/
@[reassoc (attr := simp)]
theorem graphOverι_snd : graphOverι f sX sY ≫ pullback.snd sX sY = graphSnd f :=
  pullback.lift_snd _ _ _

/-- The inclusion `Γ_f ⟶ X ×_S Y`, followed by the closed immersion `X ×_S Y ⟶ X × Y`, is the
inclusion `Γ_f ⟶ X × Y`. -/
@[reassoc (attr := simp)]
theorem graphOverι_pullbackToProd : graphOverι f sX sY ≫ pullbackToProd sX sY = graphι f := by
  apply pullback.hom_ext <;> simp [graphFst, graphSnd, graphClosureFst_def, graphClosureSnd_def]

/-- The graph of an `S`-rational map is closed in `X ×_S Y`. -/
instance isClosedImmersion_graphOverι : IsClosedImmersion (graphOverι f sX sY) := by
  have : IsClosedImmersion (graphOverι f sX sY ≫ pullbackToProd sX sY) := by
    rw [graphOverι_pullbackToProd]
    infer_instance
  exact .of_comp _ (pullbackToProd sX sY)

end FibreProduct

/-- **The first projection of the graph is an isomorphism over the domain of definition** of
`f`, for `X` reduced, `Y` separated and the inclusion of the domain quasi-compact (for instance
when `X` is locally Noetherian). -/
instance isIso_graphFst_restrict [Y.IsSeparated] [QuasiCompact f.domain.ι] :
    IsIso (graphFst f ∣_ f.domain) := by
  have : QuasiCompact f.toPartialMap.domain.ι := by rwa [f.toPartialMap_domain]
  have : f.toPartialMap.IsOver (terminal.from X) (terminal.from Y) := ⟨terminal.hom_ext _ _⟩
  rw [← graphIsoGraphClosure_hom_graphClosureFst f (terminal.from X) (terminal.from Y)
    f.toPartialMap f.toRationalMap_toPartialMap, morphismRestrict_comp]
  have h : IsIso (graphClosureFst (terminal.from X) (terminal.from Y) f.toPartialMap.domain
      f.toPartialMap.hom (f.toPartialMap.over _ _) ∣_ f.domain) := by
    rw [← f.toPartialMap_domain]
    infer_instance
  exact IsIso.comp_isIso' (isPullback_morphismRestrict _ _).isIso_fst_of_isIso h

/-- For `X` reduced, `Y` separated and the inclusion of the domain of definition `U` of `f`
quasi-compact, let `a : T ⟶ Γ_f` be a morphism with `π_1 ∘ a` landing in `U`, through
`b : T ⟶ U`. Then `π_2 ∘ a` is `f_U ∘ b`, for the representative `f_U` of `f` on `U`. -/
theorem comp_graphSnd_eq_of_comp_graphFst [Y.IsSeparated] [QuasiCompact f.domain.ι]
    {T : Scheme.{u}} (a : T ⟶ graph f) (b : T ⟶ f.toPartialMap.domain.toScheme)
    (h : b ≫ f.toPartialMap.domain.ι = a ≫ graphFst f) :
    a ≫ graphSnd f = b ≫ f.toPartialMap.hom := by
  have : QuasiCompact f.toPartialMap.domain.ι := by rwa [f.toPartialMap_domain]
  have : f.toPartialMap.IsOver (terminal.from X) (terminal.from Y) := ⟨terminal.hom_ext _ _⟩
  set e := graphIsoGraphClosure f (terminal.from X) (terminal.from Y) f.toPartialMap
    f.toRationalMap_toPartialMap
  set p := graphClosureFst (terminal.from X) (terminal.from Y) f.toPartialMap.domain
    f.toPartialMap.hom (f.toPartialMap.over _ _)
  set q := graphClosureSnd (terminal.from X) (terminal.from Y) f.toPartialMap.domain
    f.toPartialMap.hom (f.toPartialMap.over _ _)
  have hc : (a ≫ e.hom) ≫ p = b ≫ f.toPartialMap.domain.ι := by
    rw [Category.assoc, graphIsoGraphClosure_hom_graphClosureFst]
    exact h.symm
  -- `a ≫ e.hom` lands in the preimage of the domain of definition
  have hr : Set.range (a ≫ e.hom).base ⊆ Set.range (p ⁻¹ᵁ f.toPartialMap.domain).ι.base := by
    rintro _ ⟨t, rfl⟩
    rw [Opens.range_ι, SetLike.mem_coe, Hom.mem_preimage, ← Hom.comp_apply, hc, Hom.comp_apply]
    exact (b t).property
  set c := IsOpenImmersion.lift (p ⁻¹ᵁ f.toPartialMap.domain).ι (a ≫ e.hom) hr
  have hb : c ≫ (p ∣_ f.toPartialMap.domain) = b := by
    rw [← cancel_mono f.toPartialMap.domain.ι, Category.assoc, morphismRestrict_ι,
      IsOpenImmersion.lift_fac_assoc, hc]
  have hq : (p ∣_ f.toPartialMap.domain) ≫ f.toPartialMap.hom =
      (p ⁻¹ᵁ f.toPartialMap.domain).ι ≫ q :=
    graphClosureFst_restrict_comp
  calc a ≫ graphSnd f = (a ≫ e.hom) ≫ q := by
        rw [Category.assoc, graphIsoGraphClosure_hom_graphClosureSnd]
    _ = c ≫ (p ⁻¹ᵁ f.toPartialMap.domain).ι ≫ q := by rw [IsOpenImmersion.lift_fac_assoc]
    _ = b ≫ f.toPartialMap.hom := by rw [← hq, ← Category.assoc, hb]

/-- **The first projection of the graph is a modification**, for `X` reduced, when `Y` is proper
over a separated base `S` over which `f` is defined and the inclusion of the domain of definition
of `f` is quasi-compact: it is proper, and an isomorphism over that dense open. -/
theorem isModification_graphFst (sX : X ⟶ S) (sY : Y ⟶ S) [S.IsSeparated] [f.IsOver sX sY]
    [IsProper sY] [QuasiCompact f.domain.ι] : IsModification (graphFst f) := by
  have := Scheme.IsSeparated.of_isSeparated sY
  have : QuasiCompact f.toPartialMap.domain.ι := by rwa [f.toPartialMap_domain]
  have := isModification_graphClosureFst (hg := f.toPartialMap.over sX sY) f.dense_domain
  rw [← graphIsoGraphClosure_hom_graphClosureFst f sX sY f.toPartialMap
    f.toRationalMap_toPartialMap]
  infer_instance

omit [IsReduced X] in
/-- The first projection `π_1 : Γ_f → X` is dominant: it maps the factorization of `γ_f` through
`Γ_f` onto the dense domain of the representative of `f`. -/
instance isDominant_graphFst : IsDominant (graphFst f) := by
  have := Opens.isDominant_ι f.representative.dense_domain
  have : IsDominant (toGraph f ≫ graphFst f) := by
    rw [toGraphClosure_graphClosureFst]
    infer_instance
  exact IsDominant.of_comp (toGraph f) (graphFst f)

omit [IsReduced X] in
/-- The second projection `π_2 : Γ_f → Y` of the graph of a dominant rational map is dominant:
after the factorization of `γ_f` through `Γ_f` it is the dominant representative of `f`. -/
instance isDominant_graphSnd [f.IsDominant] : IsDominant (graphSnd f) := by
  have : IsDominant (toGraph f ≫ graphSnd f) := by
    rw [toGraphClosure_graphClosureSnd]
    infer_instance
  exact IsDominant.of_comp (toGraph f) (graphSnd f)

/-- The first projection of the graph is locally of finite type, for `X` reduced, when `Y` is
locally of finite type over a separated base `S` over which `f` is defined. -/
theorem locallyOfFiniteType_graphFst (sX : X ⟶ S) (sY : Y ⟶ S) [S.IsSeparated] [f.IsOver sX sY]
    [LocallyOfFiniteType sY] : LocallyOfFiniteType (graphFst f) := by
  rw [← graphOverι_fst f sX sY]
  infer_instance

/-- For `X` reduced and locally Noetherian and `f` over a separated base `S` over which `Y` is
locally of finite type, the graph `Γ_f` is locally Noetherian. -/
theorem isLocallyNoetherian_graph (sX : X ⟶ S) (sY : Y ⟶ S) [S.IsSeparated] [f.IsOver sX sY]
    [LocallyOfFiniteType sY] [IsLocallyNoetherian X] : IsLocallyNoetherian (graph f) := by
  have := locallyOfFiniteType_graphFst f sX sY
  exact LocallyOfFiniteType.isLocallyNoetherian (graphFst f)

/-- **The dimension of the graph.** Over a field `K`, for `X` reduced and irreducible and
`f : X ⤏ Y` a `K`-rational map with `X` and `Y` locally of finite type over `K`, the graph `Γ_f`
has the topological Krull dimension of `X`. -/
theorem topologicalKrullDim_graph {K : Type u} [Field K]
    (sX : X ⟶ Spec (.of K)) (sY : Y ⟶ Spec (.of K)) [IrreducibleSpace X] [f.IsOver sX sY]
    [LocallyOfFiniteType sX] [LocallyOfFiniteType sY] :
    topologicalKrullDim (graph f) = topologicalKrullDim X := by
  obtain ⟨g, _, rfl⟩ := f.exists_partialMap_over sX sY
  rw [← topologicalKrullDim_graphClosure (g.over sX sY)]
  exact IsHomeomorph.topologicalKrullDim_eq _
    (graphIsoGraphClosure g.toRationalMap sX sY g rfl).hom.homeomorph.isHomeomorph

end Projections

section OverField

variable (K : Type u) [Field K] {X Y : Scheme.{u}} [X.Over (Spec (.of K))]

/-- The graph of a rational map `f : X ⤏ Y` as a scheme over `K`, through its first projection. This
is not an instance. If `X` is reduced and `f` is a `K`-rational map, the second projection gives the
same structure (`AlgebraicGeometry.Scheme.RationalMap.graphFst_comp_eq_graphSnd_comp`). For
nonreduced `X` this can fail, since the graph can depend on the chosen representative of `f`. -/
abbrev graphOver (f : X ⤏ Y) : (graph f).Over (Spec (.of K)) :=
  ⟨graphFst f ≫ X ↘ Spec (.of K)⟩

/-- For the structure `graphOver K f` of a scheme over `K` on the graph, the first projection is a
morphism over `K`. -/
theorem isOver_graphFst_graphOver (f : X ⤏ Y) :
    letI := graphOver K f
    (graphFst f).IsOver (Spec (.of K)) :=
  letI := graphOver K f
  ⟨rfl⟩

variable (f : X ⤏ Y) [Y.Over (Spec (.of K))] [IsReduced X]
  [f.IsOver (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))]

/-- For a `K`-rational map between schemes locally of finite type over `K`, with reduced source, the
graph is locally of finite type over `K`, for its structure `graphOver K f`. -/
theorem locallyOfFiniteType_graphOver [LocallyOfFiniteType (X ↘ Spec (.of K))]
    [LocallyOfFiniteType (Y ↘ Spec (.of K))] :
    letI := graphOver K f
    LocallyOfFiniteType (graph f ↘ Spec (.of K)) :=
  have := locallyOfFiniteType_graphFst f (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))
  inferInstanceAs (LocallyOfFiniteType (graphFst f ≫ X ↘ Spec (.of K)))

/-- For a `K`-rational map between proper schemes over `K`, with reduced source, the graph is proper
over `K`. -/
theorem isProper_graphFst_comp_over [IsProper (X ↘ Spec (.of K))] [IsProper (Y ↘ Spec (.of K))] :
    IsProper (graphFst f ≫ X ↘ Spec (.of K)) := by
  have := isProper_graphFst f (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))
  infer_instance

end OverField

/-- **The graph of a rational map between proper schemes over a field.** For `X` integral and
`f : X ⤏ Y` a `K`-rational map with `X` and `Y` proper over a field `K` (for instance projective
varieties, by `AlgebraicGeometry.Scheme.IsProjectiveOver.isProper`), the graph `Γ_f` is integral
and has the dimension of `X`, the first projection is proper and an isomorphism over the domain of
definition of `f`, and the second projection is surjective when `f` is dominant. -/
theorem graph_isIntegral_and_projections {K : Type u} [Field K] (sX : X ⟶ Spec (.of K))
    (sY : Y ⟶ Spec (.of K)) [IsIntegral X] [IsProper sX] [IsProper sY] [f.IsOver sX sY] :
    IsIntegral (graph f) ∧ topologicalKrullDim (graph f) = topologicalKrullDim X ∧
      IsProper (graphFst f) ∧ IsIso (graphFst f ∣_ f.domain) ∧
      (f.IsDominant → Function.Surjective (graphSnd f)) := by
  -- `X` is Noetherian and `Y` is separated, since both are proper over a field
  have := LocallyOfFiniteType.isLocallyNoetherian sX
  have := Scheme.IsSeparated.of_isSeparated sY
  exact ⟨inferInstance, topologicalKrullDim_graph f sX sY, isProper_graphFst f sX sY,
    inferInstance, fun _ ↦ (surjective_graphSnd f sX sY).surj⟩

/-- Let `a : U ⟶ Y × T` be a morphism such that `i ≫ a` is `γ_h` after some `m : V ⟶ V_h`, for
a scheme-theoretically dominant `i : V ⟶ U`, where `(V_h, g)` is the representative of
`h : Y ⤏ T`. Then `a` has kernel containing that of `γ_h`: its image lies in the graph `Γ_h`. -/
theorem ker_graphLift_le_of_comp_eq {Y T U V : Scheme.{u}} (h : Y ⤏ T) (i : V ⟶ U)
    [IsSchemeTheoreticallyDominant i] (a : U ⟶ pullback (terminal.from Y) (terminal.from T))
    (m : V ⟶ h.representative.domain)
    (hfst : i ≫ a ≫ pullback.fst _ _ = m ≫ h.representative.domain.ι)
    (hsnd : i ≫ a ≫ pullback.snd _ _ = m ≫ h.representative.hom) :
    (graphLift h).ker ≤ a.ker :=
  Hom.ker_le_ker_of_comp_eq i a m _
    (pullback.hom_ext (by simpa using hfst) (by simpa using hsnd))

/-- Let `r` be a partial map representing `h : X ⤏ T`, and `U` a reduced open contained in the
domain of `r`. Let `c` be a morphism with source `U` and `p : Q ⟶ X × T` a morphism such that
`c ≫ p` is the graph of the restriction of `r` to all of `U`. Then `c ≫ p` has kernel containing
that of `γ_h`: its image lies in the graph `Γ_h`. -/
theorem ker_graphLift_le {X T Q : Scheme.{u}} (h : X ⤏ T) (r : X.PartialMap T)
    (hr : r.toRationalMap = h) {U : X.Opens} [IsReduced U] (hUr : U ≤ r.domain)
    (c : U.toScheme ⟶ Q) (p : Q ⟶ pullback (terminal.from X) (terminal.from T))
    (hc : c ≫ p ≫ pullback.fst _ _ = U.ι)
    (hc' : c ≫ p ≫ pullback.snd _ _ = X.homOfLE hUr ≫ r.hom) :
    (graphLift h).ker ≤ (c ≫ p).ker := by
  -- `r` and the representative of `h` agree on a dense open `W`, and `U ∩ W` is dense in `U`
  obtain ⟨W, hW, hWr, hWh, e⟩ :=
    PartialMap.toRationalMap_eq_iff.mp (hr.trans h.toRationalMap_representative.symm)
  rw [PartialMap.restrict_hom, PartialMap.restrict_hom] at e
  have := Opens.isSchemeTheoreticallyDominant_homOfLE (hW.open_subset_closure_inter U.isOpen)
    (inf_le_left : U ⊓ W ≤ U)
  refine ker_graphLift_le_of_comp_eq h (X.homOfLE inf_le_left) _
    (X.homOfLE (inf_le_right.trans hWh)) (by simp [hc]) ?_
  rw [Category.assoc, hc', Scheme.homOfLE_homOfLE_assoc]
  simpa using X.homOfLE (inf_le_right : U ⊓ W ≤ W) ≫= e

end AlgebraicGeometry.Scheme.RationalMap
