/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import TauCeti.Geometry.Diffeology.Manifold
public import TauCeti.Geometry.Diffeology.Quotient
public import TauCeti.Topology.CategoryTheory.Etale
public import TauCeti.Topology.CategoryTheory.IsomorphismClasses
public import TauCeti.CategoryTheory.IsomorphismClasses
public import TauCeti.Geometry.Diffeology.Equiv
public import TauCeti.Geometry.Manifold.Etale.Linearization
public import TauCeti.Topology.CategoryTheory.ActionGroupoid.Effective

/-!
# The coarse diffeology of an étale groupoid

Let `C` be a categorical groupoid whose objects form a diffeological space. Its coarse space, the
native quotient `Quotient (isIsomorphicSetoid C)` of the objects by isomorphism, carries the
quotient diffeology (`TauCeti.Diffeology.instDiffeologicalSpaceQuotient`). When the objects form
a smooth manifold with its manifold diffeology, the D-topology of this coarse diffeology is the
coarse quotient topology (`TauCeti.Diffeology.instIsDTopologyCompatibleQuotient`).

This file shows that this coarse diffeology is glued from the quotient diffeologies of open sets
of objects. Let `U` be a D-open set of objects and `r` a relation on `U` relating any two objects
joined by an arrow, for instance the orbit relation of a local action. Suppose that every
arrow `y ⟶ u` with `u ∈ U` extends to a *smooth local transport*: a map `τ`, smooth on a D-open
neighbourhood `V` of `y`, with `τ y = u` and an arrow `z ⟶ τ z` for every `z ∈ V`. Then the map
`U / r → C / ≅` sending the class of `y` to its isomorphism class is an induction with D-open
image (`TauCeti.Diffeology.isInduction_of_mk_eq_isomorphismClassesMk`,
`TauCeti.Diffeology.isOpen_range_of_mk_eq_isomorphismClassesMk`). So near the classes meeting
`U`, a map into the coarse space is a plot exactly when it locally lifts to a plot of `U`.

The point is the converse of smoothness: a plot `ℓ` of the objects whose classes lie in the image
of `U` is moved into `U` by a smooth local transport, without changing its classes.

If the source of `C` is a smooth local diffeomorphism and its target is smooth, the composite of
the target with a local inverse of the source through an arrow is such a transport. Combined with
the local isotropy action of a Hausdorff proper étale groupoid
(`TauCeti.exists_isotropy_action_of_proper_source_target`), this gives finite quotient charts of
the coarse diffeology: every object `x` has an open neighbourhood `U` with an action of the finite
isotropy group `Aut x`, presenting the full subgroupoid on `U`, such that `U / Aut x → C / ≅` is an
induction and an open embedding
(`TauCeti.Diffeology.exists_isotropy_action_isInduction_of_proper_source_target`). Every isotropy
arrow is retained as a label of this action, including arrows acting trivially on `U`; the coarse
diffeology does not see this ineffective part of the isotropy.

The same criterion applies to inductions `f : X → C` onto D-open sets of objects
(`TauCeti.Diffeology.isInduction_of_mk_eq_isomorphismClassesMk_comp`). Applied to the linear-ball
charts of a proper étale groupoid (`TauCeti.exists_linear_ball_isotropy_chart`), it makes the
isotropy action on a coarse chart linear: when the model space `E` carries an inner product, every
object `x` has a coarse chart `B / Aut x` with `B` open in `E` and `Aut x` acting through a
continuous representation `σ`, in which `σ g` is the identity exactly when the arrow `g` is
ineffective
(`TauCeti.Diffeology.exists_linear_isotropy_action_isInduction_of_proper_source_target`).
Dividing out the ineffective kernel gives the effective local model: an induction with D-open image
from `B / Γ`, where the linear group `Γ`, the image of `Aut x` in the general linear group of
`E`, is finite (as `Aut x` is, `TauCeti.finite_aut_of_proper_source_target`) and acts faithfully
(`TauCeti.Diffeology.exists_linear_quotient_isInduction_of_proper_source_target`). So the coarse
diffeology is locally modelled on quotients of open sets of `E` by finite linear groups, as are the
diffeological orbifolds of Iglesias-Zemmour, Karshon and Zadka.

Full functors between groupoids with local-diffeomorphism object maps induce inductions on these
coarse diffeologies
(`CategoryTheory.Functor.isInduction_isomorphismClasses_map_of_isLocalDiffeomorph`).
Essentially surjective functors with local-diffeomorphism object maps, full or not, induce
subductions (`CategoryTheory.Functor.isSubduction_isomorphismClasses_map_of_isLocalDiffeomorph`).
So full essentially surjective ones identify the coarse diffeologies and their smooth maps. This
includes étale refinements and does not require faithfulness, properness or effective isotropy.
The argument lifts plots through local object inverses after smooth transport along arrows; no
dimension or separation assumption is needed.

## Main results

* `TauCeti.Diffeology.isInduction_of_mk_eq_isomorphismClassesMk`: open pieces of the coarse
  diffeology, given smooth local transports.
* `TauCeti.Diffeology.isOpen_range_of_mk_eq_isomorphismClassesMk`: their images are D-open.
* `TauCeti.Diffeology.exists_isotropy_action_isInduction_of_proper_source_target`: finite
  quotient charts of the coarse diffeology of a smooth proper étale groupoid.
* `TauCeti.Diffeology.isInduction_of_mk_eq_isomorphismClassesMk_comp`,
  `TauCeti.Diffeology.isOpen_range_of_mk_eq_isomorphismClassesMk_comp`: the same pieces, from
  inductions onto D-open sets of objects.
* `TauCeti.Diffeology.exists_linear_isotropy_action_isInduction_of_proper_source_target`: coarse
  charts on which the full isotropy group acts linearly, all arrows retained.
* `TauCeti.Diffeology.exists_linear_quotient_isInduction_of_proper_source_target`: coarse charts
  modelled on quotients of open sets by finite linear groups, the image of the isotropy group with
  the ineffective arrows as kernel.
* `CategoryTheory.Functor.dSmooth_isomorphismClasses_map`: functors smooth on objects induce
  smooth coarse maps.
* `CategoryTheory.Functor.isInduction_isomorphismClasses_map_of_isLocalDiffeomorph`: full functors
  between groupoids with local-diffeomorphism object maps induce coarse inductions.
* `CategoryTheory.Functor.isSubduction_isomorphismClasses_map_of_isLocalDiffeomorph`: essentially
  surjective functors with local-diffeomorphism object maps induce coarse subductions.

## References

* I. Moerdijk, *Orbifolds as groupoids: an introduction*, Section 2, for the local isotropy charts
  of a proper étale groupoid.
* P. Iglesias-Zemmour, Y. Karshon and M. Zadka, *Orbifolds as diffeologies*, Trans. Amer. Math.
  Soc. **362** (2010), for orbifold diffeologies locally modelled on finite quotients.
* P. Iglesias-Zemmour, *Diffeology*, Mathematical Surveys and Monographs **185**, American
  Mathematical Society (2013), Chapter 1, for inductions and quotient diffeologies.
-/

public noncomputable section

open CategoryTheory Function Set Topology MulAction
open scoped Manifold ContDiff

namespace TauCeti.Diffeology

local macro:max "𝔼" noWs n:superscript(term) : term =>
  `(EuclideanSpace ℝ (Fin $(⟨n.raw[0]⟩)))

section Transport

variable {C : Type*} [Groupoid C] [DiffeologicalSpace C] {U : Set C} {r : Setoid U}
  {φ : Quotient r → Quotient (isIsomorphicSetoid C)}

/-- **Open pieces of the coarse diffeology.** Let `U` be a D-open set of objects of a groupoid and
`r` a relation on `U` relating any two objects joined by an arrow. Suppose every arrow
`y ⟶ u` with `u ∈ U` extends to a smooth local transport: a map `τ` with `τ y = u`, smooth on a
D-open neighbourhood `V` of `y`, with an arrow `z ⟶ τ z` for every `z ∈ V`. Then a map
`U / r → C / ≅` sending the class of each `y` to its isomorphism class is an induction: a map into
`U / r` is a plot exactly when its image in the coarse space is a plot. -/
theorem isInduction_of_mk_eq_isomorphismClassesMk
    (hU : IsOpen[_root_.Diffeology.dTopology] U)
    (htr : ∀ ⦃y u : C⦄, (y ⟶ u) → u ∈ U → ∃ V : Set C, IsOpen[_root_.Diffeology.dTopology] V ∧
      y ∈ V ∧ ∃ τ : C → C, τ y = u ∧ _root_.Diffeology.DSmooth (V.domRestrict τ) ∧
        ∀ z ∈ V, Nonempty (z ⟶ τ z))
    (hr : ∀ y y' : U, Nonempty ((y : C) ⟶ y') → r y y')
    (hφ : ∀ y, φ (Quotient.mk r y) = Quotient.mk (isIsomorphicSetoid C) (y : C)) :
    IsInduction φ where
  injective := injective_of_mk_eq_isomorphismClassesMk hr hφ
  isPlot_iff {n p} := by
    have hcomp : φ ∘ Quotient.mk r = Quotient.mk (isIsomorphicSetoid C) ∘ Subtype.val := funext hφ
    have hφs : _root_.Diffeology.DSmooth φ := ((isSubduction_quotient_mk r).dSmooth_iff φ).mpr
      (hcomp ▸ (dSmooth_quotient_mk _).comp dSmooth_subtype_val)
    refine ⟨fun hp ↦ hφs n p hp, fun hp ↦ ?_⟩
    refine (isPlot_quotient_iff r).mpr (locallyLifts_iff.mpr fun z _ ↦ ?_)
    -- Near `z`, the image of `p` in the coarse space lifts to a plot `ℓ` of the objects.
    obtain ⟨v, hv, hzv, -, ℓ, hℓ, hℓp⟩ :=
      locallyLifts_iff.mp ((isPlot_quotient_iff _).mp hp) z (mem_univ z)
    obtain ⟨u, hu⟩ := Quotient.exists_rep (p z)
    -- An arrow from `ℓ z` to a representative `u ∈ U` of `p z` has a smooth local transport `τ`.
    obtain ⟨f⟩ : Nonempty (ℓ z ⟶ (u : C)) :=
      isomorphismClassesMk_eq_iff.mp ((hℓp hzv).trans (by rw [Function.comp_apply, ← hu, hφ]))
    obtain ⟨V, hV, hzV, τ, hτ, hτs, hτV⟩ := htr f u.property
    -- `τ ∘ ℓ` is a plot near `z` passing through `u`, so it lands in the open set `U` near `z`.
    let : TopologicalSpace C := _root_.Diffeology.dTopology
    have hw : IsOpen (v ∩ ℓ ⁻¹' V) := (hℓ.continuousOn hv).isOpen_inter_preimage hv hV
    have hτℓ : IsPlotOn (v ∩ ℓ ⁻¹' V) (τ ∘ ℓ) := hℓ.comp_inter_preimage hτs
    have hw' : IsOpen (v ∩ ℓ ⁻¹' V ∩ (τ ∘ ℓ) ⁻¹' U) :=
      (hτℓ.continuousOn hw).isOpen_inter_preimage hw hU
    classical
    let lift : 𝔼ⁿ → U := fun y ↦ if h : τ (ℓ y) ∈ U then ⟨τ (ℓ y), h⟩ else u
    have hlift : ∀ y ∈ v ∩ ℓ ⁻¹' V ∩ (τ ∘ ℓ) ⁻¹' U, (lift y : C) = τ (ℓ y) := fun y hy ↦ by
      simp [lift, show τ (ℓ y) ∈ U from hy.2]
    refine ⟨_, hw', ⟨⟨hzv, hzV⟩, by simp [hτ]⟩, subset_univ _, lift,
      isPlotOn_subtype_iff.mpr ((hτℓ.mono inter_subset_left).congr fun y hy ↦ (hlift y hy).symm),
      fun y hy ↦ injective_of_mk_eq_isomorphismClassesMk hr hφ ?_⟩
    -- Transport along `τ` does not change isomorphism classes.
    rw [Function.comp_apply, hφ, hlift y hy, ← Function.comp_apply (f := φ), ← hℓp hy.1.1,
      Function.comp_apply, isomorphismClassesMk_eq_iff]
    exact (hτV _ hy.1.2).map Groupoid.inv

/-- Under the hypotheses of `TauCeti.Diffeology.isInduction_of_mk_eq_isomorphismClassesMk`, the
image of `U / r` in the coarse space, the set of classes meeting `U`, is open for the
D-topology. -/
theorem isOpen_range_of_mk_eq_isomorphismClassesMk
    (hU : IsOpen[_root_.Diffeology.dTopology] U)
    (htr : ∀ ⦃y u : C⦄, (y ⟶ u) → u ∈ U → ∃ V : Set C, IsOpen[_root_.Diffeology.dTopology] V ∧
      y ∈ V ∧ ∃ τ : C → C, τ y = u ∧ _root_.Diffeology.DSmooth (V.domRestrict τ) ∧
        ∀ z ∈ V, Nonempty (z ⟶ τ z))
    (hφ : ∀ y, φ (Quotient.mk r y) = Quotient.mk (isIsomorphicSetoid C) (y : C)) :
    IsOpen[_root_.Diffeology.dTopology] (range φ) := by
  have hcomp : φ ∘ Quotient.mk r = Quotient.mk (isIsomorphicSetoid C) ∘ Subtype.val := funext hφ
  have hrange : range φ = Quotient.mk (isIsomorphicSetoid C) '' U := by
    rw [← (Quotient.mk_surjective (s := r)).range_comp, hcomp, range_comp, Subtype.range_coe]
  -- The D-topology of the quotient diffeology is coinduced from the D-topology of the objects.
  have htop : (_root_.Diffeology.dTopology : TopologicalSpace (Quotient (isIsomorphicSetoid C))) =
      .coinduced (Quotient.mk _) _root_.Diffeology.dTopology :=
    dTopology_coinducedDiffeology _
  rw [hrange, htop, isOpen_coinduced]
  let : TopologicalSpace C := _root_.Diffeology.dTopology
  refine isOpen_iff_forall_mem_open.mpr fun y ⟨u, huU, hu⟩ ↦ ?_
  -- Near `y`, a smooth local transport moves objects into `U` without changing their classes.
  obtain ⟨f⟩ := isomorphismClassesMk_eq_iff.mp hu.symm
  obtain ⟨V, hV, hyV, τ, hτ, hτs, hτV⟩ := htr f huU
  refine ⟨V ∩ τ ⁻¹' U, fun z hz ↦ ⟨τ z, hz.2, isomorphismClassesMk_eq_iff.mpr
      ((hτV z hz.1).map Groupoid.inv)⟩,
    (continuousOn_dTopology_of_dSmooth_domRestrict hV hτs).isOpen_inter_preimage hV hU, hyV, ?_⟩
  rw [mem_preimage, hτ]
  exact huU

/-- **Inductions of quotients into the coarse diffeology.** Let `f : X → C` be an induction onto a
D-open set of objects of a groupoid and `r` a relation on `X` relating any two points whose images
are joined by an arrow. Suppose every arrow into the image of `f` extends to a smooth local
transport, as in `TauCeti.Diffeology.isInduction_of_mk_eq_isomorphismClassesMk`. Then a map
`X / r → C / ≅` sending the class of each `y` to the isomorphism class of `f y` is an induction. -/
theorem isInduction_of_mk_eq_isomorphismClassesMk_comp {X : Type*} [DiffeologicalSpace X]
    {f : X → C} {r : Setoid X} {φ : Quotient r → Quotient (isIsomorphicSetoid C)}
    (hf : IsInduction f) (hU : IsOpen[_root_.Diffeology.dTopology] (range f))
    (htr : ∀ ⦃y u : C⦄, (y ⟶ u) → u ∈ range f → ∃ V : Set C,
      IsOpen[_root_.Diffeology.dTopology] V ∧ y ∈ V ∧ ∃ τ : C → C, τ y = u ∧
        _root_.Diffeology.DSmooth (V.domRestrict τ) ∧ ∀ z ∈ V, Nonempty (z ⟶ τ z))
    (hr : ∀ y y' : X, Nonempty (f y ⟶ f y') → r y y')
    (hφ : ∀ y, φ (Quotient.mk r y) = Quotient.mk (isIsomorphicSetoid C) (f y)) :
    IsInduction φ := by
  -- Transport `r` to the image of `f` and apply the criterion for sets of objects.
  let ψ := hf.toDSmoothEquivRange
  let e := ψ.quotientCongr (s := r) (t := r.comap ψ.symm) fun a b ↦ by
    simp only [Setoid.comap_rel, DSmoothEquiv.symm_apply_apply]
  have he : φ = (φ ∘ e.symm) ∘ e := by
    rw [Function.comp_assoc, DSmoothEquiv.symm_comp_self, Function.comp_id]
  rw [he]
  refine (isInduction_of_mk_eq_isomorphismClassesMk hU htr (fun y y' h ↦ ?_) fun y ↦ ?_).comp
    e.isInduction
  · rw [Setoid.comap_rel]
    apply hr
    rwa [hf.apply_toDSmoothEquivRange_symm, hf.apply_toDSmoothEquivRange_symm]
  · rw [Function.comp_apply, DSmoothEquiv.quotientCongr_symm_mk, hφ,
      hf.apply_toDSmoothEquivRange_symm]

/-- Under the hypotheses of `TauCeti.Diffeology.isInduction_of_mk_eq_isomorphismClassesMk_comp`,
the image of `X / r` in the coarse space, the set of classes meeting the image of `f`, is open for
the D-topology. Neither `f` nor `r` needs to satisfy any further condition. -/
theorem isOpen_range_of_mk_eq_isomorphismClassesMk_comp {X : Type*} {f : X → C} {r : Setoid X}
    {φ : Quotient r → Quotient (isIsomorphicSetoid C)}
    (hU : IsOpen[_root_.Diffeology.dTopology] (range f))
    (htr : ∀ ⦃y u : C⦄, (y ⟶ u) → u ∈ range f → ∃ V : Set C,
      IsOpen[_root_.Diffeology.dTopology] V ∧ y ∈ V ∧ ∃ τ : C → C, τ y = u ∧
        _root_.Diffeology.DSmooth (V.domRestrict τ) ∧ ∀ z ∈ V, Nonempty (z ⟶ τ z))
    (hφ : ∀ y, φ (Quotient.mk r y) = Quotient.mk (isIsomorphicSetoid C) (f y)) :
    IsOpen[_root_.Diffeology.dTopology] (range φ) := by
  -- Both `φ` and the map induced by the inclusion of `range f` have image the classes of `f`.
  let φU : Quotient ((isIsomorphicSetoid C).comap ((↑) : range f → C)) →
      Quotient (isIsomorphicSetoid C) :=
    Quotient.map Subtype.val fun _ _ h ↦ h
  have hrange : range φ = range φU := by
    rw [← Quotient.mk_surjective.range_comp φ, ← Quotient.mk_surjective.range_comp φU,
      show φ ∘ Quotient.mk r = Quotient.mk _ ∘ f from funext hφ,
      show φU ∘ Quotient.mk _ = Quotient.mk _ ∘ ((↑) : range f → C) from
        funext fun _ ↦ Quotient.map_mk _ _ _, range_comp,
      range_comp, Subtype.range_coe]
  rw [hrange]
  exact isOpen_range_of_mk_eq_isomorphismClassesMk hU htr fun _ ↦ rfl

end Transport

section LocalTransport

variable {E E' H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H] {J : ModelWithCorners ℝ E' H}
  {C : Type*} [Quiver C] [TopologicalSpace C] [ChartedSpace E C]
  [DiffeologicalSpace C] [IsContMDiffCompatible E C]
  [TopologicalSpace (Quiver.Total C)] [ChartedSpace H (Quiver.Total C)]

/-- If the source is a smooth local diffeomorphism and the target is smooth, then following a
local inverse of the source through an arrow `y ⟶ u` and then the target is a smooth local
transport from `y` to `u`. -/
private theorem exists_transport
    (hs : IsLocalDiffeomorph J 𝓘(ℝ, E) ∞ (Quiver.Total.left : Quiver.Total C → C))
    (ht : ContMDiff J 𝓘(ℝ, E) ∞ (Quiver.Total.right : Quiver.Total C → C))
    ⦃y u : C⦄ (f : y ⟶ u) :
    ∃ V : Set C, IsOpen[_root_.Diffeology.dTopology] V ∧ y ∈ V ∧ ∃ τ : C → C, τ y = u ∧
      _root_.Diffeology.DSmooth (V.domRestrict τ) ∧ ∀ z ∈ V, Nonempty (z ⟶ τ z) := by
  have ha := hs ⟨y, u, f⟩
  -- Every arrow `b` with source `z` gives an arrow from `z` to the target of `b`.
  have harrow (z : C) (b : Quiver.Total C) (hb : b.left = z) : Nonempty (z ⟶ b.right) := by
    obtain ⟨_, _, g⟩ := b
    exact hb ▸ ⟨g⟩
  refine ⟨ha.localInverse.source, ha.localInverse_open_source.mono dTopology_le,
    ha.localInverse_mem_source, fun z ↦ (ha.localInverse z).right,
    congrArg Quiver.Total.right (ha.localInverse_left_inv ha.localInverse_mem_target),
    (ht.comp_contMDiffOn ha.contMDiffOn_localInverse).dSmooth_domRestrict,
    fun z hz ↦ harrow z _ (ha.localInverse_right_inv hz)⟩

end LocalTransport

section Manifold

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {C : Type*} [Groupoid C] [TopologicalSpace C] [ChartedSpace E C] [IsManifold 𝓘(ℝ, E) ∞ C]
  [DiffeologicalSpace C] [IsContMDiffCompatible E C]
  [TopologicalSpace (Quiver.Total C)] [ChartedSpace E' (Quiver.Total C)]

/-- **Finite quotient charts of the coarse diffeology of a proper étale groupoid.** Let `C` be a
groupoid whose objects and total arrows are smooth manifolds, with source and target smooth local
diffeomorphisms, continuous units and composition, Hausdorff arrows and proper source-target map,
and give the objects their manifold diffeology. Every object `x` has an open neighbourhood `U` with
a continuous action of the isotropy group `Aut x`, which is finite by
`TauCeti.finite_hom_of_proper_source_target`, and a fully faithful functor
`Aut x ⋉ U ⥤ C` that is the inclusion on objects, such that the map `U / Aut x → C / ≅` sending
the orbit of `y` to its isomorphism class is an induction and an open embedding. So the coarse
diffeology is glued from the quotient diffeologies of the finite isotropy charts `U / Aut x`. -/
theorem exists_isotropy_action_isInduction_of_proper_source_target [T2Space (Quiver.Total C)]
    (hp : IsProperMap (fun a : Quiver.Total C ↦ (a.left, a.right)))
    (hs : IsLocalDiffeomorph 𝓘(ℝ, E') 𝓘(ℝ, E) ∞ (Quiver.Total.left : Quiver.Total C → C))
    (ht : IsLocalDiffeomorph 𝓘(ℝ, E') 𝓘(ℝ, E) ∞ (Quiver.Total.right : Quiver.Total C → C))
    (hu : Continuous fun y : C ↦ (⟨y, y, 𝟙 y⟩ : Quiver.Total C))
    (hc : Continuous fun p : {p : Quiver.Total C × Quiver.Total C // p.1.right = p.2.left} ↦
      p.val.1.comp p.val.2 p.property)
    (x : C) :
    ∃ (U : Set C) (_ : x ∈ U) (_ : MulAction (Aut x) U) (F : ActionCategory (Aut x) U ⥤ C)
      (φ : orbitRel.Quotient (Aut x) U → Quotient (isIsomorphicSetoid C)),
      IsOpen U ∧ (∀ g : Aut x, Continuous fun y : U ↦ g • y) ∧
      (∀ a, F.obj a = (a.back : C)) ∧ F.Full ∧ F.Faithful ∧
      (∀ y, φ (Quotient.mk _ y) = Quotient.mk (isIsomorphicSetoid C) (y : C)) ∧
      IsInduction φ ∧ IsOpenEmbedding φ := by
  obtain ⟨U, hxU, _, F, hU, hact, hF, hfull, hfaith, -, -⟩ :=
    exists_isotropy_action_of_proper_source_target hp hs.isLocalHomeomorph ht.isLocalHomeomorph
      hu hc x
  -- Since `F` is full and the inclusion on objects, orbits in `U` are isomorphism classes in `C`.
  have hback (y : U) : (ActionCategory.objEquiv (Aut x) U y).back = y :=
    (ActionCategory.objEquiv (Aut x) U).left_inv y
  have hr (y y' : U) : orbitRel (Aut x) U y y' ↔ Nonempty ((y : C) ⟶ y') := by
    rw [ActionCategory.orbitRel_iff_isIsomorphic_obj_of_full F, hF, hF, hback, hback,
      Groupoid.isIsomorphic_iff_nonempty_hom]
  let φ : orbitRel.Quotient (Aut x) U → Quotient (isIsomorphicSetoid C) :=
    Quotient.map Subtype.val fun y y' h ↦ Groupoid.isIsomorphic_iff_nonempty_hom.mpr
      ((hr y y').mp h)
  have hφ (y : U) : φ (Quotient.mk _ y) = Quotient.mk (isIsomorphicSetoid C) (y : C) := rfl
  refine ⟨U, hxU, inferInstance, F, φ, hU, hact, hF, hfull, hfaith, hφ,
    isInduction_of_mk_eq_isomorphismClassesMk
      ((_root_.Diffeology.IsDTopologyCompatible.dTop_eq C).symm ▸ hU)
      (fun _ _ f _ ↦ exists_transport hs ht.contMDiff f) (fun y y' ↦ (hr y y').mpr) hφ,
    isOpenEmbedding_of_mk_eq_isomorphismClassesMk hU hs.contMDiff.continuous ht.isOpenMap
      (fun y y' ↦ (hr y y').mpr) hφ⟩

end Manifold

section LinearQuotient

variable {E E' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [DiffeologicalSpace E] [_root_.Diffeology.IsContDiffCompatible E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {C : Type*} [Groupoid C] [TopologicalSpace C] [ChartedSpace E C] [IsManifold 𝓘(ℝ, E) ∞ C]
  [DiffeologicalSpace C] [IsContMDiffCompatible E C]
  [TopologicalSpace (Quiver.Total C)] [ChartedSpace E' (Quiver.Total C)]

/-- **Retained-arrow linear charts of the coarse diffeology.** Under the hypotheses of
`TauCeti.Diffeology.exists_isotropy_action_isInduction_of_proper_source_target`, with an inner
product on the model space `E`, every object `x` has a coarse chart on which its full isotropy
group acts linearly: there are a continuous representation `σ` of `Aut x` on `E`, an open subset
`B` of `E` containing `0` on which `Aut x` acts through `σ`, and an induction `B / Aut x → C / ≅`
with D-open image sending the orbit of `0` to the class of `x`.

Every isotropy arrow is kept as a label, and `σ g` is the identity exactly when the arrow `g` is
ineffective, that is, induces the identity germ at `x`. -/
theorem exists_linear_isotropy_action_isInduction_of_proper_source_target
    [T2Space (Quiver.Total C)]
    (hp : IsProperMap (fun a : Quiver.Total C ↦ (a.left, a.right)))
    (hs : IsLocalDiffeomorph 𝓘(ℝ, E') 𝓘(ℝ, E) ∞ (Quiver.Total.left : Quiver.Total C → C))
    (ht : IsLocalDiffeomorph 𝓘(ℝ, E') 𝓘(ℝ, E) ∞ (Quiver.Total.right : Quiver.Total C → C))
    (hu : Continuous fun y : C ↦ (⟨y, y, 𝟙 y⟩ : Quiver.Total C))
    (hc : Continuous fun p : {p : Quiver.Total C × Quiver.Total C // p.1.right = p.2.left} ↦
      p.val.1.comp p.val.2 p.property)
    (x : C) :
    ∃ (σ : ContRepresentation ℝ (Aut x) E) (B : TopologicalSpace.Opens E)
      (_ : MulAction (Aut x) B) (z : B)
      (φ : orbitRel.Quotient (Aut x) B → Quotient (isIsomorphicSetoid C)),
      (z : E) = 0 ∧ (∀ (g : Aut x) (v : B), (g • v : B).val = σ g v) ∧
      (∀ g : Aut x, σ g = 1 ↔ (⟨x, x, g.asIso.hom⟩ : Quiver.Total C) ∈ ineffectiveArrows C) ∧
      φ (Quotient.mk _ z) = Quotient.mk _ x ∧ IsInduction φ ∧
      IsOpen[_root_.Diffeology.dTopology] (range φ) := by
  obtain ⟨_, σ, -, B, _, f, z, F, -, -, hz, hfz, hsmul, -, hfopen, hfdiff, -, hF, _, -, hbopen,
    -, hcentre⟩ := exists_linear_ball_isotropy_chart (I := 𝓘(ℝ, E)) (n := ∞) hp hs ht hu hc
      (by simp) x Filter.univ_mem
  have hobj (b : B) : F.obj (ActionCategory.objEquiv (Aut x) B b) = f b :=
    (hF _).trans (congrArg f ((ActionCategory.objEquiv (Aut x) B).left_inv b))
  -- Since `F` is full, orbits in `B` are the isomorphism classes of `C` met by the chart.
  have hr (v w : B) : orbitRel (Aut x) B v w ↔ Nonempty (f v ⟶ f w) := by
    rw [ActionCategory.orbitRel_iff_isIsomorphic_obj_of_full F, hobj, hobj]
    exact Groupoid.isIsomorphic_iff_nonempty_hom
  let φ : orbitRel.Quotient (Aut x) B → Quotient (isIsomorphicSetoid C) :=
    Quotient.lift (fun v ↦ Quotient.mk _ (f v)) fun v w h ↦
      isomorphismClassesMk_eq_iff.mpr ((hr v w).mp h)
  have hU : IsOpen[_root_.Diffeology.dTopology] (range f) := by
    rw [_root_.Diffeology.IsDTopologyCompatible.dTop_eq C]
    exact hfopen.isOpen_range
  have htr : ∀ ⦃y u : C⦄, (y ⟶ u) → u ∈ range f → _ :=
    fun _ _ a _ ↦ exists_transport hs ht.contMDiff a
  refine ⟨σ, B, inferInstance, z, φ, hz, hsmul, fun g ↦ ?_, congrArg _ hfz,
    isInduction_of_mk_eq_isomorphismClassesMk_comp (hfdiff.isInduction hfopen.injective) hU htr
      (fun v w ↦ (hr v w).mpr) fun _ ↦ rfl,
    isOpen_range_of_mk_eq_isomorphismClassesMk_comp hU htr fun _ ↦ rfl⟩
  -- The arrows labelled `g` are parametrized by their sources near `z`, so the arrow `g` is
  -- ineffective exactly when its label fixes every point near `z`.
  have hlr (v : B) : (⟨_, _, F.map ((ActionCategory.totalEquiv (Aut x) B).symm (g, v)).hom⟩ :
      Quiver.Total C).left = (⟨_, _, F.map ((ActionCategory.totalEquiv (Aut x) B).symm
        (g, v)).hom⟩ : Quiver.Total C).right ↔ g • v = v := by
    simp only [ActionCategory.totalEquiv_symm_apply_left,
      ActionCategory.totalEquiv_symm_apply_right, hobj, hfopen.injective.eq_iff]
    exact eq_comm
  rw [← hcentre g, mem_ineffectiveArrows_iff, ← (hbopen g).map_nhds_eq, Filter.eventually_map,
    Filter.eventually_congr (.of_forall hlr), σ.map_eq_one_iff_mem_germKernel hsmul (z := z)]
  exact MulAction.mem_germKernel

/-- **Linear quotient charts of the coarse diffeology of a proper étale groupoid.** Under the
hypotheses of `TauCeti.Diffeology.exists_isotropy_action_isInduction_of_proper_source_target`,
with an inner product on the model space `E`, every object `x` has a coarse chart modelled on a
finite linear quotient: there are a homomorphism `ρ` from the isotropy group `Aut x` to the general
linear group of `E` with finite image `ρ.range` (since `Aut x` is finite, by
`TauCeti.finite_aut_of_proper_source_target`), an open subset `B` of `E` containing `0` and
invariant under `ρ.range`, and an induction `B / ρ.range → C / ≅` with D-open image sending
the orbit of `0` to the class of `x`. So the coarse diffeology is locally diffeomorphic to
quotients of open subsets of `E` by finite subgroups of its general linear group.

An isotropy arrow `g` lies in the kernel of `ρ` exactly when it is ineffective, that is, induces
the identity germ at `x`. For a topological groupoid these arrows form the ineffective kernel
`TauCeti.ineffectiveKernel` at `x`, so the faithful linear group `ρ.range` is isomorphic to the
quotient of `Aut x` by it, which is the isotropy group of `x` in the effective quotient
(`TauCeti.quotientIneffectiveKernelMulEquivAut`). -/
theorem exists_linear_quotient_isInduction_of_proper_source_target [T2Space (Quiver.Total C)]
    (hp : IsProperMap (fun a : Quiver.Total C ↦ (a.left, a.right)))
    (hs : IsLocalDiffeomorph 𝓘(ℝ, E') 𝓘(ℝ, E) ∞ (Quiver.Total.left : Quiver.Total C → C))
    (ht : IsLocalDiffeomorph 𝓘(ℝ, E') 𝓘(ℝ, E) ∞ (Quiver.Total.right : Quiver.Total C → C))
    (hu : Continuous fun y : C ↦ (⟨y, y, 𝟙 y⟩ : Quiver.Total C))
    (hc : Continuous fun p : {p : Quiver.Total C × Quiver.Total C // p.1.right = p.2.left} ↦
      p.val.1.comp p.val.2 p.property)
    (x : C) :
    ∃ (ρ : Aut x →* (E →L[ℝ] E)ˣ) (B : SubMulAction ρ.range E) (h₀ : (0 : E) ∈ B)
      (φ : orbitRel.Quotient ρ.range B → Quotient (isIsomorphicSetoid C)), Finite ρ.range ∧
      (∀ g : Aut x, ρ g = 1 ↔ (⟨x, x, g.asIso.hom⟩ : Quiver.Total C) ∈ ineffectiveArrows C) ∧
      IsOpen (B : Set E) ∧ φ (Quotient.mk _ ⟨0, h₀⟩) = Quotient.mk _ x ∧ IsInduction φ ∧
      IsOpen[_root_.Diffeology.dTopology] (range φ) := by
  obtain ⟨σ, B, _, z, φ, hz, hsmul, hker, hφx, hφ, hφo⟩ :=
    exists_linear_isotropy_action_isInduction_of_proper_source_target hp hs ht hu hc x
  let ρ : Aut x →* (E →L[ℝ] E)ˣ := σ.toMonoidHom.toHomUnits
  -- The linear group `ρ.range` acts on `E` through the representation `σ`.
  -- This holds by definition: the subgroup action is that of the unit `ρ g`, whose underlying
  -- linear map is `σ g`.
  have hρ (g : Aut x) (v : E) : (⟨ρ g, g, rfl⟩ : ρ.range) • v = σ g v := rfl
  let Bs : SubMulAction ρ.range E :=
    { carrier := B
      smul_mem' := by
        rintro ⟨_, g, rfl⟩ v hv
        rw [hρ, ← hsmul g ⟨v, hv⟩]
        exact (g • (⟨v, hv⟩ : B)).property }
  have h₀ : (0 : E) ∈ Bs := hz ▸ z.property
  -- `Bs` and `B` are the same subspace of `E`, with the same orbits.
  let ι : DSmoothEquiv Bs B :=
    ⟨Equiv.subtypeEquivRight fun _ ↦ Iff.rfl, dSmooth_subtype_val.subtype_mk _,
      dSmooth_subtype_val.subtype_mk _⟩
  have hι (v : Bs) : (ι v : E) = v := rfl
  have hrel (v w : Bs) : orbitRel ρ.range Bs v w ↔ orbitRel (Aut x) B (ι v) (ι w) := by
    rw [orbitRel_apply, orbitRel_apply, mem_orbit_iff, mem_orbit_iff]
    constructor
    · rintro ⟨⟨_, g, rfl⟩, hg⟩
      exact ⟨g, Subtype.ext (by rw [hsmul, hι, hι, ← hρ]; exact congrArg Subtype.val hg)⟩
    · rintro ⟨g, hg⟩
      refine ⟨⟨ρ g, g, rfl⟩, Subtype.ext ?_⟩
      rw [SubMulAction.val_smul, hρ, ← hι w, ← hsmul g (ι w)]
      exact congrArg Subtype.val hg
  let e := ι.quotientCongr hrel
  have := finite_aut_of_proper_source_target hp hs.isLocalHomeomorph x
  refine ⟨ρ, Bs, h₀, φ ∘ e, .of_surjective _ ρ.rangeRestrict_surjective, fun g ↦ ?_, B.isOpen,
    ?_, hφ.comp e.isInduction, ?_⟩
  · rw [← hker, ← Units.val_eq_one, MonoidHom.coe_toHomUnits, ContRepresentation.toMonoidHom_apply]
  · rw [Function.comp_apply, DSmoothEquiv.quotientCongr_mk,
      show ι ⟨0, h₀⟩ = z from Subtype.ext ((hι _).trans hz.symm), hφx]
  · rw [range_comp, EquivLike.range_eq_univ, image_univ]
    exact hφo

end LinearQuotient

end TauCeti.Diffeology

universe v u

namespace CategoryTheory.Functor

open TauCeti TauCeti.Diffeology

section Smooth

variable {C D : Type u} [Category.{v} C] [Category.{v} D]
  [DiffeologicalSpace C] [DiffeologicalSpace D]

/-- A functor smooth on objects induces a smooth map on isomorphism classes with their quotient
diffeologies. This is the diffeological analogue of
`CategoryTheory.Functor.continuous_isomorphismClasses_map`. -/
theorem dSmooth_isomorphismClasses_map (F : C ⥤ D) (hF : _root_.Diffeology.DSmooth F.obj) :
    _root_.Diffeology.DSmooth (X := _root_.Quotient (isIsomorphicSetoid C))
      (Y := _root_.Quotient (isIsomorphicSetoid D)) (isomorphismClasses.map F.toCatHom) :=
  ((isSubduction_quotient_mk (isIsomorphicSetoid C)).dSmooth_iff _).mpr
    (F.isomorphismClasses_map_comp_mk.symm ▸ (dSmooth_quotient_mk _).comp hF)

end Smooth

section Refinement

variable {E E' A H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup A] [NormedSpace ℝ A] [TopologicalSpace H] {J : ModelWithCorners ℝ A H}
  {C D : Type u} [Category.{v} C] [Category.{v} D] [IsGroupoid D]
  [TopologicalSpace C] [ChartedSpace E C]
  [DiffeologicalSpace C] [IsContMDiffCompatible E C]
  [TopologicalSpace D] [ChartedSpace E' D]
  [DiffeologicalSpace D] [IsContMDiffCompatible E' D]
  [TopologicalSpace (Quiver.Total D)] [ChartedSpace H (Quiver.Total D)]

/-- Lift an object plot locally through the object map, after transport along a chosen arrow.
The equality is only on coarse classes, so ineffective arrows are immaterial. -/
private theorem exists_coarse_plot_lift (F : C ⥤ D)
    (hF : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ F.obj)
    (hs : IsLocalDiffeomorph J 𝓘(ℝ, E') ∞ (Quiver.Total.left : Quiver.Total D → D))
    (ht : ContMDiff J 𝓘(ℝ, E') ∞ (Quiver.Total.right : Quiver.Total D → D))
    {n : ℕ} {v : Set (EuclideanSpace ℝ (Fin n))} (hv : IsOpen v)
    {ℓ : EuclideanSpace ℝ (Fin n) → D} (hℓ : IsPlotOn v ℓ)
    {z : EuclideanSpace ℝ (Fin n)} (hzv : z ∈ v) (x : C) (e : ℓ z ≅ F.obj x) :
    ∃ w, IsOpen w ∧ z ∈ w ∧ w ⊆ v ∧ ∃ lift : EuclideanSpace ℝ (Fin n) → C,
      IsPlotOn w lift ∧ ∀ y ∈ w,
        _root_.Quotient.mk (isIsomorphicSetoid D) (F.obj (lift y)) =
          _root_.Quotient.mk (isIsomorphicSetoid D) (ℓ y) := by
  obtain ⟨V, hV, hzV, τ, hτ, hτs, hτV⟩ :=
    TauCeti.Diffeology.exists_transport hs ht e.hom
  let k := hF x
  have hτℓ := hℓ.comp_inter_preimage hτs
  have hlift := hτℓ.comp_inter_preimage k.contMDiffOn_localInverse.dSmooth_domRestrict
  have hW : IsOpen[_root_.Diffeology.dTopology] k.localInverse.source :=
    k.localInverse_open_source.mono dTopology_le
  -- Use the D-topology for plot continuity, retaining the original manifold topology in `k`.
  have hw : IsOpen (v ∩ ℓ ⁻¹' V) :=
    @ContinuousOn.isOpen_inter_preimage _ _ _ _root_.Diffeology.dTopology _ _ _
      (hℓ.continuousOn hv) hv hV
  have hw' : IsOpen (v ∩ ℓ ⁻¹' V ∩ (τ ∘ ℓ) ⁻¹' k.localInverse.source) :=
    @ContinuousOn.isOpen_inter_preimage _ _ _ _root_.Diffeology.dTopology _ _ _
      (hτℓ.continuousOn hw) hw hW
  have hzw : τ (ℓ z) ∈ k.localInverse.source := by
    rw [hτ]
    exact k.localInverse_mem_source
  refine ⟨_, hw', ⟨⟨hzv, hzV⟩, hzw⟩, fun _ hy ↦ hy.1.1,
    k.localInverse ∘ τ ∘ ℓ, hlift, ?_⟩
  intro y hy
  exact (congrArg (_root_.Quotient.mk (isIsomorphicSetoid D))
    (k.localInverse_right_inv hy.2)).trans <|
    _root_.Quotient.sound ⟨(asIso (hτV (ℓ y) hy.1.2).some).symm⟩

/-- A full functor from a groupoid with local-diffeomorphism object map into an étale smooth
groupoid induces an induction on coarse diffeologies. It need not be faithful or essentially
surjective. Thus its coarse image has exactly the subspace diffeology, even when distinct isotropy
arrows have the same image. -/
theorem isInduction_isomorphismClasses_map_of_isLocalDiffeomorph [IsGroupoid C] (F : C ⥤ D)
    [F.Full]
    (hF : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ F.obj)
    (hs : IsLocalDiffeomorph J 𝓘(ℝ, E') ∞ (Quiver.Total.left : Quiver.Total D → D))
    (ht : ContMDiff J 𝓘(ℝ, E') ∞ (Quiver.Total.right : Quiver.Total D → D)) :
    IsInduction (X := _root_.Quotient (isIsomorphicSetoid D))
      (Y := _root_.Quotient (isIsomorphicSetoid C)) (isomorphismClasses.map F.toCatHom :
      _root_.Quotient (isIsomorphicSetoid C) → _root_.Quotient (isIsomorphicSetoid D)) := by
  let : F.ReflectsIsomorphisms := { reflects _ _ := by infer_instance }
  refine ⟨F.isomorphismClasses_map_injective, ?_⟩
  intro n p
  refine ⟨fun hp ↦ F.dSmooth_isomorphismClasses_map hF.contMDiff.dSmooth n p hp, fun hp ↦ ?_⟩
  refine (isPlot_quotient_iff _).mpr (locallyLifts_iff.mpr fun z _ ↦ ?_)
  obtain ⟨v, hv, hzv, -, ℓ, hℓ, hℓp⟩ :=
    locallyLifts_iff.mp ((isPlot_quotient_iff _).mp hp) z (mem_univ z)
  obtain ⟨x, hx⟩ := _root_.Quotient.exists_rep (p z)
  have heq : _root_.Quotient.mk (isIsomorphicSetoid D) (ℓ z) =
      _root_.Quotient.mk _ (F.obj x) := by
    rw [← F.isomorphismClasses_map_mk, hx]
    exact hℓp hzv
  obtain ⟨e⟩ := _root_.Quotient.exact heq
  obtain ⟨w, hw, hzw, hwv, lift, hlift, hq⟩ :=
    exists_coarse_plot_lift F hF hs ht hv hℓ hzv x e
  refine ⟨w, hw, hzw, subset_univ _, lift, hlift, fun y hy ↦ ?_⟩
  apply F.isomorphismClasses_map_injective
  exact (F.isomorphismClasses_map_mk _).trans ((hq y hy).trans (hℓp (hwv hy)))

/-- An essentially surjective functor with local-diffeomorphism object map into an étale
smooth groupoid induces a subduction on coarse diffeologies. Thus smooth maps out of the
target coarse space descend along this map by `TauCeti.Diffeology.IsSubduction.dSmooth_iff`.
Neither fullness nor faithfulness is required. -/
theorem isSubduction_isomorphismClasses_map_of_isLocalDiffeomorph (F : C ⥤ D) [F.EssSurj]
    (hF : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ F.obj)
    (hs : IsLocalDiffeomorph J 𝓘(ℝ, E') ∞ (Quiver.Total.left : Quiver.Total D → D))
    (ht : ContMDiff J 𝓘(ℝ, E') ∞ (Quiver.Total.right : Quiver.Total D → D)) :
    IsSubduction (X := _root_.Quotient (isIsomorphicSetoid C))
      (Q := _root_.Quotient (isIsomorphicSetoid D)) (isomorphismClasses.map F.toCatHom :
      _root_.Quotient (isIsomorphicSetoid C) → _root_.Quotient (isIsomorphicSetoid D)) where
  surjective := F.isomorphismClasses_map_surjective
  dSmooth := F.dSmooth_isomorphismClasses_map hF.contMDiff.dSmooth
  locallyLifts {n p} hp := by
    refine locallyLifts_iff.mpr fun z _ ↦ ?_
    obtain ⟨v, hv, hzv, -, ℓ, hℓ, hℓp⟩ :=
      locallyLifts_iff.mp ((isPlot_quotient_iff _).mp hp) z (mem_univ z)
    obtain ⟨w, hw, hzw, hwv, lift, hlift, hq⟩ :=
      exists_coarse_plot_lift F hF hs ht hv hℓ hzv (F.objPreimage (ℓ z))
        (F.objObjPreimageIso (ℓ z)).symm
    refine ⟨w, hw, hzw, subset_univ _, _root_.Quotient.mk (isIsomorphicSetoid C) ∘ lift,
      hlift.dSmooth_comp (dSmooth_quotient_mk _), fun y hy ↦ ?_⟩
    exact (F.isomorphismClasses_map_mk _).trans ((hq y hy).trans (hℓp (hwv hy)))

end Refinement

end CategoryTheory.Functor
