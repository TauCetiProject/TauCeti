/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.AlgebraicGeometry.Chow.Degree
import TauCeti.AlgebraicGeometry.AlgebraicCycle.Principal.GenericFiber
import TauCeti.AlgebraicGeometry.AlgebraicCycle.Principal.Norm
import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.Basic
import TauCeti.Topology.LocallyFinite.Basic

/-!
# Proper pushforward on Chow groups

For a proper morphism `f : X ⟶ Y` over a field `k`, between schemes locally of finite type,
the residue-degree-weighted pushforward of cycles preserves rational equivalence. It induces
`ChowGroup.properPushforward k f : ChowGroup X n →+ ChowGroup Y n`, with identity and
composition laws, and preserves the degree of zero-cycle classes on proper schemes.

On each integral supporting subscheme of a rational equivalence, factor the morphism through
its scheme-theoretic image. When dimensions agree, the pushed principal cycle is the divisor
of the norm; when the dimension drops, it is zero. Properness ensures that the image supports
are closed and locally finite, including when the schemes are not quasi-compact. The same
construction shows that a locally finite sum of pushforwards of cycles rationally equivalent to
zero is rationally equivalent to zero (`Chow.mem_ratEquiv_of_forall_eq_finsum_map`).

## References

* W. Fulton, *Intersection Theory*, 2nd ed. (1998), Proposition 1.4 and Theorem 1.4.
* The Stacks Project, Section 42.20, [Tag 02S0](https://stacks.math.columbia.edu/tag/02S0).
-/

public section

open AlgebraicGeometry CategoryTheory Order

universe u

namespace TauCeti.AlgebraicGeometry.Chow

section LocallyOfFiniteType

variable (k : Type u) [Field k] {X Y Z : Scheme.{u}}
  [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))] [Z.Over (Spec (.of k))]
  [LocallyOfFiniteType (X ↘ Spec (.of k))] [LocallyOfFiniteType (Y ↘ Spec (.of k))]
  [LocallyOfFiniteType (Z ↘ Spec (.of k))]

namespace RatEquivFamily

variable {n : ℤ} (f : X ⟶ Y) [f.IsOver (Spec (.of k))] [IsProper f]
  (F : RatEquivFamily X n)

private abbrev ImageIndex :=
  {j : F.ι // topologicalKrullDim (F.i j ≫ f).image = topologicalKrullDim (F.W j)}

private noncomputable def imageNorm (j : F.ι) : (F.i j ≫ f).image.functionFieldˣ :=
  letI := (F.i j ≫ f).toImage.functionFieldMap.hom.toAlgebra
  Units.map (Algebra.norm (F.i j ≫ f).image.functionField) (F.r j)

private lemma range_image (j : F.ι) :
    Set.range (F.i j ≫ f).imageι = f '' Set.range (F.i j) := by
  rw [Scheme.Hom.range_imageι, (F.i j ≫ f).isClosedMap.isClosed_range.closure_eq]
  rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]

private lemma locallyFinite_image :
    LocallyFinite fun j : ImageIndex f F ↦ Set.range (F.i j.val ≫ f).imageι := by
  simp_rw [range_image]
  exact (F.locallyFinite.image_of_isClosedMap f.isClosedMap
    fun _ ↦ f.isProperMap.isCompact_preimage isCompact_singleton).comp_injective
      Subtype.val_injective

private noncomputable def imageFamily : RatEquivFamily Y n where
  ι := ImageIndex f F
  W j := (F.i j.val ≫ f).image
  i j := (F.i j.val ≫ f).imageι
  genericPoint_mem j := genericPoint_mem_pointsOfDimension_of_topologicalKrullDim_eq j.property
    (F.genericPoint_mem j.val)
  r j := imageNorm f F j.val
  locallyFinite := locallyFinite_image f F

variable [IsLocallyNoetherian X] [IsLocallyNoetherian Y]

omit [X.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
    [f.IsOver (Spec (.of k))] in
include k in
private lemma map_component (j : F.ι) :
    AlgebraicCycle.map f height height (F.component j) =
      if hj : topologicalKrullDim (F.i j ≫ f).image = topologicalKrullDim (F.W j) then
        (imageFamily f F).component ⟨j, hj⟩ else 0 := by
  let g := F.i j ≫ f
  let _ : g.image.Over (Spec (.of k)) := ⟨g.imageι ≫ Y ↘ Spec (.of k)⟩
  have : LocallyOfFiniteType (g.image ↘ Spec (.of k)) :=
    inferInstanceAs (LocallyOfFiniteType (g.imageι ≫ Y ↘ Spec (.of k)))
  have : IsProper (g.toImage ≫ g.imageι) := by rw [g.toImage_imageι]; infer_instance
  have : IsProper g.toImage := .of_comp _ g.imageι
  have : IsLocallyNoetherian g.image := LocallyOfFiniteType.isLocallyNoetherian g.imageι
  let _ : (F.W j).Over (Spec (.of k)) := ⟨g ≫ Y ↘ Spec (.of k)⟩
  have : LocallyOfFiniteType (F.W j ↘ Spec (.of k)) :=
    inferInstanceAs (LocallyOfFiniteType (g ≫ Y ↘ Spec (.of k)))
  -- Spell out the induced base structures to check the triangle for `toImage`.
  have : g.toImage.IsOver (Spec (.of k)) := ⟨by
    change g.toImage ≫ (g.imageι ≫ Y ↘ Spec (.of k)) = g ≫ Y ↘ Spec (.of k)
    rw [← Category.assoc, g.toImage_imageι]⟩
  have : g.imageι.IsOver (Spec (.of k)) := ⟨rfl⟩
  rw [component_def, ← AlgebraicCycle.map_height_comp_of_isClosedImmersion]
  have hcomp := AlgebraicCycle.map_height_comp k g.toImage g.imageι
    (AlgebraicCycle.div (F.r j))
  simp only [g.toImage_imageι] at hcomp
  rw [hcomp]
  split_ifs with hj
  · dsimp only [imageFamily]
    rw [component_def, g.toImage.map_height_div_eq_div_norm k hj.symm]
    rfl
  · have hdim : topologicalKrullDim g.image < topologicalKrullDim (F.W j) := by
      apply lt_of_le_of_ne ?_ hj
      rw [← (genericPoint_spec g.image).height_eq_topologicalKrullDim,
        ← g.toImage.genericPoint_eq_of_isDominant,
        ← (genericPoint_spec (F.W j)).height_eq_topologicalKrullDim]
      exact_mod_cast g.toImage.isClosedMap.specializingMap.height_apply_le_height _
    rw [g.toImage.map_height_div_eq_zero k hdim]
    ext y
    simp [AlgebraicCycle.map]

omit [X.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
    [f.IsOver (Spec (.of k))] in
include k in
private lemma cycle_imageFamily :
    (imageFamily f F).cycle = AlgebraicCycle.map f height height F.cycle := by
  have hmap := AlgebraicCycle.map_locallyFiniteSum f height height F.component
    F.locallyFinite_support_component
  ext y
  rw [cycle_apply, F.cycle_eq_locallyFiniteSum, hmap,
    Function.locallyFinsupp.locallyFiniteSum_apply]
  refine (finsum_congr fun a : ImageIndex f F ↦
    congrArg (fun c : AlgebraicCycle Y ℤ ↦ c y)
      ((dite_eq_left a.property).symm.trans (map_component k f F a.val).symm)).trans ?_
  refine (finsum_subtype_eq_finsum_cond
    (f := fun j ↦ (AlgebraicCycle.map f height height (F.component j)) y) _).trans ?_
  refine finsum_congr fun j ↦ ?_
  rw [finsum_eq_if]
  split_ifs with hj
  · rfl
  · exact (congrArg (fun c : AlgebraicCycle Y ℤ ↦ c y)
      ((map_component k f F j).trans (dite_eq_right hj))).symm

omit [X.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
    [f.IsOver (Spec (.of k))] in
include k in
/-- Over a field, the pushforward of the cycle of a rational equivalence along a proper morphism is
the cycle of a rational equivalence whose members lie in the image of the morphism. -/
theorem exists_cycle_eq_map :
    ∃ G : RatEquivFamily Y n, G.cycle = AlgebraicCycle.map f height height F.cycle ∧
      ∀ j, Set.range (G.i j) ⊆ Set.range f :=
  ⟨imageFamily f F, cycle_imageFamily k f F, fun j ↦
    (range_image f F j.val).subset.trans (Set.image_subset_range _ _)⟩

end RatEquivFamily

variable [IsLocallyNoetherian X] [IsLocallyNoetherian Y] [IsLocallyNoetherian Z]

/-- Proper pushforward over a field preserves rational equivalence, for locally finite
families of integral supporting subschemes as well as for finite families. -/
lemma cyclesMap_mem_ratEquiv (f : X ⟶ Y) [f.IsOver (Spec (.of k))] [IsProper f] {n : ℤ}
    {α : cyclesOfDimension X n} (hα : α ∈ RatEquiv X n) :
    cyclesMap k f α ∈ RatEquiv Y n := by
  obtain ⟨F, hF⟩ := mem_ratEquiv_iff.mp hα
  obtain ⟨G, hG, -⟩ := F.exists_cycle_eq_map k f
  exact mem_ratEquiv_iff.mpr ⟨G, by rw [hG, hF, coe_cyclesMap]⟩

include k in
/-- **Locally finite sums of pushed-forward rational equivalences.** Let `f j : V j ⟶ Y` be proper
morphisms of schemes over a field whose images form a locally finite family. A cycle on `Y` which is
the sum of the pushforwards `(f j)_* β j` of cycles rationally equivalent to zero is rationally
equivalent to zero. The family may be infinite, so this does not follow from the additivity of
`Chow.RatEquiv`. -/
theorem mem_ratEquiv_of_forall_eq_finsum_map {ι : Type u} {V : ι → Scheme.{u}}
    [∀ j, IsLocallyNoetherian (V j)] (f : ∀ j, V j ⟶ Y) [∀ j, IsProper (f j)]
    (hf : LocallyFinite fun j ↦ Set.range (f j)) {n : ℤ} (β : ∀ j, cyclesOfDimension (V j) n)
    (hβ : ∀ j, β j ∈ RatEquiv (V j) n) {γ : cyclesOfDimension Y n}
    (hγ : ∀ y, (γ : AlgebraicCycle Y ℤ) y =
      ∑ᶠ j, AlgebraicCycle.map (f j) height height (β j : AlgebraicCycle (V j) ℤ) y) :
    γ ∈ RatEquiv Y n := by
  choose F hF using fun j ↦ mem_ratEquiv_iff.mp (hβ j)
  choose G hG hGf using fun j ↦ (F j).exists_cycle_eq_map k (f j)
  refine mem_ratEquiv_iff.mpr ⟨.glue G _ hf hGf, ?_⟩
  ext y
  rw [RatEquivFamily.cycle_glue_apply, hγ]
  exact finsum_congr fun j ↦ by rw [hG, hF]

namespace ChowGroup

/-- Proper pushforward `f_* : CH_n(X) →+ CH_n(Y)` over a field, induced by Mathlib's
residue-degree-weighted pushforward of cycles. -/
noncomputable def properPushforward (f : X ⟶ Y) [f.IsOver (Spec (.of k))] [IsProper f] {n : ℤ} :
    ChowGroup X n →+ ChowGroup Y n :=
  lift (cycleClass.comp (cyclesMap k f)) fun _ hα ↦
    cycleClass_eq_zero_iff.mpr (cyclesMap_mem_ratEquiv k f hα)

/-- Proper pushforward sends a cycle class to the class of the pushed cycle. -/
@[simp]
lemma properPushforward_cycleClass (f : X ⟶ Y) [f.IsOver (Spec (.of k))] [IsProper f] {n : ℤ}
    (α : cyclesOfDimension X n) :
    properPushforward k f (cycleClass α) = cycleClass (cyclesMap k f α) :=
  lift_cycleClass _ _ α

/-- Proper pushforward commutes with the identification of Chow groups in equal dimensions. -/
@[simp]
lemma properPushforward_congr (f : X ⟶ Y) [f.IsOver (Spec (.of k))] [IsProper f] {n n' : ℤ}
    (h : n = n') (a : ChowGroup X n) :
    properPushforward k f (congr h a) = congr h (properPushforward k f a) := by
  subst h
  simp

/-- Proper pushforward along the identity is the identity. -/
@[simp]
lemma properPushforward_id {n : ℤ} :
    properPushforward k (𝟙 X) = AddMonoidHom.id (ChowGroup X n) := by
  ext α
  simp only [AddMonoidHom.coe_comp, Function.comp_apply, properPushforward_cycleClass,
    cyclesMap_id, AddMonoidHom.id_apply]

/-- Proper pushforward on Chow groups is functorial. -/
lemma properPushforward_comp (f : X ⟶ Y) (g : Y ⟶ Z) [f.IsOver (Spec (.of k))]
    [g.IsOver (Spec (.of k))] [IsProper f] [IsProper g] {n : ℤ} :
    properPushforward k (f ≫ g) (n := n) =
      (properPushforward k g).comp (properPushforward k f) := by
  ext α
  simp only [AddMonoidHom.comp_apply, properPushforward_cycleClass, cyclesMap_comp]

/-- For a closed immersion, proper pushforward agrees with the existing closed-immersion map
on Chow groups. -/
lemma properPushforward_eq_pushforward (i : X ⟶ Y) [i.IsOver (Spec (.of k))]
    [IsClosedImmersion i] {n : ℤ} :
    properPushforward k i (n := n) = pushforward i := by
  ext α
  simp only [AddMonoidHom.coe_comp, Function.comp_apply, properPushforward_cycleClass,
    pushforward_cycleClass, cyclesMap_eq_cyclesPushforward]

end ChowGroup

end LocallyOfFiniteType

namespace ChowGroup

variable (k : Type u) [Field k] {X Y : Scheme.{u}}
  [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
  [IsLocallyNoetherian X] [IsLocallyNoetherian Y]

/-- Proper pushforward over a field preserves the degree of zero-cycle classes. -/
@[simp]
lemma degree_properPushforward [IsProper (Y ↘ Spec (.of k))] (f : X ⟶ Y)
    [f.IsOver (Spec (.of k))] [IsProper f] (α : ChowGroup X 0) :
    haveI := f.isProper_over (Spec (.of k))
    degree k Y (properPushforward k f α) = degree k X α := by
  have := f.isProper_over (Spec (.of k))
  have := QuasiCompact.compactSpace_of_compactSpace (Y ↘ Spec (.of k))
  have := QuasiCompact.compactSpace_of_compactSpace f
  obtain ⟨α, rfl⟩ := cycleClass_surjective α
  rw [properPushforward_cycleClass, degree_cycleClass, degree_cycleClass, cyclesDegree_cyclesMap]

end ChowGroup

end TauCeti.AlgebraicGeometry.Chow
