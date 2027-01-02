/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.NoetherianSpace
public import Mathlib.Topology.Sets.Closeds
public import TauCeti.AlgebraicGeometry.Stack.Integral
public import TauCeti.AlgebraicGeometry.Stack.Substack.ReducedInduced
import TauCeti.AlgebraicGeometry.Stack.PointSet.Noetherian
import TauCeti.AlgebraicGeometry.Stack.Substack.Equivalence
import TauCeti.AlgebraicGeometry.Stack.Substack.SmoothLocalProperty
import TauCeti.AlgebraicGeometry.Stack.Substack.Subscheme
import TauCeti.Topology.Irreducible.Inducing

/-!
# Integral closed substacks

An *integral closed substack* of a stack `X` is a closed substack which is an integral stack: it is
reduced and its space of points is irreducible. Integral closed substacks are the generators of the
groups of cycles on `X`.

If `X` has a smooth atlas, then `Z ↦ |Z|` is an isomorphism from the ordered set of integral closed
substacks of `X` to that of irreducible closed subsets of `|X|`, and its inverse sends an
irreducible closed subset to the reduced induced substack on it
(`TauCeti.AlgebraicGeometry.Substack.integralClosedOrderIso`). No separation hypothesis is needed.

The *irreducible components* of a substack `Z` are the maximal integral closed substacks of `X`
contained in `Z`. If `Z` is closed and `X` has a smooth atlas, they are the reduced induced
substacks on the irreducible components of `|Z|`, they cover `Z`, and there are finitely many of
them if `|X|` is a Noetherian space, for instance if `X` has an atlas by a Noetherian scheme. The
irreducible components of `Z` and those of its reduction agree.

## Main definitions

* `TauCeti.AlgebraicGeometry.Substack.IsIntegralClosed`: integral closed substacks.
* `TauCeti.AlgebraicGeometry.Substack.integralClosedOrderIso`: integral closed substacks of a stack
  with a smooth atlas are irreducible closed subsets of its space of points.
* `TauCeti.AlgebraicGeometry.Substack.irreducibleComponents`: the irreducible components of a
  substack.
* `TauCeti.AlgebraicGeometry.Substack.irreducibleComponentsEquiv`: the irreducible components of a
  closed substack are those of its space of points.

## Main results

* `TauCeti.AlgebraicGeometry.Substack.isIntegralClosed_reducedInduced`: the reduced induced
  substack on an irreducible closed set of points.
* `TauCeti.AlgebraicGeometry.Substack.bijOn_support_irreducibleComponents`: the supports of the
  irreducible components of `Z` are the maximal irreducible subsets of the support of `Z`.
* `TauCeti.AlgebraicGeometry.Substack.finite_irreducibleComponents_of_smoothAtlas`: finiteness of
  the set of irreducible components for an atlas by a Noetherian scheme.
* `TauCeti.AlgebraicGeometry.Substack.isIntegralClosed_comap_iff` and
  `TauCeti.AlgebraicGeometry.Substack.image_comap_irreducibleComponents`: invariance under
  equivalence.
* `TauCeti.AlgebraicGeometry.Substack.isIntegralClosed_ofMono_iff` and
  `TauCeti.AlgebraicGeometry.Substack.isIntegralClosed_iff_exists_subschemeι`: the integral closed
  substacks of a scheme are its integral closed subschemes.

## References

* A. Vistoli, *Intersection theory on algebraic stacks and on their moduli spaces*, (1.6).
-/

public section

open CategoryTheory Bicategory TopologicalSpace
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry.Substack

open _root_.AlgebraicGeometry StackInGroupoids SchPseudofunctor

universe u

variable {X Y : StackInGroupoids.{u}} {Z W : Substack X}

/-- The space of points of a closed substack is irreducible exactly when its support is. -/
theorem IsClosed.irreducibleSpace_pointSet_iff (hZ : Z.IsClosed) :
    IrreducibleSpace Z.toStack.toSchPseudofunctor.pointSet ↔ IsIrreducible Z.support := by
  rw [support_def]
  exact (Hom.IsClosedImmersion.isClosedEmbedding_pointSetMap
    (Z.isClosed_iff.1 hZ)).isInducing.irreducibleSpace_iff_isIrreducible_range

/-! ### Integral closed substacks -/

/-- A substack of `X` is an *integral closed substack* if it is closed and an integral stack, that
is, reduced with an irreducible space of points. -/
structure IsIntegralClosed (Z : Substack X) : Prop where
  /-- An integral closed substack is closed. -/
  isClosed : Z.IsClosed
  /-- An integral closed substack is an integral stack. -/
  isIntegralStack : IsIntegralStack Z.toStack.toSchPseudofunctor

/-- A substack is an integral closed substack exactly when it is closed and reduced and its support
is irreducible. -/
theorem isIntegralClosed_iff : Z.IsIntegralClosed ↔
    Z.IsClosed ∧ IsReducedStack Z.toStack.toSchPseudofunctor ∧ IsIrreducible Z.support :=
  ⟨fun h ↦ ⟨h.isClosed, h.isIntegralStack.isReducedStack,
      h.isClosed.irreducibleSpace_pointSet_iff.1 h.isIntegralStack.irreducibleSpace⟩,
    fun h ↦ ⟨h.1, h.2.1, h.1.irreducibleSpace_pointSet_iff.2 h.2.2⟩⟩

/-- An integral closed substack is reduced. -/
theorem IsIntegralClosed.isReducedStack (hZ : Z.IsIntegralClosed) :
    IsReducedStack Z.toStack.toSchPseudofunctor :=
  hZ.isIntegralStack.isReducedStack

/-- The support of an integral closed substack is irreducible. -/
theorem IsIntegralClosed.isIrreducible_support (hZ : Z.IsIntegralClosed) :
    IsIrreducible Z.support :=
  (isIntegralClosed_iff.1 hZ).2.2

/-- An integral closed substack `W` is contained in a closed substack `Z` exactly when the support
of `W` is contained in that of `Z`. -/
theorem IsIntegralClosed.le_iff_support_subset (hW : W.IsIntegralClosed) (hZ : Z.IsClosed) :
    W ≤ Z ↔ W.support ⊆ Z.support :=
  Substack.le_iff_support_subset hW.isReducedStack hZ.isLocallyClosed

/-- Integral closed substacks with the same support are equal. -/
theorem IsIntegralClosed.support_inj (hW : W.IsIntegralClosed) (hZ : Z.IsIntegralClosed) :
    W.support = Z.support ↔ W = Z :=
  ⟨eq_of_support_eq hW.isReducedStack hW.isClosed.isLocallyClosed hZ.isReducedStack
    hZ.isClosed.isLocallyClosed, fun h ↦ h ▸ rfl⟩

/-- An integral closed substack is the reduced induced substack on its support. -/
theorem IsIntegralClosed.reducedInduced_support (hZ : Z.IsIntegralClosed) :
    reducedInduced Z.support = Z :=
  (eq_reducedInduced hZ.isClosed.isLocallyClosed hZ.isReducedStack).symm

/-- A stack is an integral closed substack of itself exactly when it is integral. -/
@[simp]
theorem isIntegralClosed_top_iff :
    (⊤ : Substack X).IsIntegralClosed ↔ IsIntegralStack X.toSchPseudofunctor := by
  rw [isIntegralClosed_iff, support_top, isIntegralStack_iff, irreducibleSpace_def, Set.top_eq_univ]
  exact (and_iff_right isClosed_top).trans
    (and_congr_left fun _ ↦ hasSmoothLocalProperty_toStack_top_iff)

section Atlas

variable {U : Scheme.{u}} {a : (ofScheme U).toSchPseudofunctor ⟶ X.toSchPseudofunctor}
  (ha : SmoothAtlas a)

include ha in
/-- The reduced induced substack on an irreducible closed set of points of a stack with a smooth
atlas is an integral closed substack. -/
theorem isIntegralClosed_reducedInduced {T : Set X.toSchPseudofunctor.pointSet}
    (hT : _root_.IsClosed T) (hT' : IsIrreducible T) : (reducedInduced T).IsIntegralClosed :=
  isIntegralClosed_iff.2 ⟨isClosed_reducedInduced ha hT,
    isReducedStack_reducedInduced ha hT.isLocallyClosed,
    (support_reducedInduced ha hT.isLocallyClosed).symm ▸ hT'⟩

/-- **Integral closed substacks and irreducible closed subsets.** Let `X` be a stack with a smooth
atlas. Sending an integral closed substack to its support is an isomorphism onto the ordered set of
irreducible closed subsets of `|X|`. The inverse sends such a subset to the reduced induced substack
on it. -/
noncomputable def integralClosedOrderIso : {Z : Substack X // Z.IsIntegralClosed} ≃o
    IrreducibleCloseds X.toSchPseudofunctor.pointSet where
  toFun Z := ⟨Z.val.support, Z.property.isIrreducible_support, Z.property.isClosed.isClosed_support⟩
  invFun T := ⟨reducedInduced T, isIntegralClosed_reducedInduced ha T.isClosed T.isIrreducible⟩
  left_inv Z := Subtype.ext Z.property.reducedInduced_support
  right_inv T := IrreducibleCloseds.ext (support_reducedInduced ha T.isClosed.isLocallyClosed)
  map_rel_iff' {Z W} := (Z.property.le_iff_support_subset W.property.isClosed).symm

@[simp]
theorem coe_integralClosedOrderIso_apply (Z : {Z : Substack X // Z.IsIntegralClosed}) :
    (integralClosedOrderIso ha Z : Set X.toSchPseudofunctor.pointSet) = Z.val.support := (rfl)

@[simp]
theorem coe_integralClosedOrderIso_symm_apply
    (T : IrreducibleCloseds X.toSchPseudofunctor.pointSet) :
    ((integralClosedOrderIso ha).symm T).val = reducedInduced T := (rfl)

end Atlas

/-! ### Irreducible components -/

/-- The set of *irreducible components* of a substack `Z` of `X`: the maximal integral closed
substacks of `X` contained in `Z`. -/
def irreducibleComponents (Z : Substack X) : Set (Substack X) :=
  {V | Maximal (fun W ↦ W.IsIntegralClosed ∧ W ≤ Z) V}

/-- The irreducible components of `Z` are the maximal integral closed substacks contained in
`Z`. -/
theorem mem_irreducibleComponents_iff {V : Substack X} :
    V ∈ Z.irreducibleComponents ↔ Maximal (fun W ↦ W.IsIntegralClosed ∧ W ≤ Z) V :=
  Iff.rfl

/-- The irreducible components of a substack are integral closed substacks. -/
theorem isIntegralClosed_of_mem_irreducibleComponents {V : Substack X}
    (hV : V ∈ Z.irreducibleComponents) : V.IsIntegralClosed :=
  hV.1.1

/-- The irreducible components of a substack are contained in it. -/
theorem le_of_mem_irreducibleComponents {V : Substack X} (hV : V ∈ Z.irreducibleComponents) :
    V ≤ Z :=
  hV.1.2

/-- An integral closed substack is its only irreducible component. -/
theorem IsIntegralClosed.irreducibleComponents_eq (hZ : Z.IsIntegralClosed) :
    Z.irreducibleComponents = {Z} := by
  ext V
  refine ⟨fun hV ↦ (mem_irreducibleComponents_iff.1 hV).eq_of_le ⟨hZ, le_rfl⟩ hV.1.2, ?_⟩
  rintro rfl
  exact ⟨⟨hZ, le_rfl⟩, fun _ h _ ↦ h.2⟩

section Atlas

variable {U : Scheme.{u}} {a : (ofScheme U).toSchPseudofunctor ⟶ X.toSchPseudofunctor}
  (ha : SmoothAtlas a)

include ha

/-- **Irreducible components and supports.** Let `Z` be a closed substack of a stack with a smooth
atlas. Taking supports is a bijection from the irreducible components of `Z` to the maximal
irreducible subsets of the support of `Z`. -/
theorem bijOn_support_irreducibleComponents (hZ : Z.IsClosed) :
    Set.BijOn support Z.irreducibleComponents
      {T | Maximal (fun T ↦ IsIrreducible T ∧ T ⊆ Z.support) T} := by
  -- A maximal irreducible subset of the closed set `|Z|` is closed, so it is the support of its
  -- reduced induced substack.
  have hcl {T : Set X.toSchPseudofunctor.pointSet}
      (hT : Maximal (fun T ↦ IsIrreducible T ∧ T ⊆ Z.support) T) : _root_.IsClosed T :=
    closure_subset_iff_isClosed.1 (hT.2 ⟨hT.1.1.closure,
      closure_minimal hT.1.2 hZ.isClosed_support⟩ subset_closure)
  have key {T : Set X.toSchPseudofunctor.pointSet} (hT : _root_.IsClosed T)
      (hT' : IsIrreducible T) (hTZ : T ⊆ Z.support) :
      (reducedInduced T).IsIntegralClosed ∧ reducedInduced T ≤ Z := by
    have h := isIntegralClosed_reducedInduced ha hT hT'
    exact ⟨h, (h.le_iff_support_subset hZ).2
      ((support_reducedInduced ha hT.isLocallyClosed).symm ▸ hTZ)⟩
  refine ⟨fun V hV ↦ ?_, fun V hV V' hV' h ↦ (hV.1.1.support_inj hV'.1.1).1 h, fun T hT ↦ ?_⟩
  · obtain ⟨T, hVT, hT⟩ := hV.1.1.isIrreducible_support.exists_maximal_subset
      ((hV.1.1.le_iff_support_subset hZ).1 hV.1.2)
    have hs := support_reducedInduced ha (hcl hT).isLocallyClosed
    have hk := key (hcl hT) hT.1.1 hT.1.2
    have hle := hV.2 hk ((hV.1.1.le_iff_support_subset hk.1.isClosed).2 (hs.symm ▸ hVT))
    exact (hVT.antisymm (hs ▸ support_mono hle)) ▸ hT
  · have hs := support_reducedInduced ha (hcl hT).isLocallyClosed
    refine ⟨reducedInduced T, ⟨key (hcl hT) hT.1.1 hT.1.2, fun W hW hTW ↦ ?_⟩, hs⟩
    refine (hW.1.le_iff_support_subset (isClosed_reducedInduced ha (hcl hT))).2 ?_
    rw [hs]
    exact hT.2 ⟨hW.1.isIrreducible_support, support_mono hW.2⟩ (hs ▸ support_mono hTW)

/-- The irreducible components of a closed substack `Z` of a stack with a smooth atlas are the
reduced induced substacks on the maximal irreducible subsets of the support of `Z`. -/
theorem irreducibleComponents_eq_image_reducedInduced (hZ : Z.IsClosed) :
    Z.irreducibleComponents =
      reducedInduced '' {T | Maximal (fun T ↦ IsIrreducible T ∧ T ⊆ Z.support) T} := by
  rw [← (bijOn_support_irreducibleComponents ha hZ).image_eq, Set.image_image]
  refine (Eq.trans (Set.image_congr fun V hV ↦ ?_) (Set.image_id' _)).symm
  exact (isIntegralClosed_of_mem_irreducibleComponents hV).reducedInduced_support

omit ha in
/-- Taking images in `|X|` is a bijection from the irreducible components of the space of points of
a closed substack `Z` to the maximal irreducible subsets of the support of `Z`. -/
theorem IsClosed.bijOn_image_irreducibleComponents_pointSet (hZ : Z.IsClosed) :
    Set.BijOn (pointSetMap Z.ι '' ·)
      (_root_.irreducibleComponents Z.toStack.toSchPseudofunctor.pointSet)
      {T | Maximal (fun T ↦ IsIrreducible T ∧ T ⊆ Z.support) T} := by
  rw [support_def]
  exact (Hom.IsClosedImmersion.isClosedEmbedding_pointSetMap
    (Z.isClosed_iff.1 hZ)).isInducing.bijOn_image_irreducibleComponents

/-- **The irreducible components of a closed substack** `Z` of a stack with a smooth atlas are in
bijection with the irreducible components of the space `|Z|`. -/
noncomputable def irreducibleComponentsEquiv (hZ : Z.IsClosed) :
    Z.irreducibleComponents ≃
      _root_.irreducibleComponents Z.toStack.toSchPseudofunctor.pointSet :=
  ((bijOn_support_irreducibleComponents ha hZ).equiv _).trans
    (hZ.bijOn_image_irreducibleComponents_pointSet.equiv _).symm

/-- The irreducible component of `|Z|` corresponding to an irreducible component `V` of `Z` has the
support of `V` as its image in `|X|`. -/
@[simp]
theorem image_irreducibleComponentsEquiv (hZ : Z.IsClosed) (V : Z.irreducibleComponents) :
    pointSetMap Z.ι '' (irreducibleComponentsEquiv ha hZ V) = V.val.support :=
  congrArg Subtype.val ((hZ.bijOn_image_irreducibleComponents_pointSet.equiv _).apply_symm_apply
    ((bijOn_support_irreducibleComponents ha hZ).equiv _ V))

/-- Every integral closed substack contained in a closed substack `Z` of a stack with a smooth atlas
is contained in an irreducible component of `Z`. -/
theorem IsIntegralClosed.exists_le_mem_irreducibleComponents (hW : W.IsIntegralClosed)
    (hZ : Z.IsClosed) (h : W ≤ Z) : ∃ V ∈ Z.irreducibleComponents, W ≤ V := by
  obtain ⟨T, hWT, hT⟩ := hW.isIrreducible_support.exists_maximal_subset (support_mono h)
  obtain ⟨V, hV, rfl⟩ := (bijOn_support_irreducibleComponents ha hZ).surjOn hT
  exact ⟨V, hV, (hW.le_iff_support_subset hV.1.1.isClosed).2 hWT⟩

/-- The support of a closed substack of a stack with a smooth atlas is the union of the supports of
its irreducible components. -/
theorem iUnion_support_irreducibleComponents (hZ : Z.IsClosed) :
    ⋃ V ∈ Z.irreducibleComponents, V.support = Z.support := by
  refine (Set.iUnion₂_subset fun V hV ↦ support_mono hV.1.2).antisymm fun p hp ↦ ?_
  obtain ⟨T, hpT, hT⟩ := (isIrreducible_singleton (x := p)).exists_maximal_subset
    (Set.singleton_subset_iff.2 hp)
  obtain ⟨V, hV, rfl⟩ := (bijOn_support_irreducibleComponents ha hZ).surjOn hT
  exact Set.mem_biUnion hV (hpT rfl)

/-- Closed substacks with the same support, for instance a closed substack and its reduction, have
the same irreducible components. -/
theorem irreducibleComponents_eq_of_support_eq (hZ : Z.IsClosed) (hW : W.IsClosed)
    (h : Z.support = W.support) : Z.irreducibleComponents = W.irreducibleComponents := by
  rw [irreducibleComponents_eq_image_reducedInduced ha hZ,
    irreducibleComponents_eq_image_reducedInduced ha hW, h]

/-- A closed substack of a stack with a smooth atlas has finitely many irreducible components
exactly when its space of points has. -/
theorem finite_irreducibleComponents_iff (hZ : Z.IsClosed) : Z.irreducibleComponents.Finite ↔
    (_root_.irreducibleComponents Z.toStack.toSchPseudofunctor.pointSet).Finite :=
  (irreducibleComponentsEquiv ha hZ).finite_iff

/-- **Finiteness of the set of irreducible components.** Let `X` be a stack with a smooth atlas and
a Noetherian space of points. Then every closed substack of `X` has finitely many irreducible
components. -/
theorem finite_irreducibleComponents [NoetherianSpace X.toSchPseudofunctor.pointSet]
    (hZ : Z.IsClosed) : Z.irreducibleComponents.Finite := by
  have : NoetherianSpace Z.toStack.toSchPseudofunctor.pointSet :=
    (Hom.IsClosedImmersion.isClosedEmbedding_pointSetMap
      (Z.isClosed_iff.1 hZ)).isInducing.noetherianSpace
  exact (finite_irreducibleComponents_iff ha hZ).2 NoetherianSpace.finite_irreducibleComponents

/-- Every closed substack of a stack with a smooth atlas by a scheme whose underlying space is
Noetherian, for instance by a Noetherian scheme, has finitely many irreducible components. -/
theorem finite_irreducibleComponents_of_smoothAtlas [NoetherianSpace U] (hZ : Z.IsClosed) :
    Z.irreducibleComponents.Finite :=
  have := ha.noetherianSpace_pointSet
  finite_irreducibleComponents ha hZ

end Atlas

/-! ### Equivalences -/

section Equivalence

variable {f : Y.Hom X}

/-- A substack is an integral closed substack exactly when its inverse image under an equivalence
is. -/
theorem isIntegralClosed_comap_iff (hf : f.IsFiberwiseEquiv) :
    (Z.comap f).IsIntegralClosed ↔ Z.IsIntegralClosed := by
  have := hf.isLocallyEssSurj
  have : ∀ S, (f.app S).toFunctor.IsEquivalence := fun S ↦
    (Hom.isFiberwiseEquiv_iff f).1 hf S.as.unop
  have h : IsIrreducible (Z.comap f).support ↔ IsIrreducible Z.support := by
    rw [support_comap, ← coe_pointSetHomeomorphOfIsEquivalence,
      ← (pointSetHomeomorphOfIsEquivalence f).isInducing.isIrreducible_image_iff,
      Set.image_preimage_eq _ (pointSetHomeomorphOfIsEquivalence f).surjective]
  rw [isIntegralClosed_iff, isIntegralClosed_iff, isClosed_comap_iff, h]
  exact and_congr_right fun _ ↦ and_congr_left fun _ ↦
    hasSmoothLocalProperty_toStack_comap_iff_of_isFiberwiseEquiv hf Z

/-- Integral closed substacks of equivalent stacks correspond to each other, by taking inverse
images. -/
noncomputable def integralClosedComapOrderIso (hf : f.IsFiberwiseEquiv) :
    {Z : Substack X // Z.IsIntegralClosed} ≃o {W : Substack Y // W.IsIntegralClosed} where
  toEquiv := (comapOrderIso hf).toEquiv.subtypeEquiv fun Z ↦ by
    rw [OrderIso.coe_toEquiv, comapOrderIso_apply, isIntegralClosed_comap_iff hf]
  map_rel_iff' := (comapOrderIso hf).le_iff_le

@[simp]
theorem coe_integralClosedComapOrderIso_apply (hf : f.IsFiberwiseEquiv)
    (Z : {Z : Substack X // Z.IsIntegralClosed}) :
    (integralClosedComapOrderIso hf Z).val = Z.val.comap f :=
  comapOrderIso_apply hf Z.val

@[simp]
theorem coe_integralClosedComapOrderIso_symm_apply (hf : f.IsFiberwiseEquiv)
    (W : {W : Substack Y // W.IsIntegralClosed}) :
    ((integralClosedComapOrderIso hf).symm W).val = W.val.kernMap f :=
  comapOrderIso_symm_apply hf W.val

/-- The irreducible components of a substack are carried to those of its inverse image by an
equivalence. -/
theorem image_comap_irreducibleComponents (hf : f.IsFiberwiseEquiv) (Z : Substack X) :
    comap f '' Z.irreducibleComponents = (Z.comap f).irreducibleComponents := by
  have h (W : Substack Y) : ((comapOrderIso hf).symm W).IsIntegralClosed ∧
      (comapOrderIso hf).symm W ≤ Z ↔ W.IsIntegralClosed ∧ W ≤ Z.comap f := by
    rw [← isIntegralClosed_comap_iff hf, ← comapOrderIso_apply hf, OrderIso.apply_symm_apply,
      OrderIso.symm_apply_le, comapOrderIso_apply]
  rw [← funext (comapOrderIso_apply hf), irreducibleComponents, OrderIso.image_setOfPred_maximal,
    irreducibleComponents]
  simp only [h, comapOrderIso_apply]

end Equivalence

/-! ### Schemes -/

section Scheme

variable {V S : Scheme.{u}}

/-- The substack given by a monomorphism of schemes `j : V ⟶ S` is an integral closed substack
exactly when `j` is a closed immersion and `V` is integral. -/
theorem isIntegralClosed_ofMono_iff (j : V ⟶ S) [Mono j] : (ofMono j).IsIntegralClosed ↔
    _root_.AlgebraicGeometry.IsClosedImmersion j ∧ IsIntegral V := by
  have hs : IsIrreducible (ofMono j).support ↔ IsIrreducible (Set.range j) := by
    rw [← preimage_support_ofMono, ← coe_schemeHomeomorphPointSet,
      ← (schemeHomeomorphPointSet S).isInducing.isIrreducible_image_iff,
      Set.image_preimage_eq _ (schemeHomeomorphPointSet S).surjective]
  rw [isIntegralClosed_iff, isClosed_ofMono_iff, hs, isIntegral_iff_irreducibleSpace_and_isReduced,
    and_comm (a := IrreducibleSpace V)]
  refine and_congr_right fun hj ↦ and_congr (hasSmoothLocalProperty_toStack_ofMono_iff j) ?_
  exact hj.isClosedEmbedding.isInducing.irreducibleSpace_iff_isIrreducible_range.symm

/-- **Agreement for schemes**: the integral closed substacks of the stack of a scheme are its
integral closed subschemes. -/
theorem isIntegralClosed_iff_exists_subschemeι {Z : Substack (ofScheme S)} : Z.IsIntegralClosed ↔
    ∃ I : S.IdealSheafData, IsIntegral I.subscheme ∧ ofMono I.subschemeι = Z := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨I, rfl⟩ := isClosed_iff_exists_subschemeι.1 h.isClosed
    exact ⟨I, ((isIntegralClosed_ofMono_iff _).1 h).2, rfl⟩
  · rintro ⟨I, hI, rfl⟩
    exact (isIntegralClosed_ofMono_iff _).2 ⟨inferInstance, hI⟩

end Scheme

end TauCeti.AlgebraicGeometry.Substack
