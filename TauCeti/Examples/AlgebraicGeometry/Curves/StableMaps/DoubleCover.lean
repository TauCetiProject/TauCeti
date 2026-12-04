/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Degree
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Power
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Contracted.Basic
public import TauCeti.Examples.AlgebraicGeometry.Curves.StableMaps.ProjectiveLine

/-!
# The double cover of the projective line is not contracted

Over a field `k`, the coordinate square `ℙ¹_k → ℙ¹_k`, `[x : y] ↦ [x² : y²]` (in the affine
coordinate, `t ↦ t²`), with no markings, is a prestable map to `ℙ¹_k` over `Spec k`. Its source
`ℙ¹_k` is irreducible, so `ℙ¹_k` itself is its only component. With respect to `L = 𝒪(1)`, the
degree of the map on that component is `deg (F^* 𝒪(1)) = deg 𝒪(2) = 2 > 0`, so the component is
not contracted: a contracted component has degree zero for every line bundle
(`TauCeti.AlgebraicGeometry.PrestableMap.IsContractedComponent.componentDegree_eq_zero`). For a
constant map every component is contracted
(`TauCeti.AlgebraicGeometry.PrestableMap.isContractedComponent_const_iff`) and has degree zero.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace TauCeti.Examples.StableMapsDoubleCover

open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.projectiveLine

universe u

variable (k : Type u) [Field k]

/-- The coordinate square `t ↦ t²` of the projective line over a field, as a prestable map to
`ℙ¹_k` over `Spec k` with no markings. -/
def doubleCover : PrestableMap (projectiveLine k ↘ Spec (.of k)) 0 where
  curve := projectiveLinePointedPrestableFamily k
  map := coordinatePower k 2
  w := comp_over (coordinatePower k 2) (Spec (.of k))

/-- The class of `𝒪(1)` on the projective line. -/
abbrev twistingClassOne : LineBundleClass (projectiveLine k) :=
  LineBundleClass.mk (ObjectProperty.FullSubcategory.mk
    (Proj.twistingSheaf (SymmetricAlgebra.homogeneousSubmodule k (Fin 2 → k)) 1) inferInstance)

/-- The source `ℙ¹_k` is its own only irreducible component. -/
theorem top_mem_irreducibleComponents :
    ((⊤ : Closeds (projectiveLinePointedPrestableFamily k).total) : Set _) ∈
      irreducibleComponents (projectiveLinePointedPrestableFamily k).total := by
  rw [Closeds.coe_top]
  -- The total space of the family is `ℙ¹_k` by definition, and `ℙ¹_k` is irreducible.
  change Set.univ ∈ irreducibleComponents (projectiveLine k)
  rw [irreducibleComponents_eq_singleton]
  exact Set.mem_singleton _

/-- **The double cover has degree `2` with respect to `𝒪(1)`.** -/
theorem degree_doubleCover : (doubleCover k).degree k (twistingClassOne k) = 2 := by
  rw [PrestableMap.degree_def]
  -- The map of `doubleCover k` is `coordinatePower k 2` by definition.
  change LineBundleClass.eulerDegree k (LineBundleClass.pullback (coordinatePower k 2) _) = 2
  rw [eulerDegree_pullback_coordinatePower, LineBundleClass.eulerDegree_mk,
    eulerDegree_twistingSheaf]
  norm_num

/-- **The double cover has degree `2 > 0` with respect to `𝒪(1)` on its only component.** -/
theorem componentDegree_doubleCover :
    (doubleCover k).componentDegree k ⊤ (twistingClassOne k) = 2 := by
  simp [degree_doubleCover]

/-- **The double cover does not contract its component**, since its degree there is nonzero. -/
example : ¬ (doubleCover k).IsContractedComponent
    ((⊤ : Closeds (doubleCover k).curve.total) : Set (doubleCover k).curve.total) := fun h ↦ by
  have := PrestableMap.IsContractedComponent.componentDegree_eq_zero k _ h (twistingClassOne k)
  rw [componentDegree_doubleCover] at this
  exact two_ne_zero this

/-- **A constant map from `ℙ¹_k` contracts its component and has degree zero there.** -/
example : (PrestableMap.const (projectiveLinePointedPrestableFamily k) (infinitySection k)
      (infinitySection_over k)).IsContractedComponent
        ((⊤ : Closeds (projectiveLinePointedPrestableFamily k).total) :
          Set (projectiveLinePointedPrestableFamily k).total) ∧
    (PrestableMap.const (projectiveLinePointedPrestableFamily k) (infinitySection k)
      (infinitySection_over k)).componentDegree k ⊤ (twistingClassOne k) = 0 :=
  ⟨(PrestableMap.isContractedComponent_const_iff _ _ _).2 (top_mem_irreducibleComponents k),
    PrestableMap.componentDegree_const _ _ _ _ _ _⟩

end TauCeti.Examples.StableMapsDoubleCover
