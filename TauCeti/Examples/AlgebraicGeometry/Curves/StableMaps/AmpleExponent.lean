/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Degree.Ample
public import TauCeti.AlgebraicGeometry.Curves.Differentials
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.ProjectiveLine
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Basic

/-!
# The exponent in the ampleness criterion for stable maps is at least three

Let `F` be the identity `ℙ¹_k → ℙ¹_k` over a field `k`, with no markings, and `L = 𝒪(1)` on the
target. The map `F` is stable, since it contracts no component. The criterion for stable maps
compares stability with ampleness of `ω_{C/k} ⊗ F^*(L^⊗e)` for exponents `e ≥ 3`. Here
`ω_{ℙ¹/k} = Ω_{ℙ¹/k}` has degree `2g - 2 = -2`, so with `e = 2` the class `ω ⊗ F^* L^⊗2` has degree
`-2 + 2 = 0` and is not ample (an ample class on an integral proper curve has positive degree),
although `F` is stable; with `e = 3` its degree is `-2 + 3 = 1 > 0`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.Examples.StableMapsAmpleExponent

open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.projectiveLine

universe u

variable (k : Type u) [Field k]

/-- The projective line over a field with no markings, as a pointed prestable family. This is
`TauCeti.AlgebraicGeometry.projectiveLinePointedPrestableFamily`, restated here so that its total
space unfolds to `ℙ¹_k` in this file. -/
abbrev source : PointedPrestableFamily (Spec (.of k)) 0 :=
  PointedPrestableFamily.ofSmooth (projectiveLine k ↘ Spec (.of k)) Fin.elim0
    (fun i ↦ i.elim0) fun i ↦ i.elim0

/-- The identity of the projective line over a field, with no markings, as a prestable map to
`ℙ¹_k` over `Spec k`. -/
def identity : PrestableMap (projectiveLine k ↘ Spec (.of k)) 0 where
  curve := source k
  map := 𝟙 (projectiveLine k)
  w := Category.id_comp _

/-- The identity of `ℙ¹_k` is a stable map. -/
theorem isStableMap_identity : (identity k).IsStableMap := by
  refine PrestableMap.isStableMap_of_iso_projectiveLine_of_not_subsingleton _ (Iso.refl _)
    (Category.id_comp _) fun h ↦ ?_
  -- The points `∞` and `0` of `ℙ¹_k` are distinct, so the identity is not constant.
  have h' := h ⟨polynomialChartι k 0 (Classical.arbitrary _), rfl⟩
    ⟨infinitySection k (Classical.arbitrary _), rfl⟩
  exact infinitySection_notMem_range_polynomialChartι k _ ⟨_, h'⟩

/-- The class of `𝒪(1)` on the projective line. -/
abbrev twistingClassOne : LineBundleClass (projectiveLine k) :=
  LineBundleClass.mk (ObjectProperty.FullSubcategory.mk
    (Proj.twistingSheaf (SymmetricAlgebra.homogeneousSubmodule k (Fin 2 → k)) 1) inferInstance)

/-- The class of `ω_{ℙ¹/k} ⊗ F^*(L^⊗e)` for the identity `F` and `L = 𝒪(1)`. -/
abbrev stabilityClass (e : ℕ) : LineBundleClass (projectiveLine k) :=
  LineBundleClass.mk (InvertibleSheaf.relativeDifferentials k (projectiveLine k)) *
    LineBundleClass.pullback (X := projectiveLine k) (identity k).map (twistingClassOne k) ^ e

/-- The class `ω_{ℙ¹/k} ⊗ F^*(L^⊗e)` has degree `e - 2`. -/
theorem eulerDegree_stabilityClass (e : ℕ) :
    LineBundleClass.eulerDegree k (stabilityClass k e) = e - 2 := by
  have hid : LineBundleClass.pullback (X := projectiveLine k) (identity k).map
      (twistingClassOne k) = twistingClassOne k :=
    LineBundleClass.pullback_id _
  -- `ω_{ℙ¹/k}` has degree `2g - 2 = -2`.
  have hω : LineBundleClass.eulerDegree k
      (LineBundleClass.mk (InvertibleSheaf.relativeDifferentials k (projectiveLine k))) = -2 := by
    rw [LineBundleClass.eulerDegree_mk, eulerDegree_relativeDifferentials_of_smooth,
      genus_eq_zero]
    norm_num
  rw [stabilityClass, hid]
  simp [hω]
  ring

/-- **With exponent `2` the class `ω ⊗ F^*(L^⊗2)` has degree `0` and is not ample**, although the
identity of `ℙ¹_k` is stable. -/
example : (identity k).IsStableMap ∧ LineBundleClass.eulerDegree k (stabilityClass k 2) = 0 ∧
    ¬ (stabilityClass k 2).IsAmple := by
  refine ⟨isStableMap_identity k, by rw [eulerDegree_stabilityClass]; norm_num, fun h ↦ ?_⟩
  -- `ℙ¹_k` has more than one point, `[1 : 0]` and `[0 : 1]`, so it is not affine.
  have : Nontrivial (projectiveLine k) :=
    ⟨⟨polynomialChartι k 0 (Classical.arbitrary _), infinitySection k (Classical.arbitrary _),
      fun h ↦ infinitySection_notMem_range_polynomialChartι k _ ⟨_, h⟩⟩⟩
  have := h.eulerDegree_pos k
  rw [eulerDegree_stabilityClass] at this
  norm_num at this

/-- **With exponent `3` the class `ω ⊗ F^*(L^⊗3)` has positive degree `1`.** -/
example : LineBundleClass.eulerDegree k (stabilityClass k 3) = 1 := by
  rw [eulerDegree_stabilityClass]
  norm_num

end TauCeti.Examples.StableMapsAmpleExponent
