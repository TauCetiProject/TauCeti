/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.ProperAction
public import TauCeti.Analysis.Complex.UpperHalfPlane.ProperAction.Discrete
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.ProjGenLinGroup
public import TauCeti.Topology.Algebra.ProperAction.Cocompact
public import TauCeti.Topology.Covering.Quotient
import Mathlib.FieldTheory.IsRealClosed.Real
import Mathlib.Topology.Maps.Proper.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjGenLinGroup.SignDet
import TauCeti.Topology.Algebra.ConstMulAction
import TauCeti.Topology.Algebra.ConstMulAction.TorsionFree
import TauCeti.Topology.Algebra.Group.DiscontinuousSubgroup
import TauCeti.Topology.Algebra.GroupAction.FiniteGeneration
import TauCeti.Topology.Algebra.GroupAction.Quotient
import TauCeti.Topology.Algebra.ProperAction.Orbit

/-!
# The proper action of `PGL(2, ℝ)` on the upper half-plane

The Möbius action of `PGL(2, ℝ)` on `ℍ` is jointly continuous, transitive, by hyperbolic isometries,
and proper. The properness is the missing input for the discreteness of Fuchsian groups in
`PGL(2, ℝ)`: for a subgroup `Γ ≤ PGL(2, ℝ)` the action is properly discontinuous exactly when `Γ` is
discrete, so a quotient covering map `q : ℍ → X` by `Γ` forces `Γ` to be discrete. The projective
Fuchsian group of a compact Riemann surface is therefore discrete, countable and finitely
generated, and its quotient projection is a covering map when the group is torsion-free.

The proof of properness uses the index-two orientation-preserving subgroup
`N = range (toPGL : PSL(2, ℝ) →* PGL(2, ℝ))`. It is the image of an open embedding, hence open,
and has finite index. The action of `N` is proper because `toPGL` is a homeomorphism onto `N` and
the orbit map of `PSL(2, ℝ)` at `I` is proper. A finite-index subgroup acting properly makes the
whole group act properly (`ProperSMul.of_finiteIndex`, the finite-index case of
`ProperSMul.of_compactSpace_quotient`): the quotient `PGL(2, ℝ) ⧸ N` is finite, hence compact.

## Main results

* `TauCeti.UpperHalfPlane.instContinuousSMulPGL`: the `PGL(2, ℝ)`-action on `ℍ` is jointly
  continuous.
* `TauCeti.UpperHalfPlane.instProperSMulPGL`: the `PGL(2, ℝ)`-action on `ℍ` is proper. This is the
  missing hypothesis for unconditional discreteness of the projective Fuchsian group.
* `TauCeti.UpperHalfPlane.isProperMap_pgl_smul_I`: the orbit map at `I` is proper.
* `TauCeti.UpperHalfPlane.isQuotientMap_pgl_smul_I`: the orbit map at `I` is a quotient map, and
  `TauCeti.UpperHalfPlane.pglQuotientStabilizerHomeomorphAt` identifies
  `PGL(2, ℝ) ⧸ PGL(2, ℝ)_z` with `ℍ` for every `z : ℍ`.
* `Subgroup.properlyDiscontinuousSMul_iff_discreteTopology_upperHalfPlane`: a subgroup of
  `PGL(2, ℝ)` acts properly discontinuously on `ℍ` exactly when it is discrete. In particular every
  closed subgroup of `PGL(2, ℝ)` acts properly on `ℍ`.
* `IsQuotientCoveringMap.discreteTopology`, `IsQuotientCoveringMap.isClosed`,
  `IsQuotientCoveringMap.properSMul`, `IsQuotientCoveringMap.finite_stabilizer`,
  `IsQuotientCoveringMap.orbitRelQuotientHomeomorph`, `IsQuotientCoveringMap.fg_of_compactSpace`:
  if `q : ℍ → X` is a quotient covering map for a subgroup `Γ ≤ PGL(2, ℝ)` and `X` is Hausdorff,
  then `Γ` is closed, discrete, acts properly with finite stabilisers, `X` is the orbit space
  `Γ ⧸ ℍ`, and `Γ` is finitely generated when `X` is compact. In particular the projective Fuchsian
  group of a quotient covering presentation is discrete without further hypotheses.
* `isQuotientCoveringMap_quotientMk_upperHalfPlane`,
  `isCoveringMap_quotientMk_upperHalfPlane`: conversely, a discrete torsion-free subgroup of
  `PGL(2, ℝ)` has a quotient covering map and a covering map `ℍ → Γ ⧸ ℍ`.
* `Subgroup.countable_upperHalfPlane`,
  `Subgroup.fg_of_compactSpace_quotient_upperHalfPlane`: a discrete subgroup of `PGL(2, ℝ)` is
  countable, and it is finitely generated when its action on `ℍ` is cocompact.

## References

* Svetlana Katok, *Fuchsian Groups*, University of Chicago Press, 1992, Chapter 1.
* N. Bourbaki, *General Topology*, Chapter III, §4 (proper actions).
-/

public section

noncomputable section

open scoped MatrixGroups
open Matrix.SpecialLinearGroup Topology UpperHalfPlane

namespace TauCeti.UpperHalfPlane

/-- The Möbius action of `PGL(2, ℝ)` on the upper half-plane is jointly continuous. It descends
from the action of `GL(2, ℝ)` along the open quotient map `GL(2, ℝ) → PGL(2, ℝ)`. -/
instance instContinuousSMulPGL : ContinuousSMul PGL(2, ℝ) ℍ where
  continuous_smul := by
    rw [← (Matrix.ProjGenLinGroup.isOpenQuotientMap_mk (n := Fin 2) (R := ℝ)).prodMap
      IsOpenQuotientMap.id |>.continuous_comp_iff]
    have hfun : (fun p : PGL(2, ℝ) × ℍ ↦ p.1 • p.2) ∘
        Prod.map (Matrix.ProjGenLinGroup.mk (n := Fin 2) (R := ℝ) :
          GL (Fin 2) ℝ → PGL(2, ℝ)) id =
        fun p : GL (Fin 2) ℝ × ℍ ↦ p.1 • p.2 := by
      funext p
      exact UpperHalfPlane.pglMk_smul p.1 p.2
    rw [hfun]
    exact continuous_smul

/-- The image `N = range toPGL` of `PSL(2, ℝ)` in `PGL(2, ℝ)` acts transitively on `ℍ`, since
`PSL(2, ℝ)` does. -/
private instance instIsPretransitiveRangeToPGL :
    MulAction.IsPretransitive
      (Matrix.ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := ℝ)).range ℍ where
  exists_smul_eq x y := by
    obtain ⟨q, hq⟩ := MulAction.IsPretransitive.exists_smul_eq (M := PSL(2, ℝ)) x y
    refine ⟨⟨Matrix.ProjectiveSpecialLinearGroup.toPGL q, ⟨q, rfl⟩⟩, ?_⟩
    simpa [Subgroup.smul_def, UpperHalfPlane.toPGL_smul] using hq

/-- **The orbit map of `PSL(2, ℝ)` viewed in `PGL(2, ℝ)` is proper.** The map
`PSL(2, ℝ) → N = range toPGL` is a homeomorphism (an embedding onto its range) and the orbit map of
`PSL(2, ℝ)` at `I` is proper, so the orbit map of `N` is proper. -/
private theorem isProperMap_range_toPGL_smul_I :
    IsProperMap fun n : (Matrix.ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := ℝ)).range ↦
      n • (UpperHalfPlane.I : ℍ) := by
  let f := Matrix.ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := ℝ)
  let e : PSL(2, ℝ) ≃ₜ f.range :=
    Matrix.ProjectiveSpecialLinearGroup.isOpenEmbedding_toPGL.isEmbedding.toHomeomorph
  have hsmul (q : PSL(2, ℝ)) (z : ℍ) : (e q : f.range) • z = q • z := by
    change Matrix.ProjectiveSpecialLinearGroup.toPGL q • z = q • z
    exact UpperHalfPlane.toPGL_smul q z
  have hcomp : (fun n : f.range ↦ n • (UpperHalfPlane.I : ℍ)) ∘ e =
      fun q : PSL(2, ℝ) ↦ q • (UpperHalfPlane.I : ℍ) := by
    funext q
    rw [Function.comp_apply]
    exact hsmul q UpperHalfPlane.I
  refine isProperMap_of_comp_of_surj e.continuous ?_ ?_ e.surjective
  · fun_prop
  · rw [hcomp]
    exact UpperHalfPlane.isProperMap_psl_smul_I

/-- The range of `PSL(2, ℝ)` in `PGL(2, ℝ)` acts properly on `ℍ`. -/
private theorem properSMul_range_toPGL :
    ProperSMul (Matrix.ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := ℝ)).range ℍ :=
  MulAction.properSMul_of_proper_orbitMap isProperMap_range_toPGL_smul_I

/-- **The projective general linear group `PGL(2, ℝ)` acts properly on `ℍ`.** This is the missing
input for the unconditional discreteness of the projective Fuchsian group: a subgroup of
`PGL(2, ℝ)` acts properly discontinuously on `ℍ` exactly when it is discrete
(`Subgroup.properlyDiscontinuousSMul_iff_discreteTopology_upperHalfPlane`). -/
instance instProperSMulPGL : ProperSMul PGL(2, ℝ) ℍ := by
  let N : Subgroup PGL(2, ℝ) :=
    (Matrix.ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := ℝ)).range
  have : N.FiniteIndex :=
    Matrix.ProjectiveSpecialLinearGroup.finiteIndex_range_toPGL (n := Fin 2) (R := ℝ)
  have : ProperSMul N ℍ := properSMul_range_toPGL
  exact ProperSMul.of_finiteIndex N

/-- The orbit map `g ↦ g • z` of the proper `PGL(2, ℝ)`-action is proper, for every `z : ℍ`. -/
theorem isProperMap_pgl_smul (z : ℍ) :
    IsProperMap fun g : PGL(2, ℝ) ↦ g • z :=
  ProperSMul.isProperMap_smul_const (G := PGL(2, ℝ)) (X := ℍ) z

/-- The orbit map `g ↦ g • z` is a quotient map: `PGL(2, ℝ)` acts transitively and properly, so
the orbit map is continuous, surjective and closed. -/
theorem isQuotientMap_pgl_smul (z : ℍ) :
    IsQuotientMap fun g : PGL(2, ℝ) ↦ g • z :=
  (isProperMap_pgl_smul z).isClosedMap.isQuotientMap (by fun_prop)
    (MulAction.surjective_smul (M := PGL(2, ℝ)) z)

/-- The orbit map `g ↦ g • I` of the proper `PGL(2, ℝ)`-action is proper. -/
theorem isProperMap_pgl_smul_I :
    IsProperMap fun g : PGL(2, ℝ) ↦ g • (UpperHalfPlane.I : ℍ) :=
  isProperMap_pgl_smul UpperHalfPlane.I

/-- The orbit map `g ↦ g • I` is a quotient map. -/
theorem isQuotientMap_pgl_smul_I :
    IsQuotientMap fun g : PGL(2, ℝ) ↦ g • (UpperHalfPlane.I : ℍ) :=
  isQuotientMap_pgl_smul UpperHalfPlane.I

/-- Every point stabiliser of the proper `PGL(2, ℝ)`-action on `ℍ` is compact. -/
theorem isCompact_stabilizer_pgl (z : ℍ) :
    IsCompact (MulAction.stabilizer PGL(2, ℝ) z : Set PGL(2, ℝ)) :=
  ProperSMul.isCompact_stabilizer (G := PGL(2, ℝ)) (X := ℍ) z

/-- **The upper half-plane is the homogeneous space `PGL(2, ℝ) / PGL(2, ℝ)_z`.** For every
`z : ℍ`, the orbit map of `z` induces a homeomorphism from the coset space of its stabilizer onto
`ℍ`. -/
noncomputable def pglQuotientStabilizerHomeomorphAt (z : ℍ) :
    (PGL(2, ℝ) ⧸ MulAction.stabilizer PGL(2, ℝ) z) ≃ₜ ℍ :=
  (ProperSMul.isClosedEmbedding_ofQuotientStabilizer (G := PGL(2, ℝ)) (X := ℍ)
    z).isEmbedding.toHomeomorphOfSurjective <| by
      intro w
      obtain ⟨g, rfl⟩ := MulAction.IsPretransitive.exists_smul_eq (M := PGL(2, ℝ)) z w
      exact ⟨QuotientGroup.mk g, by simp⟩

/-- **The upper half-plane is the homogeneous space `PGL(2, ℝ) / PGL(2, ℝ)_I`.** The orbit map of
`I` induces a homeomorphism from the coset space of the stabilizer of `I` onto `ℍ`. -/
noncomputable def pglQuotientStabilizerHomeomorph :
    (PGL(2, ℝ) ⧸ MulAction.stabilizer PGL(2, ℝ) (UpperHalfPlane.I : ℍ)) ≃ₜ ℍ :=
  pglQuotientStabilizerHomeomorphAt UpperHalfPlane.I

/-- `pglQuotientStabilizerHomeomorphAt z` sends the coset of `g` to `g • z`. -/
@[simp]
theorem pglQuotientStabilizerHomeomorphAt_mk (z : ℍ) (g : PGL(2, ℝ)) :
    pglQuotientStabilizerHomeomorphAt z (QuotientGroup.mk g) = g • z := by
  rfl

/-- `pglQuotientStabilizerHomeomorph` sends the coset of `g` to `g • I`. -/
@[simp]
theorem pglQuotientStabilizerHomeomorph_mk (g : PGL(2, ℝ)) :
    pglQuotientStabilizerHomeomorph (QuotientGroup.mk g) = g • (UpperHalfPlane.I : ℍ) := by
  exact pglQuotientStabilizerHomeomorphAt_mk UpperHalfPlane.I g

end TauCeti.UpperHalfPlane

namespace Subgroup

/-- A closed subgroup of `PGL(2, ℝ)` acts properly on `ℍ`. This is the projective case of the
general fact that a closed subgroup of a group acting properly acts properly. -/
instance properSMul_upperHalfPlane (Γ : Subgroup PGL(2, ℝ)) [IsClosed (Γ : Set PGL(2, ℝ))] :
    ProperSMul Γ ℍ :=
  inferInstance

/-- **Proper discontinuity is discreteness for subgroups of `PGL(2, ℝ)`.** Since `PGL(2, ℝ)` acts
properly on `ℍ`, a subgroup acts properly discontinuously exactly when it is discrete. The
forward direction is the unconditional discreteness statement for projective Fuchsian groups. -/
theorem properlyDiscontinuousSMul_iff_discreteTopology_upperHalfPlane
    (Γ : Subgroup PGL(2, ℝ)) : ProperlyDiscontinuousSMul Γ ℍ ↔ DiscreteTopology Γ :=
  Subgroup.properlyDiscontinuousSMul_iff_discreteTopology Γ

/-- A discrete subgroup of `PGL(2, ℝ)` is countable: `ℍ` is nonempty and σ-compact, and a
properly discontinuous action on such a space has countable acting group. -/
theorem countable_upperHalfPlane (Γ : Subgroup PGL(2, ℝ)) [DiscreteTopology Γ] : Countable Γ :=
  TauCeti.countable_of_properlyDiscontinuousSMul (T := ℍ) Γ

/-- A discrete subgroup of `PGL(2, ℝ)` is closed. -/
theorem isClosed_upperHalfPlane (Γ : Subgroup PGL(2, ℝ)) [DiscreteTopology Γ] :
    IsClosed (Γ : Set PGL(2, ℝ)) :=
  inferInstance

/-- The stabilizer in a discrete subgroup of `PGL(2, ℝ)` of any point of `ℍ` is finite. -/
theorem finite_stabilizer_upperHalfPlane (Γ : Subgroup PGL(2, ℝ)) [DiscreteTopology Γ] (z : ℍ) :
    Finite (MulAction.stabilizer Γ z) :=
  TauCeti.finite_stabilizer_of_properlyDiscontinuousSMul z

/-- **A discrete cocompact subgroup of `PGL(2, ℝ)` is finitely generated.** The action of a
discrete subgroup on the connected, weakly locally compact space `ℍ` is properly discontinuous,
so finite generation follows from `ProperlyDiscontinuousSMul.fg_of_compactSpace`. -/
theorem fg_of_compactSpace_quotient_upperHalfPlane (Γ : Subgroup PGL(2, ℝ)) [DiscreteTopology Γ]
    [CompactSpace (MulAction.orbitRel.Quotient Γ ℍ)] : Group.FG Γ :=
  ProperlyDiscontinuousSMul.fg_of_compactSpace Γ ℍ

end Subgroup

namespace IsQuotientCoveringMap

/-- **A quotient covering of `ℍ` by a subgroup of `PGL(2, ℝ)` has discrete deck group.** If
`q : ℍ → X` is a quotient covering map for `Γ ≤ PGL(2, ℝ)` and `X` is Hausdorff, then `Γ` is
discrete. This is the projectively stated form of the fact that a quotient covering action is
properly discontinuous, together with the properness of the `PGL(2, ℝ)`-action on `ℍ`. -/
theorem discreteTopology {X : Type*} [TopologicalSpace X] [T2Space X] {q : ℍ → X}
    {Γ : Subgroup PGL(2, ℝ)} (hq : IsQuotientCoveringMap q Γ) : DiscreteTopology Γ :=
  (Subgroup.properlyDiscontinuousSMul_iff_discreteTopology_upperHalfPlane Γ).mp
    hq.properlyDiscontinuousSMul

/-- A quotient covering of `ℍ` by a subgroup of `PGL(2, ℝ)` with Hausdorff base has closed deck
group. -/
theorem isClosed {X : Type*} [TopologicalSpace X] [T2Space X] {q : ℍ → X}
    {Γ : Subgroup PGL(2, ℝ)} (hq : IsQuotientCoveringMap q Γ) :
    IsClosed (Γ : Set PGL(2, ℝ)) := by
  have : DiscreteTopology Γ := hq.discreteTopology
  exact inferInstance

/-- The deck group of a quotient covering of `ℍ` by a subgroup of `PGL(2, ℝ)` acts properly on
`ℍ`: it is discrete and closed in `PGL(2, ℝ)`. -/
theorem properSMul {X : Type*} [TopologicalSpace X] [T2Space X] {q : ℍ → X}
    {Γ : Subgroup PGL(2, ℝ)} (hq : IsQuotientCoveringMap q Γ) : ProperSMul Γ ℍ := by
  have : DiscreteTopology Γ := hq.discreteTopology
  exact inferInstance

/-- The stabilizers of a quotient covering action of a subgroup of `PGL(2, ℝ)` on `ℍ` are
finite. -/
theorem finite_stabilizer {X : Type*} [TopologicalSpace X] [T2Space X] {q : ℍ → X}
    {Γ : Subgroup PGL(2, ℝ)} (hq : IsQuotientCoveringMap q Γ) (z : ℍ) :
    Finite (MulAction.stabilizer Γ z) := by
  have : ProperlyDiscontinuousSMul Γ ℍ := hq.properlyDiscontinuousSMul
  exact TauCeti.finite_stabilizer_of_properlyDiscontinuousSMul z

/-- A quotient covering action of a subgroup of `PGL(2, ℝ)` on `ℍ` is free. -/
theorem stabilizer_eq_bot {X : Type*} [TopologicalSpace X] {q : ℍ → X}
    {Γ : Subgroup PGL(2, ℝ)} (hq : IsQuotientCoveringMap q Γ) (z : ℍ) :
    MulAction.stabilizer Γ z = ⊥ :=
  hq.isCancelSMul.stabilizer_eq_bot z

/-- The deck group of a quotient covering of `ℍ` by a subgroup of `PGL(2, ℝ)` is countable. -/
theorem countable {X : Type*} [TopologicalSpace X] [T2Space X] {q : ℍ → X}
    {Γ : Subgroup PGL(2, ℝ)} (hq : IsQuotientCoveringMap q Γ) : Countable Γ := by
  have : DiscreteTopology Γ := hq.discreteTopology
  exact Subgroup.countable_upperHalfPlane Γ

/-- **A quotient covering of `ℍ` by `Γ ≤ PGL(2, ℝ)` identifies the base with the orbit space
`Γ ⧸ ℍ`.** The homeomorphism sends the orbit of `x` to `q x`. -/
noncomputable def orbitRelQuotientHomeomorph {X : Type*} [TopologicalSpace X] {q : ℍ → X}
    {Γ : Subgroup PGL(2, ℝ)} (hq : IsQuotientCoveringMap q Γ) :
    MulAction.orbitRel.Quotient Γ ℍ ≃ₜ X :=
  hq.toIsQuotientMap.orbitRelQuotientHomeomorph fun _ _ => hq.apply_eq_iff_mem_orbit

/-- `IsQuotientCoveringMap.orbitRelQuotientHomeomorph` sends the orbit of `x` to `q x`. -/
@[simp]
theorem orbitRelQuotientHomeomorph_mk {X : Type*} [TopologicalSpace X] {q : ℍ → X}
    {Γ : Subgroup PGL(2, ℝ)} (hq : IsQuotientCoveringMap q Γ) (x : ℍ) :
    hq.orbitRelQuotientHomeomorph (Quotient.mk _ x) = q x :=
  hq.toIsQuotientMap.orbitRelQuotientHomeomorph_mk (fun _ _ => hq.apply_eq_iff_mem_orbit) x

/-- **The deck group of a quotient covering of `ℍ` over a compact base is finitely generated.**
The orbit space is compact because the base is, so finite generation follows from the cocompact
case `Subgroup.fg_of_compactSpace_quotient_upperHalfPlane`. -/
theorem fg_of_compactSpace {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {q : ℍ → X} {Γ : Subgroup PGL(2, ℝ)} (hq : IsQuotientCoveringMap q Γ) : Group.FG Γ := by
  have : DiscreteTopology Γ := hq.discreteTopology
  have : CompactSpace (MulAction.orbitRel.Quotient Γ ℍ) :=
    hq.orbitRelQuotientHomeomorph.symm.compactSpace
  exact Subgroup.fg_of_compactSpace_quotient_upperHalfPlane Γ

end IsQuotientCoveringMap

/-- **Discrete torsion-free subgroups of `PGL(2, ℝ)` give quotient covering maps of `ℍ`.** A
discrete torsion-free subgroup of `PGL(2, ℝ)` acts freely and properly discontinuously on `ℍ`, so
the orbit projection is a quotient covering map. -/
theorem isQuotientCoveringMap_quotientMk_upperHalfPlane (Γ : Subgroup PGL(2, ℝ))
    [DiscreteTopology Γ] [IsMulTorsionFree Γ] :
    IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel Γ ℍ)) Γ := by
  have : IsCancelSMul Γ ℍ := ProperlyDiscontinuousSMul.isCancelSMul_of_isMulTorsionFree
  exact isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

/-- **Discrete torsion-free subgroups of `PGL(2, ℝ)` give covering maps of `ℍ`.** -/
theorem isCoveringMap_quotientMk_upperHalfPlane (Γ : Subgroup PGL(2, ℝ))
    [DiscreteTopology Γ] [IsMulTorsionFree Γ] :
    IsCoveringMap (Quotient.mk (MulAction.orbitRel Γ ℍ)) :=
  (isQuotientCoveringMap_quotientMk_upperHalfPlane Γ).isCoveringMap

/-- The orbit projection of a subgroup of `PGL(2, ℝ)` is an open quotient map. -/
theorem isOpenQuotientMap_quotientMk_upperHalfPlane (Γ : Subgroup PGL(2, ℝ)) :
    IsOpenQuotientMap (Quotient.mk (MulAction.orbitRel Γ ℍ)) :=
  MulAction.isOpenQuotientMap_quotientMk

end
