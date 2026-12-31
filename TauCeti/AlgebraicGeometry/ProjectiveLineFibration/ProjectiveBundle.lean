/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveLineFibration.Basic
import TauCeti.AlgebraicGeometry.ProjectiveBundle.ProjectiveLine
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Frame

/-!
# Projective bundles of rank two as fibrations by projective lines

The bundle `ℙ(W)` of a finite locally free sheaf `W` of rank two is a fibration by projective lines,
and `𝒪(n)` has fibre degree `n`.

## Main results

* `ProjectiveBundles.projectiveBundle.hasFiberDegree_twistingSheaf`
* `ProjectiveBundles.projectiveBundle.isProjectiveLineFibration_projection`

## References

For the fibre degree of the tautological twist `𝒪(1)`, see M. Demazure,
*Une démonstration algébrique d'un théorème de Bott*, Invent. Math. 5 (1968), 349–356, no. 1.
-/

public section

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.ProjectiveBundles

universe u

namespace TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle

variable {S : Scheme.{u}}

/-- On the projective bundle of a finite locally free sheaf of rank two, `𝒪(n)` has fibre degree
`n`. -/
theorem hasFiberDegree_twistingSheaf {W : S.Modules} [W.IsQuasicoherent]
    (hW : isVectorBundleOfRank S 2 W) (n : ℤ) :
    HasFiberDegree (projectiveBundle.projection S W)
      (projectiveBundle.twistingSheaf S W n).obj n := by
  let W' : FiniteLocallyFreeSheaf S := ⟨W, S.isVectorBundleOfRank_le_isFiniteLocallyFree 2 _ hW⟩
  have hr := W'.isVectorBundleOfRank_obj_iff.1 hW
  obtain ⟨U, hU, hcover, hb⟩ := W'.exists_isAffineOpen_iSup_eq_top_basis_sections
  have b (x : S) : Module.Basis (Fin 2) Γ(S, U x) Γ(W, U x) :=
    (hb x).some.reindex (finCongr (hr x))
  choose t ht htw using fun x ↦ exists_isPullback_projectiveLine_twistingSheaf W (hU x) (b x)
  refine .of_charts (fun x ↦
    { R := Γ(S, U x)
      base := (hU x).fromSpec
      total := t x
      isPullback := ht x }) ?_ fun x ↦ htw x n
  exact Scheme.zariskiTopology_le_fpqcTopology _
    (Scheme.AffineOpenCover.ofIsOpenCover U hcover hU).openCover.mem_grothendieckTopology

/-- The projective bundle of a finite locally free sheaf of rank two is a fibration by projective
lines. -/
theorem isProjectiveLineFibration_projection {W : S.Modules} [W.IsQuasicoherent]
    (hW : isVectorBundleOfRank S 2 W) :
    IsProjectiveLineFibration (projectiveBundle.projection S W) :=
  (hasFiberDegree_twistingSheaf hW 0).isProjectiveLineFibration

end TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle
