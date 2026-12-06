/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Hom.Lifting
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Cohomology
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Hom

/-!
# Extensions of line bundles on the projective line

An extension `0 ⟶ A ⟶ V ⟶ B ⟶ 0` of line bundles on the projective line splits when
`deg B ≤ deg A + 1`, since then `H¹(ℙ¹, A ⊗ B^∨) = 0`. If `V` receives no nonzero morphism
from the twisting sheaf of degree `deg A + 1`, then `deg B ≤ deg A` and the extension splits.
This is the step of Grothendieck's splitting theorem in which `A` is a line subbundle of
maximal degree.

## References

* J. McKernan, *Splitting type*, lecture notes for Math 206A (UC San Diego, 2017),
  Theorem 4.1.
* R. Hartshorne, *Algebraic Geometry*, Chapter V, Exercise 2.6.
* Adapted from
  [QPainleve's splitting of line bundle extensions on the projective line](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/ProjectiveSpectrum/ProjectiveLine/Splitting.lean)
  (Apache-2.0).
-/

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.projectiveLine

namespace CategoryTheory.ShortComplex.ShortExact

universe u

variable {k : Type u} [Field k]

local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin 2 → k)
local notation "𝒪(" n ")" => Proj.twistingSheaf 𝒜 n
local notation "ℒ" => fun n : ℤ ↦
  (ObjectProperty.FullSubcategory.mk (𝒪(n)) inferInstance : InvertibleSheaf (projectiveLine k))

variable {A B : InvertibleSheaf (projectiveLine k)} {V : (projectiveLine k).Modules}
  {i : A.obj ⟶ V} {p : V ⟶ B.obj} {w : i ≫ p = 0}

/-- An extension `0 ⟶ A ⟶ V ⟶ B ⟶ 0` of line bundles on the projective line splits when
`deg B ≤ deg A + 1`, since then `H¹(ℙ¹_k, A ⊗ B^∨) = 0`. -/
theorem nonempty_splitting_of_eulerDegree_le_add_one (hS : (ShortComplex.mk i p w).ShortExact)
    (h : B.eulerDegree k ≤ A.eulerDegree k + 1) :
    Nonempty (ShortComplex.mk i p w).Splitting := by
  obtain ⟨s, hs⟩ := hS.surjective_comp_of_subsingleton_cohomology_tensor_dual B
    (subsingleton_cohomology_one_tensor_dual k h) (𝟙 B.obj)
  exact ⟨ShortComplex.Splitting.ofExactOfSection _ hS.exact s hs hS.mono_f⟩

/-- **The maximal subbundle step of the splitting theorem on `ℙ¹_k`.** Let
`0 ⟶ A ⟶ V ⟶ B ⟶ 0` be an extension of line bundles on the projective line such that `V`
receives no nonzero morphism from the twisting sheaf of degree `deg A + 1`. Then
`deg B ≤ deg A` and the extension splits. -/
theorem eulerDegree_le_and_nonempty_splitting_of_maximal (hS : (ShortComplex.mk i p w).ShortExact)
    (hmax : ∀ f : 𝒪(A.eulerDegree k + 1) ⟶ V, f = 0) :
    B.eulerDegree k ≤ A.eulerDegree k ∧ Nonempty (ShortComplex.mk i p w).Splitting := by
  have hle : B.eulerDegree k ≤ A.eulerDegree k := by
    by_contra! hlt
    let N : InvertibleSheaf (projectiveLine k) := ℒ (A.eulerDegree k + 1)
    have hN : N.eulerDegree k = A.eulerDegree k + 1 := eulerDegree_twistingSheaf k _
    obtain ⟨g, hg⟩ := @exists_ne _ ((nontrivial_hom_iff_eulerDegree_le k (A := N) (B := B)).mpr
      (by omega)) 0
    obtain ⟨f, hf⟩ := hS.surjective_comp_of_subsingleton_cohomology_tensor_dual N
      (subsingleton_cohomology_one_tensor_dual k (by omega)) g
    exact hg (by simpa only [hmax f, zero_comp] using hf.symm)
  exact ⟨hle, hS.nonempty_splitting_of_eulerDegree_le_add_one (by omega)⟩


end CategoryTheory.ShortComplex.ShortExact
