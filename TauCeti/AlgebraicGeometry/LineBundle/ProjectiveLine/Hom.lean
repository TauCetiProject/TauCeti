/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Cohomology
import TauCeti.AlgebraicGeometry.CartierDivisor.Effective.Degree
import TauCeti.AlgebraicGeometry.LineBundle.SectionDegree
import TauCeti.AlgebraicGeometry.LineBundle.Twisted.DualCohomology

/-!
# Morphisms between line bundles on the projective line

There is a nonzero morphism between two line bundles on the projective line exactly when the
source degree is at most the target degree. For a direct sum of two twisting sheaves, the largest
degree of a twisting sheaf admitting a nonzero morphism into the sum is the larger summand degree.

## References

* Adapted from
  [QPainleve's `hom_twistingSheaf_eq_zero_of_lt`](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/ProjectiveSpectrum/ProjectiveLine/MaximalTwist.lean#L77-L91)
  (Apache-2.0).
-/

public section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.projectiveLine

universe u

variable (k : Type u) [Field k]

local notation "𝒜" => SymmetricAlgebra.homogeneousSubmodule k (Fin 2 → k)
local notation "𝒪(" n ")" => Proj.twistingSheaf 𝒜 n
local notation "ℒ" => fun n : ℤ ↦
  (ObjectProperty.FullSubcategory.mk (𝒪(n)) inferInstance : InvertibleSheaf (projectiveLine k))

/-- **Morphisms of line bundles on `ℙ¹_k`.** There is a nonzero morphism `A ⟶ B` of line bundles
on the projective line exactly when `deg A ≤ deg B`. -/
theorem nontrivial_hom_iff_eulerDegree_le {A B : InvertibleSheaf (projectiveLine k)} :
    Nontrivial (A.obj ⟶ B.obj) ↔ A.eulerDegree k ≤ B.eulerDegree k := by
  constructor
  · intro h
    by_contra! hlt
    exact (not_nontrivial_iff_subsingleton.mpr (InvertibleSheaf.subsingleton_hom_of_eulerDegree_lt
      k hlt)) h
  · intro h
    let L := InvertibleSheaf.tensorProduct B A.dual
    have := finite_cohomology_zero k L.obj
    let e := (cohomologyAddEquivOfIso
      (InvertibleSheaf.tensorProductObjIso B A.dual) 0).toEquiv.trans
        (A.cohomologyZeroTensorDualEquivHom B.obj).toEquiv
    rw [← e.nontrivial_congr, ← Module.finrank_pos_iff (R := k), finrank_cohomology_zero,
      InvertibleSheaf.eulerDegree_tensorProduct, InvertibleSheaf.eulerDegree_dual]
    omega

/-- There is a nonzero morphism `𝒪(m) ⟶ 𝒪(n)` of twisting sheaves on the projective line exactly
when `m ≤ n`. -/
@[simp]
theorem nontrivial_hom_twistingSheaf_iff {m n : ℤ} : Nontrivial (𝒪(m) ⟶ 𝒪(n)) ↔ m ≤ n := by
  simpa only [eulerDegree_twistingSheaf] using
    nontrivial_hom_iff_eulerDegree_le k (A := ℒ m) (B := ℒ n)

/-- There is a nonzero morphism `𝒪(n) ⟶ 𝒪(a) ⊞ 𝒪(b)` exactly when `n ≤ max a b`. -/
@[simp]
theorem nontrivial_hom_biprod_twistingSheaf_iff {n a b : ℤ} :
    Nontrivial (𝒪(n) ⟶ 𝒪(a) ⊞ 𝒪(b)) ↔ n ≤ max a b := by
  rw [le_max_iff]
  constructor
  · rintro ⟨f, g, hfg⟩
    by_contra! h
    have := not_nontrivial_iff_subsingleton.mp ((nontrivial_hom_twistingSheaf_iff k).not.mpr
      h.1.not_ge)
    have := not_nontrivial_iff_subsingleton.mp ((nontrivial_hom_twistingSheaf_iff k).not.mpr
      h.2.not_ge)
    exact hfg (biprod.hom_ext _ _ (Subsingleton.elim _ _) (Subsingleton.elim _ _))
  · rintro (ha | hb)
    · have := (nontrivial_hom_twistingSheaf_iff k).mpr ha
      exact Function.Injective.nontrivial (f := fun f : 𝒪(n) ⟶ 𝒪(a) ↦ f ≫ biprod.inl)
        (fun _ _ h ↦ (cancel_mono _).mp h)
    · have := (nontrivial_hom_twistingSheaf_iff k).mpr hb
      exact Function.Injective.nontrivial (f := fun f : 𝒪(n) ⟶ 𝒪(b) ↦ f ≫ biprod.inr)
        (fun _ _ h ↦ (cancel_mono _).mp h)

end TauCeti.AlgebraicGeometry.projectiveLine
