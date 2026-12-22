/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Image.Basic
public import TauCeti.Algebra.AlgebraicGroup.Hopf.KernelPoints
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.DominantPoints

/-!
# Geometric points of affine group images

The geometric points of the scheme-theoretic image of a homomorphism of affine groups of
finite type are exactly its pointwise image. This allows closed subgroups constructed as
images, such as projective stabilizers, to be recognized on geometric points. The assertion
requires algebraically closed value fields; it does not assert surjectivity on points over
arbitrary rings or fields.

## References

* J. S. Milne, *Algebraic Groups* (2017), §5, homomorphism theorems.
-/

public section

open CategoryTheory WithConv

open TauCeti TauCeti.CommHopfAlgCat

namespace CommHopfAlgCat.Hom

universe u v w

variable {k : Type u} [Field k] {H K : _root_.CommHopfAlgCat.{v} k}
  [Algebra.FiniteType k H] [Algebra.FiniteType k K]

/-- A geometric point lies in the scheme-theoretic image of an affine group homomorphism
exactly when it is the image of a geometric point of the source. -/
theorem mem_quotientPointsSubgroup_ker_iff_mem_range (f : H ⟶ K)
    (L : Type w) [Field L] [Algebra k L] [IsAlgClosed L]
    (g : WithConv (H →ₐ[k] L)) :
    g ∈ quotientPointsSubgroup H (HopfIdeal.ker f.hom) (CommAlgCat.of k L) ↔
      g ∈ Set.range (BialgHom.mapDomain (A := L) f.hom) := by
  constructor
  · rintro ⟨q, rfl⟩
    obtain ⟨r, hr⟩ := mapPointsFunctor_app_surjective_of_injective L
      (imageι f) (imageι_injective f) q
    refine ⟨r, ?_⟩
    exact (mapPointsFunctor_eq_quotientPointsHom_of_mkQuotient_comp
      (HopfIdeal.ker f.hom) (imageι f) f (mkImage_comp_imageι f)
      (CommAlgCat.of k L) r).trans
        (congrArg (quotientPointsHom H (HopfIdeal.ker f.hom) (CommAlgCat.of k L)) hr)
  · rintro ⟨q, rfl⟩
    rw [mem_quotientPointsSubgroup_iff]
    intro x hx
    rw [HopfIdeal.mem_ker] at hx
    rw [BialgHom.mapDomain_apply_apply, hx, map_zero]

/-- The geometric points of the closed image of a closed subgroup are its pointwise image
under the ambient homomorphism. -/
theorem quotientPointsSubgroup_comap_eq_map (f : H ⟶ K) (I : HopfIdeal k K)
    (L : Type w) [Field L] [Algebra k L] [IsAlgClosed L] :
    quotientPointsSubgroup H (I.comap f.hom) (CommAlgCat.of k L) =
      (quotientPointsSubgroup K I (CommAlgCat.of k L)).map (BialgHom.mapDomain f.hom) := by
  rw [HopfIdeal.map_quotientPointsSubgroup]
  have hker : HopfIdeal.ker (f ≫ K.mkQuotient I).hom = I.comap f.hom := by
    simp only [_root_.CommHopfAlgCat.hom_comp, HopfIdeal.ker_comp,
      hom_mkQuotient, HopfIdeal.ker_mkBialgHom]
  rw [← hker]
  exact Subgroup.ext ((f ≫ K.mkQuotient I).mem_quotientPointsSubgroup_ker_iff_mem_range L)

end CommHopfAlgCat.Hom
