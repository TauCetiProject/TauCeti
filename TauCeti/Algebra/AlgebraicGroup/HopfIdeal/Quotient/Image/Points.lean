/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Image.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Basic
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

namespace TauCeti.CommHopfAlgCat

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
    obtain ⟨r, hr⟩ := mapDomain_surjective_of_injective L (imageι f) (imageι_injective f) q
    refine ⟨r, ?_⟩
    apply ofConv_injective
    ext x
    rw [BialgHom.mapDomain_apply_apply]
    calc
      _ = r.ofConv ((imageι f).hom ((mkImage f).hom x)) :=
        congrArg r.ofConv (imageι_mkImage_apply f x).symm
      _ = q.ofConv ((mkImage f).hom x) := by
        simpa only [BialgHom.mapDomain_apply_apply] using
          congrArg (fun p ↦ p.ofConv ((mkImage f).hom x)) hr
      _ = _ := by
        rw [quotientPointsHom_apply, ofConv_toConv, AlgHom.comp_apply, mkImage_apply]
        exact congrArg q.ofConv (_root_.CommHopfAlgCat.mkQuotient_apply H _ x).symm
  · rintro ⟨q, rfl⟩
    rw [mem_quotientPointsSubgroup_iff]
    intro x hx
    rw [HopfIdeal.mem_ker] at hx
    rw [BialgHom.mapDomain_apply_apply, hx, map_zero]

/-- The geometric points of the closed image of a closed subgroup are its pointwise image
under the ambient homomorphism. -/
theorem quotientPointsSubgroup_ker_comp_mkQuotient_eq_map (f : H ⟶ K) (I : HopfIdeal k K)
    (L : Type w) [Field L] [Algebra k L] [IsAlgClosed L] :
    quotientPointsSubgroup H (HopfIdeal.ker (f ≫ K.mkQuotient I).hom) (CommAlgCat.of k L) =
      (quotientPointsSubgroup K I (CommAlgCat.of k L)).map (BialgHom.mapDomain f.hom) := by
  ext g
  rw [mem_quotientPointsSubgroup_ker_iff_mem_range]
  have hcomp (q : WithConv (K.quotient I →ₐ[k] L)) :
      BialgHom.mapDomain (f ≫ K.mkQuotient I).hom q =
        BialgHom.mapDomain f.hom (quotientPointsHom K I (CommAlgCat.of k L) q) := by
    apply ofConv_injective
    ext x
    rw [BialgHom.mapDomain_apply_apply, BialgHom.mapDomain_apply_apply,
      quotientPointsHom_apply, ofConv_toConv, AlgHom.comp_apply,
      _root_.CommHopfAlgCat.comp_apply]
    rfl
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨_, ⟨q, rfl⟩, (hcomp q).symm⟩
  · rintro ⟨_, ⟨q, rfl⟩, rfl⟩
    exact ⟨q, hcomp q⟩

end TauCeti.CommHopfAlgCat
