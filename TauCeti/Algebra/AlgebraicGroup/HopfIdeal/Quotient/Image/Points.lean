/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Image.Basic
public import TauCeti.Algebra.AlgebraicGroup.Hopf.KernelPoints
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.DominantPoints
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Naturality
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Comap
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Image.FaithfullyFlat

/-!
# Points of affine group images

The geometric points of the scheme-theoretic image of a homomorphism of affine groups of
finite type are exactly its pointwise image. This allows closed subgroups constructed as
images, such as projective stabilizers, to be recognized on geometric points. The assertion
requires algebraically closed value fields; it does not assert surjectivity on points over
arbitrary rings or fields. If a closed subgroup contains the kernel over every value algebra,
its preimage from the closed image is the original subgroup over every commutative value algebra;
this stronger assertion uses faithful flatness of the morphism onto its image.

## References

* J. S. Milne, *Algebraic Groups* (2017), §5, homomorphism theorems.
-/

public section

open CategoryTheory WithConv
open scoped TensorProduct

open TauCeti TauCeti.CommHopfAlgCat

namespace CommHopfAlgCat.Hom

universe u v w

section GeometricPoints

variable {k : Type u} [Field k] {H K : _root_.CommHopfAlgCat.{v} k}
  [Algebra.FiniteType k H] [Algebra.FiniteType k K]

/-- The geometric points of the scheme-theoretic image of an affine group homomorphism
form the range of its homomorphism on geometric points. -/
theorem quotientPointsSubgroup_ker_eq_range (f : H ⟶ K)
    (L : Type w) [Field L] [Algebra k L] [IsAlgClosed L] :
    quotientPointsSubgroup H (HopfIdeal.ker f.hom) (CommAlgCat.of k L) =
      (BialgHom.mapDomain (A := L) f.hom).range := by
  apply SetLike.coe_injective
  rw [← _root_.CommHopfAlgCat.range_mapDomain_mkQuotient, MonoidHom.coe_range]
  conv_rhs => rw [← mkImage_comp_imageι f, _root_.CommHopfAlgCat.hom_comp,
    BialgHom.mapDomain_comp, MonoidHom.coe_comp]
  exact ((mapDomain_surjective_of_injective L (imageι f) (imageι_injective f)).range_comp
    (BialgHom.mapDomain (A := L) (mkImage f).hom)).symm

/-- The geometric points of the closed image of a closed subgroup are its pointwise image
under the ambient homomorphism. -/
theorem quotientPointsSubgroup_comap_eq_map_of_isAlgClosed (f : H ⟶ K) (I : HopfIdeal k K)
    (L : Type w) [Field L] [Algebra k L] [IsAlgClosed L] :
    quotientPointsSubgroup H (I.comap f.hom) (CommAlgCat.of k L) =
      (quotientPointsSubgroup K I (CommAlgCat.of k L)).map (BialgHom.mapDomain f.hom) := by
  rw [HopfIdeal.map_quotientPointsSubgroup, ← ker_comp_mkQuotient]
  exact (f ≫ K.mkQuotient I).quotientPointsSubgroup_ker_eq_range L

end GeometricPoints

variable {k : Type u} [Field k] {H K : _root_.CommHopfAlgCat.{u} k}

/-- If a closed subgroup contains the kernel on points over every value algebra, membership
in that subgroup is detected by its closed image over any commutative value algebra. -/
theorem mapDomain_mem_quotientPointsSubgroup_comap_iff (f : H ⟶ K) (J : HopfIdeal k K)
    (A : Type v) [CommRing A] [Algebra k A]
    (hker : ∀ (B : Type (max u v)) [CommRing B] [Algebra k B],
      (BialgHom.mapDomain (A := B) f.hom).ker ≤
        quotientPointsSubgroup K J (CommAlgCat.of k B))
    (g : WithConv (K →ₐ[k] A)) :
    BialgHom.mapDomain f.hom g ∈
        quotientPointsSubgroup H (J.comap f.hom) (CommAlgCat.of k A) ↔
      g ∈ quotientPointsSubgroup K J (CommAlgCat.of k A) := by
  constructor
  · intro hg
    -- Lift the image point after a faithfully flat extension of the value algebra.
    let F := f ≫ mkQuotient K J
    have hg' : BialgHom.mapDomain f.hom g ∈
        quotientPointsSubgroup H (HopfIdeal.ker F.hom) (CommAlgCat.of k A) := by
      rwa [ker_comp_mkQuotient]
    rw [← SetLike.mem_coe, ← _root_.CommHopfAlgCat.range_mapDomain_mkQuotient] at hg'
    obtain ⟨p, hp⟩ := hg'
    let i := imageι F
    let : Algebra (image F) (quotient K J) := i.hom.toAlgHom.toAlgebra
    let : Algebra (image F) A := p.ofConv.toAlgebra
    let : IsScalarTower k (image F) (quotient K J) :=
      IsScalarTower.of_algebraMap_eq' i.hom.toAlgHom.comp_algebraMap.symm
    let : IsScalarTower k (image F) A :=
      IsScalarTower.of_algebraMap_eq' p.ofConv.comp_algebraMap.symm
    have : Module.FaithfullyFlat (image F) (quotient K J) := faithfullyFlat_imageι F
    let B := A ⊗[image F] (quotient K J)
    let χ : A →ₐ[k] B := Algebra.TensorProduct.includeLeft
    have hχ : Function.Injective χ := FaithfulSMul.algebraMap_injective A B
    let q : WithConv (quotient K J →ₐ[k] B) :=
      toConv (Algebra.TensorProduct.includeRight.restrictScalars k)
    let t := BialgHom.mapDomain (mkQuotient K J).hom q
    have ht : t ∈ quotientPointsSubgroup K J (CommAlgCat.of k B) := by
      rw [← SetLike.mem_coe, ← _root_.CommHopfAlgCat.range_mapDomain_mkQuotient]
      exact ⟨q, rfl⟩
    have he : BialgHom.mapDomain f.hom (AlgHom.mapValue χ g) =
        BialgHom.mapDomain f.hom t := by
      apply WithConv.ofConv_injective
      ext x
      have hx := congrArg (fun z ↦ z.ofConv x) hp
      simp only [BialgHom.mapDomain_apply_apply] at hx
      simp only [BialgHom.mapDomain_apply_apply, AlgHom.mapValue_apply,
        AlgHom.comp_apply, t, q]
      rw [← BialgHom.comp_apply, ← _root_.CommHopfAlgCat.hom_comp]
      rw [← imageι_mkImage_apply F x, ← hx]
      exact (Algebra.TensorProduct.includeRight.commutes ((mkImage F).hom x)).symm
    have hd := hker B (show AlgHom.mapValue χ g * t⁻¹ ∈
        (BialgHom.mapDomain (A := B) f.hom).ker by
      rw [MonoidHom.mem_ker, map_mul,
        map_inv (BialgHom.mapDomain (A := B) f.hom), he, mul_inv_cancel])
    exact (mapValue_mem_quotientPointsSubgroup_iff K J hχ g).mp
      ((quotientPointsSubgroup K J _).mul_mem_cancel_right
        ((quotientPointsSubgroup K J _).inv_mem ht) |>.mp hd)
  · intro hg
    rw [mem_quotientPointsSubgroup_iff] at hg ⊢
    intro x hx
    rw [BialgHom.mapDomain_apply_apply]
    exact hg _ (HopfIdeal.mem_comap.mp hx)

end CommHopfAlgCat.Hom
