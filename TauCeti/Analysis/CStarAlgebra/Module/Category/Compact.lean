/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.Self
public import TauCeti.Analysis.CStarAlgebra.Module.Category.Biproduct
public import TauCeti.CategoryTheory.Preadditive.MorphismIdeal.Linear
import TauCeti.Analysis.CStarAlgebra.Module.Factorization
import TauCeti.CategoryTheory.Preadditive.MorphismIdeal.Biproduct

/-!
# The closed ideal of module-compact morphisms

The spaces of module-compact operators form a dagger-stable two-sided ideal
`TauCeti.HilbertModuleCat.compactIdeal` of the C*-category of Hilbert modules.
On a finite orthogonal sum its endomorphism component is the compact linking algebra.
Membership can be tested on the individual matrix entries of the concrete direct sum.

For right Hilbert modules over a possibly nonunital C*-algebra `B`, the ideal is generated
as a closed ideal by the left multiplications on the self-module `B`. In particular one
need not put the identity of the self-module in the ideal. The key input is the special
factorization of Hilbert module vectors (`CStarModule.existsUnique_inner_self_smul_eq`),
which allows the self-module to mediate rank-one operators even without a unit.

## References

* E. C. Lance, *Hilbert C⋆-Modules: A Toolkit for Operator Algebraists*, Chapter 1.
* I. Raeburn and D. P. Williams, *Morita Equivalence and Continuous-Trace C⋆-Algebras*,
  Proposition 2.31.
-/

public section

noncomputable section

open CategoryTheory Limits
open scoped WithCStarModule

universe w w' v u

namespace TauCeti.HilbertModuleCat

variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {X Y : HilbertModuleCat.{v} A}

variable (A) in
/-- The two-sided ideal of module-compact operators in the category of Hilbert modules. -/
def compactIdeal : MorphismIdeal (HilbertModuleCat.{v} A) where
  hom X Y := (AdjointableMap.compactOperator A X Y).toAddSubgroup.comap
    (homAddEquiv (X := X) (Y := Y)).toAddMonoidHom
  comp_mem_left := by
    intro X Y Z f g h
    simp only [AddSubgroup.mem_comap, AddEquiv.coe_toAddMonoidHom, homAddEquiv_apply,
      hom_comp] at h ⊢
    exact AdjointableMap.comp_mem_compactOperator_right h f.hom
  comp_mem_right := by
    intro X Y Z f g h
    simp only [AddSubgroup.mem_comap, AddEquiv.coe_toAddMonoidHom, homAddEquiv_apply,
      hom_comp] at h ⊢
    exact AdjointableMap.comp_mem_compactOperator_left g.hom h

/-- Membership is module compactness of the underlying operator. -/
theorem mem_compactIdeal_iff (f : X ⟶ Y) :
    f ∈ (compactIdeal A).hom X Y ↔ f.hom ∈ AdjointableMap.compactOperator A X Y := by
  simp [compactIdeal]

/-- The compact ideal is invariant under dagger. -/
@[simp] theorem dagger_mem_compactIdeal_iff (f : X ⟶ Y) :
    dagger f ∈ (compactIdeal A).hom Y X ↔ f ∈ (compactIdeal A).hom X Y := by
  simp only [mem_compactIdeal_iff, hom_dagger, AdjointableMap.adjoint_mem_compactOperator_iff]

/-- Every component of the compact ideal is norm closed. -/
theorem isClosed_compactIdeal_hom (X Y : HilbertModuleCat.{v} A) :
    IsClosed ((compactIdeal A).hom X Y : Set (X ⟶ Y)) := by
  have hc : Continuous (Hom.hom : (X ⟶ Y) → AdjointableMap A X Y) := by
    simpa only [← funext homLinearIsometryEquiv_apply] using
      (homLinearIsometryEquiv (X := X) (Y := Y)).continuous
  have he : ((compactIdeal A).hom X Y : Set (X ⟶ Y)) =
      Hom.hom ⁻¹' (AdjointableMap.compactOperator A X Y : Set (AdjointableMap A X Y)) :=
    Set.ext fun f ↦ mem_compactIdeal_iff f
  rw [he]
  exact AdjointableMap.isClosed_compactOperator.preimage hc

/-- The endomorphism component corresponds under the canonical star algebra equivalence
to the closed two-sided ideal of compact operators on the module. -/
theorem endStarAlgEquiv_mem_compactOperatorIdeal_iff (X : HilbertModuleCat.{v} A)
    (a : End X) :
    X.endStarAlgEquiv a ∈ AdjointableMap.compactOperatorIdeal A X ↔
      a.asHom ∈ (compactIdeal A).hom X X := by
  rw [AdjointableMap.mem_compactOperatorIdeal, endStarAlgEquiv_apply, mem_compactIdeal_iff]

/-- Among ideals with closed components, inclusion of the compact ideal is detected on
rank-one operators. -/
theorem compactIdeal_le_iff (I : MorphismIdeal (HilbertModuleCat.{v} A))
    (hI : ∀ X Y, IsClosed (I.hom X Y : Set (X ⟶ Y))) :
    compactIdeal A ≤ I ↔ ∀ (X Y : HilbertModuleCat.{v} A) (x : Y) (y : X),
      ofHom (AdjointableMap.rankOne A x y) ∈ I.hom X Y := by
  constructor
  · intro h X Y x y
    apply MorphismIdeal.le_def.mp h
    rw [mem_compactIdeal_iff, hom_ofHom]
    exact AdjointableMap.rankOne_mem_compactOperator _ _
  · intro h
    refine MorphismIdeal.le_def.mpr fun X Y f hf ↦ ?_
    let e := (homLinearIsometryEquiv (X := X) (Y := Y)).symm
    let p := (I.homSubmodule ℂ X Y).comap e.toLinearEquiv.toLinearMap
    have mem (T : AdjointableMap A X Y) : T ∈ p ↔ ofHom T ∈ I.hom X Y := by
      simp only [p, e, Submodule.mem_comap, LinearEquiv.coe_toLinearMap,
        LinearIsometryEquiv.coe_toLinearEquiv, homLinearIsometryEquiv_symm_apply,
        MorphismIdeal.mem_homSubmodule]
    have hp : IsClosed (p : Set (AdjointableMap A X Y)) := by
      have he : (p : Set (AdjointableMap A X Y)) = e ⁻¹' (I.hom X Y : Set (X ⟶ Y)) := by
        ext T
        simp only [SetLike.mem_coe, mem, Set.mem_preimage, e, homLinearIsometryEquiv_symm_apply]
      rw [he]
      exact (hI X Y).preimage e.continuous
    have hle : AdjointableMap.compactOperator A X Y ≤ p :=
      (AdjointableMap.compactOperator_le_iff hp).mpr fun x y ↦ (mem _).mpr (h X Y x y)
    have hm : ofHom f.hom ∈ I.hom X Y := (mem _).mp (hle ((mem_compactIdeal_iff f).mp hf))
    rwa [ofHom_hom] at hm

section DirectSum

variable {J : Type w} {K : Type w'} [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K]

/-- A map between concrete finite orthogonal sums is compact exactly when all its
matrix entries are compact. This applies also to the compact ideal in a linking algebra. -/
theorem mem_compactIdeal_piBicone_iff
    (F : J → HilbertModuleCat.{max w w' v} A)
    (G : K → HilbertModuleCat.{max w w' v} A)
    (f : (piBicone.{w, max w' v} F).pt ⟶ (piBicone.{w', max w v} G).pt) :
    f ∈ (compactIdeal A).hom _ _ ↔ ∀ j k,
      (piBicone.{w, max w' v} F).ι j ≫ f ≫ (piBicone.{w', max w v} G).π k ∈
        (compactIdeal A).hom (F j) (G k) := by
  let c := piBicone.{w, max w' v} F
  let d := piBicone.{w', max w v} G
  let I := compactIdeal.{max w w' v} A
  refine ⟨fun hf j k ↦ I.comp_mem_left _ (I.comp_mem_right _ hf), fun h ↦ ?_⟩
  have hm : biproduct.desc c.ι ≫ f ≫ biproduct.lift d.π ∈
      I.hom (⨁ F) (⨁ G) := by
    rw [I.mem_biproduct_iff]
    simpa only [Category.assoc, biproduct.ι_desc_assoc, biproduct.lift_π] using h
  have ht := I.comp_mem_left (biproduct.lift c.π)
    (I.comp_mem_right (biproduct.desc d.ι) hm)
  simp only [c, d, Category.assoc, biproduct.lift_desc,
    IsBilimit.total (isBilimitPiBicone.{w', max w v} G), Category.comp_id] at ht
  simpa only [← Category.assoc, biproduct.lift_desc,
    IsBilimit.total (isBilimitPiBicone.{w, max w' v} F), Category.id_comp] using ht

end DirectSum

section Right

variable {B : Type u} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- Every vector in a right Hilbert module is the image of a coefficient under a
rank-one operator out of the self-module. -/
theorem exists_rankOne_apply_eq (X : HilbertModuleCat.{v} Bᵐᵒᵖ) (x : X) :
    ∃ (z : X) (a : B), AdjointableMap.rankOne Bᵐᵒᵖ z a a = x := by
  obtain ⟨z, hz, -⟩ := CStarModule.existsUnique_inner_self_smul_eq (A := Bᵐᵒᵖ) x
  obtain ⟨a, ha⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
    (MulOpposite.unop_nonneg.mpr (CStarModule.inner_self_nonneg (A := Bᵐᵒᵖ) (x := z)))
  exact ⟨z, a, by rw [AdjointableMap.rankOne_apply, CStarModule.inner_mulOpposite, ← ha,
    MulOpposite.op_unop, hz]⟩

/-- The compact ideal on right Hilbert modules is the smallest closed morphism ideal
containing the left multiplications on the right self-module. -/
theorem compactIdeal_le_iff_mulLeft (I : MorphismIdeal (HilbertModuleCat.{u} Bᵐᵒᵖ))
    (hI : ∀ X Y, IsClosed (I.hom X Y : Set (X ⟶ Y))) :
    compactIdeal Bᵐᵒᵖ ≤ I ↔ ∀ b : B,
      ofHom (AdjointableMap.mulLeft B b) ∈ I.hom (of Bᵐᵒᵖ B) (of Bᵐᵒᵖ B) := by
  constructor
  · intro h b
    apply MorphismIdeal.le_def.mp h
    rw [mem_compactIdeal_iff, hom_ofHom]
    exact AdjointableMap.mulLeft_mem_compactOperator _
  · intro h
    rw [compactIdeal_le_iff I hI]
    intro X Y x y
    obtain ⟨z, a, ha⟩ := exists_rankOne_apply_eq Y x
    obtain ⟨w, b, hb⟩ := exists_rankOne_apply_eq X y
    let S : of Bᵐᵒᵖ B ⟶ Y := ofHom (AdjointableMap.rankOne Bᵐᵒᵖ z a)
    let T : X ⟶ of Bᵐᵒᵖ B := ofHom (AdjointableMap.rankOne Bᵐᵒᵖ b w)
    have heq : T ≫ ofHom (AdjointableMap.mulLeft B (a * star b)) ≫ S =
        ofHom (AdjointableMap.rankOne Bᵐᵒᵖ x y) := by
      apply hom_ext
      simp only [S, T, hom_comp, hom_ofHom, ← AdjointableMap.rankOne_eq_mulLeft]
      rw [AdjointableMap.comp_rankOne _ a b, ha, AdjointableMap.rankOne_comp,
        AdjointableMap.adjoint_rankOne, hb]
    rw [← heq]
    exact I.comp_mem_left T (I.comp_mem_right S (h _))

end Right

end TauCeti.HilbertModuleCat
