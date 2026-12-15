/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.Grp.Limits
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Abelian.ContractedProduct
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Connecting

/-!
# The connecting map of a central extension is a homomorphism

Let `1 → A → B → Q → 1` be a short exact sequence of sheaves of groups on a site `(C, J)` whose
kernel `A` is central in `B`: the sections of `A` commute with those of `B`. Then `A` is a sheaf
of commutative groups, so its torsor classes `NonabelianH1 A` form a commutative monoid under the
contracted product. The connecting map `Q(C) → H¹(A)`, sending a global section `q` of `Q` to the
class of its torsor of lifts, is a homomorphism for this structure: multiplying local lifts,
`(b, b') ↦ b * b'`, sends lifts of `q` and of `q'` to lifts of `q * q'`, and is equivariant in
each variable because `A` is central, so it induces an isomorphism from the contracted product of
the torsors of lifts of `q` and `q'` to the torsor of lifts of `q * q'`.

For a short exact sequence of abelian sheaves this says that the contracted product of torsors
corresponds to the sum in sheaf cohomology `H¹`, since every torsor class is the class of a
torsor of lifts for an injective embedding
(`CategoryTheory.Sheaf.NonabelianH1.equivSheafH_mul`).

## Main declarations

* `CategoryTheory.Sheaf.NonabelianH1.connecting_mul`: the connecting map of a central extension
  sends products of global sections to contracted products of torsor classes.

## References

* J.-P. Serre, *Galois cohomology*, Chapter I, §5.7, for the cohomology sequence of a central
  subgroup in the nonabelian cohomology of profinite groups.
-/

public noncomputable section

open CategoryTheory Opposite MonoidalCategory

universe w v u

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {A B Q : Sheaf J GrpCat.{w}} {i : A ⟶ B} {π : B ⟶ Q}

namespace IsGroupExtension

variable (hE : IsGroupExtension i π) (q q' : (Q.obj ⋙ forget GrpCat).sections)

/-- Multiplication of local lifts, `(b, b') ↦ b * b'`, sends local lifts of `q` and of `q'` to
local lifts of `q * q'`. -/
private def liftsMul : (hE.lifts q).sheaf ⊗ (hE.lifts q').sheaf ⟶ (hE.lifts (q * q')).sheaf :=
  ObjectProperty.homMk
    { app U := ↾fun x ↦ (hE.liftsObjEquiv (q * q') U).symm
        ⟨(hE.liftsObjEquiv q U x.1).val * (hE.liftsObjEquiv q' U x.2).val, by
          rw [map_mul, (hE.liftsObjEquiv q U x.1).property,
            (hE.liftsObjEquiv q' U x.2).property, GrpCat.sections_mul_val]⟩
      naturality U V f := by
        ext x
        refine (hE.liftsObjEquiv (q * q') V).injective (Subtype.ext ?_)
        simp only [TypeCat.Fun.toFun_apply, comp_apply, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk,
          Equiv.apply_symm_apply, liftsObjEquiv_map, map_mul]
        -- The restriction maps of a product of sheaves restrict both components.
        exact congrArg₂ (· * ·) (hE.liftsObjEquiv_map q f x.1) (hE.liftsObjEquiv_map q' f x.2) }

/-- On local lifts, `liftsMul` multiplies the underlying sections of `B`. -/
private lemma liftsObjEquiv_liftsMul_hom_app {U : Cᵒᵖ}
    (x : ((hE.lifts q).sheaf ⊗ (hE.lifts q').sheaf).obj.obj U) :
    (hE.liftsObjEquiv (q * q') U ((liftsMul hE q q').hom.app U x)).val =
      (hE.liftsObjEquiv q U x.1).val * (hE.liftsObjEquiv q' U x.2).val := by
  simp only [liftsMul, ObjectProperty.homMk_hom, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk,
    Equiv.apply_symm_apply]

end IsGroupExtension

namespace NonabelianH1

variable [HasWeakSheafify J (Type w)] [J.WEqualsLocallyBijective (Type w)]
  [∀ U, IsMulCommutative (A.obj.obj U)]

/-- The connecting map `Q(C) → H¹(A)` of a central extension `1 → A → B → Q → 1` of sheaves of
groups is a homomorphism: the torsor of lifts of a product `q * q'` of global sections of `Q` is
the contracted product of the torsors of lifts of `q` and of `q'`. -/
theorem connecting_mul (hE : IsGroupExtension i π)
    (hc : ∀ (U : Cᵒᵖ) (a : A.obj.obj U) (b : B.obj.obj U), i.hom.app U a * b = b * i.hom.app U a)
    (q q' : (Q.obj ⋙ forget GrpCat).sections) :
    connecting hE (q * q') = connecting hE q * connecting hE q' := by
  rw [connecting_def, connecting_def, connecting_def, mk_mul_mk]
  refine (mk_eq_mk_of_hom (Torsor.mulLift (hE.liftsMul q q') (fun U a b b' ↦ ?_)
    fun U a b b' ↦ ?_)).symm <;>
  refine (hE.liftsObjEquiv (q * q') U).injective (Subtype.ext ?_) <;>
  simp only [hE.liftsObjEquiv_liftsMul_hom_app, hE.liftsObjEquiv_smul]
  · exact mul_assoc _ _ _
  · rw [← mul_assoc, ← hc, mul_assoc]

end NonabelianH1

end CategoryTheory.Sheaf
