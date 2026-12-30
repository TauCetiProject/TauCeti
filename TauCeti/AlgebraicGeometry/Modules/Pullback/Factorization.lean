/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

/-!
# Pullbacks of modules along a factored morphism

Let `a = f ≫ c` be a factorization of a morphism of schemes. An isomorphism `c^* M ≅ N` and an
isomorphism `f^* N ≅ P` give an isomorphism `a^* M ≅ P`. This is how the pullback of a sheaf is
identified when `a` is only given as a composite, for instance the pullback of a twisting sheaf to
a chart or along a classifying map.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.pullbackObjIsoOfEqComp`: the isomorphism `a^* M ≅ P`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.pullbackObjIsoOfEqComp_hom`: its underlying morphism.
* `AlgebraicGeometry.Scheme.Modules.pullbackObjIsoOfEqComp_hom_app_pullbackSections`: its value on
  the pullback of a section, and `pullbackObjIsoOfEqComp_hom_app_pullbackSectionsLE` on its
  restriction to a smaller open.
-/

public section

noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y Z : Scheme.{u}} {f : X ⟶ Y} {c : Y ⟶ Z} {a : X ⟶ Z} (h : a = f ≫ c)
  {M : Z.Modules} {N : Y.Modules} {P : X.Modules} (φ : (pullback c).obj M ≅ N)
  (ψ : (pullback f).obj N ≅ P)

/-- If `a = f ≫ c`, isomorphisms `φ : c^* M ≅ N` and `ψ : f^* N ≅ P` give an isomorphism
`a^* M ≅ P`, the composite `a^* M ≅ f^* c^* M ≅ f^* N ≅ P`. -/
def pullbackObjIsoOfEqComp : (pullback a).obj M ≅ P :=
  (pullbackCongr h).app M ≪≫ (pullbackComp f c).symm.app M ≪≫ (pullback f).mapIso φ ≪≫ ψ

/-- The morphism underlying `pullbackObjIsoOfEqComp` as a composite. -/
-- Not `simp`: it would unfold the isomorphism before its value on pulled-back sections applies.
theorem pullbackObjIsoOfEqComp_hom :
    (pullbackObjIsoOfEqComp h φ ψ).hom =
      (pullbackCongr h).hom.app M ≫ (pullbackComp f c).inv.app M ≫
        (pullback f).map φ.hom ≫ ψ.hom :=
  (rfl)

/-- On the pullback of a section `s` of `M` along `a = f ≫ c`, the isomorphism
`pullbackObjIsoOfEqComp h φ ψ` pulls `s` back along `c`, applies `φ`, pulls back along `f` and
applies `ψ`. -/
@[simp]
theorem pullbackObjIsoOfEqComp_hom_app_pullbackSections (W : Z.Opens) (s : Γ(M, W)) :
    (pullbackObjIsoOfEqComp h φ ψ).hom.app (a ⁻¹ᵁ W) (a.pullbackSections M W s) =
      P.presheaf.map (eqToHom (congrArg (· ⁻¹ᵁ W) h)).op
        (ψ.hom.app (f ⁻¹ᵁ c ⁻¹ᵁ W)
          (f.pullbackSections N (c ⁻¹ᵁ W)
            (φ.hom.app (c ⁻¹ᵁ W) (c.pullbackSections M W s)))) := by
  have e : (pullbackCongr h).hom.app M = eqToHom (congrArg (fun k ↦ (pullback k).obj M) h) := by
    simp [pullbackCongr]
  rw [pullbackObjIsoOfEqComp_hom, e]
  exact (eqToHom_comp_app_pullbackSections h M _ W s).trans
    (congrArg _ (pullbackComp_inv_comp_app_pullbackSections f c φ.hom ψ.hom W s))

/-- On the pullback of a section `s` of `M` along `a = f ≫ c`, restricted to opens `V ≤ f⁻¹ V'`
and `V' ≤ c⁻¹ W`, the isomorphism `pullbackObjIsoOfEqComp h φ ψ` pulls `s` back along `c` to
`V'`, applies `φ`, pulls back along `f` to `V` and applies `ψ`. -/
theorem pullbackObjIsoOfEqComp_hom_app_pullbackSectionsLE (W : Z.Opens) (V' : Y.Opens)
    (hV' : V' ≤ c ⁻¹ᵁ W) (V : X.Opens) (hV : V ≤ f ⁻¹ᵁ V') (s : Γ(M, W)) :
    (pullbackObjIsoOfEqComp h φ ψ).hom.app V
        (a.pullbackSectionsLE M W V (h ▸ hV.trans (f.preimage_mono hV')) s) =
      ψ.hom.app V
        (f.pullbackSectionsLE N V' V hV (φ.hom.app V' (c.pullbackSectionsLE M W V' hV' s))) := by
  simp only [pullbackObjIsoOfEqComp_hom, Hom.comp_app, ConcreteCategory.comp_apply]
  rw [Scheme.Hom.pullbackSectionsLE_congr _ _ _ _ _ h,
    Scheme.Hom.pullbackSectionsLE_comp c M W f V' hV' hV, Scheme.Hom.pullbackSectionsLE_naturality]

end AlgebraicGeometry.Scheme.Modules
