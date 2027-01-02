/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections

/-!
# External products of a section and a morphism

For maps `f` and `g` with common source, `Scheme.Hom.externalProduct` tensors the section
pulled back along `f` on the left with the morphism pulled back along `g` on the right.
The maps need not be projections.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Hom

universe u
variable {X Z P : Scheme.{u}}

/-- The external product `s ⊠ m : g^* N ⟶ f^* E ⊗ g^* M` of a section `s` of `E` and a morphism
`m : N ⟶ M`. It sends `g^* n` to `f^* s ⊗ g^* (m(n))` for each section `n` of `N`. -/
def externalProduct (f : P ⟶ Z) (g : P ⟶ X) {M N : X.Modules} {E : Z.Modules}
    (s : Γ(E, ⊤)) (m : N ⟶ M) :
    (pullback g).obj N ⟶ (pullback f).obj E ⊗ (pullback g).obj M :=
  (pullback g).map m ≫ (λ_ _).inv ≫
    ((pullback f).obj E).unitHomEquivTop.symm (f.pullbackSectionsLE E ⊤ ⊤ f.preimage_top.ge s) ▷ _

variable (f : P ⟶ Z) (g : P ⟶ X) {M N : X.Modules} {E : Z.Modules}

/-- The external product is the pullback of `m`, followed by tensoring on the left with `f^* s`. -/
lemma externalProduct_def (s : Γ(E, ⊤)) (m : N ⟶ M) :
    externalProduct f g s m = (pullback g).map m ≫ (λ_ _).inv ≫
      ((pullback f).obj E).unitHomEquivTop.symm (f.pullbackSectionsLE E ⊤ ⊤ f.preimage_top.ge s) ▷
        (pullback g).obj M :=
  (rfl)

/-- On a section pulled back from `U`, the external product tensors the restriction of `f^* s`
with the pullback of the image under `m`. -/
@[simp]
lemma externalProduct_app_pullbackSections (s : Γ(E, ⊤)) (m : N ⟶ M) (U : X.Opens) (n : Γ(N, U)) :
    (f.externalProduct g s m).app (g ⁻¹ᵁ U) (g.pullbackSections N U n) =
      tmulRight ((pullback f).obj E) (g.pullbackSections M U (m.app U n))
        (f.pullbackSectionsLE E ⊤ (g ⁻¹ᵁ U) (le_top.trans f.preimage_top.ge) s) := by
  have h : f.externalProduct g s m = (pullback g).map m ≫
      tensorWithSection ((pullback g).obj M) (f.pullbackSectionsLE E ⊤ ⊤ f.preimage_top.ge s) ≫
        (β_ _ _).hom := by
    -- Regard the sheaf unit in the section equivalence as the tensor unit of P.Modules.
    let a : 𝟙_ P.Modules ⟶ (pullback f).obj E :=
      ((pullback f).obj E).unitHomEquivTop.symm (f.pullbackSectionsLE E ⊤ ⊤ f.preimage_top.ge s)
    let F := (pullback g).obj M
    rw [externalProduct_def, tensorWithSection_def]
    change (pullback g).map m ≫ (λ_ F).inv ≫ a ▷ F =
      (pullback g).map m ≫ ((ρ_ F).inv ≫ F ◁ a) ≫ (β_ _ _).hom
    rw [Category.assoc (ρ_ F).inv, BraidedCategory.braiding_naturality_right,
      rightUnitor_inv_braiding_assoc]
  rw [h]
  simp only [Scheme.Modules.Hom.comp_app_apply, pullbackSections_naturality,
    tensorWithSection_app_apply, braiding_hom_app_tmulRight, presheaf_map_pullbackSectionsLE]

end AlgebraicGeometry.Scheme.Hom
