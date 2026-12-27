/-
Copyright (c) 2026 Jincheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jincheng Guu
-/
module

public import TauCeti.CategoryTheory.Bicategory.SemistrictMonoidal.Tensor

/-!
# Associator coherence of the binary tensor comparison

The existing binary tensor composition comparison preserves the associator. Its two
threefold comparison paths expand to the same six-arrow word. After their common forward
crossing, the remaining two crossings are disjoint; bicategorical interchange compares them.
The strict associator transports are retained when recovering the homogeneous equation used
by the associator field of Mathlib's `Pseudofunctor`.

## References

* M. Kapranov and V. Voevodsky, *2-Categories and Zamolodchikov Tetrahedra Equations*,
  §4.1, pp. 220–221 (the composition prisms), and §4.3, p. 225 (semistrictness).
-/

public section

universe w v u

namespace TauCeti.SemistrictMonoidal

open CategoryTheory Bicategory

variable {B : Type u} [Bicategory.{w, v} B] [SemistrictMonoidal B]

section

variable {a b c k d e i j : B}

private theorem tensorMapComp_assoc_heq (f₁ : a ⟶ b) (f₂ : b ⟶ c) (f₃ : c ⟶ k)
    (g₁ : d ⟶ e) (g₂ : e ⟶ i) (g₃ : i ⟶ j) :
    (tensorMapComp f₁ (f₂ ≫ f₃) g₁ (g₂ ≫ g₃)).hom ≫
      (tensorLeftMap a g₁ ≫ tensorRightMap f₁ e) ◁
        (tensorMapComp f₂ f₃ g₂ g₃).hom ≍
    (tensorMapComp (f₁ ≫ f₂) f₃ (g₁ ≫ g₂) g₃).hom ≫
      (tensorMapComp f₁ f₂ g₁ g₂).hom ▷
        (tensorLeftMap c g₃ ≫ tensorRightMap f₃ j) := by
  simp only [tensorMapComp_hom, tensorator_hom_comp_left, tensorator_hom_comp_right,
    comp_whiskerRight, whiskerLeft_comp, Strict.associator_eqToIso, Category.assoc]
  simp_rw [whiskerRight_congr (tensorRightMap_comp f₂ f₃ j),
    congr_whiskerLeft (tensorLeftMap_comp a g₁ g₂)]
  simp only [comp_whiskerLeft, whiskerRight_comp, whisker_assoc, Category.assoc,
    Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
    whiskerLeft_comp, comp_whiskerRight, whiskerLeft_eqToHom, eqToHom_whiskerRight,
    eqToHom_trans_assoc, eqToHom_trans, eqToHom_comp_heq_iff, heq_eqToHom_comp_iff]
  refine comp₂_heq (C := B) rfl rfl HEq.rfl HEq.rfl ?_ HEq.rfl ?_
  · apply heq_of_eq
    simp only [Strict.assoc]
  · have key := congrArg (fun z => (tensorLeftMap a g₁ ◁ z) ▷ tensorRightMap f₃ j)
      (whisker_exchange (tensorator f₁ g₂).hom (tensorator f₂ g₃).hom)
    simp only [whiskerLeft_comp, comp_whiskerRight] at key
    have hk := heq_of_eq key.symm
    simp only [comp_whiskerLeft, whiskerRight_comp, whisker_assoc,
      Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, whiskerLeft_comp,
      comp_whiskerRight, whiskerLeft_eqToHom, eqToHom_whiskerRight, Category.assoc,
      eqToHom_trans_assoc, eqToHom_trans, eqToHom_comp_heq_iff, heq_eqToHom_comp_iff] at hk
    simp only [eqToHom_comp_heq_iff, heq_eqToHom_comp_iff]
    simp only [← Category.assoc, comp_eqToHom_heq_iff, heq_comp_eqToHom_iff] at hk ⊢
    exact hk

end

private theorem tensorPrelaxFunctorMapComp_hom_heq {a b c : B × B}
    (f : a ⟶ b) (g : b ⟶ c) :
    (tensorPrelaxFunctorMapComp f g).hom ≍ (tensorMapComp f.1 g.1 f.2 g.2).hom := by
  have homs {p q : B × B} (hp : p = q) {X Y : p.1 ⟶ p.2} {X' Y' : q.1 ⟶ q.2}
      (hx : X ≍ X') (hy : Y ≍ Y') {i : X ≅ Y} {j : X' ≅ Y'} (hi : i ≍ j) :
      i.hom ≍ j.hom := by
    cases hp
    exact Iso.hom_heq_of_heq (eq_of_heq hx) (eq_of_heq hy) hi
  exact homs
    (p := ((tensorPrelaxFunctor (B := B)).obj a, (tensorPrelaxFunctor (B := B)).obj c))
    (q := (a.1 ⊠ a.2, c.1 ⊠ c.2))
    (i := tensorPrelaxFunctorMapComp f g) (j := tensorMapComp f.1 g.1 f.2 g.2)
    (Prod.ext (tensorPrelaxFunctor_obj a) (tensorPrelaxFunctor_obj c))
    (tensorPrelaxFunctor_map (f ≫ g))
    (comp_heq (tensorPrelaxFunctor_obj a) (tensorPrelaxFunctor_obj b)
      (tensorPrelaxFunctor_obj c) (tensorPrelaxFunctor_map f) (tensorPrelaxFunctor_map g))
    (tensorPrelaxFunctorMapComp_heq f g)

private theorem tensorPrelaxFunctor_assoc_heq {a b c d : B × B}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (tensorPrelaxFunctorMapComp f (g ≫ h)).hom ≫
      (tensorPrelaxFunctor (B := B)).map f ◁ (tensorPrelaxFunctorMapComp g h).hom ≍
    (tensorPrelaxFunctorMapComp (f ≫ g) h).hom ≫
      (tensorPrelaxFunctorMapComp f g).hom ▷ (tensorPrelaxFunctor (B := B)).map h := by
  have ha := tensorPrelaxFunctor_obj a
  have hb := tensorPrelaxFunctor_obj b
  have hc := tensorPrelaxFunctor_obj c
  have hd := tensorPrelaxFunctor_obj d
  have hf := tensorPrelaxFunctor_map f
  have hg := tensorPrelaxFunctor_map g
  have hh := tensorPrelaxFunctor_map h
  have hfg := comp_heq ha hb hc hf hg
  have hgh := comp_heq hb hc hd hg hh
  have hr := comp₂_heq (C := B) ha hd (tensorPrelaxFunctor_map (f ≫ (g ≫ h)))
    (comp_heq ha hb hd hf (tensorPrelaxFunctor_map (g ≫ h)))
    (comp_heq ha hb hd hf hgh) (tensorPrelaxFunctorMapComp_hom_heq f (g ≫ h))
    (whiskerLeft_heq (X := B) ha hb hd hf (tensorPrelaxFunctor_map (g ≫ h)) hgh
      (tensorPrelaxFunctorMapComp_hom_heq g h))
  have hl := comp₂_heq (C := B) ha hd (tensorPrelaxFunctor_map ((f ≫ g) ≫ h))
    (comp_heq ha hc hd (tensorPrelaxFunctor_map (f ≫ g)) hh)
    (comp_heq ha hc hd hfg hh) (tensorPrelaxFunctorMapComp_hom_heq (f ≫ g) h)
    (whiskerRight_heq (X := B) ha hc hd (tensorPrelaxFunctor_map (f ≫ g)) hfg hh
      (tensorPrelaxFunctorMapComp_hom_heq f g))
  exact hr.trans ((tensorMapComp_assoc_heq f.1 g.1 h.1 f.2 g.2 h.2).trans hl.symm)

/-- The binary tensor preserves the associator through its specified composition comparisons.
This is the homogeneous equation for Mathlib's pseudofunctor associator field. -/
theorem tensorPrelaxFunctor_map₂_associator {a b c d : B × B}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (tensorPrelaxFunctor (B := B)).map₂ (α_ f g h).hom =
      (tensorPrelaxFunctorMapComp (f ≫ g) h).hom ≫
        (tensorPrelaxFunctorMapComp f g).hom ▷ (tensorPrelaxFunctor (B := B)).map h ≫
        (α_ ((tensorPrelaxFunctor (B := B)).map f)
          ((tensorPrelaxFunctor (B := B)).map g) ((tensorPrelaxFunctor (B := B)).map h)).hom ≫
        (tensorPrelaxFunctor (B := B)).map f ◁ (tensorPrelaxFunctorMapComp g h).inv ≫
        (tensorPrelaxFunctorMapComp f (g ≫ h)).inv := by
  simp only [← Category.assoc, ← whiskerLeftIso_inv]
  rw [Iso.eq_comp_inv, Iso.eq_comp_inv]
  simp only [Category.assoc, whiskerLeftIso_hom]
  conv_rhs => rw [← Category.assoc]
  apply ((tensorPrelaxFunctor (B := B)).associator_pasting_eq_iff_heq f g h _ _).2
  exact tensorPrelaxFunctor_assoc_heq f g h

end TauCeti.SemistrictMonoidal
