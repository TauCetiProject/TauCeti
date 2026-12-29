/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Bicategory.SemistrictMonoidal.Co
public import TauCeti.CategoryTheory.Bicategory.SemistrictMonoidal.Tensor.Basic
import TauCeti.CategoryTheory.EqToHom

/-!
# The binary Gray tensor under 2-cell reversal

The binary tensor on the 2-cell dual of a semistrict monoidal bicategory is the opposite of the
original binary tensor.  The product of the two opposite hom-categories is identified with the
opposite of their product by `CategoryTheory.prodOpEquiv`.  Under this identification, removing
the opposite from a tensor map reverses its two-cell direction.

Consequently, the forward joint tensorator and the forward composition comparison on the 2-cell
dual become the inverse comparisons in the original bicategory, and conversely.  The identity
comparisons need no separate statement: `tensorMapId_eq_eqToIso` and the `Co` transport simp
lemmas already identify them.

## Main results

* `TauCeti.SemistrictMonoidal.tensorHomFunctor_co_eq_op`: after `CategoryTheory.prodOpEquiv`,
  the local binary tensor on the 2-cell dual is the opposite local binary tensor.
* `TauCeti.SemistrictMonoidal.unop_tensoratorNatIso_hom_app` and
  `TauCeti.SemistrictMonoidal.unop_tensoratorNatIso_inv_app`: removing opposites exchanges the
  two directions of the joint tensorator.
* `TauCeti.SemistrictMonoidal.unop_tensorMapComp_hom` and
  `TauCeti.SemistrictMonoidal.unop_tensorMapComp_inv`: removing opposites exchanges the two
  directions of the composition comparison.

## References

* J. W. Barrett, C. Meusburger, G. Schaumann, *Gray categories with duals and their diagrams*,
  arXiv:1211.0529v3, §4.1, pp. 55–57: the opposite of a weak 2-functor inverts its unit and
  composition comparisons.
* J. C. Baez, M. Neuchl, *Higher dimensional algebra I: braided monoidal 2-categories*,
  Adv. Math. 121 (1996), §2.1, Definition 2 and Lemmas 3–4 (arXiv:q-alg/9511013v2,
  pp. 10–12): the local Gray tensor and its exchange 2-cells.
-/

public section

universe w v u

namespace TauCeti.SemistrictMonoidal

open CategoryTheory Bicategory Opposite TauCeti.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] [SemistrictMonoidal B]

/-- On objects, the local binary tensor on the 2-cell dual is the opposite of the original local
binary tensor after distributing opposite over the product of hom-categories.

This is a characteristic equation rather than a simp lemma: the simp lemma
`tensorHomFunctor_obj` already rewrites each tensor object to its underlying composite of left
and right tensoring, so the left-hand side is not in simp-normal form. -/
theorem unop_tensorHomFunctor_obj {a b c d : Co B} (f : a ⟶ b) (g : c ⟶ d) :
    unop ((tensorHomFunctor a b c d).obj (f, g)) =
      (tensorHomFunctor a.unco b.unco c.unco d.unco).obj (unop f, unop g) := by
  rw [tensorHomFunctor_obj, tensorHomFunctor_obj]
  -- Both sides are the composite of a left and a right tensoring.  They agree by the `rfl`
  -- lemmas `Co.unop_comp₁`, `unop_tensorLeftMap` and `unop_tensorRightMap`, whose endpoints such
  -- as `(a ⊠ d).unco` and `a.unco ⊠ d.unco` agree only definitionally (`unco_tensorObj`), so
  -- they cannot be rewritten in place inside the uncurried composite.
  rfl

/-- On two-cells, the local binary tensor on the 2-cell dual is the opposite of the original
local tensor map. -/
theorem unop_tensorHomFunctor_map {a b c d : Co B} {f f' : a ⟶ b} {g g' : c ⟶ d}
    (α : f ⟶ f') (β : g ⟶ g') :
    ((tensorHomFunctor a b c d).map (X := (f, g)) (Y := (f', g')) (α, β)).unop ≍
      (tensorHomFunctor a.unco b.unco c.unco d.unco).map
        (X := (unop f', unop g')) (Y := (unop f, unop g)) (α.unop, β.unop) := by
  let ηCo : (f, g) ⟶ (f', g') := (α, β)
  have hCoEqMap := tensorPrelaxFunctor_map₂_eq_map (B := Co B)
    (a := (a, c)) (b := (b, d)) (f := (f, g)) (g := (f', g')) ηCo
  have hCoFormula := tensorPrelaxFunctor_map₂ (B := Co B)
    (a := (a, c)) (b := (b, d)) (f := (f, g)) (g := (f', g')) ηCo
  have hCoMap := hCoEqMap.symm.trans hCoFormula
  have hCo := TauCeti.unop_heq
    (tensorHomFunctor_obj a b c d (f, g))
    (tensorHomFunctor_obj a b c d (f', g')) hCoMap
  let ηB : (unop f', unop g') ⟶ (unop f, unop g) := (α.unop, β.unop)
  have hBEqMap := tensorPrelaxFunctor_map₂_eq_map (B := B)
    (a := (a.unco, c.unco)) (b := (b.unco, d.unco))
    (f := (unop f', unop g')) (g := (unop f, unop g)) ηB
  have hBFormula := tensorPrelaxFunctor_map₂ (B := B)
    (a := (a.unco, c.unco)) (b := (b.unco, d.unco))
    (f := (unop f', unop g')) (g := (unop f, unop g)) ηB
  have hBMap := hBEqMap.symm.trans hBFormula
  have hCore :
      (tensorLeftMap₂ a β ▷ tensorRightMap f d ≫
        tensorLeftMap a g' ◁ tensorRightMap₂ α d).unop =
      tensorLeftMap₂ a.unco β.unop ▷ tensorRightMap (unop f') d.unco ≫
        tensorLeftMap a.unco (unop g) ◁ tensorRightMap₂ α.unop d.unco := by
    simp [whisker_exchange]
    -- The remaining whiskered 1-morphisms differ by `unop_tensorLeftMap` and
    -- `unop_tensorRightMap`, which hold by `rfl`; their endpoints agree only definitionally
    -- (`unco_tensorObj`), so `simp` cannot rewrite them under the whiskers.
    rfl
  exact hCo.trans ((heq_of_eq hCore).trans hBMap.symm)

/-- After the product-opposite equivalence, the local binary tensor on the 2-cell dual is the
opposite local binary tensor of the original bicategory. -/
theorem tensorHomFunctor_co_eq_op (a b c d : Co B) :
    tensorHomFunctor a b c d =
      (prodOpEquiv (a.unco ⟶ b.unco) (c.unco ⟶ d.unco)).inverse ⋙
        (tensorHomFunctor a.unco b.unco c.unco d.unco).op := by
  refine Functor.hext (fun X ↦ unop_injective (unop_tensorHomFunctor_obj X.1 X.2)) ?_
  rintro ⟨f, g⟩ ⟨f', g'⟩ ⟨α, β⟩
  rw [Functor.comp_map, prodOpEquiv_inverse_map, Functor.op_map]
  -- Reduce the pattern match in `prodOpEquiv`, cancel `unop` against the morphism it unwraps,
  -- and write the left-hand side as the opposite of its `unop`.
  dsimp only
  rw [Quiver.Hom.unop_op', ← Quiver.Hom.op_unop ((tensorHomFunctor a b c d).map _)]
  exact TauCeti.op_heq (unop_tensorHomFunctor_obj f' g') (unop_tensorHomFunctor_obj f g)
    (unop_tensorHomFunctor_map α β)

/-- The forward joint tensorator on the 2-cell dual is the inverse joint tensorator after
removing opposites. -/
theorem unop_tensoratorNatIso_hom_app (a b c d : Co B)
    (f : a ⟶ b) (g : c ⟶ d) :
    ((tensoratorNatIso a b c d).hom.app (f, g)).unop ≍
      (tensoratorNatIso a.unco b.unco c.unco d.unco).inv.app (unop f, unop g) :=
  (TauCeti.unop_heq (tensorHomFunctor_obj a b c d (f, g))
    (tensorHomFunctorReverse_obj a b c d (f, g))
    (tensoratorNatIso_hom_app a b c d (f, g))).trans
    ((heq_of_eq (unop_tensorator_hom f g)).trans
      (tensoratorNatIso_inv_app a.unco b.unco c.unco d.unco (unop f, unop g)).symm)

/-- The inverse joint tensorator on the 2-cell dual is the forward joint tensorator after
removing opposites. -/
theorem unop_tensoratorNatIso_inv_app (a b c d : Co B)
    (f : a ⟶ b) (g : c ⟶ d) :
    ((tensoratorNatIso a b c d).inv.app (f, g)).unop ≍
      (tensoratorNatIso a.unco b.unco c.unco d.unco).hom.app (unop f, unop g) :=
  (TauCeti.unop_heq (tensorHomFunctorReverse_obj a b c d (f, g))
    (tensorHomFunctor_obj a b c d (f, g))
    (tensoratorNatIso_inv_app a b c d (f, g))).trans
    ((heq_of_eq (unop_tensorator_inv f g)).trans
      (tensoratorNatIso_hom_app a.unco b.unco c.unco d.unco (unop f, unop g)).symm)

/-- The forward binary composition comparison on the 2-cell dual is the inverse comparison after
removing opposites. -/
@[simp]
theorem unop_tensorMapComp_hom {a b c d e h : Co B} (f₁ : a ⟶ b) (f₂ : b ⟶ c)
    (g₁ : d ⟶ e) (g₂ : e ⟶ h) :
    (tensorMapComp f₁ f₂ g₁ g₂).hom.unop =
      (tensorMapComp (unop f₁) (unop f₂) (unop g₁) (unop g₂)).inv := by
  rw [tensorMapComp_hom, tensorMapComp_inv]
  simp
  -- As in `unop_tensorHomFunctor_map`, the associator arguments differ by the `rfl` lemmas
  -- `unop_tensorLeftMap` and `unop_tensorRightMap`, whose endpoints agree only definitionally.
  rfl

/-- The inverse binary composition comparison on the 2-cell dual is the forward comparison after
removing opposites. -/
@[simp]
theorem unop_tensorMapComp_inv {a b c d e h : Co B} (f₁ : a ⟶ b) (f₂ : b ⟶ c)
    (g₁ : d ⟶ e) (g₂ : e ⟶ h) :
    (tensorMapComp f₁ f₂ g₁ g₂).inv.unop =
      (tensorMapComp (unop f₁) (unop f₂) (unop g₁) (unop g₂)).hom := by
  rw [tensorMapComp_inv, tensorMapComp_hom]
  simp
  -- As in `unop_tensorHomFunctor_map`, the associator arguments differ by the `rfl` lemmas
  -- `unop_tensorLeftMap` and `unop_tensorRightMap`, whose endpoints agree only definitionally.
  rfl

end TauCeti.SemistrictMonoidal
