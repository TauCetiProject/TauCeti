/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Bicategory.SemistrictMonoidal.Co
public import TauCeti.CategoryTheory.Bicategory.SemistrictMonoidal.Tensor
import TauCeti.CategoryTheory.EqToHom

/-!
# The binary Gray tensor under 2-cell reversal

The binary tensor on the 2-cell dual of a semistrict monoidal bicategory is the opposite of the
original binary tensor.  The product of the two opposite hom-categories is identified with the
opposite of their product by `CategoryTheory.prodOpEquiv`.  Under this identification, removing
the opposite from a tensor map reverses its two-cell direction.

Consequently, the forward tensorator and the forward unit and composition comparisons on the
2-cell dual become the inverse comparisons in the original bicategory.  The statements below
record both directions, including the corresponding bundled prelax-functor comparisons.
-/

public section

universe w v u

namespace TauCeti.SemistrictMonoidal

open CategoryTheory Bicategory Opposite TauCeti.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] [SemistrictMonoidal B]

/-- Remove the opposite from both components of a pair of 1-morphisms. -/
abbrev unopPairHom {a b : Co B × Co B} (f : a ⟶ b) :
    (a.1.unco, a.2.unco) ⟶ (b.1.unco, b.2.unco) :=
  (unop f.1, unop f.2)

/-- Remove the opposite from both components of a pair of 2-morphisms, reversing its direction. -/
abbrev unopPair₂ {a b : Co B × Co B} {f g : a ⟶ b} (η : f ⟶ g) :
    unopPairHom g ⟶ unopPairHom f :=
  (η.1.unop, η.2.unop)

/-- On objects, the local binary tensor on the 2-cell dual is the opposite of the original local
binary tensor after distributing opposite over the product of hom-categories.

This is a characteristic equation rather than a simp lemma: `tensorHomFunctor` is generated with
`@[simps! obj]`, so `tensorHomFunctor_obj` already rewrites both sides into the uncurried
`precomposing` form, and a simp-normal restatement would mention that form instead of the two
local tensors it characterises. -/
theorem unop_tensorHomFunctor_obj {a b c d : Co B} (f : a ⟶ b) (g : c ⟶ d) :
    unop ((tensorHomFunctor a b c d).obj (f, g)) =
      (tensorHomFunctor a.unco b.unco c.unco d.unco).obj (unop f, unop g) := by
  rw [tensorHomFunctor_obj, tensorHomFunctor_obj]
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
  have h := Opposite.op_heq (unop_tensorHomFunctor_map α β)
  exact HEq.rfl.trans (h.trans HEq.rfl)

/-- The forward joint tensorator on the 2-cell dual is the inverse joint tensorator after
removing opposites. -/
theorem unop_tensoratorNatIso_hom_app (a b c d : Co B)
    (f : a ⟶ b) (g : c ⟶ d) :
    ((tensoratorNatIso a b c d).hom.app (f, g)).unop ≍
      (tensoratorNatIso a.unco b.unco c.unco d.unco).inv.app (unop f, unop g) :=
  by
    exact (TauCeti.unop_heq (tensorHomFunctor_obj a b c d (f, g))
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
  by
    exact (TauCeti.unop_heq (tensorHomFunctorReverse_obj a b c d (f, g))
      (tensorHomFunctor_obj a b c d (f, g))
      (tensoratorNatIso_inv_app a b c d (f, g))).trans
      ((heq_of_eq (unop_tensorator_inv f g)).trans
        (tensoratorNatIso_hom_app a.unco b.unco c.unco d.unco (unop f, unop g)).symm)

/-- The forward binary identity comparison on the 2-cell dual is the inverse comparison after
removing opposites.

Not a simp lemma: `tensorMapId_eq_eqToIso` together with `eqToIso.hom`, `eqToIso.inv` and the
`Co` transport lemmas `Co.eqToHom_unop`, `Co.unop_id₁`, `Co.unop_comp₁` already close this goal,
so registering it would only duplicate the existing simp set. -/
theorem unop_tensorMapId_hom (a b : Co B) :
    (tensorMapId a b).hom.unop = (tensorMapId a.unco b.unco).inv := by
  rw [tensorMapId_hom, tensorMapId_inv]
  simp

/-- The inverse binary identity comparison on the 2-cell dual is the forward comparison after
removing opposites.

Not a simp lemma, for the same reason as `unop_tensorMapId_hom`: the existing `eqToIso` and `Co`
transport simp lemmas already prove it. -/
theorem unop_tensorMapId_inv (a b : Co B) :
    (tensorMapId a b).inv.unop = (tensorMapId a.unco b.unco).hom := by
  rw [tensorMapId_inv, tensorMapId_hom]
  simp

/-- The forward binary composition comparison on the 2-cell dual is the inverse comparison after
removing opposites. -/
@[simp]
theorem unop_tensorMapComp_hom {a b c d e h : Co B} (f₁ : a ⟶ b) (f₂ : b ⟶ c)
    (g₁ : d ⟶ e) (g₂ : e ⟶ h) :
    (tensorMapComp f₁ f₂ g₁ g₂).hom.unop =
      (tensorMapComp (unop f₁) (unop f₂) (unop g₁) (unop g₂)).inv := by
  rw [tensorMapComp_hom, tensorMapComp_inv]
  simp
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
  rfl

/-- The bundled local maps factor through the two opposite local tensor maps, with the source and
target pairs displayed explicitly. -/
theorem tensorPrelaxFunctor_map₂_co_transport {a b : Co B × Co B} {f g : a ⟶ b}
    (η : f ⟶ g) :
    ((tensorPrelaxFunctor (B := Co B)).map₂ η ≍
      (tensorHomFunctor a.1 b.1 a.2 b.2).map η) ∧
    (((tensorHomFunctor a.1 b.1 a.2 b.2).map η).unop ≍
      (tensorHomFunctor a.1.unco b.1.unco a.2.unco b.2.unco).map
        (X := unopPairHom g) (Y := unopPairHom f) (unopPair₂ η)) ∧
    ((tensorPrelaxFunctor (B := B)).map₂ (unopPair₂ η) ≍
      (tensorHomFunctor a.1.unco b.1.unco a.2.unco b.2.unco).map
        (unopPair₂ η)) :=
  ⟨tensorPrelaxFunctor_map₂_eq_map η,
    unop_tensorHomFunctor_map η.1 η.2,
    tensorPrelaxFunctor_map₂_eq_map (unopPair₂ η)⟩

/-- The bundled identity comparisons expose the two raw comparisons and both reversed
components. This retains the opaque bundled endpoints instead of silently casting them. -/
theorem tensorPrelaxFunctorMapId_co_transport (a : Co B × Co B) :
    (tensorPrelaxFunctorMapId a ≍ tensorMapId a.1 a.2) ∧
      ((tensorMapId a.1 a.2).hom.unop = (tensorMapId a.1.unco a.2.unco).inv) ∧
      ((tensorMapId a.1 a.2).inv.unop = (tensorMapId a.1.unco a.2.unco).hom) ∧
      (tensorPrelaxFunctorMapId (B := B) (a.1.unco, a.2.unco) ≍
        tensorMapId a.1.unco a.2.unco) :=
  ⟨tensorPrelaxFunctorMapId_heq a,
    unop_tensorMapId_hom a.1 a.2,
    unop_tensorMapId_inv a.1 a.2,
    tensorPrelaxFunctorMapId_heq (B := B) (a.1.unco, a.2.unco)⟩

/-- The bundled composition comparisons expose the two raw seven-cell comparisons and both
reversed components, with all three endpoint pairs retained. -/
theorem tensorPrelaxFunctorMapComp_co_transport {a b c : Co B × Co B}
    (f : a ⟶ b) (g : b ⟶ c) :
    (tensorPrelaxFunctorMapComp f g ≍ tensorMapComp f.1 g.1 f.2 g.2) ∧
      ((tensorMapComp f.1 g.1 f.2 g.2).hom.unop =
        (tensorMapComp (unop f.1) (unop g.1) (unop f.2) (unop g.2)).inv) ∧
      ((tensorMapComp f.1 g.1 f.2 g.2).inv.unop =
        (tensorMapComp (unop f.1) (unop g.1) (unop f.2) (unop g.2)).hom) ∧
      (tensorPrelaxFunctorMapComp (B := B) (unopPairHom f) (unopPairHom g) ≍
        tensorMapComp (unop f.1) (unop g.1) (unop f.2) (unop g.2)) :=
  ⟨tensorPrelaxFunctorMapComp_heq f g,
    unop_tensorMapComp_hom f.1 g.1 f.2 g.2,
    unop_tensorMapComp_inv f.1 g.1 f.2 g.2,
    tensorPrelaxFunctorMapComp_heq (B := B) (unopPairHom f) (unopPairHom g)⟩

end TauCeti.SemistrictMonoidal
