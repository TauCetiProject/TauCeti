/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ring
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Units
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange

/-!
# Endomorphisms of an isogeny diagram

An endomorphism of a morphism of elliptic curves is a pair of endomorphisms making
the square commute. These form a subring of the product of the endpoint rings.
Its units are exactly the commuting pairs of degree-one maps, so this ring keeps
track of the full automorphism group of a cyclic isogeny, including simultaneous negation.
-/

public noncomputable section

namespace TauCeti.Isogeny.Hom

variable {F : Type*} [Field F] {W₁ W₂ : WeierstrassCurve.Affine F}
  [W₁.IsElliptic] [W₂.IsElliptic]

/-- Endomorphisms of the arrow `f`, in source, target order. -/
def arrowEnd (f : Hom W₁ W₂) : Subring (Hom W₁ W₁ × Hom W₂ W₂) where
  toAddSubgroup := AddMonoidHom.eqLocus
    ((compLeftHom f).comp (AddMonoidHom.fst _ _))
    ((compRightHom f).comp (AddMonoidHom.snd _ _))
  one_mem' := by
    -- The additive subgroup equalizer has no membership lemma, so spell out its predicate.
    change compLeftHom f (1 : Hom W₁ W₁) = compRightHom f (1 : Hom W₂ W₂)
    simp [one_def]
  mul_mem' {p q} hp hq := by
    -- Expose the same equalizer predicate before rewriting the two composition maps.
    change compLeftHom f p.1 = compRightHom f p.2 at hp
    change compLeftHom f q.1 = compRightHom f q.2 at hq
    change compLeftHom f (p.1 * q.1) = compRightHom f (p.2 * q.2)
    simp only [compLeftHom_apply, compRightHom_apply, mul_def] at *
    rw [← comp_assoc, hp, comp_assoc, hq, comp_assoc]

@[simp]
theorem mem_arrowEnd_iff {f : Hom W₁ W₂} {p : Hom W₁ W₁ × Hom W₂ W₂} :
    p ∈ f.arrowEnd ↔ f.comp p.1 = p.2.comp f := by
  -- Membership reduces to the defining equation of the additive equalizer.
  change compLeftHom f p.1 = compRightHom f p.2 ↔ _
  rw [compLeftHom_apply, compRightHom_apply]

/-- An endomorphism of a nonzero arrow is determined by its target component. -/
theorem arrowEnd_ext {f : Hom W₁ W₂} (hf : f ≠ 0) {p q : f.arrowEnd}
    (h : p.val.2 = q.val.2) : p = q := by
  refine Subtype.ext (Prod.ext (sub_eq_zero.mp ((comp_eq_zero_iff.mp ?_).resolve_left hf)) h)
  rw [comp_sub, mem_arrowEnd_iff.mp p.property, h, mem_arrowEnd_iff.mp q.property, sub_self]

local instance (W : WeierstrassCurve.Affine F) [W.IsElliptic] : Finite (Hom W W)ˣ :=
  Finite.of_equiv _ (autGroupEquivUnits W).toEquiv

/-- The automorphism group of a diagram of elliptic curves is finite over any field. -/
instance finite_units_arrowEnd (f : Hom W₁ W₂) : Finite f.arrowEndˣ :=
  Finite.of_injective _ (MulEquiv.prodUnits.injective.comp
    (Units.map_injective (f := f.arrowEnd.subtype.toMonoidHom) Subtype.val_injective))

/-- Automorphisms of an isogeny diagram are precisely its endomorphisms that are
isomorphisms at both ends. -/
@[simp]
theorem isUnit_arrowEnd_iff {f : Hom W₁ W₂} {p : f.arrowEnd} :
    IsUnit p ↔ p.val.1.degree = 1 ∧ p.val.2.degree = 1 := by
  simp only [← isUnit_iff_degree_eq_one, ← isOfFinOrder_iff_isUnit]
  exact (Submonoid.isOfFinOrder_coe (H := f.arrowEnd.toSubmonoid) (x := p)).symm.trans
    IsOfFinOrder.prod_iff

end TauCeti.Isogeny.Hom
