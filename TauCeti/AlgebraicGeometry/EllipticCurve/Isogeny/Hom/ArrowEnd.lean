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
  carrier := {p | f.comp p.1 = p.2.comp f}
  zero_mem' := (comp_zero f).trans (zero_comp f).symm
  one_mem' := (comp_id f).trans (id_comp f).symm
  add_mem' {p q} hp hq := (comp_add f p.1 q.1).trans
    ((congrArg₂ (· + ·) hp hq).trans (add_comp p.2 q.2 f).symm)
  neg_mem' {p} hp := (comp_neg f p.1).trans
    ((congrArg Neg.neg hp).trans (neg_comp p.2 f).symm)
  mul_mem' {p q} hp hq := by
    simp only [Set.mem_ofPred_eq, Prod.fst_mul, Prod.snd_mul, mul_def] at *
    rw [← comp_assoc, hp, comp_assoc, hq, comp_assoc]

@[simp]
theorem mem_arrowEnd_iff {f : Hom W₁ W₂} {p : Hom W₁ W₁ × Hom W₂ W₂} :
    p ∈ f.arrowEnd ↔ f.comp p.1 = p.2.comp f := Iff.rfl

/-- An endomorphism of a nonzero arrow is determined by its source component. -/
theorem arrowEnd_ext {f : Hom W₁ W₂} (hf : f ≠ 0) {p q : f.arrowEnd}
    (h : p.val.1 = q.val.1) : p = q := by
  refine Subtype.ext (Prod.ext h (compRightHom_injective hf ?_))
  rw [compRightHom_apply, compRightHom_apply, ← mem_arrowEnd_iff.mp p.property, h,
    mem_arrowEnd_iff.mp q.property]

/-- Automorphisms of an isogeny diagram are precisely its endomorphisms that are
isomorphisms at both ends. -/
@[simp]
theorem isUnit_arrowEnd_iff {f : Hom W₁ W₂} {p : f.arrowEnd} :
    IsUnit p ↔ p.val.1.degree = 1 ∧ p.val.2.degree = 1 := by
  rw [← isUnit_iff_degree_eq_one, ← isUnit_iff_degree_eq_one, ← Prod.isUnit_iff]
  refine ⟨fun h ↦ h.map f.arrowEnd.subtype, fun h ↦ ?_⟩
  obtain ⟨q, hpq, hqp⟩ := isUnit_iff_exists.mp h
  have h₁ : p.val.1 * q.1 = 1 := congrArg Prod.fst hpq
  have h₂ : q.2 * p.val.2 = 1 := congrArg Prod.snd hqp
  have hq : q ∈ f.arrowEnd := by
    calc
      f.comp q.1 = (q.2 * p.val.2).comp (f.comp q.1) := by rw [h₂, one_def, id_comp]
      _ = q.2.comp (f.comp (p.val.1 * q.1)) := by
        rw [mul_def, comp_assoc, ← comp_assoc p.val.2, ← mem_arrowEnd_iff.mp p.property,
          comp_assoc, mul_def]
      _ = q.2.comp f := by rw [h₁, one_def, comp_id]
  exact isUnit_iff_exists.mpr ⟨⟨q, hq⟩, Subtype.ext hpq, Subtype.ext hqp⟩

/-- The automorphism group of a diagram of elliptic curves is finite over any field. -/
instance finite_units_arrowEnd (f : Hom W₁ W₂) : Finite f.arrowEndˣ := by
  have : Finite (Hom W₁ W₁)ˣ := Finite.of_equiv _ (autGroupEquivUnits W₁).toEquiv
  have : Finite (Hom W₂ W₂)ˣ := Finite.of_equiv _ (autGroupEquivUnits W₂).toEquiv
  exact Finite.of_injective _ (MulEquiv.prodUnits.injective.comp
    (Units.map_injective (f := f.arrowEnd.subtype.toMonoidHom) Subtype.val_injective))

end TauCeti.Isogeny.Hom
