/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.ConstantExtension.Fibre
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Equivariance

/-!
# Finite place orbits under algebraic extension of constants

Let `E = F · K` be an algebraic extension of constants of a function field `F / k`. Suppose a
subgroup `H` of `Aut(F / k)` acts compatibly on `E / K` through a homomorphism `ρ`. Restriction
maps the `ρ(H)`-orbit of a place of `E / K` onto the `H`-orbit of its restriction. Since the
restriction fibres are finite, one orbit is finite exactly when the other is.

In particular, a finite exceptional orbit on a curve gives a finite orbit after extending
constants to an algebraic closure. This allows passage to a subgroup of finite index fixing a
geometric place, including when the constant extension is inseparable. Exact constants and
separable generation are unnecessary for this orbit comparison; the compatible homomorphism is
an explicit input.

## References

* M. Rosenlicht, *Automorphisms of function fields*, Trans. Amer. Math. Soc. 79 (1955), 1–11,
  Section 3, p. 5.
-/

public section

namespace TauCeti.Place

variable {k K F E : Type*} [Field k] [Field K] [Field F] [Field E]
  [Algebra k K] [Algebra k F] [Algebra k E] [Algebra K E] [Algebra F E]
  [IsScalarTower k K E] [IsScalarTower k F E] [Algebra.IsIntegral F E]

variable [Algebra.IsAlgebraic k K]

/-- A place has a finite orbit under extended automorphisms exactly when its restriction has a
finite orbit, for an algebraic extension of constants. -/
theorem finite_orbit_iff_of_constantCompositum_eq_top (Q : Place K E)
    (hF : IsFunctionField k F) (hcomp : constantCompositum F K E = ⊤)
    (H : Subgroup (F ≃ₐ[k] F)) (ρ : H →* (E ≃ₐ[K] E))
    (hρ : ∀ (σ : H) (x : F), ρ σ (algebraMap F E x) = algebraMap F E (σ.val x)) :
    (MulAction.orbit ρ.range Q).Finite ↔ (MulAction.orbit H (Q.restrict k F)).Finite := by
  constructor
  · intro h
    rw [← image_restrict_orbit Q H ρ hρ]
    exact h.image _
  · intro h
    have hpre := h.preimage' (f := fun P : Place K E ↦ P.restrict k F) fun P _ ↦
      finite_setOf_restrict_eq_of_constantCompositum_eq_top hF hcomp P
    refine hpre.subset ?_
    intro Q' hQ'
    rw [Set.mem_preimage, ← image_restrict_orbit Q H ρ hρ]
    exact Set.mem_image_of_mem _ hQ'

end TauCeti.Place
