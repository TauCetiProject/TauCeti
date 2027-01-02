/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.UniversalHomeomorphism
public import TauCeti.AlgebraicGeometry.Quotient.FiniteGroup.Glued.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.AlgebraicGeometry.Morphisms.Integral.FieldPoints

/-!
# Universal homeomorphisms from the quotient by a finite group

Let a finite group `G` act on a scheme `X`, and let `q : X ⟶ Y` be a `G`-invariant morphism. If `q`
is integral and surjective, and its fibres over algebraically closed fields are the orbits of `G`,
then `Y` need not be the quotient `X/G`, but the induced morphism `X/G ⟶ Y`
(`TauCeti.InvariantQuotient.desc`) is a universal homeomorphism. This applies to every base change
of a projection to a quotient by `G`, although the formation of the quotient need not commute with
base change.

## Main results

* `TauCeti.InvariantQuotient.isUniversalHomeomorphism_desc`: the morphism `X/G ⟶ Y` is a universal
  homeomorphism.

## References

* A. Grothendieck, *Revêtements étales et groupe fondamental (SGA 1)*, Exposé V, §1.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u v

namespace TauCeti.InvariantQuotient

variable {X : Scheme.{u}} {G : Type v} [Group G] [Finite G] {σ : G →* Aut X}

/-- Let `q : X ⟶ Y` be an integral surjective morphism, invariant under the action of a finite group
`G` on `X`, such that two points of `X` with values in an algebraically closed field and with the
same image in `Y` are in the same orbit of `G`. Then `X/G ⟶ Y` is a universal homeomorphism. -/
theorem isUniversalHomeomorphism_desc {Y : Scheme.{u}} (q : X ⟶ Y)
    (hq : ∀ g, (σ g).asIso.hom ≫ q = q) [IsIntegralHom q] [Surjective q]
    (h : ∀ (K : Type u) [Field K] [IsAlgClosed K] (x₁ x₂ : Spec (.of K) ⟶ X), x₁ ≫ q = x₂ ≫ q →
      ∃ g, x₁ ≫ (σ g).asIso.hom = x₂) : IsUniversalHomeomorphism (desc σ q hq) := by
  have hσ : HasInvariantAffineCover σ := hasInvariantAffineCover_of_isAffineHom q hq
  have hc : projection σ hσ ≫ desc σ q hq = q := projection_desc hσ q hq
  have : UniversallyClosed (projection σ hσ ≫ desc σ q hq) := by rw [hc]; infer_instance
  have : Surjective (projection σ hσ ≫ desc σ q hq) := by rwa [hc]
  refine (isUniversalHomeomorphism_iff_universallyClosed_universallyInjective_surjective _).mpr
    ⟨.of_comp_surjective (projection σ hσ) _, ?_, .of_comp (projection σ hσ) _⟩
  have hinj := (tfae_universallyInjective (desc σ q hq)).out 1 2
  refine hinj.mpr fun K _ y₁ y₂ hy ↦ ?_
  -- it suffices to compare `y₁` and `y₂` over an algebraic closure, where they lift to `X`
  let t := Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))
  obtain ⟨x₁, hx₁⟩ := (projection σ hσ).exists_comp_eq_of_isIntegralHom (t ≫ y₁)
  obtain ⟨x₂, hx₂⟩ := (projection σ hσ).exists_comp_eq_of_isIntegralHom (t ≫ y₂)
  obtain ⟨g, rfl⟩ := h _ x₁ x₂ (by
    rw [← hc, reassoc_of% hx₁, reassoc_of% hx₂]
    exact congrArg (t ≫ ·) hy)
  have : Epi t := Flat.epi_of_flat_of_surjective t
  rw [← cancel_epi t, ← hx₁, ← hx₂, Category.assoc, asIso_hom_projection]

end TauCeti.InvariantQuotient
