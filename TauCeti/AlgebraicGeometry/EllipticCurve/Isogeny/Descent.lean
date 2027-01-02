/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Galois
public import Mathlib.FieldTheory.Galois.IsGaloisGroup
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Galois.FixedField
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Descent

/-!
# Galois descent of isogenies

Let `K/F` be a field extension whose automorphisms over `F` have fixed field `F`. An isogeny
between curves defined over `F`, after base change to `K`, descends uniquely to `F` exactly
when its function-field pullback is equivariant under those automorphisms.
Equivalently, the isogeny is fixed by every coefficient conjugation.

The fixed-field hypothesis is `Algebra.IsInvariant F K (K ≃ₐ[F] K)`. It holds for infinite
Galois extensions, including separable closures of imperfect fields, and for algebraically
closed extensions of perfect fields, even when transcendental. Thus the criterion applies
both to descent of dual isogenies and to complex multiplication over number fields. Neither
ellipticity nor separability of the isogeny is needed here.

## Main results

* `TauCeti.Isogeny.existsUnique_map_eq_iff_galoisEquivariant`: the function-field criterion.
* `TauCeti.Isogeny.existsUnique_map_eq_iff_galoisFixed`: the coefficient-conjugation criterion.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], II.2 and III.6.
-/

public section

open WeierstrassCurve WeierstrassCurve.Affine

open scoped WeierstrassCurve

namespace TauCeti

namespace Isogeny

variable {F K : Type*} [Field F] [Field K] [Algebra F K]
  (W₁ W₂ : WeierstrassCurve F)

variable [Algebra.IsInvariant F K (K ≃ₐ[F] K)]

/-- An isogeny descends uniquely precisely when its function-field pullback is equivariant,
provided the automorphisms of the extension have fixed field equal to the ground field. -/
theorem existsUnique_map_eq_iff_galoisEquivariant
    (φ : Isogeny (W₁⁄K).toAffine (W₂⁄K).toAffine) :
    (∃! ψ : Isogeny W₁.toAffine W₂.toAffine, ψ.map (algebraMap F K) = φ) ↔
      ∀ (σ : K ≃ₐ[F] K) z,
        W₁.functionFieldGaloisAction σ (φ.fieldPullback z) =
          φ.fieldPullback (W₂.functionFieldGaloisAction σ z) := by
  constructor
  · rintro ⟨ψ, hψ, -⟩ σ z
    exact (galoisConj_eq_iff_fieldPullback_equivariant W₁ W₂ φ σ).mp
      (hψ ▸ galoisConj_map_algebraMap W₁ W₂ ψ σ) z
  · intro hφ
    apply existsUnique_map_eq_of_fieldPullback_mem_range
    intro z
    apply (W₁.mem_range_functionFieldMap_iff_fixed _).mpr
    intro σ
    exact (hφ σ _).trans
      (congrArg φ.fieldPullback (functionFieldGaloisAction_map_algebraMap W₂ σ z))

/-- An isogeny between base-changed ground-field curves descends uniquely exactly when every
coefficient conjugation fixes it, provided the automorphisms have fixed field equal to the
ground field. No algebraicity or perfectness hypothesis is imposed. -/
theorem existsUnique_map_eq_iff_galoisFixed
    (φ : Isogeny (W₁⁄K).toAffine (W₂⁄K).toAffine) :
    (∃! ψ : Isogeny W₁.toAffine W₂.toAffine, ψ.map (algebraMap F K) = φ) ↔
      ∀ σ : K ≃ₐ[F] K, φ.galoisConj W₁ W₂ σ = φ := by
  rw [existsUnique_map_eq_iff_galoisEquivariant]
  exact forall_congr' fun σ ↦ (galoisConj_eq_iff_fieldPullback_equivariant W₁ W₂ φ σ).symm

end Isogeny

end TauCeti

end
