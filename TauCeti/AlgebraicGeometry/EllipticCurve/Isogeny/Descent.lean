/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Galois
public import Mathlib.FieldTheory.Galois.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Galois.FixedField
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Descent

/-!
# Galois descent of isogenies

An isogeny between curves defined over `F`, after base change to a Galois extension `K/F`,
descends uniquely to `F` exactly when its function-field pullback is Galois equivariant.
Equivalently, the isogeny is fixed by every coefficient conjugation.

The extension need not be finite. In particular the criterion applies to a separable closure of
an imperfect field, the descent step used in constructing the dual of a separable isogeny over
its field of definition. Neither ellipticity nor separability of the isogeny is needed here.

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

variable [IsGalois F K]

/-- An isogeny after a Galois extension descends uniquely precisely when its function-field
pullback is equivariant. -/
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
coefficient Galois conjugation fixes it. The extension may be infinite, as for a separable
closure; no perfectness hypothesis on the ground field is imposed. -/
theorem existsUnique_map_eq_iff_galoisFixed
    (φ : Isogeny (W₁⁄K).toAffine (W₂⁄K).toAffine) :
    (∃! ψ : Isogeny W₁.toAffine W₂.toAffine, ψ.map (algebraMap F K) = φ) ↔
      ∀ σ : K ≃ₐ[F] K, φ.galoisConj W₁ W₂ σ = φ := by
  rw [existsUnique_map_eq_iff_galoisEquivariant]
  exact forall_congr' fun σ ↦ (galoisConj_eq_iff_fieldPullback_equivariant W₁ W₂ φ σ).symm

end Isogeny

end TauCeti

end
