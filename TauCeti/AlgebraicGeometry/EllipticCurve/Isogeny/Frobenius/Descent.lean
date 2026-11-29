/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.BaseChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.FixedField
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Descent
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Composition
import TauCeti.FieldTheory.Finite.FrobeniusFixed

/-!
# Frobenius descent of isogenies

`TauCeti.Isogeny.existsUnique_map_eq_iff_baseChangeFrobenius_comp_eq` characterizes unique
descent to a finite ground field by intertwining the base-changed Frobenius isogenies of the
source and target. It uses the Frobenius pullback identity and descent of fixed coefficients
in the function-field basis `{1, y}`. The extension need not be algebraic. See
[J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], V.2.
-/

public section

open scoped WeierstrassCurve

namespace TauCeti.Isogeny

variable {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K] {W₁ W₂ : WeierstrassCurve F}

/-- Over an arbitrary extension of a finite field, an isogeny descends uniquely to the base field
exactly when it intertwines the two base-field Frobenius isogenies (Silverman V.2). -/
theorem existsUnique_map_eq_iff_baseChangeFrobenius_comp_eq
    {φ : Isogeny (W₁⁄K).toAffine (W₂⁄K).toAffine} :
    (∃! ψ : Isogeny W₁.toAffine W₂.toAffine, ψ.map (algebraMap F K) = φ) ↔
      (baseChangeFrobenius K W₂.toAffine).comp φ = φ.comp (baseChangeFrobenius K W₁.toAffine) := by
  constructor
  · rintro ⟨ψ, rfl, -⟩
    have h := congrArg (fun f : Isogeny W₁.toAffine W₂.toAffine ↦ f.map (algebraMap F K))
      (frobeniusIsogeny_comp ψ)
    simp only [Isogeny.comp_map] at h
    rw [baseChangeFrobenius_def, baseChangeFrobenius_def]
    exact h
  · intro hφ
    let := Fintype.ofFinite F
    let σ := FiniteField.frobeniusAlgHom F K
    have heq := congrArg fieldPullback hφ
    simp only [comp_fieldPullback] at heq
    apply existsUnique_map_eq_of_fieldPullback_mem_range
    intro z
    apply W₁.mem_range_functionFieldMap_of_forall_fixed (S := {σ})
    · intro c hc
      apply (TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap c).mp
      simpa only [σ, FiniteField.frobeniusAlgHom_apply] using hc σ (Set.mem_singleton σ)
    · intro τ hτ
      obtain rfl := Set.mem_singleton_iff.mp hτ
      let w : (W₂⁄K).toAffine.FunctionField :=
        WeierstrassCurve.Affine.FunctionField.map W₂.toAffine (algebraMap F K) z
      have hw : (baseChangeFrobenius K W₂.toAffine).fieldPullback w =
          w ^ Fintype.card F :=
        Nat.card_eq_fintype_card (α := F) ▸ fieldPullback_baseChangeFrobenius_map W₂.toAffine z
      have hp : φ.fieldPullback ((baseChangeFrobenius K W₂.toAffine).fieldPullback w) =
          (baseChangeFrobenius K W₁.toAffine).fieldPullback (φ.fieldPullback w) :=
        DFunLike.congr_fun heq w
      apply (baseChangeFrobenius K W₁.toAffine).fieldPullback.injective
      calc
        _ = (φ.fieldPullback w) ^ Fintype.card F :=
          fieldPullback_baseChangeFrobenius_mapBaseChange W₁.toAffine _
        _ = φ.fieldPullback ((baseChangeFrobenius K W₂.toAffine).fieldPullback w) := by
          rw [hw, map_pow]
        _ = _ := hp

end TauCeti.Isogeny

end
