/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.PurelyInseparable.Exponent
public import TauCeti.AlgebraicGeometry.Frobenius.Iterate

/-!
# Factoring Frobenius through purely inseparable base change

If the exponent of a purely inseparable extension `L/K` is at most `n`, then the projection
`S_L ⟶ S` has a reverse morphism whose two composites are the respective `n`-fold absolute
Frobenii. This keeps the specified exponent even for an infinite extension or a noncompact
scheme. It allows descent of finite étale covers and of powers of line bundles.

The construction uses Mathlib's `IsPurelyInseparable.iterateFrobenius` with codomain `K`.
The factorization is used in `TauCeti.FiniteEtaleScheme.exists_isPullback_of_hasExponent`
and `CategoryTheory.IsPullback.exists_pullback_comp_eq_pow_of_exponent_le`.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace CategoryTheory.IsPullback

/-- The projection from a base change along a purely inseparable field extension of exponent
at most `n` factors the `n`-fold absolute Frobenius on both sides. -/
theorem exists_comp_eq_iterateFrobenius_of_hasExponent {K L : Type u} [Field K] [Field L]
    [Algebra K L] [IsPurelyInseparable.HasExponent K L] {S T : Scheme.{u}}
    {φ : T ⟶ S} {r : T ⟶ Spec (.of L)} {s : S ⟶ Spec (.of K)}
    (sq : IsPullback φ r s (Spec.algebraMap K L)) (p : ℕ) [Fact p.Prime] [CharP K p]
    {n : ℕ} (hn : IsPurelyInseparable.exponent K L ≤ n) :
    let hS := Scheme.natCast_eq_zero_of_hom s (Scheme.natCast_spec_eq_zero (p := p) (.of K))
    ∃ ψ : S ⟶ T, φ ≫ ψ = T.iterateFrobenius p (Scheme.natCast_eq_zero_of_hom φ hS) n ∧
      ψ ≫ φ = S.iterateFrobenius p hS n := by
  dsimp only
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have hK := Scheme.natCast_spec_eq_zero (p := p) (.of K)
  have hL := Scheme.natCast_spec_eq_zero (p := p) (.of L)
  have hS := Scheme.natCast_eq_zero_of_hom s hK
  have hT := Scheme.natCast_eq_zero_of_hom r hL
  let θ : Spec (.of K) ⟶ Spec (.of L) :=
    Spec.map (CommRingCat.ofHom (IsPurelyInseparable.iterateFrobenius K L p hn))
  have hθ₁ : θ ≫ Spec.algebraMap K L =
      (Spec (.of K)).iterateFrobenius p hK n := by
    rw [← Scheme.Spec_map_iterateFrobenius, ← Spec.map_comp]
    congr 1
    ext a
    simp [IsPurelyInseparable.iterateFrobenius_algebraMap, iterateFrobenius_def]
  have hθ₂ : Spec.algebraMap K L ≫ θ =
      (Spec (.of L)).iterateFrobenius p hL n := by
    rw [← Scheme.Spec_map_iterateFrobenius, ← Spec.map_comp]
    congr 1
    ext a
    simp [IsPurelyInseparable.algebraMap_iterateFrobenius, iterateFrobenius_def]
  let ψ : S ⟶ T := sq.lift (S.iterateFrobenius p hS n) (s ≫ θ)
    (by rw [Category.assoc, hθ₁, Scheme.iterateFrobenius_naturality hS hK])
  refine ⟨ψ, ?_, sq.lift_fst _ _ _⟩
  apply sq.hom_ext
  · rw [Category.assoc, sq.lift_fst, Scheme.iterateFrobenius_naturality hT hS]
  · rw [Category.assoc, sq.lift_snd, ← Category.assoc, sq.w, Category.assoc, hθ₂,
      Scheme.iterateFrobenius_naturality hT hL]

end CategoryTheory.IsPullback
