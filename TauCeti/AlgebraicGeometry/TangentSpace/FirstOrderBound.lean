/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.Kaehler.Basic
import TauCeti.AlgebraicGeometry.Scheme.AffinePoints
import TauCeti.RingTheory.Derivation.TrivSqZeroExt
import TauCeti.RingTheory.Kaehler.Fiber

/-!
# Bounding the differentials at a point by its first-order deformations

Let `j : Spec B ⟶ X` be a monomorphism over `Spec R`, for instance an affine open chart, and let `t`
be the point of `X` with values in a field `k` given by `B → k`. A first-order deformation of `t`
over `k ⊕ M*` that is constant over `Spec R` and constant along no nonzero `l : M` exists for
`M` the dual of the fibre `k ⊗[B] Ω[B⁄R]`, namely `b ↦ b(t) + d b`. So a bound `finrank k M ≤ d`
for all such deformations bounds the dimension of the fibre of the differentials at `t`
(`AlgebraicGeometry.Scheme.finrank_tensor_kaehlerDifferential_le_of_forall`).

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/General/Geometry/SmoothnessCriterion.lean` (`New.Variety.finrank_cotangent_le`).
-/

public section

open CategoryTheory AlgebraicGeometry TrivSqZeroExt TensorProduct KaehlerDifferential Module

namespace AlgebraicGeometry.Scheme

/-- Let `j : Spec B ⟶ X` be a monomorphism over `Spec R`, and `t` the point of `X` with values in
a field `k` given by `B → k`. Suppose that `finrank k M ≤ d` whenever a first-order deformation `τ`
of `t` over `k ⊕ M*`, constant over `Spec R`, is constant along `l : M` only for `l = 0`. Then the
fibre `k ⊗[B] Ω[B⁄R]` of the differentials at `t` has dimension at most `d`. -/
theorem finrank_tensor_kaehlerDifferential_le_of_forall {d : ℕ} {X : Scheme.{u}} {R : Type u}
    [CommRing R] {B : CommRingCat.{u}} {k : Type u} [Field k] [Algebra R B] [Algebra B k]
    (s : X ⟶ Spec (.of R)) (j : Spec B ⟶ X) [Mono j]
    (hj : j ≫ s = Spec.map (CommRingCat.ofHom (algebraMap R B)))
    (h_tangent : ∀ (M : Type u) [AddCommGroup M] [Module k M]
      (τ : Spec (.of (TrivSqZeroExt k (Dual k M))) ⟶ X),
      Spec.map (CommRingCat.ofHom (fstHom k k (Dual k M) : TrivSqZeroExt k (Dual k M) →+* k)) ≫ τ =
          Spec.map (CommRingCat.ofHom (algebraMap B k)) ≫ j →
      τ ≫ s = Spec.map (CommRingCat.ofHom (algebraMap k (TrivSqZeroExt k (Dual k M)))) ≫
          Spec.map (CommRingCat.ofHom (algebraMap B k)) ≫ j ≫ s →
      (∀ l : M, Spec.map (CommRingCat.ofHom (TrivSqZeroExt.map (Dual.eval k M l)).toRingHom) ≫ τ =
          Spec.map (CommRingCat.ofHom (algebraMap k (TrivSqZeroExt k k))) ≫
            Spec.map (CommRingCat.ofHom (algebraMap B k)) ≫ j → l = 0) →
      Module.finrank k M ≤ d) :
    Module.finrank k (k ⊗[B] Ω[B⁄R]) ≤ d := by
  -- Apply `h_tangent` to the dual of the cotangent space and the first-order point `x ↦ x(t) + dx`.
  let : Algebra R k := ((algebraMap B k).comp (algebraMap R B)).toAlgebra
  have : IsScalarTower R B k := .of_algebraMap_eq fun _ ↦ rfl
  let D' : Derivation R B (k ⊗[B] Ω[B⁄R]) := (TensorProduct.mk B k Ω[B⁄R] 1).compDer (D R B)
  let τ₀ : B →ₐ[R] TrivSqZeroExt k (k ⊗[B] Ω[B⁄R]) :=
    (TauCeti.derivationToTrivSqZeroExtEquivLift R B k D').val
  let τ : B →+* TrivSqZeroExt k (Dual k (Dual k (k ⊗[B] Ω[B⁄R]))) :=
    (TrivSqZeroExt.map (Dual.eval k _)).toRingHom.comp τ₀.toRingHom
  have hτ_fst (b : B) : (τ b).fst = algebraMap B k b := by
    simp [τ, τ₀]
  have hτ_snd (b : B) (l : Dual k (k ⊗[B] Ω[B⁄R])) : (τ b).snd l = l (D' b) := by
    simp [τ, τ₀]
  rw [← Subspace.dual_finrank_eq]
  refine h_tangent _ (Spec.map (CommRingCat.ofHom τ) ≫ j) ?_ ?_ fun l hl ↦ ?_
  · -- the constant part of `τ` is `t`
    rw [← Category.assoc, ← Spec.map_comp]
    congr 2
    ext b
    simp [hτ_fst]
  · -- `τ` is constant on `R`, as `τ₀` is an `R`-algebra map
    simp only [Category.assoc, hj, ← Spec.map_comp]
    congr 1
    ext r <;> simp [hτ_fst, hτ_snd, D', TrivSqZeroExt.algebraMap_eq_inl,
      ← IsScalarTower.algebraMap_apply]
  · -- if the pull-back along `l` is constant, `l` kills every `dx`, and these span
    have hl' : (TrivSqZeroExt.map (Dual.eval k _ l)).toRingHom.comp τ =
        (algebraMap k (TrivSqZeroExt k k)).comp (algebraMap B k) := by
      simp only [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp] at hl
      exact Hom.eq_of_specMap_comp_eq (B := .of (TrivSqZeroExt k k)) j hl
    refine LinearMap.ext_on_range (span_range_tmul_D R k) fun b ↦ ?_
    have := congrArg TrivSqZeroExt.snd (RingHom.congr_fun hl' b)
    simpa [hτ_snd, D', TrivSqZeroExt.algebraMap_eq_inl] using this

end AlgebraicGeometry.Scheme
