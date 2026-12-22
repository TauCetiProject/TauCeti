/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import TauCeti.Algebra.Lie.GeneralLinear.Casimir.Unitary
public import TauCeti.Algebra.Lie.GeneralLinear.Casimir.Relation
public import TauCeti.Algebra.Lie.GeneralLinear.KHighest
public import TauCeti.Algebra.Lie.ProdLp

/-!
# Orthogonal sums of signature-adjoint representations

Let `ρ₁`, `ρ₂` be representations of `𝔤𝔩_n` on `M₁`, `M₂`, and let
`LieHom.prodLpRepresentation p ρ₁ ρ₂` be their componentwise action on `WithLp p (M₁ × M₂)`.
Pairs of `K`-highest vectors of the same weight are `K`-highest, and the relation Casimir operators
act componentwise, as for `LieHom.prodRepresentation` on `M₁ × M₂`. For inner product spaces `H₁`,
`H₂` over `𝕜` (`[RCLike 𝕜]`) and `p = 2`, the orthogonal sum `WithLp 2 (H₁ × H₂)` keeps the signed
adjoint pairing `TauCeti.IsSignatureAdjointOn` and lower bounds `c ‖y‖ ^ 2 ≤ re ⟪y, Ω_r y⟫` for the
relation Casimir operators `Ω_r = TauCeti.glRelationCasimir ρ r`. These are the hypotheses of the
Casimir bound `TauCeti.IsSignatureAdjointWithCasimirLowerBoundAt`, so a module with that bound can
be placed beside another one in an orthogonal sum.

## Main results

* `TauCeti.IsKHighest.prodLpRepresentation`: a pair of `K`-highest vectors of the same weight is
  `K`-highest.
* `TauCeti.glRelationCasimir_prodLpRepresentation_apply`: the relation Casimir operators act
  componentwise.
* `TauCeti.IsSignatureAdjointOn.prodLpRepresentation`: the signed adjoint pairing passes to the
  orthogonal sum.
* `TauCeti.le_re_inner_glRelationCasimir_prodLpRepresentation`: lower bounds for
  `re ⟪y, Ω_r y⟫` pass to the orthogonal sum.

## Provenance

Adapted from `New.IsUnitaryCasimirGe.exists_prodL2` in
`src/Lib/DiscreteSeries/Rigidity/KernelFixes.lean` of the community Riemann hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, Apache 2.0,
Copyright 2026 Anthropic, PBC, descended from https://github.com/lsernau/grh-lean). The source
states it over `ℂ` for the predicate `New.IsUnitaryCasimirGe`, signed adjointness on all pairs
together with the bound by `New.HCParam.casimirValue l` for the full Casimir operator; here the
algebraic statements hold for any commutative ring and any `p`, and the adjointness and the bound
are separate statements for any relation `r` and any constant `c`.
-/

public section

namespace TauCeti

open Matrix WithLp
open scoped InnerProductSpace

attribute [local instance 100] LieRing.ofAssociativeRing

section Algebra

variable {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]
  {M₁ M₂ : Type*} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
  {ρ₁ : Matrix n n R →ₗ⁅R⁆ Module.End R M₁} {ρ₂ : Matrix n n R →ₗ⁅R⁆ Module.End R M₂}
  (p : ENNReal)

/-- If `x` and `y` are `K`-highest of the same weight `ν` for `ρ₁` and `ρ₂`, then `(x, y)` is
`K`-highest of weight `ν` for the componentwise action on `WithLp p (M₁ × M₂)`. -/
theorem IsKHighest.prodLpRepresentation {α : Type*} [LT α] {ε : n → Bool} {l : n → α}
    {ν : n → R} {x : M₁} {y : M₂} (hx : IsKHighest ρ₁ ε l ν x) (hy : IsKHighest ρ₂ ε l ν y) :
    IsKHighest (ρ₁.prodLpRepresentation p ρ₂) ε l ν (toLp p (x, y)) :=
  (hx.prodRepresentation hy).map (WithLp.linearEquiv p R (M₁ × M₂)).symm.toLinearMap
    fun Y w ↦ by simp

/-- The relation Casimir operators of the componentwise action on `WithLp p (M₁ × M₂)` act
componentwise. -/
@[simp]
theorem glRelationCasimir_prodLpRepresentation_apply (r : n → n → Prop) [DecidableRel r]
    (w : WithLp p (M₁ × M₂)) :
    glRelationCasimir (ρ₁.prodLpRepresentation p ρ₂) r w =
      toLp p (glRelationCasimir ρ₁ r (ofLp w).1, glRelationCasimir ρ₂ r (ofLp w).2) := by
  simpa using glRelationCasimir_map (ρ := ρ₁.prodRepresentation ρ₂)
    (σ := ρ₁.prodLpRepresentation p ρ₂) r
    (WithLp.linearEquiv p R (M₁ × M₂)).symm.toLinearMap (fun Y w ↦ by simp) (ofLp w)

end Algebra

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]
  {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [NormedAddCommGroup H₂]
  [InnerProductSpace 𝕜 H₂]
  {ρ₁ : Matrix n n 𝕜 →ₗ⁅𝕜⁆ Module.End 𝕜 H₁} {ρ₂ : Matrix n n 𝕜 →ₗ⁅𝕜⁆ Module.End 𝕜 H₂}
  {r : n → n → Prop}

/-- If `ρ₁` and `ρ₂` satisfy the signed adjoint pairing `TauCeti.IsSignatureAdjointOn` for the
signature `ε` on the pairs of `r`, so does their componentwise action on `WithLp 2 (H₁ × H₂)`. -/
theorem IsSignatureAdjointOn.prodLpRepresentation {ε : n → Bool}
    (h₁ : IsSignatureAdjointOn ρ₁ ε r) (h₂ : IsSignatureAdjointOn ρ₂ ε r) :
    IsSignatureAdjointOn (ρ₁.prodLpRepresentation 2 ρ₂) ε r :=
  isSignatureAdjointOn_iff.2 fun a b hab v w ↦ by
    simp only [prod_inner_apply, LieHom.prodLpRepresentation_apply, ofLp_fst, ofLp_snd,
      h₁.inner_eq hab, h₂.inner_eq hab, mul_add]

/-- If `c ‖y‖ ^ 2 ≤ re ⟪y, Ω_r y⟫` for the relation Casimir operators `Ω_r` of `ρ₁` and of `ρ₂`
and all vectors `y`, the same bound holds for the componentwise action on `WithLp 2 (H₁ × H₂)`. -/
theorem le_re_inner_glRelationCasimir_prodLpRepresentation [DecidableRel r] {c : ℝ}
    (h₁ : ∀ y : H₁, c * ‖y‖ ^ 2 ≤ RCLike.re ⟪y, glRelationCasimir ρ₁ r y⟫_𝕜)
    (h₂ : ∀ y : H₂, c * ‖y‖ ^ 2 ≤ RCLike.re ⟪y, glRelationCasimir ρ₂ r y⟫_𝕜)
    (w : WithLp 2 (H₁ × H₂)) :
    c * ‖w‖ ^ 2 ≤ RCLike.re ⟪w, glRelationCasimir (ρ₁.prodLpRepresentation 2 ρ₂) r w⟫_𝕜 := by
  rw [glRelationCasimir_prodLpRepresentation_apply, prod_norm_sq_eq_of_L2, mul_add,
    prod_inner_apply, toLp_fst, toLp_snd, map_add]
  exact add_le_add (h₁ _) (h₂ _)

end TauCeti
