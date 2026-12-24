/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.GeneralLinear.Casimir.Relation
public import TauCeti.Algebra.Lie.GeneralLinear.Twist
public import TauCeti.Algebra.Lie.Matrix.NegTranspose

/-!
# Relation Casimir operators of twisted representations

For a representation `ρ : gl n R → End R M`, this file compares the relation Casimir operators
`TauCeti.glRelationCasimir` of two twists of `ρ` with those of `ρ`:

* the trace twist `TauCeti.glTraceTwistHom ρ s`, `X ↦ ρ X + s tr X`, whose full Casimir operator
  is that of `ρ` plus `2 s ∑ ρ (E a a) + n s²`;
* the negative-transpose twist `ρ.comp (negTransposeLieEquiv n R R).toLieHom`, `X ↦ ρ (-Xᵀ)`,
  whose Casimir operator for a relation `r` is that of `ρ` for the reversed relation.

## Main results

* `TauCeti.sum_add_scalar_mul_add_scalar`: adding a scalar `t` to the diagonal of a square array
  `F` adds `2 t ∑ F a a + n t²` to `∑ F a b F b a`.
* `LieHom.glRelationCasimir_top_glTraceTwistHom`: the full Casimir operator of a trace twist.
* `LieHom.glRelationCasimir_comp_negTransposeLieEquiv`: the relation Casimir operator of the
  negative-transpose twist is that of `ρ` for the reversed relation;
  `LieHom.glRelationCasimir_top_comp_negTransposeLieEquiv` is the case of the full Casimir
  operator.

## Provenance

`sum_add_scalar_mul_add_scalar` was part of the normal ordering argument in
`TauCeti/Algebra/Lie/GeneralLinear/Oscillator/Casimir.lean`, adapted from
`New.sum_mul_eq_normal_order` in `src/Lib/DiscreteSeries/Theta/CasimirComparison.lean` of
grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC). The
twist identities are adapted from `New.GlModule.centeredCasimir_apply` and
`New.FockDualPair.centeredCasimir_swap_oscRows_eq_add` in
`src/Lib/DiscreteSeries/Theta/CasimirComparison.lean` of the community Riemann Hypothesis
repository (https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`,
Apache 2.0), stated there for the centred Casimir element on a weight vector.
-/

public section

namespace TauCeti

open Finset Matrix

open Fintype (card)

attribute [local instance 100] LieRing.ofAssociativeRing

section Scalar

variable {K A ι : Type*} [CommRing K] [Ring A] [Algebra K A] [Fintype ι] [DecidableEq ι]

/-- Adding a scalar `t` to the diagonal of a square array `F` adds `2 t ∑ F a a + n t²` to the
sum `∑ F a b F b a`, where `n` is the size of the array. -/
theorem sum_add_scalar_mul_add_scalar (F : ι → ι → A) (t : K) :
    ∑ a, ∑ b, (F a b + if a = b then t • 1 else 0) * (F b a + if b = a then t • 1 else 0) =
      ∑ a, ∑ b, F a b * F b a + (2 * t) • ∑ a, F a a + (card ι * t ^ 2) • (1 : A) := by
  have h_term (a b : ι) :
      (F a b + if a = b then t • 1 else 0) * (F b a + if b = a then t • 1 else 0) =
        F a b * F b a + if a = b then (2 * t) • F a a + t ^ 2 • (1 : A) else 0 := by
    obtain rfl | hab := eq_or_ne a b
    · simp only [ite_true, add_mul, mul_add, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
      module
    · simp [hab, hab.symm]
  simp only [h_term, sum_add_distrib, sum_ite_eq, mem_univ, ite_true, ← smul_sum, sum_const,
    card_univ, ← Nat.cast_smul_eq_nsmul K]
  module

end Scalar

variable {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]
  {M : Type*} [AddCommGroup M] [Module R M]

/-- **The Casimir operator of a trace twist.** Twisting `ρ` by `s tr` adds
`2 s ∑ ρ (E a a) + n s²` to the full relation Casimir operator, where `n` is the size of the
matrices. -/
theorem _root_.LieHom.glRelationCasimir_top_glTraceTwistHom
    (ρ : Matrix n n R →ₗ⁅R⁆ Module.End R M) (s : R) :
    glRelationCasimir (glTraceTwistHom ρ s) (fun _ _ ↦ True) =
      glRelationCasimir ρ (fun _ _ ↦ True) + (2 * s) • ∑ a, ρ (single a a 1) +
        (card n * s ^ 2) • 1 := by
  have h (a b : n) : ((s * (single a b (1 : R)).trace) • 1 : Module.End R M) =
      if a = b then s • 1 else 0 := by
    split_ifs with hab
    · simp [hab, trace_single_eq_same]
    · simp [trace_single_eq_of_ne _ _ _ hab]
  simp only [glRelationCasimir_def, filter_true, glTraceTwistHom_apply, h]
  exact sum_add_scalar_mul_add_scalar (fun a b ↦ ρ (single a b 1)) s

/-- **The Casimir operator of the negative-transpose twist** `X ↦ ρ (-Xᵀ)` for a relation `r` is
the Casimir operator of `ρ` for the reversed relation. -/
@[simp]
theorem _root_.LieHom.glRelationCasimir_comp_negTransposeLieEquiv
    (ρ : Matrix n n R →ₗ⁅R⁆ Module.End R M)
    (r : n → n → Prop) [DecidableRel r] :
    glRelationCasimir (ρ.comp (negTransposeLieEquiv n R R).toLieHom) r =
      glRelationCasimir ρ (fun a b ↦ r b a) := by
  simp only [glRelationCasimir_def, LieHom.coe_comp, Function.comp_apply,
    LieEquiv.coe_toLieHom, negTransposeLieEquiv_apply, transpose_single, map_neg, neg_mul_neg]
  simp_rw [sum_filter]
  exact sum_comm

/-- **The full Casimir operator of the negative-transpose twist** `X ↦ ρ (-Xᵀ)` is that of
`ρ`. -/
theorem _root_.LieHom.glRelationCasimir_top_comp_negTransposeLieEquiv
    (ρ : Matrix n n R →ₗ⁅R⁆ Module.End R M) :
    glRelationCasimir (ρ.comp (negTransposeLieEquiv n R R).toLieHom) (fun _ _ ↦ True) =
      glRelationCasimir ρ (fun _ _ ↦ True) :=
  ρ.glRelationCasimir_comp_negTransposeLieEquiv _

end TauCeti
