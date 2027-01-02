/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import TauCeti.Algebra.Lie.GeneralLinear.Casimir.Relation

import Mathlib.Tactic.Positivity

/-!
# Signature-adjoint representations and inner products of relation Casimir operators

Let `𝕜` be `ℝ` or `ℂ` (`[RCLike 𝕜]`), `H` an inner product space over `𝕜`, and
`ρ : gl n 𝕜 → End 𝕜 H` a representation. A representation satisfies the signed adjoint identity
`TauCeti.IsSignatureAdjointOn ρ ε r` for a signature `ε : n → Bool` on a relation `r : n → n → Prop`
when, for every pair `(a, b)` with `r a b`, `ρ (E a b)` pairs with `ρ (E b a)` with sign `+1`
within a block (`ε a = ε b`) and `-1` across blocks (`ε a ≠ ε b`):
`⟪ρ (E a b) v, w⟫_𝕜 = (if ε a = ε b then 1 else -1) * ⟪v, ρ (E b a) w⟫_𝕜`.

Under this signed adjoint pairing, `⟪x, glRelationCasimir ρ r x⟫_𝕜` equals the real signed sum of
squared norms `∑ a, ∑ b with r a b, (if ε a = ε b then 1 else -1) * ‖ρ (E b a) x‖ ^ 2`
(`TauCeti.inner_glRelationCasimir`). In particular, when `r` is supported on noncompact pairs
(`ε a ≠ ε b`), `RCLike.re ⟪x, glRelationCasimir ρ r x⟫_𝕜 ≤ 0`
(`TauCeti.re_inner_glRelationCasimir_nonpos`). The compact Casimir `glBlockCasimir ρ ε` is symmetric
(`TauCeti.isSymmetric_glBlockCasimir`), and its quadratic form is the sum of the squared norms
`‖ρ (E b a) x‖ ^ 2` over the pairs with `ε a = ε b` (`TauCeti.re_inner_glBlockCasimir`).

## Main definitions

* `TauCeti.IsSignatureAdjointOn`: the signed adjoint pairing `ρ (E a b)` vs. `ρ (E b a)` with sign
  `+1` within a block (`ε a = ε b`) and `-1` across blocks (`ε a ≠ ε b`) on pairs satisfying `r`.

## Main results

* `TauCeti.inner_glRelationCasimir`: inner-product formula for `glRelationCasimir ρ r` under
  `IsSignatureAdjointOn ρ ε r`.
* `TauCeti.re_inner_glRelationCasimir_nonpos`: nonpositivity of
  `RCLike.re ⟪x, glRelationCasimir ρ r x⟫_𝕜` under `IsSignatureAdjointOn ρ ε r` when `r` is
  supported on noncompact pairs (`ε a ≠ ε b`).
* `TauCeti.re_inner_relationCasimirOf_nonneg`: the Casimir-type sum of a family in which `T a b` is
  adjoint to `T b a` on the selected pairs has a nonnegative quadratic form.
* `TauCeti.re_inner_glBlockCasimir`, `TauCeti.isSymmetric_glBlockCasimir`: the quadratic form of the
  compact Casimir as a sum of squared norms, and its symmetry.
* `TauCeti.map_single_mem_orthogonal_of_stable`: if `ρ (E b a)` preserves a submodule and `r b a`,
  then `ρ (E a b)` preserves its orthogonal complement.

## Provenance

Adapted from `New.IsUnitaryCasimirGe.inner_casimir` in
`src/Lib/DiscreteSeries/Rigidity/RepresentationsAndCasimirs.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), generalized to
`[RCLike 𝕜]` and restricted to the pairs in the relation `r`.
-/

public section

namespace TauCeti

open Finset Matrix Submodule
open scoped InnerProductSpace

attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Signed adjoint pairing for a representation `ρ : gl n 𝕜 → End 𝕜 H` with respect to a signature
`ε : n → Bool` on pairs `(a, b)` satisfying `r a b`: `ρ (E a b)` pairs with `ρ (E b a)` with sign
`+1` within a block (`ε a = ε b`) and `-1` across blocks (`ε a ≠ ε b`). -/
def IsSignatureAdjointOn (ρ : Matrix n n 𝕜 →ₗ⁅𝕜⁆ Module.End 𝕜 H) (ε : n → Bool)
    (r : n → n → Prop) : Prop :=
  ∀ ⦃a b : n⦄, r a b → ∀ v w : H,
    ⟪ρ (single a b 1) v, w⟫_𝕜 =
      (if ε a = ε b then (1 : 𝕜) else -1) * ⟪v, ρ (single b a 1) w⟫_𝕜

/-- Unfolding lemma for `IsSignatureAdjointOn`. -/
theorem isSignatureAdjointOn_iff {ρ : Matrix n n 𝕜 →ₗ⁅𝕜⁆ Module.End 𝕜 H} {ε : n → Bool}
    {r : n → n → Prop} :
    IsSignatureAdjointOn ρ ε r ↔
      ∀ ⦃a b : n⦄, r a b → ∀ v w : H,
        ⟪ρ (single a b 1) v, w⟫_𝕜 =
          (if ε a = ε b then (1 : 𝕜) else -1) * ⟪v, ρ (single b a 1) w⟫_𝕜 :=
  Iff.rfl

/-- Applying `IsSignatureAdjointOn` to a pair satisfying `r`. -/
theorem IsSignatureAdjointOn.inner_eq {ρ : Matrix n n 𝕜 →ₗ⁅𝕜⁆ Module.End 𝕜 H} {ε : n → Bool}
    {r : n → n → Prop} (h : IsSignatureAdjointOn ρ ε r) {a b : n} (hab : r a b) (v w : H) :
    ⟪ρ (single a b 1) v, w⟫_𝕜 =
      (if ε a = ε b then (1 : 𝕜) else -1) * ⟪v, ρ (single b a 1) w⟫_𝕜 :=
  h hab v w

/-- Within a block the signed adjoint identity has no sign. -/
theorem IsSignatureAdjointOn.inner_eq_of_eq {ρ : Matrix n n 𝕜 →ₗ⁅𝕜⁆ Module.End 𝕜 H} {ε : n → Bool}
    {r : n → n → Prop} (h : IsSignatureAdjointOn ρ ε r) {a b : n} (hab : r a b) (hε : ε a = ε b)
    (v w : H) : ⟪ρ (single a b 1) v, w⟫_𝕜 = ⟪v, ρ (single b a 1) w⟫_𝕜 := by
  rw [h.inner_eq hab, ite_eq_left hε, one_mul]

/-- Moving a matrix unit to the other side of the inner product preserves orthogonality, whatever
the sign of the pair. -/
theorem IsSignatureAdjointOn.inner_eq_zero_iff {ρ : Matrix n n 𝕜 →ₗ⁅𝕜⁆ Module.End 𝕜 H}
    {ε : n → Bool} {r : n → n → Prop} (h : IsSignatureAdjointOn ρ ε r) {a b : n} (hab : r a b)
    {v w : H} : ⟪ρ (single a b 1) v, w⟫_𝕜 = 0 ↔ ⟪v, ρ (single b a 1) w⟫_𝕜 = 0 := by
  rw [h.inner_eq hab]
  split_ifs <;> simp

/-- `IsSignatureAdjointOn` is antimonotone in the relation `r`. -/
theorem IsSignatureAdjointOn.mono {ρ : Matrix n n 𝕜 →ₗ⁅𝕜⁆ Module.End 𝕜 H} {ε : n → Bool}
    {r r' : n → n → Prop} (h : IsSignatureAdjointOn ρ ε r) (hrr' : ∀ a b, r' a b → r a b) :
    IsSignatureAdjointOn ρ ε r' :=
  fun _ _ hab ↦ h (hrr' _ _ hab)

/-- If `ρ` satisfies the signed adjoint pairing `IsSignatureAdjointOn ρ ε r` (so `ρ (E a b)` pairs
with `ρ (E b a)` with sign `+1` when `ε a = ε b` and `-1` when `ε a ≠ ε b`), then
`⟪x, glRelationCasimir ρ r x⟫_𝕜` is the signed sum of `‖ρ (E b a) x‖ ^ 2` over pairs with
`r a b`. -/
theorem inner_glRelationCasimir {ρ : Matrix n n 𝕜 →ₗ⁅𝕜⁆ Module.End 𝕜 H} {ε : n → Bool}
    {r : n → n → Prop} [DecidableRel r] (hinner : IsSignatureAdjointOn ρ ε r) (x : H) :
    ⟪x, glRelationCasimir ρ r x⟫_𝕜 =
      RCLike.ofReal (∑ a : n, ∑ b ∈ Finset.univ.filter (r a),
        (if ε a = ε b then (1 : ℝ) else -1) * ‖ρ (single b a 1) x‖ ^ 2) := by
  simp only [glRelationCasimir_apply, inner_sum, RCLike.ofReal_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  have hab : r a b := (Finset.mem_filter.mp hb).2
  rw [← inner_conj_symm, hinner.inner_eq hab, map_mul, inner_self_eq_norm_sq_to_K]
  split_ifs <;> simp

/-- Under the signed adjoint pairing `IsSignatureAdjointOn ρ ε r` (`ρ (E a b)` pairing with
`ρ (E b a)` with sign `+1` within a block and `-1` across blocks), if `r` is supported strictly on
noncompact pairs (`ε a ≠ ε b`), then `RCLike.re ⟪x, glRelationCasimir ρ r x⟫_𝕜 ≤ 0`. -/
theorem re_inner_glRelationCasimir_nonpos {ρ : Matrix n n 𝕜 →ₗ⁅𝕜⁆ Module.End 𝕜 H} {ε : n → Bool}
    {r : n → n → Prop} [DecidableRel r] (hinner : IsSignatureAdjointOn ρ ε r)
    (hr : ∀ a b, r a b → ε a ≠ ε b) (x : H) :
    RCLike.re ⟪x, glRelationCasimir ρ r x⟫_𝕜 ≤ 0 := by
  rw [inner_glRelationCasimir hinner, RCLike.ofReal_re]
  refine Finset.sum_nonpos fun a _ ↦ Finset.sum_nonpos fun b hb ↦ ?_
  have hne : ε a ≠ ε b := hr a b (Finset.mem_filter.mp hb).2
  simp only [hne, ↓reduceIte, neg_one_mul, Left.neg_nonpos_iff]
  positivity

omit [DecidableEq n] in
/-- With the transpose-adjoint pairing on selected pairs, the Casimir form is the sum
of the inner products of transposed actions. -/
theorem inner_relationCasimirOf (r : n → n → Prop) [DecidableRel r]
    (T : n → n → Module.End 𝕜 H)
    (h : ∀ a b, r a b → ∀ v w, ⟪T a b v, w⟫_𝕜 = ⟪v, T b a w⟫_𝕜)
    (v w : H) :
    ⟪v, relationCasimirOf r T w⟫_𝕜 =
      ∑ a, ∑ b ∈ univ.filter (r a), ⟪T b a v, T b a w⟫_𝕜 := by
  simp only [relationCasimirOf_apply, inner_sum]
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b hb ↦ ?_
  rw [← inner_conj_symm v (T a b (T b a w)), h a b (mem_filter.mp hb).2, inner_conj_symm]

omit [DecidableEq n] in
/-- The transpose-adjoint pairing on selected pairs makes the family Casimir nonnegative. -/
theorem re_inner_relationCasimirOf_nonneg (r : n → n → Prop) [DecidableRel r]
    (T : n → n → Module.End 𝕜 H)
    (h : ∀ a b, r a b → ∀ v w, ⟪T a b v, w⟫_𝕜 = ⟪v, T b a w⟫_𝕜) (x : H) :
    0 ≤ RCLike.re ⟪x, relationCasimirOf r T x⟫_𝕜 := by
  simp only [inner_relationCasimirOf r T h, map_sum, inner_self_eq_norm_sq]
  exact sum_nonneg fun a _ ↦ sum_nonneg fun b _ ↦ sq_nonneg _

omit [DecidableEq n] in
/-- The transpose-adjoint pairing on selected pairs makes the family Casimir symmetric. -/
theorem isSymmetric_relationCasimirOf (r : n → n → Prop) [DecidableRel r]
    (T : n → n → Module.End 𝕜 H)
    (h : ∀ a b, r a b → ∀ v w, ⟪T a b v, w⟫_𝕜 = ⟪v, T b a w⟫_𝕜) :
    (relationCasimirOf r T).IsSymmetric := by
  intro v w
  rw [← inner_conj_symm (relationCasimirOf r T v) w, inner_relationCasimirOf r T h,
    inner_relationCasimirOf r T h]
  simp only [map_sum, inner_conj_symm]

/-- In a signature-adjoint representation the quadratic form of the compact Casimir is the sum of
the squared norms `‖ρ (E b a) x‖ ^ 2` over the pairs with `ε a = ε b`. -/
theorem re_inner_glBlockCasimir {ρ : Matrix n n 𝕜 →ₗ⁅𝕜⁆ Module.End 𝕜 H}
    {ε : n → Bool} (h : IsSignatureAdjointOn ρ ε (fun a b ↦ ε a = ε b)) (x : H) :
    RCLike.re ⟪x, glBlockCasimir ρ ε x⟫_𝕜 =
      ∑ a, ∑ b ∈ univ.filter (fun b ↦ ε a = ε b), ‖ρ (single b a 1) x‖ ^ 2 := by
  rw [glBlockCasimir_def, glRelationCasimir_eq_relationCasimirOf,
    inner_relationCasimirOf _ _ fun _ _ hab ↦ h.inner_eq_of_eq hab hab]
  simp only [map_sum, inner_self_eq_norm_sq]

/-- In a signature-adjoint representation the compact Casimir is symmetric. -/
theorem isSymmetric_glBlockCasimir {ρ : Matrix n n 𝕜 →ₗ⁅𝕜⁆ Module.End 𝕜 H}
    {ε : n → Bool} (h : IsSignatureAdjointOn ρ ε (fun a b ↦ ε a = ε b)) :
    (glBlockCasimir ρ ε).IsSymmetric := by
  rw [glBlockCasimir_def, glRelationCasimir_eq_relationCasimirOf]
  exact isSymmetric_relationCasimirOf _ _ fun _ _ hab ↦ h.inner_eq_of_eq hab hab

/-- If `ρ (E b a)` preserves a submodule and the signed adjoint identity holds for the pair
`(b, a)`, then `ρ (E a b)` preserves the orthogonal complement. -/
theorem map_single_mem_orthogonal_of_stable {ρ : Matrix n n 𝕜 →ₗ⁅𝕜⁆ Module.End 𝕜 H}
    {ε : n → Bool} {r : n → n → Prop} (h : IsSignatureAdjointOn ρ ε r)
    {S : Submodule 𝕜 H} {a b : n} (hab : r b a)
    (hstable : ∀ u ∈ S, ρ (single b a 1) u ∈ S) {v : H} (hv : v ∈ Sᗮ) :
    ρ (single a b 1) v ∈ Sᗮ :=
  fun u hu ↦ (h.inner_eq_zero_iff hab).mp (hv _ (hstable u hu))

end TauCeti
