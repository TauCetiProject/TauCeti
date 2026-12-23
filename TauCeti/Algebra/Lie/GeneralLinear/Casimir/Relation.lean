/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.GeneralLinear.Casimir.Basic
public import TauCeti.Algebra.Lie.GeneralLinear.KHighest
public import TauCeti.Algebra.Lie.GeneralLinear.TwoRho

import TauCeti.Algebra.Lie.Matrix.Single

/-!
# Relation Casimir operators, signed root counts, and `K`-highest eigenvalues

For a Lie algebra representation `ρ : gl n R → End R M` and a binary relation `r` on `n`, the
relation Casimir operator `TauCeti.glRelationCasimir ρ r` is
`∑ a, ∑ b with r a b, ρ (E a b) * ρ (E b a)`.
Taking `r` to be the universal relation recovers the trace-form Casimir operator
`UniversalEnvelopingAlgebra.lift R ρ (TauCeti.glCasimir R n)`. Taking `r a b := ε a = ε b` for a
signature `ε : n → Bool` gives the compact block Casimir operator `TauCeti.glBlockCasimir ρ ε`,
which commutes with every block-diagonal matrix unit `ρ (E i j)` (`ε i = ε j`).

Given a symmetric relation `r` and an ordering map `l : n → α` that is injective on `r`-related
pairs (`∀ a b, r a b → l a = l b → a = b`), normal ordering expresses `glRelationCasimir ρ r` in
terms of diagonal squares, the signed root-count weight `TauCeti.twoRhoOn l r` (which equals the
sum `2ρ_r` of the selected positive roots), and raising terms. On a `K`-highest vector `x` of
weight `ν` for a signature `ε` and an ordering `l` injective on each block (`ε a = ε b`), the
block Casimir acts by the scalar `TauCeti.glBlockCasimirEigenvalue l ε ν`.

## Main definitions

* `TauCeti.glRelationCasimir`: the Casimir-type sum `∑ a, ∑ b with r a b, ρ (E a b) * ρ (E b a)`.
* `TauCeti.glBlockCasimir`: the block-diagonal Casimir operator for a signature `ε : n → Bool`.
* `TauCeti.glBlockCasimirEigenvalue`: the compact Casimir scalar
  `∑ a, ν a * (ν a + twoRhoOn l (fun a b ↦ ε a = ε b) a)`.

## Main results

* `TauCeti.glRelationCasimir_top_eq_lift_glCasimir`: for the universal relation,
  `glRelationCasimir` equals the image of `TauCeti.glCasimir`.
* `TauCeti.commute_map_single_glBlockCasimir`: compact matrix units commute with `glBlockCasimir`.
* `TauCeti.glRelationCasimir_eq_sum_diag_sq_add_sum_twoRhoOn_smul_add_two_nsmul`: normal-ordering
  decomposition of `glRelationCasimir` for a symmetric relation `r` and an ordering `l` injective
  on `r`-related pairs.
* `TauCeti.IsKHighest.glBlockCasimir_apply`: scalar action of `glBlockCasimir` on a `K`-highest
  vector when the ordering `l` is injective on each block.
* `TauCeti.glRelationCasimir_map`, `TauCeti.glRelationCasimir_onRange_apply`: a linear map
  intertwining two representations intertwines their relation Casimir operators, in particular for
  the action `LieHom.onRange` on the range of a linear map.
* `TauCeti.glRelationCasimir_prodRepresentation_apply`: the relation Casimir operators of
  `LieHom.prodRepresentation` act componentwise.

## Provenance

Adapted from `New.GlModule.casimir`, `New.GlModule.casimirK`,
`New.GlModule.casimir_eq_diag_add_twoRho_add`, and `New.HCParam.IsKHighest.casimirK_eq_smul` in
`src/Lib/DiscreteSeries/Rigidity/RepresentationsAndCasimirs.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), expressed over
TauCeti's `Matrix n n R →ₗ⁅R⁆ Module.End R M` and `TauCeti.IsKHighest`. The transport along
intertwiners and products is adapted from the Casimir computations in
`New.exists_isUnitaryCasimirGe_generatedModule` and `New.IsUnitaryCasimirGe.exists_prodL2` in
`src/Lib/DiscreteSeries/Rigidity/KernelFixes.lean` of the community Riemann hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, Apache 2.0,
Copyright 2026 Anthropic, PBC), stated there for the full Casimir operator on a generated submodule
and an orthogonal sum.
-/

public section

namespace TauCeti

open Finset Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Relation and block Casimir operators -/

section RelationCasimir

variable {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]
  {M : Type*} [AddCommGroup M] [Module R M]

/-- The Casimir-type operator attached to a representation `ρ : gl n R → End R M` and a binary
relation `r` on `n`, given by `∑ a, ∑ b with r a b, ρ (E a b) * ρ (E b a)`. -/
def glRelationCasimir (ρ : Matrix n n R →ₗ⁅R⁆ Module.End R M) (r : n → n → Prop)
    [DecidableRel r] : Module.End R M :=
  ∑ a : n, ∑ b ∈ Finset.univ.filter (r a), ρ (single a b 1) * ρ (single b a 1)

/-- The defining matrix-unit sum of `glRelationCasimir`. -/
theorem glRelationCasimir_def (ρ : Matrix n n R →ₗ⁅R⁆ Module.End R M) (r : n → n → Prop)
    [DecidableRel r] :
    glRelationCasimir ρ r =
      ∑ a : n, ∑ b ∈ Finset.univ.filter (r a), ρ (single a b 1) * ρ (single b a 1) :=
  (rfl)

/-- Applying `glRelationCasimir` to a vector expands to the double sum of matrix-unit actions. -/
theorem glRelationCasimir_apply (ρ : Matrix n n R →ₗ⁅R⁆ Module.End R M) (r : n → n → Prop)
    [DecidableRel r] (x : M) :
    glRelationCasimir ρ r x =
      ∑ a : n, ∑ b ∈ Finset.univ.filter (r a), ρ (single a b 1) (ρ (single b a 1) x) := by
  simp [glRelationCasimir_def, LinearMap.sum_apply]

/-- For the universal relation, `glRelationCasimir` agrees with the image of `TauCeti.glCasimir`
under the universal enveloping algebra lift. -/
theorem glRelationCasimir_top_eq_lift_glCasimir (ρ : Matrix n n R →ₗ⁅R⁆ Module.End R M) :
    glRelationCasimir ρ (fun _ _ ↦ True) =
      _root_.UniversalEnvelopingAlgebra.lift R ρ (glCasimir R n) := by
  simp [glRelationCasimir_def, lift_glCasimir]

/-- The block-diagonal Casimir operator `Ω_K` for a signature `ε : n → Bool`, summing over pairs
`(a, b)` in the same block `ε a = ε b`. -/
def glBlockCasimir (ρ : Matrix n n R →ₗ⁅R⁆ Module.End R M) (ε : n → Bool) : Module.End R M :=
  glRelationCasimir ρ (fun a b ↦ ε a = ε b)

/-- Unfolding `glBlockCasimir` as a relation Casimir operator. -/
theorem glBlockCasimir_def (ρ : Matrix n n R →ₗ⁅R⁆ Module.End R M) (ε : n → Bool) :
    glBlockCasimir ρ ε = glRelationCasimir ρ (fun a b ↦ ε a = ε b) :=
  (rfl)

/-- Splitting the full Casimir operator into its noncompact (`ε a ≠ ε b`) and compact
(`ε a = ε b`) parts. -/
theorem glRelationCasimir_top_eq_noncompact_add_block (ρ : Matrix n n R →ₗ⁅R⁆ Module.End R M)
    (ε : n → Bool) :
    glRelationCasimir ρ (fun _ _ ↦ True) =
      glRelationCasimir ρ (fun a b ↦ ε a ≠ ε b) + glBlockCasimir ρ ε := by
  ext v
  simp only [glRelationCasimir_apply, glBlockCasimir_def, LinearMap.add_apply,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simpa [Finset.filter_true] using
    (Finset.sum_filter_not_add_sum_filter Finset.univ (fun b ↦ ε a = ε b)
      (fun b ↦ ρ (single a b 1) (ρ (single b a 1) v))).symm

/-- A matrix unit `ρ (E i j)` in the `ε i = ε j` block commutes with the block Casimir operator
`glBlockCasimir ρ ε`. -/
theorem commute_map_single_glBlockCasimir (ρ : Matrix n n R →ₗ⁅R⁆ Module.End R M) {ε : n → Bool}
    {i j : n} (hij : ε i = ε j) :
    Commute (ρ (single i j 1)) (glBlockCasimir ρ ε) := by
  have hsplit : glBlockCasimir ρ ε =
      (∑ a ∈ Finset.univ.filter (fun a ↦ ε a = ε i),
        ∑ b ∈ Finset.univ.filter (fun b ↦ ε b = ε i), ρ (single a b 1) * ρ (single b a 1)) +
      (∑ a ∈ Finset.univ.filter (fun a ↦ ε a ≠ ε i),
        ∑ b ∈ Finset.univ.filter (fun b ↦ ε b ≠ ε i), ρ (single a b 1) * ρ (single b a 1)) := by
    rw [glBlockCasimir_def, glRelationCasimir_def,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a ↦ ε a = ε i)]
    congr 1
    · refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext b
      simp [(Finset.mem_filter.mp ha).2, eq_comm]
    · refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext b
      have hε : ε a ≠ ε i := (Finset.mem_filter.mp ha).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      cases h1 : ε i <;> cases h2 : ε a <;> simp [h1, h2] at hε ⊢
  rw [hsplit]
  refine Commute.add_right ?_ ?_
  · exact ρ.commute_map_single_sum_mul_single _ (by simp) (by simp [hij])
  · refine Commute.sum_right _ _ _ fun a ha ↦ Commute.sum_right _ _ _ fun b hb ↦ ?_
    have ha' : ε a ≠ ε i := (Finset.mem_filter.mp ha).2
    have hb' : ε b ≠ ε i := (Finset.mem_filter.mp hb).2
    have hdisj : ∀ u v : n, ε u ≠ ε i → ε v ≠ ε i →
        Commute (ρ (single i j 1)) (ρ (single u v 1)) := fun u v hu hv ↦ by
      rw [Commute, SemiconjBy, ← sub_eq_zero, ρ.map_single_mul_sub_mul]
      have h1 : j ≠ u := fun h ↦ hu (h ▸ hij.symm)
      have h2 : v ≠ i := fun h ↦ hv (h ▸ rfl)
      simp [h1, h2]
    exact (hdisj a b ha' hb').mul_right (hdisj b a hb' ha')

/-- A linear map `f` with `σ Y (f y) = f (ρ Y y)` intertwines the relation Casimir operators:
`glRelationCasimir σ r (f x) = f (glRelationCasimir ρ r x)`. -/
theorem glRelationCasimir_map {N : Type*} [AddCommGroup N] [Module R N]
    {ρ : Matrix n n R →ₗ⁅R⁆ Module.End R M} {σ : Matrix n n R →ₗ⁅R⁆ Module.End R N}
    (r : n → n → Prop) [DecidableRel r] (f : M →ₗ[R] N)
    (hf : ∀ (Y : Matrix n n R) (y : M), σ Y (f y) = f (ρ Y y)) (x : M) :
    glRelationCasimir σ r (f x) = f (glRelationCasimir ρ r x) := by
  simp only [glRelationCasimir_apply, hf, map_sum]

/-- The relation Casimir operators of the action `LieHom.onRange` induced on the range of a linear
map `f` with stable kernel are those of `ρ`, carried to the range by `f`. -/
@[simp]
theorem glRelationCasimir_onRange_apply {N : Type*} [AddCommGroup N] [Module R N]
    (ρ : Matrix n n R →ₗ⁅R⁆ Module.End R M) {f : M →ₗ[R] N}
    (h_ker : ∀ Y : Matrix n n R, f.ker ≤ f.ker.comap (ρ Y)) (r : n → n → Prop) [DecidableRel r]
    (x : M) :
    glRelationCasimir (ρ.onRange f h_ker) r (f.rangeRestrict x) =
      f.rangeRestrict (glRelationCasimir ρ r x) :=
  glRelationCasimir_map r f.rangeRestrict (LieHom.onRange_apply ρ f h_ker) x

/-- The relation Casimir operators of the componentwise action `LieHom.prodRepresentation ρ σ` act
componentwise. -/
@[simp]
theorem glRelationCasimir_prodRepresentation_apply {N : Type*} [AddCommGroup N] [Module R N]
    (ρ : Matrix n n R →ₗ⁅R⁆ Module.End R M) (σ : Matrix n n R →ₗ⁅R⁆ Module.End R N)
    (r : n → n → Prop) [DecidableRel r] (p : M × N) :
    glRelationCasimir (ρ.prodRepresentation σ) r p =
      (glRelationCasimir ρ r p.1, glRelationCasimir σ r p.2) := by
  simp [glRelationCasimir_apply, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]

end RelationCasimir

/-! ### Signed root counts and the `K`-highest Casimir eigenvalue -/

section TwoRho

variable {n : Type*} [Fintype n]

/-- The compact block Casimir eigenvalue `∑ a, ν a * (ν a + 2ρ_K(a))` attached to a weight `ν`,
signature `ε`, and ordering `l`. -/
def glBlockCasimirEigenvalue {R : Type*} [CommRing R] {α : Type*} [LT α] [DecidableLT α]
    (l : n → α) (ε : n → Bool) (ν : n → R) : R :=
  ∑ a : n, ν a * (ν a + twoRhoOn l (fun a b ↦ ε a = ε b) a)

/-- Unfolding lemma for `glBlockCasimirEigenvalue`. -/
theorem glBlockCasimirEigenvalue_def {R : Type*} [CommRing R] {α : Type*} [LT α] [DecidableLT α]
    (l : n → α) (ε : n → Bool) (ν : n → R) :
    glBlockCasimirEigenvalue l ε ν =
      ∑ a : n, ν a * (ν a + twoRhoOn l (fun a b ↦ ε a = ε b) a) :=
  (rfl)

end TwoRho

section KHighestCasimir

variable {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]
  {M : Type*} [AddCommGroup M] [Module R M]

/-- Splitting `glRelationCasimir ρ r` into its diagonal, lower (`l b < l a`), and upper
(`l a < l b`) parts when `l` is injective on `r`-related pairs. -/
private theorem glRelationCasimir_eq_sum_diag_add_lower_add_upper
    (ρ : Matrix n n R →ₗ⁅R⁆ Module.End R M) {α : Type*} [LinearOrder α] {l : n → α}
    {r : n → n → Prop} [DecidableRel r] (hl : ∀ a b, r a b → l a = l b → a = b) :
    glRelationCasimir ρ r =
      (∑ a ∈ Finset.univ.filter (fun a ↦ r a a), ρ (single a a 1) * ρ (single a a 1)) +
        glRelationCasimir ρ (fun a b ↦ r a b ∧ l b < l a) +
        glRelationCasimir ρ (fun a b ↦ r a b ∧ l a < l b) := by
  have hdiag :
      ∑ a ∈ Finset.univ.filter (fun a ↦ r a a), ρ (single a a 1) * ρ (single a a 1) =
        glRelationCasimir ρ (fun a b ↦ r a b ∧ l a = l b) := by
    rw [glRelationCasimir_def]
    simp only [Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba
      rw [ite_eq_right]
      rintro ⟨hab, hle⟩
      exact (hba (hl a b hab hle).symm).elim
    · simp
  rw [hdiag]
  simp only [glRelationCasimir_def, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rcases lt_trichotomy (l a) (l b) with hlt | heq | hgt
  · simp [hlt, hlt.ne, hlt.not_gt]
  · simp [heq]
  · simp [hgt, hgt.ne', hgt.not_gt]

/-- For a symmetric relation `r`, the difference of the lower (`l b < l a`) and upper (`l a < l b`)
parts of `glRelationCasimir ρ r` equals `∑ a, twoRhoOn l r a • ρ (E a a)`. -/
private theorem glRelationCasimir_lower_sub_upper
    (ρ : Matrix n n R →ₗ⁅R⁆ Module.End R M) {α : Type*} [LinearOrder α] {l : n → α}
    {r : n → n → Prop} [DecidableRel r] (hr : ∀ a b, r a b → r b a) :
    glRelationCasimir ρ (fun a b ↦ r a b ∧ l b < l a) -
      glRelationCasimir ρ (fun a b ↦ r a b ∧ l a < l b) =
      ∑ a : n, twoRhoOn l r a • ρ (single a a 1) := by
  have hcomm : ∀ a b : n,
      ρ (single a b 1) * ρ (single b a 1) - ρ (single b a 1) * ρ (single a b 1) =
        ρ (single a a 1) - ρ (single b b 1) := fun a b ↦ by
    simpa only [↓reduceIte] using ρ.map_single_mul_sub_mul a b b a
  have hswap : ∀ f : n → n → Module.End R M,
      ∑ a : n, ∑ b ∈ Finset.univ.filter (fun b ↦ r a b ∧ l b < l a), f b a =
        ∑ a : n, ∑ b ∈ Finset.univ.filter (fun b ↦ r a b ∧ l a < l b), f a b := fun f ↦ by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    have hiff : r b a ↔ r a b := ⟨fun h ↦ hr b a h, fun h ↦ hr a b h⟩
    simp [hiff]
  calc glRelationCasimir ρ (fun a b ↦ r a b ∧ l b < l a) -
        glRelationCasimir ρ (fun a b ↦ r a b ∧ l a < l b)
      = ∑ a : n, ∑ b ∈ Finset.univ.filter (fun b ↦ r a b ∧ l b < l a),
          (ρ (single a a 1) - ρ (single b b 1)) := by
        rw [glRelationCasimir_def, glRelationCasimir_def,
          ← hswap fun a b ↦ ρ (single a b 1) * ρ (single b a 1), ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun b _ ↦ hcomm a b
    _ = ∑ a : n, twoRhoOn l r a • ρ (single a a 1) := by
        simp only [Finset.sum_sub_distrib, hswap fun a _ ↦ ρ (single a a 1),
          Finset.sum_const, twoRhoOn_def, sub_smul, natCast_zsmul]

/-- Normal-ordering decomposition of `glRelationCasimir ρ r` for a symmetric relation `r` and an
ordering map `l : n → α` that is injective on `r`-related pairs. -/
theorem glRelationCasimir_eq_sum_diag_sq_add_sum_twoRhoOn_smul_add_two_nsmul
    (ρ : Matrix n n R →ₗ⁅R⁆ Module.End R M) {α : Type*} [LinearOrder α] {l : n → α}
    {r : n → n → Prop} [DecidableRel r] (hl : ∀ a b, r a b → l a = l b → a = b)
    (hr : ∀ a b, r a b → r b a) :
    glRelationCasimir ρ r =
      (∑ a ∈ Finset.univ.filter (fun a ↦ r a a), ρ (single a a 1) * ρ (single a a 1)) +
        (∑ a : n, twoRhoOn l r a • ρ (single a a 1)) +
        2 • glRelationCasimir ρ (fun a b ↦ r a b ∧ l a < l b) := by
  rw [glRelationCasimir_eq_sum_diag_add_lower_add_upper ρ hl,
    ← glRelationCasimir_lower_sub_upper ρ hr, two_nsmul]
  abel

/-- Normal-ordering decomposition of `glRelationCasimir ρ r` for a symmetric irreflexive relation
`r` (such as the noncompact relation `ε a ≠ ε b`): the diagonal sum vanishes. -/
theorem glRelationCasimir_eq_sum_twoRhoOn_smul_add_two_nsmul_of_irrefl
    (ρ : Matrix n n R →ₗ⁅R⁆ Module.End R M) {α : Type*} [LinearOrder α] {l : n → α}
    {r : n → n → Prop} [DecidableRel r] (hl : ∀ a b, r a b → l a = l b → a = b)
    (hr : ∀ a b, r a b → r b a) (hirr : ∀ a, ¬ r a a) :
    glRelationCasimir ρ r =
      (∑ a : n, twoRhoOn l r a • ρ (single a a 1)) +
        2 • glRelationCasimir ρ (fun a b ↦ r a b ∧ l a < l b) := by
  rw [glRelationCasimir_eq_sum_diag_sq_add_sum_twoRhoOn_smul_add_two_nsmul ρ hl hr,
    Finset.filter_false_of_mem (fun a _ ↦ hirr a), Finset.sum_empty, zero_add]

/-- For an ordering `l` injective on each block (`ε a = ε b`), the block Casimir operator
`glBlockCasimir ρ ε` acts on a `K`-highest vector of weight `ν` by the scalar
`glBlockCasimirEigenvalue l ε ν`. -/
theorem IsKHighest.glBlockCasimir_apply {ρ : Matrix n n R →ₗ⁅R⁆ Module.End R M}
    {α : Type*} [LinearOrder α] {l : n → α} {ε : n → Bool}
    (hl : ∀ a b, ε a = ε b → l a = l b → a = b) {ν : n → R} {x : M}
    (hx : IsKHighest ρ ε l ν x) :
    glBlockCasimir ρ ε x = glBlockCasimirEigenvalue l ε ν • x := by
  have hraise : glRelationCasimir ρ (fun a b ↦ ε a = ε b ∧ l a < l b) x = 0 := by
    rw [glRelationCasimir_apply]
    refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b hb ↦ ?_
    obtain ⟨hab, hlt⟩ := (Finset.mem_filter.mp hb).2
    rw [hx.map_single_apply_eq_zero hab.symm hlt, map_zero]
  rw [glBlockCasimir_def,
    glRelationCasimir_eq_sum_diag_sq_add_sum_twoRhoOn_smul_add_two_nsmul ρ hl (fun _ _ h ↦ h.symm),
    glBlockCasimirEigenvalue_def]
  simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, mul_apply_eq_comp,
    hraise, smul_zero, add_zero, hx.map_single_self_apply, Finset.filter_true]
  rw [← Finset.sum_add_distrib, Finset.sum_smul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [← Int.cast_smul_eq_zsmul R, map_smul, hx.map_single_self_apply, smul_smul, ← add_smul]
  congr 1
  ring

end KHighestCasimir

end TauCeti
