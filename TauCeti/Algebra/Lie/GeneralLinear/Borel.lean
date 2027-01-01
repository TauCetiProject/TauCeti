/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.GeneralLinear.Root.Space
public import Mathlib.Algebra.Lie.Nilpotent
public import Mathlib.Algebra.Lie.Solvable
public import Mathlib.Algebra.Lie.TraceForm
-- Private: `fin_cases` is used only inside proofs.
import Mathlib.Tactic.FinCases
-- Private: used only for the private coordinates on `𝔫⁺`.
import TauCeti.LinearAlgebra.Matrix.Block.StrictlyTriangular

/-!
# The standard Borel subalgebra of `gl n R`, and the two nilpotent triangles

Order the index type `n` linearly. The upper triangular matrices form a Lie subalgebra
`TauCeti.upperTriangular R n` of `gl n R = Matrix n n R`, and the strictly upper triangular
matrices form a Lie subalgebra `TauCeti.strictUpperTriangular R n` inside it. This is the *matrix
unit positive system* of `gl n R`: the raising operators are the matrix units `Eᵢⱼ` with `i < j`,
and `strictUpperTriangular R n` is the span of those. Over a domain away from characteristic two,
that span is the sum of the root spaces of the positive roots `εᵢ - εⱼ`, `i < j`, for the diagonal
Cartan subalgebra `TauCeti.diagonalCartan R n`; without those hypotheses the root spaces can be
larger (in characteristic two the root space of `εᵢ - εⱼ` also contains the lowering matrix unit
`Eⱼᵢ`), as explained in the implementation notes below.

The two subalgebras fit together in the usual way. The upper triangular matrices are the direct sum
of the diagonal ones and the strictly upper triangular ones
(`TauCeti.upperTriangular_toSubmodule_eq_sup` and
`TauCeti.disjoint_diagonalCartan_strictUpperTriangular`), which is the decomposition `𝔟 = 𝔥 ⊕ 𝔫⁺`.
The Borel subalgebra is self-normalizing (`TauCeti.upperTriangular_normalizer_eq_self`), and the
bracket of *any two* upper triangular matrices is already strictly upper triangular
(`TauCeti.lie_mem_strictUpperTriangular`), because the diagonal of a commutator of upper triangular
matrices is the commutator of the diagonals and `R` is commutative. In particular the strictly upper
triangular matrices are a Lie ideal of the Borel subalgebra,
`TauCeti.strictUpperTriangularIdeal`.

On the other side of the diagonal, the strictly lower triangular matrices form the opposite
nilpotent subalgebra `TauCeti.strictLowerTriangular R n = 𝔫⁻`, and together with the Borel
subalgebra they exhaust `gl n R`
(`TauCeti.exists_mem_strictLowerTriangular_add_mem_upperTriangular`). That triangular decomposition
`gl n R = 𝔫⁻ + 𝔟` is what reduces the stability of a submodule of a `gl n R`-module under all of
`gl n R` to its stability under the two triangles, which is how the highest weight theory of
`gl n` uses this file.

The lower triangular matrices form the opposite Borel subalgebra `TauCeti.lowerTriangular R n`, a
complement of `𝔫⁺` (`TauCeti.isCompl_strictUpperTriangular_lowerTriangular`). It acts on the
quotient of `gl n R` by itself, and the trace form of this action depends only on the diagonal
entries: it is `∑_{i < j} (xᵢᵢ - xⱼⱼ) (yᵢᵢ - yⱼⱼ)`
(`TauCeti.traceForm_quotient_eq_sum_of_mem_iff_mem_lowerTriangular`).

## Main definitions

* `TauCeti.upperTriangular R n`: the upper triangular matrices, as a
  `LieSubalgebra R (Matrix n n R)`. This is the standard Borel subalgebra of `gl n R`.
* `TauCeti.strictUpperTriangular R n`: the strictly upper triangular matrices, as a
  `LieSubalgebra R (Matrix n n R)`. This is the positive nilpotent ideal `𝔫⁺` of the standard
  Borel subalgebra.
* `TauCeti.strictUpperTriangularIdeal R n`: the same subalgebra, packaged as a Lie ideal of
  `upperTriangular R n`.
* `TauCeti.strictLowerTriangular R n`: the strictly lower triangular matrices, as a
  `LieSubalgebra R (Matrix n n R)`. This is the opposite nilpotent subalgebra `𝔫⁻`.
* `TauCeti.lowerTriangular R n`: the lower triangular matrices, as a
  `LieSubalgebra R (Matrix n n R)`. This is the opposite Borel subalgebra.
* `TauCeti.lowerTriangularDiag R n`: the diagonal part of a lower triangular matrix, as a
  homomorphism of Lie algebras to `R^n`.

## Main results

* `TauCeti.lie_mem_strictUpperTriangular`: the bracket of two upper triangular matrices is strictly
  upper triangular.
* `TauCeti.exists_mem_strictLowerTriangular_add_mem_upperTriangular`: the triangular decomposition
  `gl n R = 𝔫⁻ + 𝔟`, in the form the highest weight theory uses it.
* `TauCeti.upperTriangular_toSubmodule_eq_sup` and
  `TauCeti.disjoint_diagonalCartan_strictUpperTriangular`: the decomposition `𝔟 = 𝔥 ⊕ 𝔫⁺`.
* `TauCeti.upperTriangular_normalizer_eq_self`: the Borel subalgebra is self-normalizing.
* `TauCeti.strictUpperTriangular_toSubmodule_eq_iSup`: `𝔫⁺` is spanned by the matrix units `Eᵢⱼ`
  with `i < j`, and, over a domain away from characteristic two,
  `TauCeti.strictUpperTriangular_toSubmodule_eq_iSup_rootSpace` reads this as the sum of the root
  spaces of the positive roots.
* `𝔫⁺` is a free module of finite rank over any commutative ring, the entries strictly above the
  diagonal being free coordinates: this is where the `Module.Free` and `Module.Finite` instances
  for `TauCeti.strictUpperTriangular R n` come from.

## Implementation notes

`𝔫⁺` is called here the *positive nilpotent ideal* of the Borel subalgebra, never its nilradical:
for `gl n R` the two differ as soon as `n` is nonempty and `R` is nontrivial, because the nonzero
scalar matrices are then central in `gl n R` and so span a further nilpotent ideal of
`upperTriangular R n` outside `strictUpperTriangular R n`; for an empty index type, or over the
trivial ring, `gl n R` is zero and the two agree. For a singleton index type this is the whole
story: `upperTriangular R n` is then all of `gl n R`, which is abelian and hence its own
nilradical, while `strictUpperTriangular R n` is zero. It is in
`sl n R`, over a field whose characteristic does not divide the cardinality of `n`, that the strict
upper triangle is the nilradical of the Borel: only under such a hypothesis are the scalar matrices
really gone, since the trace of `r • 1` is `n • r`, so when the characteristic divides the
cardinality of `n` the nonzero scalar matrices are traceless and remain central in `sl n R`. What
makes `𝔫⁺` the right object here regardless is that it is the span of the raising matrix units
(`TauCeti.strictUpperTriangular_toSubmodule_eq_iSup`), which over a domain away from characteristic
two is the sum of the positive root spaces
(`TauCeti.strictUpperTriangular_toSubmodule_eq_iSup_rootSpace`), and which is what the highest
weight theory downstream uses. The filtration by distance above the diagonal proves that
`𝔫⁺` is nilpotent over every commutative ring, and containment of brackets in `𝔫⁺` proves that
the upper triangular Lie algebra is solvable.

The index type carries both `[DecidableEq n]`, for the matrix units, and `[LinearOrder n]`, which
is what "upper triangular" refers to. The decidable equality stays a hypothesis of its own rather
than being read off `LinearOrder.toDecidableEq`, exactly as in Mathlib's
`Matrix.BlockTriangular.det`: the ring structure on `Matrix n n R` and the matrix units depend on it
as data, so pinning it to the one the order carries would leave everything here inapplicable in the
ambient `[DecidableEq n]` contexts of `TauCeti.Algebra.Lie.GeneralLinear.Basic`, `.DiagonalCartan`
and `.RootSpace`, which this file continues and consumes. Upper triangularity is Mathlib's
`Matrix.BlockTriangular _ id`, and `TauCeti.upperTriangular` is literally Mathlib's associative
subalgebra `Matrix.blockTriangularSubalgebra` read as a Lie subalgebra along
`lieSubalgebraOfSubalgebra`. Strict upper triangularity is not a `Matrix.BlockTriangular` condition
for any block map, so `TauCeti.strictUpperTriangular` is spelled out. It is closed under the
associative product (`TauCeti.mul_mem_strictUpperTriangular`) as well as under the bracket, and so
is a nonunital associative subalgebra; but over a nontrivial `R` it does not contain
`1` unless `n` is empty (over the trivial ring `1 = 0` lies in it for every `n`), so it is not a
Mathlib `Subalgebra`, which is unital, and it cannot be read off one along
`lieSubalgebraOfSubalgebra` the way `TauCeti.upperTriangular` is.

Everything here holds over an arbitrary commutative ring, except for
`TauCeti.strictUpperTriangular_toSubmodule_eq_iSup_rootSpace`, which identifies the individual
summands with root spaces and so inherits the `[IsDomain R]` and `(2 : R) ≠ 0` hypotheses of
`TauCeti.rootSpace_glWeightSub_eq_span`: in characteristic two `εᵢ - εⱼ = εⱼ - εᵢ`, so the root
space of a positive root also contains a lowering operator and is not contained in `𝔫⁺` at all.

As in `TauCeti.Algebra.Lie.GeneralLinear.DiagonalCartan`, none of Mathlib's
`LieAlgebra.IsKilling` machinery is available for `gl n R`, whose Killing form is degenerate; in
particular the positive system here is the matrix unit order rather than a
`LieAlgebra.IsKilling.rootSystem` base.

## Highest weight vectors

The matrix unit positive system is the convention that the positive system of `gl n` is generated
by the `Matrix.single i j 1` with `i < j`, and the highest weight vectors of `gl n` are defined
against it: `TauCeti.IsGlHighestWeightVector` asks for a simultaneous eigenvector of the diagonal
killed by the strict upper triangle. The diagonal is `TauCeti.diagonalCartan`, and the strict upper
triangle is `TauCeti.strictUpperTriangular` built here.
-/

public section

namespace TauCeti

open Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type*} [CommRing R] {n : Type*} [DecidableEq n] [Fintype n] [LinearOrder n]

variable (R n)

/-- The upper triangular matrices, as a Lie subalgebra of `gl n R = Matrix n n R`.

This is the standard Borel subalgebra of `gl n R` attached to the matrix unit positive system: it
is the sum of the diagonal Cartan subalgebra and the span of the raising matrix units `Eᵢⱼ` with
`i < j`, which over a domain away from characteristic two is the sum of the root spaces of the
roots `εᵢ - εⱼ` with `i < j`. -/
def upperTriangular : LieSubalgebra R (Matrix n n R) :=
  lieSubalgebraOfSubalgebra R (Matrix n n R) (blockTriangularSubalgebra R R (id : n → n))

variable {R n}

/-- Membership in the Borel subalgebra is Mathlib's `Matrix.BlockTriangular` for the identity block
map. -/
@[simp]
theorem mem_upperTriangular_iff_blockTriangular {A : Matrix n n R} :
    A ∈ upperTriangular R n ↔ A.BlockTriangular id := Iff.rfl

/-- The entrywise description of the Borel subalgebra. -/
theorem mem_upperTriangular_iff {A : Matrix n n R} :
    A ∈ upperTriangular R n ↔ ∀ i j, j < i → A i j = 0 :=
  ⟨fun h _ _ hij => h hij, fun h _ _ hij => h _ _ hij⟩

/-- The Borel subalgebra is closed under the associative product. -/
theorem mul_mem_upperTriangular {A B : Matrix n n R} (hA : A ∈ upperTriangular R n)
    (hB : B ∈ upperTriangular R n) : A * B ∈ upperTriangular R n :=
  mem_upperTriangular_iff_blockTriangular.mpr
    ((mem_upperTriangular_iff_blockTriangular.mp hA).mul
      (mem_upperTriangular_iff_blockTriangular.mp hB))

/-- The bracket of two upper triangular matrices vanishes on and below the diagonal. -/
theorem lie_apply_eq_zero_of_mem_upperTriangular {A B : Matrix n n R}
    (hA : A ∈ upperTriangular R n) (hB : B ∈ upperTriangular R n) {i j : n} (hij : j ≤ i) :
    ⁅A, B⁆ i j = 0 := by
  rw [LieRing.of_associative_ring_bracket, Matrix.sub_apply]
  rcases hij.lt_or_eq with h | rfl
  · -- strictly below the diagonal both products vanish
    rw [mem_upperTriangular_iff.mp (mul_mem_upperTriangular hA hB) _ _ h,
      mem_upperTriangular_iff.mp (mul_mem_upperTriangular hB hA) _ _ h, sub_zero]
  · -- on the diagonal the two products agree, by commutativity of `R`
    have hA' := mem_upperTriangular_iff_blockTriangular.mp hA
    have hB' := mem_upperTriangular_iff_blockTriangular.mp hB
    have hAB := congrFun (Matrix.IsUpperTriangular.diag_mul hA' hB') j
    have hBA := congrFun (Matrix.IsUpperTriangular.diag_mul hB' hA') j
    simp only [Pi.mul_apply, Matrix.diag_apply] at hAB hBA
    rw [hAB, hBA, mul_comm, sub_self]

variable (R n)

/-- The strictly upper triangular matrices, as a Lie subalgebra of `gl n R = Matrix n n R`.

This is the positive nilpotent ideal `𝔫⁺` of the standard Borel subalgebra
`TauCeti.upperTriangular R n`: it is the span of the raising matrix units `Eᵢⱼ` with `i < j`, with
no Cartan part, and over a domain away from characteristic two that is the sum of the root spaces
of the roots `εᵢ - εⱼ` with `i < j`. It is not the nilradical of `TauCeti.upperTriangular R n`,
which is in general larger; see the implementation notes of this file. -/
def strictUpperTriangular : LieSubalgebra R (Matrix n n R) where
  carrier := {A | ∀ i j, j ≤ i → A i j = 0}
  add_mem' hA hB := fun i j hij => by simp [hA i j hij, hB i j hij]
  zero_mem' := fun _ _ _ => rfl
  smul_mem' c _ hA := fun i j hij => by simp [hA i j hij]
  lie_mem' {A B} hA hB := by
    intro i j hij
    exact lie_apply_eq_zero_of_mem_upperTriangular
      (mem_upperTriangular_iff.mpr fun a b h => hA a b h.le)
      (mem_upperTriangular_iff.mpr fun a b h => hB a b h.le) hij

variable {R n}

/-- The entrywise description of `𝔫⁺`. -/
@[simp]
theorem mem_strictUpperTriangular_iff {A : Matrix n n R} :
    A ∈ strictUpperTriangular R n ↔ ∀ i j, j ≤ i → A i j = 0 := Iff.rfl

/-- A strictly upper triangular matrix vanishes on the diagonal. -/
theorem apply_diag_eq_zero_of_mem_strictUpperTriangular {A : Matrix n n R}
    (hA : A ∈ strictUpperTriangular R n) (i : n) : A i i = 0 :=
  hA i i le_rfl

/-- `𝔫⁺` is contained in the Borel subalgebra. -/
theorem strictUpperTriangular_le_upperTriangular :
    strictUpperTriangular R n ≤ upperTriangular R n :=
  fun _ hA _ _ hij => hA _ _ hij.le

/-- `𝔫⁺` is closed under the associative product. -/
theorem mul_mem_strictUpperTriangular {A B : Matrix n n R}
    (hA : A ∈ strictUpperTriangular R n) (hB : B ∈ strictUpperTriangular R n) :
    A * B ∈ strictUpperTriangular R n := by
  have hA' := strictUpperTriangular_le_upperTriangular hA
  have hB' := strictUpperTriangular_le_upperTriangular hB
  intro i j hij
  rcases hij.lt_or_eq with h | rfl
  · exact mem_upperTriangular_iff.mp (mul_mem_upperTriangular hA' hB') _ _ h
  · have h := congrFun (Matrix.IsUpperTriangular.diag_mul
      (mem_upperTriangular_iff_blockTriangular.mp hA')
      (mem_upperTriangular_iff_blockTriangular.mp hB')) j
    simp only [Pi.mul_apply, Matrix.diag_apply] at h
    rw [h, apply_diag_eq_zero_of_mem_strictUpperTriangular hA, zero_mul]

/-- **The bracket of two upper triangular matrices is strictly upper triangular.** So the derived
subalgebra of the Borel subalgebra lies in `𝔫⁺`; in particular `𝔫⁺` is a Lie ideal of the Borel
subalgebra, `TauCeti.strictUpperTriangularIdeal`. -/
theorem lie_mem_strictUpperTriangular {A B : Matrix n n R} (hA : A ∈ upperTriangular R n)
    (hB : B ∈ upperTriangular R n) : ⁅A, B⁆ ∈ strictUpperTriangular R n :=
  mem_strictUpperTriangular_iff.mpr fun _ _ hij =>
    lie_apply_eq_zero_of_mem_upperTriangular hA hB hij

/-- The diagonal Cartan subalgebra is contained in the Borel subalgebra. -/
theorem diagonalCartan_le_upperTriangular : diagonalCartan R n ≤ upperTriangular R n := by
  intro A hA
  rw [mem_upperTriangular_iff]
  exact fun i j hij => mem_diagonalCartan_iff.mp hA i j hij.ne'

/-! ### Matrix units -/

/-- The matrix unit `Eᵢⱼ` is upper triangular when `i ≤ j`. -/
theorem single_mem_upperTriangular {i j : n} (hij : i ≤ j) (c : R) :
    single i j c ∈ upperTriangular R n :=
  mem_upperTriangular_iff_blockTriangular.mpr
    (blockTriangular_single (b := (id : n → n)) hij c)

/-- The matrix unit `Eᵢⱼ` is strictly upper triangular when `i < j`; these are the raising
operators of the matrix unit positive system. -/
theorem single_mem_strictUpperTriangular {i j : n} (hij : i < j) (c : R) :
    single i j c ∈ strictUpperTriangular R n := by
  rw [mem_strictUpperTriangular_iff]
  intro a b hab
  rcases eq_or_ne i a with rfl | hia
  · rcases eq_or_ne j b with rfl | hjb
    · exact absurd hab hij.not_ge
    · simp [hjb]
  · simp [hia]

/-- A nonzero matrix unit `Eᵢⱼ` is upper triangular exactly when `i ≤ j`. -/
theorem single_mem_upperTriangular_iff {i j : n} {c : R} (hc : c ≠ 0) :
    single i j c ∈ upperTriangular R n ↔ i ≤ j := by
  refine ⟨fun h => ?_, fun h => single_mem_upperTriangular h c⟩
  by_contra hij
  rw [mem_upperTriangular_iff] at h
  exact hc (by simpa using h i j (not_le.mp hij))

/-- A nonzero matrix unit `Eᵢⱼ` is strictly upper triangular exactly when `i < j`. -/
theorem single_mem_strictUpperTriangular_iff {i j : n} {c : R} (hc : c ≠ 0) :
    single i j c ∈ strictUpperTriangular R n ↔ i < j := by
  refine ⟨fun h => ?_, fun h => single_mem_strictUpperTriangular h c⟩
  by_contra hij
  exact hc (by simpa using h i j (not_lt.mp hij))

variable (R n)

/-- The positive nilpotent ideal `𝔫⁺` of the standard Borel subalgebra of `gl n R`, as a Lie ideal
of that Borel subalgebra. Its underlying set is `TauCeti.strictUpperTriangular R n`. -/
def strictUpperTriangularIdeal : LieIdeal R (upperTriangular R n) where
  carrier := {A | (A : Matrix n n R) ∈ strictUpperTriangular R n}
  add_mem' hA hB := (strictUpperTriangular R n).add_mem hA hB
  zero_mem' := (strictUpperTriangular R n).zero_mem
  smul_mem' c _ hA := (strictUpperTriangular R n).smul_mem c hA
  lie_mem {A _B} hB :=
    lie_mem_strictUpperTriangular A.property (strictUpperTriangular_le_upperTriangular hB)

variable {R n}

@[simp]
theorem mem_strictUpperTriangularIdeal_iff {A : upperTriangular R n} :
    A ∈ strictUpperTriangularIdeal R n ↔ (A : Matrix n n R) ∈ strictUpperTriangular R n :=
  Iff.rfl

/-! ### The decomposition `𝔟 = 𝔥 ⊕ 𝔫⁺` -/

/-- Subtracting its diagonal makes an upper triangular matrix strictly upper triangular. -/
theorem sub_diagonal_diag_mem_strictUpperTriangular {A : Matrix n n R}
    (hA : A ∈ upperTriangular R n) : A - diagonal A.diag ∈ strictUpperTriangular R n := by
  intro i j hij
  rcases hij.lt_or_eq with h | rfl
  · simp [hA h, diagonal_apply_ne' _ h.ne]
  · simp

/-- **The Borel subalgebra is the sum of the diagonal Cartan subalgebra and `𝔫⁺`**: every
upper triangular matrix is its diagonal plus a strictly upper triangular matrix. -/
theorem upperTriangular_toSubmodule_eq_sup :
    (upperTriangular R n).toSubmodule
      = (diagonalCartan R n).toSubmodule ⊔ (strictUpperTriangular R n).toSubmodule := by
  refine le_antisymm (fun A hA => ?_) (sup_le ?_ ?_)
  · rw [Submodule.mem_sup]
    exact ⟨diagonal A.diag, diagonal_mem_diagonalCartan _, A - diagonal A.diag,
      sub_diagonal_diag_mem_strictUpperTriangular hA, add_sub_cancel _ _⟩
  · exact diagonalCartan_le_upperTriangular
  · exact strictUpperTriangular_le_upperTriangular

/-- **The sum `𝔟 = 𝔥 ⊕ 𝔫⁺` is direct**: a diagonal matrix with zero diagonal is zero. -/
theorem disjoint_diagonalCartan_strictUpperTriangular :
    Disjoint (diagonalCartan R n).toSubmodule (strictUpperTriangular R n).toSubmodule := by
  rw [Submodule.disjoint_def]
  intro A hd hs
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · simpa using apply_diag_eq_zero_of_mem_strictUpperTriangular hs i
  · simpa using (mem_diagonalCartan_iff.mp hd) i j hij

/-! ### The Borel subalgebra is self-normalizing -/

variable (R n)

/-- **The standard Borel subalgebra of `gl n R` is self-normalizing.** -/
@[simp]
theorem upperTriangular_normalizer_eq_self :
    (upperTriangular R n).normalizer = upperTriangular R n := by
  refine le_antisymm (fun X hX => mem_upperTriangular_iff.mpr fun i j hij => ?_)
    (upperTriangular R n).le_normalizer
  -- if `X` normalizes the upper triangular matrices then `⁅Eⱼⱼ, X⁆` is upper triangular for the
  -- diagonal matrix unit `Eⱼⱼ`, and that bracket has `(i, j)` entry `-X i j` whenever `i ≠ j`
  have hmem := diagonalCartan_le_upperTriangular (single_self_mem_diagonalCartan j (1 : R))
  have h := (LieSubalgebra.mem_normalizer_iff' _ X).mp hX _ hmem
  have hentry : ⁅single j j (1 : R), X⁆ i j = -X i j := by
    rw [lie_apply_of_mem_diagonalCartan (single_self_mem_diagonalCartan j 1)]
    simp [hij.ne]
  rw [mem_upperTriangular_iff] at h
  simpa [hentry] using h i j hij

/-! ### `𝔫⁺` as the span of the raising operators -/

/-- **`𝔫⁺` is spanned by the raising matrix units** `Eᵢⱼ`, `i < j`. -/
theorem strictUpperTriangular_toSubmodule_eq_iSup :
    (strictUpperTriangular R n).toSubmodule
      = ⨆ i : n, ⨆ j : n, ⨆ _ : i < j, R ∙ single i j (1 : R) := by
  refine le_antisymm (fun A hA => ?_) ?_
  · rw [Matrix.matrix_eq_sum_single A]
    refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
    rcases lt_or_ge i j with hij | hij
    · have hsmul : single i j (A i j) = A i j • single i j (1 : R) := by
        rw [Matrix.smul_single, smul_eq_mul, mul_one]
      rw [hsmul]
      refine Submodule.smul_mem _ _ ?_
      have hle : (R ∙ single i j (1 : R))
          ≤ ⨆ i : n, ⨆ j : n, ⨆ _ : i < j, R ∙ single i j (1 : R) :=
        le_iSup_of_le i (le_iSup_of_le j (le_iSup_of_le hij le_rfl))
      exact hle (Submodule.mem_span_singleton_self _)
    · rw [mem_strictUpperTriangular_iff.mp hA i j hij, Matrix.single_zero]
      exact Submodule.zero_mem _
  · refine iSup_le fun i => iSup_le fun j => iSup_le fun hij => ?_
    rw [Submodule.span_le, Set.singleton_subset_iff]
    exact single_mem_strictUpperTriangular hij 1

/-- **`𝔫⁺` is the sum of the positive root spaces.** Over a domain, away from
characteristic two, the root space of `εᵢ - εⱼ` is the line spanned by `Eᵢⱼ`
(`TauCeti.rootSpace_glWeightSub_eq_span`), so
`TauCeti.strictUpperTriangular_toSubmodule_eq_iSup` says exactly that `𝔫⁺` is the sum of the root
spaces of the positive roots `εᵢ - εⱼ`, `i < j`. Both hypotheses are needed: in characteristic two
`εᵢ - εⱼ = εⱼ - εᵢ`, so that root space also contains the lowering operator `Eⱼᵢ`. -/
theorem strictUpperTriangular_toSubmodule_eq_iSup_rootSpace [IsDomain R] (h2 : (2 : R) ≠ 0) :
    (strictUpperTriangular R n).toSubmodule
      = ⨆ i : n, ⨆ j : n, ⨆ _ : i < j,
        (LieAlgebra.rootSpace (diagonalCartan R n) (glWeightSub R n i j)).toSubmodule := by
  rw [strictUpperTriangular_toSubmodule_eq_iSup]
  exact iSup_congr fun i => iSup_congr fun j => iSup_congr fun hij =>
    (rootSpace_glWeightSub_eq_span h2 hij.ne).symm

/-! ### `𝔫⁺` is free on the raising operators -/

/-- **Coordinates on `𝔫⁺`.** A strictly upper triangular matrix is exactly its family of entries
strictly above the diagonal, and those entries are arbitrary.

This is the coordinate system behind the `Module.Free` and `Module.Finite` instances below, and,
as with the coordinates on `sl n R` in `TauCeti/Algebra/Lie/GeneralLinear/Finrank.lean`, it is
private: the two instances are the public content. -/
private def strictUpperTriangularEquivFun :
    strictUpperTriangular R n ≃ₗ[R] ({p : n × n // p.1 < p.2} → R) :=
  (LinearEquiv.ofEq (strictUpperTriangular R n).toSubmodule (strictBlockTriangularSubmodule R id)
    (Submodule.ext fun _ => mem_strictUpperTriangular_iff.trans
      mem_strictBlockTriangularSubmodule.symm)).trans (strictBlockTriangularEquiv R id)

/-- **`𝔫⁺` is a free module**, on the raising matrix units `Eᵢⱼ` with `i < j`: the entries above
the diagonal are free coordinates. -/
instance : Module.Free R (strictUpperTriangular R n) :=
  Module.Free.of_basis (Module.Basis.ofEquivFun (strictUpperTriangularEquivFun R n))

/-- **`𝔫⁺` is a finite module**, the entries above the diagonal being finite in number. -/
instance : Module.Finite R (strictUpperTriangular R n) :=
  Module.Finite.of_basis (Module.Basis.ofEquivFun (strictUpperTriangularEquivFun R n))

/-! ### The opposite nilpotent subalgebra `𝔫⁻` -/

/-- The strictly lower triangular matrices, as a Lie subalgebra of `gl n R = Matrix n n R`: those
vanishing on and above the diagonal.

This is the opposite nilpotent subalgebra `𝔫⁻`; it contains the lowering matrix units `Eᵢⱼ` with
`j < i` (`TauCeti.single_mem_strictLowerTriangular`). It is `TauCeti.strictUpperTriangular R n`
read for the reversed order on the index type, but that order lives on `nᵒᵈ` rather than on `n`, so
it is spelled out here rather than transported. Its role is the triangular decomposition
`gl n R = 𝔫⁻ + 𝔟` of `TauCeti.exists_mem_strictLowerTriangular_add_mem_upperTriangular`: a
submodule of a `gl n R`-module stable under `𝔫⁻` and under the Borel subalgebra is stable under all
of `gl n R`. -/
def strictLowerTriangular : LieSubalgebra R (Matrix n n R) where
  carrier := {A | ∀ i j, i ≤ j → A i j = 0}
  add_mem' hA hB := fun i j hij => by simp [hA i j hij, hB i j hij]
  zero_mem' := fun _ _ _ => rfl
  smul_mem' c _ hA := fun i j hij => by simp [hA i j hij]
  lie_mem' {A B} hA hB := by
    -- a product of strictly lower triangular matrices is strictly lower triangular: the `(i, j)`
    -- entry sums `A i k * B k j` over `k`, and needs `k < i` and `j < k`, so `j < i`
    have key : ∀ C D : Matrix n n R, (∀ i j, i ≤ j → C i j = 0) → (∀ i j, i ≤ j → D i j = 0) →
        ∀ i j, i ≤ j → (C * D) i j = 0 := by
      intro C D hC hD i j hij
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      rcases le_or_gt i k with hk | hk
      · rw [hC i k hk, zero_mul]
      · rw [hD k j (hk.le.trans hij), mul_zero]
    intro i j hij
    rw [LieRing.of_associative_ring_bracket, Matrix.sub_apply, key A B hA hB i j hij,
      key B A hB hA i j hij, sub_zero]

variable {R n}

/-- The entrywise description of `𝔫⁻`. -/
@[simp]
theorem mem_strictLowerTriangular_iff {A : Matrix n n R} :
    A ∈ strictLowerTriangular R n ↔ ∀ i j, i ≤ j → A i j = 0 := Iff.rfl

/-- A lowering matrix unit `Eᵢⱼ`, `j < i`, lies in `𝔫⁻`. -/
theorem single_mem_strictLowerTriangular {i j : n} (hij : j < i) (c : R) :
    single i j c ∈ strictLowerTriangular R n := by
  intro a b hab
  simp only [single_apply, ite_eq_right_iff, and_imp]
  rintro rfl rfl
  exact absurd hab (not_le.mpr hij)

/-- **The triangular decomposition `gl n R = 𝔫⁻ + 𝔟`**: every matrix is the sum of its strictly
lower triangular part and an upper triangular matrix. -/
theorem exists_mem_strictLowerTriangular_add_mem_upperTriangular (A : Matrix n n R) :
    ∃ x ∈ strictLowerTriangular R n, ∃ y ∈ upperTriangular R n, x + y = A := by
  refine ⟨Matrix.of fun i j => if j < i then A i j else 0, fun i j hij => ?_,
    A - Matrix.of fun i j => if j < i then A i j else 0,
    mem_upperTriangular_iff.mpr fun i j hij => ?_, by abel⟩
  · simp only [Matrix.of_apply, ite_eq_right_iff]
    exact fun h => absurd hij (not_le.mpr h)
  · simp [hij]

/-- **A strictly lower triangular `3 × 3` matrix is the combination of `E₁₀`, `E₂₁` and `E₂₀`
with its entries as coefficients**; these three lowering matrix units span `𝔫⁻` for `n = Fin 3`. -/
theorem eq_smul_single_add_smul_single_add_smul_single_of_mem_strictLowerTriangular
    {Λ : Matrix (Fin 3) (Fin 3) R} (hΛ : Λ ∈ strictLowerTriangular R (Fin 3)) :
    Λ = Λ 1 0 • single 1 0 1 + Λ 2 1 • single 2 1 1 + Λ 2 0 • single 2 0 1 := by
  have h := mem_strictLowerTriangular_iff.mp hΛ
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h]

/-! ### The opposite Borel subalgebra -/

variable (R n)

/-- The lower triangular matrices, as a Lie subalgebra of `gl n R = Matrix n n R`. This is the
opposite Borel subalgebra, a complement of the positive nilpotent ideal `𝔫⁺`. -/
def lowerTriangular : LieSubalgebra R (Matrix n n R) :=
  lieSubalgebraOfSubalgebra R (Matrix n n R)
    (blockTriangularSubalgebra R R (OrderDual.toDual : n → nᵒᵈ))

variable {R n}

/-- Membership in the opposite Borel subalgebra is Mathlib's `Matrix.IsLowerTriangular`. -/
@[simp]
theorem mem_lowerTriangular_iff_isLowerTriangular {A : Matrix n n R} :
    A ∈ lowerTriangular R n ↔ A.IsLowerTriangular := Iff.rfl

/-- The entrywise description of the opposite Borel subalgebra. -/
theorem mem_lowerTriangular_iff {A : Matrix n n R} :
    A ∈ lowerTriangular R n ↔ ∀ i j, i < j → A i j = 0 :=
  ⟨fun h _ _ hij => h hij, fun h _ _ hij => h _ _ hij⟩

/-- `𝔫⁻` is contained in the opposite Borel subalgebra. -/
theorem strictLowerTriangular_le_lowerTriangular :
    strictLowerTriangular R n ≤ lowerTriangular R n :=
  fun _ hA => mem_lowerTriangular_iff.mpr fun _ _ hij => hA _ _ hij.le

/-- The diagonal Cartan subalgebra is contained in the opposite Borel subalgebra. -/
theorem diagonalCartan_le_lowerTriangular : diagonalCartan R n ≤ lowerTriangular R n :=
  fun _ hA => mem_lowerTriangular_iff.mpr fun i j hij => mem_diagonalCartan_iff.mp hA i j hij.ne

/-- **`𝔫⁺` and the opposite Borel subalgebra are complementary.** -/
theorem isCompl_strictUpperTriangular_lowerTriangular :
    IsCompl (strictUpperTriangular R n).toSubmodule (lowerTriangular R n).toSubmodule := by
  refine ⟨Submodule.disjoint_def.mpr fun A hA hA' => Matrix.ext fun i j => ?_,
    codisjoint_iff.mpr (top_le_iff.mp fun A _ => Submodule.mem_sup.mpr ?_)⟩
  · rcases le_or_gt j i with h | h
    · exact hA i j h
    · exact hA' h
  · refine ⟨.of fun i j => if i < j then A i j else 0, fun i j hij => by simp [hij],
      A - .of fun i j => if i < j then A i j else 0, mem_lowerTriangular_iff.mpr fun i j hij => ?_,
      add_sub_cancel _ _⟩
    simp [hij]

variable (R n) in
/-- The diagonal part of a lower triangular matrix, as a homomorphism of Lie algebras from the
opposite Borel subalgebra to `R^n`. -/
def lowerTriangularDiag : lowerTriangular R n →ₗ⁅R⁆ n → R where
  toFun A := (A : Matrix n n R).diag
  map_add' _ _ := by simp
  map_smul' _ _ := by simp
  map_lie' {A B} := by
    have hA := mem_lowerTriangular_iff_isLowerTriangular.mp A.property
    have hB := mem_lowerTriangular_iff_isLowerTriangular.mp B.property
    rw [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket, diag_sub, hA.diag_mul hB,
      hB.diag_mul hA, LieRing.of_associative_ring_bracket]

@[simp]
theorem lowerTriangularDiag_apply (A : lowerTriangular R n) :
    lowerTriangularDiag R n A = (A : Matrix n n R).diag :=
  (rfl)

/-- The matrix unit `Eᵢⱼ` is an eigenvector of lower triangular matrices, up to other entries: the
`(i, j)` entry of `⁅A, ⁅B, c Eᵢⱼ⁆⁆` is `(Aᵢᵢ - Aⱼⱼ) (Bᵢᵢ - Bⱼⱼ) c`. -/
theorem lie_lie_single_apply_of_mem_lowerTriangular {A B : Matrix n n R}
    (hA : A ∈ lowerTriangular R n) (hB : B ∈ lowerTriangular R n) (i j : n) (c : R) :
    ⁅A, ⁅B, single i j c⁆⁆ i j = (A i i - A j j) * (B i i - B j j) * c := by
  have hmid (C D : Matrix n n R) : (C * single i j c * D) i j = C i i * c * D j j := by
    rw [Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single i (by simp +contextual) (by simp)]
    simp [mul_assoc]
  have h1 := congrFun (IsLowerTriangular.diag_mul hA hB) i
  have h2 := congrFun (IsLowerTriangular.diag_mul hB hA) j
  simp only [Matrix.diag_apply, Pi.mul_apply] at h1 h2
  simp only [LieRing.of_associative_ring_bracket, mul_sub, sub_mul, Matrix.sub_apply,
    ← Matrix.mul_assoc, hmid, mul_single_apply_same, h1]
  rw [Matrix.mul_assoc, single_mul_apply_same, h2]
  ring

/-- **The trace form of the opposite Borel subalgebra on the quotient of `gl n R` by it** is
`∑_{i < j} (xᵢᵢ - xⱼⱼ) (yᵢᵢ - yⱼⱼ)`. It is stated for a Lie algebra `L` identified with `gl n R`,
such as the Lie algebra of the group `GLₙ`, and the subalgebra `𝔭` of `L` corresponding to the lower
triangular matrices. -/
theorem traceForm_quotient_eq_sum_of_mem_iff_mem_lowerTriangular {L : Type*} [LieRing L]
    [LieAlgebra R L] (e : L ≃ₗ⁅R⁆ Matrix n n R) {𝔭 : LieSubalgebra R L}
    (h𝔭 : ∀ x, x ∈ 𝔭 ↔ e x ∈ lowerTriangular R n) (x y : 𝔭) :
    LieModule.traceForm R 𝔭 (L ⧸ 𝔭.toLieSubmodule) x y =
      ∑ i : {p : n × n // p.1 < p.2}, (e x i.val.1 i.val.1 - e x i.val.2 i.val.2) *
        (e y i.val.1 i.val.1 - e y i.val.2 i.val.2) := by
  -- the entries above the diagonal are coordinates on the quotient
  let f : L →ₗ[R] {p : n × n // p.1 < p.2} → R := LinearMap.pi fun i =>
    Matrix.entryLinearMap R R i.val.1 i.val.2 ∘ₗ e.toLinearEquiv.toLinearMap
  have hf (v : L) (i) : f v i = e v i.val.1 i.val.2 := by simp [f]
  have hker : LinearMap.ker f = 𝔭.toSubmodule := by
    ext v
    rw [LieSubalgebra.mem_toSubmodule, h𝔭, mem_lowerTriangular_iff, LinearMap.mem_ker, funext_iff]
    exact ⟨fun h i j hij => (hf v ⟨(i, j), hij⟩).symm.trans (h _),
      fun h i => (hf v i).trans (h _ _ i.property)⟩
  have hsingle (i) : f (e.symm (single i.val.1 i.val.2 1)) = Pi.single i 1 := by
    ext k
    rw [hf, LieEquiv.apply_symm_apply, Matrix.single_apply, Pi.single_apply]
    exact if_congr ⟨fun h => Subtype.ext (Prod.ext h.1.symm h.2.symm), by rintro rfl; simp⟩ rfl rfl
  have hsurj : Function.Surjective f := fun u =>
    ⟨e.symm (.of fun i j => if h : i < j then u ⟨(i, j), h⟩ else 0), funext fun i => by
      rw [hf, LieEquiv.apply_symm_apply, Matrix.of_apply, dite_eq_left i.property]⟩
  let q : (L ⧸ 𝔭.toLieSubmodule) ≃ₗ[R] {p : n × n // p.1 < p.2} → R :=
    .ofBijective (𝔭.toSubmodule.liftQ f hker.ge)
      ⟨LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ hker.le),
        fun u => (hsurj u).imp' _ fun v hv => (Submodule.liftQ_apply _ _ v).trans hv⟩
  have hq (v : L) : q (LieSubmodule.Quotient.mk' 𝔭.toLieSubmodule v) = f v :=
    𝔭.toSubmodule.liftQ_apply f (h := hker.ge) v
  have hqs (i) : Module.Basis.ofEquivFun q i =
      LieSubmodule.Quotient.mk' 𝔭.toLieSubmodule (e.symm (single i.val.1 i.val.2 1)) :=
    q.injective <| by rw [Module.Basis.coe_ofEquivFun, LinearEquiv.apply_symm_apply, hq, hsingle]
  rw [LieModule.traceForm_apply_apply,
    LinearMap.trace_eq_matrix_trace R (Module.Basis.ofEquivFun q), Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, hqs, Module.Basis.ofEquivFun_repr_apply,
    LinearMap.comp_apply, LieModule.toEnd_apply_apply, LieModule.toEnd_apply_apply,
    ← LieModuleHom.map_lie, ← LieModuleHom.map_lie, hq, hf, LieSubalgebra.coe_bracket_of_module,
    LieSubalgebra.coe_bracket_of_module, LieEquiv.map_lie, LieEquiv.map_lie,
    LieEquiv.apply_symm_apply, lie_lie_single_apply_of_mem_lowerTriangular
      ((h𝔭 _).mp x.property) ((h𝔭 _).mp y.property), mul_one]

/-! ### Nilpotence and solvability -/

/-- Over every commutative ring, the strictly upper triangular matrix Lie algebra is
nilpotent. This includes empty matrix index types. -/
instance isNilpotent_strictUpperTriangular :
    LieRing.IsNilpotent (strictUpperTriangular R n) := by
  let e := (Fintype.orderIsoFinOfCardEq n rfl).symm
  -- The k-th filtration term vanishes at distances at most k above the diagonal.
  let F (k : ℕ) : Submodule R (strictUpperTriangular R n) :=
    { carrier := {A | ∀ i j, (e j : ℕ) < (e i : ℕ) + k + 1 → (A : Matrix n n R) i j = 0}
      zero_mem' := by intro i j _; rfl
      add_mem' := by intro A B hA hB i j hij; simp [hA i j hij, hB i j hij]
      smul_mem' := by intro c A hA i j hij; simp [hA i j hij] }
  have hbracket (k) (A B : strictUpperTriangular R n) (hB : B ∈ F k) :
      ⁅A, B⁆ ∈ F (k + 1) := by
    intro i j hij
    -- Unpack the subtype bracket to compute its two matrix products entrywise.
    change ((A : Matrix n n R) * B - (B : Matrix n n R) * A) i j = 0
    rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
    have hAB : ∑ l, (A : Matrix n n R) i l * (B : Matrix n n R) l j = 0 := by
      refine Finset.sum_eq_zero fun l _ => ?_
      by_cases hil : i < l
      · have hil' : (e i : ℕ) < (e l : ℕ) := e.lt_iff_lt.mpr hil
        rw [hB l j (by omega), mul_zero]
      · rw [mem_strictUpperTriangular_iff.mp A.property i l (not_lt.mp hil), zero_mul]
    have hBA : ∑ l, (B : Matrix n n R) i l * (A : Matrix n n R) l j = 0 := by
      refine Finset.sum_eq_zero fun l _ => ?_
      by_cases hlj : l < j
      · have hlj' : (e l : ℕ) < (e j : ℕ) := e.lt_iff_lt.mpr hlj
        rw [hB i l (by omega), zero_mul]
      · rw [mem_strictUpperTriangular_iff.mp A.property l j (not_lt.mp hlj), mul_zero]
    rw [hAB, hBA, sub_zero]
  -- The lower central series lies in this filtration by induction on brackets.
  have hseries (k) :
      (LieModule.lowerCentralSeries R (strictUpperTriangular R n)
        (strictUpperTriangular R n) k).toSubmodule ≤ F k := by
    induction k with
    | zero =>
      intro A _ i j hij
      apply mem_strictUpperTriangular_iff.mp A.property
      apply e.le_iff_le.mp
      -- Fin comparison is definitionally comparison of the underlying natural numbers.
      change (e j : ℕ) ≤ (e i : ℕ)
      omega
    | succ k ih =>
      rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lieIdeal_oper_eq_linear_span]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨A, B, rfl⟩
      exact hbracket k A B (ih B.property)
  -- At the number of indices every entry vanishes, including for an empty index type.
  apply LieModule.IsNilpotent.mk (R := R)
    (L := strictUpperTriangular R n) (M := strictUpperTriangular R n) (k := Fintype.card n)
  apply le_bot_iff.mp
  intro A hA
  rw [LieSubmodule.mem_bot]
  apply Subtype.ext
  ext i j
  exact hseries _ hA i j (by have := (e j).isLt; omega)

/-- Over every commutative ring, the upper triangular matrix Lie algebra is solvable.
Its first derived ideal is contained in the strictly upper triangular matrices. -/
instance isSolvable_upperTriangular :
    LieAlgebra.IsSolvable (upperTriangular R n) := by
  let I := strictUpperTriangularIdeal R n
  -- The ideal inside the upper triangle and the strict-upper subalgebra have the same matrices;
  -- the nested subtype inclusion below preserves all operations by construction.
  let f : I →ₗ⁅R⁆ strictUpperTriangular R n :=
    { toFun := fun x ↦ ⟨x.val.val, x.property⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      map_lie' := by intros; rfl }
  have hf : Function.Injective f := fun x y h ↦
    Subtype.ext (Subtype.ext
      (congrArg (fun z : strictUpperTriangular R n ↦ (z : Matrix n n R)) h))
  have : LieAlgebra.IsSolvable I := hf.lieAlgebra_isSolvable
  have hlie : ⁅(⊤ : LieIdeal R (upperTriangular R n)), ⊤⁆ ≤ I := by
    apply (LieSubmodule.lie_le_iff _ _ _).mpr
    intro x _ y _
    exact lie_mem_strictUpperTriangular x.property y.property
  obtain ⟨k, hk⟩ := LieAlgebra.IsSolvable.solvable R I
  have hk' := (LieIdeal.derivedSeries_eq_bot_iff I k).mp hk
  apply LieAlgebra.IsSolvable.mk (R := R) (k := k + 1)
  apply le_bot_iff.mp
  rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_add]
  exact (LieAlgebra.derivedSeriesOfIdeal_mono hlie k).trans hk'.le

end TauCeti
