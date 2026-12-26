/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Character
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Lie.Semisimple.Basic
public import TauCeti.Algebra.Lie.Matrix.Single

/-!
# The centre and the derived ideal of `gl n R`

The general linear Lie algebra `gl n R` is `Matrix n n R` with the commutator bracket. It is the
basic *reductive* — as opposed to semisimple — example: it splits as its centre plus its derived
ideal as soon as `Fintype.card n` is invertible in `R`. This file identifies both pieces.

The centre of `gl n R` is the scalar matrices, for any commutative ring `R` and any finite index
type. The derived ideal `⁅gl n R, gl n R⁆` is the trace-zero ideal `sl n R`, again over any
commutative ring and any finite index type: one inclusion is the vanishing of the trace of a
commutator, and the other writes a trace-zero matrix as a combination of the commutators
`Eᵢⱼ = ⁅Eᵢᵢ, Eᵢⱼ⁆` (for `i ≠ j`) and `Eᵢᵢ - Eⱼⱼ = ⁅Eᵢⱼ, Eⱼᵢ⁆`.

The two pieces are complementary whenever the size of the matrices is invertible in `R`: the
intersection is cut out by `Fintype.card n * r = 0`, and the projection onto the centre divides the
trace by `Fintype.card n`. Under that hypothesis `gl n R` is the direct sum of its centre and its
derived ideal, which is the linear half of the reductivity criterion `radical = center`. Only this
sufficiency is proved here; the hypothesis is not necessary in general, since for an empty index
type `gl n R` is the zero Lie algebra and the decomposition is vacuous. It cannot simply be dropped
either: over `ZMod p` the identity matrix of `gl p (ZMod p)` has trace zero, so there the centre
sits *inside* the derived ideal and the two are not complementary.

## Main definitions

* `TauCeti.slIdeal R n`: the trace-zero matrices, as a `LieIdeal R (Matrix n n R)`. Mathlib's
  `LieAlgebra.SpecialLinear.sl n R` is the same subspace packaged only as a Lie subalgebra, and
  `TauCeti.slIdeal_toLieSubalgebra_eq_sl` identifies the two.
* `TauCeti.traceLieCharacter R n`: the trace `gl n R → R`, as a Lie algebra homomorphism; its
  kernel is `TauCeti.slIdeal R n` (`TauCeti.ker_traceLieCharacter`).
* `TauCeti.glTraceTwistHom`: the trace twist `X ↦ f X + c · tr(X) · 1` of a representation
  `f : gl n → A` in an associative algebra.
* `TauCeti.slProjection`: the projection of `gl n R` onto `sl n R` along the scalar matrices, a
  morphism of Lie algebras, when `Fintype.card n` is invertible in `R`.

## Main results

* `TauCeti.mem_of_trace_eq_zero_of_single_mem`: a submodule of `gl n R` containing the off-diagonal
  matrix units and the differences of the diagonal ones contains every trace-zero matrix. This is
  the spanning core shared by the derived-ideal computation below and by the ideal-generation
  argument of `TauCeti/Algebra/Lie/GeneralLinear/Radical.lean`.
* `LinearMap.surjective_of_single_mem_range`: a linear map into `sl n R` is surjective
  if it hits the same generators.
* `TauCeti.mem_center_matrix_iff`: an element of `gl n R` is central exactly when it is a scalar
  matrix; `TauCeti.one_mem_center_matrix` records that the identity is central,
  `TauCeti.center_matrix_toSubmodule_eq_span_one` records the centre as the span of `1`, and
  `TauCeti.center_matrix_eq_top` records that `gl n R` is abelian when `n` has at most one element.
* `TauCeti.derivedSeries_one_eq_slIdeal`: the derived ideal of `gl n R` is `TauCeti.slIdeal R n`, so
  by `TauCeti.mem_slIdeal_iff` it consists of the trace-zero matrices, and
  `TauCeti.derivedSeries_one_toLieSubalgebra_eq_sl` reads this as `LieAlgebra.SpecialLinear.sl n R`.
* `LieAlgebra.SpecialLinear.mem_sl_iff`: membership in `LieAlgebra.SpecialLinear.sl n R` is the
  vanishing of the trace.
* `TauCeti.isCompl_center_derivedSeries_one_matrix`: when `Fintype.card n` is invertible in `R`,
  the centre and the derived ideal are complementary submodules of `gl n R`.
* `TauCeti.exists_sl_add_smul_one_eq`: every matrix is a trace-zero matrix plus a scalar matrix
  when the cardinality is a unit, with the empty case included.
* `TauCeti.derivedSeries_one_matrix_ne_top`: for nonempty `n` over a nontrivial `R`, `gl n R` is
  not perfect.
* `TauCeti.not_hasTrivialRadical_matrix`: for nonempty `n` over a nontrivial `R`, `gl n R` is not
  semisimple, since its centre is then a nonzero abelian ideal (`TauCeti.center_matrix_ne_bot`).

## Implementation notes

Every result about `gl n R` is stated over an arbitrary commutative ring `R`; no field,
characteristic, or algebraic closure hypothesis is used. The bundled complement carries
invertibility of `Fintype.card n` as an `Invertible` hypothesis, while its elementwise consequence
asks only that the cardinality be a unit when the index type is nonempty. The spanning theorem
for trace-zero matrices needs only a ring, and their decomposition into matrix units needs only an
additive commutative group, no multiplication at all. The matrix-unit commutator identities
used here are supplied by `TauCeti.Algebra.Lie.Matrix.Single` over an arbitrary ring.

Mathlib does not register `LieRing.ofAssociativeRing` as a global instance, so, as in
`Mathlib/Algebra/Lie/Matrix.lean`, it is a local instance here.

## References

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, Springer GTM 9 (1972),
  Section 1.2 (the classical linear Lie algebras).
-/

public section

namespace TauCeti

open Matrix LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type*} {n : Type*} [DecidableEq n] [Fintype n]

/-! ### Trace-zero matrices as sums of matrix units -/

section AddCommGroup

variable [AddCommGroup R]

/-- **A trace-zero matrix as a sum of commutator-shaped matrix units.** Every matrix is the sum of
its matrix units `Eₚq (Aₚq)`; subtracting `E₀₀ (Aₚₚ)` from each diagonal one changes the total by
`E₀₀ (trace A)`, so for a trace-zero `A` the corrected sum is still `A`.

The correction is what puts each summand in commutator form: the membership helper below exhibits
an explicit bracket for every one of them. Only the additive structure of `R` is involved here. -/
private lemma eq_sum_sum_ite_single_sub_of_trace_eq_zero (i₀ : n) {A : Matrix n n R}
    (hA : A.trace = 0) :
    A = ∑ p : n, ∑ q : n,
      (if p = q then single p p (A p q) - single i₀ i₀ (A p q) else single p q (A p q)) := by
  have hsplit : ∀ p q : n,
      (if p = q then single p p (A p q) - single i₀ i₀ (A p q) else single p q (A p q))
        = single p q (A p q) - (if p = q then single i₀ i₀ (A p q) else 0) := fun p q => by
    by_cases hpq : p = q <;> simp [hpq]
  have hrow : ∀ p : n, (∑ q : n, if p = q then single i₀ i₀ (A p q) else (0 : Matrix n n R))
      = single i₀ i₀ (A p p) := fun p => by simp
  have hsingle_sum : ∀ f : n → R, ∑ p : n, single i₀ i₀ (f p) = single i₀ i₀ (∑ p : n, f p) :=
    fun f => (map_sum (Matrix.singleAddMonoidHom i₀ i₀) f Finset.univ).symm
  have hcorr : ∑ p : n, ∑ q : n, (if p = q then single i₀ i₀ (A p q) else 0)
      = single i₀ i₀ A.trace := by
    rw [Finset.sum_congr rfl fun p _ => hrow p, hsingle_sum]
    -- `Matrix.trace` is by definition the sum of the diagonal entries.
    rfl
  rw [Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => hsplit p q]
  simp only [Finset.sum_sub_distrib, hcorr, hA, Matrix.single_zero, sub_zero]
  exact Matrix.matrix_eq_sum_single A

end AddCommGroup

section Ring

variable [Ring R]

/-- **Trace-zero matrices are generated by the off-diagonal matrix units and the differences of the
diagonal ones.** A submodule of `gl n R` containing every `Eₚq c` with `p ≠ q` and every
`Eₚₚ c - E_qq c` contains every trace-zero matrix.

This is the spanning fact behind both halves of the reductive structure of `gl n R`: the derived
ideal is `sl n R` because each of those generators is a commutator
(`TauCeti.derivedSeries_one_eq_slIdeal`), and a Lie ideal containing a non-central element contains
all of them, hence all of `sl n R`. -/
theorem mem_of_trace_eq_zero_of_single_mem {N : Submodule R (Matrix n n R)}
    (hoff : ∀ {p q : n}, p ≠ q → ∀ c : R, single p q c ∈ N)
    (hdiag : ∀ (p q : n) (c : R), single p p c - single q q c ∈ N)
    {A : Matrix n n R} (hA : A.trace = 0) : A ∈ N := by
  classical
  -- With no indices at all the only matrix is `0`, which lies in every submodule.
  rcases isEmpty_or_nonempty n with hn | hne
  · have := hn
    rw [Subsingleton.elim A 0]
    exact zero_mem _
  obtain ⟨i₀⟩ := hne
  rw [eq_sum_sum_ite_single_sub_of_trace_eq_zero i₀ hA]
  refine Submodule.sum_mem _ fun p _ => Submodule.sum_mem _ fun q _ => ?_
  by_cases hpq : p = q
  · subst hpq
    simpa using hdiag p i₀ (A p p)
  · simpa [hpq] using hoff hpq (A p q)

end Ring

variable [CommRing R]

/-! ### The centre of `gl n R` -/

/-- The centre of `gl n R` is the scalar matrices. The Lie centre and the ring centre agree here,
since a commutator vanishes exactly when the two factors commute.

This is deliberately not a `simp` lemma: `simp` rewrites the left-hand side with
`LieModule.mem_maxTrivSubmodule` to `∀ X, ⁅X, A⁆ = 0`, so tagging it `@[simp]` violates `simpNF`. -/
theorem mem_center_matrix_iff {A : Matrix n n R} :
    A ∈ LieAlgebra.center R (Matrix n n R) ↔ ∃ r : R, A = r • (1 : Matrix n n R) := by
  have key : (∀ B : Matrix n n R, ⁅B, A⁆ = 0) ↔ A ∈ Set.center (Matrix n n R) := by
    rw [Semigroup.mem_center_iff]
    exact forall_congr' fun B => by rw [LieRing.of_associative_ring_bracket, sub_eq_zero]
  rw [LieAlgebra.center, LieModule.mem_maxTrivSubmodule, key, Matrix.center_eq_range]
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨r, by rw [Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]⟩
  · rintro ⟨r, rfl⟩
    exact ⟨r, by rw [Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]⟩

/-- With at most one index, every matrix is central. -/
@[simp]
theorem center_matrix_eq_top [Subsingleton n] : LieAlgebra.center R (Matrix n n R) = ⊤ := by
  refine eq_top_iff.mpr fun x _ ↦ ?_
  rw [LieModule.mem_maxTrivSubmodule]
  intro y
  ext i j
  have hi : ∀ k : n, k = i := fun _ ↦ Subsingleton.elim _ _
  simp [LieRing.of_associative_ring_bracket, Matrix.mul_apply, hi, mul_comm]

variable (R n) in
/-- The identity matrix is central in `gl n R`. -/
theorem one_mem_center_matrix :
    (1 : Matrix n n R) ∈ LieAlgebra.center R (Matrix n n R) :=
  mem_center_matrix_iff.mpr ⟨1, (one_smul R _).symm⟩

variable (R n) in
/-- The centre of `gl n R` is the `R`-span of the identity matrix. -/
theorem center_matrix_toSubmodule_eq_span_one :
    (LieAlgebra.center R (Matrix n n R)).toSubmodule = R ∙ (1 : Matrix n n R) := by
  ext A
  rw [LieSubmodule.mem_toSubmodule, mem_center_matrix_iff, Submodule.mem_span_singleton]
  exact exists_congr fun r => eq_comm

/-! ### The special linear ideal -/

variable (R n) in
/-- The trace-zero matrices, as a Lie ideal of `gl n R`.

Mathlib's `LieAlgebra.SpecialLinear.sl n R` is the same subspace, packaged only as a Lie
subalgebra; `TauCeti.slIdeal_toLieSubalgebra_eq_sl` identifies the two. The ideal packaging is what
the derived series of `gl n R` lives in. -/
def slIdeal : LieIdeal R (Matrix n n R) where
  carrier := {A | A.trace = 0}
  add_mem' hA hB := by simp_all
  zero_mem' := by simp
  smul_mem' c _ hA := by simp_all
  lie_mem {X A} _ := matrix_trace_commutator_zero n R X A

@[simp]
theorem mem_slIdeal_iff {A : Matrix n n R} : A ∈ slIdeal R n ↔ A.trace = 0 := Iff.rfl

variable (R n) in
/-- The special linear ideal of `gl n R` is Mathlib's special linear subalgebra. -/
theorem slIdeal_toLieSubalgebra_eq_sl :
    (slIdeal R n : LieSubalgebra R (Matrix n n R)) = LieAlgebra.SpecialLinear.sl n R :=
  SetLike.ext fun _ => (mem_slIdeal_iff (R := R) (n := n)).trans
    (LinearMap.mem_ker (f := Matrix.traceLinearMap n R R)).symm

/-- Membership in Mathlib's special linear Lie algebra `sl n R` is the vanishing of the trace. -/
@[simp]
theorem _root_.LieAlgebra.SpecialLinear.mem_sl_iff {A : Matrix n n R} :
    A ∈ LieAlgebra.SpecialLinear.sl n R ↔ A.trace = 0 := by
  rw [← slIdeal_toLieSubalgebra_eq_sl R n]
  exact mem_slIdeal_iff

variable (R n) in
/-- The trace `gl n R → R`, a Lie algebra homomorphism since the trace of a commutator vanishes.
Its kernel is the special linear ideal `TauCeti.slIdeal R n`. -/
def traceLieCharacter : LieAlgebra.LieCharacter R (Matrix n n R) where
  toLinearMap := Matrix.traceLinearMap n R R
  map_lie' {X Y} := by simpa [Ring.lie_def, mul_comm] using matrix_trace_commutator_zero n R X Y

@[simp]
theorem traceLieCharacter_apply (X : Matrix n n R) : traceLieCharacter R n X = X.trace :=
  (rfl)

variable (R n) in
/-- The kernel of the trace character of `gl n R` is the special linear ideal. -/
theorem ker_traceLieCharacter : (traceLieCharacter R n).ker = slIdeal R n := by
  ext A
  rw [LieHom.mem_ker, traceLieCharacter_apply, mem_slIdeal_iff]

/-- A linear map into the special linear Lie algebra is surjective if it hits every
off-diagonal matrix unit and every difference of two diagonal matrix units. -/
theorem _root_.LinearMap.surjective_of_single_mem_range {M : Type*} [AddCommGroup M] [Module R M]
    (f : M →ₗ[R] LieAlgebra.SpecialLinear.sl n R)
    (off : ∀ (i j : n) (hij : i ≠ j),
      LieAlgebra.SpecialLinear.single i j hij 1 ∈ LinearMap.range f)
    (diag : ∀ i j : n, i ≠ j →
      LieAlgebra.SpecialLinear.singleSubSingle i j 1 ∈ LinearMap.range f) :
    Function.Surjective f := by
  intro X
  let N := LinearMap.range ((LieAlgebra.SpecialLinear.sl n R).toSubmodule.subtype.comp f)
  have hx : X.val ∈ N := by
    apply mem_of_trace_eq_zero_of_single_mem (N := N)
    · intro i j hij c
      obtain ⟨t, ht⟩ := LinearMap.mem_range.mp (off i j hij)
      refine LinearMap.mem_range.mpr ⟨c • t, ?_⟩
      simp only [LinearMap.comp_apply, map_smul, ht, Submodule.subtype_apply,
        LieAlgebra.SpecialLinear.val_single, Matrix.smul_single, smul_eq_mul,
        mul_one]
    · intro i j c
      by_cases h : i = j
      · subst j
        simpa only [sub_self] using N.zero_mem
      · obtain ⟨t, ht⟩ := LinearMap.mem_range.mp (diag i j h)
        refine LinearMap.mem_range.mpr ⟨c • t, ?_⟩
        simp only [LinearMap.comp_apply, map_smul, ht, Submodule.subtype_apply,
          LieAlgebra.SpecialLinear.val_singleSubSingle, smul_sub, Matrix.smul_single, smul_eq_mul,
          mul_one]
    · exact LieAlgebra.SpecialLinear.mem_sl_iff.mp X.property
  obtain ⟨t, ht⟩ := LinearMap.mem_range.mp hx
  refine ⟨t, Subtype.ext ?_⟩
  simpa only [LinearMap.comp_apply, Submodule.subtype_apply] using ht

/-! ### The derived ideal of `gl n R` -/

variable (R n) in
/-- The derived ideal of `gl n R` is the special linear ideal: `⁅gl n R, gl n R⁆ = sl n R`.

One inclusion is the vanishing of the trace of a commutator. For the other, a trace-zero matrix is
the sum of its off-diagonal matrix units `Eᵢⱼ (Aᵢⱼ)`, commutators by
`Matrix.lie_single_self_single_of_ne`, and of the differences `Eᵢᵢ (Aᵢᵢ) - E₀₀ (Aᵢᵢ)`, commutators
by `Matrix.lie_single_single_eq_sub`; the discrepancy between the two sums is `E₀₀ (trace A)`,
which vanishes. For an empty index type both sides are the zero ideal. -/
theorem derivedSeries_one_eq_slIdeal :
    derivedSeries R (Matrix n n R) 1 = slIdeal R n := by
  refine le_antisymm ?_ fun A hA => ?_
  · have hspan : Submodule.span R {⁅X, Y⁆ | (X : Matrix n n R) (Y : Matrix n n R)}
        ≤ (slIdeal R n : Submodule R (Matrix n n R)) := by
      rw [Submodule.span_le]
      rintro - ⟨X, Y, rfl⟩
      exact mem_slIdeal_iff.mpr (matrix_trace_commutator_zero n R X Y)
    rw [← coe_derivedSeries_one_eq] at hspan
    exact hspan
  have hlie (X Y : Matrix n n R) : ⁅X, Y⁆ ∈ derivedSeries R (Matrix n n R) 1 :=
    LieSubmodule.lie_mem_lie (LieSubmodule.mem_top X) (LieSubmodule.mem_top Y)
  rw [← LieSubmodule.mem_toSubmodule]
  refine mem_of_trace_eq_zero_of_single_mem ?_ ?_ (mem_slIdeal_iff.mp hA)
  · intro p q hpq c
    rw [LieSubmodule.mem_toSubmodule, ← Matrix.lie_single_self_single_of_ne hpq c]
    exact hlie _ _
  · intro p q c
    rw [LieSubmodule.mem_toSubmodule, ← Matrix.lie_single_single_eq_sub p q c]
    exact hlie _ _

variable (R n) in
/-- The derived ideal of `gl n R` is Mathlib's special linear Lie algebra `sl n R`. -/
theorem derivedSeries_one_toLieSubalgebra_eq_sl :
    (derivedSeries R (Matrix n n R) 1 : LieSubalgebra R (Matrix n n R))
      = LieAlgebra.SpecialLinear.sl n R := by
  rw [derivedSeries_one_eq_slIdeal R n, slIdeal_toLieSubalgebra_eq_sl R n]

/-! ### `gl n R` is the direct sum of its centre and its derived ideal -/

variable (R n) in
/-- When the size of the matrices is invertible in `R`, the centre and the derived ideal of
`gl n R` are complementary: `gl n R = R·1 ⊕ sl n R`. This is the linear half of the reductivity
criterion `radical = center`, made concrete for `gl n R`.

The invertibility hypothesis cannot simply be dropped: in `gl p (ZMod p)` the identity matrix has
trace `0`, so there the centre is contained in the derived ideal and the two are not complementary.
It is not necessary either, since for an empty index type `gl n R` is the zero Lie algebra. -/
theorem isCompl_center_derivedSeries_one_matrix [Invertible (Fintype.card n : R)] :
    IsCompl (LieAlgebra.center R (Matrix n n R)).toSubmodule
      (derivedSeries R (Matrix n n R) 1).toSubmodule := by
  constructor
  · rw [Submodule.disjoint_def]
    intro A hA hA'
    obtain ⟨r, rfl⟩ := mem_center_matrix_iff.mp hA
    rw [derivedSeries_one_eq_slIdeal R n, LieSubmodule.mem_toSubmodule, mem_slIdeal_iff] at hA'
    have hr : (Fintype.card n : R) * r = 0 := by
      simpa [Matrix.trace_smul, Matrix.trace_one, mul_comm] using hA'
    have hr0 : r = 0 := by
      simpa [← mul_assoc, invOf_mul_self] using congrArg (⅟(Fintype.card n : R) * ·) hr
    rw [hr0, zero_smul]
  · rw [codisjoint_iff_le_sup]
    intro A _
    set r : R := ⅟(Fintype.card n : R) * A.trace with hr
    refine Submodule.mem_sup.mpr ⟨r • (1 : Matrix n n R), mem_center_matrix_iff.mpr ⟨r, rfl⟩,
      A - r • (1 : Matrix n n R), ?_, by abel⟩
    have htr : (r • (1 : Matrix n n R)).trace = A.trace := by
      rw [Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, hr, mul_assoc, mul_comm A.trace,
        ← mul_assoc, invOf_mul_self, one_mul]
    rw [derivedSeries_one_eq_slIdeal R n, LieSubmodule.mem_toSubmodule, mem_slIdeal_iff,
      Matrix.trace_sub, htr, sub_self]

/-- Every square matrix is the sum of a trace-zero matrix and a scalar matrix, as soon as the rank
is a unit in `R`. This is the elementwise form of
`TauCeti.isCompl_center_derivedSeries_one_matrix`; the separate rank-zero branch is why the
hypothesis is an implication rather than a global invertibility assumption. -/
theorem exists_sl_add_smul_one_eq
    (hn : Nonempty n → IsUnit (Fintype.card n : R)) (A : Matrix n n R) :
    ∃ (X : LieAlgebra.SpecialLinear.sl n R) (r : R), (X : Matrix n n R) + r • 1 = A := by
  cases isEmpty_or_nonempty n with
  | inl h =>
      let _ := h
      exact ⟨0, 0, Subsingleton.elim _ _⟩
  | inr h =>
      let _ := h
      let _ : Invertible (Fintype.card n : R) := (hn h).invertible
      obtain ⟨Z, X, hZ, hX, hZX⟩ := Submodule.codisjoint_iff_exists_add_eq.mp
        (isCompl_center_derivedSeries_one_matrix R n).codisjoint A
      obtain ⟨r, rfl⟩ := mem_center_matrix_iff.mp hZ
      have hXsl : X ∈ LieAlgebra.SpecialLinear.sl n R := by
        rw [← derivedSeries_one_toLieSubalgebra_eq_sl R n]
        exact hX
      exact ⟨⟨X, hXsl⟩, r, (add_comm X (r • 1)).trans hZX⟩

/-- **The trace twist of a representation** `f : gl n → A` in an associative algebra by a scalar
`c`: the map `X ↦ f X + c · tr(X) · 1`. It is again a Lie algebra homomorphism because the trace
kills every commutator and `1` is central. -/
def glTraceTwistHom {A : Type*} [Ring A] [Algebra R A] (f : Matrix n n R →ₗ⁅R⁆ A) (c : R) :
    Matrix n n R →ₗ⁅R⁆ A where
  toFun X := f X + (c * X.trace) • 1
  map_add' X Y := by
    simp only [map_add, trace_add, mul_add, add_smul]
    abel
  map_smul' r X := by
    simp only [map_smul, trace_smul, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul,
      mul_left_comm r c]
  map_lie' {X Y} := by
    rw [LieAlgebra.matrix_trace_commutator_zero, mul_zero, zero_smul, add_zero, LieHom.map_lie]
    simp only [LieRing.of_associative_ring_bracket, add_mul, mul_add, smul_mul_assoc,
      mul_smul_comm, one_mul, mul_one]
    module

@[simp]
theorem glTraceTwistHom_apply {A : Type*} [Ring A] [Algebra R A] (f : Matrix n n R →ₗ⁅R⁆ A)
    (c : R) (X : Matrix n n R) : glTraceTwistHom f c X = f X + (c * X.trace) • 1 :=
  (rfl)

variable (R n) in
/-- The projection `A ↦ A - (tr A / card n) • 1` of `gl n R` onto `sl n R` along the scalar
matrices, for `Fintype.card n` invertible in `R`. It is a morphism of Lie algebras, the trace twist
`TauCeti.glTraceTwistHom` of the identity by `-1 / card n`. -/
def slProjection [Invertible (Fintype.card n : R)] :
    Matrix n n R →ₗ⁅R⁆ LieAlgebra.SpecialLinear.sl n R where
  toLinearMap := (glTraceTwistHom LieHom.id (-⅟(Fintype.card n : R))).toLinearMap.codRestrict
    (LieAlgebra.SpecialLinear.sl n R).toSubmodule fun A ↦ by
      simp [LieAlgebra.SpecialLinear.mem_sl_iff, mul_comm _ A.trace]
  -- the bracket and the map are computed in `Matrix n n R`, by definition of `sl n R`
  map_lie' {A B} := Subtype.ext (LieHom.map_lie (glTraceTwistHom LieHom.id _) A B)

/-- The projection of `A` onto `sl n R` is `A - (tr A / card n) • 1`. -/
@[simp]
theorem coe_slProjection [Invertible (Fintype.card n : R)] (A : Matrix n n R) :
    (slProjection R n A : Matrix n n R) = A - (⅟(Fintype.card n : R) * A.trace) • 1 :=
  -- by definition the projection is the trace twist of the identity, with values in `sl n R`
  (glTraceTwistHom_apply LieHom.id (-⅟(Fintype.card n : R)) A).trans (by simp [sub_eq_add_neg])

/-- The projection onto `sl n R` fixes `sl n R`. -/
@[simp]
theorem slProjection_coe [Invertible (Fintype.card n : R)] (A : LieAlgebra.SpecialLinear.sl n R) :
    slProjection R n A = A := by
  ext : 1
  simp [LieAlgebra.SpecialLinear.mem_sl_iff.1 A.property]

/-- The projection onto `sl n R` kills the identity matrix. -/
@[simp]
theorem slProjection_one [Invertible (Fintype.card n : R)] :
    slProjection R n (1 : Matrix n n R) = 0 := by
  ext : 1
  simp [Matrix.trace_one]

variable (R n) in
/-- `gl n R` is not perfect: for nonempty `n` over a nontrivial ring its derived ideal misses the
diagonal matrix unit `Eᵢᵢ`, whose trace is `1`. -/
theorem derivedSeries_one_matrix_ne_top [Nonempty n] [Nontrivial R] :
    derivedSeries R (Matrix n n R) 1 ≠ ⊤ := by
  obtain ⟨i⟩ := ‹Nonempty n›
  intro h
  have h1 : single i i (1 : R) ∈ slIdeal R n := by
    rw [← derivedSeries_one_eq_slIdeal R n, h]; exact LieSubmodule.mem_top _
  rw [mem_slIdeal_iff, Matrix.trace_single_eq_same] at h1
  exact one_ne_zero h1

/-! ### `gl n R` is not semisimple, for nonempty `n` over a nontrivial ring -/

variable (R n) in
/-- The centre of `gl n R` is nonzero: it contains the identity matrix. -/
theorem center_matrix_ne_bot [Nonempty n] [Nontrivial R] :
    LieAlgebra.center R (Matrix n n R) ≠ ⊥ := by
  intro h
  have h1 : (1 : Matrix n n R) = 0 := by
    rw [← LieSubmodule.mem_bot (R := R) (L := Matrix n n R), ← h]
    exact one_mem_center_matrix R n
  exact one_ne_zero h1

variable (R n) in
/-- For nonempty `n` over a nontrivial ring, `gl n R` is not semisimple: its centre is then a
nonzero abelian ideal, so its radical is nonzero. This is why the highest-weight theory of `gl n R`
cannot be read off Mathlib's `IsKilling` machinery, and has to be developed through the reductive
decomposition instead. -/
theorem not_hasTrivialRadical_matrix [Nonempty n] [Nontrivial R] :
    ¬ LieAlgebra.HasTrivialRadical R (Matrix n n R) := by
  intro h
  let := h
  exact center_matrix_ne_bot R n (LieAlgebra.center_eq_bot R (Matrix n n R))

end TauCeti
