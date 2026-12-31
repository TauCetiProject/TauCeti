/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Complex.Module
public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.LocalAlgebra
public import TauCeti.Data.ZMod.PeriodicLattice.Cube

/-!
# Supported local decompositions on periodic cubic lattices

A `TauCeti.QuantumSpin.LocalDecomposition R D L S` assigns to every labelled periodic cube
`(r, x)` with `1 ≤ r ≤ L` and `x : Fin D → ZMod L` an observable of the local algebra on
`TauCeti.periodicCube D L r x`. All full-volume corner labels at `r = L` are retained. Keeping the
labelled cube supports `(r, x)` records the side scale `r` needed for scale-dependent decay bounds,
truncation cutoffs, and one-site collar padding arguments.

This module develops:

* Constructors (`ofFun`, `single`), additive and module instances pulled back along the injective
  map `toFamily`, and `star` acting termwise by conjugate transpose.
* Termwise Hermitian and skew-Hermitian predicates (`IsHermitian`, `IsSkewHermitian`), their
  equivalences with `IsSelfAdjoint` and `skewAdjoint`, closure lemmas, and complex projections
  (`hermitianPart`, `skewHermitianPart`) built from `selfAdjointPart ℝ` and `skewAdjointPart ℝ`.
* Label filtering (`filter`), region restriction (`restrict`), scale truncation and tail
  (`truncate`, `tail`), and one-site collar padding (`padOneCollar`), with their algebraic laws.
* Local and full-volume operator sums (`toLocalMatrix`, `toMatrix`), with `toMatrix` defined as
  `toLocalMatrix Finset.univ`, their linearity, adjoint, restriction/inclusion agreement
  (`inclusion_toLocalMatrix`), a shared scale-filtered sum lemma (`toLocalMatrix_eq_sum_filter`,
  `toMatrix_eq_sum_filter`), and invariance of `toMatrix` under one-site collar padding below
  cutoff `L - 2`.

## References

* S. Bravyi, M. B. Hastings, and S. Michalakis, *Topological quantum order: stability under local
  perturbations*, [arXiv:1001.0344v1](https://arxiv.org/abs/1001.0344v1), §4.1 (Definition 4.1,
  p. 18, and Lemma 4.3, p. 20).
-/

public section

noncomputable section

open Matrix Complex

namespace TauCeti.QuantumSpin

/-! ### Supported local decompositions -/

/-- A supported local operator decomposition on the periodic cubic lattice `(ℤ / Lℤ)^D`, assigning
to each labelled cube `(r, x)` with `1 ≤ r ≤ L` an observable supported on
`periodicCube D L r x`. Distinct corner labels at `r = L` are retained as separate terms. -/
@[ext]
structure LocalDecomposition (R : Type*) (D L : ℕ) [NeZero L] (S : Type*) where
  /-- The local observable attached to the labelled cube `(r, x)` with `1 ≤ r ≤ L`. -/
  term : (r : ℕ) → 1 ≤ r → r ≤ L → (x : Fin D → ZMod L) →
    Matrix (periodicCube D L r x → S) (periodicCube D L r x → S) R

namespace LocalDecomposition

section Basic

variable {R S : Type*} {D L : ℕ} [NeZero L]

/-- Build a `LocalDecomposition` by restricting a raw family indexed by all `r : ℕ` to `1 ≤ r ≤ L`.
-/
def ofFun (f : (r : ℕ) → (x : Fin D → ZMod L) →
    Matrix (periodicCube D L r x → S) (periodicCube D L r x → S) R) :
    LocalDecomposition R D L S :=
  ⟨fun r _ _ x => f r x⟩

@[simp]
theorem ofFun_term (f : (r : ℕ) → (x : Fin D → ZMod L) →
    Matrix (periodicCube D L r x → S) (periodicCube D L r x → S) R)
    (r : ℕ) (h1 : 1 ≤ r) (hL : r ≤ L) (x : Fin D → ZMod L) :
    (ofFun f).term r h1 hL x = f r x :=
  (rfl)

/-- A decomposition supported on a single labelled cube `(r₀, x₀)`. -/
def single [Zero R] (r₀ : ℕ) (x₀ : Fin D → ZMod L)
    (A : Matrix (periodicCube D L r₀ x₀ → S) (periodicCube D L r₀ x₀ → S) R) :
    LocalDecomposition R D L S :=
  ofFun fun r x =>
    Pi.single (M := fun p : ℕ × (Fin D → ZMod L) =>
      Matrix (periodicCube D L p.1 p.2 → S) (periodicCube D L p.1 p.2 → S) R)
      (r₀, x₀) A (r, x)

@[simp]
theorem single_term_self [Zero R] (r₀ : ℕ) (h1₀ : 1 ≤ r₀) (hL₀ : r₀ ≤ L)
    (x₀ : Fin D → ZMod L)
    (A : Matrix (periodicCube D L r₀ x₀ → S) (periodicCube D L r₀ x₀ → S) R) :
    (single r₀ x₀ A).term r₀ h1₀ hL₀ x₀ = A :=
  Pi.single_eq_same (M := fun p : ℕ × (Fin D → ZMod L) =>
    Matrix (periodicCube D L p.1 p.2 → S) (periodicCube D L p.1 p.2 → S) R) (r₀, x₀) A

theorem single_term_of_ne [Zero R] {r₀ r : ℕ} (h1 : 1 ≤ r) (hL : r ≤ L)
    {x₀ x : Fin D → ZMod L}
    (A : Matrix (periodicCube D L r₀ x₀ → S) (periodicCube D L r₀ x₀ → S) R)
    (h : r ≠ r₀ ∨ x ≠ x₀) :
    (single r₀ x₀ A).term r h1 hL x = 0 :=
  Pi.single_eq_of_ne (M := fun p : ℕ × (Fin D → ZMod L) =>
    Matrix (periodicCube D L p.1 p.2 → S) (periodicCube D L p.1 p.2 → S) R)
    (i := (r₀, x₀)) (i' := (r, x))
    (fun heq => h.elim (fun hne => hne (congrArg Prod.fst heq))
      (fun hne => hne (congrArg Prod.snd heq))) A

instance [Zero R] : Zero (LocalDecomposition R D L S) :=
  ⟨⟨fun _ _ _ _ => 0⟩⟩

instance [Add R] : Add (LocalDecomposition R D L S) :=
  ⟨fun O₁ O₂ => ⟨fun r h1 hL x => O₁.term r h1 hL x + O₂.term r h1 hL x⟩⟩

instance [Neg R] : Neg (LocalDecomposition R D L S) :=
  ⟨fun O => ⟨fun r h1 hL x => -O.term r h1 hL x⟩⟩

instance [Sub R] : Sub (LocalDecomposition R D L S) :=
  ⟨fun O₁ O₂ => ⟨fun r h1 hL x => O₁.term r h1 hL x - O₂.term r h1 hL x⟩⟩

instance {α : Type*} [SMul α R] : SMul α (LocalDecomposition R D L S) :=
  ⟨fun c O => ⟨fun r h1 hL x => c • O.term r h1 hL x⟩⟩

instance [Star R] : Star (LocalDecomposition R D L S) :=
  ⟨fun O => ⟨fun r h1 hL x => (O.term r h1 hL x)ᴴ⟩⟩

@[simp]
theorem zero_term [Zero R] (r : ℕ) (h1 : 1 ≤ r) (hL : r ≤ L) (x : Fin D → ZMod L) :
    (0 : LocalDecomposition R D L S).term r h1 hL x = 0 :=
  (rfl)

@[simp]
theorem add_term [Add R] (O₁ O₂ : LocalDecomposition R D L S) (r : ℕ) (h1 : 1 ≤ r) (hL : r ≤ L)
    (x : Fin D → ZMod L) :
    (O₁ + O₂).term r h1 hL x = O₁.term r h1 hL x + O₂.term r h1 hL x :=
  (rfl)

@[simp]
theorem neg_term [Neg R] (O : LocalDecomposition R D L S) (r : ℕ) (h1 : 1 ≤ r) (hL : r ≤ L)
    (x : Fin D → ZMod L) :
    (-O).term r h1 hL x = -O.term r h1 hL x :=
  (rfl)

@[simp]
theorem sub_term [Sub R] (O₁ O₂ : LocalDecomposition R D L S) (r : ℕ) (h1 : 1 ≤ r) (hL : r ≤ L)
    (x : Fin D → ZMod L) :
    (O₁ - O₂).term r h1 hL x = O₁.term r h1 hL x - O₂.term r h1 hL x :=
  (rfl)

@[simp]
theorem smul_term {α : Type*} [SMul α R] (c : α) (O : LocalDecomposition R D L S)
    (r : ℕ) (h1 : 1 ≤ r) (hL : r ≤ L) (x : Fin D → ZMod L) :
    (c • O).term r h1 hL x = c • O.term r h1 hL x :=
  (rfl)

@[simp]
theorem star_term [Star R] (O : LocalDecomposition R D L S) (r : ℕ) (h1 : 1 ≤ r) (hL : r ≤ L)
    (x : Fin D → ZMod L) :
    (star O).term r h1 hL x = (O.term r h1 hL x)ᴴ :=
  (rfl)

/-- View a `LocalDecomposition` as a dependent family indexed by
`{r // 1 ≤ r ∧ r ≤ L} × (Fin D → ZMod L)`. -/
def toFamily (O : LocalDecomposition R D L S) :
    (p : {r : ℕ // 1 ≤ r ∧ r ≤ L} × (Fin D → ZMod L)) →
      Matrix (periodicCube D L p.1.val p.2 → S) (periodicCube D L p.1.val p.2 → S) R :=
  fun p => O.term p.1.val p.1.property.1 p.1.property.2 p.2

@[simp]
theorem toFamily_apply (O : LocalDecomposition R D L S)
    (p : {r : ℕ // 1 ≤ r ∧ r ≤ L} × (Fin D → ZMod L)) :
    toFamily O p = O.term p.1.val p.1.property.1 p.1.property.2 p.2 :=
  (rfl)

/-- The `toFamily` map is injective. -/
theorem toFamily_injective : Function.Injective (toFamily : LocalDecomposition R D L S → _) :=
  fun O₁ O₂ h => by
    ext r h1 hL x i j
    simpa only [toFamily_apply] using congrFun (congrFun (congrFun h (⟨r, h1, hL⟩, x)) i) j

@[simp]
theorem toFamily_zero [Zero R] :
    toFamily (0 : LocalDecomposition R D L S) = 0 :=
  funext fun _ => rfl

@[simp]
theorem toFamily_add [Add R] (O₁ O₂ : LocalDecomposition R D L S) :
    toFamily (O₁ + O₂) = toFamily O₁ + toFamily O₂ :=
  funext fun _ => rfl

@[simp]
theorem toFamily_neg [Neg R] (O : LocalDecomposition R D L S) :
    toFamily (-O) = -toFamily O :=
  funext fun _ => rfl

@[simp]
theorem toFamily_sub [Sub R] (O₁ O₂ : LocalDecomposition R D L S) :
    toFamily (O₁ - O₂) = toFamily O₁ - toFamily O₂ :=
  funext fun _ => rfl

@[simp]
theorem toFamily_smul {α : Type*} [SMul α R] (c : α) (O : LocalDecomposition R D L S) :
    toFamily (c • O) = c • toFamily O :=
  funext fun _ => rfl

instance [AddMonoid R] : AddMonoid (LocalDecomposition R D L S) :=
  toFamily_injective.addMonoid toFamily toFamily_zero toFamily_add
    (fun O n => toFamily_smul n O)

instance [AddCommMonoid R] : AddCommMonoid (LocalDecomposition R D L S) :=
  toFamily_injective.addCommMonoid toFamily toFamily_zero toFamily_add
    (fun O n => toFamily_smul n O)

instance [AddGroup R] : AddGroup (LocalDecomposition R D L S) :=
  toFamily_injective.addGroup toFamily toFamily_zero toFamily_add toFamily_neg
    toFamily_sub (fun O n => toFamily_smul n O) (fun O n => toFamily_smul n O)

instance [AddCommGroup R] : AddCommGroup (LocalDecomposition R D L S) :=
  toFamily_injective.addCommGroup toFamily toFamily_zero toFamily_add toFamily_neg
    toFamily_sub (fun O n => toFamily_smul n O) (fun O n => toFamily_smul n O)

instance {α : Type*} [Semiring α] [AddCommMonoid R] [Module α R] :
    Module α (LocalDecomposition R D L S) :=
  toFamily_injective.module α ⟨⟨toFamily, toFamily_zero⟩, toFamily_add⟩ toFamily_smul

instance [InvolutiveStar R] : InvolutiveStar (LocalDecomposition R D L S) where
  star_involutive O := by ext; simp

instance [AddMonoid R] [StarAddMonoid R] : StarAddMonoid (LocalDecomposition R D L S) where
  star_add O₁ O₂ := by ext; simp

instance {α : Type*} [Star α] [Star R] [SMul α R] [StarModule α R] :
    StarModule α (LocalDecomposition R D L S) where
  star_smul c O := by ext; simp

@[simp]
theorem sum_term {ι : Type*} [AddCommMonoid R] (s : Finset ι)
    (f : ι → LocalDecomposition R D L S) (r : ℕ) (h1 : 1 ≤ r) (hL : r ≤ L)
    (x : Fin D → ZMod L) :
    (∑ i ∈ s, f i).term r h1 hL x = ∑ i ∈ s, (f i).term r h1 hL x :=
  map_sum
    (⟨⟨fun O : LocalDecomposition R D L S => O.term r h1 hL x, zero_term r h1 hL x⟩,
      fun O₁ O₂ => add_term O₁ O₂ r h1 hL x⟩ : LocalDecomposition R D L S →+ _) f s

/-! ### Termwise Hermitian and skew-Hermitian decompositions -/

/-- Every local term of `O` is Hermitian. -/
def IsHermitian [Star R] (O : LocalDecomposition R D L S) : Prop :=
  ∀ r (h1 : 1 ≤ r) (hL : r ≤ L) (x : Fin D → ZMod L), (O.term r h1 hL x).IsHermitian

theorem isHermitian_iff [Star R] {O : LocalDecomposition R D L S} :
    O.IsHermitian ↔
      ∀ r (h1 : 1 ≤ r) (hL : r ≤ L) (x : Fin D → ZMod L), (O.term r h1 hL x).IsHermitian :=
  Iff.rfl

/-- A decomposition is termwise Hermitian if and only if `star O = O`. -/
theorem isHermitian_iff_star_eq [Star R] {O : LocalDecomposition R D L S} :
    O.IsHermitian ↔ star O = O := by
  constructor
  · intro h
    ext r h1 hL x i j
    rw [star_term]
    exact congrFun (congrFun (Matrix.IsHermitian.eq (h r h1 hL x)) i) j
  · intro h r h1 hL x
    rw [Matrix.IsHermitian, ← star_term, h]

/-- A decomposition is termwise Hermitian if and only if it is self-adjoint for its `star`. -/
theorem isHermitian_iff_isSelfAdjoint [Star R] {O : LocalDecomposition R D L S} :
    O.IsHermitian ↔ IsSelfAdjoint O :=
  isHermitian_iff_star_eq

/-- Every local term of `O` is skew-Hermitian (`Aᴴ = -A`). -/
def IsSkewHermitian [Neg R] [Star R] (O : LocalDecomposition R D L S) : Prop :=
  ∀ r (h1 : 1 ≤ r) (hL : r ≤ L) (x : Fin D → ZMod L), (O.term r h1 hL x)ᴴ = -O.term r h1 hL x

theorem isSkewHermitian_iff [Neg R] [Star R] {O : LocalDecomposition R D L S} :
    O.IsSkewHermitian ↔
      ∀ r (h1 : 1 ≤ r) (hL : r ≤ L) (x : Fin D → ZMod L),
        (O.term r h1 hL x)ᴴ = -O.term r h1 hL x :=
  Iff.rfl

/-- A decomposition is termwise skew-Hermitian if and only if `star O = -O`. -/
theorem isSkewHermitian_iff_star_eq_neg [Neg R] [Star R] {O : LocalDecomposition R D L S} :
    O.IsSkewHermitian ↔ star O = -O := by
  constructor
  · intro h
    ext r h1 hL x i j
    rw [star_term, neg_term]
    exact congrFun (congrFun (h r h1 hL x) i) j
  · intro h r h1 hL x
    rw [← star_term, ← neg_term, h]

/-- A decomposition is termwise skew-Hermitian if and only if it belongs to `skewAdjoint`. -/
theorem isSkewHermitian_iff_mem_skewAdjoint [AddCommGroup R] [StarAddMonoid R]
    {O : LocalDecomposition R D L S} :
    O.IsSkewHermitian ↔ O ∈ skewAdjoint (LocalDecomposition R D L S) :=
  isSkewHermitian_iff_star_eq_neg.trans skewAdjoint.mem_iff.symm

@[simp]
theorem isHermitian_zero [AddMonoid R] [StarAddMonoid R] :
    (0 : LocalDecomposition R D L S).IsHermitian :=
  fun r h1 hL x => by rw [zero_term]; exact Matrix.isHermitian_zero

/-- A single-cube decomposition `single r₀ x₀ A` is termwise Hermitian whenever `A` is
Hermitian. -/
theorem isHermitian_single [AddMonoid R] [StarAddMonoid R] {r₀ : ℕ} {x₀ : Fin D → ZMod L}
    {A : Matrix (periodicCube D L r₀ x₀ → S) (periodicCube D L r₀ x₀ → S) R}
    (hA : A.IsHermitian) :
    (single r₀ x₀ A).IsHermitian := by
  intro r h1 hL x
  by_cases h : r = r₀ ∧ x = x₀
  · rcases h with ⟨rfl, rfl⟩
    simpa using hA
  · rw [single_term_of_ne h1 hL A (not_and_or.1 h)]
    exact Matrix.isHermitian_zero

theorem IsHermitian.add [AddMonoid R] [StarAddMonoid R]
    {O₁ O₂ : LocalDecomposition R D L S} (h₁ : O₁.IsHermitian) (h₂ : O₂.IsHermitian) :
    (O₁ + O₂).IsHermitian :=
  fun r h1 hL x => by rw [add_term]; exact (h₁ r h1 hL x).add (h₂ r h1 hL x)

theorem IsHermitian.neg [AddGroup R] [StarAddMonoid R] {O : LocalDecomposition R D L S}
    (hO : O.IsHermitian) : (-O).IsHermitian :=
  fun r h1 hL x => by rw [neg_term]; exact (hO r h1 hL x).neg

theorem IsHermitian.sub [AddGroup R] [StarAddMonoid R]
    {O₁ O₂ : LocalDecomposition R D L S} (h₁ : O₁.IsHermitian) (h₂ : O₂.IsHermitian) :
    (O₁ - O₂).IsHermitian :=
  fun r h1 hL x => by rw [sub_term]; exact (h₁ r h1 hL x).sub (h₂ r h1 hL x)

theorem IsHermitian.sum {ι : Type*} [AddCommMonoid R] [StarAddMonoid R] (s : Finset ι)
    (f : ι → LocalDecomposition R D L S) (hf : ∀ i ∈ s, (f i).IsHermitian) :
    (∑ i ∈ s, f i).IsHermitian :=
  isHermitian_iff_isSelfAdjoint.2 <|
    isSelfAdjoint_sum s fun i hi => isHermitian_iff_isSelfAdjoint.1 (hf i hi)

theorem IsHermitian.smul {α : Type*} [Star α] [Star R] [SMul α R] [StarModule α R]
    {O : LocalDecomposition R D L S} (hO : O.IsHermitian) {c : α} (hc : IsSelfAdjoint c) :
    (c • O).IsHermitian :=
  fun r h1 hL x => by rw [smul_term]; exact (hO r h1 hL x).smul hc

@[simp]
theorem isSkewHermitian_zero [SubNegZeroMonoid R] [StarAddMonoid R] :
    (0 : LocalDecomposition R D L S).IsSkewHermitian :=
  fun _ _ _ _ => by ext i j; simp

/-- A single-cube decomposition `single r₀ x₀ A` is termwise skew-Hermitian whenever
`Aᴴ = -A`. -/
theorem isSkewHermitian_single [SubNegZeroMonoid R] [StarAddMonoid R] {r₀ : ℕ}
    {x₀ : Fin D → ZMod L}
    {A : Matrix (periodicCube D L r₀ x₀ → S) (periodicCube D L r₀ x₀ → S) R}
    (hA : Aᴴ = -A) :
    (single r₀ x₀ A).IsSkewHermitian := by
  intro r h1 hL x
  by_cases h : r = r₀ ∧ x = x₀
  · rcases h with ⟨rfl, rfl⟩
    simpa using hA
  · rw [single_term_of_ne h1 hL A (not_and_or.1 h)]
    exact isSkewHermitian_zero r h1 hL x

theorem IsSkewHermitian.add [AddCommGroup R] [StarAddMonoid R]
    {O₁ O₂ : LocalDecomposition R D L S} (h₁ : O₁.IsSkewHermitian) (h₂ : O₂.IsSkewHermitian) :
    (O₁ + O₂).IsSkewHermitian :=
  fun r h1 hL x => by
    simp only [add_term, conjTranspose_add, h₁ r h1 hL x, h₂ r h1 hL x, neg_add]

theorem IsSkewHermitian.neg [AddGroup R] [StarAddMonoid R] {O : LocalDecomposition R D L S}
    (hO : O.IsSkewHermitian) : (-O).IsSkewHermitian :=
  fun r h1 hL x => by simp [hO r h1 hL x]

theorem IsSkewHermitian.sub [AddCommGroup R] [StarAddMonoid R]
    {O₁ O₂ : LocalDecomposition R D L S} (h₁ : O₁.IsSkewHermitian) (h₂ : O₂.IsSkewHermitian) :
    (O₁ - O₂).IsSkewHermitian := by
  rw [sub_eq_add_neg]
  exact h₁.add h₂.neg

theorem IsSkewHermitian.sum {ι : Type*} [AddCommGroup R] [StarAddMonoid R] (s : Finset ι)
    (f : ι → LocalDecomposition R D L S) (hf : ∀ i ∈ s, (f i).IsSkewHermitian) :
    (∑ i ∈ s, f i).IsSkewHermitian :=
  isSkewHermitian_iff_mem_skewAdjoint.2 <|
    sum_mem fun i hi => isSkewHermitian_iff_mem_skewAdjoint.1 (hf i hi)

theorem IsSkewHermitian.smul {α : Type*} [Star α] [AddGroup R] [Star R]
    [DistribSMul α R] [StarModule α R] {O : LocalDecomposition R D L S}
    (hO : O.IsSkewHermitian) {c : α} (hc : IsSelfAdjoint c) :
    (c • O).IsSkewHermitian :=
  fun r h1 hL x => by
    rw [smul_term, conjTranspose_smul, hc.star_eq, hO r h1 hL x]
    ext i j
    simp only [Matrix.smul_apply, Matrix.neg_apply, smul_neg]

theorem IsSkewHermitian.isHermitian_neg_I_smul {O : LocalDecomposition ℂ D L S}
    (hO : O.IsSkewHermitian) : ((-I) • O).IsHermitian := by
  intro r h1 hL x
  rw [Matrix.IsHermitian, smul_term, conjTranspose_smul, hO r h1 hL x]
  simp

/-- The termwise Hermitian part `(O + O*) / 2`, defined via `selfAdjointPart ℝ`. -/
def hermitianPart (O : LocalDecomposition ℂ D L S) : LocalDecomposition ℂ D L S :=
  (selfAdjointPart ℝ O : LocalDecomposition ℂ D L S)

/-- The termwise skew-Hermitian part `(O - O*) / 2`, defined via `skewAdjointPart ℝ`. -/
def skewHermitianPart (O : LocalDecomposition ℂ D L S) : LocalDecomposition ℂ D L S :=
  (skewAdjointPart ℝ O : LocalDecomposition ℂ D L S)

/-- Whole-object formula `O.hermitianPart = 2⁻¹ • (O + star O)`. -/
theorem hermitianPart_eq (O : LocalDecomposition ℂ D L S) :
    O.hermitianPart = (2⁻¹ : ℂ) • (O + star O) := by
  ext r h1 hL x i j
  simp [hermitianPart, selfAdjointPart_apply_coe, Complex.real_smul]

/-- Whole-object formula `O.skewHermitianPart = 2⁻¹ • (O - star O)`. -/
theorem skewHermitianPart_eq (O : LocalDecomposition ℂ D L S) :
    O.skewHermitianPart = (2⁻¹ : ℂ) • (O - star O) := by
  ext r h1 hL x i j
  simp [skewHermitianPart, skewAdjointPart_apply_coe, Complex.real_smul, mul_sub]

@[simp]
theorem hermitianPart_term (O : LocalDecomposition ℂ D L S) (r : ℕ) (h1 : 1 ≤ r) (hL : r ≤ L)
    (x : Fin D → ZMod L) :
    O.hermitianPart.term r h1 hL x = (2⁻¹ : ℂ) • (O.term r h1 hL x + (O.term r h1 hL x)ᴴ) := by
  rw [hermitianPart_eq, smul_term, add_term, star_term]

@[simp]
theorem skewHermitianPart_term (O : LocalDecomposition ℂ D L S) (r : ℕ) (h1 : 1 ≤ r) (hL : r ≤ L)
    (x : Fin D → ZMod L) :
    O.skewHermitianPart.term r h1 hL x =
      (2⁻¹ : ℂ) • (O.term r h1 hL x - (O.term r h1 hL x)ᴴ) := by
  rw [skewHermitianPart_eq, smul_term, sub_term, star_term]

theorem hermitianPart_add_skewHermitianPart (O : LocalDecomposition ℂ D L S) :
    O.hermitianPart + O.skewHermitianPart = O :=
  StarModule.selfAdjointPart_add_skewAdjointPart ℝ O

@[simp]
theorem isHermitian_hermitianPart (O : LocalDecomposition ℂ D L S) :
    O.hermitianPart.IsHermitian :=
  isHermitian_iff_isSelfAdjoint.2 (selfAdjointPart ℝ O).property

@[simp]
theorem isSkewHermitian_skewHermitianPart (O : LocalDecomposition ℂ D L S) :
    O.skewHermitianPart.IsSkewHermitian :=
  isSkewHermitian_iff_mem_skewAdjoint.2 (skewAdjointPart ℝ O).property

/-! ### Filtering, restriction, truncation, tail, and one-site collar padding -/

/-- Keep only the terms whose label `(r, x)` satisfies `p r x`, and set all other terms to `0`. -/
def filter [Zero R] (O : LocalDecomposition R D L S) (p : ℕ → (Fin D → ZMod L) → Prop)
    [∀ r x, Decidable (p r x)] : LocalDecomposition R D L S :=
  ⟨fun r h1 hL x => if p r x then O.term r h1 hL x else 0⟩

@[simp]
theorem filter_term [Zero R] (O : LocalDecomposition R D L S) (p : ℕ → (Fin D → ZMod L) → Prop)
    [∀ r x, Decidable (p r x)] (r : ℕ) (h1 : 1 ≤ r) (hL : r ≤ L) (x : Fin D → ZMod L) :
    (O.filter p).term r h1 hL x = if p r x then O.term r h1 hL x else 0 :=
  (rfl)

@[simp]
theorem filter_zero [Zero R] (p : ℕ → (Fin D → ZMod L) → Prop) [∀ r x, Decidable (p r x)] :
    (0 : LocalDecomposition R D L S).filter p = 0 := by
  ext r h1 hL x
  simp

theorem filter_add [AddZeroClass R] (O₁ O₂ : LocalDecomposition R D L S)
    (p : ℕ → (Fin D → ZMod L) → Prop) [∀ r x, Decidable (p r x)] :
    (O₁ + O₂).filter p = O₁.filter p + O₂.filter p := by
  ext r h1 hL x
  by_cases h : p r x <;> simp [h]

theorem filter_neg [NegZeroClass R] (O : LocalDecomposition R D L S)
    (p : ℕ → (Fin D → ZMod L) → Prop) [∀ r x, Decidable (p r x)] :
    (-O).filter p = -O.filter p := by
  ext r h1 hL x
  by_cases h : p r x <;> simp [h]

theorem filter_sub [SubNegZeroMonoid R] (O₁ O₂ : LocalDecomposition R D L S)
    (p : ℕ → (Fin D → ZMod L) → Prop) [∀ r x, Decidable (p r x)] :
    (O₁ - O₂).filter p = O₁.filter p - O₂.filter p := by
  ext r h1 hL x
  by_cases h : p r x <;> simp [h]

theorem filter_smul {α : Type*} [Zero R] [SMulZeroClass α R] (c : α)
    (O : LocalDecomposition R D L S) (p : ℕ → (Fin D → ZMod L) → Prop)
    [∀ r x, Decidable (p r x)] :
    (c • O).filter p = c • O.filter p := by
  ext r h1 hL x
  by_cases h : p r x <;> simp [h]

theorem filter_star [AddMonoid R] [StarAddMonoid R] (O : LocalDecomposition R D L S)
    (p : ℕ → (Fin D → ZMod L) → Prop) [∀ r x, Decidable (p r x)] :
    (star O).filter p = star (O.filter p) := by
  ext r h1 hL x
  by_cases h : p r x <;> simp [h]

theorem IsHermitian.filter [AddMonoid R] [StarAddMonoid R] {O : LocalDecomposition R D L S}
    (hO : O.IsHermitian) (p : ℕ → (Fin D → ZMod L) → Prop) [∀ r x, Decidable (p r x)] :
    (O.filter p).IsHermitian :=
  isHermitian_iff_star_eq.2 <| by rw [← filter_star, isHermitian_iff_star_eq.1 hO]

theorem IsSkewHermitian.filter [SubNegZeroMonoid R] [StarAddMonoid R]
    {O : LocalDecomposition R D L S} (hO : O.IsSkewHermitian)
    (p : ℕ → (Fin D → ZMod L) → Prop) [∀ r x, Decidable (p r x)] :
    (O.filter p).IsSkewHermitian :=
  isSkewHermitian_iff_star_eq_neg.2 <| by
    rw [← filter_star, isSkewHermitian_iff_star_eq_neg.1 hO, filter_neg]

/-- Keep only the terms whose labelled periodic cube is contained in `B`. -/
def restrict [Zero R] (O : LocalDecomposition R D L S) (B : Finset (Fin D → ZMod L)) :
    LocalDecomposition R D L S :=
  O.filter fun r x => periodicCube D L r x ⊆ B

theorem restrict_def [Zero R] (O : LocalDecomposition R D L S) (B : Finset (Fin D → ZMod L)) :
    O.restrict B = O.filter fun r x => periodicCube D L r x ⊆ B :=
  (rfl)

@[simp]
theorem restrict_term [Zero R] (O : LocalDecomposition R D L S) (B : Finset (Fin D → ZMod L))
    (r : ℕ) (h1 : 1 ≤ r) (hL : r ≤ L) (x : Fin D → ZMod L) :
    (O.restrict B).term r h1 hL x =
      if periodicCube D L r x ⊆ B then O.term r h1 hL x else 0 :=
  (rfl)

@[simp]
theorem restrict_univ [Zero R] (O : LocalDecomposition R D L S) :
    O.restrict Finset.univ = O := by
  ext r h1 hL x
  simp

@[simp]
theorem restrict_restrict [Zero R] (O : LocalDecomposition R D L S)
    (B₁ B₂ : Finset (Fin D → ZMod L)) :
    (O.restrict B₁).restrict B₂ = O.restrict (B₁ ∩ B₂) := by
  ext r h1 hL x
  by_cases h1' : periodicCube D L r x ⊆ B₁ <;> by_cases h2' : periodicCube D L r x ⊆ B₂ <;>
    simp [h1', h2', Finset.subset_inter_iff]

@[simp]
theorem restrict_zero [Zero R] (B : Finset (Fin D → ZMod L)) :
    (0 : LocalDecomposition R D L S).restrict B = 0 :=
  filter_zero _

theorem restrict_add [AddZeroClass R] (O₁ O₂ : LocalDecomposition R D L S)
    (B : Finset (Fin D → ZMod L)) :
    (O₁ + O₂).restrict B = O₁.restrict B + O₂.restrict B :=
  filter_add O₁ O₂ _

theorem restrict_neg [NegZeroClass R] (O : LocalDecomposition R D L S)
    (B : Finset (Fin D → ZMod L)) :
    (-O).restrict B = -O.restrict B :=
  filter_neg O _

theorem restrict_sub [SubNegZeroMonoid R] (O₁ O₂ : LocalDecomposition R D L S)
    (B : Finset (Fin D → ZMod L)) :
    (O₁ - O₂).restrict B = O₁.restrict B - O₂.restrict B :=
  filter_sub O₁ O₂ _

theorem restrict_smul {α : Type*} [Zero R] [SMulZeroClass α R] (c : α)
    (O : LocalDecomposition R D L S) (B : Finset (Fin D → ZMod L)) :
    (c • O).restrict B = c • O.restrict B :=
  filter_smul c O _

theorem restrict_star [AddMonoid R] [StarAddMonoid R] (O : LocalDecomposition R D L S)
    (B : Finset (Fin D → ZMod L)) :
    (star O).restrict B = star (O.restrict B) :=
  filter_star O _

theorem IsHermitian.restrict [AddMonoid R] [StarAddMonoid R] {O : LocalDecomposition R D L S}
    (hO : O.IsHermitian) (B : Finset (Fin D → ZMod L)) : (O.restrict B).IsHermitian :=
  hO.filter _

theorem IsSkewHermitian.restrict [SubNegZeroMonoid R] [StarAddMonoid R]
    {O : LocalDecomposition R D L S} (hO : O.IsSkewHermitian) (B : Finset (Fin D → ZMod L)) :
    (O.restrict B).IsSkewHermitian :=
  hO.filter _

/-- Keep only the terms with side parameter `r ≤ m`. -/
def truncate [Zero R] (O : LocalDecomposition R D L S) (m : ℕ) : LocalDecomposition R D L S :=
  O.filter fun r _ => r ≤ m

theorem truncate_def [Zero R] (O : LocalDecomposition R D L S) (m : ℕ) :
    O.truncate m = O.filter fun r _ => r ≤ m :=
  (rfl)

/-- Keep only the terms with side parameter `r > m`. -/
def tail [Zero R] (O : LocalDecomposition R D L S) (m : ℕ) : LocalDecomposition R D L S :=
  O.filter fun r _ => m < r

theorem tail_def [Zero R] (O : LocalDecomposition R D L S) (m : ℕ) :
    O.tail m = O.filter fun r _ => m < r :=
  (rfl)

@[simp]
theorem truncate_term [Zero R] (O : LocalDecomposition R D L S) (m r : ℕ) (h1 : 1 ≤ r) (hL : r ≤ L)
    (x : Fin D → ZMod L) :
    (O.truncate m).term r h1 hL x = if r ≤ m then O.term r h1 hL x else 0 :=
  (rfl)

@[simp]
theorem tail_term [Zero R] (O : LocalDecomposition R D L S) (m r : ℕ) (h1 : 1 ≤ r) (hL : r ≤ L)
    (x : Fin D → ZMod L) :
    (O.tail m).term r h1 hL x = if m < r then O.term r h1 hL x else 0 :=
  (rfl)

@[simp]
theorem truncate_zero [Zero R] (m : ℕ) :
    (0 : LocalDecomposition R D L S).truncate m = 0 :=
  filter_zero _

theorem truncate_add [AddZeroClass R] (O₁ O₂ : LocalDecomposition R D L S) (m : ℕ) :
    (O₁ + O₂).truncate m = O₁.truncate m + O₂.truncate m :=
  filter_add O₁ O₂ _

theorem truncate_neg [NegZeroClass R] (O : LocalDecomposition R D L S) (m : ℕ) :
    (-O).truncate m = -O.truncate m :=
  filter_neg O _

theorem truncate_sub [SubNegZeroMonoid R] (O₁ O₂ : LocalDecomposition R D L S) (m : ℕ) :
    (O₁ - O₂).truncate m = O₁.truncate m - O₂.truncate m :=
  filter_sub O₁ O₂ _

theorem truncate_smul {α : Type*} [Zero R] [SMulZeroClass α R] (c : α)
    (O : LocalDecomposition R D L S) (m : ℕ) :
    (c • O).truncate m = c • O.truncate m :=
  filter_smul c O _

theorem truncate_star [AddMonoid R] [StarAddMonoid R] (O : LocalDecomposition R D L S) (m : ℕ) :
    (star O).truncate m = star (O.truncate m) :=
  filter_star O _

@[simp]
theorem tail_zero [Zero R] (m : ℕ) :
    (0 : LocalDecomposition R D L S).tail m = 0 :=
  filter_zero _

theorem tail_add [AddZeroClass R] (O₁ O₂ : LocalDecomposition R D L S) (m : ℕ) :
    (O₁ + O₂).tail m = O₁.tail m + O₂.tail m :=
  filter_add O₁ O₂ _

theorem tail_neg [NegZeroClass R] (O : LocalDecomposition R D L S) (m : ℕ) :
    (-O).tail m = -O.tail m :=
  filter_neg O _

theorem tail_sub [SubNegZeroMonoid R] (O₁ O₂ : LocalDecomposition R D L S) (m : ℕ) :
    (O₁ - O₂).tail m = O₁.tail m - O₂.tail m :=
  filter_sub O₁ O₂ _

theorem tail_smul {α : Type*} [Zero R] [SMulZeroClass α R] (c : α)
    (O : LocalDecomposition R D L S) (m : ℕ) :
    (c • O).tail m = c • O.tail m :=
  filter_smul c O _

theorem tail_star [AddMonoid R] [StarAddMonoid R] (O : LocalDecomposition R D L S) (m : ℕ) :
    (star O).tail m = star (O.tail m) :=
  filter_star O _

@[simp]
theorem truncate_add_tail [AddZeroClass R] (O : LocalDecomposition R D L S) (m : ℕ) :
    O.truncate m + O.tail m = O := by
  ext r h1 hL x
  by_cases h : r ≤ m
  · simp [h, not_lt.2 h]
  · simp [h, lt_of_not_ge h]

theorem truncate_eq_self_of_le [Zero R] (O : LocalDecomposition R D L S) {m : ℕ} (hm : L ≤ m) :
    O.truncate m = O := by
  ext r h1 hL x
  simp [hL.trans hm]

@[simp]
theorem truncate_truncate [Zero R] (O : LocalDecomposition R D L S) (m n : ℕ) :
    (O.truncate m).truncate n = O.truncate (min m n) := by
  ext r h1 hL x
  by_cases hm : r ≤ m <;> by_cases hn : r ≤ n <;> simp [hm, hn, le_min_iff]

theorem tail_eq_zero_of_le [Zero R] (O : LocalDecomposition R D L S) {m : ℕ} (hm : L ≤ m) :
    O.tail m = 0 := by
  ext r h1 hL x
  simp [not_lt.2 (hL.trans hm)]

@[simp]
theorem tail_zero_eq_self [Zero R] (O : LocalDecomposition R D L S) : O.tail 0 = O := by
  ext r h1 hL x
  simp [show 0 < r by omega]

theorem IsHermitian.truncate [AddMonoid R] [StarAddMonoid R] {O : LocalDecomposition R D L S}
    (hO : O.IsHermitian) (m : ℕ) : (O.truncate m).IsHermitian :=
  hO.filter _

theorem IsHermitian.tail [AddMonoid R] [StarAddMonoid R] {O : LocalDecomposition R D L S}
    (hO : O.IsHermitian) (m : ℕ) : (O.tail m).IsHermitian :=
  hO.filter _

theorem IsSkewHermitian.truncate [SubNegZeroMonoid R] [StarAddMonoid R]
    {O : LocalDecomposition R D L S} (hO : O.IsSkewHermitian) (m : ℕ) :
    (O.truncate m).IsSkewHermitian :=
  hO.filter _

theorem IsSkewHermitian.tail [SubNegZeroMonoid R] [StarAddMonoid R]
    {O : LocalDecomposition R D L S} (hO : O.IsSkewHermitian) (m : ℕ) :
    (O.tail m).IsSkewHermitian :=
  hO.filter _

/-- Pad each term `(q, x)` with `q + 2 ≤ L` into its one-site collar `(q + 2, x - 1)` by
including it as the identity on the added boundary layer, and drop terms with `q + 2 > L`. -/
def padOneCollar [CommSemiring R] [Fintype S] [DecidableEq S] [StarRing R]
    (O : LocalDecomposition R D L S) : LocalDecomposition R D L S :=
  ⟨fun r _ hL z =>
    if h3 : 3 ≤ r then
      inclusion (periodicCube_sub_two_add_one_subset z)
        (O.term (r - 2) (by omega) (by omega) (z + 1))
    else 0⟩

theorem padOneCollar_term_of_lt [CommSemiring R] [Fintype S] [DecidableEq S] [StarRing R]
    (O : LocalDecomposition R D L S) {r : ℕ} (h1 : 1 ≤ r) (hL : r ≤ L) (hr : r < 3)
    (z : Fin D → ZMod L) :
    O.padOneCollar.term r h1 hL z = 0 := by
  simp [padOneCollar, not_le.2 hr]

theorem padOneCollar_term_of_le [CommSemiring R] [Fintype S] [DecidableEq S] [StarRing R]
    (O : LocalDecomposition R D L S) {r : ℕ} (h3 : 3 ≤ r) (hL : r ≤ L) (z : Fin D → ZMod L) :
    O.padOneCollar.term r (by omega) hL z =
      inclusion (periodicCube_sub_two_add_one_subset z)
        (O.term (r - 2) (by omega) (by omega) (z + 1)) := by
  simp [padOneCollar, h3]

@[simp]
theorem padOneCollar_zero [CommSemiring R] [Fintype S] [DecidableEq S] [StarRing R] :
    (0 : LocalDecomposition R D L S).padOneCollar = 0 := by
  ext r h1 hL z
  by_cases h3 : 3 ≤ r
  · simp [padOneCollar_term_of_le _ h3 hL z]
  · simp [padOneCollar_term_of_lt _ h1 hL (by omega) z]

theorem padOneCollar_add [CommSemiring R] [Fintype S] [DecidableEq S] [StarRing R]
    (O₁ O₂ : LocalDecomposition R D L S) :
    (O₁ + O₂).padOneCollar = O₁.padOneCollar + O₂.padOneCollar := by
  ext r h1 hL z
  by_cases h3 : 3 ≤ r
  · simp [padOneCollar_term_of_le _ h3 hL z]
  · simp [padOneCollar_term_of_lt _ h1 hL (by omega) z]

private def padOneCollarAddMonoidHom [CommSemiring R] [Fintype S] [DecidableEq S] [StarRing R] :
    LocalDecomposition R D L S →+ LocalDecomposition R D L S :=
  ⟨⟨padOneCollar, padOneCollar_zero⟩, padOneCollar_add⟩

theorem padOneCollar_neg [CommRing R] [Fintype S] [DecidableEq S] [StarRing R]
    (O : LocalDecomposition R D L S) :
    (-O).padOneCollar = -O.padOneCollar :=
  map_neg padOneCollarAddMonoidHom O

theorem padOneCollar_sub [CommRing R] [Fintype S] [DecidableEq S] [StarRing R]
    (O₁ O₂ : LocalDecomposition R D L S) :
    (O₁ - O₂).padOneCollar = O₁.padOneCollar - O₂.padOneCollar :=
  map_sub padOneCollarAddMonoidHom O₁ O₂

theorem padOneCollar_smul {α : Type*} [CommSemiring R] [Fintype S] [DecidableEq S] [StarRing R]
    [SMul α R] [IsScalarTower α R R] (c : α) (O : LocalDecomposition R D L S) :
    (c • O).padOneCollar = c • O.padOneCollar := by
  ext r h1 hL z
  by_cases h3 : 3 ≤ r
  · simp only [padOneCollar_term_of_le _ h3 hL z, smul_term]
    rw [← smul_one_smul R c (O.term _ _ _ _), map_smul, smul_one_smul]
  · simp only [padOneCollar_term_of_lt _ h1 hL (by omega) z, smul_term]
    rw [← smul_one_smul R c (0 : Matrix _ _ R), smul_zero]

theorem padOneCollar_star [CommSemiring R] [Fintype S] [DecidableEq S] [StarRing R]
    (O : LocalDecomposition R D L S) :
    (star O).padOneCollar = star O.padOneCollar := by
  ext r h1 hL z
  by_cases h3 : 3 ≤ r
  · simp only [padOneCollar_term_of_le _ h3 hL z, star_term, ← star_eq_conjTranspose, map_star]
  · simp [padOneCollar_term_of_lt _ h1 hL (by omega) z]

/-- Padding a decomposition truncated at scale `m` into one-site collars yields only terms of side
parameter at most `m + 2`. -/
theorem truncate_padOneCollar_truncate [CommSemiring R] [Fintype S] [DecidableEq S] [StarRing R]
    (O : LocalDecomposition R D L S) (m : ℕ) :
    (O.truncate m).padOneCollar.truncate (m + 2) = (O.truncate m).padOneCollar := by
  ext r h1 hL z
  by_cases h3 : 3 ≤ r
  · by_cases hm : r ≤ m + 2
    · simp [hm]
    · simp [padOneCollar, h3, hm]
  · simp [padOneCollar, h3]

theorem IsHermitian.padOneCollar [CommSemiring R] [Fintype S] [DecidableEq S] [StarRing R]
    {O : LocalDecomposition R D L S} (hO : O.IsHermitian) : O.padOneCollar.IsHermitian :=
  isHermitian_iff_star_eq.2 <| by rw [← padOneCollar_star, isHermitian_iff_star_eq.1 hO]

theorem IsSkewHermitian.padOneCollar [CommRing R] [Fintype S] [DecidableEq S] [StarRing R]
    {O : LocalDecomposition R D L S} (hO : O.IsSkewHermitian) :
    O.padOneCollar.IsSkewHermitian :=
  isSkewHermitian_iff_star_eq_neg.2 <| by
    rw [← padOneCollar_star, isSkewHermitian_iff_star_eq_neg.1 hO, padOneCollar_neg]

/-! ### Local and full-volume operator sums -/

section Sums

variable [CommSemiring R] [Fintype S] [DecidableEq S] [StarRing R]

/-- The sum of the terms of `O` supported inside `B`, evaluated in the local algebra of `B`. -/
def toLocalMatrix (O : LocalDecomposition R D L S) (B : Finset (Fin D → ZMod L)) :
    Matrix (B → S) (B → S) R :=
  ∑ r ∈ (Finset.Icc 1 L).attach, ∑ x : Fin D → ZMod L,
    if h : periodicCube D L r.val x ⊆ B then
      inclusion h (O.term r.val (Finset.mem_Icc.1 r.property).1 (Finset.mem_Icc.1 r.property).2 x)
    else 0

theorem toLocalMatrix_def (O : LocalDecomposition R D L S) (B : Finset (Fin D → ZMod L)) :
    O.toLocalMatrix B =
      ∑ r ∈ (Finset.Icc 1 L).attach, ∑ x : Fin D → ZMod L,
        if h : periodicCube D L r.val x ⊆ B then
          inclusion h (O.term r.val (Finset.mem_Icc.1 r.property).1
            (Finset.mem_Icc.1 r.property).2 x)
        else 0 :=
  (rfl)

@[simp]
theorem toLocalMatrix_zero (B : Finset (Fin D → ZMod L)) :
    (0 : LocalDecomposition R D L S).toLocalMatrix B = 0 := by
  simp [toLocalMatrix_def]

theorem toLocalMatrix_add (O₁ O₂ : LocalDecomposition R D L S) (B : Finset (Fin D → ZMod L)) :
    (O₁ + O₂).toLocalMatrix B = O₁.toLocalMatrix B + O₂.toLocalMatrix B := by
  simp only [toLocalMatrix_def, add_term, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

private def toLocalMatrixAddMonoidHom (B : Finset (Fin D → ZMod L)) :
    LocalDecomposition R D L S →+ Matrix (B → S) (B → S) R :=
  ⟨⟨(·.toLocalMatrix B), toLocalMatrix_zero B⟩, fun O₁ O₂ => toLocalMatrix_add O₁ O₂ B⟩

theorem toLocalMatrix_neg {R' : Type*} [CommRing R'] [StarRing R']
    (O : LocalDecomposition R' D L S) (B : Finset (Fin D → ZMod L)) :
    (-O).toLocalMatrix B = -O.toLocalMatrix B :=
  map_neg (toLocalMatrixAddMonoidHom (R := R') B) O

theorem toLocalMatrix_sub {R' : Type*} [CommRing R'] [StarRing R']
    (O₁ O₂ : LocalDecomposition R' D L S) (B : Finset (Fin D → ZMod L)) :
    (O₁ - O₂).toLocalMatrix B = O₁.toLocalMatrix B - O₂.toLocalMatrix B :=
  map_sub (toLocalMatrixAddMonoidHom (R := R') B) O₁ O₂

theorem toLocalMatrix_smul {α : Type*} [SMul α R] [IsScalarTower α R R]
    (c : α) (O : LocalDecomposition R D L S) (B : Finset (Fin D → ZMod L)) :
    (c • O).toLocalMatrix B = c • O.toLocalMatrix B := by
  have hR (a : R) : (a • O).toLocalMatrix B = a • O.toLocalMatrix B := by
    simp only [toLocalMatrix_def, smul_term, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> simp
  have hO : c • O = (c • (1 : R)) • O := by
    ext r h1 hL x i j
    simp only [smul_term, Matrix.smul_apply, smul_one_smul]
  rw [hO, hR, smul_one_smul]

theorem toLocalMatrix_sum {ι : Type*} (s : Finset ι) (f : ι → LocalDecomposition R D L S)
    (B : Finset (Fin D → ZMod L)) :
    (∑ i ∈ s, f i).toLocalMatrix B = ∑ i ∈ s, (f i).toLocalMatrix B :=
  map_sum (toLocalMatrixAddMonoidHom B) f s

theorem toLocalMatrix_star (O : LocalDecomposition R D L S) (B : Finset (Fin D → ZMod L)) :
    (star O).toLocalMatrix B = (O.toLocalMatrix B)ᴴ := by
  simp only [toLocalMatrix_def, star_term, ← star_eq_conjTranspose, star_sum]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp [map_star]

theorem IsHermitian.isHermitian_toLocalMatrix {O : LocalDecomposition R D L S}
    (hO : O.IsHermitian) (B : Finset (Fin D → ZMod L)) :
    (O.toLocalMatrix B).IsHermitian := by
  rw [Matrix.IsHermitian, ← toLocalMatrix_star, isHermitian_iff_star_eq.1 hO]

theorem IsSkewHermitian.conjTranspose_toLocalMatrix {R' : Type*} [CommRing R'] [StarRing R']
    {O : LocalDecomposition R' D L S} (hO : O.IsSkewHermitian) (B : Finset (Fin D → ZMod L)) :
    (O.toLocalMatrix B)ᴴ = -O.toLocalMatrix B := by
  rw [← toLocalMatrix_star, ← toLocalMatrix_neg, isSkewHermitian_iff_star_eq_neg.1 hO]

/-- Evaluating `toLocalMatrix B` on a singleton term includes it into `B` when its cube lies in
`B`, and gives `0` otherwise. -/
theorem toLocalMatrix_single (r₀ : ℕ) (h1₀ : 1 ≤ r₀) (hL₀ : r₀ ≤ L)
    (x₀ : Fin D → ZMod L)
    (A : Matrix (periodicCube D L r₀ x₀ → S) (periodicCube D L r₀ x₀ → S) R)
    (B : Finset (Fin D → ZMod L)) :
    (single r₀ x₀ A).toLocalMatrix B =
      if h : periodicCube D L r₀ x₀ ⊆ B then inclusion h A else 0 := by
  rw [toLocalMatrix_def, Finset.sum_eq_single ⟨r₀, Finset.mem_Icc.2 ⟨h1₀, hL₀⟩⟩]
  · rw [Finset.sum_eq_single x₀]
    · simp
    · intro x _ hx
      rw [single_term_of_ne h1₀ hL₀ A (Or.inr hx)]
      split_ifs <;> simp
    · simp
  · intro r _ hr
    refine Finset.sum_eq_zero fun x _ => ?_
    have hne : r.val ≠ r₀ := fun h => hr (Subtype.ext h)
    rw [single_term_of_ne (Finset.mem_Icc.1 r.property).1 (Finset.mem_Icc.1 r.property).2 A
      (Or.inl hne)]
    split_ifs <;> simp
  · simp

/-- Scales whose terms supported in `B` all vanish may be omitted from `O.toLocalMatrix B`. -/
theorem toLocalMatrix_eq_sum_filter (O : LocalDecomposition R D L S)
    (B : Finset (Fin D → ZMod L)) (p : ℕ → Prop) [DecidablePred p]
    (hp : ∀ r (h1 : 1 ≤ r) (hL : r ≤ L), ¬ p r →
      ∀ x, periodicCube D L r x ⊆ B → O.term r h1 hL x = 0) :
    O.toLocalMatrix B =
      ∑ r ∈ (Finset.Icc 1 L).attach.filter fun r => p r.val, ∑ x : Fin D → ZMod L,
        if h : periodicCube D L r.val x ⊆ B then
          inclusion h (O.term r.val (Finset.mem_Icc.1 r.property).1
            (Finset.mem_Icc.1 r.property).2 x)
        else 0 := by
  rw [toLocalMatrix_def]
  exact (Finset.sum_filter_of_ne fun r _ hne => by
    by_contra hnp
    exact hne (Finset.sum_eq_zero fun x _ => by
      split_ifs with hB
      · rw [hp r.val (Finset.mem_Icc.1 r.property).1 (Finset.mem_Icc.1 r.property).2 hnp x hB,
          map_zero]
      · rfl)).symm

/-- Including the local operator sum `O.toLocalMatrix B` into a larger region `C` agrees with
evaluating the restricted decomposition `O.restrict B` on `C`. -/
theorem inclusion_toLocalMatrix (O : LocalDecomposition R D L S)
    {B C : Finset (Fin D → ZMod L)} (hBC : B ⊆ C) :
    inclusion hBC (O.toLocalMatrix B) = (O.restrict B).toLocalMatrix C := by
  rw [toLocalMatrix_def, map_sum, toLocalMatrix_def]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hB : periodicCube D L r.val x ⊆ B
  · simp [hB, hB.trans hBC, inclusion_inclusion]
  · by_cases hC : periodicCube D L r.val x ⊆ C <;> simp [hB, hC]

/-- The full-volume operator `∑_{1 ≤ r ≤ L} ∑_x ι_{A(r, x)} O(r, x)`, defined as
`O.toLocalMatrix Finset.univ`. -/
def toMatrix (O : LocalDecomposition R D L S) :
    Matrix (↥(Finset.univ : Finset (Fin D → ZMod L)) → S)
      (↥(Finset.univ : Finset (Fin D → ZMod L)) → S) R :=
  O.toLocalMatrix Finset.univ

/-- Evaluating `O.toLocalMatrix` on the full torus `Finset.univ` recovers `O.toMatrix`. -/
@[simp]
theorem toLocalMatrix_univ (O : LocalDecomposition R D L S) :
    O.toLocalMatrix Finset.univ = O.toMatrix :=
  (rfl)

theorem toMatrix_def (O : LocalDecomposition R D L S) :
    O.toMatrix =
      ∑ r ∈ (Finset.Icc 1 L).attach, ∑ x : Fin D → ZMod L,
        inclusion (Finset.subset_univ (periodicCube D L r.val x))
          (O.term r.val (Finset.mem_Icc.1 r.property).1 (Finset.mem_Icc.1 r.property).2 x) := by
  simp [toMatrix, toLocalMatrix_def]

theorem toMatrix_ofFun (f : (r : ℕ) → (x : Fin D → ZMod L) →
    Matrix (periodicCube D L r x → S) (periodicCube D L r x → S) R) :
    (ofFun f).toMatrix =
      ∑ r ∈ Finset.Icc 1 L, ∑ x : Fin D → ZMod L,
        inclusion (Finset.subset_univ (periodicCube D L r x)) (f r x) := by
  rw [toMatrix_def, ← Finset.sum_attach (Finset.Icc 1 L)]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun x _ => by simp

@[simp]
theorem toMatrix_zero : (0 : LocalDecomposition R D L S).toMatrix = 0 :=
  toLocalMatrix_zero Finset.univ

theorem toMatrix_add (O₁ O₂ : LocalDecomposition R D L S) :
    (O₁ + O₂).toMatrix = O₁.toMatrix + O₂.toMatrix :=
  toLocalMatrix_add O₁ O₂ Finset.univ

theorem toMatrix_neg {R' : Type*} [CommRing R'] [StarRing R'] (O : LocalDecomposition R' D L S) :
    (-O).toMatrix = -O.toMatrix :=
  toLocalMatrix_neg O Finset.univ

theorem toMatrix_sub {R' : Type*} [CommRing R'] [StarRing R']
    (O₁ O₂ : LocalDecomposition R' D L S) :
    (O₁ - O₂).toMatrix = O₁.toMatrix - O₂.toMatrix :=
  toLocalMatrix_sub O₁ O₂ Finset.univ

theorem toMatrix_smul {α : Type*} [SMul α R] [IsScalarTower α R R]
    (c : α) (O : LocalDecomposition R D L S) :
    (c • O).toMatrix = c • O.toMatrix :=
  toLocalMatrix_smul c O Finset.univ

theorem toMatrix_sum {ι : Type*} (s : Finset ι) (f : ι → LocalDecomposition R D L S) :
    (∑ i ∈ s, f i).toMatrix = ∑ i ∈ s, (f i).toMatrix :=
  toLocalMatrix_sum s f Finset.univ

theorem toMatrix_star (O : LocalDecomposition R D L S) :
    (star O).toMatrix = O.toMatrixᴴ :=
  toLocalMatrix_star O Finset.univ

theorem toMatrix_single (r₀ : ℕ) (h1₀ : 1 ≤ r₀) (hL₀ : r₀ ≤ L)
    (x₀ : Fin D → ZMod L)
    (A : Matrix (periodicCube D L r₀ x₀ → S) (periodicCube D L r₀ x₀ → S) R) :
    (single r₀ x₀ A).toMatrix =
      inclusion (Finset.subset_univ (periodicCube D L r₀ x₀)) A := by
  rw [← toLocalMatrix_univ, toLocalMatrix_single r₀ h1₀ hL₀, dite_eq_left (Finset.subset_univ _)]

theorem toMatrix_truncate_add_tail (O : LocalDecomposition R D L S) (m : ℕ) :
    (O.truncate m).toMatrix + (O.tail m).toMatrix = O.toMatrix := by
  rw [← toMatrix_add, truncate_add_tail]

theorem IsHermitian.isHermitian_toMatrix {O : LocalDecomposition R D L S} (hO : O.IsHermitian) :
    O.toMatrix.IsHermitian :=
  hO.isHermitian_toLocalMatrix Finset.univ

theorem IsSkewHermitian.conjTranspose_toMatrix {R' : Type*} [CommRing R'] [StarRing R']
    {O : LocalDecomposition R' D L S} (hO : O.IsSkewHermitian) :
    O.toMatrixᴴ = -O.toMatrix :=
  hO.conjTranspose_toLocalMatrix Finset.univ

/-- Scales whose terms all vanish may be omitted from `O.toMatrix`. -/
theorem toMatrix_eq_sum_filter (O : LocalDecomposition R D L S) (p : ℕ → Prop) [DecidablePred p]
    (hp : ∀ r (h1 : 1 ≤ r) (hL : r ≤ L), ¬ p r → ∀ x, O.term r h1 hL x = 0) :
    O.toMatrix =
      ∑ r ∈ (Finset.Icc 1 L).attach.filter fun r => p r.val, ∑ x : Fin D → ZMod L,
        inclusion (Finset.subset_univ (periodicCube D L r.val x))
          (O.term r.val (Finset.mem_Icc.1 r.property).1 (Finset.mem_Icc.1 r.property).2 x) := by
  rw [← toLocalMatrix_univ, O.toLocalMatrix_eq_sum_filter Finset.univ p
    fun r h1 hL hnp x _ => hp r h1 hL hnp x]
  simp only [Finset.subset_univ, ↓reduceDIte]

/-- Including the local operator sum `O.toLocalMatrix B` into the full-volume algebra agrees with
evaluating the restricted decomposition `O.restrict B` at full volume. -/
theorem inclusion_toLocalMatrix_univ (O : LocalDecomposition R D L S)
    (B : Finset (Fin D → ZMod L)) :
    inclusion (Finset.subset_univ B) (O.toLocalMatrix B) = (O.restrict B).toMatrix := by
  rw [inclusion_toLocalMatrix, toLocalMatrix_univ]

/-- Padding every term with `q + 2 ≤ L` into its one-site collar preserves the full-volume sum of
the truncated decomposition `O.truncate (L - 2)`. -/
theorem toMatrix_padOneCollar (O : LocalDecomposition R D L S) :
    O.padOneCollar.toMatrix = (O.truncate (L - 2)).toMatrix := by
  rw [O.padOneCollar.toMatrix_eq_sum_filter (3 ≤ ·) fun r h1 hL hr z =>
        padOneCollar_term_of_lt O h1 hL (lt_of_not_ge hr) z,
      (O.truncate (L - 2)).toMatrix_eq_sum_filter (· ≤ L - 2) fun r h1 hL hr z => by
        simp [hr]]
  refine Finset.sum_bij'
    (fun r hr => ⟨r.val - 2, Finset.mem_Icc.2
      ⟨by have := (Finset.mem_filter.1 hr).2; omega,
       by have := (Finset.mem_Icc.1 r.property).2; omega⟩⟩)
    (fun q hq => ⟨q.val + 2, Finset.mem_Icc.2
      ⟨by have := (Finset.mem_Icc.1 q.property).1; omega,
       by have := (Finset.mem_filter.1 hq).2; have := (Finset.mem_Icc.1 q.property).1; omega⟩⟩)
    (fun r hr => Finset.mem_filter.2 ⟨Finset.mem_attach _ _, by
      dsimp only; have := (Finset.mem_filter.1 hr).2; have := (Finset.mem_Icc.1 r.property).2
      omega⟩)
    (fun q _ => Finset.mem_filter.2 ⟨Finset.mem_attach _ _, by
      dsimp only; have := (Finset.mem_Icc.1 q.property).1; omega⟩)
    (fun r hr => Subtype.ext (by dsimp only; have := (Finset.mem_filter.1 hr).2; omega))
    (fun q _ => Subtype.ext (by dsimp only; omega))
    fun r hr => ?_
  have h3 : 3 ≤ r.val := (Finset.mem_filter.1 hr).2
  have hrL : r.val ≤ L := (Finset.mem_Icc.1 r.property).2
  have hle : r.val - 2 ≤ L - 2 := by omega
  have hshift := Equiv.sum_comp (Equiv.addRight (1 : Fin D → ZMod L))
    fun x => inclusion (Finset.subset_univ (periodicCube D L (r.val - 2) x))
      (O.term (r.val - 2) (by omega) (by omega) x)
  calc ∑ z : Fin D → ZMod L, inclusion (Finset.subset_univ _)
          (O.padOneCollar.term r.val (Finset.mem_Icc.1 r.property).1 hrL z)
      = ∑ z : Fin D → ZMod L, inclusion (Finset.subset_univ _)
          (O.term (r.val - 2) (by omega) (by omega) (z + 1)) :=
        Finset.sum_congr rfl fun z _ => by simp [padOneCollar_term_of_le O h3 hrL z]
    _ = ∑ x : Fin D → ZMod L, inclusion (Finset.subset_univ _)
          (O.term (r.val - 2) (by omega) (by omega) x) := hshift
    _ = ∑ x : Fin D → ZMod L, inclusion (Finset.subset_univ _)
          ((O.truncate (L - 2)).term (r.val - 2) (by omega) (by omega) x) :=
        Finset.sum_congr rfl fun x _ => by simp only [truncate_term, hle, ite_true]

/-- If `O` is already truncated to scale `m` with `m + 2 ≤ L`, one-site collar padding preserves
its full-volume operator sum `O.toMatrix`. -/
theorem toMatrix_padOneCollar_of_truncate (O : LocalDecomposition R D L S) {m : ℕ}
    (hm : m + 2 ≤ L) (hO : O.truncate m = O) :
    O.padOneCollar.toMatrix = O.toMatrix := by
  rw [toMatrix_padOneCollar, ← hO, truncate_truncate, min_eq_left (by omega)]

end Sums

theorem toLocalMatrix_hermitianPart [Fintype S] [DecidableEq S]
    (O : LocalDecomposition ℂ D L S) (B : Finset (Fin D → ZMod L)) :
    O.hermitianPart.toLocalMatrix B = (2⁻¹ : ℂ) • (O.toLocalMatrix B + (O.toLocalMatrix B)ᴴ) := by
  rw [hermitianPart_eq, toLocalMatrix_smul, toLocalMatrix_add, toLocalMatrix_star]

theorem toLocalMatrix_skewHermitianPart [Fintype S] [DecidableEq S]
    (O : LocalDecomposition ℂ D L S) (B : Finset (Fin D → ZMod L)) :
    O.skewHermitianPart.toLocalMatrix B =
      (2⁻¹ : ℂ) • (O.toLocalMatrix B - (O.toLocalMatrix B)ᴴ) := by
  rw [skewHermitianPart_eq, toLocalMatrix_smul, toLocalMatrix_sub, toLocalMatrix_star]

theorem toMatrix_hermitianPart [Fintype S] [DecidableEq S] (O : LocalDecomposition ℂ D L S) :
    O.hermitianPart.toMatrix = (2⁻¹ : ℂ) • (O.toMatrix + O.toMatrixᴴ) :=
  toLocalMatrix_hermitianPart O Finset.univ

theorem toMatrix_skewHermitianPart [Fintype S] [DecidableEq S] (O : LocalDecomposition ℂ D L S) :
    O.skewHermitianPart.toMatrix = (2⁻¹ : ℂ) • (O.toMatrix - O.toMatrixᴴ) :=
  toLocalMatrix_skewHermitianPart O Finset.univ

end Basic

end LocalDecomposition

end TauCeti.QuantumSpin
