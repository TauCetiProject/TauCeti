/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.LieRinehartAlgebra.Defs
public import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree
import TauCeti.Data.Finsupp.Order
import TauCeti.RingTheory.Derivation.MapCoeffs

/-!
# The PBW representation of a Lie–Rinehart algebra on a polynomial algebra

Let `(A, L)` be a Lie–Rinehart algebra whose `A`-module `L` is free with a basis `b` indexed by a
linearly ordered type `ι`, and let `S = A[zᵢ | i ∈ ι]` be the polynomial algebra on the same index
set. This file constructs the representation of `L` on `S` that proves the linear-independence half
of the Poincaré--Birkhoff--Witt theorem: a Lie algebra homomorphism

`b.lieRinehartPolynomialRep R : L →ₗ⁅R⁆ Module.End R S`

which is `A`-linear in `L`, satisfies the Leibniz rule `x (a p) = a (x p) + ⁅x, a⁆ p`, and is such
that

* `bᵢ` acts on a monomial `z^σ` all of whose variables are at least `i` by multiplication by
  `zᵢ`;
* every `x : L` acts on a polynomial of total degree at most `d` as multiplication by the linear
  form `zₓ = ∑ᵢ (b.repr x i) zᵢ`, up to an error of total degree at most `d`.

A Lie algebra `L` over `R` is the case `A = R` with zero anchor; the resulting representation is
`b.pbwPolynomialRep : L →ₗ⁅R⁆ Module.End R S`, and its operators are `R`-linear on `S`.

Given a word `x₁ ⋯ xₙ` in `L`, the induced action of the enveloping algebra therefore sends `1` to
`zₓ₁ ⋯ zₓₙ` up to lower-degree terms, and sends an ordered monomial `bᵢ₁ ⋯ bᵢₙ` (`i₁ ≤ ⋯ ≤ iₙ`) to
the monomial `zᵢ₁ ⋯ zᵢₙ` exactly. This is what separates the graded pieces of the PBW filtration
from each other.

## The construction

The action of `x` is written `D_x + g x`, where `D_x` differentiates coefficients through the anchor
and `g : L → S → S` is `A`-bilinear. Since `D_x` kills the monomials `z^σ`, the value of `g bₗ` on
`z^σ` is the action of `bₗ` on it, and this is defined by induction on the degree of `σ`. If every
variable of `σ` is at least `l`, it is multiplication by `zₗ`. Otherwise `σ = eμ + τ` where `μ` is
the least variable of `σ` and `μ < l`, and the value is forced by the commutator relation that the
representation must satisfy:

`bₗ · z^σ = zμ zₗ z^τ + bμ · (bₗ · z^τ - zₗ z^τ) + ⁅bₗ, bμ⁆ · z^τ`,

where all actions on the right are on polynomials of degree less than that of `σ`. The induction
is carried out by iterating a single step on bilinear maps `L → S → S`; the iterates agree on
polynomials of degree at most `n` from the `n`-th one onwards, and their limit is `g`.
Verifying that the result is a Lie algebra homomorphism is again an induction on degree, whose
only nontrivial case uses the Jacobi identity. It suffices to test the commutator relation on basis
vectors and monomials, because its defect is `A`-linear in all three variables.

## Main definitions and results

* `Module.Basis.lieRinehartPolynomialRep`: the representation of a Lie–Rinehart algebra, with
  `Module.Basis.lieRinehartPolynomialRep_smul` and
  `Module.Basis.lieRinehartPolynomialRep_apply_smul` its linearity in `L` and its Leibniz rule.
* `Module.Basis.pbwPolynomialRep`: the representation of a Lie algebra.
* `Module.Basis.lieRinehartPolynomialRep_basis_monomial_one_of_le`,
  `Module.Basis.pbwPolynomialRep_basis_monomial_of_le`: the action of `bₗ` on a monomial in
  variables at least `l` is multiplication by `zₗ`.
* `Module.Basis.lieRinehartPolynomialRep_sub_mul_mem_restrictTotalDegree`,
  `Module.Basis.pbwPolynomialRep_sub_mul_mem_restrictTotalDegree`: up to terms of total degree at
  most `d`, the action on a polynomial of total degree at most `d` is multiplication by the
  corresponding linear form.
* `Module.Basis.lieRinehartPolynomialRep_mem_restrictTotalDegree`,
  `Module.Basis.pbwPolynomialRep_mem_restrictTotalDegree`: the action raises total degree by at
  most one.

## References

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, Chapter V, §17.4,
  Lemma A, whose proof for Lie algebras this file follows.
* G. S. Rinehart, *Differential forms on general commutative algebras*, Trans. Amer. Math. Soc. 108
  (1963), 195–222, §3, for the theorem on Lie–Rinehart algebras that the representation proves.
* N. Bourbaki, *Lie Groups and Lie Algebras*, Chapter I, §2.7.
-/

public section

open MvPolynomial

universe u v w

namespace Module.Basis

variable {A : Type u} {L : Type v} {ι : Type w}

local notation "S" => MvPolynomial ι A

local notation "S≤" => MvPolynomial.restrictTotalDegree ι A

attribute [local instance 100] LieRing.ofAssociativeRing

namespace PBWPolynomialRep

/-! ### Monomial bookkeeping -/

-- Keep the split-off variable first so Mathlib normalizes its monomial directly.
attribute [local simp] monomial_single_add

/-! ### Multiplication by the linear form -/

section Semiring

variable [CommSemiring A] [AddCommMonoid L] [Module A L] (b : Basis ι A L)

/-- Multiplication by the linear form `zₓ = b.constr A X x`. -/
private noncomputable def naive : L →ₗ[A] S →ₗ[A] S :=
  (LinearMap.mul A S).comp (b.constr A X)

private theorem naive_apply (x : L) (p : S) : naive b x p = b.constr A X x * p :=
  rfl

end Semiring

section DegreeBound

variable [CommRing A] [AddCommGroup L] [Module A L] (b : Basis ι A L)

/-- The degree estimate `g x p - zₓ p ∈ S≤ d` for `p ∈ S≤ d`, in every degree. -/
private def DegreeBound (g : L →ₗ[A] S →ₗ[A] S) : Prop :=
  ∀ (d : ℕ) (x : L) (p : S), p ∈ (S≤ d) → g x p - b.constr A X x * p ∈ S≤ d

private theorem DegreeBound.mem {g : L →ₗ[A] S →ₗ[A] S} (hg : DegreeBound b g) {d : ℕ} (x : L)
    {p : S} (hp : p ∈ S≤ d) : g x p ∈ S≤ (d + 1) := by
  have := Submodule.add_mem _ (restrictTotalDegree_mono ι A (Nat.le_succ d) (hg d x p hp))
    (b.constr_X_mul_mem_restrictTotalDegree x hp)
  rwa [sub_add_cancel] at this

end DegreeBound

/-! ### The action on coefficients -/

section CoeffAct

variable [CommRing A] [LieRing L] [Module A L] [LieRingModule L A] [LieRinehartRing A L]

/-- The derivation of the polynomial algebra through which `x : L` acts on coefficients. -/
private noncomputable def coeffAct (x : L) : Derivation ℤ S S :=
  haveI : LieRinehartAlgebra ℤ A L := {}
  (LieRinehartAlgebra.anchor ℤ A L x).mapCoeffsToMvPolynomial

private theorem coeff_coeffAct (x : L) (p : S) (σ : ι →₀ ℕ) :
    (coeffAct x p).coeff σ = ⁅x, p.coeff σ⁆ := by
  simp [coeffAct]

private theorem coeffAct_monomial_one (x : L) (σ : ι →₀ ℕ) :
    coeffAct x (monomial σ 1 : S) = 0 := by
  simp [coeffAct]

private theorem coeffAct_mem {d : ℕ} (x : L) {p : S} (hp : p ∈ S≤ d) : coeffAct x p ∈ S≤ d :=
  (mem_restrictTotalDegree ι d _).2 <|
    (Finset.sup_mono (Derivation.support_mapCoeffsToMvPolynomial_subset _ p)).trans
      ((mem_restrictTotalDegree ι d p).1 hp)

/-- The operator `p ↦ x(p) + g x p` attached to a bilinear map `g`, where `x` acts on the
coefficients of `p`. -/
private noncomputable def op (g : L →ₗ[A] S →ₗ[A] S) : L →+ S →+ S where
  toFun x := (coeffAct x).toLinearMap.toAddMonoidHom + (g x).toAddMonoidHom
  map_zero' := AddMonoidHom.ext fun p ↦ MvPolynomial.ext _ _ fun σ ↦ by simp [coeff_coeffAct]
  map_add' x y := AddMonoidHom.ext fun p ↦ MvPolynomial.ext _ _ fun σ ↦ by
    simp [coeff_coeffAct]; ring

private theorem op_apply (g : L →ₗ[A] S →ₗ[A] S) (x : L) (p : S) :
    op g x p = coeffAct x p + g x p :=
  rfl

private theorem op_monomial_one (g : L →ₗ[A] S →ₗ[A] S) (x : L) (σ : ι →₀ ℕ) :
    op g x (monomial σ 1) = g x (monomial σ 1) := by
  rw [op_apply, coeffAct_monomial_one, zero_add]

private theorem op_smul_left (g : L →ₗ[A] S →ₗ[A] S) (a : A) (x : L) (p : S) :
    op g (a • x) p = a • op g x p := by
  ext σ
  simp [op_apply, coeff_coeffAct]

private theorem op_smul_right (g : L →ₗ[A] S →ₗ[A] S) (x : L) (a : A) (p : S) :
    op g x (a • p) = a • op g x p + ⁅x, a⁆ • p := by
  ext σ
  simp only [op_apply, coeff_coeffAct, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_smul,
    add_apply, smul_apply, smul_eq_mul, map_smul,
    LieRinehartRing.leibniz_mul_right]
  ring

private theorem DegreeBound.op_mem {b : Basis ι A L} {g : L →ₗ[A] S →ₗ[A] S}
    (hg : DegreeBound b g) {d : ℕ} (x : L) {p : S} (hp : p ∈ S≤ d) : op g x p ∈ S≤ (d + 1) :=
  Submodule.add_mem _ (restrictTotalDegree_mono ι A (Nat.le_succ d) (coeffAct_mem x hp))
    (hg.mem b x hp)

end CoeffAct

variable [CommRing A] [LinearOrder ι] [LieRing L] [Module A L] [LieRingModule L A]
  [LieRinehartRing A L] (b : Basis ι A L)

/-! ### The inductive step -/

/-- One step of the inductive construction: from an action `g`, valid in degrees below that of
`σ`, define the action of `bₗ` on `z^σ`. -/
private noncomputable def step (g : L →ₗ[A] S →ₗ[A] S) : L →ₗ[A] S →ₗ[A] S :=
  b.constr A fun l ↦ (basisMonomials ι A).constr A fun σ ↦
    if h : ∀ i ∈ σ.support, l ≤ i then X l * monomial σ 1
    else
      let μ := σ.support.min' (by
        push Not at h
        obtain ⟨i, hi, -⟩ := h
        exact ⟨i, hi⟩)
      let τ := σ - Finsupp.single μ 1
      X μ * X l * monomial τ 1 + op g (b μ) (g (b l) (monomial τ 1) - X l * monomial τ 1) +
        g ⁅b l, b μ⁆ (monomial τ 1)

private theorem step_of_le (g : L →ₗ[A] S →ₗ[A] S) {l : ι} {σ : ι →₀ ℕ}
    (h : ∀ i ∈ σ.support, l ≤ i) : step b g (b l) (monomial σ 1) = X l * monomial σ 1 := by
  have hσ : (monomial σ 1 : S) = basisMonomials ι A σ := by simp
  rw [step, Basis.constr_basis, hσ, Basis.constr_basis, dite_eq_left_of_eq_true (eq_true h), hσ]

private theorem step_of_lt (g : L →ₗ[A] S →ₗ[A] S) {l μ : ι} {τ : ι →₀ ℕ} (hμl : μ < l)
    (hμτ : ∀ i ∈ τ.support, μ ≤ i) :
    step b g (b l) (monomial (Finsupp.single μ 1 + τ) 1) =
      X μ * X l * monomial τ 1 + op g (b μ) (g (b l) (monomial τ 1) - X l * monomial τ 1) +
        g ⁅b l, b μ⁆ (monomial τ 1) := by
  have hμ : μ ∈ (Finsupp.single μ 1 + τ).support := by simp
  have h : ¬ ∀ i ∈ (Finsupp.single μ 1 + τ).support, l ≤ i :=
    fun h ↦ (h μ hμ).not_gt hμl
  have hσ : (monomial (Finsupp.single μ 1 + τ) 1 : S) =
      basisMonomials ι A (Finsupp.single μ 1 + τ) := by simp
  rw [step, Basis.constr_basis, hσ, Basis.constr_basis,
    dite_eq_right_of_eq_false (eq_false h)]
  have hmin : (Finsupp.single μ 1 + τ).support.min' ⟨μ, hμ⟩ = μ :=
    le_antisymm (Finset.min'_le _ _ hμ)
      (Finset.le_min' _ _ _ (by simpa [Finsupp.support_add_eq_union] using hμτ))
  simp only [hmin, add_tsub_cancel_left]

private theorem degreeBound_step {g : L →ₗ[A] S →ₗ[A] S} (hg : DegreeBound b g) :
    DegreeBound b (step b g) := by
  intro d x p hp
  refine b.apply_mem_of_monomial_degree_le (step b g - naive b) _ d (fun l σ hσ ↦ ?_) x hp
  rw [LinearMap.sub_apply, LinearMap.sub_apply, naive_apply, Basis.constr_basis]
  by_cases h : ∀ i ∈ σ.support, l ≤ i
  · rw [step_of_le b g h, sub_self]
    exact Submodule.zero_mem _
  obtain ⟨μ, τ, hμl, hμτ, rfl⟩ := σ.exists_eq_single_add_of_not_forall_le h
  have hτ : τ.degree + 1 ≤ d := by simpa [Nat.one_add] using hσ
  have hX : X μ * X l * monomial τ 1 + op g (b μ) (g (b l) (monomial τ 1) - X l * monomial τ 1) +
        g ⁅b l, b μ⁆ (monomial τ 1) - X l * (X μ * monomial τ 1) =
      op g (b μ) (g (b l) (monomial τ 1) - X l * monomial τ 1) + g ⁅b l, b μ⁆ (monomial τ 1) := by
    ring
  rw [step_of_lt b g hμl hμτ]
  simp only [monomial_single_add, pow_one]
  rw [hX]
  have hτmem : (monomial τ 1 : S) ∈ S≤ τ.degree := monomial_mem_restrictTotalDegree le_rfl 1
  refine restrictTotalDegree_mono ι A hτ
    (Submodule.add_mem _ (hg.op_mem _ ?_) (hg.mem b _ hτmem))
  have := hg _ (b l) _ hτmem
  rwa [Basis.constr_basis] at this

/-- `step` only looks one degree down: actions agreeing in degree at most `d` give the same next
step in degree at most `d + 1`. -/
private theorem step_congr {g g' : L →ₗ[A] S →ₗ[A] S} (hg : DegreeBound b g) {d : ℕ}
    (hgg' : ∀ (x : L) (p : S), p ∈ (S≤ d) → g x p = g' x p) (x : L) {p : S}
    (hp : p ∈ S≤ (d + 1)) : step b g x p = step b g' x p := by
  rw [← sub_eq_zero, ← LinearMap.sub_apply, ← LinearMap.sub_apply, ← Submodule.mem_bot A]
  refine b.apply_mem_of_monomial_degree_le (step b g - step b g') ⊥ (d + 1)
    (fun l σ hσ ↦ ?_) x hp
  rw [LinearMap.sub_apply, LinearMap.sub_apply, Submodule.mem_bot, sub_eq_zero]
  by_cases h : ∀ i ∈ σ.support, l ≤ i
  · rw [step_of_le b g h, step_of_le b g' h]
  obtain ⟨μ, τ, hμl, hμτ, rfl⟩ := σ.exists_eq_single_add_of_not_forall_le h
  have hτmem : (monomial τ 1 : S) ∈ S≤ d :=
    monomial_mem_restrictTotalDegree (by simpa [Nat.one_add] using hσ) 1
  have hq : g (b l) (monomial τ 1) - X l * monomial τ 1 ∈ S≤ d := by
    have := hg d (b l) _ hτmem
    rwa [Basis.constr_basis] at this
  rw [step_of_lt b g hμl hμτ, step_of_lt b g' hμl hμτ, op_apply, op_apply, hgg' _ _ hq,
    hgg' _ _ hτmem, hgg' _ _ hτmem]

/-- The iterates of `step`, starting from multiplication by the linear form. -/
private noncomputable def approx : ℕ → L →ₗ[A] S →ₗ[A] S
  | 0 => naive b
  | n + 1 => step b (approx n)

private theorem degreeBound_approx (n : ℕ) : DegreeBound b (approx b n) := by
  induction n with
  | zero =>
      intro d x p _
      rw [approx, naive_apply, sub_self]
      exact Submodule.zero_mem _
  | succ n ih => exact degreeBound_step b ih

private theorem approx_succ_eq (n : ℕ) (x : L) {p : S} (hp : p ∈ S≤ n) :
    approx b (n + 1) x p = approx b n x p := by
  induction n generalizing x p with
  | zero =>
      rw [← sub_eq_zero, ← LinearMap.sub_apply, ← LinearMap.sub_apply, ← Submodule.mem_bot A]
      refine b.apply_mem_of_monomial_degree_le (approx b 1 - approx b 0) ⊥ 0
        (fun l σ hσ ↦ ?_) x hp
      rw [LinearMap.sub_apply, LinearMap.sub_apply, Submodule.mem_bot, sub_eq_zero]
      have hσ : σ = 0 := (Finsupp.degree_eq_zero_iff σ).1 (Nat.le_zero.1 hσ)
      subst hσ
      rw [approx, approx, step_of_le b _ (by simp), naive_apply, Basis.constr_basis]
  | succ n ih => exact step_congr b (degreeBound_approx b (n + 1)) ih x hp

private theorem approx_add_eq (n k : ℕ) (x : L) {p : S} (hp : p ∈ S≤ n) :
    approx b (n + k) x p = approx b n x p := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [← add_assoc,
        approx_succ_eq b _ x (restrictTotalDegree_mono ι A (Nat.le_add_right n k) hp), ih]

/-! ### The limit action -/

/-- The limit of the iterates: on monomials of degree `n`, the `n`-th iterate. -/
private noncomputable def act : L →ₗ[A] S →ₗ[A] S :=
  b.constr A fun l ↦ (basisMonomials ι A).constr A fun σ ↦ approx b σ.degree (b l) (monomial σ 1)

private theorem act_eq_approx {d n : ℕ} (hdn : d ≤ n) (x : L) {p : S} (hp : p ∈ S≤ d) :
    act b x p = approx b n x p := by
  rw [← sub_eq_zero, ← LinearMap.sub_apply, ← LinearMap.sub_apply, ← Submodule.mem_bot A]
  refine b.apply_mem_of_monomial_degree_le (act b - approx b n) ⊥ d (fun l σ hσ ↦ ?_) x hp
  have hσb : (monomial σ 1 : S) = basisMonomials ι A σ := by simp
  rw [LinearMap.sub_apply, LinearMap.sub_apply, Submodule.mem_bot, sub_eq_zero, act,
    Basis.constr_basis, hσb, Basis.constr_basis, ← hσb]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (hσ.trans hdn)
  exact (approx_add_eq b _ k _ (monomial_mem_restrictTotalDegree le_rfl 1)).symm

private theorem act_sub_mem {d : ℕ} (x : L) {p : S} (hp : p ∈ S≤ d) :
    act b x p - b.constr A X x * p ∈ S≤ d := by
  rw [act_eq_approx b le_rfl x hp]
  exact degreeBound_approx b d d x p hp

private theorem degreeBound_act : DegreeBound b (act b) :=
  fun _ x _ hp ↦ act_sub_mem b x hp

private theorem act_of_le {l : ι} {σ : ι →₀ ℕ} (h : ∀ i ∈ σ.support, l ≤ i) :
    act b (b l) (monomial σ 1) = X l * monomial σ 1 := by
  rw [act_eq_approx b (Nat.le_succ _) _ (monomial_mem_restrictTotalDegree le_rfl 1), approx,
    step_of_le b _ h]

private theorem op_act_of_le {l : ι} {σ : ι →₀ ℕ} (h : ∀ i ∈ σ.support, l ≤ i) :
    op (act b) (b l) (monomial σ 1) = X l * monomial σ 1 := by
  rw [op_monomial_one, act_of_le b h]

private theorem op_act_of_lt {l μ : ι} {τ : ι →₀ ℕ} (hμl : μ < l)
    (hμτ : ∀ i ∈ τ.support, μ ≤ i) :
    op (act b) (b l) (monomial (Finsupp.single μ 1 + τ) 1) =
      X μ * X l * monomial τ 1 +
          op (act b) (b μ) (op (act b) (b l) (monomial τ 1) - X l * monomial τ 1) +
        op (act b) ⁅b l, b μ⁆ (monomial τ 1) := by
  have hτmem : (monomial τ 1 : S) ∈ S≤ τ.degree := monomial_mem_restrictTotalDegree le_rfl 1
  have hq : approx b τ.degree (b l) (monomial τ 1) - X l * monomial τ 1 ∈ S≤ τ.degree := by
    have := degreeBound_approx b τ.degree τ.degree (b l) _ hτmem
    rwa [Basis.constr_basis] at this
  simp only [op_monomial_one]
  rw [act_eq_approx b le_rfl _
      (monomial_mem_restrictTotalDegree (s := Finsupp.single μ 1 + τ) le_rfl 1), map_add,
    Finsupp.degree_single, add_comm 1 τ.degree, approx, step_of_lt b _ hμl hμτ,
    act_eq_approx b le_rfl _ hτmem, act_eq_approx b le_rfl _ hτmem, op_apply, op_apply,
    act_eq_approx b le_rfl _ hq]

/-- The defining case of the commutator relation: `μ < l` and `μ` is at most every variable
of `τ`. -/
private theorem act_comm_of_lt {l μ : ι} {τ : ι →₀ ℕ} (hμl : μ < l)
    (hμτ : ∀ i ∈ τ.support, μ ≤ i) :
    op (act b) (b l) (op (act b) (b μ) (monomial τ 1)) =
      op (act b) (b μ) (op (act b) (b l) (monomial τ 1)) +
        op (act b) ⁅b l, b μ⁆ (monomial τ 1) := by
  have hμ : op (act b) (b μ) (X l * monomial τ 1) = X μ * X l * monomial τ 1 := by
    have h := op_act_of_le b (l := μ) (σ := Finsupp.single l 1 + τ)
      (by simpa [Finsupp.support_add_eq_union] using And.intro hμl.le hμτ)
    simpa [mul_assoc] using h
  have h := op_act_of_lt b hμl hμτ
  simp only [monomial_single_add, pow_one] at h
  rw [op_act_of_le b hμτ, h, map_sub, hμ]
  abel

/-! ### The commutator relation -/

/-- The commutator relation for the action, in total degree at most `d`. -/
private def CommRel (d : ℕ) : Prop :=
  ∀ (x y : L) (p : S), p ∈ (S≤ d) →
    op (act b) x (op (act b) y p) = op (act b) y (op (act b) x p) + op (act b) ⁅x, y⁆ p

/-- The expansion of `bₗ bₘ z^τ` when the least variable `ν` of `τ` is less than both `l` and `m`,
assuming the commutator relation one degree down. -/
private theorem act_act_eq_of_lt {l m ν : ι} {Ψ : ι →₀ ℕ} (hνl : ν < l) (hνm : ν < m)
    (hνΨ : ∀ i ∈ Ψ.support, ν ≤ i) (ih : CommRel b Ψ.degree) :
    op (act b) (b l) (op (act b) (b m) (monomial (Finsupp.single ν 1 + Ψ) 1)) =
      op (act b) (b ν) (op (act b) (b l) (op (act b) (b m) (monomial Ψ 1))) +
        op (act b) ⁅b l, b ν⁆ (op (act b) (b m) (monomial Ψ 1)) +
        op (act b) ⁅b m, b ν⁆ (op (act b) (b l) (monomial Ψ 1)) +
        op (act b) ⁅b l, ⁅b m, b ν⁆⁆ (monomial Ψ 1) := by
  have hΨ : (monomial Ψ 1 : S) ∈ S≤ Ψ.degree := monomial_mem_restrictTotalDegree le_rfl 1
  -- `bₘ z^Ψ` is the monomial `zₘ z^Ψ` up to an error `w` of degree at most that of `Ψ`.
  set w := op (act b) (b m) (monomial Ψ 1) - monomial (Finsupp.single m 1 + Ψ) 1 with hw
  have hwmem : w ∈ S≤ Ψ.degree := by
    rw [hw]
    simpa [Basis.constr_basis, op_monomial_one] using act_sub_mem b (b m) hΨ
  have hνΨm : ∀ i ∈ (Finsupp.single m 1 + Ψ).support, ν ≤ i :=
    by simpa [Finsupp.support_add_eq_union] using And.intro hνm.le hνΨ
  have hsplit : op (act b) (b m) (monomial Ψ 1) = monomial (Finsupp.single m 1 + Ψ) 1 + w := by
    rw [hw, add_sub_cancel]
  -- The commutator relation for `bₗ` and `bν` on `bₘ z^Ψ`.
  have hlν : op (act b) (b l) (op (act b) (b ν) (op (act b) (b m) (monomial Ψ 1))) =
      op (act b) (b ν) (op (act b) (b l) (op (act b) (b m) (monomial Ψ 1))) +
        op (act b) ⁅b l, b ν⁆ (op (act b) (b m) (monomial Ψ 1)) := by
    rw [hsplit]
    simp only [map_add]
    rw [act_comm_of_lt b hνl hνΨm, ih _ _ _ hwmem]
    abel
  simp only [monomial_single_add, pow_one]
  rw [← op_act_of_le b hνΨ,
    ih (b m) (b ν) _ hΨ, map_add, hlν, ih (b l) ⁅b m, b ν⁆ _ hΨ]
  abel

/-- The defect `(x, y, p) ↦ x(y p) - y(x p) - ⁅x, y⁆ p` of the commutator relation. It is linear
over `A` in each variable, although the action itself is only additive in `p`. -/
private noncomputable def defect : L →ₗ[A] L →ₗ[A] S →ₗ[A] S :=
  LinearMap.mk₂ A
    (fun x y ↦
      { toFun p := op (act b) x (op (act b) y p) - op (act b) y (op (act b) x p) -
          op (act b) ⁅x, y⁆ p
        map_add' p q := by simp only [map_add]; abel
        map_smul' a p := by
          simp only [op_smul_right, map_add, lie_lie, sub_smul, smul_sub, RingHom.id_apply]
          abel })
    (fun x₁ x₂ y ↦ by
      refine LinearMap.ext fun p ↦ ?_
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add, add_lie,
        add_apply]
      abel)
    (fun a x y ↦ by
      refine LinearMap.ext fun p ↦ ?_
      have h : ⁅a • x, y⁆ = a • ⁅x, y⁆ - ⁅y, a⁆ • x := by
        rw [← lie_skew, LieRinehartRing.leibniz_smul_right, ← lie_skew y x]
        module
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, h, map_sub,
        sub_apply, op_smul_left, op_smul_right, smul_sub]
      abel)
    (fun x y₁ y₂ ↦ by
      refine LinearMap.ext fun p ↦ ?_
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add, lie_add,
        add_apply]
      abel)
    (fun a x y ↦ by
      refine LinearMap.ext fun p ↦ ?_
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
        LieRinehartRing.leibniz_smul_right, map_add, add_apply, op_smul_left,
        op_smul_right, smul_sub]
      abel)

private theorem defect_apply (x y : L) (p : S) :
    defect b x y p =
      op (act b) x (op (act b) y p) - op (act b) y (op (act b) x p) - op (act b) ⁅x, y⁆ p :=
  rfl

private theorem commRel_of_basis {d : ℕ}
    (h : ∀ (l m : ι) (τ : ι →₀ ℕ), τ.degree ≤ d →
      op (act b) (b l) (op (act b) (b m) (monomial τ 1)) =
        op (act b) (b m) (op (act b) (b l) (monomial τ 1)) +
          op (act b) ⁅b l, b m⁆ (monomial τ 1)) :
    CommRel b d := by
  intro x y p hp
  have hx : ((defect b).flip y).flip p = 0 := b.ext fun l ↦ by
    rw [LinearMap.flip_apply, LinearMap.flip_apply, LinearMap.zero_apply, ← Submodule.mem_bot A]
    exact b.apply_mem_of_monomial_degree_le (defect b (b l)) ⊥ d
      (fun m τ hτ ↦ by simp [defect_apply, h l m τ hτ]) y hp
  have := LinearMap.congr_fun hx x
  rw [LinearMap.flip_apply, LinearMap.flip_apply, LinearMap.zero_apply, defect_apply, sub_sub,
    sub_eq_zero] at this
  exact this

/-- The commutator relation in total degree at most `d`, by strong induction on `d`. -/
private theorem commRel (d : ℕ) : CommRel b d := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  refine commRel_of_basis b fun l m τ hτ ↦ ?_
  -- the hard case: the least variable `ν` of `τ` is less than both `l` and `m`
  have hard : ∀ {l m : ι}, (¬ ∀ i ∈ τ.support, m ≤ i) → m < l →
      op (act b) (b l) (op (act b) (b m) (monomial τ 1)) =
        op (act b) (b m) (op (act b) (b l) (monomial τ 1)) +
          op (act b) ⁅b l, b m⁆ (monomial τ 1) := by
    intro l m hm hml
    obtain ⟨ν, Ψ, hνm, hνΨ, rfl⟩ := τ.exists_eq_single_add_of_not_forall_le hm
    have hΨ : Ψ.degree < d := by simp at hτ; omega
    have hνl := hνm.trans hml
    have ihΨ := ih _ hΨ
    have hΨmem : (monomial Ψ 1 : S) ∈ S≤ Ψ.degree := monomial_mem_restrictTotalDegree le_rfl 1
    -- Expand both `bₗ bₘ z^τ` and `bₘ bₗ z^τ`; the cross terms `⁅bₗ, bν⁆ bₘ z^Ψ` and
    -- `⁅bₘ, bν⁆ bₗ z^Ψ` cancel. Writing `z^τ = bν z^Ψ`, the commutator relation one degree down
    -- turns the right-hand side into `bν ⁅bₗ, bₘ⁆ z^Ψ + ⁅⁅bₗ, bₘ⁆, bν⁆ z^Ψ`, and the Jacobi
    -- identity matches the remaining double brackets.
    rw [act_act_eq_of_lt b hνl hνm hνΨ ihΨ, act_act_eq_of_lt b hνm hνl hνΨ ihΨ,
      monomial_single_add, pow_one, ← op_act_of_le b hνΨ,
      ihΨ ⁅b l, b m⁆ (b ν) _ hΨmem,
      ihΨ (b l) (b m) _ hΨmem, map_add, leibniz_lie (b l) (b m) (b ν), map_add,
      add_apply]
    abel
  rcases lt_trichotomy m l with hml | rfl | hlm
  · by_cases hm : ∀ i ∈ τ.support, m ≤ i
    · exact act_comm_of_lt b hml hm
    · exact hard hm hml
  · rw [lie_self, map_zero, zero_apply, add_zero]
  · by_cases hl : ∀ i ∈ τ.support, l ≤ i
    · rw [act_comm_of_lt b hlm hl, ← lie_skew, map_neg, neg_apply]
      abel
    · rw [hard hl hlm, ← lie_skew, map_neg, neg_apply]
      abel

end PBWPolynomialRep

open PBWPolynomialRep

section LieRinehart

variable {R : Type*} [CommRing R] [CommRing A] [Algebra R A] [LinearOrder ι] [LieRing L]
  [LieAlgebra R L] [Module A L] [LieRingModule L A] [LieRinehartRing A L]
  [LieRinehartAlgebra R A L] (b : Basis ι A L)

variable (R) in
/-- **The PBW representation of a Lie–Rinehart algebra.** For a Lie–Rinehart algebra `(A, L)` with
an `A`-basis `b` of `L` indexed by a linearly ordered type `ι`, the representation of `L` on the
polynomial algebra `A[zᵢ | i ∈ ι]` in which `bₗ` acts on a monomial with coefficient `1` in
variables at least `l` by multiplication by `zₗ`
(`Module.Basis.lieRinehartPolynomialRep_basis_monomial_one_of_le`). It is `A`-linear in `L` and
satisfies the Leibniz rule for the anchor
(`Module.Basis.lieRinehartPolynomialRep_smul`, `Module.Basis.lieRinehartPolynomialRep_apply_smul`),
and every element acts as multiplication by its linear form up to terms of no larger degree
(`Module.Basis.lieRinehartPolynomialRep_sub_mul_mem_restrictTotalDegree`). -/
noncomputable def lieRinehartPolynomialRep : L →ₗ⁅R⁆ Module.End R (MvPolynomial ι A) where
  toFun x :=
    { op (act b) x with
      map_smul' r p := by
        have hr : ⁅x, algebraMap R A r⁆ = 0 := by
          rw [← LieRinehartAlgebra.anchor_apply (R := R), Derivation.map_algebraMap]
        simpa [hr] using op_smul_right (act b) x (algebraMap R A r) p }
  map_add' x y := LinearMap.ext fun p ↦ by simp
  map_smul' r x := by
    refine LinearMap.ext fun p ↦ ?_
    simpa using op_smul_left (act b) (algebraMap R A r) x p
  map_lie' {x y} := by
    refine LinearMap.ext fun p ↦ ?_
    simpa [LieRing.of_associative_ring_bracket] using (sub_eq_of_eq_add'
      (commRel b p.totalDegree x y p ((mem_restrictTotalDegree ι _ p).2 le_rfl))).symm

private theorem lieRinehartPolynomialRep_apply (x : L) (p : MvPolynomial ι A) :
    b.lieRinehartPolynomialRep R x p = op (act b) x p :=
  rfl

/-- The representation is `A`-linear in the Lie–Rinehart algebra. -/
@[simp]
theorem lieRinehartPolynomialRep_smul (a : A) (x : L) :
    b.lieRinehartPolynomialRep R (a • x) = a • b.lieRinehartPolynomialRep R x :=
  LinearMap.ext fun p ↦ op_smul_left (act b) a x p

/-- The Leibniz rule for the action on a multiple of a polynomial. -/
@[simp]
theorem lieRinehartPolynomialRep_apply_smul (x : L) (a : A) (p : MvPolynomial ι A) :
    b.lieRinehartPolynomialRep R x (a • p) = a • b.lieRinehartPolynomialRep R x p + ⁅x, a⁆ • p :=
  op_smul_right (act b) x a p

/-- A basis vector `bₗ` acts on a monomial with coefficient `1`, all of whose variables are at
least `l`, as multiplication by the variable `zₗ`. -/
theorem lieRinehartPolynomialRep_basis_monomial_one_of_le {l : ι} {σ : ι →₀ ℕ}
    (h : ∀ i ∈ σ.support, l ≤ i) :
    b.lieRinehartPolynomialRep R (b l) (monomial σ 1) = X l * monomial σ 1 :=
  op_act_of_le b h

/-- On polynomials of total degree at most `d`, the action of `x` is multiplication by the linear
form `zₓ = b.constr A X x`, up to an error of total degree at most `d`. -/
theorem lieRinehartPolynomialRep_sub_mul_mem_restrictTotalDegree {d : ℕ} (x : L)
    {p : MvPolynomial ι A} (hp : p ∈ restrictTotalDegree ι A d) :
    b.lieRinehartPolynomialRep R x p - b.constr A X x * p ∈ restrictTotalDegree ι A d := by
  rw [lieRinehartPolynomialRep_apply, op_apply, add_sub_assoc]
  exact Submodule.add_mem _ (coeffAct_mem x hp) (act_sub_mem b x hp)

/-- The action raises total degree by at most one. -/
theorem lieRinehartPolynomialRep_mem_restrictTotalDegree {d : ℕ} (x : L) {p : MvPolynomial ι A}
    (hp : p ∈ restrictTotalDegree ι A d) :
    b.lieRinehartPolynomialRep R x p ∈ restrictTotalDegree ι A (d + 1) :=
  (degreeBound_act b).op_mem x hp

end LieRinehart

/-! ### The case of a Lie algebra -/

variable {R : Type u} [CommRing R] [LieRing L]

/-- The trivial action of a Lie ring on `R`. With it a Lie algebra over `R` is a Lie–Rinehart
algebra over `R` with zero anchor. -/
private abbrev trivialLieRingModule : LieRingModule L R where
  bracket _ _ := 0
  add_lie _ _ _ := (add_zero 0).symm
  lie_add _ _ _ := (add_zero 0).symm
  leibniz_lie _ _ _ := (add_zero 0).symm

attribute [local instance] trivialLieRingModule

private theorem trivial_lie (x : L) (r : R) : ⁅x, r⁆ = 0 :=
  rfl

variable [LieAlgebra R L] [LinearOrder ι] (b : Basis ι R L)

private instance : LieRinehartRing R L where
  lie_smul_eq_mul' _ _ _ := by simp [trivial_lie]
  leibniz_mul_right' _ _ _ := by simp [trivial_lie]
  leibniz_smul_right' _ _ _ := by simp [trivial_lie]

private instance : LieRinehartAlgebra R R L where
  smul_lie _ _ _ := by simp [trivial_lie]
  lie_smul _ _ _ := by simp [trivial_lie]

/-- **The PBW representation.** For a Lie algebra `L` with a basis `b` indexed by a linearly
ordered type `ι`, the representation of `L` on the polynomial algebra `R[zᵢ | i ∈ ι]` in which
`bₗ` acts on a monomial in variables at least `l` by multiplication by `zₗ`
(`Module.Basis.pbwPolynomialRep_basis_monomial_of_le`), and every element acts as multiplication
by its linear form up to lower-degree terms
(`Module.Basis.pbwPolynomialRep_sub_mul_mem_restrictTotalDegree`). It is the representation
`Module.Basis.lieRinehartPolynomialRep` for the zero anchor. -/
noncomputable def pbwPolynomialRep : L →ₗ⁅R⁆ Module.End R (MvPolynomial ι R) :=
  b.lieRinehartPolynomialRep R

/-- A basis vector `bₗ` acts on a monomial with any coefficient, all of whose variables are at
least `l`, as multiplication by the variable `zₗ`. -/
@[simp↓]
theorem pbwPolynomialRep_basis_monomial_of_le {l : ι} {σ : ι →₀ ℕ} (r : R)
    (h : ∀ i ∈ σ.support, l ≤ i) :
    b.pbwPolynomialRep (b l) (monomial σ r) = X l * monomial σ r := by
  have hr : (monomial σ r : MvPolynomial ι R) = r • monomial σ 1 := by simp [smul_monomial]
  rw [hr, map_smul, pbwPolynomialRep, b.lieRinehartPolynomialRep_basis_monomial_one_of_le h,
    mul_smul_comm]

/-- On polynomials of total degree at most `d`, the action of `x` is multiplication by the linear
form `zₓ = b.constr R X x`, up to an error of total degree at most `d`. -/
theorem pbwPolynomialRep_sub_mul_mem_restrictTotalDegree {d : ℕ} (x : L) {p : MvPolynomial ι R}
    (hp : p ∈ restrictTotalDegree ι R d) :
    b.pbwPolynomialRep x p - b.constr R X x * p ∈ restrictTotalDegree ι R d :=
  b.lieRinehartPolynomialRep_sub_mul_mem_restrictTotalDegree x hp

/-- The action raises total degree by at most one. -/
theorem pbwPolynomialRep_mem_restrictTotalDegree {d : ℕ} (x : L) {p : MvPolynomial ι R}
    (hp : p ∈ restrictTotalDegree ι R d) :
    b.pbwPolynomialRep x p ∈ restrictTotalDegree ι R (d + 1) :=
  b.lieRinehartPolynomialRep_mem_restrictTotalDegree x hp

end Module.Basis
