/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.RingTheory.Ideal.Defs
public import TauCeti.Geometry.Variational.PolynomialJet.Basic
public import TauCeti.RingTheory.Derivation.Coordinates
import Mathlib.RingTheory.Derivation.Lie
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.Data.Finsupp.Multiset

/-!
# The Euler operator on polynomial jets and the first variation formula

For a field component `a`, the Euler operator of polynomial jet expressions is

`E_a(L) = ∑_I (-D)_I (∂L/∂uᵃ_I)`,

where `I` runs over symmetric multi-indices, `D_I = ∏ᵢ Dᵢ ^ I i` is the iterated total
derivative (`PolynomialJet.iteratedTotalDeriv`, the monomial `TauCeti.multiIndexDeriv` in the
commuting total derivatives) and `(-D)_I = (-1)^|I| D_I`. Only finitely many partial derivatives
of `L` are nonzero, so the sum is finite (`PolynomialJet.euler_eq_sum`). From here on the base
dimension is finite: the base coordinates are indexed by a `Fintype`.

A characteristic `Q = (Qᵃ)ₐ` defines the prolonged evolutionary derivation
`pr Q = ∑_(a,I) (D_I Qᵃ) ∂/∂uᵃ_I` (`PolynomialJet.evolutionaryDeriv`), which commutes with every
total derivative. Top-degree horizontal forms `L dⁿx` are modelled by jet expressions `L`, and
the image of the horizontal differential in top degree by the total divergences
`∑ᵢ Dᵢ Θⁱ` (`PolynomialJet.totalDivergence`).

The linearization of a jet expression `g` sends a characteristic `Q` to `pr Q (g)`. Its formal
transpose `PolynomialJet.linearizationTranspose g` sends `F` to the family

`ℓ_gᵗ(F)_a = ∑_J (-D)_J ((∂g/∂uᵃ_J) F)`,

with the coefficients inside the total derivatives. It is the transpose for the pairing modulo
total divergences, taken with respect to the coordinate density `dⁿx`:
`F · pr Q (g) = ∑ₐ Qᵃ ℓ_gᵗ(F)_a + ∑ᵢ Dᵢ Θⁱ` for a current `Θ` (Green's identity). The Euler
operator is its value at `F = 1`: `E_a(g) = ℓ_gᵗ(1)_a` (`PolynomialJet.linearizationTranspose_one`).

## Main results

* `exists_mul_evolutionaryDeriv_eq_finsum_mul_linearizationTranspose_add_totalDivergence`:
  Green's identity for the linearization of `g` and its transpose.
* `PolynomialJet.linearizationTranspose_totalDeriv`: `ℓ_(Dᵢ g)ᵗ(F) = -ℓ_gᵗ(Dᵢ F)`.
* `PolynomialJet.linearizationTranspose_mul`: the product rule
  `ℓ_(g h)ᵗ(F) = ℓ_gᵗ(h F) + ℓ_hᵗ(g F)`; for `F = 1` it gives
  `E_a(g h) = ℓ_gᵗ(h)_a + ℓ_hᵗ(g)_a` (`PolynomialJet.euler_mul`).
* `PolynomialJet.euler_totalDeriv`: the Euler operator annihilates total derivatives,
  `E_a(Dᵢ f) = 0`; hence it annihilates total divergences (`euler_totalDivergence`).
* `PolynomialJet.mul_iteratedTotalDeriv_sub_mem_range_totalDivergence`: integration by parts,
  `g · D_I h ≡ (-1)^|I| (D_I g) · h` modulo total divergences.
* `PolynomialJet.exists_evolutionaryDeriv_eq_finsum_mul_euler_add_totalDivergence`: the first
  variation formula `pr Q (L) = ∑ₐ Qᵃ E_a(L) + ∑ᵢ Dᵢ Θⁱ` for some boundary family `Θ`, the case
  `F = 1` of Green's identity.
* `PolynomialJet.euler_mem_stage`: the Euler expression of an order-`r` expression has order at
  most `2r`.
* `PolynomialJet.euler_of_mem_stage_zero`: for an expression of jet order zero, such as a
  potential `V(x, u)`, the Euler expression is the partial derivative `∂L/∂uᵃ`.

These are identities of polynomial jet expressions over an arbitrary commutative ring: no smooth
jet bundle, integral, or fundamental lemma of the calculus of variations is involved.

## References

* P. J. Olver, *Applications of Lie Groups to Differential Equations*, 2nd ed. (1993), §4.1 (the
  Euler operator, integration by parts and the vanishing of Euler expressions of total
  divergences), §5.1 (evolutionary vector fields) and Chapter 5 (Fréchet derivatives of
  differential functions, their adjoints and the product rule `E(P · Q) = D_P^*(Q) + D_Q^*(P)`).
* I. M. Anderson, *The Variational Bicomplex* (1989), Chapters 1 and 2.
* G. Barnich, R. Fulp, T. Lada, J. Stasheff, *The sh Lie structure of Poisson brackets in field
  theory*, arXiv:hep-th/9702176v1, §3.2, equations (25)–(26), for the transpose of a differential
  operator by integration by parts.
-/

public section

namespace TauCeti

namespace PolynomialJet

open MvPolynomial

noncomputable section

variable {R ι α : Type*}

section CommSemiring

variable [CommSemiring R]

/-- Partial differentiation preserves every finite stage. -/
theorem pderiv_mem_stage (v : ι ⊕ (α × (ι →₀ ℕ))) {r : ℕ} {p : PolynomialJet R ι α}
    (hp : p ∈ stage R ι α r) : pderiv v p ∈ stage R ι α r := by
  rw [mem_stage_iff] at hp ⊢
  exact fun a I hI ↦ hp a I (vars_pderiv_subset v p hI)

variable (R ι α) in
/-- The total divergence `(Θⁱ)ᵢ ↦ ∑ᵢ Dᵢ Θⁱ` of a finitely supported family of jet
expressions. -/
def totalDivergence : (ι →₀ PolynomialJet R ι α) →ₗ[R] PolynomialJet R ι α :=
  Finsupp.lsum R fun i ↦ (totalDeriv i).toLinearMap

theorem totalDivergence_apply (Θ : ι →₀ PolynomialJet R ι α) :
    totalDivergence R ι α Θ = Θ.sum fun i p ↦ totalDeriv i p := by
  simp [totalDivergence, Finsupp.lsum_apply]

@[simp]
theorem totalDivergence_single (i : ι) (p : PolynomialJet R ι α) :
    totalDivergence R ι α (Finsupp.single i p) = totalDeriv i p := by
  simp [totalDivergence_apply]

theorem totalDeriv_mem_range_totalDivergence (i : ι) (p : PolynomialJet R ι α) :
    totalDeriv i p ∈ LinearMap.range (totalDivergence R ι α) :=
  ⟨Finsupp.single i p, totalDivergence_single i p⟩

end CommSemiring

section CommRing

variable [CommRing R]

/-- Total derivatives commute as linear endomorphisms. -/
theorem commute_totalDeriv (i j : ι) :
    Commute (totalDeriv (R := R) (α := α) i : Module.End R (PolynomialJet R ι α))
      (totalDeriv (R := R) (α := α) j : Module.End R (PolynomialJet R ι α)) :=
  LinearMap.ext fun p ↦ totalDeriv_comm i j p

/-- Differentiating a total derivative in a field coordinate: the partial derivative in `uᵃ_I`
of `Dᵢ f` is `Dᵢ (∂f/∂uᵃ_I)`, plus `∂f/∂uᵃ_(I-eᵢ)` when `I` involves the direction `i`. -/
theorem pderiv_totalDeriv (i : ι) (a : α) (I : ι →₀ ℕ) (f : PolynomialJet R ι α) :
    pderiv (Sum.inr (a, I)) (totalDeriv i f) =
      totalDeriv i (pderiv (Sum.inr (a, I)) f) +
        if I i = 0 then 0 else pderiv (Sum.inr (a, I - Finsupp.single i 1)) f := by
  classical
  -- the commutator of the two derivations is a derivation, determined on the generators
  have h : ⁅(pderiv (Sum.inr (a, I)) : Derivation R (PolynomialJet R ι α) _), totalDeriv i⁆ =
      if I i = 0 then (0 : Derivation R (PolynomialJet R ι α) (PolynomialJet R ι α))
        else pderiv (Sum.inr (a, I - Finsupp.single i 1)) := by
    apply MvPolynomial.derivation_ext
    rintro (j | ⟨b, J⟩)
    · split <;> simp [Derivation.commutator_apply, pderiv_X, apply_ite]
    · rcases eq_or_ne (I i) 0 with hI | hI
      · -- `uᵇ_(J+eᵢ)` is never `uᵃ_I`, since `I` does not involve `i`
        have hJ : J + Finsupp.single i 1 ≠ I := fun h ↦ by simp [← h] at hI
        simp [Derivation.commutator_apply, pderiv_X, Pi.single_apply, apply_ite, hI, hJ]
      · obtain ⟨I, rfl⟩ : ∃ I', I = I' + Finsupp.single i 1 :=
          ⟨_, (Finsupp.sub_add_single_one_cancel hI).symm⟩
        by_cases hb : b = a <;> by_cases hJ : J = I <;>
          simp [Derivation.commutator_apply, pderiv_X, Pi.single_apply, apply_ite, hb, hJ]
  have := congr($h f)
  rw [Derivation.commutator_apply] at this
  rw [← sub_eq_iff_eq_add', this]
  split <;> simp

/-- For a fixed field component `a`, distinct multi-indices give distinct field coordinates
`uᵃ_I`. -/
theorem injective_field (a : α) :
    Function.Injective fun I : ι →₀ ℕ ↦ (Sum.inr (a, I) : ι ⊕ (α × (ι →₀ ℕ))) :=
  fun I J h ↦ by simpa using h

variable [Fintype ι]

/-- With finitely many base directions, the total divergence is the sum over all directions. -/
theorem totalDivergence_eq_sum (Θ : ι →₀ PolynomialJet R ι α) :
    totalDivergence R ι α Θ = ∑ i, totalDeriv i (Θ i) := by
  rw [totalDivergence_apply, Finsupp.sum_fintype _ _ fun i ↦ map_zero _]

/-- The iterated total derivative `D_I = ∏ᵢ Dᵢ ^ I i` for a multi-index `I`: the monomial
`TauCeti.multiIndexDeriv` in the commuting total derivatives. -/
def iteratedTotalDeriv (I : ι →₀ ℕ) : Module.End R (PolynomialJet R ι α) :=
  multiIndexDeriv (fun i ↦ totalDeriv i) commute_totalDeriv I

theorem iteratedTotalDeriv_def (I : ι →₀ ℕ) :
    iteratedTotalDeriv (R := R) (α := α) I =
      multiIndexDeriv (fun i ↦ totalDeriv i) commute_totalDeriv ⇑I := (rfl)

@[simp]
theorem iteratedTotalDeriv_zero :
    iteratedTotalDeriv (R := R) (α := α) (0 : ι →₀ ℕ) = 1 := by
  simp [iteratedTotalDeriv]

/-- Iterated total derivatives compose by adding their multi-indices: `D_{I+J} = D_I ∘ D_J`. -/
theorem iteratedTotalDeriv_add (I J : ι →₀ ℕ) :
    iteratedTotalDeriv (R := R) (α := α) (I + J) =
      iteratedTotalDeriv I * iteratedTotalDeriv J := by
  simp [iteratedTotalDeriv, multiIndexDeriv_add]

@[simp]
theorem iteratedTotalDeriv_single (i : ι) (k : ℕ) :
    iteratedTotalDeriv (R := R) (α := α) (Finsupp.single i k) =
      (totalDeriv (R := R) (α := α) i : Module.End R (PolynomialJet R ι α)) ^ k := by
  classical
  simp [iteratedTotalDeriv, Finsupp.coe_single]

theorem iteratedTotalDeriv_add_single_one (I : ι →₀ ℕ) (i : ι) (p : PolynomialJet R ι α) :
    iteratedTotalDeriv (I + Finsupp.single i 1) p = totalDeriv i (iteratedTotalDeriv I p) := by
  classical
  simp [iteratedTotalDeriv, Finsupp.coe_single, multiIndexDeriv_add_single']

/-- A set stable under all total derivatives is stable under their iterates. -/
theorem mapsTo_iteratedTotalDeriv {S : Set (PolynomialJet R ι α)}
    (hS : ∀ i, Set.MapsTo (totalDeriv i) S S) (K : ι →₀ ℕ) :
    Set.MapsTo (iteratedTotalDeriv K) S S := by
  intro p hp
  induction K using Finsupp.induction_add_single_one with
  | zero => simpa using hp
  | add_single_one i K ih =>
    rw [iteratedTotalDeriv_add_single_one]
    exact hS i ih

/-- Total derivatives commute with iterated total derivatives. -/
theorem totalDeriv_iteratedTotalDeriv_comm (i : ι) (I : ι →₀ ℕ) (p : PolynomialJet R ι α) :
    totalDeriv i (iteratedTotalDeriv I p) = iteratedTotalDeriv I (totalDeriv i p) := by
  classical
  have h := (multiIndexDeriv_add_single' (fun i ↦ totalDeriv (R := R) (α := α) i)
    commute_totalDeriv I i).symm.trans
      (multiIndexDeriv_add_single _ commute_totalDeriv I i)
  exact LinearMap.congr_fun h p

@[simp]
theorem iteratedTotalDeriv_X_field (I : ι →₀ ℕ) (a : α) (J : ι →₀ ℕ) :
    iteratedTotalDeriv (R := R) I (X (Sum.inr (a, J))) = X (Sum.inr (a, J + I)) := by
  induction I using Finsupp.induction_add_single_one with
  | zero => simp
  | add_single_one i I ih => simp [iteratedTotalDeriv_add_single_one, ih, add_assoc]

open Classical in
@[simp]
theorem iteratedTotalDeriv_X_base (I : ι →₀ ℕ) (j : ι) :
    iteratedTotalDeriv (R := R) (α := α) I (X (Sum.inl j)) =
      if I = 0 then X (Sum.inl j) else if I = Finsupp.single j 1 then 1 else 0 := by
  induction I using Finsupp.induction_add_single_one with
  | zero => simp
  | add_single_one i I ih =>
    rw [iteratedTotalDeriv_add_single_one, ih]
    rcases eq_or_ne I 0 with rfl | hI
    · simp [totalDeriv_X_base, Finsupp.single_left_inj one_ne_zero, eq_comm]
    · -- `I + eᵢ` has degree at least `2`, so it is not the unit multi-index `eⱼ`
      have hj : I + Finsupp.single i 1 ≠ Finsupp.single j 1 := fun h ↦
        hI (by simpa [Finsupp.degree_eq_zero_iff] using congr(Finsupp.degree $h))
      split_ifs <;> simp_all

open Classical in
@[simp]
theorem iteratedTotalDeriv_C (I : ι →₀ ℕ) (c : R) :
    iteratedTotalDeriv (α := α) I (C c) = if I = 0 then C c else 0 := by
  induction I using Finsupp.induction_add_single_one with
  | zero => simp
  | add_single_one i I ih =>
    rw [iteratedTotalDeriv_add_single_one, ih]
    split <;> simp

open Classical in
@[simp]
theorem iteratedTotalDeriv_one (I : ι →₀ ℕ) :
    iteratedTotalDeriv (R := R) (α := α) I 1 = if I = 0 then 1 else 0 := by
  simpa using iteratedTotalDeriv_C (α := α) I (1 : R)

/-- An iterated total derivative `D_I` raises field-jet order by at most `|I|`. -/
theorem iteratedTotalDeriv_mem_stage (I : ι →₀ ℕ) {r : ℕ} {p : PolynomialJet R ι α}
    (hp : p ∈ stage R ι α r) : iteratedTotalDeriv I p ∈ stage R ι α (r + I.degree) := by
  induction I using Finsupp.induction_add_single_one with
  | zero => simpa using hp
  | add_single_one i I ih =>
    rw [iteratedTotalDeriv_add_single_one, map_add, Finsupp.degree_single, ← add_assoc]
    exact totalDeriv_mem_stage i ih

/-- The prolonged evolutionary derivation `pr Q` with characteristic `Q`: it annihilates the
base coordinates and sends `uᵃ_I` to `D_I Qᵃ`. -/
def evolutionaryDeriv (Q : α → PolynomialJet R ι α) :
    Derivation R (PolynomialJet R ι α) (PolynomialJet R ι α) :=
  mkDerivation R (Sum.elim 0 fun aI ↦ iteratedTotalDeriv aI.2 (Q aI.1))

@[simp]
theorem evolutionaryDeriv_X_base (Q : α → PolynomialJet R ι α) (j : ι) :
    evolutionaryDeriv Q (X (Sum.inl j)) = 0 := by
  simp [evolutionaryDeriv]

@[simp]
theorem evolutionaryDeriv_X_field (Q : α → PolynomialJet R ι α) (a : α) (I : ι →₀ ℕ) :
    evolutionaryDeriv Q (X (Sum.inr (a, I))) = iteratedTotalDeriv I (Q a) := by
  simp [evolutionaryDeriv]

/-- A derivation that annihilates the base coordinates and sends each `uᵃ_I` to `D_I Qᵃ` is the
prolonged evolutionary derivation `pr Q`. -/
theorem evolutionaryDeriv_unique (Q : α → PolynomialJet R ι α)
    (D : Derivation R (PolynomialJet R ι α) (PolynomialJet R ι α))
    (hx : ∀ j, D (X (Sum.inl j)) = 0)
    (hu : ∀ a I, D (X (Sum.inr (a, I))) = iteratedTotalDeriv I (Q a)) :
    D = evolutionaryDeriv Q := by
  apply MvPolynomial.derivation_ext
  rintro (j | ⟨a, I⟩) <;> simp [hx, hu]

/-- Prolonged evolutionary derivations commute with total derivatives. -/
theorem evolutionaryDeriv_totalDeriv_comm (Q : α → PolynomialJet R ι α) (i : ι)
    (p : PolynomialJet R ι α) :
    evolutionaryDeriv Q (totalDeriv i p) = totalDeriv i (evolutionaryDeriv Q p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp =>
    have hv : evolutionaryDeriv Q (totalDeriv i (X v)) =
        totalDeriv i (evolutionaryDeriv Q (X v)) := by
      rcases v with j | ⟨a, I⟩
      · simp only [totalDeriv_X_base, evolutionaryDeriv_X_base, map_zero]
        split <;> simp
      · simp [iteratedTotalDeriv_add_single_one]
    simp only [Derivation.leibniz, smul_eq_mul, map_add, hp, hv]
    ring

/-- The prolonged evolutionary derivation commutes with the total divergence:
`pr Q (∑ᵢ Dᵢ Bⁱ) = ∑ᵢ Dᵢ (pr Q Bⁱ)`. -/
theorem evolutionaryDeriv_totalDivergence (Q : α → PolynomialJet R ι α)
    (B : ι →₀ PolynomialJet R ι α) :
    evolutionaryDeriv Q (totalDivergence R ι α B) =
      totalDivergence R ι α (B.mapRange (evolutionaryDeriv Q) (map_zero _)) := by
  simp [totalDivergence_eq_sum, evolutionaryDeriv_totalDeriv_comm]

/-- The prolonged evolutionary derivation is `pr Q = ∑_(a,I) (D_I Qᵃ) ∂/∂uᵃ_I`. -/
theorem evolutionaryDeriv_apply (Q : α → PolynomialJet R ι α) (p : PolynomialJet R ι α) :
    evolutionaryDeriv Q p =
      ∑ᶠ aI : α × (ι →₀ ℕ), pderiv (Sum.inr aI) p * iteratedTotalDeriv aI.2 (Q aI.1) := by
  classical
  have hfin : ∀ q : PolynomialJet R ι α, Function.HasFiniteSupport fun aI : α × (ι →₀ ℕ) ↦
      pderiv (Sum.inr aI) q * iteratedTotalDeriv aI.2 (Q aI.1) := fun q ↦
    hasFiniteSupport_pderiv Sum.inr_injective q
      (fun aI x ↦ x * iteratedTotalDeriv aI.2 (Q aI.1)) (by simp)
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    rw [map_add, hp, hq, ← finsum_add_distrib (hfin p) (hfin q)]
    simp [add_mul]
  | mul_X p v hp =>
    -- on a single variable the sum has at most one nonzero term
    have hv : ∑ᶠ aI : α × (ι →₀ ℕ), pderiv (Sum.inr aI) (X v) *
        iteratedTotalDeriv aI.2 (Q aI.1) = evolutionaryDeriv Q (X v) := by
      rcases v with j | ⟨a, I⟩
      · simp [pderiv_X]
      · rw [finsum_eq_single _ (a, I) fun aI h ↦ by
          rw [pderiv_X_of_ne (Sum.inr_injective.ne h).symm, zero_mul]]
        simp
    simp only [Derivation.leibniz, smul_eq_mul, add_mul, mul_assoc]
    rw [finsum_add_distrib, ← mul_finsum' _ _ (hfin (X v)), ← mul_finsum' _ _ (hfin p), hv, hp]
    · exact (hfin (X v)).subset fun aI h ↦ by simpa [mul_assoc] using right_ne_zero_of_mul h
    · exact (hfin p).subset fun aI h ↦ by simpa [mul_assoc] using right_ne_zero_of_mul h

/-- **Integration by parts** modulo total divergences:
`g · D_I h ≡ (-1)^|I| (D_I g) · h`. -/
theorem mul_iteratedTotalDeriv_sub_mem_range_totalDivergence (I : ι →₀ ℕ)
    (g h : PolynomialJet R ι α) :
    g * iteratedTotalDeriv I h - (-1 : R) ^ I.degree • (iteratedTotalDeriv I g * h) ∈
      LinearMap.range (totalDivergence R ι α) := by
  induction I using Finsupp.induction_add_single_one generalizing g with
  | zero => simp
  | add_single_one i I ih =>
    -- `g · Dᵢ(D_I h) = Dᵢ(g · D_I h) - (Dᵢ g) · D_I h`, and the last term is handled by `ih`
    have key : g * iteratedTotalDeriv (I + Finsupp.single i 1) h -
        (-1 : R) ^ (I + Finsupp.single i 1).degree •
          (iteratedTotalDeriv (I + Finsupp.single i 1) g * h) =
        totalDeriv i (g * iteratedTotalDeriv I h) -
          (totalDeriv i g * iteratedTotalDeriv I h -
            (-1 : R) ^ I.degree • (iteratedTotalDeriv I (totalDeriv i g) * h)) := by
      simp only [iteratedTotalDeriv_add_single_one, Derivation.leibniz, smul_eq_mul, map_add,
        Finsupp.degree_single, pow_succ, totalDeriv_iteratedTotalDeriv_comm, mul_neg_one,
        neg_smul]
      ring
    rw [key]
    exact sub_mem (totalDeriv_mem_range_totalDivergence i _) (ih _)

/-! ### The transpose of a linearization -/

/-- Only finitely many terms of the sum defining `linearizationTranspose g a F` are nonzero. -/
theorem hasFiniteSupport_linearizationTranspose (g : PolynomialJet R ι α) (a : α)
    (F : PolynomialJet R ι α) :
    Function.HasFiniteSupport fun J : ι →₀ ℕ ↦
      (-1 : R) ^ J.degree • iteratedTotalDeriv J (pderiv (Sum.inr (a, J)) g * F) :=
  hasFiniteSupport_pderiv (injective_field a) g
    (fun J x ↦ (-1 : R) ^ J.degree • iteratedTotalDeriv J (x * F)) (by simp)

/-- The formal transpose of the linearization `Q ↦ pr Q (g)` of a jet expression `g`, for the
pairing modulo total divergences: its component `a` sends `F` to
`ℓ_gᵗ(F)_a = ∑_J (-D)_J ((∂g/∂uᵃ_J) F)`. -/
def linearizationTranspose (g : PolynomialJet R ι α) (a : α) :
    PolynomialJet R ι α →ₗ[R] PolynomialJet R ι α where
  toFun F := ∑ᶠ J, (-1 : R) ^ J.degree • iteratedTotalDeriv J (pderiv (Sum.inr (a, J)) g * F)
  map_add' F G := by
    simp only [mul_add, map_add, smul_add]
    exact finsum_add_distrib (hasFiniteSupport_linearizationTranspose g a F)
      (hasFiniteSupport_linearizationTranspose g a G)
  map_smul' c F := by
    rw [RingHom.id_apply, smul_finsum' c (hasFiniteSupport_linearizationTranspose g a F)]
    refine finsum_congr fun J ↦ ?_
    rw [mul_smul_comm, LinearMap.map_smul, smul_comm]

theorem linearizationTranspose_apply (g : PolynomialJet R ι α) (a : α)
    (F : PolynomialJet R ι α) :
    linearizationTranspose g a F =
      ∑ᶠ J, (-1 : R) ^ J.degree • iteratedTotalDeriv J (pderiv (Sum.inr (a, J)) g * F) :=
  (rfl)

/-- The transpose of a linearization is the finite sum over any set of multi-indices outside
which the partial derivatives vanish. -/
theorem linearizationTranspose_eq_sum (g : PolynomialJet R ι α) (a : α)
    (F : PolynomialJet R ι α) (s : Finset (ι →₀ ℕ))
    (hs : ∀ J ∉ s, pderiv (Sum.inr (a, J)) g = 0) :
    linearizationTranspose g a F =
      ∑ J ∈ s, (-1 : R) ^ J.degree • iteratedTotalDeriv J (pderiv (Sum.inr (a, J)) g * F) := by
  refine finsum_eq_sum_of_support_subset _ fun J hJ ↦ ?_
  by_contra h
  exact hJ (by simp [hs J h])

@[simp]
theorem linearizationTranspose_C (c : R) (a : α) :
    linearizationTranspose (C c : PolynomialJet R ι α) a = 0 := by
  ext F
  simp [linearizationTranspose_apply]

@[simp]
theorem linearizationTranspose_zero (a : α) :
    linearizationTranspose (0 : PolynomialJet R ι α) a = 0 := by
  simpa using linearizationTranspose_C (ι := ι) (0 : R) a

@[simp]
theorem linearizationTranspose_X_base (j : ι) (a : α) :
    linearizationTranspose (X (Sum.inl j) : PolynomialJet R ι α) a = 0 := by
  ext F
  simp [linearizationTranspose_apply]

@[simp]
theorem linearizationTranspose_add (g h : PolynomialJet R ι α) (a : α) :
    linearizationTranspose (g + h) a = linearizationTranspose g a + linearizationTranspose h a := by
  refine LinearMap.ext fun F ↦ ?_
  simp only [linearizationTranspose_apply, LinearMap.add_apply, map_add, add_mul, smul_add]
  exact finsum_add_distrib (hasFiniteSupport_linearizationTranspose g a F)
    (hasFiniteSupport_linearizationTranspose h a F)

@[simp]
theorem linearizationTranspose_neg (g : PolynomialJet R ι α) (a : α) :
    linearizationTranspose (-g) a = -linearizationTranspose g a :=
  eq_neg_of_add_eq_zero_left (by
    rw [← linearizationTranspose_add, neg_add_cancel, linearizationTranspose_zero])

@[simp]
theorem linearizationTranspose_sub (g h : PolynomialJet R ι α) (a : α) :
    linearizationTranspose (g - h) a = linearizationTranspose g a - linearizationTranspose h a := by
  rw [sub_eq_add_neg, linearizationTranspose_add, linearizationTranspose_neg, ← sub_eq_add_neg]

@[simp]
theorem linearizationTranspose_smul (c : R) (g : PolynomialJet R ι α) (a : α) :
    linearizationTranspose (c • g) a = c • linearizationTranspose g a := by
  refine LinearMap.ext fun F ↦ ?_
  rw [LinearMap.smul_apply, linearizationTranspose_apply, linearizationTranspose_apply,
    smul_finsum' c (hasFiniteSupport_linearizationTranspose g a F)]
  refine finsum_congr fun J ↦ ?_
  rw [Derivation.map_smul, smul_mul_assoc, LinearMap.map_smul, smul_comm]

/-- **The product rule** for transposes of linearizations: `ℓ_(g h)ᵗ(F) = ℓ_gᵗ(h F) + ℓ_hᵗ(g F)`. -/
theorem linearizationTranspose_mul (g h : PolynomialJet R ι α) (a : α) (F : PolynomialJet R ι α) :
    linearizationTranspose (g * h) a F =
      linearizationTranspose g a (h * F) + linearizationTranspose h a (g * F) := by
  rw [linearizationTranspose_apply, linearizationTranspose_apply, linearizationTranspose_apply,
    ← finsum_add_distrib (hasFiniteSupport_linearizationTranspose g a _)
      (hasFiniteSupport_linearizationTranspose h a _)]
  refine finsum_congr fun J ↦ ?_
  rw [← smul_add, ← map_add, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  -- the arguments of `D_J` agree by a ring identity
  congr 2
  ring

open Classical in
/-- The linearization of a field coordinate `uᵇ_K` is `D_K` on the component `b`, and its
transpose is `(-D)_K`. -/
@[simp]
theorem linearizationTranspose_X_field (a b : α) (K : ι →₀ ℕ) (F : PolynomialJet R ι α) :
    linearizationTranspose (X (Sum.inr (b, K))) a F =
      if a = b then (-1 : R) ^ K.degree • iteratedTotalDeriv K F else 0 := by
  rw [linearizationTranspose_eq_sum _ a F {K} fun J hJ ↦ pderiv_X_of_ne fun h ↦ by
    simp only [Sum.inr.injEq, Prod.mk.injEq] at h
    exact hJ (Finset.mem_singleton.2 h.2.symm)]
  by_cases hab : a = b
  · subst hab
    simp
  · simp [hab]

/-- **Moving a total derivative across the transpose**: `ℓ_(Dᵢ g)ᵗ(F) = -ℓ_gᵗ(Dᵢ F)`. For `F = 1`
this is the vanishing of Euler expressions of total derivatives, `euler_totalDeriv`. -/
theorem linearizationTranspose_totalDeriv (g : PolynomialJet R ι α) (a : α) (i : ι)
    (F : PolynomialJet R ι α) :
    linearizationTranspose (totalDeriv i g) a F =
      -linearizationTranspose g a (totalDeriv i F) := by
  classical
  -- `T` collects the multi-indices of the component `a` occurring in `g`
  set T : Finset (ι →₀ ℕ) := g.vars.preimage _ (injective_field a).injOn
  have hT : ∀ I ∉ T, pderiv (Sum.inr (a, I)) g = 0 := fun I hI ↦
    pderiv_eq_zero_of_notMem_vars (by simpa [T] using hI)
  -- the correction terms `∂g/∂uᵃ_(I-eᵢ)` live on the shifted index set `T + eᵢ`
  have hshift : ∀ I ∉ T.image (· + Finsupp.single i 1),
      (if I i = 0 then 0 else pderiv (Sum.inr (a, I - Finsupp.single i 1)) g) = 0 := by
    intro I hI
    split_ifs with h
    · rfl
    · exact hT _ fun hmem ↦ hI (Finset.mem_image.2 ⟨_, hmem, Finsupp.sub_add_single_one_cancel h⟩)
  rw [linearizationTranspose_eq_sum _ a F (T ∪ T.image (· + Finsupp.single i 1)) fun I hI ↦ by
      rw [Finset.mem_union, not_or] at hI
      rw [pderiv_totalDeriv, hT I hI.1, hshift I hI.2, map_zero, add_zero],
    linearizationTranspose_eq_sum g a _ T hT]
  simp only [pderiv_totalDeriv, add_mul, map_add, smul_add, Finset.sum_add_distrib]
  -- after shifting the correction sum back to `T`, the sums combine termwise
  rw [← Finset.sum_subset Finset.subset_union_left fun I _ hI ↦ by simp [hT I hI],
    ← Finset.sum_subset Finset.subset_union_right fun I _ hI ↦ by simp [hshift I hI],
    Finset.sum_image fun _ _ _ _ h ↦ add_right_cancel h, ← Finset.sum_add_distrib,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  simp [iteratedTotalDeriv_add_single_one, totalDeriv_iteratedTotalDeriv_comm, pow_succ,
    Derivation.leibniz, mul_comm F]

/-- A jet ideal is differential exactly when all formal transposes in one fixed
field component preserve it. -/
theorem mapsTo_linearizationTranspose_iff (I : Ideal (PolynomialJet R ι α)) (a : α) :
    (∀ g, Set.MapsTo (linearizationTranspose g a) (I : Set (PolynomialJet R ι α)) I) ↔
      ∀ i, Set.MapsTo (totalDeriv i) (I : Set (PolynomialJet R ι α)) I := by
  constructor
  · intro h i p hp
    -- Testing the first jets recovers the total derivatives.
    have ht := h (totalDeriv i (X (Sum.inr (a, 0)))) hp
    rw [linearizationTranspose_totalDeriv] at ht
    classical
    simpa using I.neg_mem ht
  · intro h g p hp
    rw [linearizationTranspose_apply]
    refine finsum_induction (fun q ↦ q ∈ I) I.zero_mem
      (fun _ _ hu hv ↦ I.add_mem hu hv) ?_
    intro K
    exact I.smul_of_tower_mem _ (mapsTo_iteratedTotalDeriv h K (I.mul_mem_left _ hp))

/-- Moving an iterated total derivative across the transpose:
`ℓ_(D_K g)ᵗ(F) = (-1)^|K| ℓ_gᵗ(D_K F)`. -/
theorem linearizationTranspose_iteratedTotalDeriv (g : PolynomialJet R ι α) (a : α)
    (K : ι →₀ ℕ) (F : PolynomialJet R ι α) :
    linearizationTranspose (iteratedTotalDeriv K g) a F =
      (-1 : R) ^ K.degree • linearizationTranspose g a (iteratedTotalDeriv K F) := by
  induction K using Finsupp.induction_add_single_one generalizing F with
  | zero => simp
  | add_single_one i K ih =>
    rw [iteratedTotalDeriv_add_single_one, linearizationTranspose_totalDeriv, ih,
      ← totalDeriv_iteratedTotalDeriv_comm, ← iteratedTotalDeriv_add_single_one]
    simp [pow_succ]

/-- **Green's identity** for the linearization of `g`: for every characteristic `Q` and every
`F` there is a current `Θ` with `F · pr Q (g) = ∑ₐ Qᵃ ℓ_gᵗ(F)_a + ∑ᵢ Dᵢ Θⁱ`. For `F = 1` this is
the first variation formula. -/
theorem exists_mul_evolutionaryDeriv_eq_finsum_mul_linearizationTranspose_add_totalDivergence
    (Q : α → PolynomialJet R ι α) (g F : PolynomialJet R ι α) :
    ∃ Θ : ι →₀ PolynomialJet R ι α,
      F * evolutionaryDeriv Q g =
        ∑ᶠ a, Q a * linearizationTranspose g a F + totalDivergence R ι α Θ := by
  have hfin₀ := hasFiniteSupport_pderiv Sum.inr_injective g
    (fun aI x ↦ x * iteratedTotalDeriv aI.2 (Q aI.1)) (by simp)
  have hfin₁ := hasFiniteSupport_pderiv Sum.inr_injective g
    (fun aI x ↦ F * (x * iteratedTotalDeriv aI.2 (Q aI.1))) (by simp)
  have hfin₂ := hasFiniteSupport_pderiv Sum.inr_injective g
    (fun aI x ↦ Q aI.1 * ((-1 : R) ^ aI.2.degree • iteratedTotalDeriv aI.2 (x * F))) (by simp)
  have hT : ∑ᶠ a, Q a * linearizationTranspose g a F = ∑ᶠ aI : α × (ι →₀ ℕ),
      Q aI.1 * ((-1 : R) ^ aI.2.degree •
        iteratedTotalDeriv aI.2 (pderiv (Sum.inr aI) g * F)) := by
    rw [finsum_curry _ hfin₂]
    exact finsum_congr fun a ↦ mul_finsum' _ _ (hasFiniteSupport_linearizationTranspose g a F)
  suffices F * evolutionaryDeriv Q g - ∑ᶠ a, Q a * linearizationTranspose g a F ∈
      LinearMap.range (totalDivergence R ι α) by
    obtain ⟨Θ, hΘ⟩ := this
    exact ⟨Θ, by rw [hΘ, add_sub_cancel]⟩
  -- integrate each term `F · (∂g/∂uᵃ_I) · D_I Qᵃ` by parts
  rw [evolutionaryDeriv_apply, mul_finsum' _ _ hfin₀, hT, ← finsum_sub_distrib hfin₁ hfin₂]
  refine finsum_induction _ (zero_mem _) (fun _ _ ↦ add_mem) fun aI ↦ ?_
  convert mul_iteratedTotalDeriv_sub_mem_range_totalDivergence aI.2
    (pderiv (Sum.inr aI) g * F) (Q aI.1) using 2
  · ring
  · rw [mul_smul_comm, mul_comm]

/-! ### The Euler operator -/

/-- The Euler operator `E_a(f) = ∑_I (-D)_I (∂f/∂uᵃ_I)` of the field component `a`
(`euler_apply`): the transpose of the linearization of `f` applied to `1`. -/
def euler (a : α) : PolynomialJet R ι α →ₗ[R] PolynomialJet R ι α where
  toFun f := linearizationTranspose f a 1
  map_add' f g := by rw [linearizationTranspose_add, LinearMap.add_apply]
  map_smul' c f := by rw [linearizationTranspose_smul, LinearMap.smul_apply, RingHom.id_apply]

/-- The Euler expression is the transpose of the linearization applied to `1`:
`E_a(g) = ℓ_gᵗ(1)_a`. -/
@[simp]
theorem linearizationTranspose_one (g : PolynomialJet R ι α) (a : α) :
    linearizationTranspose g a 1 = euler a g :=
  (rfl)

theorem euler_apply (a : α) (f : PolynomialJet R ι α) :
    euler a f =
      ∑ᶠ I, (-1 : R) ^ I.degree • iteratedTotalDeriv I (pderiv (Sum.inr (a, I)) f) := by
  rw [← linearizationTranspose_one, linearizationTranspose_apply]
  simp only [mul_one]

/-- Only finitely many field components have a nonzero Euler expression, even if
the set of field labels is infinite. -/
theorem hasFiniteSupport_euler (L : PolynomialJet R ι α) :
    Function.HasFiniteSupport fun a ↦ euler a L := by
  have hfin := hasFiniteSupport_pderiv Sum.inr_injective L (fun _ x ↦ x) (by simp)
  refine (hfin.image Prod.fst).subset fun a ha ↦ ?_
  by_contra h
  have hz (I : ι →₀ ℕ) : pderiv (Sum.inr (a, I)) L = 0 := by
    by_contra hn
    exact h ⟨(a, I), hn, rfl⟩
  exact ha (by simp [euler_apply, hz])

/-- The summand in the Euler pairing has finite support for every characteristic. -/
theorem hasFiniteSupport_mul_euler (Q : α → PolynomialJet R ι α) (L : PolynomialJet R ι α) :
    Function.HasFiniteSupport fun a ↦ Q a * euler a L :=
  (hasFiniteSupport_euler L).mul_right Q

/-- The Euler operator is the finite sum over any set of multi-indices outside which the
partial derivatives vanish. -/
theorem euler_eq_sum (a : α) (f : PolynomialJet R ι α) (s : Finset (ι →₀ ℕ))
    (hs : ∀ I ∉ s, pderiv (Sum.inr (a, I)) f = 0) :
    euler a f =
      ∑ I ∈ s, (-1 : R) ^ I.degree • iteratedTotalDeriv I (pderiv (Sum.inr (a, I)) f) := by
  rw [← linearizationTranspose_one, linearizationTranspose_eq_sum f a 1 s hs]
  simp only [mul_one]

@[simp]
theorem euler_C (a : α) (c : R) : euler (ι := ι) a (C c) = 0 := by
  rw [← linearizationTranspose_one, linearizationTranspose_C, LinearMap.zero_apply]

@[simp]
theorem euler_X_base (a : α) (j : ι) : euler (R := R) a (X (Sum.inl j)) = 0 := by
  rw [← linearizationTranspose_one, linearizationTranspose_X_base, LinearMap.zero_apply]

open Classical in
@[simp]
theorem euler_X_field (a b : α) (J : ι →₀ ℕ) :
    euler (R := R) a (X (Sum.inr (b, J))) = if a = b ∧ J = 0 then 1 else 0 := by
  rw [← linearizationTranspose_one, linearizationTranspose_X_field]
  by_cases hab : a = b <;> by_cases hJ : J = 0 <;> simp [hab, hJ]

/-- The Euler expression of a product: `E_a(g h) = ℓ_gᵗ(h)_a + ℓ_hᵗ(g)_a`. -/
theorem euler_mul (g h : PolynomialJet R ι α) (a : α) :
    euler a (g * h) = linearizationTranspose g a h + linearizationTranspose h a g := by
  simpa using linearizationTranspose_mul g h a 1

/-- The quadratic density `xᵢ uᵃ Dᵢuᵃ` has Euler source `-uᵃ` on the selected field.
This realizes the negative identity in any characteristic, even when the Euler
expression of the square vanishes. -/
theorem euler_X_base_mul_X_field_mul_totalDeriv [DecidableEq α] (i : ι) (a d : α) :
    euler d (X (Sum.inl i) * X (Sum.inr (a, 0)) *
      totalDeriv i (X (Sum.inr (a, 0))) : PolynomialJet R ι α) =
      if d = a then -X (Sum.inr (a, 0)) else 0 := by
  rw [euler_mul, linearizationTranspose_mul, linearizationTranspose_totalDeriv]
  by_cases h : d = a
  · subst d
    simp [Derivation.leibniz]
  · simp [h]

/-- **The Euler operator annihilates total derivatives**: `E_a(Dᵢ f) = 0`. -/
@[simp]
theorem euler_totalDeriv (a : α) (i : ι) (f : PolynomialJet R ι α) :
    euler a (totalDeriv i f) = 0 := by
  rw [← linearizationTranspose_one, linearizationTranspose_totalDeriv,
    Derivation.map_one_eq_zero, map_zero, neg_zero]

/-- The Euler operator annihilates total divergences. -/
@[simp]
theorem euler_totalDivergence (a : α) (Θ : ι →₀ PolynomialJet R ι α) :
    euler a (totalDivergence R ι α Θ) = 0 := by
  simp [totalDivergence_apply, Finsupp.sum]

/-- **The first variation formula**: for every characteristic `Q` there is a boundary family
`Θ` with `pr Q (L) = ∑ₐ Qᵃ E_a(L) + ∑ᵢ Dᵢ Θⁱ`. It is Green's identity for `F = 1`. -/
theorem exists_evolutionaryDeriv_eq_finsum_mul_euler_add_totalDivergence
    (Q : α → PolynomialJet R ι α) (L : PolynomialJet R ι α) :
    ∃ Θ : ι →₀ PolynomialJet R ι α,
      evolutionaryDeriv Q L = ∑ᶠ a, Q a * euler a L + totalDivergence R ι α Θ := by
  simpa using
    exists_mul_evolutionaryDeriv_eq_finsum_mul_linearizationTranspose_add_totalDivergence Q L 1

/-- The Euler expression of an expression of field-jet order at most `r` has order at most
`2 r`. -/
theorem euler_mem_stage (a : α) {r : ℕ} {f : PolynomialJet R ι α}
    (hf : f ∈ stage R ι α r) : euler a f ∈ stage R ι α (2 * r) := by
  classical
  set T : Finset (ι →₀ ℕ) := f.vars.preimage _ (injective_field a).injOn
  rw [euler_eq_sum a f T fun I hI ↦ pderiv_eq_zero_of_notMem_vars (by simpa [T] using hI)]
  refine Subalgebra.sum_mem _ fun I hI ↦ Subalgebra.smul_mem _ ?_ _
  have hI : I.degree ≤ r := (mem_stage_iff f r).1 hf a I (by simpa [T] using hI)
  exact stage_mono (by omega) (iteratedTotalDeriv_mem_stage I (pderiv_mem_stage _ hf))

/-- For an expression of jet order zero, such as a potential `V(x, u)`, the Euler expression is
the partial derivative in the undifferentiated field coordinate: `E_a(L) = ∂L/∂uᵃ`. -/
theorem euler_of_mem_stage_zero (a : α) {L : PolynomialJet R ι α}
    (hL : L ∈ stage R ι α 0) : euler a L = pderiv (Sum.inr (a, 0)) L := by
  rw [euler_eq_sum a L {0} fun I hI ↦ pderiv_eq_zero_of_notMem_vars fun h ↦ hI <| by
    simpa [Finsupp.degree_eq_zero_iff] using (mem_stage_iff L 0).1 hL a I h]
  simp

end CommRing

end

end PolynomialJet

end TauCeti
