/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.RingTheory.Valuation.RamificationGroup

/-!
# Decomposition groups, inertia groups and Frobenius elements at a place of a fixed closure

Let `Ω` be a field and `Γ` a group acting on `Ω` by ring automorphisms, for instance the
absolute Galois group `Gal(Ω/K)` of a fixed algebraic closure `Ω` of a number field `K`.
A finite place of `Ω` is read here as its valuation subring `A` of `Ω`, and this file sets up
the vocabulary of such places for a general acting group `Γ`:

* the *decomposition group* `A.decompGroup Γ` of `A`, the stabiliser of `A` in `Γ`;
* the predicate `A.IsFrob q σ`, saying that `σ` is a *Frobenius element for `q` at `A`*:
  `σ` lies in the decomposition group and `σ(x) - x ^ q` lies in the maximal ideal
  `A.nonunits` of `A` for every `x ∈ A`;
* the *inertia group* `A.inertiaGroup Γ`, the subgroup of Frobenius elements for `q = 1`.

The calculus of Frobenius elements is proved: conjugation
(`ValuationSubring.IsFrob.conj`), the product law and its converse
(`ValuationSubring.IsFrob.mul`, `ValuationSubring.IsFrob.mul_iff`), and that two Frobenius
elements for the same `q` differ by inertia
(`ValuationSubring.IsFrob.inv_mul_mem_inertiaGroup`). In particular the inertia group is
normal in the decomposition group
(`ValuationSubring.inertiaGroup.conj_mem_of_mem_decompGroup`).

Mathlib's `ValuationSubring.decompositionSubgroup` and `ValuationSubring.inertiaSubgroup`
cover only the finite automorphism group `L ≃ₐ[K] L` of one finite Galois extension; the
present definitions are the form read at a fixed algebraic closure, where `Γ` is an
arbitrary (for instance profinite) group acting on `Ω`.

## Provenance

The definitions and statements follow `New.decompGroup`, `New.inertiaGroup`, `New.IsFrob`,
`New.IsFrob.conj`, `New.IsFrob.mul_iff` and `New.IsFrob.inv_mul_mem_inertiaGroup` in
`src/Lib/ClassField/Places/GaloisDefs.lean` of grh-lean
(https://github.com/lsernau/grh-lean, commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open scoped Pointwise

namespace ValuationSubring

variable {Ω : Type*} [Field Ω] (Γ : Type*) [Group Γ] [MulSemiringAction Γ Ω]
  (A : ValuationSubring Ω)

/-- The action of a group by ring automorphisms commutes with subtraction:
`σ • (x - y) = σ • x - σ • y`. -/
theorem MulSemiringAction.smul_sub {G R : Type*} [Group G] [Ring R]
    [MulSemiringAction G R] (σ : G) (x y : R) : σ • (x - y) = σ • x - σ • y := by
  change MulSemiringAction.toRingEquiv G R σ (x - y)
      = MulSemiringAction.toRingEquiv G R σ x - MulSemiringAction.toRingEquiv G R σ y
  exact map_sub _ _ _

/-- The action of a group by ring automorphisms commutes with powers:
`σ • (x ^ q) = (σ • x) ^ q`. -/
theorem MulSemiringAction.smul_pow {G R : Type*} [Group G] [Semiring R]
    [MulSemiringAction G R] (σ : G) (x : R) (q : ℕ) : σ • (x ^ q) = (σ • x) ^ q := by
  change MulSemiringAction.toRingEquiv G R σ (x ^ q)
      = (MulSemiringAction.toRingEquiv G R σ x) ^ q
  exact map_pow _ _ _

/-- The nonunits of `A` are preserved by the action of any element of `Γ` when the
valuation subring is replaced by its translate: if `y ∈ A.nonunits` then
`g • y ∈ (g • A).nonunits`. -/
theorem smul_mem_nonunits_smul {y : Ω} (hy : y ∈ A.nonunits) (g : Γ) :
    g • y ∈ (g • A).nonunits := by
  rw [mem_nonunits_iff_or] at hy ⊢
  rcases hy with rfl | hy
  · exact Or.inl (smul_zero g)
  · refine Or.inr ?_
    have h1 : (g • y)⁻¹ = g • y⁻¹ := by
      change ((MulSemiringAction.toRingEquiv Γ Ω g) y)⁻¹
          = (MulSemiringAction.toRingEquiv Γ Ω g) (y⁻¹)
      exact (map_inv₀ _ _).symm
    rw [h1, smul_mem_pointwise_smul_iff]
    exact hy

/-- The maximal ideal `A.nonunits` of a valuation subring absorbs multiplication by
elements of `A` on the right: if `y ∈ A.nonunits` and `s ∈ A` then
`y * s ∈ A.nonunits`. -/
theorem mem_nonunits_mul {y s : Ω} (hy : y ∈ A.nonunits) (hs : s ∈ A) :
    y * s ∈ A.nonunits := by
  have hyA : y ∈ A := A.nonunits_subset hy
  have hy' : ((⟨y, hyA⟩ : A) : Ω) ∈ A.nonunits := hy
  have h1 : (⟨y, hyA⟩ : A) ∈ IsLocalRing.maximalIdeal A :=
    ValuationSubring.coe_mem_nonunits_iff.mp hy'
  have h2 : (⟨y * s, mul_mem A y s hyA hs⟩ : A) ∈ IsLocalRing.maximalIdeal A := by
    have e : (⟨y * s, mul_mem A y s hyA hs⟩ : A) = ⟨y, hyA⟩ * ⟨s, hs⟩ := rfl
    rw [e]
    exact Ideal.mul_mem_right _ _ h1
  have h3 : ((⟨y * s, mul_mem A y s hyA hs⟩ : A) : Ω) ∈ A.nonunits :=
    ValuationSubring.coe_mem_nonunits_iff.mpr h2
  exact h3

/-- The maximal ideal `A.nonunits` of a valuation subring absorbs multiplication by
elements of `A` on the left: if `s ∈ A` and `y ∈ A.nonunits` then
`s * y ∈ A.nonunits`. -/
theorem mem_nonunits_mul_left {y s : Ω} (hs : s ∈ A) (hy : y ∈ A.nonunits) :
    s * y ∈ A.nonunits := by
  rw [mul_comm]
  exact A.mem_nonunits_mul hy hs

/-- **The decomposition group of a place of `Ω`.** For a valuation subring `A` of `Ω`
(the valuation subring of a finite place of a fixed algebraic closure `Ω`) and a group
`Γ` acting on `Ω` by ring automorphisms, `A.decompGroup Γ` is the stabiliser of `A`
in `Γ`. -/
def decompGroup : Subgroup Γ :=
  MulAction.stabilizer Γ A

@[simp]
theorem mem_decompGroup_iff {σ : Γ} : σ ∈ A.decompGroup Γ ↔ σ • A = A :=
  MulAction.mem_stabilizer_iff

/-- An element of the decomposition group preserves the valuation subring. -/
theorem smul_mem_of_mem_decompGroup {σ : Γ} (hσ : σ ∈ A.decompGroup Γ) {x : Ω}
    (hx : x ∈ A) : σ • x ∈ A := by
  have h := A.smul_mem_pointwise_smul σ x hx
  rwa [(A.mem_decompGroup_iff Γ).mp hσ] at h

/-- An element of the decomposition group preserves the maximal ideal of `A`. -/
theorem smul_mem_nonunits_of_mem_decompGroup {σ : Γ} (hσ : σ ∈ A.decompGroup Γ)
    {y : Ω} (hy : y ∈ A.nonunits) : σ • y ∈ A.nonunits := by
  have h := A.smul_mem_nonunits_smul Γ hy σ
  rwa [(A.mem_decompGroup_iff Γ).mp hσ] at h

/-- **Frobenius elements at a place of `Ω`.** An element `σ` of `Γ` is a *Frobenius
element for `q` at `A`* if `σ` lies in the decomposition group of `A` and
`σ(x) - x ^ q` lies in the maximal ideal `A.nonunits` of `A` for every `x ∈ A`.
An *arithmetic Frobenius* at `A` over a place `v` of the base field is a Frobenius
element for `q = q_v`, the cardinality of the residue field of `v`. -/
def IsFrob (q : ℕ) (σ : Γ) : Prop :=
  σ ∈ A.decompGroup Γ ∧ ∀ x : Ω, x ∈ A → σ • x - x ^ q ∈ A.nonunits

/-- **Introduction rule for Frobenius elements.** An element of the decomposition
group whose translates differ from the `q`-th powers by elements of the maximal ideal
is a Frobenius element for `q`. -/
theorem IsFrob.intro {q : ℕ} {σ : Γ} (hσ : σ ∈ A.decompGroup Γ)
    (h : ∀ x : Ω, x ∈ A → σ • x - x ^ q ∈ A.nonunits) : A.IsFrob Γ q σ :=
  ⟨hσ, h⟩

theorem IsFrob.mem_decompGroup {q : ℕ} {σ : Γ} (h : A.IsFrob Γ q σ) :
    σ ∈ A.decompGroup Γ :=
  h.1

theorem IsFrob.sub_pow_mem_nonunits {q : ℕ} {σ : Γ} (h : A.IsFrob Γ q σ) {x : Ω}
    (hx : x ∈ A) : σ • x - x ^ q ∈ A.nonunits :=
  h.2 x hx

/-- The difference `(σ • x) ^ q' - (x ^ q) ^ q'` of a Frobenius element lies in the
maximal ideal: it is `(σ • x - x ^ q)` times an element of `A`, by the geometric sum
identity. -/
private theorem IsFrob.sub_pow_pow_mem_nonunits {q q' : ℕ} {σ : Γ} (h : A.IsFrob Γ q σ)
    {x : Ω} (hx : x ∈ A) : (σ • x) ^ q' - (x ^ q) ^ q' ∈ A.nonunits := by
  have hxσ : σ • x ∈ A := A.smul_mem_of_mem_decompGroup Γ h.1 hx
  have htA : (∑ i ∈ Finset.range q', (σ • x) ^ i * (x ^ q) ^ (q' - 1 - i)) ∈ A :=
    sum_mem fun i _ => mul_mem A _ _ (pow_mem hxσ i) (pow_mem (pow_mem hx q) _)
  have hgeo : (σ • x) ^ q' - (x ^ q) ^ q'
      = (∑ i ∈ Finset.range q', (σ • x) ^ i * (x ^ q) ^ (q' - 1 - i))
        * (σ • x - x ^ q) :=
    (geom_sum₂_mul (σ • x) (x ^ q) q').symm
  rw [hgeo]
  exact A.mem_nonunits_mul_left htA (h.2 x hx)

/-- **Conjugation of Frobenius elements.** If `σ` is a Frobenius element for `q` at `A`,
then `g * σ * g⁻¹` is a Frobenius element for `q` at the translated place `g • A`. -/
theorem IsFrob.conj {q : ℕ} {σ : Γ} (h : A.IsFrob Γ q σ) (g : Γ) :
    (g • A).IsFrob Γ q (g * σ * g⁻¹) := by
  refine ⟨?_, fun x hx => ?_⟩
  · rw [mem_decompGroup_iff]
    calc (g * σ * g⁻¹) • (g • A) = g • (σ • A) := by
          rw [mul_smul, mul_smul, inv_smul_smul]
      _ = g • A := by rw [(A.mem_decompGroup_iff Γ).mp h.1]
  · obtain ⟨y, hy, rfl⟩ := (ValuationSubring.mem_smul_pointwise_iff_exists g x A).mp hx
    have e1 : (g * σ * g⁻¹) • (g • y) = g • (σ • y) := by
      rw [mul_smul, mul_smul, inv_smul_smul]
    rw [e1, ← MulSemiringAction.smul_pow, ← MulSemiringAction.smul_sub]
    exact A.smul_mem_nonunits_smul Γ (h.2 y hy) g

/-- **The product law for Frobenius elements.** If `σ` is a Frobenius element for `q`
at `A` and `τ` is a Frobenius element for `q'` at `A`, then `σ * τ` is a Frobenius
element for `q * q'` at `A`. -/
theorem IsFrob.mul {q q' : ℕ} {σ τ : Γ} (hσ : A.IsFrob Γ q σ) (hτ : A.IsFrob Γ q' τ) :
    A.IsFrob Γ (q * q') (σ * τ) := by
  refine ⟨Subgroup.mul_mem _ hσ.1 hτ.1, fun x hx => ?_⟩
  have key : (σ * τ) • x - x ^ (q * q')
      = σ • (τ • x - x ^ q') + ((σ • x) ^ q' - (x ^ q) ^ q') := by
    rw [mul_smul, MulSemiringAction.smul_sub, MulSemiringAction.smul_pow, pow_mul]
    exact (sub_add_sub_cancel _ _ _).symm
  rw [key]
  exact A.nonunits.add_mem
    (A.smul_mem_nonunits_of_mem_decompGroup Γ hσ.1 (hτ.2 x hx))
    (ValuationSubring.IsFrob.sub_pow_pow_mem_nonunits Γ A hσ hx)

/-- **The product law, converse form.** Given `σ` a Frobenius element for `q` at `A`,
the product `σ * τ` is a Frobenius element for `q * q'` at `A` if and only if `τ` is
a Frobenius element for `q'` at `A`. -/
theorem IsFrob.mul_iff {q q' : ℕ} {σ τ : Γ} (hσ : A.IsFrob Γ q σ) :
    A.IsFrob Γ (q * q') (σ * τ) ↔ A.IsFrob Γ q' τ := by
  constructor
  · intro h
    have hτd : τ ∈ A.decompGroup Γ := by
      have e : τ = σ⁻¹ * (σ * τ) := (inv_mul_cancel_left σ τ).symm
      rw [e]
      exact Subgroup.mul_mem _ (Subgroup.inv_mem _ hσ.1) h.1
    refine ⟨hτd, fun x hx => ?_⟩
    have h1 : σ • (τ • x - x ^ q') ∈ A.nonunits := by
      have e : σ • (τ • x - x ^ q')
          = ((σ * τ) • x - x ^ (q * q')) - ((σ • x) ^ q' - (x ^ q) ^ q') := by
        rw [MulSemiringAction.smul_sub, MulSemiringAction.smul_pow, mul_smul, pow_mul]
        abel
      rw [e]
      exact A.nonunits.sub_mem (h.2 x hx)
        (ValuationSubring.IsFrob.sub_pow_pow_mem_nonunits Γ A hσ hx)
    have h2 : τ • x - x ^ q' = σ⁻¹ • (σ • (τ • x - x ^ q')) := by
      rw [inv_smul_smul]
    rw [h2]
    exact A.smul_mem_nonunits_of_mem_decompGroup Γ (Subgroup.inv_mem _ hσ.1) h1
  · intro h
    exact ValuationSubring.IsFrob.mul Γ A hσ h

/-- **The inertia group of a place of `Ω`.** The inertia group `A.inertiaGroup Γ` is
the subgroup of `Γ` formed by the Frobenius elements for `q = 1` at `A`: the elements
of the decomposition group acting trivially on the residue field of `A`. -/
def inertiaGroup : Subgroup Γ where
  carrier := {σ | A.IsFrob Γ 1 σ}
  one_mem' := by
    refine ⟨?_, fun x _ => ?_⟩
    · exact Subgroup.one_mem _
    · rw [one_smul, pow_one, sub_self]
      exact A.nonunits.zero_mem
  mul_mem' := fun {σ τ} hσ hτ => by
    have h := ValuationSubring.IsFrob.mul Γ A hσ hτ
    rwa [mul_one] at h
  inv_mem' := fun {σ} hσ => by
    refine ⟨Subgroup.inv_mem _ hσ.1, fun x hx => ?_⟩
    have hy : σ⁻¹ • x ∈ A :=
      A.smul_mem_of_mem_decompGroup Γ (Subgroup.inv_mem _ hσ.1) hx
    have h := hσ.2 (σ⁻¹ • x) hy
    rw [smul_inv_smul, pow_one] at h
    rw [pow_one, ← neg_sub]
    exact A.nonunits.neg_mem h

@[simp]
theorem mem_inertiaGroup_iff {σ : Γ} : σ ∈ A.inertiaGroup Γ ↔ A.IsFrob Γ 1 σ :=
  Iff.rfl

/-- The inertia group is contained in the decomposition group. -/
theorem inertiaGroup_le_decompGroup : A.inertiaGroup Γ ≤ A.decompGroup Γ :=
  fun _σ hσ => ((A.mem_inertiaGroup_iff Γ).mp hσ).1

/-- Two Frobenius elements for the same `q` at `A` differ by an element of the inertia
group: if `σ` and `τ` are both Frobenius elements for `q` at `A`, then `σ⁻¹ * τ` lies
in the inertia group of `A`. -/
theorem IsFrob.inv_mul_mem_inertiaGroup {q : ℕ} {σ τ : Γ} (hσ : A.IsFrob Γ q σ)
    (hτ : A.IsFrob Γ q τ) : σ⁻¹ * τ ∈ A.inertiaGroup Γ := by
  rw [A.mem_inertiaGroup_iff Γ]
  have h := (ValuationSubring.IsFrob.mul_iff Γ A hσ (q' := 1)).mp (by
    have e : σ * (σ⁻¹ * τ) = τ := mul_inv_cancel_left σ τ
    rw [e]
    simpa using hτ)
  exact h

/-- **The inertia group is normal in the decomposition group.** Conjugating an element
of the inertia group of `A` by an element of the decomposition group of `A` stays in
the inertia group. -/
theorem inertiaGroup.conj_mem_of_mem_decompGroup {σ g : Γ}
    (hσ : σ ∈ A.inertiaGroup Γ) (hg : g ∈ A.decompGroup Γ) :
    g * σ * g⁻¹ ∈ A.inertiaGroup Γ := by
  rw [A.mem_inertiaGroup_iff Γ] at hσ ⊢
  have h := ValuationSubring.IsFrob.conj Γ A hσ g
  rwa [(A.mem_decompGroup_iff Γ).mp hg] at h

end ValuationSubring
